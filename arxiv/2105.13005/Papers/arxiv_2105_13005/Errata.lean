/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ConvexProjection

/-!
# Formalization Notes and Counterexamples for Approximate Douglas–Rachford (`arXiv:2105.13005v2`)

Formal Lean counterexamples on genuine Euclidean carriers (`EuclideanSpace ℝ (Fin 1)` and
`EuclideanSpace ℝ (Fin 2)`) satisfying every standing assumption of
`main.tex` (R. Díaz Millán, O. P. Ferreira, and J. Ugon,
*"Approximate Douglas-Rachford algorithm for two-sets convex feasibility problems"*,
`arXiv:2105.13005v2`, dedicated under CC0 1.0), together with the corresponding repaired results
from `PaperLib.Optimization.FirstOrder.ConvexProjection`:

1. **Literal Definition 1 (Eq. (7), line 153)**:
   In Eq. (7), the printed definition sets
   `literalInexactProj C ε y v u :=`
   `{yPlus ∈ C | ∀ z ∈ C, ⟪v - yPlus, z - yPlus⟫_ℝ ≤ ε * ‖y - v‖ ^ 2}`
   with `v - yPlus` in place of `u - yPlus` (whereas Eq. (6) on line 147 and the proofs
   of Remark 1, Propositions 3–4, and Theorem 7 use `u - yPlus`). On the compact convex interval
   `C = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1}` with `y = 0 ∈ C`, `v = 0`,
   `u = WithLp.toLp 2 ![1]`, `wbar = u`, `yPlus = 0`, and `ε = 0`, as well as on the closed unit
   disk `C = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` with strictly positive
   `ε = 1 / 8 > 0` and distinct anchors `y = (0, 1) ∈ C`, `v = (-1, 0)` (`y ≠ v`), `u = (2, 0)`,
   the literal Eq. (7) definition refutes Remark 1, Proposition 3, and Proposition 4, while the
   repaired `u - yPlus` operator (`Optimization.inexactProjSet`) satisfies all three on the same
   witness and in general.
2. **Algorithm 1 finite termination at `y = v` (lines 130 & 144)**:
   Algorithm 1 Step 1 admits `ε > 0`, `y ∈ C`, and `v, u ∈ ℝ^n` without requiring `y ≠ v`, while
   line 144 states that the stopping criterion `-s_ℓ^* ≤ ε ‖y - v‖^2` guarantees finite termination.
   On the closed unit disk `C = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` with
   `u = WithLp.toLp 2 ![2, 0]`, `y = v = WithLp.toLp 2 ![0, 1] ∈ C`, and any `ε > 0`, a valid
   exact-line-search `CondG` trajectory exists and every such trajectory fails to terminate at every
   step `l : ℕ`. Adding `y ≠ v` restores finite termination (`Optimization.exists_condG_stop`),
   witnessed on the same disk with `v = WithLp.toLp 2 ![-1, 0]` and `ε = 1 / 8`.

## Main declarations

- `Papers.arxiv_2105_13005.literalInexactProj`,
  `Papers.arxiv_2105_13005.literalInexactProj_def`,
  `Papers.arxiv_2105_13005.mem_literalInexactProj_iff`,
  `Papers.arxiv_2105_13005.literalInexactProj_eq_inexactProjSet`
- `Papers.arxiv_2105_13005.literalInexactProj_refutes_remark1`,
  `Papers.arxiv_2105_13005.literalInexactProj_refutes_prop3`,
  `Papers.arxiv_2105_13005.literalInexactProj_refutes_prop4`
- `Papers.arxiv_2105_13005.literalInexactProj_refutes_remark1_fin2`,
  `Papers.arxiv_2105_13005.literalInexactProj_refutes_prop3_fin2`,
  `Papers.arxiv_2105_13005.literalInexactProj_refutes_prop4_fin2`
- `Papers.arxiv_2105_13005.repaired_inexactProjSet_witness`,
  `Papers.arxiv_2105_13005.repaired_remark1`,
  `Papers.arxiv_2105_13005.repaired_prop3`,
  `Papers.arxiv_2105_13005.repaired_prop4`
- `Papers.arxiv_2105_13005.alg1_nonterminating_when_y_eq_v`,
  `Papers.arxiv_2105_13005.repaired_alg1_finite_termination`,
  `Papers.arxiv_2105_13005.repaired_alg1_finite_termination_witness`

## Source correspondence

Read against `main.tex` (`arXiv:2105.13005v2`):

- Definition 1 (Eq. (7), line 153), Remark 1 (lines 157–159), Proposition 3 (lines 161–166), and
  Proposition 4 (lines 178–180):
  `Papers.arxiv_2105_13005.literalInexactProj`,
  `Papers.arxiv_2105_13005.literalInexactProj_def`,
  `Papers.arxiv_2105_13005.mem_literalInexactProj_iff`,
  `Papers.arxiv_2105_13005.literalInexactProj_eq_inexactProjSet`,
  `Papers.arxiv_2105_13005.literalInexactProj_refutes_remark1`,
  `Papers.arxiv_2105_13005.literalInexactProj_refutes_prop3`,
  `Papers.arxiv_2105_13005.literalInexactProj_refutes_prop4`,
  `Papers.arxiv_2105_13005.literalInexactProj_refutes_remark1_fin2`,
  `Papers.arxiv_2105_13005.literalInexactProj_refutes_prop3_fin2`,
  `Papers.arxiv_2105_13005.literalInexactProj_refutes_prop4_fin2`,
  `Papers.arxiv_2105_13005.repaired_inexactProjSet_witness`,
  `Papers.arxiv_2105_13005.repaired_remark1`,
  `Papers.arxiv_2105_13005.repaired_prop3`,
  `Papers.arxiv_2105_13005.repaired_prop4`.
- Algorithm 1 (Step 1 line 130 and finite-termination claim line 144):
  `Papers.arxiv_2105_13005.alg1_nonterminating_when_y_eq_v`,
  `Papers.arxiv_2105_13005.repaired_alg1_finite_termination`,
  `Papers.arxiv_2105_13005.repaired_alg1_finite_termination_witness`.

## Formalization notes

Two verified statement discrepancies in `main.tex`
(`arXiv:2105.13005v2`):

1. In Definition 1 (Eq. (7), line 153), `⟨v - y^+, z - y^+⟩ ≤ ε ‖y - v‖^2` prints
   `v - y^+` instead of `u - y^+` (unlike Eq. (6) on line 147 and the downstream proofs);
   literally taking `v - y^+` falsifies Remark 1, Proposition 3, and Proposition 4.
2. In Algorithm 1 (lines 130 & 144), the hypothesis `y ≠ v` is omitted from
   Step 1, allowing `y = v` so that `ε ‖y - v‖^2 = 0` and exact-line-search `CondG` can run
   forever without satisfying `-s_ℓ^* ≤ ε ‖y - v‖^2`.
-/

public section

namespace Papers.arxiv_2105_13005

open Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Literal Definition 1 (Eq. (7)) and refutations on `[0, 1] ⊂ ℝ¹` -/

section LiteralDefinition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The literally printed feasible inexact projection set in Eq. (7) of
`arXiv:2105.13005v2`, line 153, which prints `v - yPlus` instead of `u - yPlus`:
`{yPlus ∈ C | ∀ z ∈ C, ⟪v - yPlus, z - yPlus⟫_ℝ ≤ ε * ‖y - v‖ ^ 2}`. -/
@[expose]
def literalInexactProj (C : Set H) (ε : ℝ) (y v _u : H) : Set H :=
  {yPlus ∈ C | ∀ z ∈ C, ⟪v - yPlus, z - yPlus⟫_ℝ ≤ ε * ‖y - v‖ ^ 2}

/-- Definitional formula for `Papers.arxiv_2105_13005.literalInexactProj`. -/
lemma literalInexactProj_def (C : Set H) (ε : ℝ) (y v u : H) :
    literalInexactProj C ε y v u =
      {yPlus ∈ C | ∀ z ∈ C, ⟪v - yPlus, z - yPlus⟫_ℝ ≤ ε * ‖y - v‖ ^ 2} := rfl

/-- Membership characterization for `Papers.arxiv_2105_13005.literalInexactProj`. -/
@[simp, grind =]
theorem mem_literalInexactProj_iff {C : Set H} {ε : ℝ} {y v u yPlus : H} :
    yPlus ∈ literalInexactProj C ε y v u ↔
      yPlus ∈ C ∧ ∀ z ∈ C, ⟪v - yPlus, z - yPlus⟫_ℝ ≤ ε * ‖y - v‖ ^ 2 := Iff.rfl

/-- Because Eq. (7) substitutes `v` for `u` inside the inner product,
`literalInexactProj C ε y v u` coincides with `Optimization.inexactProjSet C ε y v v` (the
inexact projection of `v` rather than `u`). -/
theorem literalInexactProj_eq_inexactProjSet (C : Set H) (ε : ℝ) (y v u : H) :
    literalInexactProj C ε y v u = Optimization.inexactProjSet C ε y v v := rfl

end LiteralDefinition

section UnitIntervalFin1Counterexamples

private lemma inner_fin1 (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  simp [PiLp.inner_apply, mul_comm]

private lemma norm_sq_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = x 0 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq]

private lemma unitIntervalFin1_nonempty :
    ({x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1}).Nonempty :=
  ⟨0, by simp⟩

private lemma isClosed_unitIntervalFin1 :
    IsClosed ({x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1}) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have heq : {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1} =
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Set.Icc (0 : ℝ) 1 := rfl
  rw [heq]
  exact isClosed_Icc.preimage hcont

private lemma convex_unitIntervalFin1 :
    Convex ℝ ({x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1}) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc a * x 0 + b * y 0
        ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 := by linarith

private lemma isCompact_unitIntervalFin1 :
    IsCompact ({x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1}) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).of_isClosed_subset
    isClosed_unitIntervalFin1 ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 1 := by
    rw [norm_sq_fin1]
    nlinarith [hx.1, hx.2]
  nlinarith [norm_nonneg x]

private lemma one_mem_unitIntervalFin1 :
    (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ∈
      ({x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1}) := by
  simp

private lemma convexProj_unitIntervalFin1_one :
    Optimization.convexProj ({x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1})
      (WithLp.toLp 2 ![1]) = WithLp.toLp 2 ![1] :=
  Optimization.convexProj_eq_self_of_mem convex_unitIntervalFin1 one_mem_unitIntervalFin1

private lemma zero_mem_literalInexactProj_unitIntervalFin1 :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈
      literalInexactProj ({x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1}) 0 0 0
        (WithLp.toLp 2 ![1]) := by
  refine ⟨by simp, fun z hz ↦ ?_⟩
  rw [sub_zero, sub_zero, inner_fin1]
  simp

/-- Refutation of Remark 1 under literal Definition 1 (Eq. (7)):
on `C = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1}` (nonempty, closed, compact, and
convex) with `y = 0 ∈ C`, `v = 0`, `u = (1)`, and `ε = 0`, the exact projection
`Optimization.convexProj C u` does not belong to `literalInexactProj C 0 y v u`, and
`literalInexactProj C 0 y v u ≠ {Optimization.convexProj C u}`. -/
theorem literalInexactProj_refutes_remark1 :
    let C : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let v : EuclideanSpace ℝ (Fin 1) := 0
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let ε : ℝ := 0
    C.Nonempty ∧ IsClosed C ∧ IsCompact C ∧ Convex ℝ C ∧ y ∈ C ∧ 0 ≤ ε ∧
      Optimization.convexProj C u ∉ literalInexactProj C ε y v u ∧
      literalInexactProj C ε y v u ≠ {Optimization.convexProj C u} := by
  intro C y v u ε
  have hnotmem : Optimization.convexProj C u ∉ literalInexactProj C ε y v u := by
    intro hmem
    rw [convexProj_unitIntervalFin1_one] at hmem
    have htest := (mem_literalInexactProj_iff.mp hmem).2 0 (by simp [C])
    rw [inner_fin1] at htest
    simp [v, ε] at htest
    norm_num at htest
  have hne : literalInexactProj C ε y v u ≠ {Optimization.convexProj C u} := by
    intro heq
    have hz_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈
        ({Optimization.convexProj C u} : Set (EuclideanSpace ℝ (Fin 1))) :=
      heq ▸ zero_mem_literalInexactProj_unitIntervalFin1
    rw [Set.mem_singleton_iff, convexProj_unitIntervalFin1_one] at hz_mem
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hz_mem
    simp at h0
  exact ⟨unitIntervalFin1_nonempty, isClosed_unitIntervalFin1, isCompact_unitIntervalFin1,
    convex_unitIntervalFin1, by simp [C, y], le_rfl, hnotmem, hne⟩

/-- Refutation of Proposition 3 under literal Definition 1 (Eq. (7)):
on `C = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1}` with
`y = 0 ∈ C`, `v = 0`, `u = (1)`, `wbar = u`, `yPlus = 0`, and `ε = 0`, we have
`yPlus ∈ literalInexactProj C 0 y v u` yet the firm-nonexpansiveness inequality fails (`1 ≰ -1`). -/
theorem literalInexactProj_refutes_prop3 :
    let C : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let v : EuclideanSpace ℝ (Fin 1) := 0
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let wbar : EuclideanSpace ℝ (Fin 1) := u
    let yPlus : EuclideanSpace ℝ (Fin 1) := 0
    let ε : ℝ := 0
    C.Nonempty ∧ IsClosed C ∧ IsCompact C ∧ Convex ℝ C ∧ y ∈ C ∧ 0 ≤ ε ∧
      yPlus ∈ literalInexactProj C ε y v u ∧
      ¬ (‖yPlus - Optimization.convexProj C wbar‖ ^ 2 ≤
        ‖u - wbar‖ ^ 2 - ‖(u - yPlus) - (wbar - Optimization.convexProj C wbar)‖ ^ 2 +
          2 * ε * ‖y - v‖ ^ 2) := by
  intro C y v u wbar yPlus ε
  have hfalse :
      ¬ (‖yPlus - Optimization.convexProj C wbar‖ ^ 2 ≤
        ‖u - wbar‖ ^ 2 - ‖(u - yPlus) - (wbar - Optimization.convexProj C wbar)‖ ^ 2 +
          2 * ε * ‖y - v‖ ^ 2) := by
    rw [show wbar = u from rfl, convexProj_unitIntervalFin1_one]
    have hu_sq : ‖u‖ ^ 2 = 1 := by
      rw [norm_sq_fin1]
      simp [u]
    dsimp only [yPlus, y, v, ε]
    rw [zero_sub, norm_neg, sub_zero, sub_self, sub_zero, norm_zero, hu_sq]
    norm_num
  exact ⟨unitIntervalFin1_nonempty, isClosed_unitIntervalFin1, isCompact_unitIntervalFin1,
    convex_unitIntervalFin1, by simp [C, y], le_rfl, zero_mem_literalInexactProj_unitIntervalFin1,
    hfalse⟩

/-- Refutation of Proposition 4 under literal Definition 1 (Eq. (7)):
on `C = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1}` with
`y = 0 ∈ C`, `v = 0`, `u = (1)`, `yPlus = 0`, and `ε = 0`, we have
`yPlus ∈ literalInexactProj C 0 y v u` yet `¬ (‖yPlus - Optimization.convexProj C u‖ ≤
Real.sqrt (2 * 0) * ‖y - v‖)` (`1 ≰ 0`). -/
theorem literalInexactProj_refutes_prop4 :
    let C : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let v : EuclideanSpace ℝ (Fin 1) := 0
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let yPlus : EuclideanSpace ℝ (Fin 1) := 0
    let ε : ℝ := 0
    C.Nonempty ∧ IsClosed C ∧ IsCompact C ∧ Convex ℝ C ∧ y ∈ C ∧ 0 ≤ ε ∧
      yPlus ∈ literalInexactProj C ε y v u ∧
      ¬ (‖yPlus - Optimization.convexProj C u‖ ≤ Real.sqrt (2 * ε) * ‖y - v‖) := by
  intro C y v u yPlus ε
  have hfalse : ¬ (‖yPlus - Optimization.convexProj C u‖ ≤ Real.sqrt (2 * ε) * ‖y - v‖) := by
    rw [convexProj_unitIntervalFin1_one]
    have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 1)) - u‖ = 1 := by
      have hsq : ‖(0 : EuclideanSpace ℝ (Fin 1)) - u‖ ^ 2 = 1 := by
        rw [zero_sub, norm_neg, norm_sq_fin1]
        simp [u]
      nlinarith [norm_nonneg ((0 : EuclideanSpace ℝ (Fin 1)) - u)]
    dsimp only [yPlus, y, v, ε]
    rw [sub_self, norm_zero, hnorm]
    norm_num
  exact ⟨unitIntervalFin1_nonempty, isClosed_unitIntervalFin1, isCompact_unitIntervalFin1,
    convex_unitIntervalFin1, by simp [C, y], le_rfl, zero_mem_literalInexactProj_unitIntervalFin1,
    hfalse⟩

/-- On the exact same witness `(C = [0, 1], y = 0, v = 0, u = (1), wbar = u, ε = 0)`, the repaired
operator `Optimization.inexactProjSet` (Eq. (6), using `u - yPlus`) satisfies Remark 1,
Proposition 3, and Proposition 4. -/
theorem repaired_inexactProjSet_witness :
    let C : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let v : EuclideanSpace ℝ (Fin 1) := 0
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let wbar : EuclideanSpace ℝ (Fin 1) := u
    let ε : ℝ := 0
    Optimization.convexProj C u ∈ Optimization.inexactProjSet C ε y v u ∧
      Optimization.inexactProjSet C ε y v u = {Optimization.convexProj C u} ∧
      ∀ yPlus ∈ Optimization.inexactProjSet C ε y v u,
        ‖yPlus - Optimization.convexProj C wbar‖ ^ 2 ≤
          ‖u - wbar‖ ^ 2 - ‖(u - yPlus) - (wbar - Optimization.convexProj C wbar)‖ ^ 2 +
            2 * ε * ‖y - v‖ ^ 2 ∧
        ‖yPlus - Optimization.convexProj C u‖ ≤ Real.sqrt (2 * ε) * ‖y - v‖ := by
  intro C y v u wbar ε
  refine ⟨Optimization.convexProj_mem_inexactProjSet unitIntervalFin1_nonempty
      isClosed_unitIntervalFin1 convex_unitIntervalFin1 le_rfl y v u,
    Optimization.inexactProjSet_zero_eq_singleton unitIntervalFin1_nonempty
      isClosed_unitIntervalFin1 convex_unitIntervalFin1 y v u,
    fun yPlus hyPlus ↦ ⟨?_, ?_⟩⟩
  · exact Optimization.norm_sub_sq_le_of_mem_inexactProjSet unitIntervalFin1_nonempty
      isClosed_unitIntervalFin1 convex_unitIntervalFin1 hyPlus
  · exact Optimization.norm_sub_convexProj_le_of_mem_inexactProjSet unitIntervalFin1_nonempty
      isClosed_unitIntervalFin1 convex_unitIntervalFin1 hyPlus

/-- Repaired Remark 1 under `Optimization.inexactProjSet` (`u - yPlus`):
`Optimization.convexProj C u ∈ Optimization.inexactProjSet C ε y v u` for every `ε ≥ 0`, and
`Optimization.inexactProjSet C 0 y v u = {Optimization.convexProj C u}`. -/
theorem repaired_remark1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C)
    {ε : ℝ} (hε : 0 ≤ ε) (y v u : H) :
    Optimization.convexProj C u ∈ Optimization.inexactProjSet C ε y v u ∧
      Optimization.inexactProjSet C 0 y v u = {Optimization.convexProj C u} :=
  ⟨Optimization.convexProj_mem_inexactProjSet hCne hCcl hC hε y v u,
    Optimization.inexactProjSet_zero_eq_singleton hCne hCcl hC y v u⟩

/-- Repaired Proposition 3 under `Optimization.inexactProjSet` (`u - yPlus`):
firm nonexpansiveness up to `2 * ε * ‖y - v‖ ^ 2`. -/
theorem repaired_prop3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C)
    {ε : ℝ} {y v u wbar yPlus : H} (hyPlus : yPlus ∈ Optimization.inexactProjSet C ε y v u) :
    ‖yPlus - Optimization.convexProj C wbar‖ ^ 2 ≤
      ‖u - wbar‖ ^ 2 - ‖(u - yPlus) - (wbar - Optimization.convexProj C wbar)‖ ^ 2 +
        2 * ε * ‖y - v‖ ^ 2 :=
  Optimization.norm_sub_sq_le_of_mem_inexactProjSet hCne hCcl hC hyPlus

/-- Repaired Proposition 4 under `Optimization.inexactProjSet` (`u - yPlus`):
projection distance bound `‖yPlus - Optimization.convexProj C u‖ ≤ Real.sqrt (2 * ε) * ‖y - v‖`.
-/
theorem repaired_prop4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C)
    {ε : ℝ} {y v u yPlus : H} (hyPlus : yPlus ∈ Optimization.inexactProjSet C ε y v u) :
    ‖yPlus - Optimization.convexProj C u‖ ≤ Real.sqrt (2 * ε) * ‖y - v‖ :=
  Optimization.norm_sub_convexProj_le_of_mem_inexactProjSet hCne hCcl hC hyPlus

end UnitIntervalFin1Counterexamples

/-! ### 1b. Literal Definition 1 refutations with `ε > 0` and `y ≠ v` on the unit disk in `ℝ²` -/

section Fin2LiteralRefutations

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma closedBall_fin2_y_mem :
    (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [norm_sq_fin2]
    norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))]

private lemma closedBall_fin2_v_mem :
    (WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖(WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [norm_sq_fin2]
    norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2))]

private lemma closedBall_fin2_y_ne_v :
    (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![-1, 0] := by
  intro h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  simp at h0

private lemma closedBall_fin2_y_sub_v_norm_sq :
    ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![-1, 0]‖ ^ 2 = 2 := by
  rw [norm_sq_fin2]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma closedBall_fin2_yPlus_mem_literalInexactProj :
    (WithLp.toLp 2 ![-1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      literalInexactProj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (1 / 8)
        (WithLp.toLp 2 ![0, 1]) (WithLp.toLp 2 ![-1, 0]) (WithLp.toLp 2 ![2, 0]) := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖(WithLp.toLp 2 ![-1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 / 4 := by
      rw [norm_sq_fin2]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-1 / 2, 0] : EuclideanSpace ℝ (Fin 2))]
  · rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hzsq : z 0 ^ 2 + z 1 ^ 2 ≤ 1 := by
      rw [← norm_sq_fin2]
      nlinarith [norm_nonneg z]
    have hz0 : -1 ≤ z 0 := by nlinarith [sq_nonneg (z 0 + 1), sq_nonneg (z 1)]
    rw [inner_fin2, closedBall_fin2_y_sub_v_norm_sq]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- Strict-tolerance (`ε > 0`, `y ≠ v`) refutation of Remark 1 under literal
Definition 1 (Eq. (7)): on the closed unit disk
`C = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` with `ε = 1 / 8 > 0`, `y = (0, 1) ∈ C`,
`v = (-1, 0)` (`y ≠ v`), and `u = (2, 0)`, the exact projection `Optimization.convexProj C u =
(1, 0)` does not belong to `literalInexactProj C ε y v u`, and
`literalInexactProj C ε y v u ≠ {Optimization.convexProj C u}`. -/
theorem literalInexactProj_refutes_remark1_fin2 :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let ε : ℝ := 1 / 8
    C.Nonempty ∧ IsClosed C ∧ IsCompact C ∧ Convex ℝ C ∧ y ∈ C ∧ 0 < ε ∧ y ≠ v ∧
      Optimization.convexProj C u ∉ literalInexactProj C ε y v u ∧
      literalInexactProj C ε y v u ≠ {Optimization.convexProj C u} := by
  intro C y v u ε
  have hnotmem : Optimization.convexProj C u ∉ literalInexactProj C ε y v u := by
    intro hmem
    rw [Optimization.convexProj_closedBall_fin2_witness] at hmem
    have htest := (mem_literalInexactProj_iff.mp hmem).2 v closedBall_fin2_v_mem
    rw [inner_fin2, closedBall_fin2_y_sub_v_norm_sq] at htest
    simp only [v, ε, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at htest
    norm_num at htest
  have hne : literalInexactProj C ε y v u ≠ {Optimization.convexProj C u} := by
    intro heq
    exact hnotmem (heq ▸ Set.mem_singleton (Optimization.convexProj C u))
  exact ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, Metric.isClosed_closedBall,
    isCompact_closedBall 0 1, convex_closedBall 0 1, closedBall_fin2_y_mem, by norm_num,
    closedBall_fin2_y_ne_v, hnotmem, hne⟩

/-- Strict-tolerance (`ε > 0`, `y ≠ v`) refutation of Proposition 3 under
literal Definition 1 (Eq. (7)): on `C = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
1` with `ε = 1 / 8 > 0`, `y = (0, 1) ∈ C`, `v = (-1, 0)` (`y ≠ v`), `u = wbar = (2, 0)`, and
`yPlus = (-1 / 2, 0)`, we have `yPlus ∈ literalInexactProj C ε y v u` yet the firm-nonexpansiveness
inequality fails (`9 / 4 ≰ -7 / 4`). -/
theorem literalInexactProj_refutes_prop3_fin2 :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let wbar : EuclideanSpace ℝ (Fin 2) := u
    let yPlus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 0]
    let ε : ℝ := 1 / 8
    C.Nonempty ∧ IsClosed C ∧ IsCompact C ∧ Convex ℝ C ∧ y ∈ C ∧ 0 < ε ∧ y ≠ v ∧
      yPlus ∈ literalInexactProj C ε y v u ∧
      ¬ (‖yPlus - Optimization.convexProj C wbar‖ ^ 2 ≤
        ‖u - wbar‖ ^ 2 - ‖(u - yPlus) - (wbar - Optimization.convexProj C wbar)‖ ^ 2 +
          2 * ε * ‖y - v‖ ^ 2) := by
  intro C y v u wbar yPlus ε
  have hfalse :
      ¬ (‖yPlus - Optimization.convexProj C wbar‖ ^ 2 ≤
        ‖u - wbar‖ ^ 2 - ‖(u - yPlus) - (wbar - Optimization.convexProj C wbar)‖ ^ 2 +
          2 * ε * ‖y - v‖ ^ 2) := by
    rw [show wbar = u from rfl, Optimization.convexProj_closedBall_fin2_witness]
    have h1 : ‖yPlus - WithLp.toLp 2 ![1, 0]‖ ^ 2 = 9 / 4 := by
      rw [norm_sq_fin2]
      simp only [yPlus, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have h2 : ‖(u - yPlus) - (u - WithLp.toLp 2 ![1, 0])‖ ^ 2 = 9 / 4 := by
      rw [norm_sq_fin2]
      simp only [u, yPlus, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [sub_self, norm_zero, h1, h2, closedBall_fin2_y_sub_v_norm_sq]
    dsimp only [ε]
    norm_num
  exact ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, Metric.isClosed_closedBall,
    isCompact_closedBall 0 1, convex_closedBall 0 1, closedBall_fin2_y_mem, by norm_num,
    closedBall_fin2_y_ne_v, closedBall_fin2_yPlus_mem_literalInexactProj, hfalse⟩

/-- Strict-tolerance (`ε > 0`, `y ≠ v`) refutation of Proposition 4 under
literal Definition 1 (Eq. (7)): on `C = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
1` with `ε = 1 / 8 > 0`, `y = (0, 1) ∈ C`, `v = (-1, 0)` (`y ≠ v`), `u = (2, 0)`, and
`yPlus = (-1 / 2, 0)`, we have `yPlus ∈ literalInexactProj C ε y v u` yet
`¬ (‖yPlus - Optimization.convexProj C u‖ ≤ Real.sqrt (2 * ε) * ‖y - v‖)`
(`(3 / 2) ^ 2 = 9 / 4 ≰ 1 / 2`). -/
theorem literalInexactProj_refutes_prop4_fin2 :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let yPlus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 0]
    let ε : ℝ := 1 / 8
    C.Nonempty ∧ IsClosed C ∧ IsCompact C ∧ Convex ℝ C ∧ y ∈ C ∧ 0 < ε ∧ y ≠ v ∧
      yPlus ∈ literalInexactProj C ε y v u ∧
      ¬ (‖yPlus - Optimization.convexProj C u‖ ≤ Real.sqrt (2 * ε) * ‖y - v‖) := by
  intro C y v u yPlus ε
  have hfalse : ¬ (‖yPlus - Optimization.convexProj C u‖ ≤ Real.sqrt (2 * ε) * ‖y - v‖) := by
    intro hle
    rw [Optimization.convexProj_closedBall_fin2_witness] at hle
    have hsq_le : ‖yPlus - WithLp.toLp 2 ![1, 0]‖ ^ 2 ≤ (Real.sqrt (2 * ε) * ‖y - v‖) ^ 2 := by
      nlinarith [norm_nonneg (yPlus - WithLp.toLp 2 ![1, 0])]
    have h1 : ‖yPlus - WithLp.toLp 2 ![1, 0]‖ ^ 2 = 9 / 4 := by
      rw [norm_sq_fin2]
      simp only [yPlus, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [h1, mul_pow, Real.sq_sqrt (by dsimp only [ε]; norm_num),
      closedBall_fin2_y_sub_v_norm_sq] at hsq_le
    dsimp only [ε] at hsq_le
    norm_num at hsq_le
  exact ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, Metric.isClosed_closedBall,
    isCompact_closedBall 0 1, convex_closedBall 0 1, closedBall_fin2_y_mem, by norm_num,
    closedBall_fin2_y_ne_v, closedBall_fin2_yPlus_mem_literalInexactProj, hfalse⟩

end Fin2LiteralRefutations

/-! ### 2. Algorithm 1 finite termination failure when `y = v` on `Metric.closedBall 0 1 ⊂ ℝ²` -/

section CondGNonTermination

/-- Counterexample refuting finite termination of Algorithm 1 (lines 130 & 144)
when `y = v` is permitted: on the closed unit disk
`C = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` (nonempty, closed, compact, and convex)
with `u = (2, 0)` and `y = v = (0, 1) ∈ C`, for every `ε > 0`, there exists a valid
exact-line-search `CondG` trajectory `(w, z)` (and in fact every such trajectory satisfies this)
such that `-s_l^* = ⟪u - w l, z l - w l⟫_ℝ ≤ ε * ‖y - v‖ ^ 2` fails for all `l : ℕ`. -/
theorem alg1_nonterminating_when_y_eq_v :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let v : EuclideanSpace ℝ (Fin 2) := y
    C.Nonempty ∧ IsClosed C ∧ IsCompact C ∧ Convex ℝ C ∧ y ∈ C ∧
      (∃ w z : ℕ → EuclideanSpace ℝ (Fin 2),
        Optimization.IsCondGProjSeq C u y w z ∧
        ∀ ε : ℝ, 0 < ε → ∀ l : ℕ, ¬ (⟪u - w l, z l - w l⟫_ℝ ≤ ε * ‖y - v‖ ^ 2)) ∧
      (∀ w z : ℕ → EuclideanSpace ℝ (Fin 2),
        Optimization.IsCondGProjSeq C u y w z →
        ∀ ε : ℝ, 0 < ε → ∀ l : ℕ, ¬ (⟪u - w l, z l - w l⟫_ℝ ≤ ε * ‖y - v‖ ^ 2)) := by
  intro C u y v
  have hyC : y ∈ C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖y‖ ^ 2 = 1 := by
      simp [y, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg y]
  obtain ⟨w0, z0, hseq0, hnostop0⟩ := Optimization.exists_condG_nonterminating_closedBall_fin2
  refine ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, Metric.isClosed_closedBall,
    isCompact_closedBall 0 1, convex_closedBall 0 1, hyC, ?_, ?_⟩
  · exact ⟨w0, z0, hseq0, fun ε _hε l ↦ hnostop0 ε l⟩
  · exact fun w z hseq ε _hε l ↦ Optimization.not_condG_stop_closedBall_fin2_of_eq ε hseq l

/-- Repaired Algorithm 1 finite termination: assuming `C` is compact and convex, `y ∈ C`, `0 < ε`,
and `y ≠ v`, every exact-line-search `CondG` trajectory `(w, z)` terminates at some `l : ℕ` with
`⟪u - w l, z l - w l⟫_ℝ ≤ ε * ‖y - v‖ ^ 2` and `w l ∈ Optimization.inexactProjSet C ε y v u`. -/
theorem repaired_alg1_finite_termination {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {C : Set H} (hCcmp : IsCompact C) (hC : Convex ℝ C) {u y v : H}
    (hy : y ∈ C) {ε : ℝ} (hε : 0 < ε) (hyv : y ≠ v) {w z : ℕ → H}
    (hseq : Optimization.IsCondGProjSeq C u y w z) :
    ∃ l : ℕ, ⟪u - w l, z l - w l⟫_ℝ ≤ ε * ‖y - v‖ ^ 2 ∧
      w l ∈ Optimization.inexactProjSet C ε y v u :=
  let ⟨l, hl⟩ := Optimization.exists_condG_stop hCcmp hε hyv hseq
  ⟨l, hl, hseq.mem_inexactProjSet_of_stop hC hy hl⟩

/-- Positive non-vacuity witness for `repaired_alg1_finite_termination`: on the closed unit disk
`C = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` with `u = (2, 0)`, `y = (0, 1) ∈ C`,
`v = (-1, 0)` (`y ≠ v`), and `ε = 1 / 8 > 0`, there exists a valid `CondG` trajectory `(w, z)` and
an index `l : ℕ` where the stopping criterion `⟪u - w l, z l - w l⟫_ℝ ≤ ε * ‖y - v‖ ^ 2` holds and
`w l ∈ Optimization.inexactProjSet C ε y v u`. -/
theorem repaired_alg1_finite_termination_witness :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let ε : ℝ := 1 / 8
    C.Nonempty ∧ IsClosed C ∧ IsCompact C ∧ Convex ℝ C ∧ y ∈ C ∧ 0 < ε ∧ y ≠ v ∧
      ∃ w z : ℕ → EuclideanSpace ℝ (Fin 2), ∃ l : ℕ,
        Optimization.IsCondGProjSeq C u y w z ∧
        ⟪u - w l, z l - w l⟫_ℝ ≤ ε * ‖y - v‖ ^ 2 ∧
        w l ∈ Optimization.inexactProjSet C ε y v u := by
  intro C u y v ε
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨w, z, hseq, _⟩ := Optimization.exists_condG_nonterminating_closedBall_fin2
  obtain ⟨l, hstop, hmem⟩ := repaired_alg1_finite_termination (isCompact_closedBall 0 1)
    (convex_closedBall 0 1) closedBall_fin2_y_mem hε closedBall_fin2_y_ne_v hseq
  exact ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, Metric.isClosed_closedBall,
    isCompact_closedBall 0 1, convex_closedBall 0 1, closedBall_fin2_y_mem, hε,
    closedBall_fin2_y_ne_v, w, z, l, hseq, hstop, hmem⟩

end CondGNonTermination

end Papers.arxiv_2105_13005
