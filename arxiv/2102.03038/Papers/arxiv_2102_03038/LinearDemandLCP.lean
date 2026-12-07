module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillermo Gallego and Gerardo Berbeglia, "Bounds and Heuristics for Multi-Product Personalized
Pricing", arXiv:2102.03038 (v2), https://arxiv.org/abs/2102.03038. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2102_03038.LinearDemand

/-!
# Multi-Product Personalized Pricing: LCP-Adjusted Linear Demands

Formalization of the representative-consumer linear complementarity problem (LCP) model,
Proposition 2, global single-factor guarantees under LCP adjustment, and the multi-segment joint
LCP program from Section 4.1 ("Linear Demands", lines 234, 253–264) of Guillermo Gallego and
Gerardo Berbeglia, "Bounds and Heuristics for Multi-Product Personalized Pricing"
(`arXiv:2102.03038v2`):

1. **Representative-consumer LCP demand and profit lower bound (Proposition 2)**:
   unique Berman–Plemmons LCP shadow adjustment `repConsumerLCPAdj` and nonnegative demand
   `repConsumerDemand`, KKT quadratic optimality `repConsumerUtility_sub_at_repConsumerDemand`
   proving `repConsumerDemand` uniquely maximizes `repConsumerUtility` on `{q | 0 ≤ q}` for
   every price vector `p`, effective-price quadratic identity
   `dotProduct_repConsumerDemand_eq_sub_quad` showing `(1 / 2) • u` globally maximizes LCP
   segment profit, and the LCP profit identity and inequality
   `repConsumerProfit_eq_raw_add_quad_ge` (`p ⬝ᵥ d_LCP(p) = p ⬝ᵥ d_lin(p) + p ⬝ᵥ (B *ᵥ y) ≥
   p ⬝ᵥ d_lin(p)`).
2. **Global LCP monotonicity, repaired linear-demand guarantee, and joint LCP program**:
   effective-price monotonicity `repConsumerLCPAdj_sub_le_price_sub` (`y(p') - y(p) ≤ p' - p`
   for `p ≤ p'`), global `IsWeakSubstitutes` (`repConsumerDemand_isWeakSubstitutes`) and
   `IsAggregateMonotoneAlong` (`repConsumerDemand_isAggregateMonotoneAlong`) on all of `N → ℝ`,
   the repaired global guarantee `repConsumerDemand_theorem1` (`R̄ ≤ β * R^f_LCP ≤ β * R^*_LCP`
   whenever `B_j.PosDef`, `B_j.IsZMatrix`, and `0 ≤ B_j *ᵥ f`), and the multi-segment joint LCP
   program `jointLCPAggregateProfit` compared against the aggregate linear heuristic
   `aggLinearHeuristicPrice` (including feasibility, lower bounds, and strict suboptimality when
   a segment has negative raw demand at the heuristic price).

## Main declarations

- `Papers.arxiv_2102_03038.repConsumerLCPAdj`,
  `Papers.arxiv_2102_03038.repConsumerDemand`,
  `Papers.arxiv_2102_03038.repConsumerUtility_sub_at_repConsumerDemand`,
  `Papers.arxiv_2102_03038.dotProduct_repConsumerDemand_eq_sub_quad`,
  `Papers.arxiv_2102_03038.repConsumerProfit_eq_raw_add_quad_ge`.
- `Papers.arxiv_2102_03038.repConsumerLCPAdj_sub_le_price_sub`,
  `Papers.arxiv_2102_03038.repConsumerDemand_isWeakSubstitutes`,
  `Papers.arxiv_2102_03038.repConsumerDemand_isAggregateMonotoneAlong`,
  `Papers.arxiv_2102_03038.repConsumerSegmentDemand`,
  `Papers.arxiv_2102_03038.repConsumerDemand_theorem1`,
  `Papers.arxiv_2102_03038.aggLinearHeuristicPrice`,
  `Papers.arxiv_2102_03038.IsJointLCPFeasible`,
  `Papers.arxiv_2102_03038.jointLCPObjective`,
  `Papers.arxiv_2102_03038.jointLCPAggregateProfit`,
  `Papers.arxiv_2102_03038.jointLCPAggregateProfit_eq_optNonPersonalizedProfit`,
  `Papers.arxiv_2102_03038.exists_aggLinearHeuristic_suboptimal_jointLCP`.

## Source correspondence

- `PPV9.tex` (`arXiv:2102.03038v2`), Section 4.1 (lines 234,
  253–264):
  - Representative consumer LCP formulation (line 234): `repConsumerLCPAdj`,
    `repConsumerDemand`, `repConsumerUtility_sub_at_repConsumerDemand`,
    `dotProduct_repConsumerDemand_eq_sub_quad`.
  - Proposition 2 (lines 254–260): `repConsumerProfit_eq_raw_add_quad_ge`.
  - Global LCP substitutes and repaired Corollary 2 (lines 245–251, 253, 262):
    `repConsumerLCPAdj_sub_le_price_sub`, `repConsumerDemand_isWeakSubstitutes`,
    `repConsumerDemand_isAggregateMonotoneAlong`, `repConsumerDemand_theorem1`.
  - Multi-segment LCP program vs. closed-form linear heuristic (lines 253, 262–264):
    `aggLinearHeuristicPrice`, `IsJointLCPFeasible`, `jointLCPObjective`,
    `jointLCPAggregateProfit`, `jointLCPAggregateProfit_eq_optNonPersonalizedProfit`,
    `aggLinearHeuristic_isJointLCPFeasible`,
    `optPersonalizedProfit_le_bound_mul_jointLCPAggregateProfit`,
    `exists_aggLinearHeuristic_suboptimal_jointLCP`.

## Formalization Notes

- Section 4.1, lines 253 & 262: treats raw unconstrained quadratic objectives as satisfying
  `R̄ ≤ β R^f_raw ≤ β R^*_raw` before LCP adjustment. Replacing raw linear demand with
  `repConsumerDemand` restores `P1`, `P2`, `A1`, and `R̄ ≤ β R^f_LCP ≤ β R^*_LCP` globally on
  `N → ℝ` (`repConsumerDemand_theorem1`), and `jointLCPAggregateProfit` dominates the heuristic
  objective `jointLCPObjective θ a B pStar yStar` (`exists_aggLinearHeuristic_suboptimal_jointLCP`).
-/

@[expose] public section

namespace Papers.arxiv_2102_03038

open Finset Matrix Set

private lemma isSymm_of_posDef {N : Type*} {B : Matrix N N ℝ} (hB : B.PosDef) : B.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hB.isHermitian

private lemma isPMatrix_of_posDef_real {N : Type*} [Finite N] [DecidableEq N]
    {B : Matrix N N ℝ} (hB : B.PosDef) : B.IsPMatrix := by
  have := Fintype.ofFinite N
  exact (isSymm_of_posDef hB).isPMatrix_iff_posDef.mpr hB

private lemma dotProduct_mulVec_symm {N : Type*} [Fintype N] {B : Matrix N N ℝ}
    (hSymm : B.IsSymm) (x y : N → ℝ) :
    x ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ (B *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq, dotProduct_comm]

private lemma dotProduct_mulVec_nonneg_of_posDef {N : Type*} [Fintype N] {B : Matrix N N ℝ}
    (hB : B.PosDef) (x : N → ℝ) :
    0 ≤ x ⬝ᵥ (B *ᵥ x) := by
  simpa using hB.posSemidef.dotProduct_mulVec_nonneg x

private lemma dotProduct_mulVec_pos_of_posDef {N : Type*} [Fintype N] {B : Matrix N N ℝ}
    (hB : B.PosDef) {x : N → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (B *ᵥ x) := by
  simpa using hB.dotProduct_mulVec_pos hx

private lemma csSup_image_eq_of_isMaxOn_local {α : Type*} {f : α → ℝ} {s : Set α} {x : α}
    (hx : x ∈ s) (hmax : IsMaxOn f s x) :
    sSup (f '' s) = f x := by
  refine le_antisymm (csSup_le ⟨f x, ⟨x, hx, rfl⟩⟩ ?_)
    (le_csSup ⟨f x, fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hmax hy⟩ ⟨x, hx, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  exact hmax hy


/-! ### 3. Representative-Consumer LCP Demand and Profit Lower Bound -/

section RepresentativeConsumerLCP

variable {N : Type*} [Fintype N]

/-- Unique LCP shadow price adjustment `y(p) ≥ 0` solving
`Complementarity.IsLCPSolution B (a - B *ᵥ p) y` for symmetric positive-definite `B`. -/
noncomputable def repConsumerLCPAdj (a : N → ℝ) (B : Matrix N N ℝ) (hB : B.PosDef)
    (p : N → ℝ) : N → ℝ :=
  let _ := Classical.decEq N
  (((Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).isPMatrix_iff_posDef.mpr
    hB).existsUnique_isLCPSolution (a - B *ᵥ p)).choose

/-- `repConsumerLCPAdj a B hB p` solves `LCP(B, a - B *ᵥ p)`. -/
theorem repConsumerLCPAdj_isLCPSolution (a : N → ℝ) (B : Matrix N N ℝ) (hB : B.PosDef)
    (p : N → ℝ) :
    Complementarity.IsLCPSolution B (a - B *ᵥ p) (repConsumerLCPAdj a B hB p) := by
  let _ := Classical.decEq N
  exact (((Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).isPMatrix_iff_posDef.mpr
    hB).existsUnique_isLCPSolution (a - B *ᵥ p)).choose_spec.1

/-- Uniqueness of `repConsumerLCPAdj`: any solution to `LCP(B, a - B *ᵥ p)` equals
`repConsumerLCPAdj a B hB p`. -/
theorem eq_repConsumerLCPAdj_of_isLCPSolution {a : N → ℝ} {B : Matrix N N ℝ} (hB : B.PosDef)
    {p y : N → ℝ} (hy : Complementarity.IsLCPSolution B (a - B *ᵥ p) y) :
    y = repConsumerLCPAdj a B hB p := by
  let _ := Classical.decEq N
  exact (((Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).isPMatrix_iff_posDef.mpr
    hB).existsUnique_isLCPSolution (a - B *ᵥ p)).choose_spec.2 y hy

/-- Representative-consumer nonnegative demand `a - B *ᵥ (p - y(p))` with LCP shadow price
adjustment `y(p) = repConsumerLCPAdj a B hB p`. -/
noncomputable def repConsumerDemand (a : N → ℝ) (B : Matrix N N ℝ) (hB : B.PosDef)
    (p : N → ℝ) : N → ℝ :=
  a - B *ᵥ (p - repConsumerLCPAdj a B hB p)

/-- Definitional formula for `repConsumerDemand`. -/
theorem repConsumerDemand_def (a : N → ℝ) (B : Matrix N N ℝ) (hB : B.PosDef) (p : N → ℝ) :
    repConsumerDemand a B hB p = a - B *ᵥ (p - repConsumerLCPAdj a B hB p) :=
  rfl

/-- Additive decomposition `repConsumerDemand = linearDemand + B *ᵥ repConsumerLCPAdj`. -/
theorem repConsumerDemand_eq_linearDemand_add (a : N → ℝ) (B : Matrix N N ℝ) (hB : B.PosDef)
    (p : N → ℝ) :
    repConsumerDemand a B hB p = linearDemand a B p + B *ᵥ repConsumerLCPAdj a B hB p := by
  rw [repConsumerDemand_def, linearDemand_def, Matrix.mulVec_sub]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- Fundamental complementarity properties of `repConsumerLCPAdj` and `repConsumerDemand`:
`0 ≤ y(p)`, `0 ≤ d_LCP(p)`, `∀ i, y(p) i * d_LCP(p) i = 0`, and `y(p) ⬝ᵥ d_LCP(p) = 0`. -/
theorem repConsumerDemand_complementarity (a : N → ℝ) (B : Matrix N N ℝ) (hB : B.PosDef)
    (p : N → ℝ) :
    (∀ i, 0 ≤ repConsumerLCPAdj a B hB p i) ∧
      (∀ i, 0 ≤ repConsumerDemand a B hB p i) ∧
      (∀ i, repConsumerLCPAdj a B hB p i * repConsumerDemand a B hB p i = 0) ∧
      repConsumerLCPAdj a B hB p ⬝ᵥ repConsumerDemand a B hB p = 0 := by
  have hlcp := repConsumerLCPAdj_isLCPSolution a B hB p
  have h123 := Complementarity.isLCPSolution_iff.mp hlcp
  have hdot := (Complementarity.isLCPSolution_iff_dotProduct_eq_zero.mp hlcp).2.2
  have heq : B *ᵥ repConsumerLCPAdj a B hB p + (a - B *ᵥ p) = repConsumerDemand a B hB p := by
    rw [repConsumerDemand_eq_linearDemand_add, linearDemand_def, add_comm]
  rw [heq] at h123 hdot
  exact ⟨h123.1, h123.2.1, h123.2.2, hdot⟩

/-- Whenever unconstrained linear demand is coordinatewise nonnegative (in particular on
`positiveDemandRegion a B`), `repConsumerLCPAdj = 0` and `repConsumerDemand = linearDemand`. -/
theorem repConsumerDemand_eq_linearDemand_of_nonneg {a : N → ℝ} {B : Matrix N N ℝ}
    (hB : B.PosDef) {p : N → ℝ} (hp : ∀ i, 0 ≤ linearDemand a B p i) :
    repConsumerLCPAdj a B hB p = 0 ∧ repConsumerDemand a B hB p = linearDemand a B p := by
  have h0 : Complementarity.IsLCPSolution B (a - B *ᵥ p) 0 := by
    rw [Complementarity.isLCPSolution_iff]
    refine ⟨fun _ ↦ le_rfl, fun i ↦ ?_, fun _ ↦ zero_mul _⟩
    rw [Matrix.mulVec_zero, zero_add]
    exact hp i
  have hy0 : repConsumerLCPAdj a B hB p = 0 := (eq_repConsumerLCPAdj_of_isLCPSolution hB h0).symm
  refine ⟨hy0, ?_⟩
  rw [repConsumerDemand_eq_linearDemand_add, hy0, Matrix.mulVec_zero, add_zero]

/-- On `positiveDemandRegion a B`, `repConsumerDemand` coincides with `linearDemand`. -/
theorem repConsumerDemand_eq_of_mem_positiveDemandRegion {a : N → ℝ} {B : Matrix N N ℝ}
    (hB : B.PosDef) {p : N → ℝ} (hp : p ∈ positiveDemandRegion a B) :
    repConsumerDemand a B hB p = linearDemand a B p :=
  (repConsumerDemand_eq_linearDemand_of_nonneg hB hp.2).2

/-- KKT quadratic identity for the constrained representative consumer problem: for any price `p`
and consumption bundle `q`, `repConsumerUtility u S p q` equals its value at
`q^* = repConsumerDemand a B hB p` minus `y(p) ⬝ᵥ q` and the positive-definite quadratic residual
`(1 / 2) * ((q - q^*) ⬝ᵥ ((S + Sᵀ) *ᵥ (q - q^*)))`, so `repConsumerDemand a B hB p` is the unique
maximizer of `repConsumerUtility u S p` on `nonnegPriceSet N`. -/
theorem repConsumerUtility_sub_at_repConsumerDemand [DecidableEq N] {u a : N → ℝ}
    {S B : Matrix N N ℝ} (hS : (S + Sᵀ).PosDef) (hB_eq : B = (S + Sᵀ)⁻¹) (hB : B.PosDef)
    (ha : a = B *ᵥ u) (p q : N → ℝ) :
    let qStar := repConsumerDemand a B hB p
    let y := repConsumerLCPAdj a B hB p
    repConsumerUtility u S p q =
      repConsumerUtility u S p qStar - y ⬝ᵥ q -
        (1 / 2) * ((q - qStar) ⬝ᵥ ((S + Sᵀ) *ᵥ (q - qStar))) ∧
      (q ∈ nonnegPriceSet N →
        repConsumerUtility u S p q ≤ repConsumerUtility u S p qStar ∧
          (repConsumerUtility u S p q = repConsumerUtility u S p qStar ↔ q = qStar)) := by
  intro qStar y
  set δ := q - qStar
  have hq : q = qStar + δ := (add_sub_cancel qStar q).symm
  have hcomp := repConsumerDemand_complementarity a B hB p
  have hfoc : (S + Sᵀ) *ᵥ qStar = u - p + y := by
    have hdet : IsUnit (S + Sᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
    have hq_mul : qStar = B *ᵥ (u - p + y) := by
      dsimp [qStar, y]
      rw [repConsumerDemand_def, ha, ← Matrix.mulVec_sub]
      congr 1
      ext i
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    rw [hq_mul, hB_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hcross : qStar ⬝ᵥ (S *ᵥ δ) + δ ⬝ᵥ (S *ᵥ qStar) = (u - p + y) ⬝ᵥ δ := by
    have h1 : qStar ⬝ᵥ (S *ᵥ δ) = δ ⬝ᵥ (Sᵀ *ᵥ qStar) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    rw [h1, ← dotProduct_add, ← Matrix.add_mulVec, add_comm Sᵀ S, hfoc, dotProduct_comm]
  have hquad : δ ⬝ᵥ (S *ᵥ δ) = (1 / 2) * (δ ⬝ᵥ ((S + Sᵀ) *ᵥ δ)) := by
    linarith [dotProduct_add_transpose_mulVec S δ]
  have hexp :
      (qStar + δ) ⬝ᵥ (S *ᵥ (qStar + δ)) =
        qStar ⬝ᵥ (S *ᵥ qStar) + (qStar ⬝ᵥ (S *ᵥ δ) + δ ⬝ᵥ (S *ᵥ qStar)) + δ ⬝ᵥ (S *ᵥ δ) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    ring
  have hy_δ : y ⬝ᵥ δ = y ⬝ᵥ q := by
    dsimp [δ, qStar, y]
    rw [dotProduct_sub, hcomp.2.2.2, sub_zero]
  have hid :
      repConsumerUtility u S p q =
        repConsumerUtility u S p qStar - y ⬝ᵥ q -
          (1 / 2) * (δ ⬝ᵥ ((S + Sᵀ) *ᵥ δ)) := by
    rw [hq, repConsumerUtility_def, repConsumerUtility_def, dotProduct_add, hexp, hcross,
      add_dotProduct, dotProduct_add, hy_δ, hcomp.2.2.2, hquad]
    ring
  refine ⟨hid, fun hq_nn ↦ ?_⟩
  have hyq_nn : 0 ≤ y ⬝ᵥ q := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hcomp.1 i) (hq_nn i)
  have hδ_nn : 0 ≤ δ ⬝ᵥ ((S + Sᵀ) *ᵥ δ) := dotProduct_mulVec_nonneg_of_posDef hS δ
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hq_eq ↦ ?_⟩⟩
  · by_contra hne
    have hpos : 0 < δ ⬝ᵥ ((S + Sᵀ) *ᵥ δ) :=
      dotProduct_mulVec_pos_of_posDef hS (sub_ne_zero.mpr hne)
    linarith
  · subst hq_eq
    rfl

/-- Effective-price quadratic profit identity for `repConsumerDemand`: for every price vector
`p : N → ℝ`, `p ⬝ᵥ repConsumerDemand a B hB p` equals `(1 / 4) * (u ⬝ᵥ (B *ᵥ u))` minus the
quadratic form at `p - y(p) - (1 / 2) • u`. -/
theorem dotProduct_repConsumerDemand_eq_sub_quad {u a : N → ℝ} {B : Matrix N N ℝ}
    (hB : B.PosDef) (ha : a = B *ᵥ u) (p : N → ℝ) :
    let y := repConsumerLCPAdj a B hB p
    p ⬝ᵥ repConsumerDemand a B hB p =
      (1 / 4) * (u ⬝ᵥ (B *ᵥ u)) -
        (p - y - (1 / 2 : ℝ) • u) ⬝ᵥ (B *ᵥ (p - y - (1 / 2 : ℝ) • u)) := by
  intro y
  have hy0 : y ⬝ᵥ repConsumerDemand a B hB p = 0 :=
    (repConsumerDemand_complementarity a B hB p).2.2.2
  have hp_eff : p ⬝ᵥ repConsumerDemand a B hB p = (p - y) ⬝ᵥ linearDemand a B (p - y) := by
    calc p ⬝ᵥ repConsumerDemand a B hB p
        = ((p - y) + y) ⬝ᵥ repConsumerDemand a B hB p := by rw [sub_add_cancel]
      _ = (p - y) ⬝ᵥ repConsumerDemand a B hB p + y ⬝ᵥ repConsumerDemand a B hB p :=
          add_dotProduct _ _ _
      _ = (p - y) ⬝ᵥ linearDemand a B (p - y) := by
          rw [hy0, add_zero, repConsumerDemand_def, linearDemand_def]
  rw [hp_eff, linearSegmentProfit_eq_sub_quad (isSymm_of_posDef hB) ha (p - y)]

/-- Representative-consumer LCP profit identity and lower bound: for every price vector `p`,
`p ⬝ᵥ repConsumerDemand a B hB p = p ⬝ᵥ linearDemand a B p + p ⬝ᵥ (B *ᵥ y)` where
`p ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ a + y ⬝ᵥ (B *ᵥ y)`, and when `0 ≤ a` we have `0 ≤ p ⬝ᵥ (B *ᵥ y)` and
`p ⬝ᵥ linearDemand a B p ≤ p ⬝ᵥ repConsumerDemand a B hB p` (strictly whenever some raw demand
coordinate is negative). -/
theorem repConsumerProfit_eq_raw_add_quad_ge (a : N → ℝ) (B : Matrix N N ℝ) (hB : B.PosDef)
    (p : N → ℝ) :
    let y := repConsumerLCPAdj a B hB p
    p ⬝ᵥ repConsumerDemand a B hB p = p ⬝ᵥ linearDemand a B p + p ⬝ᵥ (B *ᵥ y) ∧
      p ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ a + y ⬝ᵥ (B *ᵥ y) ∧
      ((∀ i, 0 ≤ a i) →
        0 ≤ p ⬝ᵥ (B *ᵥ y) ∧
          p ⬝ᵥ linearDemand a B p ≤ p ⬝ᵥ repConsumerDemand a B hB p ∧
          ((∃ i, linearDemand a B p i < 0) →
            p ⬝ᵥ linearDemand a B p < p ⬝ᵥ repConsumerDemand a B hB p)) := by
  intro y
  have hcomp := repConsumerDemand_complementarity a B hB p
  have hid1 : p ⬝ᵥ repConsumerDemand a B hB p = p ⬝ᵥ linearDemand a B p + p ⬝ᵥ (B *ᵥ y) := by
    rw [repConsumerDemand_eq_linearDemand_add, dotProduct_add]
  have hid2 : p ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ a + y ⬝ᵥ (B *ᵥ y) := by
    have hcs : y ⬝ᵥ (a - B *ᵥ p + B *ᵥ y) = 0 := by
      have heq : a - B *ᵥ p + B *ᵥ y = repConsumerDemand a B hB p := by
        rw [repConsumerDemand_eq_linearDemand_add, linearDemand_def]
      rw [heq]
      exact hcomp.2.2.2
    rw [dotProduct_add, dotProduct_sub] at hcs
    rw [dotProduct_mulVec_symm (isSymm_of_posDef hB) p y]
    linarith
  refine ⟨hid1, hid2, fun ha ↦ ?_⟩
  have hya_nn : 0 ≤ y ⬝ᵥ a := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hcomp.1 i) (ha i)
  have hyBy_nn : 0 ≤ y ⬝ᵥ (B *ᵥ y) := dotProduct_mulVec_nonneg_of_posDef hB y
  refine ⟨by linarith, by linarith, fun ⟨i₀, hi₀⟩ ↦ ?_⟩
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hd_eq : repConsumerDemand a B hB p = linearDemand a B p := by
      rw [repConsumerDemand_eq_linearDemand_add, show repConsumerLCPAdj a B hB p = 0 from hy0,
        Matrix.mulVec_zero, add_zero]
    have hd_nn := hcomp.2.1 i₀
    rw [hd_eq] at hd_nn
    linarith
  have hyBy_pos : 0 < y ⬝ᵥ (B *ᵥ y) := dotProduct_mulVec_pos_of_posDef hB hy_ne
  linarith

end RepresentativeConsumerLCP

/-! ### 4. Global LCP Monotonicity, Repaired Linear-Demand Bound, and Joint LCP Program -/

section RepairedGlobalLinearDemand

/-- Effective-price monotonicity of the LCP shadow adjustment for symmetric positive-definite
Z-matrices: if `p ≤ p'` coordinatewise, then `y(p') - y(p) ≤ p' - p` coordinatewise
(equivalently `p - y(p) ≤ p' - y(p')`). -/
theorem repConsumerLCPAdj_sub_le_price_sub {N : Type*} [Fintype N]
    (a : N → ℝ) {B : Matrix N N ℝ} (hB : B.PosDef) (hZ : B.IsZMatrix)
    {p p' : N → ℝ} (hpp' : ∀ r, p r ≤ p' r) (r : N) :
    repConsumerLCPAdj a B hB p' r - repConsumerLCPAdj a B hB p r ≤ p' r - p r := by
  let y := repConsumerLCPAdj a B hB p
  let y' := repConsumerLCPAdj a B hB p'
  let w : N → ℝ := fun k ↦ (y' k - y k) - (p' k - p k)
  let wPos : N → ℝ := fun k ↦ max (w k) 0
  have hcomp := repConsumerDemand_complementarity a B hB p
  have hcomp' := repConsumerDemand_complementarity a B hB p'
  have hd_diff : repConsumerDemand a B hB p' - repConsumerDemand a B hB p = B *ᵥ w := by
    have hw_vec : w = (y' - y) - (p' - p) := rfl
    rw [repConsumerDemand_def, repConsumerDemand_def, hw_vec]
    simp only [Matrix.mulVec_sub]
    ext k
    simp only [Pi.sub_apply]
    ring
  have hquad_nonpos : wPos ⬝ᵥ (B *ᵥ wPos) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rcases le_or_gt (w i) 0 with hwi | hwi
    · have hw0 : wPos i = 0 := max_eq_right hwi
      rw [hw0, zero_mul]
    · have hw_eq_i : wPos i = w i := max_eq_left hwi.le
      have hy'_pos : 0 < y' i := by
        have hy_nn : 0 ≤ y i := hcomp.1 i
        have hp_nn : 0 ≤ p' i - p i := sub_nonneg.mpr (hpp' i)
        dsimp [w] at hwi
        linarith
      have hd'_zero : repConsumerDemand a B hB p' i = 0 := by
        have hcs_i := hcomp'.2.2.1 i
        exact (mul_eq_zero.mp hcs_i).resolve_left hy'_pos.ne'
      have hBw_nonpos : (B *ᵥ w) i ≤ 0 := by
        have h1 : (B *ᵥ w) i = repConsumerDemand a B hB p' i - repConsumerDemand a B hB p i :=
          (congrFun hd_diff i).symm
        linarith [hcomp.2.1 i]
      have hBwPos_le : (B *ᵥ wPos) i ≤ (B *ᵥ w) i := by
        have hsub : (B *ᵥ wPos) i - (B *ᵥ w) i ≤ 0 := by
          have hmv : (B *ᵥ wPos) i - (B *ᵥ w) i = (B *ᵥ (wPos - w)) i := by
            rw [Matrix.mulVec_sub, Pi.sub_apply]
          rw [hmv, Matrix.mulVec, dotProduct]
          refine Finset.sum_nonpos fun k _ ↦ ?_
          by_cases hki : k = i
          · subst hki
            simp [hw_eq_i]
          · exact mul_nonpos_of_nonpos_of_nonneg (Matrix.isZMatrix_iff.mp hZ (Ne.symm hki))
              (sub_nonneg.mpr (le_max_left (w k) 0))
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (le_max_right (w i) 0) (hBwPos_le.trans hBw_nonpos)
  have hwPos_zero : wPos = 0 := by
    by_contra hne
    have hpos := dotProduct_mulVec_pos_of_posDef hB hne
    linarith
  have hwr : max (w r) 0 = 0 := congrFun hwPos_zero r
  have hwr_le : w r ≤ 0 := (le_max_left (w r) 0).trans (le_of_eq hwr)
  dsimp [w] at hwr_le
  linarith

/-- Global weak-substitutes theorem for representative-consumer LCP demand: when `B` is symmetric
positive definite and a Z-matrix, `repConsumerDemand a B hB` satisfies `IsWeakSubstitutes`
everywhere on `N → ℝ`. -/
theorem repConsumerDemand_isWeakSubstitutes {N : Type*} [Fintype N] [DecidableEq N]
    (a : N → ℝ) {B : Matrix N N ℝ} (hB : B.PosDef) (hZ : B.IsZMatrix) :
    IsWeakSubstitutes (fun i p ↦ repConsumerDemand a B hB p i) := by
  rw [isWeakSubstitutes_iff]
  intro i k hki p t hpt
  let p' := Function.update p k t
  have hpp' : ∀ r, p r ≤ p' r := by
    intro r
    by_cases hr : r = k
    · subst hr
      simpa [p'] using hpt
    · simp [p', Function.update_of_ne hr]
  have hcomp := repConsumerDemand_complementarity a B hB p
  have hcomp' := repConsumerDemand_complementarity a B hB p'
  let y := repConsumerLCPAdj a B hB p
  let y' := repConsumerLCPAdj a B hB p'
  rcases lt_or_ge 0 (y i) with hy_pos | hy_nonpos
  · have hd0 : repConsumerDemand a B hB p i = 0 :=
      (mul_eq_zero.mp (hcomp.2.2.1 i)).resolve_left hy_pos.ne'
    rw [hd0]
    exact hcomp'.2.1 i
  · have hy0 : y i = 0 := le_antisymm hy_nonpos (hcomp.1 i)
    have hpi_eq : p' i = p i := Function.update_of_ne hki.symm t p
    have hy'_le : y' i - y i ≤ p' i - p i := repConsumerLCPAdj_sub_le_price_sub a hB hZ hpp' i
    have hy'0 : y' i = 0 := by
      have h1 : y' i ≤ 0 := by linarith
      exact le_antisymm h1 (hcomp'.1 i)
    let w : N → ℝ := fun r ↦ (y' r - y r) - (p' r - p r)
    have hw_le : ∀ r, w r ≤ 0 := fun r ↦
      sub_nonpos.mpr (repConsumerLCPAdj_sub_le_price_sub a hB hZ hpp' r)
    have hwi0 : w i = 0 := by
      dsimp [w]
      rw [hy'0, hy0, hpi_eq, sub_self, sub_self, sub_self]
    have hd_diff : repConsumerDemand a B hB p' i - repConsumerDemand a B hB p i = (B *ᵥ w) i := by
      have hw_vec : w = (y' - y) - (p' - p) := rfl
      rw [repConsumerDemand_def, repConsumerDemand_def, hw_vec]
      simp only [Matrix.mulVec_sub, Pi.sub_apply]
      ring
    have hBw_nn : 0 ≤ (B *ᵥ w) i := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_nonneg fun r _ ↦ ?_
      by_cases hri : r = i
      · subst hri
        rw [hwi0, mul_zero]
      · exact mul_nonneg_of_nonpos_of_nonpos
          (Matrix.isZMatrix_iff.mp hZ (Ne.symm hri)) (hw_le r)
    linarith

/-- Global aggregate-monotonicity theorem for representative-consumer LCP demand: when `B` is
symmetric positive definite and a Z-matrix and `0 ≤ B *ᵥ f`, `repConsumerDemand a B hB` satisfies
`IsAggregateMonotoneAlong` along `f` everywhere on `N → ℝ`. -/
theorem repConsumerDemand_isAggregateMonotoneAlong {N : Type*} [Fintype N] [DecidableEq N]
    (a : N → ℝ) {B : Matrix N N ℝ} {f : N → ℝ} (hB : B.PosDef) (hZ : B.IsZMatrix)
    (hfB : ∀ r, 0 ≤ (B *ᵥ f) r) :
    IsAggregateMonotoneAlong (fun i p ↦ repConsumerDemand a B hB p i) f := by
  rw [isAggregateMonotoneAlong_iff]
  intro i p t hpt
  let p' := Function.update p i t
  have hpp' : ∀ r, p r ≤ p' r := by
    intro r
    by_cases hr : r = i
    · subst hr
      simpa [p'] using hpt
    · simp [p', Function.update_of_ne hr]
  let y := repConsumerLCPAdj a B hB p
  let y' := repConsumerLCPAdj a B hB p'
  let w : N → ℝ := fun r ↦ (y' r - y r) - (p' r - p r)
  have hw_le : ∀ r, w r ≤ 0 := fun r ↦
    sub_nonpos.mpr (repConsumerLCPAdj_sub_le_price_sub a hB hZ hpp' r)
  have hd_diff : repConsumerDemand a B hB p' - repConsumerDemand a B hB p = B *ᵥ w := by
    have hw_vec : w = (y' - y) - (p' - p) := rfl
    rw [repConsumerDemand_def, repConsumerDemand_def, hw_vec]
    simp only [Matrix.mulVec_sub]
    ext r
    simp only [Pi.sub_apply]
    ring
  have hsum_diff :
      (∑ l : N, f l * repConsumerDemand a B hB p' l) -
        (∑ l : N, f l * repConsumerDemand a B hB p l) =
        f ⬝ᵥ (B *ᵥ w) := by
    rw [← Finset.sum_sub_distrib]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl := congrFun hd_diff l
    simp only [Pi.sub_apply] at hl
    rw [← mul_sub, hl]
  have hsym : f ⬝ᵥ (B *ᵥ w) = (B *ᵥ f) ⬝ᵥ w := by
    rw [dotProduct_mulVec_symm (isSymm_of_posDef hB) f w, dotProduct_comm]
  have hnonpos : (B *ᵥ f) ⬝ᵥ w ≤ 0 :=
    Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos (hfB r) (hw_le r)
  linarith

/-- Multi-segment representative-consumer LCP demand family
`(j, i, p) ↦ repConsumerDemand (a j) (B j) (hB j) p i`. -/
noncomputable def repConsumerSegmentDemand {N M : Type*} [Fintype N]
    (a : M → N → ℝ) (B : M → Matrix N N ℝ) (hB : ∀ j, (B j).PosDef)
    (j : M) (i : N) (p : N → ℝ) : ℝ :=
  repConsumerDemand (a j) (B j) (hB j) p i

/-- Definitional formula for `repConsumerSegmentDemand`. -/
theorem repConsumerSegmentDemand_def {N M : Type*} [Fintype N]
    (a : M → N → ℝ) (B : M → Matrix N N ℝ) (hB : ∀ j, (B j).PosDef)
    (j : M) (i : N) (p : N → ℝ) :
    repConsumerSegmentDemand a B hB j i p = repConsumerDemand (a j) (B j) (hB j) p i :=
  rfl

/-- Segment profit under `repConsumerSegmentDemand` equals
`p ⬝ᵥ repConsumerDemand (a j) (B j) (hB j) p`. -/
theorem segmentProfit_repConsumerSegmentDemand {N M : Type*} [Fintype N]
    (a : M → N → ℝ) (B : M → Matrix N N ℝ) (hB : ∀ j, (B j).PosDef)
    (j : M) (p : N → ℝ) :
    segmentProfit (repConsumerSegmentDemand a B hB) j p =
      p ⬝ᵥ repConsumerDemand (a j) (B j) (hB j) p :=
  rfl

/-- Personalized optimal profit under `repConsumerSegmentDemand` equals
`∑ j, θ j * ((1 / 4) * (u j ⬝ᵥ (B j *ᵥ u j)))` (agreeing with `rawLinearSegmentDemand`) and is
attained at `pBar j = (1 / 2) • u j`. -/
theorem optPersonalizedProfit_repConsumerSegmentDemand {N M : Type*} [Fintype N] [Fintype M]
    {u a : M → N → ℝ} {B : M → Matrix N N ℝ} (hB : ∀ j, (B j).PosDef) (θ : M → ℝ)
    (hu : ∀ j i, 0 ≤ u j i) (ha_nonneg : ∀ j i, 0 ≤ a j i) (ha : ∀ j, a j = B j *ᵥ u j) :
    (∀ j, IsMaxOn (segmentProfit (repConsumerSegmentDemand a B hB) j)
      (nonnegPriceSet N) ((1 / 2 : ℝ) • u j)) ∧
      (∀ j, BddAbove
        (segmentProfit (repConsumerSegmentDemand a B hB) j '' nonnegPriceSet N)) ∧
      optPersonalizedProfit (repConsumerSegmentDemand a B hB) θ =
        ∑ j : M, θ j * ((1 / 4) * (u j ⬝ᵥ (B j *ᵥ u j))) := by
  set dLCP := repConsumerSegmentDemand a B hB
  have hpBar_mem : ∀ j, ((1 / 2 : ℝ) • u j) ∈ positiveDemandRegion (a j) (B j) :=
    fun j ↦ half_smul_mem_positiveDemandRegion (hu j) (ha_nonneg j) (ha j)
  have hpBar_val : ∀ j, segmentProfit dLCP j ((1 / 2 : ℝ) • u j) =
      (1 / 4) * (u j ⬝ᵥ (B j *ᵥ u j)) := by
    intro j
    rw [segmentProfit_repConsumerSegmentDemand,
      repConsumerDemand_eq_of_mem_positiveDemandRegion (hB j) (hpBar_mem j),
      (linearDemand_and_profit_half_smul (isSymm_of_posDef (hB j)) (ha j)).2]
  have hle_all : ∀ j (p : N → ℝ),
      segmentProfit dLCP j p ≤ (1 / 4) * (u j ⬝ᵥ (B j *ᵥ u j)) := by
    intro j p
    rw [segmentProfit_repConsumerSegmentDemand,
      dotProduct_repConsumerDemand_eq_sub_quad (hB j) (ha j) p]
    have hnn := dotProduct_mulVec_nonneg_of_posDef (hB j)
      (p - repConsumerLCPAdj (a j) (B j) (hB j) p - (1 / 2 : ℝ) • u j)
    linarith
  have hmax : ∀ j, IsMaxOn (segmentProfit dLCP j) (nonnegPriceSet N) ((1 / 2 : ℝ) • u j) := by
    intro j p _
    rw [Set.mem_ofPred, hpBar_val j]
    exact hle_all j p
  have hbdd : ∀ j, BddAbove (segmentProfit dLCP j '' nonnegPriceSet N) := by
    intro j
    refine ⟨(1 / 4) * (u j ⬝ᵥ (B j *ᵥ u j)), ?_⟩
    rintro _ ⟨p, _, rfl⟩
    exact hle_all j p
  refine ⟨hmax, hbdd, ?_⟩
  rw [optPersonalizedProfit_eq_of_isMaxOn θ (fun j ↦ (hpBar_mem j).1) hmax]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hpBar_val j]

private lemma segmentProfit_repConsumerSegmentDemand_le_quarter {N M : Type*} [Fintype N]
    {u a : M → N → ℝ} {B : M → Matrix N N ℝ} (hB : ∀ j, (B j).PosDef)
    (ha : ∀ j, a j = B j *ᵥ u j) (j : M) (p : N → ℝ) :
    segmentProfit (repConsumerSegmentDemand a B hB) j p ≤
      (1 / 4) * (u j ⬝ᵥ (B j *ᵥ u j)) := by
  rw [segmentProfit_repConsumerSegmentDemand,
    dotProduct_repConsumerDemand_eq_sub_quad (hB j) (ha j) p]
  have hnn := dotProduct_mulVec_nonneg_of_posDef (hB j)
    (p - repConsumerLCPAdj (a j) (B j) (hB j) p - (1 / 2 : ℝ) • u j)
  linarith

/-- Repaired global linear-demand performance guarantee: when every `B j` is symmetric positive
definite and a Z-matrix, `0 < u j`, `0 ≤ a j`, `a j = B j *ᵥ u j`, `0 ≤ θ`, `0 < f`, and
`0 ≤ B j *ᵥ f`, the true representative-consumer LCP demand `repConsumerSegmentDemand` satisfies
`R̄ ≤ β * R^f_LCP ≤ β * R^*_LCP` globally without restricting `q • f` to `positiveDemandRegion`. -/
theorem repConsumerDemand_theorem1 {N M : Type*} [Fintype N] [Nonempty N] [Fintype M] [Nonempty M]
    {u a : M → N → ℝ} {B : M → Matrix N N ℝ} (hB : ∀ j, (B j).PosDef)
    {θ : M → ℝ} {f : N → ℝ}
    (hf : ∀ i, 0 < f i) (hθ : ∀ j, 0 ≤ θ j)
    (hZ : ∀ j, (B j).IsZMatrix)
    (hu : ∀ j i, 0 < u j i) (ha_nonneg : ∀ j i, 0 ≤ a j i) (ha : ∀ j, a j = B j *ᵥ u j)
    (hfB : ∀ j i, 0 ≤ (B j *ᵥ f) i) :
    let dLCP := repConsumerSegmentDemand a B hB
    let pBar : M → N → ℝ := fun j ↦ (1 / 2 : ℝ) • u j
    optPersonalizedProfit dLCP θ = ∑ j : M, θ j * ((1 / 4) * (u j ⬝ᵥ (B j *ᵥ u j))) ∧
      optPersonalizedProfit dLCP θ ≤
        singleFactorBoundFactor pBar f * singleFactorProfit dLCP θ f ∧
      singleFactorProfit dLCP θ f ≤ optNonPersonalizedProfit dLCP θ ∧
      optPersonalizedProfit dLCP θ ≤
        singleFactorBoundFactor pBar f * optNonPersonalizedProfit dLCP θ := by
  classical
  intro dLCP pBar
  have hpers := optPersonalizedProfit_repConsumerSegmentDemand hB θ
    (fun j i ↦ (hu j i).le) ha_nonneg ha
  have hpBar_pos : ∀ j i, 0 < pBar j i := fun j i ↦ mul_pos (by norm_num) (hu j i)
  have hd_nn : ∀ j i p, p ∈ nonnegPriceSet N → 0 ≤ dLCP j i p :=
    fun j i p _ ↦ (repConsumerDemand_complementarity (a j) (B j) (hB j) p).2.1 i
  have hbdd_agg : BddAbove (aggregateProfit dLCP θ '' nonnegPriceSet N) := by
    refine ⟨∑ j : M, θ j * ((1 / 4) * (u j ⬝ᵥ (B j *ᵥ u j))), ?_⟩
    rintro _ ⟨p, _, rfl⟩
    rw [aggregateProfit_def]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hθ j)
    exact segmentProfit_repConsumerSegmentDemand_le_quarter hB ha j p
  have hbdd_sf : BddAbove
      ((fun q : ℝ ↦ aggregateProfit dLCP θ (fun i ↦ q * f i)) '' Set.Ioi 0) := by
    refine ⟨∑ j : M, θ j * ((1 / 4) * (u j ⬝ᵥ (B j *ᵥ u j))), ?_⟩
    rintro _ ⟨q, _, rfl⟩
    dsimp only
    rw [aggregateProfit_def]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hθ j)
    exact segmentProfit_repConsumerSegmentDemand_le_quarter hB ha j _
  have hP1 : ∀ j, IsWeakSubstitutesOn (nonnegPriceSet N) (dLCP j) :=
    fun j i k hki p _ t ht _ ↦
      (isWeakSubstitutes_iff.mp (repConsumerDemand_isWeakSubstitutes (a j) (hB j) (hZ j)))
        i k hki p t ht
  have hP2 : ∀ j, IsAggregateMonotoneAlongOn (nonnegPriceSet N) (dLCP j) f :=
    fun j i p _ t ht _ ↦
      (isAggregateMonotoneAlong_iff.mp
        (repConsumerDemand_isAggregateMonotoneAlong (a j) (hB j) (hZ j) (hfB j))) i p t ht
  have hsf_bound :
      optPersonalizedProfit dLCP θ ≤
        singleFactorBoundFactor pBar f * singleFactorProfit dLCP θ f :=
    optPersonalizedProfit_le_singleFactorBound_of_substitutes
      hf hθ hd_nn hpBar_pos hpers.1 hP1 hP2 hbdd_sf
  have hsf_le_np : singleFactorProfit dLCP θ f ≤ optNonPersonalizedProfit dLCP θ :=
    singleFactorProfit_le_optNonPersonalizedProfit (fun i ↦ (hf i).le) hbdd_agg
  have hbeta_nn : 0 ≤ singleFactorBoundFactor pBar f :=
    zero_le_one.trans (one_le_singleFactorBoundFactor hpBar_pos hf)
  exact ⟨hpers.2.2, hsf_bound, hsf_le_np,
    hsf_bound.trans (mul_le_mul_of_nonneg_left hsf_le_np hbeta_nn)⟩

end RepairedGlobalLinearDemand

/-! ### 5. Aggregate Linear Heuristic vs. Joint Multi-Segment LCP Program -/

section JointLCPProgram

variable {N M : Type*} [Fintype N] [Fintype M]

/-- Aggregate linear demand intercept `∑ j, θ j • a j`. -/
def aggIntercept (θ : M → ℝ) (a : M → N → ℝ) : N → ℝ :=
  ∑ j : M, θ j • a j

/-- Aggregate linear demand slope matrix `∑ j, θ j • B j`. -/
def aggSlopeMatrix (θ : M → ℝ) (B : M → Matrix N N ℝ) : Matrix N N ℝ :=
  ∑ j : M, θ j • B j

/-- Closed-form aggregate unconstrained linear heuristic price
`p^* = (1 / 2) • ((aggSlopeMatrix θ B)⁻¹ *ᵥ aggIntercept θ a)`. -/
noncomputable def aggLinearHeuristicPrice [DecidableEq N] (θ : M → ℝ) (a : M → N → ℝ)
    (B : M → Matrix N N ℝ) : N → ℝ :=
  (1 / 2 : ℝ) • ((aggSlopeMatrix θ B)⁻¹ *ᵥ aggIntercept θ a)

/-- Aggregate profit under `rawLinearSegmentDemand` coincides with single-segment linear profit
with parameters `aggIntercept θ a` and `aggSlopeMatrix θ B`. -/
theorem aggregateProfit_rawLinear_eq (θ : M → ℝ) (a : M → N → ℝ) (B : M → Matrix N N ℝ)
    (p : N → ℝ) :
    aggregateProfit (rawLinearSegmentDemand a B) θ p =
      p ⬝ᵥ linearDemand (aggIntercept θ a) (aggSlopeMatrix θ B) p := by
  rw [aggregateProfit_def, linearDemand_def, aggIntercept, aggSlopeMatrix]
  have hsum_a : (∑ j : M, θ j • a j) = fun i ↦ ∑ j : M, θ j * a j i := by
    ext i
    simp [Finset.sum_apply]
  have hsum_Bp : (∑ j : M, θ j • B j) *ᵥ p = fun i ↦ ∑ j : M, θ j * (B j *ᵥ p) i := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hsum_a, hsum_Bp]
  simp only [dotProduct, Pi.sub_apply, segmentProfit_rawLinearSegmentDemand, linearDemand_apply]
  trans ∑ i : N, ∑ j : M, p i * (θ j * (a j i - (B j *ᵥ p) i))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pointwise aggregate profit dominance: when `0 ≤ θ` and `0 ≤ a`, raw aggregate linear profit
`aggregateProfit (rawLinearSegmentDemand a B) θ p` is a lower bound on the true LCP aggregate
profit `aggregateProfit (repConsumerSegmentDemand a B hB) θ p` at every price vector `p`. -/
theorem aggregateProfit_rawLinear_le_repConsumer {a : M → N → ℝ} {B : M → Matrix N N ℝ}
    (hB : ∀ j, (B j).PosDef) {θ : M → ℝ} (hθ : ∀ j, 0 ≤ θ j)
    (ha_nonneg : ∀ j i, 0 ≤ a j i) (p : N → ℝ) :
    aggregateProfit (rawLinearSegmentDemand a B) θ p ≤
      aggregateProfit (repConsumerSegmentDemand a B hB) θ p := by
  rw [aggregateProfit_def, aggregateProfit_def]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hθ j)
  rw [segmentProfit_rawLinearSegmentDemand, segmentProfit_repConsumerSegmentDemand]
  exact ((repConsumerProfit_eq_raw_add_quad_ge (a j) (B j) (hB j) p).2.2 (ha_nonneg j)).2.1

/-- Feasibility predicate for the multi-segment joint LCP pricing program: `p ≥ 0` and for every
segment `j`, `y j` solves `LCP(B j, a j - B j *ᵥ p)` (`y j ≥ 0`, `a j - B j *ᵥ (p - y j) ≥ 0`, and
coordinatewise complementary slackness). -/
def IsJointLCPFeasible (a : M → N → ℝ) (B : M → Matrix N N ℝ) (p : N → ℝ)
    (y : M → N → ℝ) : Prop :=
  p ∈ nonnegPriceSet N ∧ ∀ j, Complementarity.IsLCPSolution (B j) (a j - B j *ᵥ p) (y j)

omit [Fintype M] in
@[simp, grind =]
theorem isJointLCPFeasible_iff {a : M → N → ℝ} {B : M → Matrix N N ℝ} {p : N → ℝ}
    {y : M → N → ℝ} :
    IsJointLCPFeasible a B p y ↔
      (∀ i, 0 ≤ p i) ∧ ∀ j,
        (∀ i, 0 ≤ y j i) ∧
          (∀ i, 0 ≤ linearDemand (a j) (B j) (p - y j) i) ∧
          ∀ i, y j i * linearDemand (a j) (B j) (p - y j) i = 0 := by
  simp only [IsJointLCPFeasible, mem_nonnegPriceSet_iff, Complementarity.isLCPSolution_iff]
  have heq : ∀ j i,
      (B j *ᵥ y j + (a j - B j *ᵥ p)) i = linearDemand (a j) (B j) (p - y j) i := by
    intro j i
    rw [linearDemand_apply, Matrix.mulVec_sub]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  simp_rw [heq]

/-- Joint multi-segment LCP objective
`∑ j, θ j * (p ⬝ᵥ linearDemand (a j) (B j) p + p ⬝ᵥ (B j *ᵥ y j))`. -/
def jointLCPObjective (θ : M → ℝ) (a : M → N → ℝ) (B : M → Matrix N N ℝ)
    (p : N → ℝ) (y : M → N → ℝ) : ℝ :=
  ∑ j : M, θ j * (p ⬝ᵥ linearDemand (a j) (B j) p + p ⬝ᵥ (B j *ᵥ y j))

/-- Optimal aggregate profit of the multi-segment joint LCP pricing program over all feasible
`(p, y)`. -/
noncomputable def jointLCPAggregateProfit (θ : M → ℝ) (a : M → N → ℝ)
    (B : M → Matrix N N ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (p : N → ℝ) (y : M → N → ℝ),
    IsJointLCPFeasible a B p y ∧ r = jointLCPObjective θ a B p y }

/-- Exact equivalence between the multi-segment joint LCP program `jointLCPAggregateProfit` and
`optNonPersonalizedProfit` under `repConsumerSegmentDemand`. -/
theorem jointLCPAggregateProfit_eq_optNonPersonalizedProfit {a : M → N → ℝ}
    {B : M → Matrix N N ℝ} (hB : ∀ j, (B j).PosDef) (θ : M → ℝ) :
    jointLCPAggregateProfit θ a B =
      optNonPersonalizedProfit (repConsumerSegmentDemand a B hB) θ := by
  rw [jointLCPAggregateProfit, optNonPersonalizedProfit_def]
  congr 1
  ext r
  constructor
  · rintro ⟨p, y, ⟨hp, hy⟩, rfl⟩
    refine ⟨p, hp, ?_⟩
    rw [aggregateProfit_def, jointLCPObjective]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hy_eq : y j = repConsumerLCPAdj (a j) (B j) (hB j) p :=
      eq_repConsumerLCPAdj_of_isLCPSolution (hB j) (hy j)
    rw [segmentProfit_repConsumerSegmentDemand,
      (repConsumerProfit_eq_raw_add_quad_ge (a j) (B j) (hB j) p).1, hy_eq]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p, fun j ↦ repConsumerLCPAdj (a j) (B j) (hB j) p,
      ⟨hp, fun j ↦ repConsumerLCPAdj_isLCPSolution (a j) (B j) (hB j) p⟩, ?_⟩
    rw [aggregateProfit_def, jointLCPObjective]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [segmentProfit_repConsumerSegmentDemand,
      (repConsumerProfit_eq_raw_add_quad_ge (a j) (B j) (hB j) p).1]

/-- Under positive weights `θ > 0`, symmetric positive-definite Z-matrices `B j`, and `a j ≥ 0`,
`aggSlopeMatrix θ B` is a positive-definite nonsingular M-matrix, the closed-form heuristic
`p^* = aggLinearHeuristicPrice θ a B` is nonnegative and maximizes raw aggregate linear profit on
`nonnegPriceSet N`, and `(p^*, fun j ↦ repConsumerLCPAdj (a j) (B j) (hB j) p^*)` is feasible for
the joint LCP program with objective at least
`optNonPersonalizedProfit (rawLinearSegmentDemand a B) θ` (and at least `(1 / β) * R̄` whenever
`maxPriceRatio pBar f • f` stays inside each `positiveDemandRegion (a j) (B j)`). -/
theorem aggLinearHeuristic_isJointLCPFeasible [Nonempty M] [DecidableEq N]
    {u a : M → N → ℝ} {B : M → Matrix N N ℝ} (hB : ∀ j, (B j).PosDef)
    {θ : M → ℝ} (hθ : ∀ j, 0 < θ j) (hZ : ∀ j, (B j).IsZMatrix)
    (_hu : ∀ j i, 0 ≤ u j i) (ha_nonneg : ∀ j i, 0 ≤ a j i) (ha : ∀ j, a j = B j *ᵥ u j) :
    let pStar := aggLinearHeuristicPrice θ a B
    let yStar : M → N → ℝ := fun j ↦ repConsumerLCPAdj (a j) (B j) (hB j) pStar
    (aggSlopeMatrix θ B).PosDef ∧
      (aggSlopeMatrix θ B).IsNonsingularMMatrix ∧
      IsJointLCPFeasible a B pStar yStar ∧
      optNonPersonalizedProfit (rawLinearSegmentDemand a B) θ =
        aggregateProfit (rawLinearSegmentDemand a B) θ pStar ∧
      optNonPersonalizedProfit (rawLinearSegmentDemand a B) θ ≤
        jointLCPObjective θ a B pStar yStar ∧
      jointLCPObjective θ a B pStar yStar ≤ jointLCPAggregateProfit θ a B := by
  intro pStar yStar
  have hBagg_pd : (aggSlopeMatrix θ B).PosDef := by
    have hsymm : (aggSlopeMatrix θ B).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, aggSlopeMatrix, Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.transpose_smul, (isSymm_of_posDef (hB j)).eq]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
    change 0 < x ⬝ᵥ (aggSlopeMatrix θ B *ᵥ x)
    simp only [aggSlopeMatrix, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
    exact Finset.sum_pos (fun j _ ↦ mul_pos (hθ j) (dotProduct_mulVec_pos_of_posDef (hB j) hx))
      Finset.univ_nonempty
  have hBagg_Z : (aggSlopeMatrix θ B).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i k hik
    simp only [aggSlopeMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hθ j).le (Matrix.isZMatrix_iff.mp (hZ j) hik)
  have hBagg_M : (aggSlopeMatrix θ B).IsNonsingularMMatrix :=
    Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨hBagg_Z, isPMatrix_of_posDef_real hBagg_pd⟩
  have hpStar_nn : pStar ∈ nonnegPriceSet N := by
    intro i
    have ha_agg_nn : ∀ k, 0 ≤ aggIntercept θ a k := fun k ↦ by
      simp only [aggIntercept, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hθ j).le (ha_nonneg j k)
    have hinv_nn : 0 ≤ ((aggSlopeMatrix θ B)⁻¹ *ᵥ aggIntercept θ a) i :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (inv_nonneg_of_isNonsingularMMatrix hBagg_M i k) (ha_agg_nn k)
    exact mul_nonneg (by norm_num) hinv_nn
  have hfeas : IsJointLCPFeasible a B pStar yStar :=
    ⟨hpStar_nn, fun j ↦ repConsumerLCPAdj_isLCPSolution (a j) (B j) (hB j) pStar⟩
  let uAgg : N → ℝ := (aggSlopeMatrix θ B)⁻¹ *ᵥ aggIntercept θ a
  have hpStar_eq : pStar = (1 / 2 : ℝ) • uAgg := rfl
  have haAgg_eq : aggIntercept θ a = aggSlopeMatrix θ B *ᵥ uAgg := by
    have hdet : IsUnit (aggSlopeMatrix θ B).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hBagg_pd.isUnit
    dsimp [uAgg]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hmax_raw : IsMaxOn (aggregateProfit (rawLinearSegmentDemand a B) θ)
      (nonnegPriceSet N) pStar := by
    intro p _
    rw [Set.mem_ofPred, aggregateProfit_rawLinear_eq, aggregateProfit_rawLinear_eq, hpStar_eq,
      (linearDemand_and_profit_half_smul (isSymm_of_posDef hBagg_pd) haAgg_eq).2]
    exact (dotProduct_linearDemand_le_half_smul hBagg_pd haAgg_eq p).1
  have hopt_raw : optNonPersonalizedProfit (rawLinearSegmentDemand a B) θ =
      aggregateProfit (rawLinearSegmentDemand a B) θ pStar :=
    csSup_image_eq_of_isMaxOn_local hpStar_nn hmax_raw
  have hobj_eq : jointLCPObjective θ a B pStar yStar =
      aggregateProfit (repConsumerSegmentDemand a B hB) θ pStar := by
    rw [jointLCPObjective, aggregateProfit_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [segmentProfit_repConsumerSegmentDemand,
      (repConsumerProfit_eq_raw_add_quad_ge (a j) (B j) (hB j) pStar).1]
  have hraw_le_obj : optNonPersonalizedProfit (rawLinearSegmentDemand a B) θ ≤
      jointLCPObjective θ a B pStar yStar := by
    rw [hopt_raw, hobj_eq]
    exact aggregateProfit_rawLinear_le_repConsumer hB (fun j ↦ (hθ j).le) ha_nonneg pStar
  have hbdd_lcp : BddAbove
      (aggregateProfit (repConsumerSegmentDemand a B hB) θ '' nonnegPriceSet N) := by
    refine ⟨∑ j : M, θ j * ((1 / 4) * (u j ⬝ᵥ (B j *ᵥ u j))), ?_⟩
    rintro _ ⟨p, _, rfl⟩
    rw [aggregateProfit_def]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hθ j).le
    exact segmentProfit_repConsumerSegmentDemand_le_quarter hB ha j p
  have hobj_le_joint : jointLCPObjective θ a B pStar yStar ≤ jointLCPAggregateProfit θ a B := by
    rw [hobj_eq, jointLCPAggregateProfit_eq_optNonPersonalizedProfit (a := a) hB θ]
    exact le_csSup hbdd_lcp ⟨pStar, hpStar_nn, rfl⟩
  exact ⟨hBagg_pd, hBagg_M, hfeas, hopt_raw, hraw_le_obj, hobj_le_joint⟩

/-- Global performance bound `(1 / β) * R̄ ≤ jointLCPAggregateProfit θ a B` for the optimal
multi-segment joint LCP pricing program, and `(1 / β) * R̄ ≤ jointLCPObjective θ a B pStar yStar`
for the closed-form heuristic `(p^*, y(p^*))` whenever `maxPriceRatio pBar f • f` stays inside
every `positiveDemandRegion (a j) (B j)`. -/
theorem optPersonalizedProfit_le_bound_mul_jointLCPAggregateProfit
    [Nonempty N] [Nonempty M] [DecidableEq N]
    {u a : M → N → ℝ} {B : M → Matrix N N ℝ} (hB : ∀ j, (B j).PosDef)
    {θ : M → ℝ} {f : N → ℝ}
    (hf : ∀ i, 0 < f i) (hθ : ∀ j, 0 < θ j) (hZ : ∀ j, (B j).IsZMatrix)
    (hu : ∀ j i, 0 < u j i) (ha_nonneg : ∀ j i, 0 ≤ a j i) (ha : ∀ j, a j = B j *ᵥ u j)
    (hfB : ∀ j i, 0 ≤ (B j *ᵥ f) i) :
    let dLCP := repConsumerSegmentDemand a B hB
    let pBar : M → N → ℝ := fun j ↦ (1 / 2 : ℝ) • u j
    let β := singleFactorBoundFactor pBar f
    let pStar := aggLinearHeuristicPrice θ a B
    let yStar : M → N → ℝ := fun j ↦ repConsumerLCPAdj (a j) (B j) (hB j) pStar
    (1 / β) * optPersonalizedProfit dLCP θ ≤ jointLCPAggregateProfit θ a B ∧
      ((∀ j, (fun i ↦ maxPriceRatio pBar f * f i) ∈ positiveDemandRegion (a j) (B j)) →
        (1 / β) * optPersonalizedProfit dLCP θ ≤ jointLCPObjective θ a B pStar yStar) := by
  intro dLCP pBar β pStar yStar
  have hpBar_pos : ∀ j i, 0 < pBar j i := fun j i ↦ mul_pos (by norm_num) (hu j i)
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (one_le_singleFactorBoundFactor hpBar_pos hf)
  have hthm := repConsumerDemand_theorem1 hB hf (fun j ↦ (hθ j).le) hZ hu ha_nonneg ha hfB
  have hjoint_eq := jointLCPAggregateProfit_eq_optNonPersonalizedProfit (a := a) hB θ
  have hpart1 : (1 / β) * optPersonalizedProfit dLCP θ ≤ jointLCPAggregateProfit θ a B := by
    rw [one_div, inv_mul_le_iff₀ hβ_pos, hjoint_eq]
    exact hthm.2.2.2
  refine ⟨hpart1, fun hqmax_mem ↦ ?_⟩
  have hheur := aggLinearHeuristic_isJointLCPFeasible hB hθ hZ
    (fun j i ↦ (hu j i).le) ha_nonneg ha
  have hpers_eq : optPersonalizedProfit dLCP θ =
      optPersonalizedProfit (rawLinearSegmentDemand a B) θ := by
    rw [hthm.1, (optPersonalizedProfit_rawLinearSegmentDemand θ hB
      (fun j i ↦ (hu j i).le) ha).2]
  have hraw_thm := linearDemand_theorem1_on_positiveRegion hf (fun j ↦ (hθ j).le)
    hB hZ hu ha hfB hqmax_mem
  have hraw_bdd : BddAbove
      (aggregateProfit (rawLinearSegmentDemand a B) θ '' nonnegPriceSet N) := by
    refine ⟨aggregateProfit (rawLinearSegmentDemand a B) θ pStar, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    let uAgg : N → ℝ := (aggSlopeMatrix θ B)⁻¹ *ᵥ aggIntercept θ a
    have haAgg_eq : aggIntercept θ a = aggSlopeMatrix θ B *ᵥ uAgg := by
      have hdet : IsUnit (aggSlopeMatrix θ B).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hheur.1.isUnit
      dsimp [uAgg]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [aggregateProfit_rawLinear_eq, aggregateProfit_rawLinear_eq]
    change p ⬝ᵥ linearDemand (aggIntercept θ a) (aggSlopeMatrix θ B) p ≤
      ((1 / 2 : ℝ) • uAgg) ⬝ᵥ
        linearDemand (aggIntercept θ a) (aggSlopeMatrix θ B) ((1 / 2 : ℝ) • uAgg)
    rw [(linearDemand_and_profit_half_smul (isSymm_of_posDef hheur.1) haAgg_eq).2]
    exact (dotProduct_linearDemand_le_half_smul hheur.1 haAgg_eq p).1
  have hsf_le_np_raw :
      singleFactorProfit (rawLinearSegmentDemand a B) θ f ≤
        optNonPersonalizedProfit (rawLinearSegmentDemand a B) θ :=
    singleFactorProfit_le_optNonPersonalizedProfit (fun i ↦ (hf i).le) hraw_bdd
  rw [one_div, inv_mul_le_iff₀ hβ_pos, hpers_eq]
  exact hraw_thm.trans
    ((mul_le_mul_of_nonneg_left hsf_le_np_raw hβ_pos.le).trans
      (mul_le_mul_of_nonneg_left hheur.2.2.2.2.1 hβ_pos.le))

/-- Concrete two-segment, one-product instance (`M = Fin 2`, `N = Fin 1`) demonstrating that when
a customer segment has negative raw demand at `p^* = aggLinearHeuristicPrice θ a B`, `p^*` is
strictly suboptimal for the joint LCP program (`jointLCPObjective θ a B p^* y^* <
jointLCPAggregateProfit θ a B`). -/
theorem exists_aggLinearHeuristic_suboptimal_jointLCP :
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun j ↦ Matrix.of fun _ _ ↦ if j = 0 then 1 else 20
    let u : Fin 2 → Fin 1 → ℝ := fun j _ ↦ if j = 0 then 100 else 1
    let a : Fin 2 → Fin 1 → ℝ := fun j ↦ B j *ᵥ u j
    let θ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    ∃ hB : ∀ j, (B j).PosDef,
      let pStar := aggLinearHeuristicPrice θ a B
      let yStar : Fin 2 → Fin 1 → ℝ := fun j ↦ repConsumerLCPAdj (a j) (B j) (hB j) pStar
      linearDemand (a 1) (B 1) pStar 0 < 0 ∧
        jointLCPObjective θ a B pStar yStar < jointLCPAggregateProfit θ a B := by
  intro B u a θ
  have hB : ∀ j, (B j).PosDef := by
    intro j
    have hsym : (B j).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      ext r c
      fin_cases r; fin_cases c; rfl
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    change 0 < x ⬝ᵥ (B j *ᵥ x)
    fin_cases j
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, B, Matrix.of_apply]
      norm_num
      exact hx0
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, B, Matrix.of_apply]
      have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
      norm_num
      linarith
  refine ⟨hB, ?_⟩
  intro pStar yStar
  have hpStar_val : pStar = fun _ ↦ (20 / 7 : ℝ) := by
    have hBagg : aggSlopeMatrix θ B = Matrix.of fun _ _ ↦ (21 / 2 : ℝ) := by
      ext r c
      fin_cases r; fin_cases c
      simp [aggSlopeMatrix, Fin.sum_univ_two, θ, B]
      norm_num
    have haAgg : aggIntercept θ a = fun _ ↦ (60 : ℝ) := by
      ext r
      fin_cases r
      simp [aggIntercept, Fin.sum_univ_two, θ, a, B, u, Matrix.mulVec, dotProduct]
      norm_num
    have hinv : (aggSlopeMatrix θ B)⁻¹ = Matrix.of fun _ _ ↦ (2 / 21 : ℝ) := by
      rw [hBagg]
      refine Matrix.inv_eq_right_inv ?_
      ext r c
      fin_cases r; fin_cases c
      simp [Matrix.mul_apply]
    ext r
    fin_cases r
    dsimp [pStar, aggLinearHeuristicPrice]
    rw [hinv, haAgg]
    simp [Matrix.mulVec, dotProduct]
    norm_num
  have hneg : linearDemand (a 1) (B 1) pStar 0 < 0 := by
    rw [hpStar_val]
    simp [linearDemand_apply, a, B, u, Matrix.mulVec, dotProduct]
    norm_num
  have hobj_val : jointLCPObjective θ a B pStar yStar = 6800 / 49 := by
    have h0_nn : ∀ i, 0 ≤ linearDemand (a 0) (B 0) pStar i := by
      intro i; fin_cases i
      rw [hpStar_val]
      simp [linearDemand_apply, a, B, u, Matrix.mulVec, dotProduct]
      norm_num
    have hy0 : yStar 0 = 0 :=
      (repConsumerDemand_eq_linearDemand_of_nonneg (hB 0) h0_nn).1
    have hy1_sol : Complementarity.IsLCPSolution (B 1) (a 1 - B 1 *ᵥ pStar)
        (fun _ ↦ (13 / 7 : ℝ)) := by
      rw [Complementarity.isLCPSolution_iff]
      refine ⟨fun _ ↦ by norm_num, fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
      · rw [hpStar_val]
        simp [a, B, u, Matrix.mulVec, dotProduct]
        norm_num
      · rw [hpStar_val]
        simp [a, B, u, Matrix.mulVec, dotProduct]
        ring
    have hy1 : yStar 1 = fun _ ↦ (13 / 7 : ℝ) :=
      (eq_repConsumerLCPAdj_of_isLCPSolution (hB 1) hy1_sol).symm
    dsimp [jointLCPObjective]
    rw [Fin.sum_univ_two, hy0, hy1, hpStar_val]
    simp [θ, a, B, u, linearDemand_apply, Matrix.mulVec, dotProduct]
    norm_num
  have h50_le : (1250 : ℝ) ≤ jointLCPAggregateProfit θ a B := by
    let p50 : Fin 1 → ℝ := fun _ ↦ 50
    have hp50_nn : p50 ∈ nonnegPriceSet (Fin 1) := fun _ ↦ by norm_num
    have hbdd : BddAbove
        (aggregateProfit (repConsumerSegmentDemand a B hB) θ '' nonnegPriceSet (Fin 1)) := by
      refine ⟨∑ j : Fin 2, θ j * ((1 / 4) * (u j ⬝ᵥ (B j *ᵥ u j))), ?_⟩
      rintro _ ⟨p, _, rfl⟩
      rw [aggregateProfit_def]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (by simp [θ])
      exact segmentProfit_repConsumerSegmentDemand_le_quarter hB (fun _ ↦ rfl) j p
    have hval50 : aggregateProfit (repConsumerSegmentDemand a B hB) θ p50 = 1250 := by
      have hd0 : repConsumerDemand (a 0) (B 0) (hB 0) p50 = fun _ ↦ 50 := by
        have hnn0 : ∀ i, 0 ≤ linearDemand (a 0) (B 0) p50 i := by
          intro i; fin_cases i
          simp [linearDemand_apply, a, B, u, p50, Matrix.mulVec, dotProduct]
          norm_num
        rw [(repConsumerDemand_eq_linearDemand_of_nonneg (hB 0) hnn0).2]
        ext i; fin_cases i
        simp [linearDemand_apply, a, B, u, p50, Matrix.mulVec, dotProduct]
        norm_num
      have hd1 : repConsumerDemand (a 1) (B 1) (hB 1) p50 = 0 := by
        have hsol1 : Complementarity.IsLCPSolution (B 1) (a 1 - B 1 *ᵥ p50)
            (fun _ ↦ (49 : ℝ)) := by
          rw [Complementarity.isLCPSolution_iff]
          refine ⟨fun _ ↦ by norm_num, fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
          · simp [a, B, u, p50, Matrix.mulVec, dotProduct]
            norm_num
          · simp [a, B, u, p50, Matrix.mulVec, dotProduct]
            norm_num
        have hy50 : repConsumerLCPAdj (a 1) (B 1) (hB 1) p50 = fun _ ↦ 49 :=
          (eq_repConsumerLCPAdj_of_isLCPSolution (hB 1) hsol1).symm
        ext i; fin_cases i
        rw [repConsumerDemand_def, hy50]
        simp [a, B, u, p50, Matrix.mulVec, dotProduct]
        norm_num
      rw [aggregateProfit_def, Fin.sum_univ_two, segmentProfit_repConsumerSegmentDemand,
        segmentProfit_repConsumerSegmentDemand, hd0, hd1]
      simp [θ, p50, dotProduct]
      norm_num
    rw [jointLCPAggregateProfit_eq_optNonPersonalizedProfit (a := a) hB θ, ← hval50]
    exact le_csSup hbdd ⟨p50, hp50_nn, rfl⟩
  refine ⟨hneg, ?_⟩
  rw [hobj_val]
  linarith

end JointLCPProgram

end Papers.arxiv_2102_03038
