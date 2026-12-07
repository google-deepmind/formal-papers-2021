module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillermo Gallego and Gerardo Berbeglia, "Bounds and Heuristics for Multi-Product Personalized
Pricing", arXiv:2102.03038 (v2), https://arxiv.org/abs/2102.03038. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.Optimization.Complementarity.PositivelyBounded
public import Papers.arxiv_2102_03038.Factors

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Product Personalized Pricing: Unconstrained Linear Demands

Formalization of the unconstrained linear demand model and Corollary 2 from Section 4.1
("Linear Demands", lines 232–251) of Guillermo Gallego and Gerardo Berbeglia, "Bounds and
Heuristics for Multi-Product Personalized Pricing" (`arXiv:2102.03038v2`):

1. **Representative consumer quadratic utility and unconstrained linear demand**:
   net quadratic utility `repConsumerUtility`, unconstrained linear demand `linearDemand`,
   nonnegative demand region `positiveDemandRegion`, symmetrization `(S + Sᵀ)` and positive
   definiteness of `B = (S + Sᵀ)⁻¹`, quadratic completion `repConsumerUtility_sub_opt`
   identifying `a - B *ᵥ p` as the unique unconstrained maximizer (and nonnegative maximizer on
   `positiveDemandRegion`), and segment profit completion `linearSegmentProfit_eq_sub_quad`
   showing `pBar = (1 / 2) • u = (1 / 2) • (B⁻¹ *ᵥ a)` lies in `positiveDemandRegion` and
   attains optimal profit `(1 / 4) * (u ⬝ᵥ (B *ᵥ u)) > 0`.
2. **Substitute properties on the nonnegative demand region and counterexamples**:
   characterizations `linearDemand_isWeakSubstitutes` and `linearDemand_isAggregateMonotoneAlong`,
   the filtered-demand inequality `linearDemand_A1_on_positiveRegion` and single-factor bound
   `linearDemand_theorem1_on_positiveRegion` when `maxPriceRatio pBar f • f` stays inside each
   `positiveDemandRegion`, and two concrete counterexamples:
   `exists_isNonsingularMMatrix_mulVec_neg` (a symmetric positive-definite nonsingular M-matrix
   `B` and positive factor `f > 0` with `(B *ᵥ f) 0 < 0`) and
   `exists_rawLinearDemand_violates_theorem1` (even for `B = 1` with `B *ᵥ f > 0`, raw
   unconstrained linear profit violates `R̄ ≤ β * R^f` once `q • f` exits `positiveDemandRegion`).

## Main declarations

- `Papers.arxiv_2102_03038.repConsumerUtility`,
  `Papers.arxiv_2102_03038.linearDemand`,
  `Papers.arxiv_2102_03038.positiveDemandRegion`,
  `Papers.arxiv_2102_03038.posDef_add_transpose_iff`,
  `Papers.arxiv_2102_03038.repConsumerUtility_sub_opt`,
  `Papers.arxiv_2102_03038.linearSegmentProfit_eq_sub_quad`,
  `Papers.arxiv_2102_03038.rawLinearSegmentDemand`,
  `Papers.arxiv_2102_03038.optPersonalizedProfit_rawLinearSegmentDemand`.
- `Papers.arxiv_2102_03038.linearDemand_isWeakSubstitutes`,
  `Papers.arxiv_2102_03038.linearDemand_isAggregateMonotoneAlong`,
  `Papers.arxiv_2102_03038.linearDemand_A1_on_positiveRegion`,
  `Papers.arxiv_2102_03038.linearDemand_theorem1_on_positiveRegion`,
  `Papers.arxiv_2102_03038.exists_isNonsingularMMatrix_mulVec_neg`,
  `Papers.arxiv_2102_03038.exists_rawLinearDemand_violates_theorem1`.

## Source correspondence

- `PPV9.tex` (`arXiv:2102.03038v2`), Section 4.1 (lines 232–251):
  - Representative consumer quadratic utility and unconstrained linear demand (lines 234–237):
    `repConsumerUtility`, `linearDemand`, `positiveDemandRegion`, `repConsumerUtility_sub_opt`,
    `linearSegmentProfit_eq_sub_quad`, `optPersonalizedProfit_rawLinearSegmentDemand`.
  - Corollary 2 (lines 245–251): `linearDemand_isWeakSubstitutes`,
    `linearDemand_isAggregateMonotoneAlong`, `linearDemand_A1_on_positiveRegion`,
    `linearDemand_theorem1_on_positiveRegion`.

## Formalization Notes

- Section 4.1, Corollary 2 (lines 246, 250): claims that if every `B_j` is an M-matrix, then
  `B_j *ᵥ f ≥ 0` (and hence the single-factor bound) holds for *every* positive vector `f > 0`,
  arguing from `f ≥ ε B_j⁻¹ e` by multiplying both sides by `B_j`. Because `B_j` has nonpositive
  off-diagonal entries, multiplying an entrywise inequality by `B_j` does not preserve the order
  (`exists_isNonsingularMMatrix_mulVec_neg`); the explicit hypothesis `0 ≤ B_j *ᵥ f` is needed.
- Section 4.1, lines 253 & 262: treats the raw unconstrained quadratic objectives
  `R^f_raw = sup_{q > 0} (q f)ᵀ (a - q B f)` and `R^*_raw = sup_{p ≥ 0} pᵀ (a - B p)` as
  already satisfying `R̄ ≤ β R^f_raw ≤ β R^*_raw` before LCP adjustment. When `q • f` leaves
  `positiveDemandRegion`, negative raw demand terms invalidate `A1` and can make
  `R̄ ≤ β R^f_raw` fail even for `B = 1` with `B *ᵥ f > 0`
  (`exists_rawLinearDemand_violates_theorem1`).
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

/-! ### 1. Representative Consumer Quadratic Utility and Unconstrained Linear Demand -/

section UnconstrainedLinearDemand

variable {N : Type*} [Fintype N]

/-- Representative consumer net quadratic utility `(u - p) ⬝ᵥ q - q ⬝ᵥ (S *ᵥ q)` at gross utility
vector `u`, quadratic disutility matrix `S`, price vector `p`, and consumption bundle `q`. -/
def repConsumerUtility (u : N → ℝ) (S : Matrix N N ℝ) (p q : N → ℝ) : ℝ :=
  (u - p) ⬝ᵥ q - q ⬝ᵥ (S *ᵥ q)

/-- Definitional formula for `repConsumerUtility`. -/
theorem repConsumerUtility_def (u : N → ℝ) (S : Matrix N N ℝ) (p q : N → ℝ) :
    repConsumerUtility u S p q = (u - p) ⬝ᵥ q - q ⬝ᵥ (S *ᵥ q) :=
  rfl

/-- Unconstrained linear demand `a - B *ᵥ p` with intercept `a` and price-sensitivity matrix
`B`. -/
def linearDemand (a : N → ℝ) (B : Matrix N N ℝ) (p : N → ℝ) : N → ℝ :=
  a - B *ᵥ p

/-- Definitional formula for `linearDemand`. -/
theorem linearDemand_def (a : N → ℝ) (B : Matrix N N ℝ) (p : N → ℝ) :
    linearDemand a B p = a - B *ᵥ p :=
  rfl

@[simp, grind =]
theorem linearDemand_apply (a : N → ℝ) (B : Matrix N N ℝ) (p : N → ℝ) (i : N) :
    linearDemand a B p i = a i - (B *ᵥ p) i :=
  rfl

/-- Nonnegative price region `{p ∈ nonnegPriceSet N | ∀ i, 0 ≤ linearDemand a B p i}` on which
unconstrained linear demand is coordinatewise nonnegative. -/
def positiveDemandRegion (a : N → ℝ) (B : Matrix N N ℝ) : Set (N → ℝ) :=
  { p ∈ nonnegPriceSet N | ∀ i, 0 ≤ linearDemand a B p i }

@[simp, grind =]
theorem mem_positiveDemandRegion_iff {a : N → ℝ} {B : Matrix N N ℝ} {p : N → ℝ} :
    p ∈ positiveDemandRegion a B ↔
      (∀ i, 0 ≤ p i) ∧ ∀ i, 0 ≤ linearDemand a B p i :=
  Iff.rfl

/-- When `a = B *ᵥ u`, `linearDemand a B p = B *ᵥ (u - p)`. -/
theorem linearDemand_eq_mulVec_sub {u a : N → ℝ} {B : Matrix N N ℝ} (ha : a = B *ᵥ u)
    (p : N → ℝ) :
    linearDemand a B p = B *ᵥ (u - p) := by
  rw [linearDemand_def, ha, Matrix.mulVec_sub]

/-- Symmetrization identity `q ⬝ᵥ ((S + Sᵀ) *ᵥ q) = 2 * (q ⬝ᵥ (S *ᵥ q))`. -/
theorem dotProduct_add_transpose_mulVec (S : Matrix N N ℝ) (q : N → ℝ) :
    q ⬝ᵥ ((S + Sᵀ) *ᵥ q) = 2 * (q ⬝ᵥ (S *ᵥ q)) := by
  have htr : q ⬝ᵥ (Sᵀ *ᵥ q) = q ⬝ᵥ (S *ᵥ q) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [Matrix.add_mulVec, dotProduct_add, htr, two_mul]

/-- For any real matrix `S`, `(S + Sᵀ)` is symmetric positive definite if and only if
`0 < q ⬝ᵥ (S *ᵥ q)` for every nonzero `q`. -/
theorem posDef_add_transpose_iff (S : Matrix N N ℝ) :
    (S + Sᵀ).PosDef ↔ ∀ q : N → ℝ, q ≠ 0 → 0 < q ⬝ᵥ (S *ᵥ q) := by
  have hsymm : (S + Sᵀ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_add,
      Matrix.transpose_transpose, add_comm]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ q hq ↦ ?_, fun hpos ↦ ⟨hsymm, fun q hq ↦ ?_⟩⟩
  · have h2 : 0 < q ⬝ᵥ ((S + Sᵀ) *ᵥ q) := by simpa using hpos hq
    linarith [dotProduct_add_transpose_mulVec S q]
  · change 0 < q ⬝ᵥ ((S + Sᵀ) *ᵥ q)
    rw [dotProduct_add_transpose_mulVec]
    exact mul_pos zero_lt_two (hpos q hq)

/-- If `S` has strictly positive quadratic form (`0 < q ⬝ᵥ (S *ᵥ q)` for all `q ≠ 0`), then
`B = (S + Sᵀ)⁻¹` is symmetric and positive definite. -/
theorem posDef_and_isSymm_inv_add_transpose [DecidableEq N] {S : Matrix N N ℝ}
    (hS : ∀ q : N → ℝ, q ≠ 0 → 0 < q ⬝ᵥ (S *ᵥ q)) :
    ((S + Sᵀ)⁻¹).PosDef ∧ ((S + Sᵀ)⁻¹).IsSymm := by
  have hpd : (S + Sᵀ).PosDef := (posDef_add_transpose_iff S).mpr hS
  exact ⟨hpd.inv, isSymm_of_posDef hpd.inv⟩

/-- Quadratic completion of `repConsumerUtility` around the unconstrained linear demand
`a - B *ᵥ p` when `S + Sᵀ` is invertible, `B = (S + Sᵀ)⁻¹`, and `a = B *ᵥ u`. -/
theorem repConsumerUtility_sub_opt [DecidableEq N] {u a : N → ℝ} {S B : Matrix N N ℝ}
    (hUnit : IsUnit (S + Sᵀ)) (hB_eq : B = (S + Sᵀ)⁻¹) (ha : a = B *ᵥ u) (p q : N → ℝ) :
    repConsumerUtility u S p q =
      repConsumerUtility u S p (a - B *ᵥ p) -
        (1 / 2) * ((q - (a - B *ᵥ p)) ⬝ᵥ ((S + Sᵀ) *ᵥ (q - (a - B *ᵥ p)))) := by
  set qStar := a - B *ᵥ p
  set δ := q - qStar
  have hq : q = qStar + δ := (add_sub_cancel qStar q).symm
  have hfoc : (S + Sᵀ) *ᵥ qStar = u - p := by
    have hdet : IsUnit (S + Sᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
    dsimp [qStar]
    rw [ha, ← Matrix.mulVec_sub, hB_eq, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hcross : qStar ⬝ᵥ (S *ᵥ δ) + δ ⬝ᵥ (S *ᵥ qStar) = (u - p) ⬝ᵥ δ := by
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
  rw [hq, repConsumerUtility_def, repConsumerUtility_def, dotProduct_add, hexp, hcross, hquad]
  ring

/-- Global optimality of unconstrained linear demand `linearDemand a B p` for
`repConsumerUtility u S p` when `(S + Sᵀ).PosDef`, `B = (S + Sᵀ)⁻¹`, and `a = B *ᵥ u`. -/
theorem repConsumerUtility_le_at_linearDemand [DecidableEq N] {u a : N → ℝ}
    {S B : Matrix N N ℝ} (hS : (S + Sᵀ).PosDef) (hB_eq : B = (S + Sᵀ)⁻¹) (ha : a = B *ᵥ u)
    (p q : N → ℝ) :
    repConsumerUtility u S p q ≤ repConsumerUtility u S p (linearDemand a B p) ∧
      (repConsumerUtility u S p q = repConsumerUtility u S p (linearDemand a B p) ↔
        q = linearDemand a B p) := by
  rw [linearDemand_def, repConsumerUtility_sub_opt hS.isUnit hB_eq ha p q]
  set δ := q - (a - B *ᵥ p)
  have hnn : 0 ≤ δ ⬝ᵥ ((S + Sᵀ) *ᵥ δ) := dotProduct_mulVec_nonneg_of_posDef hS δ
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hq ↦ ?_⟩⟩
  · by_contra hne
    have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < δ ⬝ᵥ ((S + Sᵀ) *ᵥ δ) := dotProduct_mulVec_pos_of_posDef hS hδ_ne
    linarith
  · have hδ0 : δ = 0 := sub_eq_zero.mpr hq
    simp [hδ0]

/-- When `p ∈ positiveDemandRegion a B`, `linearDemand a B p` lies in `nonnegPriceSet N` and
maximizes `repConsumerUtility u S p` over all nonnegative consumption bundles. -/
theorem isMaxOn_repConsumerUtility_of_mem_positiveDemandRegion [DecidableEq N] {u a : N → ℝ}
    {S B : Matrix N N ℝ} (hS : (S + Sᵀ).PosDef) (hB_eq : B = (S + Sᵀ)⁻¹) (ha : a = B *ᵥ u)
    {p : N → ℝ} (hp : p ∈ positiveDemandRegion a B) :
    linearDemand a B p ∈ nonnegPriceSet N ∧
      IsMaxOn (repConsumerUtility u S p) (nonnegPriceSet N) (linearDemand a B p) :=
  ⟨hp.2, fun q _ ↦ (repConsumerUtility_le_at_linearDemand hS hB_eq ha p q).1⟩

/-- Quadratic completion of unconstrained segment profit `p ⬝ᵥ linearDemand a B p` when `B` is
symmetric and `a = B *ᵥ u`. -/
theorem linearSegmentProfit_eq_sub_quad {u a : N → ℝ} {B : Matrix N N ℝ}
    (hSymm : B.IsSymm) (ha : a = B *ᵥ u) (p : N → ℝ) :
    p ⬝ᵥ linearDemand a B p =
      (1 / 4) * (u ⬝ᵥ (B *ᵥ u)) - (p - (1 / 2 : ℝ) • u) ⬝ᵥ (B *ᵥ (p - (1 / 2 : ℝ) • u)) := by
  have hsymm_pu : u ⬝ᵥ (B *ᵥ p) = p ⬝ᵥ (B *ᵥ u) := dotProduct_mulVec_symm hSymm u p
  rw [linearDemand_def, ha, dotProduct_sub, Matrix.mulVec_sub, Matrix.mulVec_smul,
    sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hsymm_pu]
  ring

/-- Identity `(1 / 2) • u = (1 / 2) • (B⁻¹ *ᵥ a)` when `B` is positive definite and
`a = B *ᵥ u`. -/
theorem half_smul_eq_half_smul_inv_mulVec [DecidableEq N] {u a : N → ℝ} {B : Matrix N N ℝ}
    (hB : B.PosDef) (ha : a = B *ᵥ u) :
    (1 / 2 : ℝ) • u = (1 / 2 : ℝ) • (B⁻¹ *ᵥ a) := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  rw [ha, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hdet, Matrix.one_mulVec]

/-- At `pBar = (1 / 2) • u`, unconstrained linear demand equals `(1 / 2) • a` and unconstrained
profit equals `(1 / 4) * (u ⬝ᵥ (B *ᵥ u))`. -/
theorem linearDemand_and_profit_half_smul {u a : N → ℝ} {B : Matrix N N ℝ}
    (hSymm : B.IsSymm) (ha : a = B *ᵥ u) :
    linearDemand a B ((1 / 2 : ℝ) • u) = (1 / 2 : ℝ) • a ∧
      ((1 / 2 : ℝ) • u) ⬝ᵥ linearDemand a B ((1 / 2 : ℝ) • u) =
        (1 / 4) * (u ⬝ᵥ (B *ᵥ u)) := by
  refine ⟨?_, ?_⟩
  · rw [linearDemand_def, Matrix.mulVec_smul, ← ha]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [linearSegmentProfit_eq_sub_quad hSymm ha ((1 / 2 : ℝ) • u)]
    simp

/-- When `u ≥ 0` and `a ≥ 0` with `a = B *ᵥ u`, `(1 / 2) • u ∈ positiveDemandRegion a B`. -/
theorem half_smul_mem_positiveDemandRegion {u a : N → ℝ} {B : Matrix N N ℝ}
    (hu : ∀ i, 0 ≤ u i) (ha_nonneg : ∀ i, 0 ≤ a i) (ha : a = B *ᵥ u) :
    (1 / 2 : ℝ) • u ∈ positiveDemandRegion a B := by
  refine ⟨fun i ↦ mul_nonneg (by norm_num) (hu i), fun i ↦ ?_⟩
  rw [linearDemand_apply, Matrix.mulVec_smul, ← ha, Pi.smul_apply, smul_eq_mul]
  linarith [ha_nonneg i]

/-- When `B` is positive definite, `pBar = (1 / 2) • u` uniquely maximizes
`p ⬝ᵥ linearDemand a B p` globally on `N → ℝ`, with positive optimal value whenever `u ≠ 0`. -/
theorem dotProduct_linearDemand_le_half_smul {u a : N → ℝ} {B : Matrix N N ℝ}
    (hB : B.PosDef) (ha : a = B *ᵥ u) (p : N → ℝ) :
    p ⬝ᵥ linearDemand a B p ≤ (1 / 4) * (u ⬝ᵥ (B *ᵥ u)) ∧
      (p ⬝ᵥ linearDemand a B p = (1 / 4) * (u ⬝ᵥ (B *ᵥ u)) ↔ p = (1 / 2 : ℝ) • u) := by
  rw [linearSegmentProfit_eq_sub_quad (isSymm_of_posDef hB) ha p]
  set δ := p - (1 / 2 : ℝ) • u
  have hnn : 0 ≤ δ ⬝ᵥ (B *ᵥ δ) := dotProduct_mulVec_nonneg_of_posDef hB δ
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hp ↦ ?_⟩⟩
  · by_contra hne
    have hpos : 0 < δ ⬝ᵥ (B *ᵥ δ) := dotProduct_mulVec_pos_of_posDef hB (sub_ne_zero.mpr hne)
    linarith
  · simp [δ, sub_eq_zero.mpr hp]

/-- Positivity of optimal linear segment profit `(1 / 4) * (u ⬝ᵥ (B *ᵥ u))` when `B.PosDef` and
`u > 0` on nonempty `N`. -/
theorem quarter_dotProduct_mulVec_pos [Nonempty N] {u : N → ℝ} {B : Matrix N N ℝ}
    (hB : B.PosDef) (hu : ∀ i, 0 < u i) :
    0 < (1 / 4) * (u ⬝ᵥ (B *ᵥ u)) := by
  obtain ⟨i₀⟩ := ‹Nonempty N›
  have hu_ne : u ≠ 0 := fun h0 ↦ (hu i₀).ne' (congrFun h0 i₀)
  exact mul_pos (by norm_num) (dotProduct_mulVec_pos_of_posDef hB hu_ne)

/-- Multi-segment raw unconstrained linear demand family
`(j, i, p) ↦ linearDemand (a j) (B j) p i`. -/
def rawLinearSegmentDemand {M : Type*} (a : M → N → ℝ) (B : M → Matrix N N ℝ)
    (j : M) (i : N) (p : N → ℝ) : ℝ :=
  linearDemand (a j) (B j) p i

/-- Definitional formula for `rawLinearSegmentDemand`. -/
theorem rawLinearSegmentDemand_def {M : Type*} (a : M → N → ℝ) (B : M → Matrix N N ℝ)
    (j : M) (i : N) (p : N → ℝ) :
    rawLinearSegmentDemand a B j i p = linearDemand (a j) (B j) p i :=
  rfl

/-- Segment profit under `rawLinearSegmentDemand` equals `p ⬝ᵥ linearDemand (a j) (B j) p`. -/
theorem segmentProfit_rawLinearSegmentDemand {M : Type*} (a : M → N → ℝ)
    (B : M → Matrix N N ℝ) (j : M) (p : N → ℝ) :
    segmentProfit (rawLinearSegmentDemand a B) j p = p ⬝ᵥ linearDemand (a j) (B j) p :=
  rfl

/-- Personalized optimal profit under `rawLinearSegmentDemand` equals
`∑ j, θ j * ((1 / 4) * (u j ⬝ᵥ (B j *ᵥ u j)))` attained at `pBar j = (1 / 2) • u j`. -/
theorem optPersonalizedProfit_rawLinearSegmentDemand {M : Type*} [Fintype M]
    {u a : M → N → ℝ} {B : M → Matrix N N ℝ} (θ : M → ℝ)
    (hB : ∀ j, (B j).PosDef) (hu : ∀ j i, 0 ≤ u j i) (ha : ∀ j, a j = B j *ᵥ u j) :
    (∀ j, IsMaxOn (segmentProfit (rawLinearSegmentDemand a B) j)
      (nonnegPriceSet N) ((1 / 2 : ℝ) • u j)) ∧
      optPersonalizedProfit (rawLinearSegmentDemand a B) θ =
        ∑ j : M, θ j * ((1 / 4) * (u j ⬝ᵥ (B j *ᵥ u j))) := by
  have hpBar_nn : ∀ j, ((1 / 2 : ℝ) • u j) ∈ nonnegPriceSet N :=
    fun j i ↦ mul_nonneg (by norm_num) (hu j i)
  have hmax : ∀ j, IsMaxOn (segmentProfit (rawLinearSegmentDemand a B) j)
      (nonnegPriceSet N) ((1 / 2 : ℝ) • u j) := by
    intro j p _
    rw [Set.mem_ofPred, segmentProfit_rawLinearSegmentDemand, segmentProfit_rawLinearSegmentDemand,
      (linearDemand_and_profit_half_smul (isSymm_of_posDef (hB j)) (ha j)).2]
    exact (dotProduct_linearDemand_le_half_smul (hB j) (ha j) p).1
  refine ⟨hmax, ?_⟩
  rw [optPersonalizedProfit_eq_of_isMaxOn θ hpBar_nn hmax]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [segmentProfit_rawLinearSegmentDemand,
    (linearDemand_and_profit_half_smul (isSymm_of_posDef (hB j)) (ha j)).2]

end UnconstrainedLinearDemand

/-! ### 2. Substitute Conditions on the Positive Region and Counterexamples -/

section LinearSubstitutesAndErrata

private lemma update_eq_add_single {N : Type*} [DecidableEq N] (p : N → ℝ) (k : N) (t : ℝ) :
    Function.update p k t = p + Pi.single k (t - p k) := by
  ext r
  by_cases hr : r = k
  · subst hr
    simp
  · simp [Function.update_of_ne hr, Pi.single_eq_of_ne hr]

private lemma mulVec_single_apply {N : Type*} [Fintype N] [DecidableEq N]
    (B : Matrix N N ℝ) (k : N) (c : ℝ) (i : N) :
    (B *ᵥ Pi.single k c) i = B i k * c := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- If `B` is a Z-matrix (nonpositive off-diagonal entries), then unconstrained linear demand
`linearDemand a B` satisfies weak substitutes globally on `N → ℝ`. -/
theorem linearDemand_isWeakSubstitutes {N : Type*} [Fintype N] [DecidableEq N]
    (a : N → ℝ) {B : Matrix N N ℝ} (hZ : B.IsZMatrix) :
    IsWeakSubstitutes (fun i p ↦ linearDemand a B p i) := by
  rw [isWeakSubstitutes_iff]
  intro i k hki p t hpt
  rw [update_eq_add_single, linearDemand_apply, linearDemand_apply, Matrix.mulVec_add,
    Pi.add_apply, mulVec_single_apply]
  have hoff : B i k ≤ 0 := Matrix.isZMatrix_iff.mp hZ hki.symm
  have hprod : B i k * (t - p k) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hoff (sub_nonneg.mpr hpt)
  linarith

/-- Characterization of `IsAggregateMonotoneAlong` for `linearDemand a B` along `f` in terms of
`0 ≤ Bᵀ *ᵥ f`. -/
theorem linearDemand_isAggregateMonotoneAlong_iff {N : Type*} [Fintype N] [DecidableEq N]
    (a : N → ℝ) (B : Matrix N N ℝ) (f : N → ℝ) :
    IsAggregateMonotoneAlong (fun i p ↦ linearDemand a B p i) f ↔
      ∀ i, 0 ≤ (Bᵀ *ᵥ f) i := by
  rw [isAggregateMonotoneAlong_iff]
  have hdiff : ∀ (i : N) (p : N → ℝ) (t : ℝ),
      (∑ l : N, f l * linearDemand a B (Function.update p i t) l) -
        (∑ l : N, f l * linearDemand a B p l) = -((t - p i) * (Bᵀ *ᵥ f) i) := by
    intro i p t
    rw [← Finset.sum_sub_distrib]
    have hsum :
        (∑ l : N, (f l * linearDemand a B (Function.update p i t) l -
          f l * linearDemand a B p l)) =
          ∑ l : N, -(t - p i) * (Bᵀ i l * f l) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [update_eq_add_single, linearDemand_apply, linearDemand_apply, Matrix.mulVec_add,
        Pi.add_apply, mulVec_single_apply, Matrix.transpose_apply]
      ring
    rw [hsum, ← Finset.mul_sum]
    simp only [Matrix.mulVec, dotProduct]
    ring
  constructor
  · intro h i
    have hi := h i 0 1 zero_le_one
    have hd := hdiff i 0 1
    simp only [Pi.zero_apply, sub_zero, one_mul] at hd
    linarith
  · intro h i p t hpt
    have hd := hdiff i p t
    have hnn : 0 ≤ (t - p i) * (Bᵀ *ᵥ f) i := mul_nonneg (sub_nonneg.mpr hpt) (h i)
    linarith

/-- When `B` is symmetric and `0 ≤ B *ᵥ f`, unconstrained linear demand `linearDemand a B`
satisfies `IsAggregateMonotoneAlong` along `f`. -/
theorem linearDemand_isAggregateMonotoneAlong {N : Type*} [Fintype N] [DecidableEq N]
    (a : N → ℝ) {B : Matrix N N ℝ} {f : N → ℝ} (hSymm : B.IsSymm)
    (hfB : ∀ i, 0 ≤ (B *ᵥ f) i) :
    IsAggregateMonotoneAlong (fun i p ↦ linearDemand a B p i) f := by
  rw [linearDemand_isAggregateMonotoneAlong_iff, hSymm.eq]
  exact hfB

/-- Filtered-demand inequality on `positiveDemandRegion`: when each `B j` is a symmetric Z-matrix
with `0 ≤ B j *ᵥ f`, `filteredDemand ≤ factorDemand` holds for `rawLinearSegmentDemand` at every
`q ≥ 0` whose ray point `q • f` stays inside every `positiveDemandRegion (a j) (B j)`. -/
theorem linearDemand_A1_on_positiveRegion {N M : Type*} [Fintype N] [Fintype M]
    {a : M → N → ℝ} {B : M → Matrix N N ℝ} {θ : M → ℝ} {pBar : M → N → ℝ} {f : N → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hθ : ∀ j, 0 ≤ θ j)
    (hSymm : ∀ j, (B j).IsSymm) (hZ : ∀ j, (B j).IsZMatrix)
    (hfB : ∀ j i, 0 ≤ (B j *ᵥ f) i)
    (hpBar : ∀ j, pBar j ∈ nonnegPriceSet N)
    {q : ℝ} (_hq : 0 ≤ q)
    (hqf : ∀ j, (fun i ↦ q * f i) ∈ positiveDemandRegion (a j) (B j)) :
    filteredDemand (rawLinearSegmentDemand a B) pBar θ f q ≤
      factorDemand (rawLinearSegmentDemand a B) θ f q := by
  let d := rawLinearSegmentDemand a B
  rw [filteredDemand_def, factorDemand_def]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hθ j)
  have hstep12 :
      filteredSegmentDemand d pBar f j q ≤
        ∑ i : N, f i * d j i (fun k ↦ q * f k) * filterIndicator pBar f j i q := by
    let qf : N → ℝ := fun i ↦ q * f i
    let w : N → ℝ := fun i ↦ max (pBar j i) (qf i)
    have hP2_w : ∑ i : N, f i * d j i w ≤ ∑ i : N, f i * d j i qf := by
      have hw_eq : w = qf + fun i ↦ max (pBar j i - qf i) 0 := by
        ext i
        dsimp [w, qf]
        rcases le_total (pBar j i) (q * f i) with hle | hle
        · rw [max_eq_right hle, max_eq_right (sub_nonpos.mpr hle), add_zero]
        · rw [max_eq_left hle, max_eq_left (sub_nonneg.mpr hle), add_sub_cancel]
      dsimp [d]
      simp only [rawLinearSegmentDemand_def, linearDemand_apply, hw_eq, Matrix.mulVec_add,
        Pi.add_apply]
      have hdiff :
          (∑ i : N, f i * (a j i - ((B j *ᵥ qf) i +
              (B j *ᵥ fun r ↦ max (pBar j r - qf r) 0) i))) -
            (∑ i : N, f i * (a j i - (B j *ᵥ qf) i)) =
            -(f ⬝ᵥ (B j *ᵥ fun r ↦ max (pBar j r - qf r) 0)) := by
        rw [← Finset.sum_sub_distrib]
        simp only [dotProduct]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hsym :
          f ⬝ᵥ (B j *ᵥ fun r ↦ max (pBar j r - qf r) 0) =
            (B j *ᵥ f) ⬝ᵥ fun r ↦ max (pBar j r - qf r) 0 := by
        rw [dotProduct_mulVec_symm (hSymm j), dotProduct_comm]
      have hnn : 0 ≤ (B j *ᵥ f) ⬝ᵥ fun r ↦ max (pBar j r - qf r) 0 :=
        Finset.sum_nonneg fun r _ ↦ mul_nonneg (hfB j r) (le_max_right _ _)
      linarith
    have hmono_P1 : ∀ {u v : N → ℝ} (huv : ∀ r, u r ≤ v r) {i : N} (hi : u i = v i),
        d j i u ≤ d j i v := by
      intro u v huv i hi
      dsimp [d]
      rw [rawLinearSegmentDemand_def, rawLinearSegmentDemand_def, linearDemand_apply,
        linearDemand_apply]
      have hsub : (B j *ᵥ v) i - (B j *ᵥ u) i ≤ 0 := by
        have hv_eq : v = u + (v - u) := (add_sub_cancel u v).symm
        rw [hv_eq, Matrix.mulVec_add, Pi.add_apply, add_sub_cancel_left, Matrix.mulVec, dotProduct]
        refine Finset.sum_nonpos fun r _ ↦ ?_
        by_cases hri : r = i
        · subst hri
          simp [hi]
        · exact mul_nonpos_of_nonpos_of_nonneg (Matrix.isZMatrix_iff.mp (hZ j) (Ne.symm hri))
            (sub_nonneg.mpr (huv r))
      linarith
    have hcomp :
        ∑ i : N, f i * d j i qf * (1 - filterIndicator pBar f j i q) ≤
          ∑ i : N, f i * d j i w * (1 - filterIndicator pBar f j i q) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hfi0 : f i = 0
      · simp [hfi0]
      · have hfi_pos : 0 < f i := lt_of_le_of_ne (hf i) (Ne.symm hfi0)
        rw [filterIndicator_def]
        split_ifs with hqi
        · simp
        · rw [sub_zero, mul_one, mul_one]
          have hlt : pBar j i < qf i := (div_lt_iff₀ hfi_pos).mp (not_le.mp hqi)
          exact mul_le_mul_of_nonneg_left
            (hmono_P1 (fun r ↦ le_max_right _ _) (max_eq_right hlt.le).symm) (hf i)
    have hmid :
        ∑ i : N, f i * d j i w * filterIndicator pBar f j i q ≤
          ∑ i : N, f i * d j i qf * filterIndicator pBar f j i q := by
      have h1 :
          (∑ i : N, f i * d j i w * filterIndicator pBar f j i q) +
            ∑ i : N, f i * d j i w * (1 - filterIndicator pBar f j i q) =
            ∑ i : N, f i * d j i w := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 :
          (∑ i : N, f i * d j i qf * filterIndicator pBar f j i q) +
            ∑ i : N, f i * d j i qf * (1 - filterIndicator pBar f j i q) =
            ∑ i : N, f i * d j i qf := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hpBar_to_w :
        filteredSegmentDemand d pBar f j q ≤
          ∑ i : N, f i * d j i w * filterIndicator pBar f j i q := by
      rw [filteredSegmentDemand_def]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [filterIndicator_def]
      split_ifs with hqi
      · rw [mul_one, mul_one]
        have hle : qf i ≤ pBar j i := by
          by_cases hfi0 : f i = 0
          · simp only [qf, hfi0, mul_zero]
            exact hpBar j i
          · exact (le_div_iff₀ (lt_of_le_of_ne (hf i) (Ne.symm hfi0))).mp hqi
        exact mul_le_mul_of_nonneg_left
          (hmono_P1 (fun r ↦ le_max_left _ _) (max_eq_left hle).symm) (hf i)
      · simp
    exact hpBar_to_w.trans hmid
  refine hstep12.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hd_nn : 0 ≤ f i * d j i (fun k ↦ q * f k) := mul_nonneg (hf i) ((hqf j).2 i)
  rw [filterIndicator_def]
  split_ifs
  · rw [mul_one]
  · simpa only [mul_zero] using hd_nn

/-- Single-factor profit guarantee for `rawLinearSegmentDemand` when the ray endpoint
`maxPriceRatio pBar f • f` remains inside `positiveDemandRegion (a j) (B j)` for each segment
`j`. -/
theorem linearDemand_theorem1_on_positiveRegion {N M : Type*} [Fintype N] [Nonempty N]
    [Fintype M] [Nonempty M]
    {u a : M → N → ℝ} {B : M → Matrix N N ℝ} {θ : M → ℝ} {f : N → ℝ}
    (hf : ∀ i, 0 < f i) (hθ : ∀ j, 0 ≤ θ j)
    (hB : ∀ j, (B j).PosDef) (hZ : ∀ j, (B j).IsZMatrix)
    (hu : ∀ j i, 0 < u j i) (ha : ∀ j, a j = B j *ᵥ u j)
    (hfB : ∀ j i, 0 ≤ (B j *ᵥ f) i)
    (hqmax_mem : ∀ j,
      (fun i ↦ maxPriceRatio (fun m ↦ (1 / 2 : ℝ) • u m) f * f i) ∈
        positiveDemandRegion (a j) (B j)) :
    let pBar : M → N → ℝ := fun j ↦ (1 / 2 : ℝ) • u j
    optPersonalizedProfit (rawLinearSegmentDemand a B) θ ≤
      singleFactorBoundFactor pBar f *
        singleFactorProfit (rawLinearSegmentDemand a B) θ f := by
  intro pBar
  set d := rawLinearSegmentDemand a B
  set qmin := minPriceRatio pBar f
  set qmax := maxPriceRatio pBar f
  set Rf := singleFactorProfit d θ f
  have hpBar_pos : ∀ j i, 0 < pBar j i := fun j i ↦ mul_pos (by norm_num) (hu j i)
  have hpBar_nn : ∀ j, pBar j ∈ nonnegPriceSet N := fun j i ↦ (hpBar_pos j i).le
  have hmax :=
    (optPersonalizedProfit_rawLinearSegmentDemand θ hB (fun j i ↦ (hu j i).le) ha).1
  have hbdd : BddAbove ((fun q : ℝ ↦ aggregateProfit d θ (fun i ↦ q * f i)) '' Ioi 0) := by
    refine ⟨∑ j : M, θ j * ((1 / 4) * (u j ⬝ᵥ (B j *ᵥ u j))), ?_⟩
    rintro _ ⟨q, _, rfl⟩
    dsimp only
    rw [aggregateProfit_def]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hθ j)
    rw [segmentProfit_rawLinearSegmentDemand]
    exact (dotProduct_linearDemand_le_half_smul (hB j) (ha j) _).1
  have hqmin_pos : 0 < qmin := minPriceRatio_pos hpBar_pos hf
  have hqminmax : qmin ≤ qmax := minPriceRatio_le_maxPriceRatio pBar f
  have hqmax_pos : 0 < qmax := hqmin_pos.trans_le hqminmax
  have hmem_of_le : ∀ {q : ℝ}, 0 ≤ q → q ≤ qmax →
      ∀ j, (fun i ↦ q * f i) ∈ positiveDemandRegion (a j) (B j) := by
    intro q hq0 hqqmax j
    refine ⟨fun i ↦ mul_nonneg hq0 (hf i).le, fun i ↦ ?_⟩
    have hend : 0 ≤ a j i - (B j *ᵥ fun k ↦ qmax * f k) i := (hqmax_mem j).2 i
    have hscale : ∀ c : ℝ, (B j *ᵥ fun k ↦ c * f k) i = c * (B j *ᵥ f) i := fun c ↦ by
      change (B j *ᵥ (c • f)) i = c * (B j *ᵥ f) i
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [linearDemand_apply, hscale q]
    rw [hscale qmax] at hend
    have hle_mul : q * (B j *ᵥ f) i ≤ qmax * (B j *ᵥ f) i :=
      mul_le_mul_of_nonneg_right hqqmax (hfB j i)
    linarith
  have hA1_on : ∀ {q : ℝ}, 0 ≤ q → q ≤ qmax →
      filteredDemand d pBar θ f q ≤ factorDemand d θ f q := fun hq0 hqle ↦
    linearDemand_A1_on_positiveRegion (fun i ↦ (hf i).le) hθ
      (fun j ↦ isSymm_of_posDef (hB j)) hZ hfB hpBar_nn hq0 (hmem_of_le hq0 hqle)
  rw [optPersonalizedProfit_eq_qmin_mul_add_integral θ hf hpBar_nn hmax]
  have hterm₁ : qmin * filteredDemand d pBar θ f qmin ≤ Rf := by
    calc qmin * filteredDemand d pBar θ f qmin
        ≤ qmin * factorDemand d θ f qmin :=
          mul_le_mul_of_nonneg_left (hA1_on hqmin_pos.le hqminmax) hqmin_pos.le
      _ = aggregateProfit d θ (fun i ↦ qmin * f i) :=
          (aggregateProfit_smul_eq_mul_factorDemand d θ f qmin).symm
      _ ≤ Rf := aggregateProfit_smul_le_singleFactorProfit hbdd hqmin_pos
  have hint_G : IntervalIntegrable (filteredDemand d pBar θ f)
      MeasureTheory.volume qmin qmax := by
    have hstep_int : ∀ c : ℝ, IntervalIntegrable
        (fun q : ℝ ↦ if q ≤ c then (1 : ℝ) else 0) MeasureTheory.volume qmin qmax := by
      intro c
      rcases le_total qmax c with hbc | hcb
      · refine (intervalIntegrable_const (c := (1 : ℝ))).congr fun q hq ↦ ?_
        rw [Set.uIoc_of_le hqminmax] at hq
        split_ifs with hqc
        · rfl
        · exact absurd (hq.2.trans hbc) hqc
      · rcases le_total c qmin with hca | hac
        · refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun q hq ↦ ?_
          rw [Set.uIoc_of_le hqminmax] at hq
          split_ifs with hqc
          · exact absurd (hqc.trans hca) (not_le.mpr hq.1)
          · rfl
        · have h1 : IntervalIntegrable
              (fun q : ℝ ↦ if q ≤ c then (1 : ℝ) else 0) MeasureTheory.volume qmin c := by
            refine (intervalIntegrable_const (c := (1 : ℝ))).congr fun q hq ↦ ?_
            rw [Set.uIoc_of_le hac] at hq
            split_ifs with hqc
            · rfl
            · exact absurd hq.2 hqc
          have h2 : IntervalIntegrable
              (fun q : ℝ ↦ if q ≤ c then (1 : ℝ) else 0) MeasureTheory.volume c qmax := by
            refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun q hq ↦ ?_
            rw [Set.uIoc_of_le hcb] at hq
            split_ifs with hqc
            · exact absurd hqc (not_le.mpr hq.1)
            · rfl
          exact h1.trans h2
    convert IntervalIntegrable.sum (Finset.univ : Finset M) fun j _ ↦
      (IntervalIntegrable.sum (Finset.univ : Finset N) fun i _ ↦
        (hstep_int (pBar j i / f i)).const_mul (f i * d j i (pBar j))).const_mul (θ j)
    ext q
    simp [filteredDemand_def, filteredSegmentDemand_def, filterIndicator_def]
  have hzero_notMem : (0 : ℝ) ∉ Set.uIcc qmin qmax := by
    rw [Set.uIcc_of_le hqminmax]
    exact fun h ↦ not_lt.mpr h.1 hqmin_pos
  have hint_inv : IntervalIntegrable (fun q : ℝ ↦ Rf / q)
      MeasureTheory.volume qmin qmax :=
    (continuousOn_const.div continuousOn_id
      fun q hq hq0 ↦ hzero_notMem (hq0 ▸ hq)).intervalIntegrable
  have hmono : ∀ q ∈ Set.Icc qmin qmax, filteredDemand d pBar θ f q ≤ Rf / q := by
    intro q hq
    have hq_pos : 0 < q := hqmin_pos.trans_le hq.1
    rw [le_div_iff₀ hq_pos]
    calc filteredDemand d pBar θ f q * q
        = q * filteredDemand d pBar θ f q := mul_comm _ _
      _ ≤ q * factorDemand d θ f q :=
          mul_le_mul_of_nonneg_left (hA1_on hq_pos.le hq.2) hq_pos.le
      _ = aggregateProfit d θ (fun i ↦ q * f i) :=
          (aggregateProfit_smul_eq_mul_factorDemand d θ f q).symm
      _ ≤ Rf := aggregateProfit_smul_le_singleFactorProfit hbdd hq_pos
  have hint_le :
      (∫ q in qmin..qmax, filteredDemand d pBar θ f q) ≤
        Rf * Real.log (qmax / qmin) := by
    have hpos_uIcc : ∀ x ∈ Set.uIcc qmin qmax, 0 < x := fun x hx ↦ by
      rw [Set.uIcc_of_le hqminmax] at hx
      exact hqmin_pos.trans_le hx.1
    have hlog_int : (∫ x in qmin..qmax, x⁻¹) = Real.log (qmax / qmin) := by
      have hderiv : ∀ x ∈ Set.uIcc qmin qmax, HasDerivAt Real.log x⁻¹ x :=
        fun x hx ↦ Real.hasDerivAt_log (hpos_uIcc x hx).ne'
      have hint_x : IntervalIntegrable (fun x : ℝ ↦ x⁻¹)
          MeasureTheory.volume qmin qmax :=
        (continuousOn_inv₀.mono fun x hx h0 ↦
          (hpos_uIcc x hx).ne' (Set.mem_singleton_iff.mp h0)).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_x,
        Real.log_div hqmax_pos.ne' hqmin_pos.ne']
    calc (∫ q in qmin..qmax, filteredDemand d pBar θ f q)
        ≤ ∫ q in qmin..qmax, Rf / q :=
          intervalIntegral.integral_mono_on hqminmax hint_G hint_inv hmono
      _ = Rf * ∫ q in qmin..qmax, q⁻¹ := by
          simp_rw [div_eq_mul_inv]
          exact intervalIntegral.integral_const_mul Rf _
      _ = Rf * Real.log (qmax / qmin) := by rw [hlog_int]
  rw [singleFactorBoundFactor_def, priceRatioSpread_def]
  linarith

/-- Concrete `2 × 2` symmetric positive-definite nonsingular M-matrix `B` with strictly positive
inverse `B⁻¹ > 0` and positive factor `f = ![1, 10] > 0` for which `(B *ᵥ f) 0 = -8 < 0` and
`IsAggregateMonotoneAlong` fails. -/
theorem exists_isNonsingularMMatrix_mulVec_neg :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (f : Fin 2 → ℝ),
      B.IsSymm ∧ B.PosDef ∧ B.IsNonsingularMMatrix ∧ B.IsMMatrix ∧
        (∀ i j, 0 < B⁻¹ i j) ∧ (∀ i, 0 < f i) ∧
        (B *ᵥ f) 0 = -8 ∧
        ∀ a : Fin 2 → ℝ, ¬ IsAggregateMonotoneAlong (fun i p ↦ linearDemand a B p i) f := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else -1
  let f : Fin 2 → ℝ := ![1, 10]
  have hSymm : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hB : B.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
      fun x hx ↦ ?_
    change 0 < x ⬝ᵥ (B *ᵥ x)
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hx
      ext i
      fin_cases i <;> simp [h0]
    have hcalc : x ⬝ᵥ (B *ᵥ x) = (x 0 - x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, B, Matrix.of_apply,
        ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one]
      ring
    rw [hcalc]
    rcases hx_ne with hx0 | hx1
    · positivity
    · positivity
  have hZ : B.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [B]
    · simp [B]
    · exact absurd rfl hij
  have hM : B.IsNonsingularMMatrix :=
    Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ, isPMatrix_of_posDef_real hB⟩
  let Binv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (2 / 3 : ℝ) else 1 / 3
  have hmul : B * Binv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [B, Binv] <;> norm_num
  have hinv_eq : B⁻¹ = Binv := Matrix.inv_eq_right_inv hmul
  have hinv_pos : ∀ i j, 0 < B⁻¹ i j := by
    intro i j
    rw [hinv_eq]
    fin_cases i <;> fin_cases j <;> simp [Binv]
  have hf_pos : ∀ i, 0 < f i := by
    intro i
    fin_cases i <;> simp [f]
  have hBf0 : (B *ᵥ f) 0 = -8 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, B, f, Matrix.of_apply, ↓reduceIte,
      Fin.isValue, zero_ne_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨B, f, hSymm, hB, hM, hM.isMMatrix, hinv_pos, hf_pos, hBf0, fun a hP2 ↦ ?_⟩
  have h0 := (linearDemand_isAggregateMonotoneAlong_iff a B f).mp hP2 0
  rw [hSymm.eq, hBf0] at h0
  linarith

/-- Even for `B = 1` (`2 × 2` identity, a symmetric positive-definite nonsingular M-matrix) and a
single market segment `M = Fin 1` with `u = ![100, 1] > 0`, `a = B *ᵥ u > 0`, `f = ![1, 10] > 0`,
and `B *ᵥ f > 0`, the raw unconstrained single-factor profit `singleFactorProfit` violates
`optPersonalizedProfit ≤ singleFactorBoundFactor * singleFactorProfit` (`2500.25 > 8 * 30`). -/
theorem exists_rawLinearDemand_violates_theorem1 :
    let B : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let u : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![100, 1]
    let a : Fin 1 → Fin 2 → ℝ := fun j ↦ B j *ᵥ u j
    let θ : Fin 1 → ℝ := fun _ ↦ 1
    let f : Fin 2 → ℝ := ![1, 10]
    let pBar : Fin 1 → Fin 2 → ℝ := fun j ↦ (1 / 2 : ℝ) • u j
    let dRaw := rawLinearSegmentDemand a B
    (∀ j, (B j).IsSymm ∧ (B j).PosDef ∧ (B j).IsNonsingularMMatrix) ∧
      (∀ j i, 0 < u j i ∧ 0 < a j i ∧ 0 < (B j *ᵥ f) i) ∧
      (∀ i, 0 < f i) ∧
      optPersonalizedProfit dRaw θ = 10001 / 4 ∧
      singleFactorBoundFactor pBar f < 8 ∧
      singleFactorProfit dRaw θ f ≤ 30 ∧
      singleFactorBoundFactor pBar f * singleFactorProfit dRaw θ f <
        optPersonalizedProfit dRaw θ := by
  intro B u a θ f pBar dRaw
  have hBM : ∀ j, (B j).IsSymm ∧ (B j).PosDef ∧ (B j).IsNonsingularMMatrix := fun _ ↦ by
    have hpd1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (Matrix.isHermitian_iff_isSymm.mpr Matrix.isSymm_one) fun x hx ↦ ?_
      rw [Matrix.one_mulVec]
      change 0 < x ⬝ᵥ x
      simp only [dotProduct, Fin.sum_univ_two]
      have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hx (funext fun i ↦ by fin_cases i <;> simp [h0])
      rcases hx_ne with hx0 | hx1
      · have hpos : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
        linarith [mul_self_nonneg (x 1)]
      · have hpos : 0 < x 1 * x 1 := mul_self_pos.mpr hx1
        linarith [mul_self_nonneg (x 0)]
    refine ⟨Matrix.isSymm_one, hpd1, ?_⟩
    have hZ1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsZMatrix := by
      rw [← Matrix.diagonal_one]
      exact Matrix.isZMatrix_diagonal 1
    exact Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨hZ1, Matrix.isPMatrix_one⟩
  have hf_pos : ∀ i, 0 < f i := fun i ↦ by fin_cases i <;> simp [f]
  have hua_pos : ∀ j i, 0 < u j i ∧ 0 < a j i ∧ 0 < (B j *ᵥ f) i := by
    intro j i
    fin_cases j
    fin_cases i <;> simp [u, a, B, f]
  have hRbar : optPersonalizedProfit dRaw θ = 10001 / 4 := by
    rw [(optPersonalizedProfit_rawLinearSegmentDemand θ
      (fun j ↦ (hBM j).2.1) (fun j i ↦ (hua_pos j i).1.le) (fun _ ↦ rfl)).2]
    simp [θ, u, B, dotProduct, Fin.sum_univ_two]
    norm_num
  have hpBar_pos : ∀ j i, 0 < pBar j i := fun j i ↦
    mul_pos (by norm_num) (hua_pos j i).1
  have hspread_le : priceRatioSpread pBar f ≤ 1000 := by
    have hqmin_ge : (1 / 20 : ℝ) ≤ minPriceRatio pBar f := by
      refine (Finset.le_inf'_iff _ _).mpr ?_
      rintro ⟨j, i⟩ _
      fin_cases j
      fin_cases i <;> simp [pBar, u, f] <;> norm_num
    have hqmax_le : maxPriceRatio pBar f ≤ 50 := by
      refine Finset.sup'_le _ _ ?_
      rintro ⟨j, i⟩ _
      fin_cases j
      fin_cases i <;> simp [pBar, u, f] <;> norm_num
    have hqmin_pos : 0 < minPriceRatio pBar f := minPriceRatio_pos hpBar_pos hf_pos
    rw [priceRatioSpread_def]
    calc maxPriceRatio pBar f / minPriceRatio pBar f
        ≤ 50 / minPriceRatio pBar f := div_le_div_of_nonneg_right hqmax_le hqmin_pos.le
      _ ≤ 50 / (1 / 20 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqmin_ge
      _ = 1000 := by norm_num
  have hlog1000 : Real.log 1000 < 7 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h41_base : (41 / 40 : ℝ) < Real.exp (1 / 40) := by
      have h1 := Real.add_one_lt_exp (by norm_num : (1 / 40 : ℝ) ≠ 0)
      linarith
    have h41 : (41 / 40 : ℝ) ^ 250 < (Real.exp (1 / 40)) ^ 250 :=
      pow_lt_pow_left₀ h41_base (by norm_num) (by norm_num)
    have h41_30 : (41 / 40 : ℝ) ^ 30 < (Real.exp (1 / 40)) ^ 30 :=
      pow_lt_pow_left₀ h41_base (by norm_num) (by norm_num)
    have hprod : (1000 : ℝ) < (41 / 40 : ℝ) ^ 250 * (41 / 40 : ℝ) ^ 30 := by norm_num
    have hexp_sum :
        (Real.exp (1 / 40)) ^ 250 * (Real.exp (1 / 40)) ^ 30 = Real.exp 7 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    calc (1000 : ℝ)
        < (41 / 40 : ℝ) ^ 250 * (41 / 40 : ℝ) ^ 30 := hprod
      _ < (Real.exp (1 / 40)) ^ 250 * (Real.exp (1 / 40)) ^ 30 :=
          mul_lt_mul'' h41 h41_30 (by positivity) (by positivity)
      _ = Real.exp 7 := hexp_sum
  have hbeta_lt : singleFactorBoundFactor pBar f < 8 := by
    have hspread_pos : 0 < priceRatioSpread pBar f :=
      lt_of_lt_of_le zero_lt_one (one_le_priceRatioSpread hpBar_pos hf_pos)
    have hlog_le : Real.log (priceRatioSpread pBar f) ≤ Real.log 1000 :=
      Real.log_le_log hspread_pos hspread_le
    rw [singleFactorBoundFactor_def]
    linarith
  have hRf_le : singleFactorProfit dRaw θ f ≤ 30 := by
    rw [singleFactorProfit_def]
    refine csSup_le ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) ?_
    rintro _ ⟨q, _, rfl⟩
    dsimp only
    have hq_val : aggregateProfit dRaw θ (fun i ↦ q * f i) = 110 * q - 101 * q ^ 2 := by
      simp [aggregateProfit_def, segmentProfit_def, dRaw, rawLinearSegmentDemand_def,
        linearDemand_apply, θ, a, B, u, f, Fin.sum_univ_two]
      ring
    rw [hq_val]
    have hsq : 0 ≤ 101 * (q - 55 / 101) ^ 2 := by positivity
    nlinarith
  have hbeta_pos : 0 < singleFactorBoundFactor pBar f :=
    lt_of_lt_of_le zero_lt_one (one_le_singleFactorBoundFactor hpBar_pos hf_pos)
  have hviol :
      singleFactorBoundFactor pBar f * singleFactorProfit dRaw θ f <
        optPersonalizedProfit dRaw θ := by
    rw [hRbar]
    have h1 : singleFactorBoundFactor pBar f * singleFactorProfit dRaw θ f ≤
        singleFactorBoundFactor pBar f * 30 :=
      mul_le_mul_of_nonneg_left hRf_le hbeta_pos.le
    linarith
  exact ⟨hBM, hua_pos, hf_pos, hRbar, hbeta_lt, hRf_le, hviol⟩

end LinearSubstitutesAndErrata

end Papers.arxiv_2102_03038
