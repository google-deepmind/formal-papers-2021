module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Liu, "Estimating the Arc Length of the
   Optimal ROC Curve and Lower Bounding the Maximal AUC", arXiv:2110.09651v3,
   https://arxiv.org/abs/2110.09651. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Empirical RKHS Objective, Existence, and Derivatives for Arc-Length Estimation

Formalizes Section 4.2 (`\label{eq:obj_rkhs}`) of Song Liu, *Estimating the Arc Length of the
Optimal ROC Curve and Lower Bounding the Maximal AUC* (`arXiv:2110.09651v3`,
`neurips_2022.tex`): the empirical arc-length loss, constrained
feasible set, regularized objective, convexity and strict convexity, unique existence and
representer property of the estimator, and Fréchet gradient and Hessian operator.

## Main declarations

- `Papers.«arxiv-2110.09651»`: `empiricalArcLoss`, `regArcObj`, `arcFeasibleSet`,
  `convexOn_empiricalArcLoss_arcFeasibleSet`, `strongConvexOn_regArcObj_arcFeasibleSet`,
  `strictConvexOn_regArcObj_arcFeasibleSet`, `existsUnique_isMinOn_regArcObj`,
  `empiricalArcEstimator`, `empiricalArcEstimator_spec`, `empiricalArcEstimator_eq_of_isMinOn`,
  `empiricalArcEstimator_mem_sampleSubspace`, `empiricalArcEstimator_kerFun_mem_sampleSubspace`,
  `gradEmpiricalArcLoss`, `hasFDerivAt_empiricalArcLoss`, `hasGradientAt_empiricalArcLoss`,
  `empHessianOp`, `hasFDerivAt_gradEmpiricalArcLoss`, `isSelfAdjoint_empHessianOp`,
  `isPositive_empHessianOp`.

## Source correspondence

`neurips_2022.tex`: Sec. 4.2 (`sec.losses`, `eq.sample.obj`,
`eq:obj_rkhs`).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2110_09651

section EmpiricalDefinitions

variable {𝒳 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Empirical arc-length loss `ℓ(v)` over positive samples `xPos` and negative samples `xNeg`. -/
noncomputable def empiricalArcLoss {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (v : H) : ℝ :=
  -((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, Real.sin ⟪v, φ (xPos i)⟫_ℝ) -
    ((nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, Real.cos ⟪v, φ (xNeg j)⟫_ℝ)

/-- Unfolding identity for `empiricalArcLoss`. -/
theorem empiricalArcLoss_def {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) : empiricalArcLoss φ xPos xNeg = fun v ↦
      -((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, Real.sin ⟪v, φ (xPos i)⟫_ℝ) -
        ((nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, Real.cos ⟪v, φ (xNeg j)⟫_ℝ) := rfl

@[simp, grind =] theorem empiricalArcLoss_apply {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (v : H) : empiricalArcLoss φ xPos xNeg v =
      -((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, Real.sin ⟪v, φ (xPos i)⟫_ℝ) -
        ((nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, Real.cos ⟪v, φ (xNeg j)⟫_ℝ) := rfl

/-- Regularized empirical RKHS arc-length objective `ℓ(v) + (lam / 2) * ‖v‖ ^ 2`. -/
noncomputable def regArcObj {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (lam : ℝ) (v : H) : ℝ :=
  empiricalArcLoss φ xPos xNeg v + (lam / 2) * ‖v‖ ^ 2

/-- Unfolding identity for `regArcObj`. -/
theorem regArcObj_def {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳)
    (lam : ℝ) : regArcObj φ xPos xNeg lam =
      fun v ↦ empiricalArcLoss φ xPos xNeg v + (lam / 2) * ‖v‖ ^ 2 := rfl

@[simp, grind =] theorem regArcObj_apply {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (lam : ℝ) (v : H) :
    regArcObj φ xPos xNeg lam v = empiricalArcLoss φ xPos xNeg v + (lam / 2) * ‖v‖ ^ 2 := rfl

/-- Sample feasibility set `{v : H | ∀ x ∈ X₊ ∪ X₋, ⟨v, φ x⟩ ∈ [0, π / 2]}`. -/
def arcFeasibleSet {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) :
    Set H := {v : H | (∀ i, ⟪v, φ (xPos i)⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2)) ∧
      (∀ j, ⟪v, φ (xNeg j)⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2))}

/-- Unfolding identity for `arcFeasibleSet`. -/
theorem arcFeasibleSet_def {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) : arcFeasibleSet φ xPos xNeg = {v : H |
      (∀ i, ⟪v, φ (xPos i)⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2)) ∧
      (∀ j, ⟪v, φ (xNeg j)⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2))} := rfl

@[simp, grind =] theorem mem_arcFeasibleSet_iff {nPos nNeg : ℕ} {φ : 𝒳 → H} {xPos : Fin nPos → 𝒳}
    {xNeg : Fin nNeg → 𝒳} {v : H} : v ∈ arcFeasibleSet φ xPos xNeg ↔
      (∀ i, ⟪v, φ (xPos i)⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2)) ∧
      (∀ j, ⟪v, φ (xNeg j)⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2)) := Iff.rfl

/-- Fréchet gradient vector `∇_v ℓ(v)` of `empiricalArcLoss`. -/
noncomputable def gradEmpiricalArcLoss {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (v : H) : H :=
  -((nPos : ℝ)⁻¹ • ∑ i : Fin nPos, Real.cos ⟪v, φ (xPos i)⟫_ℝ • φ (xPos i)) +
    ((nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg, Real.sin ⟪v, φ (xNeg j)⟫_ℝ • φ (xNeg j))

/-- Unfolding identity for `gradEmpiricalArcLoss`. -/
theorem gradEmpiricalArcLoss_def {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) : gradEmpiricalArcLoss φ xPos xNeg = fun v ↦
      -((nPos : ℝ)⁻¹ • ∑ i : Fin nPos, Real.cos ⟪v, φ (xPos i)⟫_ℝ • φ (xPos i)) +
        ((nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg, Real.sin ⟪v, φ (xNeg j)⟫_ℝ • φ (xNeg j)) := rfl

@[simp, grind =] theorem gradEmpiricalArcLoss_apply {nPos nNeg : ℕ} (φ : 𝒳 → H)
    (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) (v : H) : gradEmpiricalArcLoss φ xPos xNeg v =
      -((nPos : ℝ)⁻¹ • ∑ i : Fin nPos, Real.cos ⟪v, φ (xPos i)⟫_ℝ • φ (xPos i)) +
        ((nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg, Real.sin ⟪v, φ (xNeg j)⟫_ℝ • φ (xNeg j)) := rfl

/-- Empirical Hessian operator `∇²_v ℓ(v) : H →L[ℝ] H` of `empiricalArcLoss`. -/
noncomputable def empHessianOp {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (v : H) : H →L[ℝ] H :=
  ((nPos : ℝ)⁻¹ • ∑ i : Fin nPos, Real.sin ⟪v, φ (xPos i)⟫_ℝ •
      InnerProductSpace.rankOne ℝ (φ (xPos i)) (φ (xPos i))) +
    ((nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg, Real.cos ⟪v, φ (xNeg j)⟫_ℝ •
      InnerProductSpace.rankOne ℝ (φ (xNeg j)) (φ (xNeg j)))

/-- Unfolding identity for `empHessianOp`. -/
theorem empHessianOp_def {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) : empHessianOp φ xPos xNeg = fun v ↦
      ((nPos : ℝ)⁻¹ • ∑ i : Fin nPos, Real.sin ⟪v, φ (xPos i)⟫_ℝ •
          InnerProductSpace.rankOne ℝ (φ (xPos i)) (φ (xPos i))) +
        ((nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg, Real.cos ⟪v, φ (xNeg j)⟫_ℝ •
          InnerProductSpace.rankOne ℝ (φ (xNeg j)) (φ (xNeg j))) := rfl

@[simp, grind =] theorem empHessianOp_apply {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (v u : H) : empHessianOp φ xPos xNeg v u =
      (nPos : ℝ)⁻¹ • ∑ i : Fin nPos, (Real.sin ⟪v, φ (xPos i)⟫_ℝ * ⟪φ (xPos i), u⟫_ℝ) • φ (xPos i) +
        (nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg,
          (Real.cos ⟪v, φ (xNeg j)⟫_ℝ * ⟪φ (xNeg j), u⟫_ℝ) • φ (xNeg j) := by
  simp [empHessianOp, smul_smul]

end EmpiricalDefinitions

section RKHSSpecialization

variable {𝒳 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H 𝒳 ℝ]

/-- Specialization of `empiricalArcLoss` to `fun x ↦ RKHS.kerFun H x 1`. -/
theorem empiricalArcLoss_kerFun {nPos nNeg : ℕ} (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳)
    (v : H) : empiricalArcLoss (fun x ↦ RKHS.kerFun H x 1) xPos xNeg v =
      -((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, Real.sin (v (xPos i))) -
        ((nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, Real.cos (v (xNeg j))) := by
  simp [empiricalArcLoss, RKHS.inner_kerFun]
/-- Specialization of `regArcObj` to `fun x ↦ RKHS.kerFun H x 1`. -/
theorem regArcObj_kerFun {nPos nNeg : ℕ} (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳)
    (lam : ℝ) (v : H) : regArcObj (fun x ↦ RKHS.kerFun H x 1) xPos xNeg lam v =
      -((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, Real.sin (v (xPos i))) -
        ((nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, Real.cos (v (xNeg j))) + (lam / 2) * ‖v‖ ^ 2 := by
  simp [regArcObj]
/-- Specialization of `arcFeasibleSet` membership to `fun x ↦ RKHS.kerFun H x 1`. -/
theorem mem_arcFeasibleSet_kerFun_iff {nPos nNeg : ℕ} {xPos : Fin nPos → 𝒳}
    {xNeg : Fin nNeg → 𝒳} {v : H} : v ∈ arcFeasibleSet (fun x ↦ RKHS.kerFun H x 1) xPos xNeg ↔
      (∀ i, v (xPos i) ∈ Set.Icc 0 (Real.pi / 2)) ∧
      (∀ j, v (xNeg j) ∈ Set.Icc 0 (Real.pi / 2)) := by
  simp [mem_arcFeasibleSet_iff, RKHS.inner_kerFun]
end RKHSSpecialization

section ConvexityAndExistence

variable {𝒳 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma convex_inner_Icc (φ : 𝒳 → H) (x : 𝒳) :
    Convex ℝ {v : H | ⟪v, φ x⟫_ℝ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)} := by
  have hL : {v : H | ⟪v, φ x⟫_ℝ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)} =
      (innerSL ℝ (φ x)) ⁻¹' Set.Icc (0 : ℝ) (Real.pi / 2) := by ext v; simp [real_inner_comm]
  exact hL ▸ (convex_Icc _ _).linear_preimage (innerSL ℝ (φ x)).toLinearMap

private lemma arcFeasibleSet_eq_iInter {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) : arcFeasibleSet φ xPos xNeg =
      (⋂ i : Fin nPos, {v : H | ⟪v, φ (xPos i)⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2)}) ∩
        (⋂ j : Fin nNeg, {v : H | ⟪v, φ (xNeg j)⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2)}) := by
  ext v; simp [mem_arcFeasibleSet_iff]

/-- The sample feasibility set `arcFeasibleSet` is convex. -/
theorem convex_arcFeasibleSet {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) : Convex ℝ (arcFeasibleSet φ xPos xNeg) :=
  (arcFeasibleSet_eq_iInter φ xPos xNeg) ▸ (convex_iInter fun i ↦ convex_inner_Icc φ (xPos i)).inter
    (convex_iInter fun j ↦ convex_inner_Icc φ (xNeg j))

/-- The sample feasibility set `arcFeasibleSet` is closed in `H`. -/
theorem closed_arcFeasibleSet {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) : IsClosed (arcFeasibleSet φ xPos xNeg) :=
  (arcFeasibleSet_eq_iInter φ xPos xNeg) ▸
    (isClosed_iInter fun _i ↦ isClosed_Icc.preimage (continuous_id.inner continuous_const)).inter
      (isClosed_iInter fun _j ↦ isClosed_Icc.preimage (continuous_id.inner continuous_const))

/-- The origin `0 : H` always belongs to `arcFeasibleSet`. -/
theorem zero_mem_arcFeasibleSet {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) : (0 : H) ∈ arcFeasibleSet φ xPos xNeg := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp [inner_zero_left, Real.pi_div_two_pos.le]

private lemma convexOn_finset_sum {ι : Type*} {s : Set H} (hs : Convex ℝ s) (u : Finset ι)
    {f : ι → H → ℝ} (hf : ∀ i ∈ u, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun v ↦ ∑ i ∈ u, f i v) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma convexOn_comp_inner_of_Icc {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc (0 : ℝ) (Real.pi / 2)) g)
    {x : 𝒳} (hx : ∀ v ∈ arcFeasibleSet φ xPos xNeg, ⟪v, φ x⟫_ℝ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    ConvexOn ℝ (arcFeasibleSet φ xPos xNeg) (fun v ↦ g ⟪v, φ x⟫_ℝ) := by
  let L : H →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ⟪v, φ x⟫_ℝ
      map_add' := fun u v ↦ inner_add_left u v (φ x)
      map_smul' := fun r v ↦ by simp [inner_smul_left] }
  exact (hg.comp_linearMap L).subset (fun v hv ↦ hx v hv) (convex_arcFeasibleSet φ xPos xNeg)

/-- The empirical arc-length loss `empiricalArcLoss` is convex on `arcFeasibleSet`. -/
theorem convexOn_empiricalArcLoss_arcFeasibleSet {nPos nNeg : ℕ} (φ : 𝒳 → H)
    (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) :
    ConvexOn ℝ (arcFeasibleSet φ xPos xNeg) (empiricalArcLoss φ xPos xNeg) := by
  have hsin_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) (Real.pi / 2)) (fun t ↦ -Real.sin t) :=
    (_root_.strictConcaveOn_sin_Icc.concaveOn.neg).subset
      (Set.Icc_subset_Icc_right (half_le_self Real.pi_pos.le)) (convex_Icc _ _)
  have hcos_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) (Real.pi / 2)) (fun t ↦ -Real.cos t) :=
    (_root_.strictConcaveOn_cos_Icc.concaveOn.neg).subset
      (Set.Icc_subset_Icc_left (neg_nonpos.mpr Real.pi_div_two_pos.le)) (convex_Icc _ _)
  have hsum_pos := (convexOn_finset_sum (convex_arcFeasibleSet φ xPos xNeg) Finset.univ
    fun i _ ↦ convexOn_comp_inner_of_Icc φ xPos xNeg hsin_conv fun v hv ↦ hv.1 i).smul
    (inv_nonneg.mpr (Nat.cast_nonneg nPos))
  have hsum_neg := (convexOn_finset_sum (convex_arcFeasibleSet φ xPos xNeg) Finset.univ
    fun j _ ↦ convexOn_comp_inner_of_Icc φ xPos xNeg hcos_conv fun v hv ↦ hv.2 j).smul
    (inv_nonneg.mpr (Nat.cast_nonneg nNeg))
  have heq : (fun v ↦ (nPos : ℝ)⁻¹ • ∑ i : Fin nPos, -Real.sin ⟪v, φ (xPos i)⟫_ℝ) +
      (fun v ↦ (nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg, -Real.cos ⟪v, φ (xNeg j)⟫_ℝ) =
      empiricalArcLoss φ xPos xNeg := by
    ext v; simp [Finset.sum_neg_distrib, empiricalArcLoss_apply]; ring
  exact heq ▸ hsum_pos.add hsum_neg

/-- For `lam : ℝ`, `regArcObj` is `lam`-strongly convex on `arcFeasibleSet`. -/
theorem strongConvexOn_regArcObj_arcFeasibleSet {nPos nNeg : ℕ} (φ : 𝒳 → H)
    (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) (lam : ℝ) :
    StrongConvexOn (arcFeasibleSet φ xPos xNeg) lam (regArcObj φ xPos xNeg lam) := by
  rw [strongConvexOn_iff_convex]
  convert convexOn_empiricalArcLoss_arcFeasibleSet φ xPos xNeg using 2 with v
  simp [regArcObj_apply]

/-- For `0 < lam`, `regArcObj` is strictly convex on `arcFeasibleSet`. -/
theorem strictConvexOn_regArcObj_arcFeasibleSet {nPos nNeg : ℕ} (φ : 𝒳 → H)
    (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) {lam : ℝ} (hlam : 0 < lam) :
    StrictConvexOn ℝ (arcFeasibleSet φ xPos xNeg) (regArcObj φ xPos xNeg lam) :=
  (strongConvexOn_regArcObj_arcFeasibleSet φ xPos xNeg lam).strictConvexOn hlam

private lemma inv_card_sum_le_one {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, f i ≤ 1) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, f i ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · calc (n : ℝ)⁻¹ * ∑ i, f i ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) := by gcongr; exact hf _
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')

private lemma neg_two_le_empiricalArcLoss {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (v : H) : -2 ≤ empiricalArcLoss φ xPos xNeg v := by
  have h1 := inv_card_sum_le_one (fun i : Fin nPos ↦ Real.sin ⟪v, φ (xPos i)⟫_ℝ)
    fun _ ↦ Real.sin_le_one _
  have h2 := inv_card_sum_le_one (fun j : Fin nNeg ↦ Real.cos ⟪v, φ (xNeg j)⟫_ℝ)
    fun _ ↦ Real.cos_le_one _
  rw [empiricalArcLoss_apply]; linarith

private lemma starProjection_mem_arcFeasibleSet {nPos nNeg : ℕ} (φ : 𝒳 → H)
    (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) (v : H) (hv : v ∈ arcFeasibleSet φ xPos xNeg) :
    let S := Submodule.span ℝ (Set.range (fun i ↦ φ (xPos i)) ∪ Set.range (fun j ↦ φ (xNeg j)))
    have : FiniteDimensional ℝ S :=
      FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).union (Set.finite_range _))
    have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
    S.starProjection v ∈ arcFeasibleSet φ xPos xNeg ∧
      empiricalArcLoss φ xPos xNeg (S.starProjection v) = empiricalArcLoss φ xPos xNeg v := by
  intro S _ _
  have hpos (i : Fin nPos) : ⟪S.starProjection v, φ (xPos i)⟫_ℝ = ⟪v, φ (xPos i)⟫_ℝ := by
    have h := S.starProjection_inner_eq_zero v _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
    rw [inner_sub_left, sub_eq_zero] at h; exact h.symm
  have hneg (j : Fin nNeg) : ⟪S.starProjection v, φ (xNeg j)⟫_ℝ = ⟪v, φ (xNeg j)⟫_ℝ := by
    have h := S.starProjection_inner_eq_zero v _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
    rw [inner_sub_left, sub_eq_zero] at h; exact h.symm
  exact ⟨⟨fun i ↦ hpos i ▸ hv.1 i, fun j ↦ hneg j ▸ hv.2 j⟩,
    by simp only [empiricalArcLoss_apply, hpos, hneg]⟩

/-- **Existence and uniqueness of the empirical RKHS arc-length estimator**: for `0 < lam`,
`regArcObj` admits a unique minimizer on `arcFeasibleSet`. -/
theorem existsUnique_isMinOn_regArcObj {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) {lam : ℝ} (hlam : 0 < lam) :
    ∃! v : H, v ∈ arcFeasibleSet φ xPos xNeg ∧
      IsMinOn (regArcObj φ xPos xNeg lam) (arcFeasibleSet φ xPos xNeg) v := by
  let S : Submodule ℝ H :=
    Submodule.span ℝ (Set.range (fun i ↦ φ (xPos i)) ∪ Set.range (fun j ↦ φ (xNeg j)))
  have hfin : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).union (Set.finite_range _))
  have hcomp : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  let R : ℝ := Real.sqrt (4 / lam)
  let K : Set S := {w : S | (w : H) ∈ arcFeasibleSet φ xPos xNeg ∧ ‖w‖ ≤ R}
  have hK_closed : IsClosed K := by
    have hball : {w : S | ‖w‖ ≤ R} = Metric.closedBall (0 : S) R := by
      ext w; simp [Metric.mem_closedBall, dist_zero_right]
    exact ((closed_arcFeasibleSet φ xPos xNeg).preimage continuous_subtype_val).inter
      (hball ▸ @Metric.isClosed_closedBall S _ 0 R)
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : S) R).of_isClosed_subset hK_closed
    fun w hw ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hw.2
  have h0_K : (0 : S) ∈ K :=
    ⟨zero_mem_arcFeasibleSet φ xPos xNeg, by dsimp [R]; rw [norm_zero]; exact Real.sqrt_nonneg _⟩
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hK_compact.exists_isMinOn ⟨0, h0_K⟩
    (by simp only [Function.comp_def, regArcObj_apply, empiricalArcLoss_apply]; fun_prop :
      Continuous (regArcObj φ xPos xNeg lam ∘ Subtype.val : S → ℝ)).continuousOn
  have hmin : IsMinOn (regArcObj φ xPos xNeg lam) (arcFeasibleSet φ xPos xNeg) (w₀ : H) := by
    intro v hv
    have hv₀_le : regArcObj φ xPos xNeg lam (w₀ : H) ≤ 0 := by
      refine (hw₀_min h0_K).trans ?_
      simp only [Function.comp_apply, ZeroMemClass.coe_zero, regArcObj_apply,
        empiricalArcLoss_apply, inner_zero_left, Real.sin_zero, Finset.sum_const_zero, mul_zero,
        neg_zero, Real.cos_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, zero_sub, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, Left.neg_nonpos_iff]; positivity
    by_cases hle0 : regArcObj φ xPos xNeg lam v ≤ 0
    · obtain ⟨hvS_feas, hvS_loss⟩ := starProjection_mem_arcFeasibleSet φ xPos xNeg v hv
      have hvS_le : regArcObj φ xPos xNeg lam (S.starProjection v) ≤
          regArcObj φ xPos xNeg lam v := by
        rw [regArcObj_apply, regArcObj_apply, hvS_loss]
        have hnorm := S.norm_starProjection_apply_le v; gcongr
      have hvS_norm : ‖(⟨S.starProjection v, S.starProjection_apply_mem v⟩ : S)‖ ≤ R := by
        have hlow := neg_two_le_empiricalArcLoss φ xPos xNeg (S.starProjection v)
        have hreg := hvS_le.trans hle0; rw [regArcObj_apply] at hreg
        have hsq' : ‖S.starProjection v‖ ^ 2 ≤ 4 / lam := le_of_mul_le_mul_left
          (by calc (lam / 2) * ‖S.starProjection v‖ ^ 2 ≤ 2 := by linarith
            _ = (lam / 2) * (4 / lam) := by field_simp [hlam.ne']; norm_num) (half_pos hlam)
        simpa [R, AddSubgroupClass.coe_norm, Real.sqrt_sq (norm_nonneg _)] using
          Real.sqrt_le_sqrt hsq'
      exact (hw₀_min ⟨hvS_feas, hvS_norm⟩).trans hvS_le
    · push Not at hle0; exact hv₀_le.trans hle0.le
  exact ⟨(w₀ : H), ⟨hw₀_mem.1, hmin⟩, fun y ⟨hy, hminy⟩ ↦
    (strictConvexOn_regArcObj_arcFeasibleSet φ xPos xNeg hlam).eq_of_isMinOn
      hminy hmin hy hw₀_mem.1⟩

/-- The unique constrained empirical RKHS arc-length estimator minimizing `regArcObj` over
`arcFeasibleSet` (defaulting to `0` when `lam ≤ 0`). -/
noncomputable def empiricalArcEstimator {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (lam : ℝ) : H :=
  if hlam : 0 < lam then (existsUnique_isMinOn_regArcObj φ xPos xNeg hlam).exists.choose else 0

/-- Unfolding identity for `empiricalArcEstimator`. -/
theorem empiricalArcEstimator_def {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (lam : ℝ) : empiricalArcEstimator φ xPos xNeg lam =
      if hlam : 0 < lam then
        (existsUnique_isMinOn_regArcObj φ xPos xNeg hlam).exists.choose else 0 := rfl

/-- Characterization of `empiricalArcEstimator` for `0 < lam`. -/
theorem empiricalArcEstimator_spec {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) {lam : ℝ} (hlam : 0 < lam) :
    empiricalArcEstimator φ xPos xNeg lam ∈ arcFeasibleSet φ xPos xNeg ∧
      IsMinOn (regArcObj φ xPos xNeg lam) (arcFeasibleSet φ xPos xNeg)
        (empiricalArcEstimator φ xPos xNeg lam) := by
  rw [empiricalArcEstimator_def]; split_ifs
  exact (existsUnique_isMinOn_regArcObj φ xPos xNeg hlam).exists.choose_spec

/-- For `0 < lam`, `empiricalArcEstimator` belongs to `arcFeasibleSet`. -/
theorem empiricalArcEstimator_mem {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) {lam : ℝ} (hlam : 0 < lam) :
    empiricalArcEstimator φ xPos xNeg lam ∈ arcFeasibleSet φ xPos xNeg :=
  (empiricalArcEstimator_spec φ xPos xNeg hlam).1

/-- For `0 < lam`, `empiricalArcEstimator` minimizes `regArcObj` over
`arcFeasibleSet`. -/
theorem isMinOn_empiricalArcEstimator {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) {lam : ℝ} (hlam : 0 < lam) : IsMinOn (regArcObj φ xPos xNeg lam)
      (arcFeasibleSet φ xPos xNeg) (empiricalArcEstimator φ xPos xNeg lam) :=
  (empiricalArcEstimator_spec φ xPos xNeg hlam).2

/-- Any feasible minimizer of `regArcObj` on `arcFeasibleSet` for `0 < lam` equals
`empiricalArcEstimator`. -/
theorem empiricalArcEstimator_eq_of_isMinOn {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) {lam : ℝ} (hlam : 0 < lam) {v : H} (hv : v ∈ arcFeasibleSet φ xPos xNeg)
    (hmin : IsMinOn (regArcObj φ xPos xNeg lam) (arcFeasibleSet φ xPos xNeg) v) :
    v = empiricalArcEstimator φ xPos xNeg lam :=
  (strictConvexOn_regArcObj_arcFeasibleSet φ xPos xNeg hlam).eq_of_isMinOn hmin
    (isMinOn_empiricalArcEstimator φ xPos xNeg hlam) hv (empiricalArcEstimator_mem φ xPos xNeg hlam)

/-- **Representer property for the empirical arc-length estimator**: for `0 < lam`,
`empiricalArcEstimator` lies in the finite-dimensional span of the sample feature vectors. -/
theorem empiricalArcEstimator_mem_sampleSubspace {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) {lam : ℝ} (hlam : 0 < lam) : empiricalArcEstimator φ xPos xNeg lam ∈
      Submodule.span ℝ (Set.range (fun i ↦ φ (xPos i)) ∪ Set.range (fun j ↦ φ (xNeg j))) := by
  let S : Submodule ℝ H :=
    Submodule.span ℝ (Set.range (fun i ↦ φ (xPos i)) ∪ Set.range (fun j ↦ φ (xNeg j)))
  have hfin : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).union (Set.finite_range _))
  have hcomp : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  set vhat := empiricalArcEstimator φ xPos xNeg lam
  by_contra hnot
  obtain ⟨hvS_feas, hvS_loss⟩ :=
    starProjection_mem_arcFeasibleSet φ xPos xNeg vhat (empiricalArcEstimator_mem φ xPos xNeg hlam)
  have hnorm_lt : ‖S.starProjection vhat‖ < ‖vhat‖ := lt_of_le_of_ne
    (S.norm_starProjection_apply_le vhat) fun heq ↦
      hnot ((S.mem_iff_norm_starProjection vhat).mpr heq)
  have hobj_lt : regArcObj φ xPos xNeg lam (S.starProjection vhat) <
      regArcObj φ xPos xNeg lam vhat := by
    rw [regArcObj_apply, regArcObj_apply, hvS_loss]
    linarith [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hnorm_lt (norm_nonneg _) two_ne_zero)
      (half_pos hlam)]
  exact hobj_lt.not_ge ((isMinOn_empiricalArcEstimator φ xPos xNeg hlam) hvS_feas)

/-- Representer specialization for an `RKHS ℝ H 𝒳 ℝ`. -/
theorem empiricalArcEstimator_kerFun_mem_sampleSubspace [CompleteSpace H] [RKHS ℝ H 𝒳 ℝ]
    {nPos nNeg : ℕ} (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) {lam : ℝ} (hlam : 0 < lam) :
    empiricalArcEstimator (fun x ↦ RKHS.kerFun H x 1) xPos xNeg lam ∈
      RKHS.sampleSubspace H (Sum.elim xPos xNeg) := by
  have heq : Set.range (fun i ↦ RKHS.kerFun H (xPos i) 1) ∪
      Set.range (fun j ↦ RKHS.kerFun H (xNeg j) 1) =
      Set.range (fun k ↦ RKHS.kerFun H (Sum.elim xPos xNeg k) 1) := by
    ext y; simp only [Set.mem_union, Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr]
  rw [RKHS.sampleSubspace_def, ← heq]
  exact empiricalArcEstimator_mem_sampleSubspace (fun x ↦ RKHS.kerFun H x 1) xPos xNeg hlam

end ConvexityAndExistence

section Calculus

variable {𝒳 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma hasFDerivAt_inner_const (y v : H) :
    HasFDerivAt (fun w : H ↦ ⟪w, y⟫_ℝ) (innerSL ℝ y) v :=
  (show (fun w : H ↦ ⟪w, y⟫_ℝ) = (innerSL ℝ y : H → ℝ) by ext w; simp [real_inner_comm]) ▸
    (innerSL ℝ y).hasFDerivAt

private lemma hasFDerivAt_sin_inner (y v : H) :
    HasFDerivAt (fun w ↦ Real.sin ⟪w, y⟫_ℝ) (innerSL ℝ (Real.cos ⟪v, y⟫_ℝ • y)) v := by
  have h1 := (Real.hasDerivAt_sin ⟪v, y⟫_ℝ).comp_hasFDerivAt v (hasFDerivAt_inner_const y v)
  rwa [show Real.cos ⟪v, y⟫_ℝ • innerSL ℝ y = innerSL ℝ (Real.cos ⟪v, y⟫_ℝ • y) by
    ext w; simp] at h1

private lemma hasFDerivAt_cos_inner (y v : H) :
    HasFDerivAt (fun w ↦ Real.cos ⟪w, y⟫_ℝ) (innerSL ℝ (-(Real.sin ⟪v, y⟫_ℝ • y))) v := by
  have h1 := (Real.hasDerivAt_cos ⟪v, y⟫_ℝ).comp_hasFDerivAt v (hasFDerivAt_inner_const y v)
  rwa [show -Real.sin ⟪v, y⟫_ℝ • innerSL ℝ y = innerSL ℝ (-(Real.sin ⟪v, y⟫_ℝ • y)) by
    ext w; simp] at h1

/-- Fréchet derivative of `empiricalArcLoss`. -/
theorem hasFDerivAt_empiricalArcLoss {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (v : H) : HasFDerivAt (empiricalArcLoss φ xPos xNeg)
      (innerSL ℝ (gradEmpiricalArcLoss φ xPos xNeg v)) v := by
  have hsum_pos : HasFDerivAt (fun w ↦ -((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, Real.sin ⟪w, φ (xPos i)⟫_ℝ))
      (innerSL ℝ (-((nPos : ℝ)⁻¹ •
        ∑ i : Fin nPos, Real.cos ⟪v, φ (xPos i)⟫_ℝ • φ (xPos i)))) v := by
    convert ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      hasFDerivAt_sin_inner (φ (xPos i)) v).const_mul (nPos : ℝ)⁻¹).neg using 1; ext w; simp
  have hsum_neg : HasFDerivAt (fun w ↦ -((nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, Real.cos ⟪w, φ (xNeg j)⟫_ℝ))
      (innerSL ℝ ((nNeg : ℝ)⁻¹ • ∑ j : Fin nNeg, Real.sin ⟪v, φ (xNeg j)⟫_ℝ • φ (xNeg j))) v := by
    convert ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      hasFDerivAt_cos_inner (φ (xNeg j)) v).const_mul (nNeg : ℝ)⁻¹).neg using 1; ext w; simp
  have htot := hsum_pos.add hsum_neg
  have heq : ((fun w ↦ -((nPos : ℝ)⁻¹ * ∑ i : Fin nPos, Real.sin ⟪w, φ (xPos i)⟫_ℝ)) +
      fun w ↦ -((nNeg : ℝ)⁻¹ * ∑ j : Fin nNeg, Real.cos ⟪w, φ (xNeg j)⟫_ℝ)) =
      empiricalArcLoss φ xPos xNeg := by ext w; simp [empiricalArcLoss_apply, sub_eq_add_neg]
  rw [heq] at htot; convert htot using 1
  ext w; simp only [gradEmpiricalArcLoss_apply, add_apply, innerSL_apply_apply, inner_add_left,
    inner_neg_left]

/-- Gradient of `empiricalArcLoss` in a real Hilbert space. -/
theorem hasGradientAt_empiricalArcLoss [CompleteSpace H] {nPos nNeg : ℕ} (φ : 𝒳 → H)
    (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) (v : H) :
    HasGradientAt (empiricalArcLoss φ xPos xNeg) (gradEmpiricalArcLoss φ xPos xNeg v) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_empiricalArcLoss φ xPos xNeg v using 1; ext w; simp

/-- Pointwise gradient equality for `empiricalArcLoss`. -/
theorem gradient_empiricalArcLoss [CompleteSpace H] {nPos nNeg : ℕ} (φ : 𝒳 → H)
    (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) (v : H) :
    gradient (empiricalArcLoss φ xPos xNeg) v = gradEmpiricalArcLoss φ xPos xNeg v :=
  (hasGradientAt_empiricalArcLoss φ xPos xNeg v).gradient

/-- Gradient of the regularized objective `regArcObj`. -/
theorem hasGradientAt_regArcObj [CompleteSpace H] {nPos nNeg : ℕ} (φ : 𝒳 → H)
    (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) (lam : ℝ) (v : H) :
    HasGradientAt (regArcObj φ xPos xNeg lam) (gradEmpiricalArcLoss φ xPos xNeg v + lam • v) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have htot : HasFDerivAt (regArcObj φ xPos xNeg lam) _ v :=
    (hasFDerivAt_empiricalArcLoss φ xPos xNeg v).add
      ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (lam / 2))
  convert htot using 1; ext w
  simp only [InnerProductSpace.toDual_apply_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, innerSL_apply_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring

/-- Fréchet derivative of `gradEmpiricalArcLoss`, equal to `empHessianOp`. -/
theorem hasFDerivAt_gradEmpiricalArcLoss {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (v : H) :
    HasFDerivAt (gradEmpiricalArcLoss φ xPos xNeg) (empHessianOp φ xPos xNeg v) v := by
  have hcos (i : Fin nPos) : HasFDerivAt (fun w ↦ Real.cos ⟪w, φ (xPos i)⟫_ℝ • φ (xPos i))
      (-(Real.sin ⟪v, φ (xPos i)⟫_ℝ •
        InnerProductSpace.rankOne ℝ (φ (xPos i)) (φ (xPos i)))) v := by
    have h1 := ((Real.hasDerivAt_cos ⟪v, φ (xPos i)⟫_ℝ).comp_hasFDerivAt v
      (hasFDerivAt_inner_const (φ (xPos i)) v)).smul_const (φ (xPos i))
    rwa [show (-Real.sin ⟪v, φ (xPos i)⟫_ℝ • innerSL ℝ (φ (xPos i))).smulRight (φ (xPos i)) =
        -(Real.sin ⟪v, φ (xPos i)⟫_ℝ • InnerProductSpace.rankOne ℝ (φ (xPos i)) (φ (xPos i))) by
      ext w; simp [InnerProductSpace.rankOne_apply, mul_smul]] at h1
  have hsin (j : Fin nNeg) : HasFDerivAt (fun w ↦ Real.sin ⟪w, φ (xNeg j)⟫_ℝ • φ (xNeg j))
      (Real.cos ⟪v, φ (xNeg j)⟫_ℝ • InnerProductSpace.rankOne ℝ (φ (xNeg j)) (φ (xNeg j))) v := by
    have h1 := ((Real.hasDerivAt_sin ⟪v, φ (xNeg j)⟫_ℝ).comp_hasFDerivAt v
      (hasFDerivAt_inner_const (φ (xNeg j)) v)).smul_const (φ (xNeg j))
    rwa [show (Real.cos ⟪v, φ (xNeg j)⟫_ℝ • innerSL ℝ (φ (xNeg j))).smulRight (φ (xNeg j)) =
        Real.cos ⟪v, φ (xNeg j)⟫_ℝ • InnerProductSpace.rankOne ℝ (φ (xNeg j)) (φ (xNeg j)) by
      ext w; simp [InnerProductSpace.rankOne_apply, mul_smul]] at h1
  have hsum_pos : HasFDerivAt (fun w ↦ -((nPos : ℝ)⁻¹ • ∑ i : Fin nPos,
        Real.cos ⟪w, φ (xPos i)⟫_ℝ • φ (xPos i))) ((nPos : ℝ)⁻¹ • ∑ i : Fin nPos,
      Real.sin ⟪v, φ (xPos i)⟫_ℝ • InnerProductSpace.rankOne ℝ (φ (xPos i)) (φ (xPos i))) v := by
    convert ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hcos i).const_smul
      (nPos : ℝ)⁻¹).neg using 1; ext w; simp [Finset.sum_neg_distrib, smul_neg]
  exact hsum_pos.add ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hsin j).const_smul
    (nNeg : ℝ)⁻¹)

private lemma isSymmetric_empHessianOp {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) (v : H) : (empHessianOp φ xPos xNeg v).IsSymmetric := by
  intro u w; change ⟪empHessianOp φ xPos xNeg v u, w⟫_ℝ = ⟪u, empHessianOp φ xPos xNeg v w⟫_ℝ
  simp only [empHessianOp_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_sum, sum_inner, RCLike.conj_to_real]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_comm u (φ (xPos k))]; ring
  · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_comm u (φ (xNeg k))]; ring

/-- The empirical Hessian operator `empHessianOp` is self-adjoint. -/
theorem isSelfAdjoint_empHessianOp [CompleteSpace H] {nPos nNeg : ℕ} (φ : 𝒳 → H)
    (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) (v : H) :
    IsSelfAdjoint (empHessianOp φ xPos xNeg v) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_empHessianOp φ xPos xNeg v)

/-- When `v ∈ arcFeasibleSet φ xPos xNeg`, `empHessianOp` is positive. -/
theorem isPositive_empHessianOp {nPos nNeg : ℕ} (φ : 𝒳 → H) (xPos : Fin nPos → 𝒳)
    (xNeg : Fin nNeg → 𝒳) {v : H} (hv : v ∈ arcFeasibleSet φ xPos xNeg) :
    (empHessianOp φ xPos xNeg v).IsPositive := by
  refine ⟨isSymmetric_empHessianOp φ xPos xNeg v, fun u ↦ ?_⟩
  change 0 ≤ RCLike.re ⟪empHessianOp φ xPos xNeg v u, u⟫_ℝ
  simp only [RCLike.re_to_real, empHessianOp_apply, inner_add_left, inner_smul_left, sum_inner,
    RCLike.conj_to_real]
  refine add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ ?_))
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ ↦ ?_))
  · rw [mul_assoc, ← sq]; exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hv.1 i).1
      ((hv.1 i).2.trans (half_le_self Real.pi_pos.le))) (sq_nonneg _)
  · rw [mul_assoc, ← sq]; exact mul_nonneg (Real.cos_nonneg_of_mem_Icc
      ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans (hv.2 j).1, (hv.2 j).2⟩) (sq_nonneg _)

end Calculus

end Papers.arxiv_2110_09651
