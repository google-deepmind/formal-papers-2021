module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Bërdëllima, Gabriele Steidl, "On
   α-Firmly Nonexpansive Operators in r-Uniformly Convex Spaces", arXiv:2104.05304v3,
   https://arxiv.org/abs/2104.05304, DOI: https://doi.org/10.1007/s00025-021-01481-8. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Operator Classes and Finite Combinators (`arXiv:2104.05304v3`)

This module defines the operator classes, finite operator combinators, and asymptotic regularity
predicates studied in Arian Bërdëllima and Gabriele Steidl, *On $\alpha$-Firmly Nonexpansive
Operators in $r$-Uniformly Convex Spaces* (`arXiv:2104.05304v3`):

1. Pointwise-on-$D \times E$ and global $\alpha$-firmly nonexpansive operators
   (`IsAlphaFirmlyNonexpansiveOn`, `IsAlphaFirmlyNonexpansive`), monotonicity in the parameter
   $\alpha$, and $1$-Lipschitz nonexpansivity.
2. Bruck's ray functional $\varphi(w; T, x, y)$ (`bruckPhi`), $w$-firmly nonexpansive operators
   (`IsWFirmlyNonexpansive`), and Bruck firmly nonexpansive operators
   (`IsBruckFirmlyNonexpansive`).
3. $\alpha$-averaged operators (`IsAlphaAveraged`), their $1$-Lipschitz property, uniqueness of the
   averaged companion, and coincidence of fixed-point sets (`fixedPoints_eq_of_averaged`).
4. Quasi $\alpha$-firmly nonexpansive operators (`IsQuasiAlphaFirmlyNonexpansive`) and quasi
   nonexpansive operators with nonempty fixed-point set (`IsQuasiNonexpansiveWithFix`), together
   with the simplified fixed-point inequality characterization and monotonicity/implication bridges.
5. Pointwise and global asymptotic regularity (`IsAsymptoticallyRegularAt`,
   `IsAsymptoticallyRegular`).
6. Finite convex combinations (`operatorConvComb`) and ordered finite compositions
   $T_{n-1} \circ \cdots \circ T_0$ (`operatorFinComp`), including small-$n$ evaluations,
   constant-operator iteration, telescoping residual identities, and fixed-point inclusions.

## Main declarations

* `Papers.arxiv_2104_05304.IsAlphaFirmlyNonexpansiveOn`,
  `Papers.arxiv_2104_05304.IsAlphaFirmlyNonexpansive`,
  `Papers.arxiv_2104_05304.isAlphaFirmlyNonexpansiveOn_univ_iff`,
  `Papers.arxiv_2104_05304.IsAlphaFirmlyNonexpansiveOn.mono_alpha`,
  `Papers.arxiv_2104_05304.IsAlphaFirmlyNonexpansive.mono_alpha`,
  `Papers.arxiv_2104_05304.IsAlphaFirmlyNonexpansive.lipschitzWith_one`.
* `Papers.arxiv_2104_05304.bruckPhi`, `Papers.arxiv_2104_05304.bruckPhi_zero`,
  `Papers.arxiv_2104_05304.bruckPhi_one`, `Papers.arxiv_2104_05304.IsWFirmlyNonexpansive`,
  `Papers.arxiv_2104_05304.IsBruckFirmlyNonexpansive`,
  `Papers.arxiv_2104_05304.IsBruckFirmlyNonexpansive.lipschitzWith_one`.
* `Papers.arxiv_2104_05304.IsAlphaAveraged`,
  `Papers.arxiv_2104_05304.IsAlphaAveraged.lipschitzWith_one`,
  `Papers.arxiv_2104_05304.eq_of_averaged_representation`,
  `Papers.arxiv_2104_05304.fixedPoints_eq_of_averaged`.
* `Papers.arxiv_2104_05304.IsQuasiAlphaFirmlyNonexpansive`,
  `Papers.arxiv_2104_05304.isQuasiAlphaFirmlyNonexpansive_iff_sub_fixedPt`,
  `Papers.arxiv_2104_05304.IsQuasiNonexpansiveWithFix`,
  `Papers.arxiv_2104_05304.IsQuasiAlphaFirmlyNonexpansive.isQuasiNonexpansiveWithFix`,
  `Papers.arxiv_2104_05304.IsAlphaFirmlyNonexpansive.isQuasiAlphaFirmlyNonexpansive`,
  `Papers.arxiv_2104_05304.IsQuasiAlphaFirmlyNonexpansive.mono_alpha`.
* `Papers.arxiv_2104_05304.IsAsymptoticallyRegularAt`,
  `Papers.arxiv_2104_05304.IsAsymptoticallyRegular`.
* `Papers.arxiv_2104_05304.operatorConvComb`, `Papers.arxiv_2104_05304.operatorFinComp`,
  `Papers.arxiv_2104_05304.operatorFinComp_zero`, `Papers.arxiv_2104_05304.operatorFinComp_one`,
  `Papers.arxiv_2104_05304.operatorFinComp_succ_last`,
  `Papers.arxiv_2104_05304.operatorFinComp_two`,
  `Papers.arxiv_2104_05304.sub_operatorFinComp_apply`,
  `Papers.arxiv_2104_05304.sub_operatorFinComp_eq_sum_id_sub`.

## Source correspondence

* `fne_Berdellima--Steidl.tex`:
  - Section 3, `\label{eq:firm1}` (lines 321–331):
    `IsAlphaFirmlyNonexpansiveOn`, `IsAlphaFirmlyNonexpansive`,
    `IsAlphaFirmlyNonexpansive.mono_alpha`, `IsAlphaFirmlyNonexpansive.lipschitzWith_one`.
  - Remark 3.1, `\label{eq:Bruck}` (lines 334–356):
    `bruckPhi`, `IsWFirmlyNonexpansive`, `IsBruckFirmlyNonexpansive`.
  - Section 3, `\label{eq:avg}` (lines 470–474): `IsAlphaAveraged`,
    `IsAlphaAveraged.lipschitzWith_one`, `fixedPoints_eq_of_averaged`.
  - Section 4, `\label{eq:quasi}` (lines 594–609):
    `IsQuasiAlphaFirmlyNonexpansive`, `isQuasiAlphaFirmlyNonexpansive_iff_sub_fixedPt`,
    `IsQuasiNonexpansiveWithFix`.
  - Section 5 (`\label{s:fixedpoint}`, lines 720–724):
    `IsAsymptoticallyRegularAt`, `IsAsymptoticallyRegular`.
  - Sections 3, 4 & 6 finite operator combinators (lines 397–408, 456, 637–700, 1098):
    `operatorConvComb`, `operatorFinComp`, `sub_operatorFinComp_apply`,
    `sub_operatorFinComp_eq_sum_id_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_05304

open Filter Real Set
open scoped Topology

/-! ### $\alpha$-firmly nonexpansive operators -/

section AlphaFirmlyNonexpansive

variable {X : Type*} [SeminormedAddCommGroup X]

/-- An operator `T : X → X` on a seminormed group is **$\alpha$-firmly nonexpansive on `D × E`**
(with exponent `r` and convexity constant `c`) if `α ∈ (0, 1)` and for all `x ∈ D` and `y ∈ E`,
`‖T x - T y‖ ^ r ≤ ‖x - y‖ ^ r - c / 2 * ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ r`. -/
def IsAlphaFirmlyNonexpansiveOn (r c α : ℝ) (D E : Set X) (T : X → X) : Prop :=
  α ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ x ∈ D, ∀ y ∈ E,
      ‖T x - T y‖ ^ r ≤ ‖x - y‖ ^ r - c / 2 * ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ r

/-- Definitional formula for `IsAlphaFirmlyNonexpansiveOn`. -/
theorem isAlphaFirmlyNonexpansiveOn_def (r c α : ℝ) (D E : Set X) (T : X → X) :
    IsAlphaFirmlyNonexpansiveOn r c α D E T =
      (α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ x ∈ D, ∀ y ∈ E,
          ‖T x - T y‖ ^ r ≤
            ‖x - y‖ ^ r - c / 2 * ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ r) := by rfl

/-- Unfolding characterization of `IsAlphaFirmlyNonexpansiveOn`. -/
@[grind =]
theorem isAlphaFirmlyNonexpansiveOn_iff {r c α : ℝ} {D E : Set X} {T : X → X} :
    IsAlphaFirmlyNonexpansiveOn r c α D E T ↔
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ x ∈ D, ∀ y ∈ E,
          ‖T x - T y‖ ^ r ≤
            ‖x - y‖ ^ r - c / 2 * ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ r := Iff.rfl

/-- An operator `T : X → X` on a seminormed group is **$\alpha$-firmly nonexpansive**
(with exponent `r` and convexity constant `c`) if `α ∈ (0, 1)` and for all `x, y : X`,
`‖T x - T y‖ ^ r ≤ ‖x - y‖ ^ r - c / 2 * ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ r`. -/
def IsAlphaFirmlyNonexpansive (r c α : ℝ) (T : X → X) : Prop :=
  α ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ x y : X,
      ‖T x - T y‖ ^ r ≤ ‖x - y‖ ^ r - c / 2 * ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ r

/-- Definitional formula for `IsAlphaFirmlyNonexpansive`. -/
theorem isAlphaFirmlyNonexpansive_def (r c α : ℝ) (T : X → X) :
    IsAlphaFirmlyNonexpansive r c α T =
      (α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ x y : X,
          ‖T x - T y‖ ^ r ≤
            ‖x - y‖ ^ r - c / 2 * ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ r) := by rfl

/-- Unfolding characterization of `IsAlphaFirmlyNonexpansive`. -/
@[simp, grind =]
theorem isAlphaFirmlyNonexpansive_iff {r c α : ℝ} {T : X → X} :
    IsAlphaFirmlyNonexpansive r c α T ↔
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ x y : X,
          ‖T x - T y‖ ^ r ≤
            ‖x - y‖ ^ r - c / 2 * ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ r := Iff.rfl

/-- On `Set.univ × Set.univ`, `IsAlphaFirmlyNonexpansiveOn` coincides with
`IsAlphaFirmlyNonexpansive`. -/
@[simp, grind =]
theorem isAlphaFirmlyNonexpansiveOn_univ_iff {r c α : ℝ} {T : X → X} :
    IsAlphaFirmlyNonexpansiveOn r c α Set.univ Set.univ T ↔
      IsAlphaFirmlyNonexpansive r c α T := by
  simp [isAlphaFirmlyNonexpansiveOn_iff]

/-- Every globally $\alpha$-firmly nonexpansive operator is $\alpha$-firmly nonexpansive on
arbitrary subsets `D` and `E`. -/
theorem IsAlphaFirmlyNonexpansive.isAlphaFirmlyNonexpansiveOn {r c α : ℝ} {T : X → X}
    (hT : IsAlphaFirmlyNonexpansive r c α T) (D E : Set X) :
    IsAlphaFirmlyNonexpansiveOn r c α D E T :=
  ⟨hT.1, fun x _ y _ ↦ hT.2 x y⟩

private lemma one_sub_div_le_one_sub_div {α α' : ℝ} (hα : 0 < α) (hle : α ≤ α') :
    (1 - α') / α' ≤ (1 - α) / α := by
  have hα' : 0 < α' := lt_of_lt_of_le hα hle
  have h1 : (1 - α') / α' = α'⁻¹ - 1 := by field_simp [hα'.ne']
  have h2 : (1 - α) / α = α⁻¹ - 1 := by field_simp [hα.ne']
  rw [h1, h2]
  exact sub_le_sub_right (inv_anti₀ hα hle) 1

/-- Monotonicity of `IsAlphaFirmlyNonexpansiveOn` in the parameter `α`: when `0 ≤ c` and
`α ≤ α' < 1`, an operator that is `α`-firmly nonexpansive on `D × E` is also `α'`-firmly
nonexpansive on `D × E`. -/
theorem IsAlphaFirmlyNonexpansiveOn.mono_alpha {r c α α' : ℝ} {D E : Set X} {T : X → X}
    (hT : IsAlphaFirmlyNonexpansiveOn r c α D E T) (hc : 0 ≤ c) (hα : α ≤ α') (hα' : α' < 1) :
    IsAlphaFirmlyNonexpansiveOn r c α' D E T := by
  refine ⟨⟨lt_of_lt_of_le hT.1.1 hα, hα'⟩, fun x hx y hy ↦ (hT.2 x hx y hy).trans ?_⟩
  have hdiv := one_sub_div_le_one_sub_div hT.1.1 hα
  have hnn : 0 ≤ ‖(x - T x) - (y - T y)‖ ^ r := Real.rpow_nonneg (norm_nonneg _) r
  have hmul : c / 2 * ((1 - α') / α') * ‖(x - T x) - (y - T y)‖ ^ r ≤
      c / 2 * ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by positivity)) hnn
  linarith

/-- Monotonicity of `IsAlphaFirmlyNonexpansive` in the parameter `α`: when `0 ≤ c` and
`α ≤ α' < 1`, any `α`-firmly nonexpansive operator is `α'`-firmly nonexpansive. -/
theorem IsAlphaFirmlyNonexpansive.mono_alpha {r c α α' : ℝ} {T : X → X}
    (hT : IsAlphaFirmlyNonexpansive r c α T) (hc : 0 ≤ c) (hα : α ≤ α') (hα' : α' < 1) :
    IsAlphaFirmlyNonexpansive r c α' T := by
  rw [← isAlphaFirmlyNonexpansiveOn_univ_iff] at hT ⊢
  exact hT.mono_alpha hc hα hα'

private lemma le_of_rpow_le_rpow_pos {a b r : ℝ} (hb : 0 ≤ b) (hr : 0 < r) (h : a ^ r ≤ b ^ r) :
    a ≤ b := by
  by_contra! hlt
  exact (Real.rpow_lt_rpow hb hlt hr).not_ge h

/-- Every $\alpha$-firmly nonexpansive operator with `0 < r` and `0 ≤ c` is nonexpansive
(`LipschitzWith 1 T`). -/
theorem IsAlphaFirmlyNonexpansive.lipschitzWith_one {r c α : ℝ} {T : X → X}
    (hT : IsAlphaFirmlyNonexpansive r c α T) (hr : 0 < r) (hc : 0 ≤ c) :
    LipschitzWith 1 T := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hineq := hT.2 x y
  have hα_pos : 0 < α := hT.1.1
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hT.1.2.le
  have hpen : 0 ≤ c / 2 * ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ r :=
    mul_nonneg (mul_nonneg (by positivity) (div_nonneg h1α hα_pos.le))
      (Real.rpow_nonneg (norm_nonneg _) r)
  exact le_of_rpow_le_rpow_pos (norm_nonneg _) hr (by linarith)

end AlphaFirmlyNonexpansive

/-! ### Bruck's $w$-firmly and firmly nonexpansive operators -/

section BruckFirmlyNonexpansive

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Bruck's ray functional
`bruckPhi w T x y = ‖(1 - w) • x + w • T x - ((1 - w) • y + w • T y)‖`. -/
def bruckPhi (w : ℝ) (T : X → X) (x y : X) : ℝ :=
  ‖(1 - w) • x + w • T x - ((1 - w) • y + w • T y)‖

/-- Definitional formula for `bruckPhi`. -/
theorem bruckPhi_def (w : ℝ) (T : X → X) (x y : X) :
    bruckPhi w T x y = ‖(1 - w) • x + w • T x - ((1 - w) • y + w • T y)‖ := by rfl

/-- Pointwise evaluation formula for `bruckPhi`. -/
@[grind =]
theorem bruckPhi_apply (w : ℝ) (T : X → X) (x y : X) :
    bruckPhi w T x y = ‖(1 - w) • x + w • T x - ((1 - w) • y + w • T y)‖ := by rfl

/-- Factored difference form `bruckPhi w T x y = ‖(1 - w) • (x - y) + w • (T x - T y)‖`. -/
theorem bruckPhi_eq_norm_smul_add (w : ℝ) (T : X → X) (x y : X) :
    bruckPhi w T x y = ‖(1 - w) • (x - y) + w • (T x - T y)‖ := by
  rw [bruckPhi_def, smul_sub, smul_sub, sub_add_sub_comm]

/-- Nonnegativity of `bruckPhi`. -/
theorem bruckPhi_nonneg (w : ℝ) (T : X → X) (x y : X) : 0 ≤ bruckPhi w T x y :=
  norm_nonneg _

/-- At `w = 0`, `bruckPhi 0 T x y` reduces to `‖x - y‖`. -/
@[simp, grind =]
theorem bruckPhi_zero (T : X → X) (x y : X) : bruckPhi 0 T x y = ‖x - y‖ := by
  simp [bruckPhi_def]

/-- At `w = 1`, `bruckPhi 1 T x y` reduces to `‖T x - T y‖`. -/
@[simp, grind =]
theorem bruckPhi_one (T : X → X) (x y : X) : bruckPhi 1 T x y = ‖T x - T y‖ := by
  simp [bruckPhi_def]

/-- An operator `T : X → X` on a real seminormed space is **$w$-firmly nonexpansive** if
`w ∈ [0, 1)` and `bruckPhi 1 T x y ≤ bruckPhi w T x y` for all `x, y : X`. -/
def IsWFirmlyNonexpansive (w : ℝ) (T : X → X) : Prop :=
  w ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ x y : X, bruckPhi 1 T x y ≤ bruckPhi w T x y

/-- Definitional formula for `IsWFirmlyNonexpansive`. -/
theorem isWFirmlyNonexpansive_def (w : ℝ) (T : X → X) :
    IsWFirmlyNonexpansive w T =
      (w ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ x y : X, bruckPhi 1 T x y ≤ bruckPhi w T x y) := by rfl

/-- Unfolding characterization of `IsWFirmlyNonexpansive`. -/
@[simp, grind =]
theorem isWFirmlyNonexpansive_iff {w : ℝ} {T : X → X} :
    IsWFirmlyNonexpansive w T ↔
      w ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ x y : X, bruckPhi 1 T x y ≤ bruckPhi w T x y := Iff.rfl

/-- An operator `T : X → X` on a real seminormed space is **firmly nonexpansive in the sense of
Bruck** if `bruckPhi 1 T x y ≤ bruckPhi w T x y` for all `w ∈ [0, 1)` and all `x, y : X`. -/
def IsBruckFirmlyNonexpansive (T : X → X) : Prop :=
  ∀ w ∈ Set.Ico (0 : ℝ) 1, ∀ x y : X, bruckPhi 1 T x y ≤ bruckPhi w T x y

/-- Definitional formula for `IsBruckFirmlyNonexpansive`. -/
theorem isBruckFirmlyNonexpansive_def (T : X → X) :
    IsBruckFirmlyNonexpansive T =
      (∀ w ∈ Set.Ico (0 : ℝ) 1, ∀ x y : X, bruckPhi 1 T x y ≤ bruckPhi w T x y) := by rfl

/-- Unfolding characterization of `IsBruckFirmlyNonexpansive`. -/
@[simp, grind =]
theorem isBruckFirmlyNonexpansive_iff {T : X → X} :
    IsBruckFirmlyNonexpansive T ↔
      ∀ w ∈ Set.Ico (0 : ℝ) 1, ∀ x y : X, bruckPhi 1 T x y ≤ bruckPhi w T x y := Iff.rfl

/-- `T` is Bruck firmly nonexpansive if and only if `T` is `w`-firmly nonexpansive for every
`w ∈ [0, 1)`. -/
theorem isBruckFirmlyNonexpansive_iff_forall_isWFirmlyNonexpansive {T : X → X} :
    IsBruckFirmlyNonexpansive T ↔ ∀ w ∈ Set.Ico (0 : ℝ) 1, IsWFirmlyNonexpansive w T :=
  ⟨fun h w hw ↦ ⟨hw, h w hw⟩, fun h w hw ↦ (h w hw).2⟩

/-- Every Bruck firmly nonexpansive operator is nonexpansive (`LipschitzWith 1 T`). -/
theorem IsBruckFirmlyNonexpansive.lipschitzWith_one {T : X → X}
    (hT : IsBruckFirmlyNonexpansive T) : LipschitzWith 1 T := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have h0 := hT 0 ⟨le_rfl, zero_lt_one⟩ x y
  rwa [bruckPhi_one, bruckPhi_zero] at h0

end BruckFirmlyNonexpansive

/-! ### $\alpha$-averaged operators -/

section AveragedFixedPoints

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- If `T` has two representations `(1 - α) • id + α • R₁` and `(1 - α) • id + α • R₂` with
`α ≠ 0`, then `R₁ = R₂`. -/
theorem eq_of_averaged_representation {α : ℝ} (hα : α ≠ 0) {T R₁ R₂ : X → X}
    (h₁ : ∀ x : X, T x = (1 - α) • x + α • R₁ x)
    (h₂ : ∀ x : X, T x = (1 - α) • x + α • R₂ x) : R₁ = R₂ := by
  ext x
  have h_eq : (1 - α) • x + α • R₁ x = (1 - α) • x + α • R₂ x := (h₁ x).symm.trans (h₂ x)
  have h_smul : α • (R₁ x - R₂ x) = 0 := by
    rw [smul_sub]
    exact sub_eq_zero.mpr (add_left_cancel h_eq)
  exact sub_eq_zero.mp ((smul_eq_zero.mp h_smul).resolve_left hα)

/-- Whenever `T x = (1 - α) • x + α • R x` for all `x` and `α ≠ 0`, `T` and `R` have the exact
same fixed-point set. -/
theorem fixedPoints_eq_of_averaged {α : ℝ} (hα : α ≠ 0) {T R : X → X}
    (hTR : ∀ x : X, T x = (1 - α) • x + α • R x) :
    Function.fixedPoints T = Function.fixedPoints R := by
  ext x
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, hTR x]
  constructor
  · intro hx
    have hsub : α • (R x - x) = 0 := by
      have h1 : (1 - α) • x + α • R x - x = 0 := sub_eq_zero.mpr hx
      have h2 : (1 - α) • x + α • R x - x = α • (R x - x) := by module
      rwa [h2] at h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hα)
  · intro hx
    rw [hx]
    module

end AveragedFixedPoints

section AlphaAveraged

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- An operator `T : X → X` on a real seminormed space is **$\alpha$-averaged** if `α ∈ (0, 1)`
and there exists a nonexpansive (`LipschitzWith 1`) operator `R : X → X` such that
`T x = (1 - α) • x + α • R x` for all `x : X`. -/
def IsAlphaAveraged (α : ℝ) (T : X → X) : Prop :=
  α ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∃ R : X → X, LipschitzWith 1 R ∧ ∀ x : X, T x = (1 - α) • x + α • R x

/-- Definitional formula for `IsAlphaAveraged`. -/
theorem isAlphaAveraged_def (α : ℝ) (T : X → X) :
    IsAlphaAveraged α T =
      (α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∃ R : X → X, LipschitzWith 1 R ∧ ∀ x : X, T x = (1 - α) • x + α • R x) := by rfl

/-- Unfolding characterization of `IsAlphaAveraged`. -/
@[simp, grind =]
theorem isAlphaAveraged_iff {α : ℝ} {T : X → X} :
    IsAlphaAveraged α T ↔
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∃ R : X → X, LipschitzWith 1 R ∧ ∀ x : X, T x = (1 - α) • x + α • R x := Iff.rfl

/-- Every $\alpha$-averaged operator is nonexpansive (`LipschitzWith 1 T`). -/
theorem IsAlphaAveraged.lipschitzWith_one {α : ℝ} {T : X → X}
    (hT : IsAlphaAveraged α T) : LipschitzWith 1 T := by
  obtain ⟨hα, R, hR, hTR⟩ := hT
  have hR_norm : ∀ x y : X, ‖R x - R y‖ ≤ ‖x - y‖ := fun x y ↦ by
    simpa [dist_eq_norm] using hR.dist_le_mul x y
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, hTR x, hTR y]
  have hdiff : (1 - α) • x + α • R x - ((1 - α) • y + α • R y) =
      (1 - α) • (x - y) + α • (R x - R y) := by module
  rw [hdiff]
  calc ‖(1 - α) • (x - y) + α • (R x - R y)‖
      ≤ ‖(1 - α) • (x - y)‖ + ‖α • (R x - R y)‖ := norm_add_le _ _
    _ = (1 - α) * ‖x - y‖ + α * ‖R x - R y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα.2.le),
          Real.norm_of_nonneg hα.1.le]
    _ ≤ (1 - α) * ‖x - y‖ + α * ‖x - y‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_left (hR_norm x y) hα.1.le) _
    _ = ‖x - y‖ := by ring

end AlphaAveraged

/-! ### Quasi $\alpha$-firmly nonexpansive and quasi nonexpansive operators -/

section QuasiAlphaFirmlyNonexpansive

variable {X : Type*} [SeminormedAddCommGroup X]

/-- An operator `T : X → X` on a seminormed group is **quasi $\alpha$-firmly nonexpansive**
(with exponent `r` and constant `c`) if `α ∈ (0, 1)`, `Function.fixedPoints T` is nonempty, and
`‖T x - T y‖ ^ r ≤ ‖x - y‖ ^ r - c / 2 * ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ r`
for all `x : X` and `y ∈ Function.fixedPoints T`. -/
def IsQuasiAlphaFirmlyNonexpansive (r c α : ℝ) (T : X → X) : Prop :=
  α ∈ Set.Ioo (0 : ℝ) 1 ∧
    (Function.fixedPoints T).Nonempty ∧
    ∀ x : X, ∀ y ∈ Function.fixedPoints T,
      ‖T x - T y‖ ^ r ≤ ‖x - y‖ ^ r - c / 2 * ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ r

/-- Definitional formula for `IsQuasiAlphaFirmlyNonexpansive`. -/
theorem isQuasiAlphaFirmlyNonexpansive_def (r c α : ℝ) (T : X → X) :
    IsQuasiAlphaFirmlyNonexpansive r c α T =
      (α ∈ Set.Ioo (0 : ℝ) 1 ∧
        (Function.fixedPoints T).Nonempty ∧
        ∀ x : X, ∀ y ∈ Function.fixedPoints T,
          ‖T x - T y‖ ^ r ≤
            ‖x - y‖ ^ r - c / 2 * ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ r) := by rfl

/-- Unfolding characterization of `IsQuasiAlphaFirmlyNonexpansive`. -/
@[simp, grind =]
theorem isQuasiAlphaFirmlyNonexpansive_iff {r c α : ℝ} {T : X → X} :
    IsQuasiAlphaFirmlyNonexpansive r c α T ↔
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
        (Function.fixedPoints T).Nonempty ∧
        ∀ x : X, ∀ y ∈ Function.fixedPoints T,
          ‖T x - T y‖ ^ r ≤
            ‖x - y‖ ^ r - c / 2 * ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ r := Iff.rfl

/-- Simplified fixed-point characterization of `IsQuasiAlphaFirmlyNonexpansive`:
for `y ∈ Function.fixedPoints T`, `T y = y`, so the defining inequality reduces to
`‖T x - y‖ ^ r ≤ ‖x - y‖ ^ r - c / 2 * ((1 - α) / α) * ‖T x - x‖ ^ r`. -/
theorem isQuasiAlphaFirmlyNonexpansive_iff_sub_fixedPt {r c α : ℝ} {T : X → X} :
    IsQuasiAlphaFirmlyNonexpansive r c α T ↔
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
        (Function.fixedPoints T).Nonempty ∧
        ∀ x : X, ∀ y ∈ Function.fixedPoints T,
          ‖T x - y‖ ^ r ≤ ‖x - y‖ ^ r - c / 2 * ((1 - α) / α) * ‖T x - x‖ ^ r := by
  rw [isQuasiAlphaFirmlyNonexpansive_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦
    forall₂_congr fun y hy ↦ ?_
  have hy_eq : T y = y := hy
  rw [hy_eq, sub_self, sub_zero, norm_sub_rev x (T x)]

/-- An operator `T : X → X` is **quasi nonexpansive** (with nonempty fixed-point set) if
`Function.fixedPoints T` is nonempty and `‖T x - y‖ ≤ ‖x - y‖` for all `x : X` and
`y ∈ Function.fixedPoints T`. -/
def IsQuasiNonexpansiveWithFix (T : X → X) : Prop :=
  (Function.fixedPoints T).Nonempty ∧
    ∀ x : X, ∀ y ∈ Function.fixedPoints T, ‖T x - y‖ ≤ ‖x - y‖

/-- Definitional formula for `IsQuasiNonexpansiveWithFix`. -/
theorem isQuasiNonexpansiveWithFix_def (T : X → X) :
    IsQuasiNonexpansiveWithFix T =
      ((Function.fixedPoints T).Nonempty ∧
        ∀ x : X, ∀ y ∈ Function.fixedPoints T, ‖T x - y‖ ≤ ‖x - y‖) := by rfl

/-- Unfolding characterization of `IsQuasiNonexpansiveWithFix`. -/
@[simp, grind =]
theorem isQuasiNonexpansiveWithFix_iff {T : X → X} :
    IsQuasiNonexpansiveWithFix T ↔
      (Function.fixedPoints T).Nonempty ∧
        ∀ x : X, ∀ y ∈ Function.fixedPoints T, ‖T x - y‖ ≤ ‖x - y‖ := Iff.rfl

/-- Every quasi $\alpha$-firmly nonexpansive operator with `0 < r` and `0 ≤ c` is quasi
nonexpansive with nonempty fixed-point set. -/
theorem IsQuasiAlphaFirmlyNonexpansive.isQuasiNonexpansiveWithFix {r c α : ℝ} {T : X → X}
    (hT : IsQuasiAlphaFirmlyNonexpansive r c α T) (hr : 0 < r) (hc : 0 ≤ c) :
    IsQuasiNonexpansiveWithFix T := by
  rw [isQuasiAlphaFirmlyNonexpansive_iff_sub_fixedPt] at hT
  obtain ⟨hα, hfix, hineq⟩ := hT
  refine ⟨hfix, fun x y hy ↦ ?_⟩
  have hpen : 0 ≤ c / 2 * ((1 - α) / α) * ‖T x - x‖ ^ r :=
    mul_nonneg (mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hα.2.le) hα.1.le))
      (Real.rpow_nonneg (norm_nonneg _) r)
  exact le_of_rpow_le_rpow_pos (norm_nonneg _) hr (by linarith [hineq x y hy])

/-- Every nonexpansive (`LipschitzWith 1`) operator with nonempty fixed-point set is quasi
nonexpansive. -/
theorem isQuasiNonexpansiveWithFix_of_lipschitzWith_one {T : X → X} (hT : LipschitzWith 1 T)
    (hfix : (Function.fixedPoints T).Nonempty) : IsQuasiNonexpansiveWithFix T := by
  refine ⟨hfix, fun x y hy ↦ ?_⟩
  have hy_eq : T y = y := hy
  simpa [dist_eq_norm, hy_eq] using hT.dist_le_mul x y

/-- Every $\alpha$-firmly nonexpansive operator with nonempty fixed-point set is quasi
$\alpha$-firmly nonexpansive. -/
theorem IsAlphaFirmlyNonexpansive.isQuasiAlphaFirmlyNonexpansive {r c α : ℝ} {T : X → X}
    (hT : IsAlphaFirmlyNonexpansive r c α T) (hfix : (Function.fixedPoints T).Nonempty) :
    IsQuasiAlphaFirmlyNonexpansive r c α T :=
  ⟨hT.1, hfix, fun x y _ ↦ hT.2 x y⟩

/-- Monotonicity of `IsQuasiAlphaFirmlyNonexpansive` in the parameter `α`: when `0 ≤ c` and
`α ≤ α' < 1`, any quasi `α`-firmly nonexpansive operator is quasi `α'`-firmly nonexpansive. -/
theorem IsQuasiAlphaFirmlyNonexpansive.mono_alpha {r c α α' : ℝ} {T : X → X}
    (hT : IsQuasiAlphaFirmlyNonexpansive r c α T) (hc : 0 ≤ c) (hα : α ≤ α') (hα' : α' < 1) :
    IsQuasiAlphaFirmlyNonexpansive r c α' T := by
  refine ⟨⟨lt_of_lt_of_le hT.1.1 hα, hα'⟩, hT.2.1, fun x y hy ↦ (hT.2.2 x y hy).trans ?_⟩
  have hdiv := one_sub_div_le_one_sub_div hT.1.1 hα
  have hnn : 0 ≤ ‖(x - T x) - (y - T y)‖ ^ r := Real.rpow_nonneg (norm_nonneg _) r
  have hmul : c / 2 * ((1 - α') / α') * ‖(x - T x) - (y - T y)‖ ^ r ≤
      c / 2 * ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by positivity)) hnn
  linarith

end QuasiAlphaFirmlyNonexpansive

/-! ### Asymptotic regularity -/

section AsymptoticRegularity

variable {X : Type*} [SeminormedAddCommGroup X]

/-- An operator `T : X → X` is **asymptotically regular at `x`** if
`lim_{n → ∞} ‖T^[n + 1] x - T^[n] x‖ = 0`. -/
def IsAsymptoticallyRegularAt (T : X → X) (x : X) : Prop :=
  Tendsto (fun n : ℕ ↦ ‖T^[n + 1] x - T^[n] x‖) atTop (𝓝 0)

/-- Definitional formula for `IsAsymptoticallyRegularAt`. -/
theorem isAsymptoticallyRegularAt_def (T : X → X) (x : X) :
    IsAsymptoticallyRegularAt T x =
      Tendsto (fun n : ℕ ↦ ‖T^[n + 1] x - T^[n] x‖) atTop (𝓝 0) := by rfl

/-- Unfolding characterization of `IsAsymptoticallyRegularAt`. -/
@[simp, grind =]
theorem isAsymptoticallyRegularAt_iff {T : X → X} {x : X} :
    IsAsymptoticallyRegularAt T x ↔
      Tendsto (fun n : ℕ ↦ ‖T^[n + 1] x - T^[n] x‖) atTop (𝓝 0) := Iff.rfl

/-- An operator `T : X → X` is **asymptotically regular** on `X` if it is asymptotically regular
at every `x : X`. -/
def IsAsymptoticallyRegular (T : X → X) : Prop :=
  ∀ x : X, IsAsymptoticallyRegularAt T x

/-- Definitional formula for `IsAsymptoticallyRegular`. -/
theorem isAsymptoticallyRegular_def (T : X → X) :
    IsAsymptoticallyRegular T = ∀ x : X, IsAsymptoticallyRegularAt T x := by rfl

/-- Unfolding characterization of `IsAsymptoticallyRegular`. -/
@[grind =]
theorem isAsymptoticallyRegular_iff {T : X → X} :
    IsAsymptoticallyRegular T ↔ ∀ x : X, IsAsymptoticallyRegularAt T x := Iff.rfl

/-- Pointwise limit characterization of `IsAsymptoticallyRegular`. -/
@[simp]
theorem isAsymptoticallyRegular_iff_tendsto {T : X → X} :
    IsAsymptoticallyRegular T ↔
      ∀ x : X, Tendsto (fun n : ℕ ↦ ‖T^[n + 1] x - T^[n] x‖) atTop (𝓝 0) := Iff.rfl

end AsymptoticRegularity

/-! ### Finite operator convex combinations and ordered compositions -/

section OperatorConvComb

/-- Finite weighted linear/convex combination of operators
`operatorConvComb s w T x = ∑ i ∈ s, w i • T i x`. -/
def operatorConvComb {ι X : Type*} [AddCommMonoid X] [Module ℝ X]
    (s : Finset ι) (w : ι → ℝ) (T : ι → X → X) (x : X) : X :=
  ∑ i ∈ s, w i • T i x

/-- Definitional formula for `operatorConvComb`. -/
theorem operatorConvComb_def {ι X : Type*} [AddCommMonoid X] [Module ℝ X]
    (s : Finset ι) (w : ι → ℝ) (T : ι → X → X) :
    operatorConvComb s w T = fun x ↦ ∑ i ∈ s, w i • T i x := by rfl

/-- Pointwise evaluation formula for `operatorConvComb`. -/
@[simp, grind =]
theorem operatorConvComb_apply {ι X : Type*} [AddCommMonoid X] [Module ℝ X]
    (s : Finset ι) (w : ι → ℝ) (T : ι → X → X) (x : X) :
    operatorConvComb s w T x = ∑ i ∈ s, w i • T i x := by rfl

/-- Difference of `operatorConvComb` at two points. -/
theorem operatorConvComb_sub_operatorConvComb {ι X : Type*} [AddCommGroup X] [Module ℝ X]
    (s : Finset ι) (w : ι → ℝ) (T : ι → X → X) (x y : X) :
    operatorConvComb s w T x - operatorConvComb s w T y = ∑ i ∈ s, w i • (T i x - T i y) := by
  simp only [operatorConvComb_apply, ← Finset.sum_sub_distrib, smul_sub]

/-- Residual `x - operatorConvComb s w T x` when the weights sum to `1`. -/
theorem sub_operatorConvComb_of_sum_eq_one {ι X : Type*} [AddCommGroup X] [Module ℝ X]
    {s : Finset ι} {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1) (T : ι → X → X) (x : X) :
    x - operatorConvComb s w T x = ∑ i ∈ s, w i • (x - T i x) := by
  calc x - operatorConvComb s w T x
      = (∑ i ∈ s, w i) • x - ∑ i ∈ s, w i • T i x := by rw [hw, one_smul, operatorConvComb_apply]
    _ = ∑ i ∈ s, w i • (x - T i x) := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm

/-- Two-point residual difference `(x - S x) - (y - S y)` for `S = operatorConvComb s w T` when
`∑ i ∈ s, w i = 1`. -/
theorem sub_operatorConvComb_sub_of_sum_eq_one {ι X : Type*} [AddCommGroup X] [Module ℝ X]
    {s : Finset ι} {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1) (T : ι → X → X) (x y : X) :
    (x - operatorConvComb s w T x) - (y - operatorConvComb s w T y) =
      ∑ i ∈ s, w i • ((x - T i x) - (y - T i y)) := by
  rw [sub_operatorConvComb_of_sum_eq_one hw T x, sub_operatorConvComb_of_sum_eq_one hw T y,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm

/-- Every common fixed point of `{T i : i ∈ s}` is a fixed point of `operatorConvComb s w T` when
`∑ i ∈ s, w i = 1`. -/
theorem mem_fixedPoints_operatorConvComb_of_forall {ι X : Type*} [AddCommMonoid X] [Module ℝ X]
    {s : Finset ι} {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1) {T : ι → X → X} {y : X}
    (hy : ∀ i ∈ s, y ∈ Function.fixedPoints (T i)) :
    y ∈ Function.fixedPoints (operatorConvComb s w T) := by
  change ∑ i ∈ s, w i • T i y = y
  calc ∑ i ∈ s, w i • T i y
      = ∑ i ∈ s, w i • y := Finset.sum_congr rfl fun i hi ↦ by rw [(hy i hi).eq]
    _ = (∑ i ∈ s, w i) • y := Finset.sum_smul.symm
    _ = y := by rw [hw, one_smul]

end OperatorConvComb

section OperatorFinComp

/-- Ordered finite composition `operatorFinComp T = T_{n-1} ∘ ⋯ ∘ T_1 ∘ T_0` of an `n`-tuple of
self-maps `T : Fin n → X → X`, with `operatorFinComp T = id` for `n = 0`. -/
def operatorFinComp {X : Type*} : ∀ {n : ℕ}, (Fin n → X → X) → X → X
  | 0, _ => id
  | n + 1, T => T (Fin.last n) ∘ operatorFinComp (Fin.init T)

/-- At `n = 0`, `operatorFinComp` is the identity operator `id`. -/
@[simp, grind =]
theorem operatorFinComp_zero {X : Type*} (T : Fin 0 → X → X) :
    operatorFinComp T = id := by rfl

/-- Recursive step `operatorFinComp T = T (Fin.last n) ∘ operatorFinComp (Fin.init T)`. -/
@[simp, grind =]
theorem operatorFinComp_succ_last {X : Type*} {n : ℕ} (T : Fin (n + 1) → X → X) :
    operatorFinComp T = T (Fin.last n) ∘ operatorFinComp (Fin.init T) := by rfl

/-- At `n = 1`, `operatorFinComp T` reduces to `T 0`. -/
theorem operatorFinComp_one {X : Type*} (T : Fin 1 → X → X) :
    operatorFinComp T = T 0 := by rfl

/-- At `n = 2`, `operatorFinComp ![T₁, T₂]` reduces to `T₂ ∘ T₁`. -/
theorem operatorFinComp_two {X : Type*} (T₁ T₂ : X → X) :
    operatorFinComp ![T₁, T₂] = T₂ ∘ T₁ := by
  ext x
  change (![T₁, T₂] (Fin.last 1)) ((![T₁, T₂] 0) x) = T₂ (T₁ x)
  rfl

/-- Composing `n` copies of a single operator `S` yields its `n`-th iterate `S^[n]`. -/
theorem operatorFinComp_const {X : Type*} (n : ℕ) (S : X → X) :
    operatorFinComp (fun _ : Fin n ↦ S) = S^[n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [operatorFinComp_succ_last]
    have hinit : Fin.init (fun _ : Fin (n + 1) ↦ S) = (fun _ : Fin n ↦ S) := by rfl
    rw [hinit, ih, Function.iterate_succ']

/-- Every common fixed point of `T 0, ..., T (n - 1)` is a fixed point of `operatorFinComp T`. -/
theorem mem_fixedPoints_operatorFinComp_of_forall {X : Type*} {n : ℕ} {T : Fin n → X → X} {y : X}
    (hy : ∀ i, y ∈ Function.fixedPoints (T i)) :
    y ∈ Function.fixedPoints (operatorFinComp T) := by
  induction n with
  | zero => exact rfl
  | succ n ih =>
    change T (Fin.last n) (operatorFinComp (Fin.init T) y) = y
    have hinit : operatorFinComp (Fin.init T) y = y := ih fun i ↦ hy i.castSucc
    rw [hinit]
    exact hy (Fin.last n)

/-- Finite composition of nonexpansive (`LipschitzWith 1`) operators is nonexpansive. -/
theorem lipschitzWith_one_operatorFinComp {X : Type*} [PseudoEMetricSpace X] {n : ℕ}
    {T : Fin n → X → X} (hT : ∀ i, LipschitzWith 1 (T i)) :
    LipschitzWith 1 (operatorFinComp T) := by
  induction n with
  | zero => exact LipschitzWith.id
  | succ n ih =>
    rw [operatorFinComp_succ_last]
    simpa using (hT (Fin.last n)).comp (ih (T := Fin.init T) fun i ↦ hT i.castSucc)

/-- Pointwise telescoping residual identity for ordered finite compositions:
`x - operatorFinComp T x = ∑ k : Fin n, (S_k x - T k (S_k x))`, where
`S_k = operatorFinComp (T ∘ Fin.castLE k.isLt.le)` is the composition of the first `k`
operators. -/
theorem sub_operatorFinComp_apply {X : Type*} [AddCommGroup X] {n : ℕ}
    (T : Fin n → X → X) (x : X) :
    x - operatorFinComp T x =
      ∑ k : Fin n,
        (operatorFinComp (T ∘ Fin.castLE k.isLt.le) x -
          T k (operatorFinComp (T ∘ Fin.castLE k.isLt.le) x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hprefix_cast (i : Fin n) :
        operatorFinComp (T ∘ Fin.castLE i.castSucc.isLt.le) =
          operatorFinComp (Fin.init T ∘ Fin.castLE i.isLt.le) := by rfl
    have hprefix_last :
        operatorFinComp (T ∘ Fin.castLE (Fin.last n).isLt.le) =
          operatorFinComp (Fin.init T) := by rfl
    have hsum_init :
        (∑ i : Fin n,
          (operatorFinComp (T ∘ Fin.castLE i.castSucc.isLt.le) x -
            T i.castSucc (operatorFinComp (T ∘ Fin.castLE i.castSucc.isLt.le) x))) =
          x - operatorFinComp (Fin.init T) x := by
      rw [ih (Fin.init T)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hprefix_cast i]
        rfl
    rw [hsum_init, hprefix_last, operatorFinComp_succ_last, Function.comp_apply,
      sub_add_sub_cancel]

/-- Operator-form telescoping residual identity
`x - operatorFinComp T x = ∑ k : Fin n, ((id : X → X) - T k) (S_k x)`. -/
theorem sub_operatorFinComp_eq_sum_id_sub {X : Type*} [AddCommGroup X] {n : ℕ}
    (T : Fin n → X → X) (x : X) :
    x - operatorFinComp T x =
      ∑ k : Fin n, ((id : X → X) - T k) (operatorFinComp (T ∘ Fin.castLE k.isLt.le) x) :=
  sub_operatorFinComp_apply T x

/-- Two-point telescoping residual difference for ordered finite compositions. -/
theorem sub_operatorFinComp_sub_apply {X : Type*} [AddCommGroup X] {n : ℕ}
    (T : Fin n → X → X) (x y : X) :
    (x - operatorFinComp T x) - (y - operatorFinComp T y) =
      ∑ k : Fin n,
        ((operatorFinComp (T ∘ Fin.castLE k.isLt.le) x -
            T k (operatorFinComp (T ∘ Fin.castLE k.isLt.le) x)) -
          (operatorFinComp (T ∘ Fin.castLE k.isLt.le) y -
            T k (operatorFinComp (T ∘ Fin.castLE k.isLt.le) y))) := by
  rw [sub_operatorFinComp_apply T x, sub_operatorFinComp_apply T y, ← Finset.sum_sub_distrib]

end OperatorFinComp

end Papers.arxiv_2104_05304
