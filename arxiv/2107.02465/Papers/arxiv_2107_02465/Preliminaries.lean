module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingshang Hu, Xiaojuan Li, Xinpeng Li, "A
   note on the convergence rate of Peng's law of large numbers under sublinear expectations",
   arXiv:2107.02465, https://arxiv.org/abs/2107.02465. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.SublinearExpectation.Basic
public import PaperLib.Probability.SublinearExpectation.Duality
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sublinear Expectation Spaces, Independence, Clamping, and Coordinate Filtrations

This module establishes the foundational definitions and basic analytical infrastructure for
sublinear expectation spaces `(Ω, ℋ, 𝔼̂)` following Section 2 of Hu, Li, and Li
(`arXiv:2107.02465`): Lipschitz and bounded Lipschitz test-function spaces `C_{Lip}` and
`C_{b,Lip}`, coordinatewise clamping `clampR` and `clampVec`, the sublinear expectation space
carrier `SublinearExpectationSpace`, the axioms `IsSublinearExpectationSpace`, norm completeness
`IsComplete`, identical distribution `IdenticallyDistributed`, sequential independence
`IsSeqIndependent`, and the canonical coordinate filtration `coordFiltration` on `(ℝ^n, ℬ(ℝ^n))`.

## Main declarations

* `Papers.«arxiv-2107.02465».IsLipschitzWith`, `Papers.«arxiv-2107.02465».IsLipschitz`,
  `Papers.«arxiv-2107.02465».IsBoundedLipschitz`: Lipschitz and bounded Lipschitz function
  predicates on pseudometric spaces and their closure under algebraic and lattice operations.
* `Papers.«arxiv-2107.02465».clampR`, `Papers.«arxiv-2107.02465».clampVec`: coordinatewise
  truncation onto `[-N, N]^n` with `L^r` truncation error bounds (`r > 1`).
* `Papers.«arxiv-2107.02465».SublinearExpectationSpace`,
  `Papers.«arxiv-2107.02465».IsSublinearExpectationSpace`,
  `Papers.«arxiv-2107.02465».IsComplete`: complete sublinear expectation spaces `(Ω, ℋ, 𝔼̂)`
  and `L^r`-dominated extension to `C_{Lip}(ℝ^n)`.
* `Papers.«arxiv-2107.02465».IdenticallyDistributed`,
  `Papers.«arxiv-2107.02465».IsIndependentOf`,
  `Papers.«arxiv-2107.02465».IsSeqIndependent`: identical distribution and Peng sequential
  independence.
* `Papers.«arxiv-2107.02465».coordRV`, `Papers.«arxiv-2107.02465».coordProj`,
  `Papers.«arxiv-2107.02465».coordFiltration`: canonical coordinate projections and filtration on
  `(Fin n → ℝ, Borel)`.

## Source correspondence

* Section 2 (`Preliminaries`, Definitions 2.1–2.2): `SublinearExpectationSpace`,
  `IsSublinearExpectationSpace`, `IsComplete`, `IdenticallyDistributed`.
* Definition 2.3: `IsIndependentOf`, `IsSeqIndependent`.
* Eq. (6): `coordRV`, `coordProj`, `coordFiltration`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2107_02465

/-! ### 1. Lipschitz and bounded Lipschitz functions -/

section LipschitzDefs

/-- `φ : X → ℝ` is `L`-Lipschitz with nonnegative constant `L : ℝ`. -/
@[expose] def IsLipschitzWith {X : Type*} [PseudoMetricSpace X] (L : ℝ) (φ : X → ℝ) : Prop :=
  0 ≤ L ∧ ∀ x y : X, |φ x - φ y| ≤ L * dist x y

/-- Definitional unfolding of `IsLipschitzWith`. -/
theorem isLipschitzWith_def {X : Type*} [PseudoMetricSpace X] (L : ℝ) (φ : X → ℝ) :
    IsLipschitzWith L φ = (0 ≤ L ∧ ∀ x y : X, |φ x - φ y| ≤ L * dist x y) := rfl

/-- Characterization of `IsLipschitzWith`. -/
@[simp, grind =] theorem isLipschitzWith_iff {X : Type*} [PseudoMetricSpace X]
    {L : ℝ} {φ : X → ℝ} :
    IsLipschitzWith L φ ↔ 0 ≤ L ∧ ∀ x y : X, |φ x - φ y| ≤ L * dist x y := Iff.rfl

/-- `φ : X → ℝ` is Lipschitz (`φ ∈ C_{Lip}(X)`). -/
@[expose] def IsLipschitz {X : Type*} [PseudoMetricSpace X] (φ : X → ℝ) : Prop :=
  ∃ L : ℝ, IsLipschitzWith L φ

/-- Definitional unfolding of `IsLipschitz`. -/
theorem isLipschitz_def {X : Type*} [PseudoMetricSpace X] (φ : X → ℝ) :
    IsLipschitz φ = (∃ L : ℝ, IsLipschitzWith L φ) := rfl

/-- Characterization of `IsLipschitz`. -/
@[simp, grind =] theorem isLipschitz_iff {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ} :
    IsLipschitz φ ↔ ∃ L : ℝ, IsLipschitzWith L φ := Iff.rfl

/-- `φ : X → ℝ` is bounded and Lipschitz (`φ ∈ C_{b,Lip}(X)`). -/
@[expose] def IsBoundedLipschitz {X : Type*} [PseudoMetricSpace X] (φ : X → ℝ) : Prop :=
  (∃ B : ℝ, ∀ x : X, |φ x| ≤ B) ∧ IsLipschitz φ

/-- Definitional unfolding of `IsBoundedLipschitz`. -/
theorem isBoundedLipschitz_def {X : Type*} [PseudoMetricSpace X] (φ : X → ℝ) :
    IsBoundedLipschitz φ = ((∃ B : ℝ, ∀ x : X, |φ x| ≤ B) ∧ IsLipschitz φ) := rfl

/-- Characterization of `IsBoundedLipschitz`. -/
@[simp, grind =] theorem isBoundedLipschitz_iff {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ} :
    IsBoundedLipschitz φ ↔ (∃ B : ℝ, ∀ x : X, |φ x| ≤ B) ∧ IsLipschitz φ := Iff.rfl

/-- Every bounded Lipschitz function is Lipschitz. -/
theorem IsBoundedLipschitz.isLipschitz {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : IsBoundedLipschitz φ) : IsLipschitz φ := hφ.2

/-- Every `L`-Lipschitz function is continuous. -/
theorem IsLipschitzWith.continuous {X : Type*} [PseudoMetricSpace X] {L : ℝ} {φ : X → ℝ}
    (hφ : IsLipschitzWith L φ) : Continuous φ := by
  have hL1 : 0 < L + 1 := by linarith [hφ.1]
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / (L + 1), div_pos hε hL1, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  calc |φ y - φ x| ≤ L * dist y x := hφ.2 y x
    _ ≤ (L + 1) * dist y x := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy hL1
    _ = ε := mul_div_cancel₀ ε hL1.ne'

/-- Every Lipschitz function is continuous. -/
theorem IsLipschitz.continuous {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : IsLipschitz φ) : Continuous φ :=
  let ⟨_, hL⟩ := hφ; hL.continuous

/-- Every bounded Lipschitz function is continuous. -/
theorem IsBoundedLipschitz.continuous {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : IsBoundedLipschitz φ) : Continuous φ :=
  hφ.isLipschitz.continuous

/-- Bundle a bounded Lipschitz function as a Mathlib `BoundedContinuousFunction`. -/
@[expose] def IsBoundedLipschitz.toBoundedContinuousFunction {X : Type*} [PseudoMetricSpace X]
    {φ : X → ℝ} (hφ : IsBoundedLipschitz φ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup φ hφ.continuous (max hφ.1.choose 0)
    fun x ↦ (Real.norm_eq_abs (φ x)).trans_le ((hφ.1.choose_spec x).trans (le_max_left _ _))

/-- Pointwise evaluation of `IsBoundedLipschitz.toBoundedContinuousFunction`. -/
@[simp, grind =] theorem IsBoundedLipschitz.toBoundedContinuousFunction_apply
    {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ} (hφ : IsBoundedLipschitz φ) (x : X) :
    hφ.toBoundedContinuousFunction x = φ x := rfl

/-- Constant functions are bounded Lipschitz. -/
theorem isBoundedLipschitz_const {X : Type*} [PseudoMetricSpace X] (c : ℝ) :
    IsBoundedLipschitz (fun _ : X ↦ c) :=
  ⟨⟨|c|, fun _ ↦ le_rfl⟩, ⟨0, le_rfl, fun _ _ ↦ by simp⟩⟩

/-- Constant functions are Lipschitz. -/
theorem isLipschitz_const {X : Type*} [PseudoMetricSpace X] (c : ℝ) :
    IsLipschitz (fun _ : X ↦ c) :=
  (isBoundedLipschitz_const c).isLipschitz

/-- Scalar multiples of Lipschitz functions are Lipschitz. -/
theorem IsLipschitz.const_mul {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : IsLipschitz φ) (c : ℝ) : IsLipschitz (fun x ↦ c * φ x) := by
  obtain ⟨L, hL0, hL⟩ := hφ
  refine ⟨|c| * L, by positivity, fun x y ↦ ?_⟩
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hL x y) (abs_nonneg c)

/-- Scalar multiples of bounded Lipschitz functions are bounded Lipschitz. -/
theorem IsBoundedLipschitz.const_mul {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : IsBoundedLipschitz φ) (c : ℝ) : IsBoundedLipschitz (fun x ↦ c * φ x) := by
  obtain ⟨⟨B, hB⟩, hL⟩ := hφ
  refine ⟨⟨|c| * B, fun x ↦ ?_⟩, hL.const_mul c⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg c)

/-- Sums of Lipschitz functions are Lipschitz. -/
theorem IsLipschitz.add {X : Type*} [PseudoMetricSpace X] {φ ψ : X → ℝ}
    (hφ : IsLipschitz φ) (hψ : IsLipschitz ψ) : IsLipschitz (fun x ↦ φ x + ψ x) := by
  obtain ⟨L₁, hL₁0, hL₁⟩ := hφ
  obtain ⟨L₂, hL₂0, hL₂⟩ := hψ
  refine ⟨L₁ + L₂, by positivity, fun x y ↦ ?_⟩
  rw [show φ x + ψ x - (φ y + ψ y) = (φ x - φ y) + (ψ x - ψ y) by ring]
  calc |(φ x - φ y) + (ψ x - ψ y)| ≤ |φ x - φ y| + |ψ x - ψ y| := abs_add_le _ _
    _ ≤ L₁ * dist x y + L₂ * dist x y := add_le_add (hL₁ x y) (hL₂ x y)
    _ = (L₁ + L₂) * dist x y := by ring

/-- Sums of bounded Lipschitz functions are bounded Lipschitz. -/
theorem IsBoundedLipschitz.add {X : Type*} [PseudoMetricSpace X] {φ ψ : X → ℝ}
    (hφ : IsBoundedLipschitz φ) (hψ : IsBoundedLipschitz ψ) :
    IsBoundedLipschitz (fun x ↦ φ x + ψ x) := by
  obtain ⟨⟨B₁, hB₁⟩, hL₁⟩ := hφ
  obtain ⟨⟨B₂, hB₂⟩, hL₂⟩ := hψ
  exact ⟨⟨B₁ + B₂, fun x ↦ (abs_add_le _ _).trans (add_le_add (hB₁ x) (hB₂ x))⟩, hL₁.add hL₂⟩

/-- Negations of bounded Lipschitz functions are bounded Lipschitz. -/
theorem IsBoundedLipschitz.neg {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : IsBoundedLipschitz φ) : IsBoundedLipschitz (fun x ↦ -φ x) := by
  simpa only [neg_one_mul] using hφ.const_mul (-1)

/-- Differences of bounded Lipschitz functions are bounded Lipschitz. -/
theorem IsBoundedLipschitz.sub {X : Type*} [PseudoMetricSpace X] {φ ψ : X → ℝ}
    (hφ : IsBoundedLipschitz φ) (hψ : IsBoundedLipschitz ψ) :
    IsBoundedLipschitz (fun x ↦ φ x - ψ x) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

/-- Products of bounded Lipschitz functions are bounded Lipschitz. -/
theorem IsBoundedLipschitz.mul {X : Type*} [PseudoMetricSpace X] {φ ψ : X → ℝ}
    (hφ : IsBoundedLipschitz φ) (hψ : IsBoundedLipschitz ψ) :
    IsBoundedLipschitz (fun x ↦ φ x * ψ x) := by
  obtain ⟨⟨B₁, hB₁⟩, ⟨L₁, hL₁0, hL₁⟩⟩ := hφ
  obtain ⟨⟨B₂, hB₂⟩, ⟨L₂, hL₂0, hL₂⟩⟩ := hψ
  let M₁ : ℝ := max B₁ 0
  let M₂ : ℝ := max B₂ 0
  have hM₁0 : 0 ≤ M₁ := le_max_right _ _
  have hM₂0 : 0 ≤ M₂ := le_max_right _ _
  refine ⟨⟨M₁ * M₂, fun x ↦ ?_⟩, ⟨M₂ * L₁ + M₁ * L₂, by positivity, fun x y ↦ ?_⟩⟩
  · rw [abs_mul]
    exact mul_le_mul ((hB₁ x).trans (le_max_left _ _)) ((hB₂ x).trans (le_max_left _ _))
      (abs_nonneg _) hM₁0
  · rw [show φ x * ψ x - φ y * ψ y = (φ x - φ y) * ψ x + φ y * (ψ x - ψ y) by ring]
    calc |(φ x - φ y) * ψ x + φ y * (ψ x - ψ y)|
        ≤ |(φ x - φ y) * ψ x| + |φ y * (ψ x - ψ y)| := abs_add_le _ _
      _ = |φ x - φ y| * |ψ x| + |φ y| * |ψ x - ψ y| := by rw [abs_mul, abs_mul]
      _ ≤ (L₁ * dist x y) * M₂ + M₁ * (L₂ * dist x y) :=
          add_le_add
            (mul_le_mul (hL₁ x y) ((hB₂ x).trans (le_max_left _ _)) (abs_nonneg _) (by positivity))
            (mul_le_mul ((hB₁ y).trans (le_max_left _ _)) (hL₂ x y) (abs_nonneg _) hM₁0)
      _ = (M₂ * L₁ + M₁ * L₂) * dist x y := by ring

/-- Pointwise `max` with a constant preserves bounded Lipschitz functions. -/
theorem IsBoundedLipschitz.max_const {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : IsBoundedLipschitz φ) (c : ℝ) : IsBoundedLipschitz (fun x ↦ max (φ x) c) := by
  obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hφ
  refine ⟨⟨max B |c|, fun x ↦ ?_⟩, ⟨L, hL0, fun x y ↦ ?_⟩⟩
  · rcases le_total (φ x) c with h | h
    · simp only [max_eq_right h, le_max_right]
    · simp only [max_eq_left h]; exact (hB x).trans (le_max_left _ _)
  · exact (abs_max_sub_max_le_abs (φ x) (φ y) c).trans (hL x y)

private lemma abs_min_sub_min_le (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb <;>
    simp only [min_eq_left, min_eq_right, *] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]

/-- Pointwise `min` with a constant preserves bounded Lipschitz functions. -/
theorem IsBoundedLipschitz.min_const {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : IsBoundedLipschitz φ) (c : ℝ) : IsBoundedLipschitz (fun x ↦ min (φ x) c) := by
  obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hφ
  refine ⟨⟨max B |c|, fun x ↦ ?_⟩, ⟨L, hL0, fun x y ↦ ?_⟩⟩
  · rcases le_total (φ x) c with h | h
    · simp only [min_eq_left h]; exact (hB x).trans (le_max_left _ _)
    · simp only [min_eq_right h, le_max_right]
  · exact (abs_min_sub_min_le (φ x) (φ y) c).trans (hL x y)

/-- Slicing `φ : X × Y → ℝ` along the second coordinate preserves `IsBoundedLipschitz`. -/
theorem IsBoundedLipschitz.slice_right {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {φ : X × Y → ℝ} (hφ : IsBoundedLipschitz φ) (x : X) :
    IsBoundedLipschitz (fun y : Y ↦ φ (x, y)) := by
  obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hφ
  refine ⟨⟨B, fun y ↦ hB (x, y)⟩, ⟨L, hL0, fun y₁ y₂ ↦ ?_⟩⟩
  calc |φ (x, y₁) - φ (x, y₂)| ≤ L * dist (x, y₁) (x, y₂) := hL (x, y₁) (x, y₂)
    _ = L * dist y₁ y₂ := by simp

end LipschitzDefs

/-! ### 2. Coordinatewise clamping onto `[-N, N]^n` -/

section Clamping

/-- Symmetric clamping `clampR N x = max (-N) (min N x)` onto `[-N, N]`. -/
@[expose] def clampR (N x : ℝ) : ℝ := max (-N) (min N x)

/-- Definitional unfolding of `clampR`. -/
theorem clampR_def (N x : ℝ) : clampR N x = max (-N) (min N x) := rfl

/-- Pointwise evaluation of `clampR`. -/
@[simp, grind =] theorem clampR_apply (N x : ℝ) : clampR N x = max (-N) (min N x) := rfl

/-- On `|x| ≤ N`, `clampR N x = x`. -/
theorem clampR_eq_self {N x : ℝ} (hx : |x| ≤ N) : clampR N x = x := by
  rcases abs_le.mp hx with ⟨hlo, hhi⟩
  rw [clampR_apply, min_eq_right hhi, max_eq_right hlo]

/-- For `0 ≤ N`, `|clampR N x| ≤ N`. -/
theorem abs_clampR_le {N : ℝ} (hN : 0 ≤ N) (x : ℝ) : |clampR N x| ≤ N := by
  rw [clampR_apply, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- `clampR N` is `1`-Lipschitz on `ℝ`. -/
theorem abs_clampR_sub_clampR_le (N x y : ℝ) : |clampR N x - clampR N y| ≤ |x - y| := by
  rw [clampR_apply, clampR_apply]
  have h1 : |max (-N) (min N x) - max (-N) (min N y)| ≤ |min N x - min N y| := by
    simpa only [max_comm (-N)] using abs_max_sub_max_le_abs (min N x) (min N y) (-N)
  have h2 : |min N x - min N y| ≤ |x - y| := by
    simpa only [min_comm N] using abs_min_sub_min_le x y N
  exact h1.trans h2

/-- For `0 ≤ N`, `|clampR N x - x| ≤ |x|`. -/
theorem abs_clampR_sub_self_le {N : ℝ} (hN : 0 ≤ N) (x : ℝ) : |clampR N x - x| ≤ |x| := by
  rcases le_or_gt |x| N with hx | hx
  · rw [clampR_eq_self hx, sub_self, abs_zero]
    exact abs_nonneg x
  · rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx ⊢
      rw [clampR_apply, min_eq_left hx.le, max_eq_right (by linarith),
        abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_nonpos hx0] at hx ⊢
      rw [clampR_apply, min_eq_right (by linarith), max_eq_left (by linarith),
        abs_of_nonneg (by linarith)]
      linarith

/-- Power truncation bound: for `0 < N` and `1 < r`, `|clampR N x - x| ≤ |x| ^ r / N ^ (r - 1)`. -/
theorem abs_clampR_sub_self_le_rpow_div {N r : ℝ} (hN : 0 < N) (hr : 1 < r) (x : ℝ) :
    |clampR N x - x| ≤ |x| ^ r / N ^ (r - 1) := by
  rcases le_or_gt |x| N with hx | hx
  · rw [clampR_eq_self hx, sub_self, abs_zero]
    positivity
  · have hx_pos : 0 < |x| := hN.trans hx
    have h1 : (1 : ℝ) ≤ (|x| / N) ^ (r - 1) :=
      Real.one_le_rpow ((one_le_div hN).mpr hx.le) (by linarith)
    calc |clampR N x - x| ≤ |x| := abs_clampR_sub_self_le hN.le x
      _ = |x| * 1 := (mul_one _).symm
      _ ≤ |x| * (|x| / N) ^ (r - 1) := mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
      _ = |x| * (|x| ^ (r - 1) / N ^ (r - 1)) := by
          rw [Real.div_rpow (abs_nonneg x) hN.le]
      _ = (|x| ^ (1 : ℝ) * |x| ^ (r - 1)) / N ^ (r - 1) := by
          rw [Real.rpow_one]; ring
      _ = |x| ^ r / N ^ (r - 1) := by
          rw [← Real.rpow_add hx_pos, show (1 : ℝ) + (r - 1) = r by ring]

/-- Coordinatewise clamping `clampVec N x` on `Fin n → ℝ`. -/
@[expose] def clampVec {n : ℕ} (N : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ clampR N (x i)

/-- Definitional unfolding of `clampVec`. -/
theorem clampVec_def {n : ℕ} (N : ℝ) (x : Fin n → ℝ) :
    clampVec N x = fun i ↦ clampR N (x i) := rfl

/-- Pointwise evaluation of `clampVec`. -/
@[simp, grind =] theorem clampVec_apply {n : ℕ} (N : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    clampVec N x i = clampR N (x i) := rfl

/-- `clampVec N` is `1`-Lipschitz on `Fin n → ℝ`. -/
theorem dist_clampVec_le {n : ℕ} (N : ℝ) (x y : Fin n → ℝ) :
    dist (clampVec N x) (clampVec N y) ≤ dist x y := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg dist_nonneg]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, clampVec_apply, clampVec_apply]
  exact (abs_clampR_sub_clampR_le N (x i) (y i)).trans
    (by simpa [Real.norm_eq_abs, dist_eq_norm] using norm_le_pi_norm (x - y) i)

/-- Truncation distance `dist (clampVec N x) x` bounded by the `L^r` coordinate sum. -/
theorem dist_clampVec_self_le_sum_rpow_div {n : ℕ} {N r : ℝ} (hN : 0 < N) (hr : 1 < r)
    (x : Fin n → ℝ) :
    dist (clampVec N x) x ≤ (∑ i : Fin n, |x i| ^ r) / N ^ (r - 1) := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, clampVec_apply]
  exact (abs_clampR_sub_self_le_rpow_div hN hr (x i)).trans
    (div_le_div_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) r) (Finset.mem_univ i))
      (by positivity))

/-- Postcomposing any `L`-Lipschitz function on `Fin n → ℝ` with `clampVec N` (`0 ≤ N`) produces a
bounded Lipschitz function. -/
theorem isBoundedLipschitz_comp_clampVec {n : ℕ} {L N : ℝ} (hN : 0 ≤ N)
    {φ : (Fin n → ℝ) → ℝ} (hφ : IsLipschitzWith L φ) :
    IsBoundedLipschitz (fun x : Fin n → ℝ ↦ φ (clampVec N x)) := by
  refine ⟨⟨|φ 0| + L * N, fun x ↦ ?_⟩, ⟨L, hφ.1, fun x y ↦ ?_⟩⟩
  · have hdist : dist (clampVec N x) 0 ≤ N := by
      rw [dist_eq_norm, sub_zero, pi_norm_le_iff_of_nonneg hN]
      intro i
      rw [Real.norm_eq_abs, clampVec_apply]
      exact abs_clampR_le hN (x i)
    calc |φ (clampVec N x)|
        = |(φ (clampVec N x) - φ 0) + φ 0| := by ring_nf
      _ ≤ |φ (clampVec N x) - φ 0| + |φ 0| := abs_add_le _ _
      _ ≤ L * dist (clampVec N x) 0 + |φ 0| := add_le_add (hφ.2 _ _) le_rfl
      _ ≤ L * N + |φ 0| := add_le_add (mul_le_mul_of_nonneg_left hdist hφ.1) le_rfl
      _ = |φ 0| + L * N := add_comm _ _
  · exact (hφ.2 (clampVec N x) (clampVec N y)).trans
      (mul_le_mul_of_nonneg_left (dist_clampVec_le N x y) hφ.1)

end Clamping

/-! ### 3. Sublinear expectation spaces and norm completeness -/

section SublinearExpectationSpaces

/-- Carrier and expectation functional of a sublinear expectation space `(Ω, ℋ, 𝔼̂)`. -/
@[ext]
structure SublinearExpectationSpace (Ω : Type*) where
  /-- Linear space `ℋ` of random variables on `Ω`. -/
  carrier : Submodule ℝ (Ω → ℝ)
  /-- Sublinear expectation functional `𝔼̂ : ℋ → ℝ`. -/
  expect : carrier → ℝ

/-- Axioms for a sublinear expectation space `(Ω, ℋ, 𝔼̂)`. -/
@[expose] def IsSublinearExpectationSpace {Ω : Type*} (S : SublinearExpectationSpace Ω) : Prop :=
  (∀ c : ℝ, (fun _ : Ω ↦ c) ∈ S.carrier) ∧
  (∀ {X : Ω → ℝ}, X ∈ S.carrier → (fun ω ↦ |X ω|) ∈ S.carrier) ∧
  (∀ {n : ℕ} {φ : (Fin n → ℝ) → ℝ}, IsBoundedLipschitz φ →
    ∀ {X : Fin n → Ω → ℝ}, (∀ i, X i ∈ S.carrier) →
      (fun ω ↦ φ (fun i ↦ X i ω)) ∈ S.carrier) ∧
  (∀ {X Y : S.carrier}, (∀ ω, X.1 ω ≤ Y.1 ω) → S.expect X ≤ S.expect Y) ∧
  (∀ (c : ℝ) (hc : (fun _ : Ω ↦ c) ∈ S.carrier), S.expect ⟨fun _ ↦ c, hc⟩ = c) ∧
  (∀ X Y : S.carrier, S.expect (X + Y) ≤ S.expect X + S.expect Y) ∧
  (∀ {c : ℝ}, 0 ≤ c → ∀ X : S.carrier, S.expect (c • X) = c * S.expect X)

/-- Definitional unfolding of `IsSublinearExpectationSpace`. -/
theorem isSublinearExpectationSpace_def {Ω : Type*} (S : SublinearExpectationSpace Ω) :
    IsSublinearExpectationSpace S =
      ((∀ c : ℝ, (fun _ : Ω ↦ c) ∈ S.carrier) ∧
      (∀ {X : Ω → ℝ}, X ∈ S.carrier → (fun ω ↦ |X ω|) ∈ S.carrier) ∧
      (∀ {n : ℕ} {φ : (Fin n → ℝ) → ℝ}, IsBoundedLipschitz φ →
        ∀ {X : Fin n → Ω → ℝ}, (∀ i, X i ∈ S.carrier) →
          (fun ω ↦ φ (fun i ↦ X i ω)) ∈ S.carrier) ∧
      (∀ {X Y : S.carrier}, (∀ ω, X.1 ω ≤ Y.1 ω) → S.expect X ≤ S.expect Y) ∧
      (∀ (c : ℝ) (hc : (fun _ : Ω ↦ c) ∈ S.carrier), S.expect ⟨fun _ ↦ c, hc⟩ = c) ∧
      (∀ X Y : S.carrier, S.expect (X + Y) ≤ S.expect X + S.expect Y) ∧
      (∀ {c : ℝ}, 0 ≤ c → ∀ X : S.carrier, S.expect (c • X) = c * S.expect X)) := rfl

/-- Characterization of `IsSublinearExpectationSpace`. -/
@[simp, grind =] theorem isSublinearExpectationSpace_iff {Ω : Type*}
    {S : SublinearExpectationSpace Ω} :
    IsSublinearExpectationSpace S ↔
      (∀ c : ℝ, (fun _ : Ω ↦ c) ∈ S.carrier) ∧
      (∀ {X : Ω → ℝ}, X ∈ S.carrier → (fun ω ↦ |X ω|) ∈ S.carrier) ∧
      (∀ {n : ℕ} {φ : (Fin n → ℝ) → ℝ}, IsBoundedLipschitz φ →
        ∀ {X : Fin n → Ω → ℝ}, (∀ i, X i ∈ S.carrier) →
          (fun ω ↦ φ (fun i ↦ X i ω)) ∈ S.carrier) ∧
      (∀ {X Y : S.carrier}, (∀ ω, X.1 ω ≤ Y.1 ω) → S.expect X ≤ S.expect Y) ∧
      (∀ (c : ℝ) (hc : (fun _ : Ω ↦ c) ∈ S.carrier), S.expect ⟨fun _ ↦ c, hc⟩ = c) ∧
      (∀ X Y : S.carrier, S.expect (X + Y) ≤ S.expect X + S.expect Y) ∧
      (∀ {c : ℝ}, 0 ≤ c → ∀ X : S.carrier, S.expect (c • X) = c * S.expect X) := Iff.rfl

namespace IsSublinearExpectationSpace

variable {Ω : Type*} {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
include hS

/-- Constant functions belong to `S.carrier`. -/
theorem const_mem (c : ℝ) : (fun _ : Ω ↦ c) ∈ S.carrier := hS.1 c

/-- Pointwise absolute values belong to `S.carrier`. -/
theorem abs_mem {X : Ω → ℝ} (hX : X ∈ S.carrier) : (fun ω ↦ |X ω|) ∈ S.carrier := hS.2.1 hX

/-- Closure under `C_{b,Lip}(ℝ^n)` composition. -/
theorem comp_mem {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : IsBoundedLipschitz φ)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier) :
    (fun ω ↦ φ (fun i ↦ X i ω)) ∈ S.carrier := hS.2.2.1 hφ hX

/-- Closure under unary `C_{b,Lip}(ℝ)` composition. -/
theorem comp_one_mem {φ : ℝ → ℝ} (hφ : IsBoundedLipschitz φ) {X : Ω → ℝ}
    (hX : X ∈ S.carrier) : (fun ω ↦ φ (X ω)) ∈ S.carrier := by
  let ψ : (Fin 1 → ℝ) → ℝ := fun v ↦ φ (v 0)
  have hψ : IsBoundedLipschitz ψ := by
    obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hφ
    refine ⟨⟨B, fun v ↦ hB (v 0)⟩, ⟨L, hL0, fun u v ↦ ?_⟩⟩
    exact (hL (u 0) (v 0)).trans (mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs, dist_eq_norm] using norm_le_pi_norm (u - v) 0) hL0)
  exact hS.comp_mem hψ (X := fun _ : Fin 1 ↦ X) fun _ ↦ hX

/-- Monotonicity of `S.expect`. -/
theorem mono {X Y : S.carrier} (hXY : ∀ ω, X.1 ω ≤ Y.1 ω) : S.expect X ≤ S.expect Y :=
  hS.2.2.2.1 hXY

/-- Constant preservation of `S.expect`. -/
theorem expect_const (c : ℝ) (hc : (fun _ : Ω ↦ c) ∈ S.carrier := hS.const_mem c) :
    S.expect ⟨fun _ ↦ c, hc⟩ = c := hS.2.2.2.2.1 c hc

/-- Subadditivity of `S.expect`. -/
theorem add_le (X Y : S.carrier) : S.expect (X + Y) ≤ S.expect X + S.expect Y :=
  hS.2.2.2.2.2.1 X Y

/-- Positive homogeneity of `S.expect`. -/
theorem smul_eq (c : ℝ) (hc : 0 ≤ c) (X : S.carrier) : S.expect (c • X) = c * S.expect X :=
  hS.2.2.2.2.2.2 hc X

/-- Distinguished unit random variable `ω ↦ 1` in `S.carrier`. -/
@[expose] def unitRV : S.carrier := ⟨fun _ ↦ 1, hS.const_mem 1⟩

/-- Definitional unfolding of `unitRV`. -/
theorem unitRV_def : hS.unitRV = ⟨fun _ ↦ 1, hS.const_mem 1⟩ := rfl

/-- Pointwise evaluation of `unitRV`. -/
@[simp, grind =] theorem unitRV_apply (ω : Ω) : hS.unitRV.1 ω = 1 := rfl

/-- Bridge to `ProbabilityTheory.IsSublinearExpectation` on `S.carrier`. -/
theorem isSublinearExpectation :
    ProbabilityTheory.IsSublinearExpectation hS.unitRV S.expect := by
  rw [ProbabilityTheory.isSublinearExpectation_iff, ProbabilityTheory.isNonlinearExpectation_iff,
    Subadditive.isSublinear_iff]
  refine ⟨⟨fun _ _ hxy ↦ hS.mono hxy, fun c ↦ ?_⟩, hS.add_le, fun {_} X hc ↦ hS.smul_eq _ hc X⟩
  have h : c • hS.unitRV = ⟨fun _ ↦ c, hS.const_mem c⟩ := by ext ω; simp
  rw [h, hS.expect_const]

/-- `S.expect 0 = 0`. -/
theorem expect_zero : S.expect 0 = 0 := hS.isSublinearExpectation.map_zero

/-- Cash-additivity `S.expect (X + c • unitRV) = S.expect X + c`. -/
theorem expect_add_const (X : S.carrier) (c : ℝ) :
    S.expect (X + c • hS.unitRV) = S.expect X + c :=
  hS.isSublinearExpectation.map_add_smul X c

/-- Cash-subtractivity `S.expect (X - c • unitRV) = S.expect X - c`. -/
theorem expect_sub_const (X : S.carrier) (c : ℝ) :
    S.expect (X - c • hS.unitRV) = S.expect X - c :=
  hS.isSublinearExpectation.map_sub_smul X c

/-- Lower expectation is at most upper expectation: `-S.expect (-X) ≤ S.expect X`. -/
theorem neg_expect_neg_le (X : S.carrier) : -S.expect (-X) ≤ S.expect X := by
  have h := hS.add_le X (-X)
  rw [add_neg_cancel, hS.expect_zero] at h
  linarith

/-- Modulus bound `|S.expect X| ≤ S.expect |X|`. -/
theorem abs_expect_le_abs (X : S.carrier) :
    |S.expect X| ≤ S.expect ⟨fun ω ↦ |X.1 ω|, hS.abs_mem X.2⟩ := by
  let absX : S.carrier := ⟨fun ω ↦ |X.1 ω|, hS.abs_mem X.2⟩
  exact abs_le.mpr ⟨by linarith [hS.mono (X := -absX) (Y := X) fun ω ↦ neg_abs_le (X.1 ω),
    hS.neg_expect_neg_le absX], hS.mono fun ω ↦ le_abs_self (X.1 ω)⟩

/-- Difference modulus bound `|S.expect X - S.expect Y| ≤ S.expect |X - Y|`. -/
theorem abs_expect_sub_le (X Y : S.carrier) :
    |S.expect X - S.expect Y| ≤ S.expect ⟨fun ω ↦ |X.1 ω - Y.1 ω|, hS.abs_mem (X - Y).2⟩ := by
  rw [abs_le]
  let absDiff : S.carrier := ⟨fun ω ↦ |X.1 ω - Y.1 ω|, hS.abs_mem (X - Y).2⟩
  have h1 : S.expect X ≤ S.expect Y + S.expect absDiff := by
    refine (hS.mono (Y := Y + absDiff) fun ω ↦ ?_).trans (hS.add_le Y absDiff)
    simp only [absDiff, Submodule.coe_add, Pi.add_apply]
    linarith [le_abs_self (X.1 ω - Y.1 ω)]
  have h2 : S.expect Y ≤ S.expect X + S.expect absDiff := by
    refine (hS.mono (Y := X + absDiff) fun ω ↦ ?_).trans (hS.add_le X absDiff)
    simp only [absDiff, Submodule.coe_add, Pi.add_apply]
    linarith [neg_le_abs (X.1 ω - Y.1 ω)]
  exact ⟨by linarith, by linarith⟩

/-- Slicing `φ ∈ C_{b,Lip}(ℝ^k × ℝ)` along `Z ∈ S.carrier` yields a function in `C_{b,Lip}(ℝ^k)`. -/
theorem isBoundedLipschitz_iteratedSlice {k : ℕ} (φ : (Fin k → ℝ) × ℝ → ℝ)
    (hφ : IsBoundedLipschitz φ) {Z : Ω → ℝ} (hZ : Z ∈ S.carrier) :
    IsBoundedLipschitz (fun x : Fin k → ℝ ↦
      S.expect ⟨fun ω ↦ φ (x, Z ω), hS.comp_one_mem (IsBoundedLipschitz.slice_right hφ x) hZ⟩) := by
  have hφ₀ : IsBoundedLipschitz φ := hφ
  obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hφ
  refine ⟨⟨B, fun x ↦ ?_⟩, ⟨L, hL0, fun x y ↦ ?_⟩⟩
  · refine (hS.abs_expect_le_abs _).trans ?_
    exact (hS.mono (Y := B • hS.unitRV) fun ω ↦ by simpa using hB (x, Z ω)).trans_eq
      (by have h : B • hS.unitRV = ⟨fun _ ↦ B, hS.const_mem B⟩ := by ext ω; simp
          rw [h, hS.expect_const])
  · rw [abs_le]
    have hpt1 : ∀ ω, φ (x, Z ω) ≤ φ (y, Z ω) + L * dist x y := fun ω ↦ by
      have hxy := (le_abs_self _).trans (hL (x, Z ω) (y, Z ω))
      have hdist : dist (x, Z ω) (y, Z ω) = dist x y := by simp
      rw [hdist] at hxy
      linarith
    have hpt2 : ∀ ω, φ (y, Z ω) ≤ φ (x, Z ω) + L * dist x y := fun ω ↦ by
      have hyx := (le_abs_self _).trans (hL (y, Z ω) (x, Z ω))
      have hdist : dist (y, Z ω) (x, Z ω) = dist x y := by simp [dist_comm]
      rw [hdist] at hyx
      linarith
    have h1 := (hS.mono
      (X := ⟨fun ω ↦ φ (x, Z ω), hS.comp_one_mem (IsBoundedLipschitz.slice_right hφ₀ x) hZ⟩)
      (Y := ⟨fun ω ↦ φ (y, Z ω), hS.comp_one_mem (IsBoundedLipschitz.slice_right hφ₀ y) hZ⟩ +
        (L * dist x y) • hS.unitRV)
      fun ω ↦ by simpa using hpt1 ω).trans_eq (hS.expect_add_const _ _)
    have h2 := (hS.mono
      (X := ⟨fun ω ↦ φ (y, Z ω), hS.comp_one_mem (IsBoundedLipschitz.slice_right hφ₀ y) hZ⟩)
      (Y := ⟨fun ω ↦ φ (x, Z ω), hS.comp_one_mem (IsBoundedLipschitz.slice_right hφ₀ x) hZ⟩ +
        (L * dist x y) • hS.unitRV)
      fun ω ↦ by simpa using hpt2 ω).trans_eq (hS.expect_add_const _ _)
    exact ⟨by linarith, by linarith⟩

end IsSublinearExpectationSpace

/-- Completeness of `(Ω, ℋ, 𝔼̂)`: sequential Cauchy completeness under `𝔼̂[|·|]` together with
norm-dominated closure in `Ω → ℝ`. -/
@[expose] def IsComplete {Ω : Type*} (S : SublinearExpectationSpace Ω) : Prop :=
  (∀ u : ℕ → S.carrier,
    (∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      ∃ hmn : (fun ω ↦ |(u m).1 ω - (u n).1 ω|) ∈ S.carrier,
        S.expect ⟨fun ω ↦ |(u m).1 ω - (u n).1 ω|, hmn⟩ < ε) →
    ∃ limit : S.carrier, ∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ hn : (fun ω ↦ |(u n).1 ω - limit.1 ω|) ∈ S.carrier,
        S.expect ⟨fun ω ↦ |(u n).1 ω - limit.1 ω|, hn⟩ < ε) ∧
  (∀ Y : Ω → ℝ,
    (∀ ε > 0, ∃ U ∈ S.carrier, ∃ Z : Ω → ℝ, ∃ hZ : Z ∈ S.carrier,
      (∀ ω, |U ω - Y ω| ≤ Z ω) ∧ S.expect ⟨Z, hZ⟩ < ε) →
    Y ∈ S.carrier)

/-- Definitional unfolding of `IsComplete`. -/
theorem isComplete_def {Ω : Type*} (S : SublinearExpectationSpace Ω) :
    IsComplete S =
      ((∀ u : ℕ → S.carrier,
        (∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
          ∃ hmn : (fun ω ↦ |(u m).1 ω - (u n).1 ω|) ∈ S.carrier,
            S.expect ⟨fun ω ↦ |(u m).1 ω - (u n).1 ω|, hmn⟩ < ε) →
        ∃ limit : S.carrier, ∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ∃ hn : (fun ω ↦ |(u n).1 ω - limit.1 ω|) ∈ S.carrier,
            S.expect ⟨fun ω ↦ |(u n).1 ω - limit.1 ω|, hn⟩ < ε) ∧
      (∀ Y : Ω → ℝ,
        (∀ ε > 0, ∃ U ∈ S.carrier, ∃ Z : Ω → ℝ, ∃ hZ : Z ∈ S.carrier,
          (∀ ω, |U ω - Y ω| ≤ Z ω) ∧ S.expect ⟨Z, hZ⟩ < ε) →
        Y ∈ S.carrier)) := rfl

/-- Characterization of `IsComplete`. -/
@[simp, grind =] theorem isComplete_iff {Ω : Type*} {S : SublinearExpectationSpace Ω} :
    IsComplete S ↔
      (∀ u : ℕ → S.carrier,
        (∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
          ∃ hmn : (fun ω ↦ |(u m).1 ω - (u n).1 ω|) ∈ S.carrier,
            S.expect ⟨fun ω ↦ |(u m).1 ω - (u n).1 ω|, hmn⟩ < ε) →
        ∃ limit : S.carrier, ∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ∃ hn : (fun ω ↦ |(u n).1 ω - limit.1 ω|) ∈ S.carrier,
            S.expect ⟨fun ω ↦ |(u n).1 ω - limit.1 ω|, hn⟩ < ε) ∧
      (∀ Y : Ω → ℝ,
        (∀ ε > 0, ∃ U ∈ S.carrier, ∃ Z : Ω → ℝ, ∃ hZ : Z ∈ S.carrier,
          (∀ ω, |U ω - Y ω| ≤ Z ω) ∧ S.expect ⟨Z, hZ⟩ < ε) →
        Y ∈ S.carrier) := Iff.rfl

/-- In a complete sublinear expectation space, if `X_1, …, X_n ∈ ℋ` have finite `r`-th absolute
moments (`r > 1`), then `φ(X_1, …, X_n) ∈ ℋ` for every `φ ∈ C_{Lip}(ℝ^n)`. -/
theorem IsComplete.comp_lipschitz_mem {Ω : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) (hcomp : IsComplete S) {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier) {r : ℝ} (hr : 1 < r)
    (hXr : ∀ i, (fun ω ↦ |X i ω| ^ r) ∈ S.carrier)
    {φ : (Fin n → ℝ) → ℝ} (hφ : IsLipschitz φ) :
    (fun ω ↦ φ (fun i ↦ X i ω)) ∈ S.carrier := by
  obtain ⟨L, hL0, hL⟩ := hφ
  have hφ_lip : IsLipschitzWith L φ := ⟨hL0, hL⟩
  refine hcomp.2 _ fun ε hε ↦ ?_
  let sumPow : S.carrier := ∑ i : Fin n, ⟨fun ω ↦ |X i ω| ^ r, hXr i⟩
  have hsumPow_nn : 0 ≤ S.expect sumPow := by
    have h0 : (0 : S.carrier) ≤ sumPow := fun ω ↦ by
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply, sumPow, Submodule.coe_sum, Finset.sum_apply]
      exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (X i ω)) r
    simpa only [hS.expect_zero] using hS.mono h0
  let M : ℝ := L * (S.expect sumPow + 1)
  have hM_nn : 0 ≤ M := mul_nonneg hL0 (by linarith)
  let N : ℝ := max 1 ((2 * M / ε) ^ (1 / (r - 1)))
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hφN : IsBoundedLipschitz (fun x : Fin n → ℝ ↦ φ (clampVec N x)) :=
    isBoundedLipschitz_comp_clampVec hN_pos.le hφ_lip
  refine ⟨fun ω ↦ φ (clampVec N (fun i ↦ X i ω)), hS.comp_mem hφN hX,
    (L / N ^ (r - 1)) • sumPow.1, S.carrier.smul_mem _ sumPow.2, fun ω ↦ ?_, ?_⟩
  · calc |φ (clampVec N (fun i ↦ X i ω)) - φ (fun i ↦ X i ω)|
        ≤ L * dist (clampVec N (fun i ↦ X i ω)) (fun i ↦ X i ω) := hL _ _
      _ ≤ L * ((∑ i : Fin n, |X i ω| ^ r) / N ^ (r - 1)) :=
          mul_le_mul_of_nonneg_left (dist_clampVec_self_le_sum_rpow_div hN_pos hr _) hL0
      _ = ((L / N ^ (r - 1)) • sumPow.1) ω := by
          simp only [sumPow, Pi.smul_apply, smul_eq_mul, Submodule.coe_sum, Finset.sum_apply]
          ring
  · have hcoe : (⟨(L / N ^ (r - 1)) • sumPow.1, S.carrier.smul_mem _ sumPow.2⟩ : S.carrier) =
        (L / N ^ (r - 1)) • sumPow := rfl
    rw [hcoe, hS.smul_eq _ (by positivity)]
    have hr1 : 0 < r - 1 := by linarith
    have hNr : 2 * M / ε ≤ N ^ (r - 1) := by
      calc 2 * M / ε = ((2 * M / ε) ^ (1 / (r - 1))) ^ (r - 1) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr1.ne', Real.rpow_one]
        _ ≤ N ^ (r - 1) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hr1.le
    calc (L / N ^ (r - 1)) * S.expect sumPow
        ≤ (L / N ^ (r - 1)) * (S.expect sumPow + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = M / N ^ (r - 1) := by simp only [M]; ring
      _ ≤ M / (2 * M / ε) := by
          rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
          · rw [← hM0, zero_div, zero_div]
          · exact div_le_div_of_nonneg_left hM_nn (by positivity) hNr
      _ ≤ ε / 2 := by
          rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
          · rw [← hM0, zero_div]; exact div_nonneg hε.le zero_le_two
          · rw [div_div_eq_mul_div, mul_comm M ε, mul_div_mul_right _ _ hM_pos.ne']
      _ < ε := by linarith

/-- Unary specialization of `IsComplete.comp_lipschitz_mem` for `φ ∈ C_{Lip}(ℝ)`. -/
theorem IsComplete.comp_lipschitz_one_mem {Ω : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) (hcomp : IsComplete S)
    {X : Ω → ℝ} (hX : X ∈ S.carrier) {r : ℝ} (hr : 1 < r)
    (hXr : (fun ω ↦ |X ω| ^ r) ∈ S.carrier) {φ : ℝ → ℝ} (hφ : IsLipschitz φ) :
    (fun ω ↦ φ (X ω)) ∈ S.carrier := by
  let ψ : (Fin 1 → ℝ) → ℝ := fun v ↦ φ (v 0)
  have hψ : IsLipschitz ψ := by
    obtain ⟨L, hL0, hL⟩ := hφ
    refine ⟨L, hL0, fun u v ↦ ?_⟩
    exact (hL (u 0) (v 0)).trans (mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs, dist_eq_norm] using norm_le_pi_norm (u - v) 0) hL0)
  exact hcomp.comp_lipschitz_mem hS (X := fun _ : Fin 1 ↦ X) (fun _ ↦ hX) hr (fun _ ↦ hXr) hψ

end SublinearExpectationSpaces

/-! ### 4. Identical distribution, independence, and coordinate filtration -/

section IndependenceAndFiltration

/-- Two random variables `X, Y` on `(Ω, ℋ, 𝔼̂)` are identically distributed (`X =^d Y`) if
`𝔼̂[φ(X)] = 𝔼̂[φ(Y)]` for all `φ ∈ C_{b,Lip}(ℝ)`. -/
@[expose] def IdenticallyDistributed {Ω : Type*} (S : SublinearExpectationSpace Ω) (X Y : Ω → ℝ) :
    Prop :=
  ∀ φ : ℝ → ℝ, IsBoundedLipschitz φ →
    ∀ (hX : (fun ω ↦ φ (X ω)) ∈ S.carrier) (hY : (fun ω ↦ φ (Y ω)) ∈ S.carrier),
      S.expect ⟨fun ω ↦ φ (X ω), hX⟩ = S.expect ⟨fun ω ↦ φ (Y ω), hY⟩

/-- Definitional unfolding of `IdenticallyDistributed`. -/
theorem identicallyDistributed_def {Ω : Type*} (S : SublinearExpectationSpace Ω) (X Y : Ω → ℝ) :
    IdenticallyDistributed S X Y =
      (∀ φ : ℝ → ℝ, IsBoundedLipschitz φ →
        ∀ (hX : (fun ω ↦ φ (X ω)) ∈ S.carrier) (hY : (fun ω ↦ φ (Y ω)) ∈ S.carrier),
          S.expect ⟨fun ω ↦ φ (X ω), hX⟩ = S.expect ⟨fun ω ↦ φ (Y ω), hY⟩) := rfl

/-- Characterization of `IdenticallyDistributed`. -/
@[simp, grind =] theorem identicallyDistributed_iff {Ω : Type*} {S : SublinearExpectationSpace Ω}
    {X Y : Ω → ℝ} :
    IdenticallyDistributed S X Y ↔
      ∀ φ : ℝ → ℝ, IsBoundedLipschitz φ →
        ∀ (hX : (fun ω ↦ φ (X ω)) ∈ S.carrier) (hY : (fun ω ↦ φ (Y ω)) ∈ S.carrier),
          S.expect ⟨fun ω ↦ φ (X ω), hX⟩ = S.expect ⟨fun ω ↦ φ (Y ω), hY⟩ := Iff.rfl

/-- Symmetry of `IdenticallyDistributed`. -/
theorem IdenticallyDistributed.symm {Ω : Type*} {S : SublinearExpectationSpace Ω} {X Y : Ω → ℝ}
    (h : IdenticallyDistributed S X Y) : IdenticallyDistributed S Y X :=
  fun φ hφ hY hX ↦ (h φ hφ hX hY).symm

/-- `Z` is independent of `Y : Ω → Fin k → ℝ` under `(Ω, ℋ, 𝔼̂)` (Definition 2.3). -/
@[expose] def IsIndependentOf {Ω : Type*} {k : ℕ} (S : SublinearExpectationSpace Ω)
    (Y : Ω → Fin k → ℝ) (Z : Ω → ℝ) : Prop :=
  ∀ (φ : (Fin k → ℝ) × ℝ → ℝ), IsBoundedLipschitz φ →
    ∃ (hSlice : ∀ x : Fin k → ℝ, (fun ω ↦ φ (x, Z ω)) ∈ S.carrier)
      (hJoint : (fun ω ↦ φ (Y ω, Z ω)) ∈ S.carrier)
      (hIter : (fun ω ↦ S.expect ⟨fun ω' ↦ φ (Y ω, Z ω'), hSlice (Y ω)⟩) ∈ S.carrier),
      S.expect ⟨fun ω ↦ φ (Y ω, Z ω), hJoint⟩ =
        S.expect ⟨fun ω ↦ S.expect ⟨fun ω' ↦ φ (Y ω, Z ω'), hSlice (Y ω)⟩, hIter⟩

/-- Definitional unfolding of `IsIndependentOf`. -/
theorem isIndependentOf_def {Ω : Type*} {k : ℕ} (S : SublinearExpectationSpace Ω)
    (Y : Ω → Fin k → ℝ) (Z : Ω → ℝ) :
    IsIndependentOf S Y Z =
      (∀ (φ : (Fin k → ℝ) × ℝ → ℝ), IsBoundedLipschitz φ →
        ∃ (hSlice : ∀ x : Fin k → ℝ, (fun ω ↦ φ (x, Z ω)) ∈ S.carrier)
          (hJoint : (fun ω ↦ φ (Y ω, Z ω)) ∈ S.carrier)
          (hIter : (fun ω ↦ S.expect ⟨fun ω' ↦ φ (Y ω, Z ω'), hSlice (Y ω)⟩) ∈ S.carrier),
          S.expect ⟨fun ω ↦ φ (Y ω, Z ω), hJoint⟩ =
            S.expect ⟨fun ω ↦ S.expect ⟨fun ω' ↦ φ (Y ω, Z ω'), hSlice (Y ω)⟩, hIter⟩) := rfl

/-- Characterization of `IsIndependentOf`. -/
@[simp, grind =] theorem isIndependentOf_iff {Ω : Type*} {k : ℕ}
    {S : SublinearExpectationSpace Ω} {Y : Ω → Fin k → ℝ} {Z : Ω → ℝ} :
    IsIndependentOf S Y Z ↔
      ∀ (φ : (Fin k → ℝ) × ℝ → ℝ), IsBoundedLipschitz φ →
        ∃ (hSlice : ∀ x : Fin k → ℝ, (fun ω ↦ φ (x, Z ω)) ∈ S.carrier)
          (hJoint : (fun ω ↦ φ (Y ω, Z ω)) ∈ S.carrier)
          (hIter : (fun ω ↦ S.expect ⟨fun ω' ↦ φ (Y ω, Z ω'), hSlice (Y ω)⟩) ∈ S.carrier),
          S.expect ⟨fun ω ↦ φ (Y ω, Z ω), hJoint⟩ =
            S.expect ⟨fun ω ↦ S.expect ⟨fun ω' ↦ φ (Y ω, Z ω'), hSlice (Y ω)⟩, hIter⟩ :=
  Iff.rfl

/-- Every random variable `Z ∈ ℋ` is independent of any empty-tuple variable `Y : Ω → Fin 0 → ℝ`. -/
theorem isIndependentOf_zero {Ω : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) (Y : Ω → Fin 0 → ℝ) {Z : Ω → ℝ}
    (hZ : Z ∈ S.carrier) : IsIndependentOf S Y Z := by
  intro φ hφ
  let x₀ : Fin 0 → ℝ := Fin.elim0
  have hY : ∀ ω, Y ω = x₀ := fun ω ↦ Subsingleton.elim _ _
  have hSlice : ∀ x : Fin 0 → ℝ, (fun ω ↦ φ (x, Z ω)) ∈ S.carrier :=
    fun x ↦ hS.comp_one_mem (IsBoundedLipschitz.slice_right hφ x) hZ
  have hJoint : (fun ω ↦ φ (Y ω, Z ω)) ∈ S.carrier := by
    simpa only [hY] using hSlice x₀
  let c : ℝ := S.expect ⟨fun ω' ↦ φ (x₀, Z ω'), hSlice x₀⟩
  have hIter_eq : (fun ω ↦ S.expect ⟨fun ω' ↦ φ (Y ω, Z ω'), hSlice (Y ω)⟩) =
      fun _ ↦ c := by
    ext ω; congr 1; ext ω'; rw [hY ω]
  have hIter : (fun ω ↦ S.expect ⟨fun ω' ↦ φ (Y ω, Z ω'), hSlice (Y ω)⟩) ∈ S.carrier := by
    rw [hIter_eq]; exact hS.const_mem c
  refine ⟨hSlice, hJoint, hIter, ?_⟩
  have h1 : (⟨fun ω ↦ φ (Y ω, Z ω), hJoint⟩ : S.carrier) =
      ⟨fun ω' ↦ φ (x₀, Z ω'), hSlice x₀⟩ := by ext ω; simp [hY ω]
  have h2 : (⟨fun ω ↦ S.expect ⟨fun ω' ↦ φ (Y ω, Z ω'), hSlice (Y ω)⟩, hIter⟩ : S.carrier) =
      ⟨fun _ ↦ c, hS.const_mem c⟩ := by ext ω; simp [hY ω, c]
  rw [h1, h2, hS.expect_const]

/-- Sequential independence of a sequence `{X_n}_{n ≥ 0}` (Definition 2.3): for every `n ≥ 1`,
`X_n` is independent of `(X_0, …, X_{n-1})`. -/
@[expose] def IsSeqIndependent {Ω : Type*} (S : SublinearExpectationSpace Ω) (X : ℕ → Ω → ℝ) :
    Prop :=
  ∀ n : ℕ, 1 ≤ n → IsIndependentOf S (fun ω (i : Fin n) ↦ X i.1 ω) (X n)

/-- Definitional unfolding of `IsSeqIndependent`. -/
theorem isSeqIndependent_def {Ω : Type*} (S : SublinearExpectationSpace Ω) (X : ℕ → Ω → ℝ) :
    IsSeqIndependent S X =
      (∀ n : ℕ, 1 ≤ n → IsIndependentOf S (fun ω (i : Fin n) ↦ X i.1 ω) (X n)) := rfl

/-- Characterization of `IsSeqIndependent`. -/
@[simp, grind =] theorem isSeqIndependent_iff {Ω : Type*} {S : SublinearExpectationSpace Ω}
    {X : ℕ → Ω → ℝ} :
    IsSeqIndependent S X ↔
      ∀ n : ℕ, 1 ≤ n → IsIndependentOf S (fun ω (i : Fin n) ↦ X i.1 ω) (X n) := Iff.rfl

/-- For any `n : ℕ` (including `n = 0`), `X n` is independent of `(X 0, …, X (n - 1))`. -/
theorem IsSeqIndependent.isIndependentOf {Ω : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) {X : ℕ → Ω → ℝ} (hX_mem : ∀ i, X i ∈ S.carrier)
    (hX_ind : IsSeqIndependent S X) (n : ℕ) :
    IsIndependentOf S (fun ω (i : Fin n) ↦ X i.1 ω) (X n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isIndependentOf_zero hS _ (hX_mem 0)
  · exact hX_ind n hn

/-- Canonical `i`-th coordinate random variable `X̃_i(x) = x_i` on `ℝ^n` (Eq. (6)). -/
@[expose] def coordRV (n : ℕ) (i : Fin n) (x : Fin n → ℝ) : ℝ := x i

/-- Definitional unfolding of `coordRV`. -/
theorem coordRV_def (n : ℕ) (i : Fin n) (x : Fin n → ℝ) : coordRV n i x = x i := rfl

/-- Pointwise evaluation of `coordRV`. -/
@[simp, grind =] theorem coordRV_apply (n : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    coordRV n i x = x i := rfl

/-- `coordRV n i` is Borel measurable. -/
theorem measurable_coordRV (n : ℕ) (i : Fin n) : Measurable (coordRV n i) :=
  (continuous_apply i).measurable

/-- Prefix coordinate projection `ℝ^n → ℝ^{min k n}` (Eq. (6)). -/
@[expose] def coordProj (n k : ℕ) (x : Fin n → ℝ) : Fin (min k n) → ℝ :=
  fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 (min_le_right k n)⟩

/-- Definitional unfolding of `coordProj`. -/
theorem coordProj_def (n k : ℕ) (x : Fin n → ℝ) :
    coordProj n k x = fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 (min_le_right k n)⟩ := rfl

/-- Pointwise evaluation of `coordProj`. -/
@[simp, grind =] theorem coordProj_apply (n k : ℕ) (x : Fin n → ℝ) (i : Fin (min k n)) :
    coordProj n k x i = x ⟨i.1, Nat.lt_of_lt_of_le i.2 (min_le_right k n)⟩ := rfl

/-- `coordProj n k` is Borel measurable. -/
theorem measurable_coordProj (n k : ℕ) : Measurable (coordProj n k) :=
  (continuous_pi fun i ↦
    continuous_apply (⟨i.1, Nat.lt_of_lt_of_le i.2 (min_le_right k n)⟩ : Fin n)).measurable

/-- Canonical coordinate filtration `ℱ_k = σ(X̃_1, …, X̃_k)` (`ℱ_0 = {∅, ℝ^n}`) on `(ℝ^n, ℬ(ℝ^n))`
(Eq. (6)). -/
@[expose] def coordFiltration (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin n → ℝ)) where
  seq k := MeasurableSpace.comap (coordProj n k) inferInstance
  mono' j k hjk := by
    let restrict : (Fin (min k n) → ℝ) → (Fin (min j n) → ℝ) :=
      fun y i ↦ y ⟨i.1, Nat.lt_of_lt_of_le i.2 (min_le_min_right n hjk)⟩
    have hcomp : coordProj n j = restrict ∘ coordProj n k := by ext x i; rfl
    change MeasurableSpace.comap (coordProj n j) inferInstance ≤
      MeasurableSpace.comap (coordProj n k) inferInstance
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (continuous_pi fun i ↦ continuous_apply _).measurable.comap_le
  le' k := (measurable_coordProj n k).comap_le

/-- Definitional unfolding of `coordFiltration`. -/
theorem coordFiltration_def (n k : ℕ) :
    coordFiltration n k = MeasurableSpace.comap (coordProj n k) inferInstance := rfl

/-- At `k = 0`, `coordFiltration n 0 = ⊥` (`{∅, ℝ^n}`). -/
theorem coordFiltration_zero_eq_bot (n : ℕ) : coordFiltration n 0 = ⊥ := by
  rw [coordFiltration_def]
  refine le_antisymm ?_ bot_le
  rintro s ⟨t, _, rfl⟩
  by_cases h : (fun _ : Fin (min 0 n) ↦ (0 : ℝ)) ∈ t
  · have ht : t = Set.univ := by
      ext y; simp only [Set.mem_univ, iff_true]
      have hy : y = fun _ ↦ 0 := funext fun i ↦ Fin.elim0 (Fin.cast (Nat.zero_min n) i)
      rw [hy]; exact h
    rw [ht]; simp
  · have ht : t = ∅ := by
      ext y; simp only [Set.mem_empty_iff_false, iff_false]
      have hy : y = fun _ ↦ 0 := funext fun i ↦ Fin.elim0 (Fin.cast (Nat.zero_min n) i)
      rw [hy]; exact h
    rw [ht]; simp

/-- `coordFiltration n k` equals `⨆ i : Fin (min k n), σ(X̃_i)`. -/
theorem coordFiltration_eq_iSup (n k : ℕ) :
    coordFiltration n k =
      ⨆ i : Fin (min k n),
        MeasurableSpace.comap
          (coordRV n ⟨i.1, Nat.lt_of_lt_of_le i.2 (min_le_right k n)⟩) inferInstance := by
  rw [coordFiltration_def]
  have hpi : (inferInstance : MeasurableSpace (Fin (min k n) → ℝ)) =
      ⨆ i : Fin (min k n), MeasurableSpace.comap (fun y : Fin (min k n) → ℝ ↦ y i) inferInstance :=
    rfl
  rw [hpi, MeasurableSpace.comap_iSup]
  refine iSup_congr fun i ↦ ?_
  rw [MeasurableSpace.comap_comp]
  rfl

/-- Characterization of `coordFiltration n k`-measurable sets as Borel preimages under
`coordProj n k` (`{A × ℝ^{n-k} : A ∈ ℬ(ℝ^k)}`). -/
theorem measurableSet_coordFiltration_iff (n k : ℕ) {B : Set (Fin n → ℝ)} :
    MeasurableSet[coordFiltration n k] B ↔
      ∃ A : Set (Fin (min k n) → ℝ), MeasurableSet A ∧ B = coordProj n k ⁻¹' A := by
  rw [coordFiltration_def, MeasurableSpace.measurableSet_comap]
  exact ⟨fun ⟨A, hA, hB⟩ ↦ ⟨A, hA, hB.symm⟩, fun ⟨A, hA, hB⟩ ↦ ⟨A, hA, hB.symm⟩⟩

end IndependenceAndFiltration

end Papers.arxiv_2107_02465
