module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Pan Mu, Xiaoming Yuan,
   Shangzhi Zeng, Jin Zhang, "A General Descent Aggregation Framework for Gradient-based
   Bi-level Optimization", arXiv:2102.07976 (v3), https://arxiv.org/abs/2102.07976. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Papers.arxiv_2102_07976.Operators

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Bi-level Descent Aggregation: Best-Response Differentiability and Hypergradients

Existence, uniqueness, Implicit Function Theorem differentiability, and value-function
hypergradient formulas for the unconstrained strongly convex lower-level regime of the Bi-level
Descent Aggregation (BDA) framework under standard Lean axioms, together with uniform boundedness
and `C^1` smoothness of unconstrained BDA iterates.

## Main declarations

- `Papers.arxiv_2102_07976.existsUnique_mem_lowerSolSet_of_strongConvexOn`,
  `Papers.arxiv_2102_07976.lowerSolPt`,
  `Papers.arxiv_2102_07976.optimisticVal_univ_eq_apply_lowerSolPt`
- `Papers.arxiv_2102_07976.exists_compact_ball_bdaIter_univ`
- `Papers.arxiv_2102_07976.inner_fderiv_gradient_ge_of_strongConvexOn`,
  `Papers.arxiv_2102_07976.isInvertible_fderiv_gradient_of_strongConvexOn`
- `Papers.arxiv_2102_07976.lowerSolJacobian`,
  `Papers.arxiv_2102_07976.optimisticHypergrad`
- `Papers.arxiv_2102_07976.fderivWithin_lowerSolPt_eq`,
  `Papers.arxiv_2102_07976.gradientWithin_optimisticVal_univ_eq`,
  `Papers.arxiv_2102_07976.fderiv_lowerSolPt_eq`,
  `Papers.arxiv_2102_07976.gradient_optimisticVal_univ_eq`
- `Papers.arxiv_2102_07976.contDiff_one_bdaIter_univ`,
  `Papers.arxiv_2102_07976.fderiv_bdaIter_univ_succ`,
  `Papers.arxiv_2102_07976.gradient_approxVal_bdaIter_univ`

## Source correspondence

- `bda_final.tex` (`arXiv:2102.07976v3`):
  - Section 2 (``, ``, lines 143–149): exact and
    approximate hypergradient formulas.
  - Section 5.3 (``, lines 957–987): uniform boundedness of unconstrained BDA
    iterates under uniform level-boundedness of `f`.
  - Section 6 (``, lines 1005 & 1037–1043, ``):
    singleton lower-level solution `y*(x)` and Implicit Function Theorem best-response Jacobian.
-/

public section

namespace Papers.arxiv_2102_07976

open Filter Set Topology
open scoped ContDiff InnerProductSpace

/-! ### Unique lower-level minimizer under strong convexity -/

/-- On finite-dimensional `ℝ^m`, a continuous `σ`-strongly convex (`σ > 0`) lower-level objective
`f(x, ·)` admits a unique global minimizer in `lowerSolSet f x`. -/
theorem existsUnique_mem_lowerSolSet_of_strongConvexOn {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hσ : 0 < σ) (hsc : StrongConvexOn Set.univ σ (f x)) (hcont : Continuous (f x)) :
    ∃! y, y ∈ lowerSolSet f x := by
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hcont.continuousOn
  let m₁ : ℝ := f x z₀
  have hm₁_le : m₁ ≤ f x 0 := isMinOn_iff.mp hz₀ 0 (Metric.mem_closedBall_self zero_le_one)
  let R : ℝ := 1 + 2 * (f x 0 - m₁) / σ
  have hR_nonneg : 0 ≤ R := by
    have : 0 ≤ f x 0 - m₁ := sub_nonneg.mpr hm₁_le
    positivity
  have hcoercive : ∀ y : EuclideanSpace ℝ (Fin m), f x y ≤ f x 0 → ‖y‖ ≤ R := by
    intro y hfy
    by_cases hy1 : ‖y‖ ≤ 1
    · have : 0 ≤ 2 * (f x 0 - m₁) / σ := by
        have : 0 ≤ f x 0 - m₁ := sub_nonneg.mpr hm₁_le
        positivity
      linarith
    · push Not at hy1
      let t : ℝ := (‖y‖)⁻¹
      have ht_pos : 0 < t := inv_pos.mpr (zero_lt_one.trans hy1)
      have ht_lt1 : t < 1 := inv_lt_one_of_one_lt₀ hy1
      let a : ℝ := 1 - t
      have hconv₀ : ConvexOn ℝ Set.univ (fun w ↦ f x w - σ / 2 * ‖w‖ ^ 2) :=
        strongConvexOn_iff_convex.mp hsc
      have hcomb := @hconv₀.2 0 trivial y trivial a t (sub_pos.mpr ht_lt1).le ht_pos.le
        (sub_add_cancel 1 t)
      have hty_norm : ‖t • y‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        exact inv_mul_cancel₀ (zero_lt_one.trans hy1).ne'
      have hm₁_ty : m₁ ≤ f x (t • y) :=
        isMinOn_iff.mp hz₀ (t • y) (by simp [Metric.mem_closedBall, hty_norm])
      simp only [smul_zero, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, sub_zero, hty_norm, one_pow, mul_one, smul_eq_mul] at hcomb
      have hmul_y : t * (σ / 2 * ‖y‖ ^ 2) = σ / 2 * ‖y‖ := by
        have hne : ‖y‖ ≠ 0 := (zero_lt_one.trans hy1).ne'
        dsimp only [t]; field_simp
      have hafy : a * f x 0 + t * (f x y - σ / 2 * ‖y‖ ^ 2) ≤ f x 0 - σ / 2 * ‖y‖ := by
        have ht_fy : t * f x y ≤ t * f x 0 := mul_le_mul_of_nonneg_left hfy ht_pos.le
        have hexp : a * f x 0 + t * (f x y - σ / 2 * ‖y‖ ^ 2) =
            a * f x 0 + t * f x y - t * (σ / 2 * ‖y‖ ^ 2) := by ring
        have hat1 : a * f x 0 + t * f x 0 = f x 0 := by dsimp only [a]; ring
        rw [hexp, hmul_y]; linarith
      have hdiv_le : ‖y‖ ≤ (σ + 2 * (f x 0 - m₁)) / σ := (le_div_iff₀' hσ).mpr (by linarith)
      have hR_eq : (σ + 2 * (f x 0 - m₁)) / σ = R := by dsimp only [R]; field_simp
      rwa [hR_eq] at hdiv_le
  obtain ⟨yStar, _, hyStarMinB⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR_nonneg⟩ hcont.continuousOn
  have hyStar_le0 : f x yStar ≤ f x 0 :=
    isMinOn_iff.mp hyStarMinB 0 (Metric.mem_closedBall_self hR_nonneg)
  have hyStar_mem : yStar ∈ lowerSolSet f x := by
    rw [mem_lowerSolSet_iff]
    intro y
    by_cases hfy : f x y ≤ f x 0
    · exact isMinOn_iff.mp hyStarMinB y (by simpa [Metric.mem_closedBall] using hcoercive y hfy)
    · exact hyStar_le0.trans (le_of_not_ge hfy)
  refine ⟨yStar, hyStar_mem, fun y hy ↦ ?_⟩
  have hquad := hsc.half_mul_norm_sub_sq_le_of_isMin
    (mem_lowerSolSet_iff_isMinOn.mp hyStar_mem) y
  have hle : f x y ≤ f x yStar := mem_lowerSolSet_iff.mp hy yStar
  have hsq_zero : ‖y - yStar‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))

/-- Selected lower-level global minimizer `y*(x) ∈ lowerSolSet f x` when `lowerSolSet f x` is
nonempty, defaulting to `0` otherwise. -/
noncomputable def lowerSolPt {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) := by
  classical
  exact if h : (lowerSolSet f x).Nonempty then h.some else 0

/-- Definitional unfolding of `lowerSolPt`. -/
theorem lowerSolPt_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lowerSolPt f x =
      (have _ := Classical.propDecidable (lowerSolSet f x).Nonempty;
        if h : (lowerSolSet f x).Nonempty then h.some else 0) := by
  rfl

/-- Whenever `lowerSolSet f x` is nonempty, `lowerSolPt f x` belongs to `lowerSolSet f x`. -/
theorem lowerSolPt_mem_lowerSolSet_of_nonempty {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hne : (lowerSolSet f x).Nonempty) :
    lowerSolPt f x ∈ lowerSolSet f x := by
  classical
  simp [lowerSolPt, hne, hne.some_mem]

/-- Under `σ`-strong convexity (`σ > 0`) and continuity of `f(x, ·)`, `lowerSolPt f x` belongs to
`lowerSolSet f x`. -/
theorem lowerSolPt_mem_lowerSolSet {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hσ : 0 < σ) (hsc : StrongConvexOn Set.univ σ (f x)) (hcont : Continuous (f x)) :
    lowerSolPt f x ∈ lowerSolSet f x :=
  lowerSolPt_mem_lowerSolSet_of_nonempty
    (existsUnique_mem_lowerSolSet_of_strongConvexOn hσ hsc hcont).exists

/-- Under `σ`-strong convexity (`σ > 0`) and continuity of `f(x, ·)`, the lower-level solution set
`lowerSolSet f x` is the singleton `{lowerSolPt f x}`. -/
theorem lowerSolSet_eq_singleton_lowerSolPt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hσ : 0 < σ) (hsc : StrongConvexOn Set.univ σ (f x)) (hcont : Continuous (f x)) :
    lowerSolSet f x = {lowerSolPt f x} := by
  obtain ⟨yStar, hyStar, huniq⟩ := existsUnique_mem_lowerSolSet_of_strongConvexOn hσ hsc hcont
  have hpt : lowerSolPt f x = yStar := huniq _ (lowerSolPt_mem_lowerSolSet hσ hsc hcont)
  ext y
  simp only [mem_singleton_iff]
  exact ⟨fun hy ↦ (huniq y hy).trans hpt.symm, fun hy ↦ hy ▸ hpt ▸ hyStar⟩

/-- When `Y = ℝ^m` and `f(x, ·)` is continuous and `σ`-strongly convex (`σ > 0`), the inner simple
bi-level solution set `simpleBilevelSolSet Set.univ F f x` is `{lowerSolPt f x}`. -/
theorem simpleBilevelSolSet_univ_eq_singleton_lowerSolPt {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hσ : 0 < σ) (hsc : StrongConvexOn Set.univ σ (f x)) (hcont : Continuous (f x)) :
    simpleBilevelSolSet Set.univ F f x = {lowerSolPt f x} := by
  have hS := lowerSolSet_eq_singleton_lowerSolPt hσ hsc hcont
  ext y
  simp only [mem_simpleBilevelSolSet_iff, hS, mem_univ, mem_singleton_iff, true_and]
  exact ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, fun y' _ hy' ↦ by rw [hy, hy']⟩⟩

/-- First-order stationarity `∇_y f(x, y*(x)) = 0` at `lowerSolPt f x` for differentiable
`σ`-strongly convex `f(x, ·)`. -/
theorem gradient_lowerSolPt_eq_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hσ : 0 < σ) (hsc : StrongConvexOn Set.univ σ (f x)) (hdiff : Differentiable ℝ (f x)) :
    gradient (f x) (lowerSolPt f x) = 0 := by
  have hconv : ConvexOn ℝ Set.univ (f x) := hsc.convexOn fun r ↦ by dsimp; positivity
  exact (mem_lowerSolSet_iff_gradient_eq_zero hconv (hdiff _)).mp
    (lowerSolPt_mem_lowerSolSet hσ hsc hdiff.continuous)

/-- First-order characterization `y = lowerSolPt f x ↔ ∇_y f(x, y) = 0` for differentiable
`σ`-strongly convex `f(x, ·)`. -/
theorem eq_lowerSolPt_iff_gradient_eq_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (hσ : 0 < σ) (hsc : StrongConvexOn Set.univ σ (f x)) (hdiff : Differentiable ℝ (f x)) :
    y = lowerSolPt f x ↔ gradient (f x) y = 0 := by
  have hconv : ConvexOn ℝ Set.univ (f x) := hsc.convexOn fun r ↦ by dsimp; positivity
  rw [← mem_singleton_iff, ← lowerSolSet_eq_singleton_lowerSolPt hσ hsc hdiff.continuous,
    mem_lowerSolSet_iff_gradient_eq_zero hconv (hdiff y)]

/-- When `Y = ℝ^m` and `f(x, ·)` is continuous and `σ`-strongly convex (`σ > 0`), the optimistic
upper-level value function satisfies `optimisticVal Set.univ F f x = F x (lowerSolPt f x)`. -/
theorem optimisticVal_univ_eq_apply_lowerSolPt {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hσ : 0 < σ) (hsc : StrongConvexOn Set.univ σ (f x)) (hcont : Continuous (f x)) :
    optimisticVal Set.univ F f x = F x (lowerSolPt f x) := by
  rw [optimisticVal_def, lowerSolSet_eq_singleton_lowerSolPt hσ hsc hcont, univ_inter,
    image_singleton, csInf_singleton]

private lemma hasFDerivAt_innerSL_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : E → ℝ} {y : E}
    (hd : DifferentiableAt ℝ ψ y) :
    HasFDerivAt ψ (innerSL ℝ (gradient ψ y)) y := by
  convert hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt using 1
  ext v; simp

private lemma inner_gradient_sub_ge_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : E → ℝ} {σ : ℝ}
    (hsc : StrongConvexOn Set.univ σ ψ) (hdiff : Differentiable ℝ ψ) (u v : E) :
    σ * ‖u - v‖ ^ 2 ≤ ⟪gradient ψ u - gradient ψ v, u - v⟫_ℝ := by
  have hm1 := hsc.add_inner_add_half_le_of_hasFDerivAt (hasFDerivAt_innerSL_gradient (hdiff u)) v
  have hm2 := hsc.add_inner_add_half_le_of_hasFDerivAt (hasFDerivAt_innerSL_gradient (hdiff v)) u
  rw [norm_sub_rev v u, ← neg_sub u v, inner_neg_right] at hm1
  rw [inner_sub_left]; linarith

private lemma norm_sub_le_norm_gradient_sub_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : E → ℝ} {σ : ℝ}
    (hsc : StrongConvexOn Set.univ σ ψ) (hdiff : Differentiable ℝ ψ) (u v : E) :
    σ * ‖u - v‖ ≤ ‖gradient ψ u - gradient ψ v‖ := by
  by_cases huv : u = v
  · subst huv; simp
  · have hpos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    have hmon := inner_gradient_sub_ge_of_strongConvexOn hsc hdiff u v
    have hcs := real_inner_le_norm (gradient ψ u - gradient ψ v) (u - v)
    nlinarith

/-! ### Uniform boundedness of unconstrained BDA iterates -/

/-- Under `Assumption1`, uniform level-boundedness of `f` in `y` on compact `X`, and nonincreasing
aggregation weights `α_k ∈ [0, 1]` and `β_k ∈ [β_min, 1]` (`β_min > 0`) with step size
`s ∈ (0, 1 / max(L_F, L_f))`, all unconstrained BDA iterates `bdaIter Set.univ` remain inside a
single closed Euclidean ball `Metric.closedBall 0 R` uniformly over `k ∈ ℕ` and `x ∈ X`. -/
theorem exists_compact_ball_bdaIter_univ {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ μ s β_min : ℝ} {α β : ℕ → ℝ}
    (hA1 : Assumption1 X F f L_F L_f M₀)
    (hlb : IsUniformlyLevelBounded X f)
    (hX : IsCompact X)
    (hs0 : 0 < s) (hs : s * max L_F L_f < 1)
    (hμ : μ ∈ Set.Ioo 0 1)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hα_anti : Antitone α)
    (hβ_min : 0 < β_min) (hβ : ∀ k, β k ∈ Set.Icc β_min 1) (hβ_anti : Antitone β)
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ k : ℕ, ∀ x ∈ X,
      bdaIter Set.univ F f μ s s α β y₀ k x ∈ Metric.closedBall 0 R := by
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact ⟨0, le_rfl, fun _ _ hx ↦ False.elim hx⟩
  obtain ⟨m₀, hm₀⟩ := hlb.exists_lower_bound hX hA1.continuousOn_f
  let ySeq := bdaIter Set.univ F f μ s s α β y₀
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hdesc : ∀ x ∈ X, ∀ k : ℕ,
      α (k + 1) * μ * (F x (ySeq (k + 1) x) - M₀) +
        β (k + 1) * (1 - μ) * (f x (ySeq (k + 1) x) - m₀) ≤
      α k * μ * (F x (ySeq k x) - M₀) +
        β k * (1 - μ) * (f x (ySeq k x) - m₀) := by
    intro x hx k
    set yk := ySeq k x
    set yk1 := ySeq (k + 1) x
    let gk : EuclideanSpace ℝ (Fin m) :=
      (α k * μ) • gradient (F x) yk + (β k * (1 - μ)) • gradient (f x) yk
    have hyk_diff : yk1 - yk = (-s) • gk := by
      have hstep : yk1 = yk - ((μ * α k * s) • gradient (F x) yk +
          ((1 - μ) * β k * s) • gradient (f x) yk) := bdaIter_univ_succ F f μ s s α β y₀ k x
      rw [hstep]; ext i
      simp only [gk, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hF_le := (hA1.smooth_F hx).apply_le_add_inner_add_div_norm_sq yk yk1
    have hf_le := (hA1.smooth_f hx).apply_le_add_inner_add_div_norm_sq yk yk1
    have hwF : 0 ≤ α k * μ := mul_nonneg (hα k).1 hμ.1.le
    have hwf : 0 ≤ β k * (1 - μ) := mul_nonneg (hβ_min.le.trans (hβ k).1) h1μ.le
    have hLk_le : α k * μ * L_F + β k * (1 - μ) * L_f ≤ max L_F L_f := by
      have h1 : α k * μ * L_F ≤ 1 * μ * max L_F L_f :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hα k).2 hμ.1.le) (le_max_left L_F L_f)
          (hA1.smooth_F hx).nonneg (mul_nonneg zero_le_one hμ.1.le)
      have h2 : β k * (1 - μ) * L_f ≤ 1 * (1 - μ) * max L_F L_f :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hβ k).2 h1μ.le) (le_max_right L_F L_f)
          (hA1.smooth_f hx).nonneg (mul_nonneg zero_le_one h1μ.le)
      linarith
    have hinner : α k * μ * ⟪gradient (F x) yk, yk1 - yk⟫_ℝ +
        β k * (1 - μ) * ⟪gradient (f x) yk, yk1 - yk⟫_ℝ = -s * ‖gk‖ ^ 2 := by
      have hgk_in : ⟪gk, yk1 - yk⟫_ℝ = -s * ‖gk‖ ^ 2 := by
        rw [hyk_diff, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hexp : ⟪gk, yk1 - yk⟫_ℝ = α k * μ * ⟪gradient (F x) yk, yk1 - yk⟫_ℝ +
          β k * (1 - μ) * ⟪gradient (f x) yk, yk1 - yk⟫_ℝ := by
        simp [gk, inner_add_left, real_inner_smul_left]
      linarith
    have hnorm_diff : ‖yk1 - yk‖ ^ 2 = s ^ 2 * ‖gk‖ ^ 2 := by
      rw [hyk_diff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs0, mul_pow]
    have hquad_nonpos :
        -s * ‖gk‖ ^ 2 + (α k * μ * L_F + β k * (1 - μ) * L_f) / 2 * ‖yk1 - yk‖ ^ 2 ≤ 0 := by
      rw [hnorm_diff]
      have hmax_le : (α k * μ * L_F + β k * (1 - μ) * L_f) / 2 * (s ^ 2 * ‖gk‖ ^ 2) ≤
          (max L_F L_f) / 2 * (s ^ 2 * ‖gk‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hs_quad : (max L_F L_f) / 2 * (s ^ 2 * ‖gk‖ ^ 2) ≤ s * ‖gk‖ ^ 2 := by
        have h2 : s * (s * max L_F L_f) ≤ s * 1 := mul_le_mul_of_nonneg_left hs.le hs0.le
        have h3 : (max L_F L_f) / 2 * s ^ 2 ≤ s := by nlinarith
        calc (max L_F L_f) / 2 * (s ^ 2 * ‖gk‖ ^ 2)
            = ((max L_F L_f) / 2 * s ^ 2) * ‖gk‖ ^ 2 := by ring
          _ ≤ s * ‖gk‖ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      linarith
    have hphi_le : α k * μ * F x yk1 + β k * (1 - μ) * f x yk1 ≤
        α k * μ * F x yk + β k * (1 - μ) * f x yk := by
      have hmF := mul_le_mul_of_nonneg_left hF_le hwF
      have hmf := mul_le_mul_of_nonneg_left hf_le hwf
      linarith
    have hmon1 : α (k + 1) * μ * (F x yk1 - M₀) ≤ α k * μ * (F x yk1 - M₀) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hα_anti (Nat.le_succ k)) hμ.1.le)
        (sub_nonneg.mpr (hA1.lower_bound_F hx yk1))
    have hmon2 : β (k + 1) * (1 - μ) * (f x yk1 - m₀) ≤ β k * (1 - μ) * (f x yk1 - m₀) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hβ_anti (Nat.le_succ k)) h1μ.le)
        (sub_nonneg.mpr (hm₀ x hx yk1))
    linarith
  have hiter : ∀ x ∈ X, ∀ k : ℕ,
      α k * μ * (F x (ySeq k x) - M₀) + β k * (1 - μ) * (f x (ySeq k x) - m₀) ≤
      α 0 * μ * (F x y₀ - M₀) + β 0 * (1 - μ) * (f x y₀ - m₀) := by
    intro x hx k
    induction k with
    | zero => simp [ySeq]
    | succ k ih => exact (hdesc x hx k).trans ih
  let E₀ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ α 0 * μ * (F x y₀ - M₀) + β 0 * (1 - μ) * (f x y₀ - m₀)
  have hE₀_cont : ContinuousOn E₀ X := by
    have hF0 : ContinuousOn (fun x ↦ F x y₀) X :=
      hA1.continuousOn_F.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, trivial⟩
    have hf0 : ContinuousOn (fun x ↦ f x y₀) X :=
      hA1.continuousOn_f.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, trivial⟩
    exact (continuousOn_const.mul (hF0.sub continuousOn_const)).add
      (continuousOn_const.mul (hf0.sub continuousOn_const))
  obtain ⟨xMax, _, hxMax⟩ := hX.exists_isMaxOn hXne hE₀_cont
  let C₀ : ℝ := E₀ xMax
  obtain ⟨R, hR0, hR⟩ := hlb.exists_norm_le (m₀ + C₀ / (β_min * (1 - μ)))
  refine ⟨R, hR0, fun k x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply hR x hx
  have hterm1 : 0 ≤ α k * μ * (F x (ySeq k x) - M₀) :=
    mul_nonneg (mul_nonneg (hα k).1 hμ.1.le) (sub_nonneg.mpr (hA1.lower_bound_F hx (ySeq k x)))
  have hterm2 : β_min * (1 - μ) * (f x (ySeq k x) - m₀) ≤
      β k * (1 - μ) * (f x (ySeq k x) - m₀) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hβ k).1 h1μ.le)
      (sub_nonneg.mpr (hm₀ x hx (ySeq k x)))
  have hE_le : E₀ x ≤ C₀ := isMaxOn_iff.mp hxMax x hx
  have hbound : β_min * (1 - μ) * (f x (ySeq k x) - m₀) ≤ C₀ := by
    have hi := hiter x hx k
    dsimp only [E₀] at hE_le; linarith
  have hsub_le : f x (ySeq k x) - m₀ ≤ C₀ / (β_min * (1 - μ)) :=
    (le_div_iff₀' (mul_pos hβ_min h1μ)).mpr hbound
  linarith

/-! ### Partial gradients, mixed Hessians, and IFT best-response differentiability -/

private lemma fderiv_curry_left {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E₁ × E₂ → F} {x : E₁} {y : E₂} (hg : DifferentiableAt ℝ g (x, y)) :
    fderiv ℝ (fun x' ↦ g (x', y)) x = (fderiv ℝ g (x, y)).comp (.inl ℝ E₁ E₂) := by
  have hin : HasFDerivAt (fun x' : E₁ ↦ (x', y)) (.inl ℝ E₁ E₂) x := by
    have heq : (ContinuousLinearMap.id ℝ E₁).prod (0 : E₁ →L[ℝ] E₂) = .inl ℝ E₁ E₂ := by
      ext v <;> simp
    rw [← heq]
    exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  exact (hg.hasFDerivAt.comp x hin).fderiv

private lemma fderiv_curry_right {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E₁ × E₂ → F} {x : E₁} {y : E₂} (hg : DifferentiableAt ℝ g (x, y)) :
    fderiv ℝ (fun y' ↦ g (x, y')) y = (fderiv ℝ g (x, y)).comp (.inr ℝ E₁ E₂) := by
  have hin : HasFDerivAt (fun y' : E₂ ↦ (x, y')) (.inr ℝ E₁ E₂) y := by
    have heq : (0 : E₂ →L[ℝ] E₁).prod (ContinuousLinearMap.id ℝ E₂) = .inr ℝ E₁ E₂ := by
      ext v <;> simp
    rw [← heq]
    exact (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  exact (hg.hasFDerivAt.comp y hin).fderiv

private lemma differentiable_curry_right {n m : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : ContDiff ℝ 2 (Function.uncurry h)) (x : EuclideanSpace ℝ (Fin n)) :
    Differentiable ℝ (h x) := by
  intro y
  have hh' : ContDiff ℝ ((1 : ℕ∞ω) + 1) (Function.uncurry h) := hh
  have h1 := (contDiff_succ_iff_fderiv.mp hh').1 (x, y)
  simpa [Function.comp_def] using h1.comp y ((differentiableAt_const x).prodMk differentiableAt_id)

/-- For `C^2` jointly smooth `h(x, y)`, the upper-level partial gradient `(x, y) ↦ ∇_x h(x, y)` is
continuously differentiable (`C^1`). -/
theorem contDiff_one_partialGrad_left {n m : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : ContDiff ℝ 2 (Function.uncurry h)) :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      gradient (fun x ↦ h x p.2) p.1) := by
  have hh' : ContDiff ℝ ((1 : ℕ∞ω) + 1) (Function.uncurry h) := hh
  have hdiff : Differentiable ℝ (Function.uncurry h) := (contDiff_succ_iff_fderiv.mp hh').1
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry h)) :=
    (contDiff_succ_iff_fderiv.mp hh').2.2
  let e₁ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv
  let L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    e₁.toContinuousLinearMap.comp
      ((ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin m))).precomp ℝ)
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        gradient (fun x ↦ h x p.2) p.1) =
      fun p ↦ L (fderiv ℝ (Function.uncurry h) p) := by
    ext p : 1
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [toDual_gradient]
    change fderiv ℝ (fun x ↦ Function.uncurry h (x, p.2)) p.1 = _
    rw [fderiv_curry_left (hdiff p)]
    simp [L, e₁]
  rw [heq]
  exact L.contDiff.comp hfd_c1

/-- For `C^2` jointly smooth `h(x, y)`, the lower-level partial gradient `(x, y) ↦ ∇_y h(x, y)` is
continuously differentiable (`C^1`). -/
theorem contDiff_one_partialGrad_right {n m : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : ContDiff ℝ 2 (Function.uncurry h)) :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      gradient (h p.1) p.2) := by
  have hh' : ContDiff ℝ ((1 : ℕ∞ω) + 1) (Function.uncurry h) := hh
  have hdiff : Differentiable ℝ (Function.uncurry h) := (contDiff_succ_iff_fderiv.mp hh').1
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry h)) :=
    (contDiff_succ_iff_fderiv.mp hh').2.2
  let e₂ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearEquiv
  let L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin m) :=
    e₂.toContinuousLinearMap.comp
      ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin m))).precomp ℝ)
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        gradient (h p.1) p.2) =
      fun p ↦ L (fderiv ℝ (Function.uncurry h) p) := by
    ext p : 1
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).injective
    rw [toDual_gradient]
    change fderiv ℝ (fun y ↦ Function.uncurry h (p.1, y)) p.2 = _
    rw [fderiv_curry_right (hdiff p)]
    simp [L, e₂]
  rw [heq]
  exact L.contDiff.comp hfd_c1

/-- Joint continuity of the mixed second derivative `(x, y) ↦ D_x (∇_y h(·, y))(x)` for `C^2`
jointly smooth `h`. -/
theorem continuous_mixedHessian_yx {n m : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : ContDiff ℝ 2 (Function.uncurry h)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      fderiv ℝ (fun x ↦ gradient (h x) p.2) p.1) := by
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ gradient (h p.1) p.2
  have hG : ContDiff ℝ ((0 : ℕ∞ω) + 1) G := by simpa using contDiff_one_partialGrad_right hh
  have hG_diff : Differentiable ℝ G := (contDiff_succ_iff_fderiv.mp hG).1
  have hG_fd_cont : Continuous (fderiv ℝ G) := (contDiff_succ_iff_fderiv.mp hG).2.2.continuous
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        fderiv ℝ (fun x ↦ gradient (h x) p.2) p.1) =
      fun p ↦ ((ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin m))).precomp (EuclideanSpace ℝ (Fin m))) (fderiv ℝ G p) := by
    ext p : 1; exact fderiv_curry_left (hG_diff p)
  rw [heq]
  exact ((ContinuousLinearMap.inl ℝ _ _).precomp _).continuous.comp hG_fd_cont

/-- Joint continuity of the lower-level Hessian `(x, y) ↦ D_y (∇_y h(x, ·))(y)` for `C^2` jointly
smooth `h`. -/
theorem continuous_partialHessian_yy {n m : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : ContDiff ℝ 2 (Function.uncurry h)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      fderiv ℝ (gradient (h p.1)) p.2) := by
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ gradient (h p.1) p.2
  have hG : ContDiff ℝ ((0 : ℕ∞ω) + 1) G := by simpa using contDiff_one_partialGrad_right hh
  have hG_diff : Differentiable ℝ G := (contDiff_succ_iff_fderiv.mp hG).1
  have hG_fd_cont : Continuous (fderiv ℝ G) := (contDiff_succ_iff_fderiv.mp hG).2.2.continuous
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        fderiv ℝ (gradient (h p.1)) p.2) =
      fun p ↦ ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin m))).precomp (EuclideanSpace ℝ (Fin m))) (fderiv ℝ G p) := by
    ext p : 1; exact fderiv_curry_right (hG_diff p)
  rw [heq]
  exact ((ContinuousLinearMap.inr ℝ _ _).precomp _).continuous.comp hG_fd_cont

/-- For twice continuously differentiable `f` with `f(x, ·)` `σ`-strongly convex (`σ > 0`), the
lower-level Hessian `fderiv ℝ (gradient (f x)) y` satisfies the quadratic coercivity estimate
`σ * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (gradient (f x)) y w, w⟫_ℝ` for all `w`. -/
theorem inner_fderiv_gradient_ge_of_strongConvexOn {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y w : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hsc : StrongConvexOn Set.univ σ (f x)) :
    σ * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (gradient (f x)) y w, w⟫_ℝ := by
  let g := gradient (f x)
  have hf_diff : Differentiable ℝ (f x) := differentiable_curry_right hf x
  have hg_c1 : ContDiff ℝ ((0 : ℕ∞ω) + 1)
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ gradient (f p.1) p.2) := by
    simpa using contDiff_one_partialGrad_right hf
  have hg_diff : DifferentiableAt ℝ g y := by
    have h1 := (contDiff_succ_iff_fderiv.mp hg_c1).1 (x, y)
    simpa [Function.comp_def, g] using
      h1.comp y ((differentiableAt_const x).prodMk differentiableAt_id)
  have hcurve : HasDerivAt (fun t : ℝ ↦ g (y + t • w)) (fderiv ℝ g y w) 0 := by
    have hin : HasDerivAt (fun t : ℝ ↦ y + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
    have hg_y : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • w) := by simpa using hg_diff.hasFDerivAt
    exact hg_y.comp_hasDerivAt 0 hin
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcurve
  let tSeq : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
  have ht_pos : ∀ j, 0 < tSeq j := fun j ↦ by dsimp [tSeq]; positivity
  have ht_lim : Tendsto tSeq atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun j ↦ (ht_pos j).ne'⟩
    simpa [tSeq, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hinner_lim : Tendsto (fun j ↦ ⟪(tSeq j)⁻¹ • (g (y + tSeq j • w) - g y), w⟫_ℝ)
      atTop (𝓝 ⟪fderiv ℝ g y w, w⟫_ℝ) := by
    have hseq_lim : Tendsto (fun j ↦ (tSeq j)⁻¹ • (g (y + tSeq j • w) - g y))
        atTop (𝓝 (fderiv ℝ g y w)) := by simpa [Function.comp_def] using hslope.comp ht_lim
    exact hseq_lim.inner tendsto_const_nhds
  refine ge_of_tendsto hinner_lim (Eventually.of_forall fun j ↦ ?_)
  have hmon := inner_gradient_sub_ge_of_strongConvexOn hsc hf_diff (y + tSeq j • w) y
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos j).le, mul_pow,
    real_inner_smul_right] at hmon
  rw [real_inner_smul_left]
  have hmul : (tSeq j) ^ 2 * (σ * ‖w‖ ^ 2) ≤
      (tSeq j) ^ 2 * ((tSeq j)⁻¹ * ⟪g (y + tSeq j • w) - g y, w⟫_ℝ) := by
    have heq : (tSeq j) ^ 2 * ((tSeq j)⁻¹ * ⟪g (y + tSeq j • w) - g y, w⟫_ℝ) =
        tSeq j * ⟪g (y + tSeq j • w) - g y, w⟫_ℝ := by
      have hne : tSeq j ≠ 0 := (ht_pos j).ne'
      field_simp
    rw [heq]; linarith
  exact le_of_mul_le_mul_left hmul (sq_pos_of_pos (ht_pos j))

/-- For twice continuously differentiable `f` with `f(x, ·)` `σ`-strongly convex (`σ > 0`), the
lower-level Hessian `fderiv ℝ (gradient (f x)) y` is invertible as a continuous linear map on
`EuclideanSpace ℝ (Fin m)`. -/
theorem isInvertible_fderiv_gradient_of_strongConvexOn {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (hσ : 0 < σ) (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hsc : StrongConvexOn Set.univ σ (f x)) :
    (fderiv ℝ (gradient (f x)) y).IsInvertible := by
  let H := fderiv ℝ (gradient (f x)) y
  have hinj : Function.Injective H.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hcoerc := inner_fderiv_gradient_ge_of_strongConvexOn hf hsc (y := y) (w := w)
    have hzero : H w = 0 := hw
    rw [hzero, inner_zero_left] at hcoerc
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (LinearEquiv.ofBijective H.toLinearMap
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  exact ⟨e, by ext v; rfl⟩

/-- Analytical Implicit Function Theorem best-response Jacobian
`-(∇_{yy} f(x, y*(x)))⁻¹ ∘ ∇_{yx} f(x, y*(x))`. -/
noncomputable def lowerSolJacobian {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  -(fderiv ℝ (gradient (f x)) (lowerSolPt f x)).inverse.comp
    (fderiv ℝ (fun x' ↦ gradient (f x') (lowerSolPt f x)) x)

/-- Definitional unfolding of `lowerSolJacobian`. -/
theorem lowerSolJacobian_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lowerSolJacobian f x =
      -(fderiv ℝ (gradient (f x)) (lowerSolPt f x)).inverse.comp
        (fderiv ℝ (fun x' ↦ gradient (f x') (lowerSolPt f x)) x) := by rfl

/-- Analytical value-function hypergradient
`∇_x F(x, y*(x)) + (J*(x))† (∇_y F(x, y*(x)))`. -/
noncomputable def optimisticHypergrad {n m : ℕ}
    (F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient (fun x' ↦ F x' (lowerSolPt f x)) x +
    (ContinuousLinearMap.adjoint (lowerSolJacobian f x)) (gradient (F x) (lowerSolPt f x))

/-- Definitional unfolding of `optimisticHypergrad`. -/
theorem optimisticHypergrad_def {n m : ℕ}
    (F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    optimisticHypergrad F f x =
      gradient (fun x' ↦ F x' (lowerSolPt f x)) x +
        (ContinuousLinearMap.adjoint (lowerSolJacobian f x))
          (gradient (F x) (lowerSolPt f x)) := by rfl

private lemma hasGradientWithinAt_comp_map {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {yMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {s : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hy : HasFDerivWithinAt yMap J s x) :
    HasGradientWithinAt (fun x' ↦ F x' (yMap x'))
      (gradient (fun x' ↦ F x' (yMap x)) x +
        (ContinuousLinearMap.adjoint J) (gradient (F x) (yMap x))) s x := by
  let y₀ := yMap x
  have hF' : ContDiff ℝ ((1 : ℕ∞ω) + 1) (Function.uncurry F) := hF
  have hdF : DifferentiableAt ℝ (Function.uncurry F) (x, y₀) :=
    (contDiff_succ_iff_fderiv.mp hF').1 (x, y₀)
  have hcomp : HasFDerivWithinAt (fun x' ↦ F x' (yMap x'))
      ((fderiv ℝ (Function.uncurry F) (x, y₀)).comp
        ((ContinuousLinearMap.id ℝ _).prod J)) s x := by
    simpa [Function.comp_def] using
      hdF.hasFDerivAt.comp_hasFDerivWithinAt x ((hasFDerivWithinAt_id x s).prodMk hy)
  rw [hasGradientWithinAt_iff_hasFDerivWithinAt]
  convert hcomp using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
  have hsplit : (v, J v) =
      ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) v +
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) (J v) := by
    ext <;> simp
  rw [hsplit, map_add]
  have hleft : (fderiv ℝ (Function.uncurry F) (x, y₀))
      (ContinuousLinearMap.inl ℝ _ _ v) = ⟪gradient (fun x' ↦ F x' y₀) x, v⟫_ℝ := by
    rw [inner_gradient_left]
    change _ = fderiv ℝ (fun x' ↦ Function.uncurry F (x', y₀)) x v
    rw [fderiv_curry_left hdF]; rfl
  have hright : (fderiv ℝ (Function.uncurry F) (x, y₀))
      (ContinuousLinearMap.inr ℝ _ _ (J v)) =
      ⟪(ContinuousLinearMap.adjoint J) (gradient (F x) y₀), v⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_gradient_left]
    change _ = fderiv ℝ (fun y' ↦ Function.uncurry F (x, y')) y₀ (J v)
    rw [fderiv_curry_right hdF]; rfl
  rw [hleft, hright, inner_add_left]

private lemma hasGradientAt_comp_map {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {yMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hy : HasFDerivAt yMap J x) :
    HasGradientAt (fun x' ↦ F x' (yMap x'))
      (gradient (fun x' ↦ F x' (yMap x)) x +
        (ContinuousLinearMap.adjoint J) (gradient (F x) (yMap x))) x := by
  rw [← hasGradientWithinAt_univ]
  exact hasGradientWithinAt_comp_map hF hy.hasFDerivWithinAt

/-- Under `ContDiff ℝ 2 (Function.uncurry f)` and `σ`-strong convexity of `f(x, ·)` for `x ∈ S`,
the best-response map `lowerSolPt f` is continuous on `S`. -/
theorem continuousOn_lowerSolPt {n m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hsc : ∀ x ∈ S, StrongConvexOn Set.univ σ (f x)) :
    ContinuousOn (lowerSolPt f) S := by
  intro x₀ hx₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let y₀ := lowerSolPt f x₀
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ gradient (f p.1) p.2
  have hG_cont : Continuous (fun x ↦ G (x, y₀)) :=
    (contDiff_one_partialGrad_right hf).continuous.comp (continuous_id.prodMk continuous_const)
  have hG0 : G (x₀, y₀) = 0 :=
    gradient_lowerSolPt_eq_zero hσ (hsc x₀ hx₀) (differentiable_curry_right hf x₀)
  have hupper : Tendsto (fun x ↦ σ⁻¹ * ‖G (x, y₀) - G (x₀, y₀)‖) (𝓝[S] x₀) (𝓝 0) := by
    have hc : Tendsto (fun x ↦ G (x, y₀)) (𝓝[S] x₀) (𝓝 (G (x₀, y₀))) :=
      hG_cont.continuousWithinAt
    have hnorm : Tendsto (fun x ↦ ‖G (x, y₀) - G (x₀, y₀)‖) (𝓝[S] x₀) (𝓝 0) := by
      simpa using (hc.sub (tendsto_const_nhds (x := G (x₀, y₀)))).norm
    simpa using hnorm.const_mul σ⁻¹
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hdiff_x := differentiable_curry_right hf x
  have hgx0 : gradient (f x) (lowerSolPt f x) = 0 :=
    gradient_lowerSolPt_eq_zero hσ (hsc x hx) hdiff_x
  have hmon := norm_sub_le_norm_gradient_sub_of_strongConvexOn (hsc x hx) hdiff_x
    (lowerSolPt f x) y₀
  have hrew : gradient (f x) (lowerSolPt f x) - gradient (f x) y₀ = -(G (x, y₀) - G (x₀, y₀)) := by
    simp [G, hgx0, hG0]
  rw [hrew, norm_neg] at hmon
  exact (le_inv_mul_iff₀ hσ).mpr hmon

/-- Implicit Function Theorem differentiability of `lowerSolPt f` within `S` at every `x₀ ∈ S`
whenever `f` is `C^2` and `σ`-strongly convex (`σ > 0`) in `y` on `S`. -/
theorem hasFDerivWithinAt_lowerSolPt {n m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hσ : 0 < σ) (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hsc : ∀ x ∈ S, StrongConvexOn Set.univ σ (f x)) (hx₀ : x₀ ∈ S) :
    HasFDerivWithinAt (lowerSolPt f) (lowerSolJacobian f x₀) S x₀ := by
  let y₀ := lowerSolPt f x₀
  let u₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) := (x₀, y₀)
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ gradient (f p.1) p.2
  have hG_c1 : ContDiff ℝ 1 G := contDiff_one_partialGrad_right hf
  have hG' : ContDiff ℝ ((0 : ℕ∞ω) + 1) G := by simpa using hG_c1
  have hG_diff : Differentiable ℝ G := (contDiff_succ_iff_fderiv.mp hG').1
  have hinr : fderiv ℝ G u₀ ∘L .inr ℝ _ _ = fderiv ℝ (gradient (f x₀)) y₀ :=
    (fderiv_curry_right (hG_diff u₀)).symm
  have hinl : fderiv ℝ G u₀ ∘L .inl ℝ _ _ = fderiv ℝ (fun x' ↦ gradient (f x') y₀) x₀ :=
    (fderiv_curry_left (hG_diff u₀)).symm
  have hinv : (fderiv ℝ G u₀ ∘L .inr ℝ _ _).IsInvertible := by
    rw [hinr]
    exact isInvertible_fderiv_gradient_of_strongConvexOn hσ hf (hsc x₀ hx₀)
  have cdf : ContDiffAt ℝ 1 G u₀ := hG_c1.contDiffAt
  have hpn : (1 : ℕ∞ω) ≠ 0 := one_ne_zero
  let yImp := cdf.implicitFunction hpn hinv
  have hyImp_fd : HasFDerivAt yImp (lowerSolJacobian f x₀) x₀ := by
    have hsfd := cdf.hasStrictFDerivAt_implicitFunction hpn hinv
    rw [hinr, hinl] at hsfd
    simpa [yImp, u₀, y₀, lowerSolJacobian_def] using hsfd.hasFDerivAt
  have hyImp_self : yImp x₀ = y₀ := cdf.implicitFunction_apply_self hpn hinv
  have hGu0 : G u₀ = 0 :=
    gradient_lowerSolPt_eq_zero hσ (hsc x₀ hx₀) (differentiable_curry_right hf x₀)
  have hpair_lim : Tendsto (fun x ↦ (x, lowerSolPt f x)) (𝓝[S] x₀) (𝓝 u₀) :=
    continuousWithinAt_id.prodMk (continuousOn_lowerSolPt hσ hf hsc x₀ hx₀)
  have hev_iff := hpair_lim.eventually (cdf.eventually_apply_eq_iff_implicitFunction hpn hinv)
  have hev_eq : lowerSolPt f =ᶠ[𝓝[S] x₀] yImp := by
    filter_upwards [hev_iff, self_mem_nhdsWithin] with x hiff hxS
    have hGx : G (x, lowerSolPt f x) = G u₀ := by
      rw [hGu0]
      exact gradient_lowerSolPt_eq_zero hσ (hsc x hxS) (differentiable_curry_right hf x)
    exact (hiff.mp hGx).symm
  exact hyImp_fd.hasFDerivWithinAt.congr_of_eventuallyEq hev_eq hyImp_self.symm

/-- Continuity of the analytical best-response Jacobian `lowerSolJacobian f` on `S` under
`ContDiff ℝ 2 (Function.uncurry f)` and `σ`-strong convexity of `f(x, ·)` on `S`. -/
theorem continuousOn_lowerSolJacobian {n m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hsc : ∀ x ∈ S, StrongConvexOn Set.univ σ (f x)) :
    ContinuousOn (lowerSolJacobian f) S := by
  intro x₀ hx₀
  let y₀ := lowerSolPt f x₀
  let u₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) := (x₀, y₀)
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ gradient (f p.1) p.2
  have hG_c1 : ContDiff ℝ 1 G := contDiff_one_partialGrad_right hf
  have hG' : ContDiff ℝ ((0 : ℕ∞ω) + 1) G := by simpa using hG_c1
  have hG_diff : Differentiable ℝ G := (contDiff_succ_iff_fderiv.mp hG').1
  have hinr : fderiv ℝ G u₀ ∘L .inr ℝ _ _ = fderiv ℝ (gradient (f x₀)) y₀ :=
    (fderiv_curry_right (hG_diff u₀)).symm
  have hinv : (fderiv ℝ G u₀ ∘L .inr ℝ _ _).IsInvertible := by
    rw [hinr]
    exact isInvertible_fderiv_gradient_of_strongConvexOn hσ hf (hsc x₀ hx₀)
  have cdf : ContDiffAt ℝ 1 G u₀ := hG_c1.contDiffAt
  have hpn : (1 : ℕ∞ω) ≠ 0 := one_ne_zero
  let yImp := cdf.implicitFunction hpn hinv
  have hyImp_c1 : ContDiffAt ℝ ((0 : ℕ) + 1) yImp x₀ := by
    simpa using cdf.contDiffAt_implicitFunction hpn hinv
  obtain ⟨yImp', ⟨V, hV, hVyImp'⟩, hyImp'_c0⟩ :=
    (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mp hyImp_c1
  have hGu0 : G u₀ = 0 :=
    gradient_lowerSolPt_eq_zero hσ (hsc x₀ hx₀) (differentiable_curry_right hf x₀)
  have hG_yImp_zero : (fun x ↦ G (x, yImp x)) =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [cdf.eventually_apply_implicitFunction hpn hinv] with x hx
    simpa [hGu0] using hx
  have hfd_zero : ∀ᶠ x in 𝓝 x₀, fderiv ℝ (fun x' ↦ G (x', yImp x')) x = 0 := by
    filter_upwards [hG_yImp_zero.fderiv (𝕜 := ℝ)] with x hx
    simpa using hx
  have hpair_lim : Tendsto (fun x ↦ (x, lowerSolPt f x)) (𝓝[S] x₀) (𝓝 u₀) :=
    continuousWithinAt_id.prodMk (continuousOn_lowerSolPt hσ hf hsc x₀ hx₀)
  have hev_iff := hpair_lim.eventually (cdf.eventually_apply_eq_iff_implicitFunction hpn hinv)
  have hev_S : ∀ᶠ x in 𝓝[S] x₀, lowerSolJacobian f x = yImp' x := by
    filter_upwards [hev_iff, self_mem_nhdsWithin, nhdsWithin_le_nhds hV,
      nhdsWithin_le_nhds hfd_zero] with x hiff hxS hxV hfdx
    have hGx : G (x, lowerSolPt f x) = G u₀ := by
      rw [hGu0]
      exact gradient_lowerSolPt_eq_zero hσ (hsc x hxS) (differentiable_curry_right hf x)
    have hyx : yImp x = lowerSolPt f x := hiff.mp hGx
    have hdy : HasFDerivAt yImp (yImp' x) x := hVyImp' x hxV
    have hcomp : HasFDerivAt (fun x' ↦ G (x', yImp x'))
        ((fderiv ℝ G (x, yImp x)).comp
          ((ContinuousLinearMap.id ℝ _).prod (yImp' x))) x := by
      simpa [Function.comp_def] using
        (hG_diff (x, yImp x)).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hdy)
    have hzero_op : (fderiv ℝ G (x, yImp x)).comp
        ((ContinuousLinearMap.id ℝ _).prod (yImp' x)) = 0 := by
      rw [← hcomp.fderiv]; exact hfdx
    have hrel : (fderiv ℝ (gradient (f x)) (lowerSolPt f x)).comp (yImp' x) =
        -fderiv ℝ (fun x' ↦ gradient (f x') (lowerSolPt f x)) x := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hv := DFunLike.congr_fun hzero_op v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply] at hv
      have hsplit : (v, yImp' x v) =
          ContinuousLinearMap.inl ℝ _ _ v + ContinuousLinearMap.inr ℝ _ _ (yImp' x v) := by
        ext <;> simp
      rw [hsplit, map_add] at hv
      have hl : (fderiv ℝ G (x, yImp x)) (ContinuousLinearMap.inl ℝ _ _ v) =
          fderiv ℝ (fun x' ↦ gradient (f x') (lowerSolPt f x)) x v := by
        rw [hyx]
        exact (DFunLike.congr_fun (fderiv_curry_left (hG_diff (x, lowerSolPt f x))) v).symm
      have hr : (fderiv ℝ G (x, yImp x)) (ContinuousLinearMap.inr ℝ _ _ (yImp' x v)) =
          fderiv ℝ (gradient (f x)) (lowerSolPt f x) (yImp' x v) := by
        rw [hyx]
        exact (DFunLike.congr_fun (fderiv_curry_right (hG_diff (x, lowerSolPt f x))) _).symm
      rw [hl, hr] at hv
      simp only [ContinuousLinearMap.comp_apply, neg_apply]
      exact eq_neg_of_add_eq_zero_right hv
    have hinv_x := isInvertible_fderiv_gradient_of_strongConvexOn hσ hf (hsc x hxS)
      (y := lowerSolPt f x)
    calc lowerSolJacobian f x
        = (fderiv ℝ (gradient (f x)) (lowerSolPt f x)).inverse.comp
            (-fderiv ℝ (fun x' ↦ gradient (f x') (lowerSolPt f x)) x) := by
            rw [lowerSolJacobian_def, ContinuousLinearMap.comp_neg]
      _ = (fderiv ℝ (gradient (f x)) (lowerSolPt f x)).inverse.comp
            ((fderiv ℝ (gradient (f x)) (lowerSolPt f x)).comp (yImp' x)) := by rw [hrel]
      _ = ((fderiv ℝ (gradient (f x)) (lowerSolPt f x)).inverse.comp
            (fderiv ℝ (gradient (f x)) (lowerSolPt f x))).comp (yImp' x) := by
            ext v; simp
      _ = yImp' x := by rw [hinv_x.inverse_comp_self, ContinuousLinearMap.id_comp]
  have hx₀_eq : lowerSolJacobian f x₀ = yImp' x₀ := hev_S.self_of_nhdsWithin hx₀
  exact (hyImp'_c0.continuousAt.continuousWithinAt).congr_of_eventuallyEq hev_S hx₀_eq

/-- Hypergradient differentiability of `optimisticVal Set.univ F f` within `S` at every `x₀ ∈ S`
under `Assumption2 S F f σ`. -/
theorem hasGradientWithinAt_optimisticVal_univ {n m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hA2 : Assumption2 S F f σ) (hx₀ : x₀ ∈ S) :
    HasGradientWithinAt (optimisticVal Set.univ F f) (optimisticHypergrad F f x₀) S x₀ := by
  have hy := hasFDerivWithinAt_lowerSolPt hA2.sigma_pos hA2.contDiff_f
    (fun _ hx ↦ hA2.strongConvex_f hx) hx₀
  have hcomp := hasGradientWithinAt_comp_map hA2.contDiff_F hy
  have heq : ∀ x ∈ S, optimisticVal Set.univ F f x = F x (lowerSolPt f x) := fun x hx ↦
    optimisticVal_univ_eq_apply_lowerSolPt F hA2.sigma_pos (hA2.strongConvex_f hx)
      (differentiable_curry_right hA2.contDiff_f x).continuous
  exact hcomp.congr_of_mem heq hx₀

/-- Continuity of `optimisticHypergrad F f` on `S` under `Assumption2 S F f σ`. -/
theorem continuousOn_optimisticHypergrad {n m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {σ : ℝ}
    (hA2 : Assumption2 S F f σ) :
    ContinuousOn (optimisticHypergrad F f) S := by
  have hsc : ∀ x ∈ S, StrongConvexOn Set.univ σ (f x) := fun _ hx ↦ hA2.strongConvex_f hx
  have hy_cont := continuousOn_lowerSolPt hA2.sigma_pos hA2.contDiff_f hsc
  have hJ_cont := continuousOn_lowerSolJacobian hA2.sigma_pos hA2.contDiff_f hsc
  have hpair : ContinuousOn (fun x ↦ (x, lowerSolPt f x)) S := continuousOn_id.prodMk hy_cont
  have hgx : ContinuousOn (fun x ↦ gradient (fun x' ↦ F x' (lowerSolPt f x)) x) S :=
    (contDiff_one_partialGrad_left hA2.contDiff_F).continuous.comp_continuousOn hpair
  have hgy : ContinuousOn (fun x ↦ gradient (F x) (lowerSolPt f x)) S :=
    (contDiff_one_partialGrad_right hA2.contDiff_F).continuous.comp_continuousOn hpair
  have hadj : ContinuousOn (fun x ↦ ContinuousLinearMap.adjoint (lowerSolJacobian f x)) S :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hJ_cont
  exact hgx.add (hadj.clm_apply hgy)

/-- Implicit Function Theorem formula for `fderivWithin ℝ (lowerSolPt f) X x` under
`Assumption2 X F f σ` and `UniqueDiffOn ℝ X`. -/
theorem fderivWithin_lowerSolPt_eq {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hA2 : Assumption2 X F f σ) (hXdiff : UniqueDiffOn ℝ X) (hx : x ∈ X) :
    fderivWithin ℝ (lowerSolPt f) X x =
      -(fderiv ℝ (gradient (f x)) (lowerSolPt f x)).inverse.comp
        (fderiv ℝ (fun x' ↦ gradient (f x') (lowerSolPt f x)) x) := by
  rw [← lowerSolJacobian_def]
  exact (hasFDerivWithinAt_lowerSolPt hA2.sigma_pos hA2.contDiff_f
    (fun _ hx' ↦ hA2.strongConvex_f hx') hx).fderivWithin (hXdiff x hx)

/-- Value-function hypergradient formula for `gradientWithin (optimisticVal Set.univ F f) X x`
under `Assumption2 X F f σ` and `UniqueDiffOn ℝ X`. -/
theorem gradientWithin_optimisticVal_univ_eq {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hA2 : Assumption2 X F f σ) (hXdiff : UniqueDiffOn ℝ X) (hx : x ∈ X) :
    gradientWithin (optimisticVal Set.univ F f) X x =
      gradient (fun x' ↦ F x' (lowerSolPt f x)) x +
        (ContinuousLinearMap.adjoint (fderivWithin ℝ (lowerSolPt f) X x))
          (gradient (F x) (lowerSolPt f x)) := by
  have hg := hasGradientWithinAt_optimisticVal_univ hA2 hx
  have hfd := (hasGradientWithinAt_iff_hasFDerivWithinAt.mp hg).fderivWithin (hXdiff x hx)
  have heq : gradientWithin (optimisticVal Set.univ F f) X x = optimisticHypergrad F f x := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [toDual_gradientWithin, hfd]
  rw [heq, optimisticHypergrad_def,
    (hasFDerivWithinAt_lowerSolPt hA2.sigma_pos hA2.contDiff_f
      (fun _ hx' ↦ hA2.strongConvex_f hx') hx).fderivWithin (hXdiff x hx)]

/-- Ambient Implicit Function Theorem formula for `fderiv ℝ (lowerSolPt f) x` when `f(x', ·)` is
`σ`-strongly convex on an open neighborhood `U` containing `x`. -/
theorem fderiv_lowerSolPt_eq {n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hσ : 0 < σ)
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hscU : ∀ x' ∈ U, StrongConvexOn Set.univ σ (f x')) :
    fderiv ℝ (lowerSolPt f) x =
      -(fderiv ℝ (gradient (f x)) (lowerSolPt f x)).inverse.comp
        (fderiv ℝ (fun x' ↦ gradient (f x') (lowerSolPt f x)) x) := by
  have hw := hasFDerivWithinAt_lowerSolPt hσ hf hscU hxU
  exact (hw.hasFDerivAt (hU.mem_nhds hxU)).fderiv

/-- Ambient value-function hypergradient formula for `gradient (optimisticVal Set.univ F f) x`
when `f(x', ·)` is `σ`-strongly convex on an open neighborhood `U` containing `x`. -/
theorem gradient_optimisticVal_univ_eq {n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hσ : 0 < σ)
    (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hscU : ∀ x' ∈ U, StrongConvexOn Set.univ σ (f x')) :
    gradient (optimisticVal Set.univ F f) x =
      gradient (fun x' ↦ F x' (lowerSolPt f x)) x +
        (ContinuousLinearMap.adjoint (fderiv ℝ (lowerSolPt f) x))
          (gradient (F x) (lowerSolPt f x)) := by
  have hA2U : Assumption2 U F f σ := assumption2_iff.mpr ⟨hσ, hF, hf, hscU⟩
  have hw := hasGradientWithinAt_optimisticVal_univ hA2U hxU
  have hfd := (hasGradientWithinAt_iff_hasFDerivWithinAt.mp hw).hasFDerivAt (hU.mem_nhds hxU)
  have hg : HasGradientAt (optimisticVal Set.univ F f) (optimisticHypergrad F f x) x :=
    hasGradientAt_iff_hasFDerivAt.mpr hfd
  rw [hg.gradient, optimisticHypergrad_def, lowerSolJacobian_def,
    ← fderiv_lowerSolPt_eq hU hxU hσ hf hscU]

/-! ### Differentiability and approximate hypergradient of unconstrained BDA iterates -/

/-- For jointly `C^2` objectives `F` and `f`, every unconstrained BDA iterate
`bdaIter Set.univ F f μ s s α β y₀ k` is `C^1` as a map `ℝ^n → ℝ^m`. -/
theorem contDiff_one_bdaIter_univ {n m : ℕ}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) (hf : ContDiff ℝ 2 (Function.uncurry f))
    (μ s : ℝ) (α β : ℕ → ℝ) (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    ContDiff ℝ 1 (bdaIter Set.univ F f μ s s α β y₀ k) := by
  induction k with
  | zero =>
    have h0 : bdaIter Set.univ F f μ s s α β y₀ 0 = fun _ ↦ y₀ :=
      funext (bdaIter_zero Set.univ F f μ s s α β y₀)
    rw [h0]
    exact contDiff_const
  | succ k ih =>
    have heq : bdaIter Set.univ F f μ s s α β y₀ (k + 1) =
        fun x ↦ bdaIter Set.univ F f μ s s α β y₀ k x -
          ((μ * α k * s) • (fun p : _ × _ ↦ gradient (F p.1) p.2)
              (x, bdaIter Set.univ F f μ s s α β y₀ k x) +
            ((1 - μ) * β k * s) • (fun p : _ × _ ↦ gradient (f p.1) p.2)
              (x, bdaIter Set.univ F f μ s s α β y₀ k x)) :=
      funext (bdaIter_univ_succ F f μ s s α β y₀ k)
    rw [heq]
    have hp : ContDiff ℝ 1 (fun x ↦ (x, bdaIter Set.univ F f μ s s α β y₀ k x)) :=
      contDiff_id.prodMk ih
    exact ih.sub ((((contDiff_one_partialGrad_right hF).comp hp).const_smul (μ * α k * s)).add
      (((contDiff_one_partialGrad_right hf).comp hp).const_smul ((1 - μ) * β k * s)))

private lemma hasFDerivAt_gradY_comp {n m : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {yMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ 2 (Function.uncurry h)) (hy : DifferentiableAt ℝ yMap x) :
    HasFDerivAt (fun x' ↦ gradient (h x') (yMap x'))
      (fderiv ℝ (fun x' ↦ gradient (h x') (yMap x)) x +
        (fderiv ℝ (gradient (h x)) (yMap x)).comp (fderiv ℝ yMap x)) x := by
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ gradient (h p.1) p.2
  have hG' : ContDiff ℝ ((0 : ℕ∞ω) + 1) G := by simpa using contDiff_one_partialGrad_right hh
  have hGd := (contDiff_succ_iff_fderiv.mp hG').1 (x, yMap x)
  have hcomp : HasFDerivAt (fun x' ↦ G (x', yMap x'))
      ((fderiv ℝ G (x, yMap x)).comp
        ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ yMap x))) x := by
    simpa [Function.comp_def] using
      hGd.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hy.hasFDerivAt)
  convert hcomp using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
  have hsplit : (v, fderiv ℝ yMap x v) =
      ContinuousLinearMap.inl ℝ _ _ v + ContinuousLinearMap.inr ℝ _ _ (fderiv ℝ yMap x v) := by
    ext <;> simp
  rw [hsplit, map_add]
  have hl := DFunLike.congr_fun (fderiv_curry_left hGd) v
  have hr := DFunLike.congr_fun (fderiv_curry_right hGd) (fderiv ℝ yMap x v)
  simp only [G, ContinuousLinearMap.comp_apply] at hl hr
  rw [hl, hr]

/-- Unrolled Jacobian recursion for unconstrained BDA iterates `bdaIter Set.univ`. -/
theorem fderiv_bdaIter_univ_succ {n m : ℕ}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) (hf : ContDiff ℝ 2 (Function.uncurry f))
    (μ s : ℝ) (α β : ℕ → ℝ) (y₀ : EuclideanSpace ℝ (Fin m))
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    let ySeq := bdaIter Set.univ F f μ s s α β y₀
    fderiv ℝ (ySeq (k + 1)) x =
      fderiv ℝ (ySeq k) x -
        ((μ * α k * s) • (fderiv ℝ (fun x' ↦ gradient (F x') (ySeq k x)) x +
            (fderiv ℝ (gradient (F x)) (ySeq k x)).comp (fderiv ℝ (ySeq k) x)) +
          ((1 - μ) * β k * s) • (fderiv ℝ (fun x' ↦ gradient (f x') (ySeq k x)) x +
            (fderiv ℝ (gradient (f x)) (ySeq k x)).comp (fderiv ℝ (ySeq k) x))) := by
  intro ySeq
  have hyk_c1 : ContDiff ℝ ((0 : ℕ∞ω) + 1) (ySeq k) := by
    simpa [ySeq] using contDiff_one_bdaIter_univ hF hf μ s α β y₀ k
  have hyk_diff : DifferentiableAt ℝ (ySeq k) x := (contDiff_succ_iff_fderiv.mp hyk_c1).1 x
  have hdF := (hasFDerivAt_gradY_comp hF hyk_diff).const_smul (μ * α k * s)
  have hdf := (hasFDerivAt_gradY_comp hf hyk_diff).const_smul ((1 - μ) * β k * s)
  have hraw := (hyk_diff.hasFDerivAt.sub (hdF.add hdf)).fderiv
  have hstep : ySeq (k + 1) = ySeq k -
      (((μ * α k * s) • fun x' ↦ gradient (F x') (ySeq k x')) +
        ((1 - μ) * β k * s) • fun x' ↦ gradient (f x') (ySeq k x')) := by
    ext x' : 1
    exact bdaIter_univ_succ F f μ s s α β y₀ k x'
  rw [hstep, hraw]

/-- Approximate hypergradient chain-rule formula for `approxVal F ySeq k` along unconstrained BDA
iterates `ySeq = bdaIter Set.univ F f μ s s α β y₀`, together with differentiability at `x`. -/
theorem hasGradientAt_approxVal_bdaIter_univ {n m : ℕ}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) (hf : ContDiff ℝ 2 (Function.uncurry f))
    (μ s : ℝ) (α β : ℕ → ℝ) (y₀ : EuclideanSpace ℝ (Fin m))
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    let ySeq := bdaIter Set.univ F f μ s s α β y₀
    HasGradientAt (approxVal F ySeq k)
      (gradient (fun x' ↦ F x' (ySeq k x)) x +
        (ContinuousLinearMap.adjoint (fderiv ℝ (ySeq k) x)) (gradient (F x) (ySeq k x))) x := by
  intro ySeq
  have hyk_c1 : ContDiff ℝ ((0 : ℕ∞ω) + 1) (ySeq k) := by
    simpa [ySeq] using contDiff_one_bdaIter_univ hF hf μ s α β y₀ k
  have hyk_diff : DifferentiableAt ℝ (ySeq k) x := (contDiff_succ_iff_fderiv.mp hyk_c1).1 x
  have heq : approxVal F ySeq k = fun x' ↦ F x' (ySeq k x') := funext (approxVal_apply F ySeq k)
  rw [heq]
  exact hasGradientAt_comp_map hF hyk_diff.hasFDerivAt

/-- Approximate hypergradient formula `∇ φ_k(x) = ∇_x F(x, y_k(x)) + (D y_k(x))† ∇_y F(x, y_k(x))`
for unconstrained BDA iterates `y_k = bdaIter Set.univ F f μ s s α β y₀ k`. -/
theorem gradient_approxVal_bdaIter_univ {n m : ℕ}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) (hf : ContDiff ℝ 2 (Function.uncurry f))
    (μ s : ℝ) (α β : ℕ → ℝ) (y₀ : EuclideanSpace ℝ (Fin m))
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    let ySeq := bdaIter Set.univ F f μ s s α β y₀
    gradient (approxVal F ySeq k) x =
      gradient (fun x' ↦ F x' (ySeq k x)) x +
        (ContinuousLinearMap.adjoint (fderiv ℝ (ySeq k) x)) (gradient (F x) (ySeq k x)) :=
  (hasGradientAt_approxVal_bdaIter_univ hF hf μ s α β y₀ k x).gradient

end Papers.arxiv_2102_07976
