module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Dachao Lin, Zhihua Zhang,
   Xiangyu Chang, "Explicit Superlinear Convergence Rates of The SR1 Algorithm",
   arXiv:2105.07162, https://arxiv.org/abs/2105.07162. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SelfConcordant.Defs
public import PaperLib.Optimization.SelfConcordant.Strong
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2105_07162.SR1Update

import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.Hessian

/-!
# Section 4 (Part 1): $\mathrm{SR1\_CS}$, Local Stability, and Null-Space Stability

Formalization of Sections 4.1, 4.2 (Lemmas 9–11, Theorem 4, Corollary 5), and 4.3 (Proposition 1)
of Haishan Ye, Dachao Lin, Zhihua Zhang, and Xiangyu Chang, *Explicit Superlinear Convergence Rates
of The SR1 Algorithm* (`arXiv:2105.07162v3`), in Lean with standard axioms (see
`Papers.arxiv_2105_07162.GeneralConvergence` for Theorem 6, Corollary 7, and the regularized
logistic regression witness):

1. **Strong self-concordance for `M ≥ 0` and standing smoothness/strong-convexity assumptions**:
   `IsStronglySelfConcordantNonneg` extending `Optimization.IsStronglySelfConcordant` to `M ≥ 0`
   (so `M = 0` captures exact quadratics), plus the standing Hessian sandwich
   `μ • 1 ≤ ∇²f(x) ≤ L • 1` (`0 < μ`).
2. **Rodomanov–Nesterov pointwise and segment-averaged Hessian sandwiches (Lemma 9)**:
   pointwise and segment-averaged Loewner sandwiches for `IsStronglySelfConcordantNonneg`,
   recovering `M = 0` equality directly.
3. **Algorithm 2 (`SR1_CS`): SR1 with correction strategy**:
   `sr1CSState`, `sr1CSIter`, `sr1CSMat`, `sr1CSPrevRadius`, `sr1CSDir`, `sr1CSRadius`,
   `sr1CSFactor`, `sr1CSCorrMat`, `sr1CSAvgHessian`, `sr1CSPrevAvgHessian`, together with the
   secant gradient-difference identity and unconditional lower Loewner invariants
   `J_{k-1} ≤ G_k` and `J_k ≤ tildeG_k`.
4. **Quasi-Newton step measure `θ(J, G, u)`, Lemma 10, Lemma 11, and Proposition 1**:
   `qnStepMeasure`, its operator-sandwich bound `qnStepMeasure_le_of_sandwich`, the one-step
   Newton-decrement inequality, the local step bound `r_k ≤ (1 + M r_{k-1} / 2) λ_f(x_k)`, and
   null-space stability `u_kᵀ (tildeG_k - J_k) u_k = 0 → G_{k+1} = tildeG_k`.
5. **Local stability and linear contraction (Theorem 4 & Corollary 5)**:
   under `M λ_f(x_0) ≤ ln(3 / 2) / (4 κ)`, inductive preservation of
   `J_{k-1} ≤ G_k ≤ ξ_k κ J_{k-1}`, `exp(M r_{k-1} / 2) λ_k ≤ (1 - 1 / (2 κ))^k λ_0`,
   `r_k ≤ (1 - 1 / (2 κ))^k λ_0`, and `ξ_k ≤ 3 / 2`, yielding `J_k ≤ tildeG_k` and
   `G_k ≤ (3 κ) • ∇²f(x_k)`.

## Main declarations

- `Papers.arxiv_2105_07162.IsStronglySelfConcordantNonneg`,
  `Papers.arxiv_2105_07162.IsStronglySelfConcordantNonneg.hessianMat_sandwich`,
  `Papers.arxiv_2105_07162.IsStronglySelfConcordantNonneg.averageHessianMat_sandwich_left`,
  `Papers.arxiv_2105_07162.IsStronglySelfConcordantNonneg.averageHessianMat_sandwich_right`.
- `Papers.arxiv_2105_07162.sr1CSState`, `Papers.arxiv_2105_07162.sr1CSIter`,
  `Papers.arxiv_2105_07162.sr1CSMat`, `Papers.arxiv_2105_07162.sr1CSPrevRadius`,
  `Papers.arxiv_2105_07162.sr1CSDir`, `Papers.arxiv_2105_07162.sr1CSRadius`,
  `Papers.arxiv_2105_07162.sr1CSFactor`, `Papers.arxiv_2105_07162.sr1CSCorrMat`,
  `Papers.arxiv_2105_07162.sr1CSAvgHessian`, `Papers.arxiv_2105_07162.sr1CSPrevAvgHessian`.
- `Papers.arxiv_2105_07162.qnStepMeasure`,
  `Papers.arxiv_2105_07162.qnStepMeasure_le_of_sandwich`,
  `Papers.arxiv_2105_07162.newtonDecrement_sr1CS_succ_le`,
  `Papers.arxiv_2105_07162.sr1CSRadius_le`,
  `Papers.arxiv_2105_07162.sr1CS_step_stable_of_dotProduct_eq_zero`.
- `Papers.arxiv_2105_07162.sr1CSXi`,
  `Papers.arxiv_2105_07162.sr1CS_local_stability`,
  `Papers.arxiv_2105_07162.sr1CS_corr_and_hessian_bounds`.

## Source correspondence

Read against `sr1.tex` (`arXiv:2105.07162v3`):

- Section 4 (``): `IsStronglySelfConcordantNonneg`.
- Section 4, Lemma 9 (``, ``):
  `IsStronglySelfConcordantNonneg.hessianMat_sandwich`, `averageHessianMat_sandwich_left`,
  `averageHessianMat_sandwich_right`.
- Section 4.1, Algorithm 2 (``):
  `sr1CSState` through `sr1CSPrevAvgHessian`, `sr1CSAvgHessian_mulVec_dir`.
- Section 4.2, Lemma 10 (``, ``, ``):
  `qnStepMeasure`, `qnStepMeasure_le_of_sandwich`, `newtonDecrement_sr1CS_succ_le`.
- Section 4.2, Lemma 11 (``): `sr1CSRadius_le`.
- Section 4.2, Theorem 4 (``, ``–``):
  `sr1CSXi`, `sr1CS_local_stability`.
- Section 4.2, Corollary 5 (``): `sr1CS_corr_and_hessian_bounds`.
- Section 4.3, Proposition 1 (``): `sr1CS_step_stable_of_dotProduct_eq_zero`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_07162

open Filter InnerProductSpace MeasureTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise RealInnerProductSpace

/-! ### 1. Strong Self-Concordance for `M ≥ 0` and Standing Smoothness Assumptions -/

section StronglySelfConcordantNonneg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonnegative-parameter strong self-concordance (`M ≥ 0`): `f` is `C²`, globally convex, and
satisfies `∇²f(y) - ∇²f(x) ≤ (M ‖y - x‖_z) ∇²f(w)` for all `x, y, z, w`. When `M = 0`, this
forces constant Hessian (quadratic `f`). -/
def IsStronglySelfConcordantNonneg (f : EuclideanSpace ℝ ι → ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ContDiff ℝ 2 f ∧ ConvexOn ℝ Set.univ f ∧
    ∀ x y z w : EuclideanSpace ℝ ι,
      Optimization.hessianMat f y - Optimization.hessianMat f x ≤
        (M * Optimization.hessianLocalNorm f z (y - x)) • Optimization.hessianMat f w

theorem isStronglySelfConcordantNonneg_def (f : EuclideanSpace ℝ ι → ℝ) (M : ℝ) :
    IsStronglySelfConcordantNonneg f M =
      (0 ≤ M ∧ ContDiff ℝ 2 f ∧ ConvexOn ℝ Set.univ f ∧
        ∀ x y z w : EuclideanSpace ℝ ι,
          Optimization.hessianMat f y - Optimization.hessianMat f x ≤
            (M * Optimization.hessianLocalNorm f z (y - x)) • Optimization.hessianMat f w) :=
  rfl

@[grind =]
theorem isStronglySelfConcordantNonneg_iff {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} :
    IsStronglySelfConcordantNonneg f M ↔
      0 ≤ M ∧ ContDiff ℝ 2 f ∧ ConvexOn ℝ Set.univ f ∧
        ∀ x y z w : EuclideanSpace ℝ ι,
          Optimization.hessianMat f y - Optimization.hessianMat f x ≤
            (M * Optimization.hessianLocalNorm f z (y - x)) • Optimization.hessianMat f w :=
  Iff.rfl

theorem IsStronglySelfConcordantNonneg.nonneg {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordantNonneg f M) : 0 ≤ M := hf.1

theorem IsStronglySelfConcordantNonneg.contDiff {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordantNonneg f M) : ContDiff ℝ 2 f := hf.2.1

theorem IsStronglySelfConcordantNonneg.convexOn {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordantNonneg f M) : ConvexOn ℝ Set.univ f := hf.2.2.1

theorem IsStronglySelfConcordantNonneg.hessianMat_sub_le {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordantNonneg f M) (x y z w : EuclideanSpace ℝ ι) :
    Optimization.hessianMat f y - Optimization.hessianMat f x ≤
      (M * Optimization.hessianLocalNorm f z (y - x)) • Optimization.hessianMat f w :=
  hf.2.2.2 x y z w

/-- Embed `Optimization.IsStronglySelfConcordant` (`M > 0`) into
`IsStronglySelfConcordantNonneg`. -/
theorem IsStronglySelfConcordantNonneg.of_isStronglySelfConcordant
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : Optimization.IsStronglySelfConcordant f M) :
    IsStronglySelfConcordantNonneg f M := by
  refine ⟨hf.pos.le, hf.contDiff, hf.convexOn, fun x y z w ↦ ?_⟩
  rw [Optimization.hessianLocalNorm_sub_comm f z y x]
  exact hf.hessianMat_sub_le x y z w

/-- When `0 < M`, `IsStronglySelfConcordantNonneg` coincides with
`Optimization.IsStronglySelfConcordant`. -/
theorem IsStronglySelfConcordantNonneg.to_isStronglySelfConcordant
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStronglySelfConcordantNonneg f M)
    (hM : 0 < M) : Optimization.IsStronglySelfConcordant f M := by
  refine ⟨hM, hf.contDiff, hf.convexOn, fun x y z w ↦ ?_⟩
  rw [Optimization.hessianLocalNorm_sub_comm f z x y]
  exact hf.hessianMat_sub_le x y z w

/-- When `M = 0`, strong self-concordance forces constant Hessian `∇²f(y) = ∇²f(x)`. -/
theorem IsStronglySelfConcordantNonneg.hessianMat_eq_of_zero {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsStronglySelfConcordantNonneg f 0) (x y : EuclideanSpace ℝ ι) :
    Optimization.hessianMat f y = Optimization.hessianMat f x := by
  have h1 : Optimization.hessianMat f y - Optimization.hessianMat f x ≤ 0 := by
    simpa using hf.hessianMat_sub_le x y x x
  have h2 : Optimization.hessianMat f x - Optimization.hessianMat f y ≤ 0 := by
    simpa using hf.hessianMat_sub_le y x x x
  exact le_antisymm (sub_nonpos.mp h1) (sub_nonpos.mp h2)

/-- When `M = 0`, `averageHessianMat f x y = hessianMat f x`. -/
theorem IsStronglySelfConcordantNonneg.averageHessianMat_eq_of_zero
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsStronglySelfConcordantNonneg f 0)
    (x y : EuclideanSpace ℝ ι) :
    Optimization.averageHessianMat f x y = Optimization.hessianMat f x := by
  rw [Optimization.averageHessianMat_def]
  have hconst : ∀ t : ℝ,
      Optimization.hessianMat f (x + t • (y - x)) = Optimization.hessianMat f x :=
    fun t ↦ hf.hessianMat_eq_of_zero x (x + t • (y - x))
  simp only [hconst, intervalIntegral.integral_const, sub_zero, one_smul]

end StronglySelfConcordantNonneg

section StandingAssumptions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under `0 < μ`, `[Nonempty ι]`, and `∀ x, μ • 1 ≤ ∇²f(x) ≤ L • 1`, we obtain `μ ≤ L`, `0 < L`,
`1 ≤ κ`, positive-definite Hessians everywhere, and `μ • 1 ≤ J(x, y) ≤ L • 1`. -/
theorem standing_hessian_bounds [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ} {μ L : ℝ}
    (hμ : 0 < μ) (hf : ContDiff ℝ 2 f)
    (hH : ∀ x : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
        Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ)) :
    μ ≤ L ∧ 0 < L ∧ 1 ≤ conditionNumber μ L ∧
      (∀ x : EuclideanSpace ℝ ι, (Optimization.hessianMat f x).PosDef) ∧
      StrictConvexOn ℝ Set.univ f ∧
      (∀ x y : EuclideanSpace ℝ ι,
        μ • (1 : Matrix ι ι ℝ) ≤ Optimization.averageHessianMat f x y ∧
          Optimization.averageHessianMat f x y ≤ L • (1 : Matrix ι ι ℝ)) ∧
      (∀ x y : EuclideanSpace ℝ ι, (Optimization.averageHessianMat f x y).PosDef) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hμL : μ ≤ L := by
    have hdot := Matrix.dotProduct_mulVec_le_of_loewner ((hH 0).1.trans (hH 0).2) (Pi.single i₀ 1)
    simpa [Matrix.smul_mulVec, dotProduct_single] using hdot
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hκ : 1 ≤ conditionNumber μ L := one_le_conditionNumber hμ hμL
  have hpos : ∀ x, (Optimization.hessianMat f x).PosDef := fun x ↦
    posDef_of_le (Matrix.PosDef.one.smul hμ) (hH x).1
  have hJ : ∀ x y, μ • (1 : Matrix ι ι ℝ) ≤ Optimization.averageHessianMat f x y ∧
      Optimization.averageHessianMat f x y ≤ L • (1 : Matrix ι ι ℝ) := fun x y ↦ by
    have hcont : ContinuousOn (fun t : ℝ ↦ Optimization.hessianMat f (x + t • (y - x)))
        (uIcc 0 1) :=
      ((Optimization.continuous_hessianMat hf).comp
        (by fun_prop : Continuous fun t : ℝ ↦ x + t • (y - x))).continuousOn
    have hlo := Matrix.intervalIntegral_mono_loewner continuousOn_const hcont
      fun t _ ↦ (hH (x + t • (y - x))).1
    have hhi := Matrix.intervalIntegral_mono_loewner hcont continuousOn_const
      fun t _ ↦ (hH (x + t • (y - x))).2
    rw [intervalIntegral.integral_const, sub_zero, one_smul,
      ← Optimization.averageHessianMat_def] at hlo hhi
    exact ⟨hlo, hhi⟩
  exact ⟨hμL, hL, hκ, hpos, Optimization.strictConvexOn_univ_of_posDef_hessianMat hf hpos, hJ,
    fun x y ↦ posDef_of_le (Matrix.PosDef.one.smul hμ) (hJ x y).1⟩

end StandingAssumptions

/-! ### 2. Lemma 9: Pointwise and Average-Hessian Sandwiches for `M ≥ 0` -/

section Lemma9

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pointwise Hessian Loewner sandwich for `M ≥ 0`:
`(1 + M ‖y - x‖_x)⁻¹ ∇²f(x) ≤ ∇²f(y) ≤ (1 + M ‖y - x‖_x) ∇²f(x)`. -/
theorem IsStronglySelfConcordantNonneg.hessianMat_sandwich {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordantNonneg f M) (x y : EuclideanSpace ℝ ι) :
    let r : ℝ := Optimization.hessianLocalNorm f x (y - x)
    (1 + M * r)⁻¹ • Optimization.hessianMat f x ≤ Optimization.hessianMat f y ∧
      Optimization.hessianMat f y ≤ (1 + M * r) • Optimization.hessianMat f x := by
  intro r
  rcases eq_or_lt_of_le hf.nonneg with rfl | hM
  · simp [r, hf.hessianMat_eq_of_zero x y]
  · have hfpos := hf.to_isStronglySelfConcordant hM
    exact ⟨by simpa only [one_div] using hfpos.hessianMat_lower x y, hfpos.hessianMat_upper x y⟩

/-- Segment-averaged Hessian Loewner sandwich relative to the left endpoint:
`(1 + M ‖y - x‖_x / 2)⁻¹ ∇²f(x) ≤ J(x, y) ≤ (1 + M ‖y - x‖_x / 2) ∇²f(x)`. -/
theorem IsStronglySelfConcordantNonneg.averageHessianMat_sandwich_left
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStronglySelfConcordantNonneg f M)
    (x y : EuclideanSpace ℝ ι) :
    let r : ℝ := Optimization.hessianLocalNorm f x (y - x)
    (1 + M * r / 2)⁻¹ • Optimization.hessianMat f x ≤ Optimization.averageHessianMat f x y ∧
      Optimization.averageHessianMat f x y ≤ (1 + M * r / 2) • Optimization.hessianMat f x := by
  intro r
  rcases eq_or_lt_of_le hf.nonneg with rfl | hM
  · simp [r, hf.averageHessianMat_eq_of_zero x y]
  · have hfpos := hf.to_isStronglySelfConcordant hM
    exact ⟨by simpa only [one_div] using hfpos.averageHessianMat_lower_left x y,
      hfpos.averageHessianMat_upper_left x y⟩

/-- Segment-averaged Hessian Loewner sandwich relative to the right endpoint:
`(1 + M ‖y - x‖_x / 2)⁻¹ ∇²f(y) ≤ J(x, y) ≤ (1 + M ‖y - x‖_x / 2) ∇²f(y)`. -/
theorem IsStronglySelfConcordantNonneg.averageHessianMat_sandwich_right
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStronglySelfConcordantNonneg f M)
    (x y : EuclideanSpace ℝ ι) :
    let r : ℝ := Optimization.hessianLocalNorm f x (y - x)
    (1 + M * r / 2)⁻¹ • Optimization.hessianMat f y ≤ Optimization.averageHessianMat f x y ∧
      Optimization.averageHessianMat f x y ≤ (1 + M * r / 2) • Optimization.hessianMat f y := by
  intro r
  rcases eq_or_lt_of_le hf.nonneg with rfl | hM
  · simp [r, hf.averageHessianMat_eq_of_zero x y, hf.hessianMat_eq_of_zero x y]
  · have hfpos := hf.to_isStronglySelfConcordant hM
    exact ⟨by simpa only [one_div] using hfpos.averageHessianMat_lower_right x y,
      hfpos.averageHessianMat_upper_right x y⟩

end Lemma9

/-! ### 3. Algorithm 2 (`SR1_CS`): State Recurrence, Projections, and Unconditional Lower Bounds -/

section Algorithm2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single step of `SR1_CS` mapping `(x_k, G_k, r_{k-1})` to `(x_{k+1}, G_{k+1}, r_k)`. -/
noncomputable def sr1CSStep (f : EuclideanSpace ℝ ι → ℝ) (M : ℝ)
    (s : EuclideanSpace ℝ ι × Matrix ι ι ℝ × ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ × ℝ :=
  let x := s.1
  let G := s.2.1
  let rPrev := s.2.2
  let u : EuclideanSpace ℝ ι := -WithLp.toLp 2 (G⁻¹ *ᵥ (gradient f x).ofLp)
  let xNext : EuclideanSpace ℝ ι := x + u
  let r : ℝ := Optimization.hessianLocalNorm f x u
  let a : ℝ := (1 + M * rPrev / 2) * (1 + M * r / 2)
  let GCorr : Matrix ι ι ℝ := a • G
  let J : Matrix ι ι ℝ := Optimization.averageHessianMat f x xNext
  (xNext, sr1Update J GCorr u.ofLp, r)

/-- Iterated state `(x_k, G_k, r_{k-1})` of `SR1_CS` initialized at `(x₀, L • 1, 0)`. -/
noncomputable def sr1CSState (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι × Matrix ι ι ℝ × ℝ
  | 0 => (x₀, L • (1 : Matrix ι ι ℝ), 0)
  | k + 1 => sr1CSStep f M (sr1CSState f M L x₀ k)

theorem sr1CSState_zero (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    sr1CSState f M L x₀ 0 = (x₀, L • (1 : Matrix ι ι ℝ), 0) := rfl

theorem sr1CSState_succ (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    sr1CSState f M L x₀ (k + 1) = sr1CSStep f M (sr1CSState f M L x₀ k) := rfl

/-- Iterate `x_k` of `SR1_CS`. -/
noncomputable def sr1CSIter (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : EuclideanSpace ℝ ι :=
  (sr1CSState f M L x₀ k).1

/-- Hessian approximation `G_k` of `SR1_CS`. -/
noncomputable def sr1CSMat (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : Matrix ι ι ℝ :=
  (sr1CSState f M L x₀ k).2.1

/-- Previous step radius `r_{k-1}` stored in state `k` (`0` at `k = 0`). -/
noncomputable def sr1CSPrevRadius (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : ℝ :=
  (sr1CSState f M L x₀ k).2.2

/-- Search direction `u_k = -G_k⁻¹ ∇f(x_k)` of `SR1_CS`. -/
noncomputable def sr1CSDir (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : EuclideanSpace ℝ ι :=
  -WithLp.toLp 2 ((sr1CSMat f M L x₀ k)⁻¹ *ᵥ (gradient f (sr1CSIter f M L x₀ k)).ofLp)

theorem sr1CSDir_def (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    sr1CSDir f M L x₀ k =
      -WithLp.toLp 2 ((sr1CSMat f M L x₀ k)⁻¹ *ᵥ (gradient f (sr1CSIter f M L x₀ k)).ofLp) :=
  rfl

/-- Local step length `r_k = ‖u_k‖_{x_k}` of `SR1_CS`. -/
noncomputable def sr1CSRadius (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : ℝ :=
  Optimization.hessianLocalNorm f (sr1CSIter f M L x₀ k) (sr1CSDir f M L x₀ k)

theorem sr1CSRadius_def (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    sr1CSRadius f M L x₀ k =
      Optimization.hessianLocalNorm f (sr1CSIter f M L x₀ k) (sr1CSDir f M L x₀ k) :=
  rfl

/-- Correction scalar `a_k = (1 + M r_{k-1} / 2)(1 + M r_k / 2)` of `SR1_CS`. -/
noncomputable def sr1CSFactor (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : ℝ :=
  (1 + M * sr1CSPrevRadius f M L x₀ k / 2) * (1 + M * sr1CSRadius f M L x₀ k / 2)

theorem sr1CSFactor_def (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    sr1CSFactor f M L x₀ k =
      (1 + M * sr1CSPrevRadius f M L x₀ k / 2) * (1 + M * sr1CSRadius f M L x₀ k / 2) :=
  rfl

/-- Corrected Hessian approximation `a_k • G_k` of `SR1_CS`. -/
noncomputable def sr1CSCorrMat (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : Matrix ι ι ℝ :=
  sr1CSFactor f M L x₀ k • sr1CSMat f M L x₀ k

theorem sr1CSCorrMat_def (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    sr1CSCorrMat f M L x₀ k = sr1CSFactor f M L x₀ k • sr1CSMat f M L x₀ k :=
  rfl

/-- Segment-averaged Hessian `J_k = ∫₀¹ ∇²f(x_k + t u_k) dt` of `SR1_CS`. -/
noncomputable def sr1CSAvgHessian (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : Matrix ι ι ℝ :=
  Optimization.averageHessianMat f (sr1CSIter f M L x₀ k) (sr1CSIter f M L x₀ (k + 1))

theorem sr1CSAvgHessian_def (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    sr1CSAvgHessian f M L x₀ k =
      Optimization.averageHessianMat f (sr1CSIter f M L x₀ k) (sr1CSIter f M L x₀ (k + 1)) :=
  rfl

/-- Previous segment-averaged Hessian `J_{k-1}` with `J_{-1} = ∇²f(x₀)`. -/
noncomputable def sr1CSPrevAvgHessian (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) : ℕ → Matrix ι ι ℝ
  | 0 => Optimization.hessianMat f x₀
  | k + 1 => sr1CSAvgHessian f M L x₀ k

@[simp, grind =]
theorem sr1CSIter_zero (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    sr1CSIter f M L x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem sr1CSMat_zero (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    sr1CSMat f M L x₀ 0 = L • (1 : Matrix ι ι ℝ) := rfl

@[simp, grind =]
theorem sr1CSPrevRadius_zero (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    sr1CSPrevRadius f M L x₀ 0 = 0 := rfl

@[simp, grind =]
theorem sr1CSPrevAvgHessian_zero (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    sr1CSPrevAvgHessian f M L x₀ 0 = Optimization.hessianMat f x₀ := rfl

@[simp, grind =]
theorem sr1CSPrevAvgHessian_succ (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (k : ℕ) : sr1CSPrevAvgHessian f M L x₀ (k + 1) = sr1CSAvgHessian f M L x₀ k := rfl

@[simp, grind =]
theorem sr1CSIter_succ (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    sr1CSIter f M L x₀ (k + 1) = sr1CSIter f M L x₀ k + sr1CSDir f M L x₀ k := rfl

@[simp, grind =]
theorem sr1CSPrevRadius_succ (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (k : ℕ) : sr1CSPrevRadius f M L x₀ (k + 1) = sr1CSRadius f M L x₀ k := rfl

theorem sr1CSIter_succ_sub (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (k : ℕ) : sr1CSIter f M L x₀ (k + 1) - sr1CSIter f M L x₀ k = sr1CSDir f M L x₀ k := by
  simp [sr1CSIter_succ]

theorem sr1CSMat_succ (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    sr1CSMat f M L x₀ (k + 1) =
      sr1Update (sr1CSAvgHessian f M L x₀ k) (sr1CSCorrMat f M L x₀ k)
        (sr1CSDir f M L x₀ k).ofLp :=
  rfl

theorem sr1CSDir_ofLp (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    (sr1CSDir f M L x₀ k).ofLp =
      -((sr1CSMat f M L x₀ k)⁻¹ *ᵥ (gradient f (sr1CSIter f M L x₀ k)).ofLp) :=
  rfl

theorem sr1CSRadius_nonneg (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (k : ℕ) : 0 ≤ sr1CSRadius f M L x₀ k :=
  Optimization.hessianLocalNorm_nonneg _ _ _

theorem sr1CSPrevRadius_nonneg (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ∀ k : ℕ, 0 ≤ sr1CSPrevRadius f M L x₀ k
  | 0 => le_rfl
  | k + 1 => by rw [sr1CSPrevRadius_succ]; exact sr1CSRadius_nonneg f M L x₀ k

theorem one_le_sr1CSFactor {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : 1 ≤ sr1CSFactor f M L x₀ k := by
  rw [sr1CSFactor]
  have h1 : 1 ≤ 1 + M * sr1CSPrevRadius f M L x₀ k / 2 :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg hM (sr1CSPrevRadius_nonneg f M L x₀ k))
      two_pos.le)
  have h2 : 1 ≤ 1 + M * sr1CSRadius f M L x₀ k / 2 :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg hM (sr1CSRadius_nonneg f M L x₀ k)) two_pos.le)
  simpa using mul_le_mul h1 h2 zero_le_one (by linarith)

theorem sr1CSFactor_pos {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : 0 < sr1CSFactor f M L x₀ k :=
  lt_of_lt_of_le one_pos (one_le_sr1CSFactor hM L x₀ k)

/-- Secant gradient-difference identity: `J_k u_k = ∇f(x_{k+1}) - ∇f(x_k)`. -/
theorem sr1CSAvgHessian_mulVec_dir {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (M L : ℝ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    sr1CSAvgHessian f M L x₀ k *ᵥ (sr1CSDir f M L x₀ k).ofLp =
      (gradient f (sr1CSIter f M L x₀ (k + 1)) - gradient f (sr1CSIter f M L x₀ k)).ofLp := by
  have h := Optimization.gradient_ofLp_eq_add_averageHessianMat_mulVec hf
    (sr1CSIter f M L x₀ k) (sr1CSIter f M L x₀ (k + 1))
  rw [sr1CSIter_succ_sub] at h
  change _ = (gradient f (sr1CSIter f M L x₀ (k + 1))).ofLp -
    (gradient f (sr1CSIter f M L x₀ k)).ofLp
  rw [h, add_sub_cancel_left]
  rfl

/-- Unconditional Loewner invariant of `SR1_CS`: from standing assumptions
`0 < μ`, `μ • 1 ≤ ∇²f(x) ≤ L • 1`, and `IsStronglySelfConcordantNonneg f M` alone (without any
local initialization condition), for every `k ≥ 0`:
`J_{k-1} ≤ G_k`, `J_k ≤ a_k • G_k`, and `G_k.PosDef`. -/
theorem sr1CS_unconditional_invariant [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ}
    (hμ : 0 < μ) (hf : IsStronglySelfConcordantNonneg f M)
    (hH : ∀ x : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
        Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ))
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    sr1CSPrevAvgHessian f M L x₀ k ≤ sr1CSMat f M L x₀ k ∧
      sr1CSAvgHessian f M L x₀ k ≤ sr1CSCorrMat f M L x₀ k ∧
      (sr1CSMat f M L x₀ k).PosDef := by
  have hstand := standing_hessian_bounds hμ hf.contDiff hH
  have hposH : ∀ x, (Optimization.hessianMat f x).PosDef := hstand.2.2.2.1
  have hJpos : ∀ x y, (Optimization.averageHessianMat f x y).PosDef := hstand.2.2.2.2.2.2
  have hprev_pos : ∀ j : ℕ, (sr1CSPrevAvgHessian f M L x₀ j).PosDef := by
    intro j; cases j with
    | zero => exact hposH x₀
    | succ m => exact hJpos _ _
  have hstep : ∀ j : ℕ,
      sr1CSPrevAvgHessian f M L x₀ j ≤ sr1CSMat f M L x₀ j →
      sr1CSAvgHessian f M L x₀ j ≤ sr1CSCorrMat f M L x₀ j := by
    intro j hjG
    set rPrev : ℝ := sr1CSPrevRadius f M L x₀ j
    set rCurr : ℝ := sr1CSRadius f M L x₀ j
    have hrPrev : 0 ≤ rPrev := sr1CSPrevRadius_nonneg f M L x₀ j
    have hrCurr : 0 ≤ rCurr := sr1CSRadius_nonneg f M L x₀ j
    have hc1 : 0 < 1 + M * rPrev / 2 := by have := hf.nonneg; positivity
    have hc2 : 0 < 1 + M * rCurr / 2 := by have := hf.nonneg; positivity
    have hlow1 : (1 + M * rPrev / 2)⁻¹ • Optimization.hessianMat f (sr1CSIter f M L x₀ j) ≤
        sr1CSPrevAvgHessian f M L x₀ j := by
      cases j with
      | zero =>
        simp [rPrev]
      | succ m =>
        have hright := hf.averageHessianMat_sandwich_right
          (sr1CSIter f M L x₀ m) (sr1CSIter f M L x₀ (m + 1))
        rw [sr1CSIter_succ_sub] at hright
        exact hright.1
    have hlow2 : (1 + M * rCurr / 2)⁻¹ • sr1CSAvgHessian f M L x₀ j ≤
        Optimization.hessianMat f (sr1CSIter f M L x₀ j) := by
      have hleft := hf.averageHessianMat_sandwich_left
        (sr1CSIter f M L x₀ j) (sr1CSIter f M L x₀ (j + 1))
      rw [sr1CSIter_succ_sub] at hleft
      have hs := smul_le_smul_of_nonneg_left hleft.2 (inv_pos.mpr hc2).le
      rw [smul_smul] at hs
      change _ ≤ (_ * (1 + M * rCurr / 2)) • _ at hs
      rwa [inv_mul_cancel₀ hc2.ne', one_smul] at hs
    have hchain : ((1 + M * rPrev / 2) * (1 + M * rCurr / 2))⁻¹ •
        sr1CSAvgHessian f M L x₀ j ≤ sr1CSMat f M L x₀ j := by
      have hs := smul_le_smul_of_nonneg_left hlow2 (inv_pos.mpr hc1).le
      rw [smul_smul, ← mul_inv_rev, mul_comm (1 + M * rCurr / 2)] at hs
      exact (hs.trans hlow1).trans hjG
    have hmul := smul_le_smul_of_nonneg_left hchain (mul_pos hc1 hc2).le
    rw [smul_smul, mul_inv_cancel₀ (mul_pos hc1 hc2).ne', one_smul] at hmul
    exact hmul
  have hind : ∀ j : ℕ, sr1CSPrevAvgHessian f M L x₀ j ≤ sr1CSMat f M L x₀ j := by
    intro j
    induction j with
    | zero => exact (hH x₀).2
    | succ m ih =>
      rw [sr1CSPrevAvgHessian_succ, sr1CSMat_succ]
      exact le_sr1Update (hstep m ih) _
  have hGk_le := hind k
  have hJk_le := hstep k hGk_le
  exact ⟨hGk_le, hJk_le, posDef_of_le (hprev_pos k) hGk_le⟩

theorem sr1CSMat_mulVec_dir [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ}
    (hμ : 0 < μ) (hf : IsStronglySelfConcordantNonneg f M)
    (hH : ∀ x : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
        Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ))
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    sr1CSMat f M L x₀ k *ᵥ (sr1CSDir f M L x₀ k).ofLp =
      -(gradient f (sr1CSIter f M L x₀ k)).ofLp := by
  have hG : (sr1CSMat f M L x₀ k).PosDef :=
    (sr1CS_unconditional_invariant hμ hf hH x₀ k).2.2
  have hdet : IsUnit (sr1CSMat f M L x₀ k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  rw [sr1CSDir_ofLp, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

theorem gradient_sr1CSIter_succ_ofLp [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ}
    (hμ : 0 < μ) (hf : IsStronglySelfConcordantNonneg f M)
    (hH : ∀ x : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
        Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ))
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    (gradient f (sr1CSIter f M L x₀ (k + 1))).ofLp =
      -((sr1CSMat f M L x₀ k - sr1CSAvgHessian f M L x₀ k) *ᵥ
        (sr1CSDir f M L x₀ k).ofLp) := by
  have hsec := sr1CSAvgHessian_mulVec_dir hf.contDiff M L x₀ k
  have hG := sr1CSMat_mulVec_dir hμ hf hH x₀ k
  rw [Matrix.sub_mulVec, hG, hsec, WithLp.ofLp_sub, neg_sub]
  change (gradient f (sr1CSIter f M L x₀ (k + 1))).ofLp =
    (gradient f (sr1CSIter f M L x₀ (k + 1))).ofLp -
      (gradient f (sr1CSIter f M L x₀ k)).ofLp -
      -(gradient f (sr1CSIter f M L x₀ k)).ofLp
  ring

end Algorithm2

/-! ### 4. Step Progress Measure `θ(J, G, u)`, Lemma 10, Lemma 11, and Proposition 1 -/

section MeasureAndLemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quasi-Newton step progress measure
`θ(J, G, u) = √((uᵀ (G - J) J⁻¹ (G - J) u) / (uᵀ G J⁻¹ G u))`. -/
noncomputable def qnStepMeasure (J G : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ :=
  Real.sqrt
    ((u ⬝ᵥ (((G - J) * J⁻¹ * (G - J)) *ᵥ u)) / (u ⬝ᵥ ((G * J⁻¹ * G) *ᵥ u)))

theorem qnStepMeasure_def (J G : Matrix ι ι ℝ) (u : ι → ℝ) :
    qnStepMeasure J G u =
      Real.sqrt
        ((u ⬝ᵥ (((G - J) * J⁻¹ * (G - J)) *ᵥ u)) / (u ⬝ᵥ ((G * J⁻¹ * G) *ᵥ u))) :=
  rfl

@[simp, grind =]
theorem qnStepMeasure_zero_right (J G : Matrix ι ι ℝ) : qnStepMeasure J G 0 = 0 := by
  simp [qnStepMeasure_def]

theorem qnStepMeasure_nonneg (J G : Matrix ι ι ℝ) (u : ι → ℝ) : 0 ≤ qnStepMeasure J G u :=
  Real.sqrt_nonneg _

/-- Operator-sandwich upper bound on `qnStepMeasure`:
if `J.PosDef`, `G.PosDef`, `-α • G ≤ G - J`, and `G - J ≤ β • G`, then
`qnStepMeasure J G u ≤ max |α| |β|`. -/
theorem qnStepMeasure_le_of_sandwich {J G : Matrix ι ι ℝ} {α β : ℝ}
    (hJ : J.PosDef) (hG : G.PosDef)
    (hlo : (-α) • G ≤ G - J) (hhi : G - J ≤ β • G) (u : ι → ℝ) :
    qnStepMeasure J G u ≤ max |α| |β| := by
  let S : Matrix ι ι ℝ := CFC.sqrt J
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg J)
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS_psd.isHermitian
  have hSS : S * S = J := CFC.sqrt_mul_sqrt_self J hJ.posSemidef.nonneg
  have hS_det : IsUnit S.det := by
    have hJ_det : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ.isUnit
    rw [← hSS, Matrix.det_mul] at hJ_det
    exact isUnit_of_mul_isUnit_left hJ_det
  let R : Matrix ι ι ℝ := S⁻¹
  have hSR : S * R = 1 := Matrix.mul_nonsing_inv S hS_det
  have hRS : R * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hRT : Rᵀ = R := by dsimp [R]; rw [Matrix.transpose_nonsing_inv, hS_symm.eq]
  have hJinv : J⁻¹ = R * R := by
    refine Matrix.inv_eq_right_inv ?_
    calc J * (R * R) = S * (S * R) * R := by rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSR, Matrix.mul_one, hSR]
  let C : Matrix ι ι ℝ := R * G * R
  have hR_inj : Function.Injective R.mulVec := fun x y hxy ↦ by
    have h := congrArg S.mulVec hxy
    simpa only [Matrix.mulVec_mulVec, hSR, Matrix.one_mulVec] using h
  have hC_pos : C.PosDef := by
    simpa only [C, Matrix.conjTranspose_eq_transpose_of_trivial, hRT] using
      hG.conjTranspose_mul_mul_same hR_inj
  have hC_herm : C.IsHermitian := hC_pos.isHermitian
  have hRJ : R * J * R = 1 := by
    calc R * J * R = (R * S) * (S * R) := by rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRS, hSR, Matrix.mul_one]
  have hRsub : R * (G - J) * R = C - 1 := by
    dsimp [C]; rw [Matrix.mul_sub, Matrix.sub_mul, hRJ]
  have hlo_C : (-α) • C ≤ C - 1 := by
    have h := Matrix.transpose_mul_mul_le_of_le hlo R
    simpa only [C, hRT, Matrix.mul_smul, Matrix.smul_mul, hRsub] using h
  have hhi_C : C - 1 ≤ β • C := by
    have h := Matrix.transpose_mul_mul_le_of_le hhi R
    simpa only [C, hRT, Matrix.mul_smul, Matrix.smul_mul, hRsub] using h
  let c : ℝ := max |α| |β|
  have hc_nonneg : 0 ≤ c := le_trans (abs_nonneg α) (le_max_left |α| |β|)
  let U : Matrix ι ι ℝ := hC_herm.eigenvectorUnitary
  let d : ι → ℝ := hC_herm.eigenvalues
  have hUT : Uᵀ = star U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hstarU_U : star U * U = 1 := Unitary.coe_star_mul_self hC_herm.eigenvectorUnitary
  have hU_starU : U * star U = 1 := Unitary.coe_mul_star_self hC_herm.eigenvectorUnitary
  have hdiagC : Uᵀ * C * U = Matrix.diagonal d := by
    have h := hC_herm.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, Function.comp_def,
      RCLike.ofReal_real_eq_id, id_eq, U, d, hUT] using h
  have hdiag1 : Uᵀ * (1 : Matrix ι ι ℝ) * U = Matrix.diagonal (fun _ ↦ (1 : ℝ)) := by
    rw [Matrix.mul_one, hUT, hstarU_U, ← Matrix.diagonal_one]
  have hdiag_lo : Matrix.diagonal (fun i ↦ -α * d i) ≤ Matrix.diagonal (fun i ↦ d i - 1) := by
    have h := Matrix.transpose_mul_mul_le_of_le hlo_C U
    rw [Matrix.mul_smul, Matrix.smul_mul, hdiagC, Matrix.mul_sub, Matrix.sub_mul, hdiagC,
      hdiag1] at h
    convert h using 1 <;> ext i j <;> by_cases hij : i = j <;> simp [hij]
  have hdiag_hi : Matrix.diagonal (fun i ↦ d i - 1) ≤ Matrix.diagonal (fun i ↦ β * d i) := by
    have h := Matrix.transpose_mul_mul_le_of_le hhi_C U
    rw [Matrix.mul_smul, Matrix.smul_mul, hdiagC, Matrix.mul_sub, Matrix.sub_mul, hdiagC,
      hdiag1] at h
    convert h using 1 <;> ext i j <;> by_cases hij : i = j <;> simp [hij]
  have hd_pos (i : ι) : 0 < d i := hC_pos.eigenvalues_pos i
  have hsq_le (i : ι) : (d i - 1) ^ 2 ≤ c ^ 2 * (d i) ^ 2 := by
    have hlo_iff := hdiag_lo; have hhi_iff := hdiag_hi
    rw [Matrix.le_iff, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff] at hlo_iff hhi_iff
    have hcα : -c ≤ -α := neg_le_neg ((le_abs_self α).trans (le_max_left |α| |β|))
    have hβc : β ≤ c := (le_abs_self β).trans (le_max_right |α| |β|)
    have h1 : -(c * d i) ≤ d i - 1 := by
      have hm := mul_le_mul_of_nonneg_right hcα (hd_pos i).le; linarith [sub_nonneg.mp (hlo_iff i)]
    have h2 : d i - 1 ≤ c * d i := by
      have hm := mul_le_mul_of_nonneg_right hβc (hd_pos i).le; linarith [sub_nonneg.mp (hhi_iff i)]
    have hsq : (d i - 1) ^ 2 ≤ (c * d i) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (mul_nonneg hc_nonneg (hd_pos i).le)]
      exact abs_le.mpr ⟨h1, h2⟩
    simpa only [mul_pow] using hsq
  have hdiag_sq : Matrix.diagonal (fun i ↦ (d i - 1) ^ 2) ≤
      Matrix.diagonal (fun i ↦ c ^ 2 * (d i) ^ 2) := by
    rw [Matrix.le_iff, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    exact fun i ↦ sub_nonneg.mpr (hsq_le i)
  have hconj_U := Matrix.transpose_mul_mul_le_of_le hdiag_sq Uᵀ
  rw [Matrix.transpose_transpose] at hconj_U
  have hC_eq : C = U * Matrix.diagonal d * star U := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
      U, d] using hC_herm.spectral_theorem
  have hCsub_eq : C - 1 = U * Matrix.diagonal (fun i ↦ d i - 1) * star U := by
    have h1eq : (1 : Matrix ι ι ℝ) = U * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * star U := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hU_starU]
    rw [hC_eq, h1eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hquad_U : ∀ g : ι → ℝ,
      U * Matrix.diagonal (fun i ↦ g i ^ 2) * star U =
        (U * Matrix.diagonal g * star U) * (U * Matrix.diagonal g * star U) := fun g ↦ by
    simp only [sq, ← Matrix.diagonal_mul_diagonal]
    calc U * (Matrix.diagonal g * Matrix.diagonal g) * star U
        = U * Matrix.diagonal g * (star U * U) * Matrix.diagonal g * star U := by
          rw [hstarU_U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U * Matrix.diagonal g * star U) * (U * Matrix.diagonal g * star U) := by
          simp only [Matrix.mul_assoc]
  have hlhs_C : U * Matrix.diagonal (fun i ↦ (d i - 1) ^ 2) * Uᵀ = (C - 1) * (C - 1) := by
    rw [hUT, hquad_U, ← hCsub_eq]
  have hrhs_C : U * Matrix.diagonal (fun i ↦ c ^ 2 * (d i) ^ 2) * Uᵀ = c ^ 2 • (C * C) := by
    have hdiag_m : Matrix.diagonal (fun i ↦ c ^ 2 * (d i) ^ 2) =
        c ^ 2 • Matrix.diagonal (fun i ↦ d i ^ 2) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hUT, hdiag_m, Matrix.mul_smul, Matrix.smul_mul, hquad_U, ← hC_eq]
  rw [hlhs_C, hrhs_C] at hconj_U
  have hconj_S := Matrix.transpose_mul_mul_le_of_le hconj_U S
  rw [hS_symm.eq, Matrix.mul_smul, Matrix.smul_mul] at hconj_S
  have hlhs_S : S * ((C - 1) * (C - 1)) * S = (G - J) * J⁻¹ * (G - J) := by
    calc S * ((C - 1) * (C - 1)) * S = (S * R) * (G - J) * (R * R) * (G - J) * (R * S) := by
          rw [← hRsub]; simp only [Matrix.mul_assoc]
      _ = (G - J) * J⁻¹ * (G - J) := by rw [hSR, hRS, ← hJinv, Matrix.one_mul, Matrix.mul_one]
  have hrhs_S : S * (C * C) * S = G * J⁻¹ * G := by
    calc S * (C * C) * S = (S * R) * G * (R * R) * G * (R * S) := by
          dsimp [C]; simp only [Matrix.mul_assoc]
      _ = G * J⁻¹ * G := by rw [hSR, hRS, ← hJinv, Matrix.one_mul, Matrix.mul_one]
  rw [hlhs_S, hrhs_S] at hconj_S
  have hden_nn : 0 ≤ u ⬝ᵥ ((G * J⁻¹ * G) *ᵥ u) := by
    have hpsd : (G * J⁻¹ * G).PosSemidef := by
      simpa only [hG.isHermitian.eq] using hJ.inv.posSemidef.conjTranspose_mul_mul_same G
    simpa using hpsd.dotProduct_mulVec_nonneg u
  have hquad := Matrix.dotProduct_mulVec_le_of_loewner hconj_S u
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hquad
  rw [qnStepMeasure_def]
  refine Real.sqrt_le_iff.mpr ⟨hc_nonneg, ?_⟩
  rcases eq_or_lt_of_le hden_nn with h0 | hpos
  · rw [← h0, div_zero]; positivity
  · exact (div_le_iff₀ hpos).mpr hquad

private lemma newtonDecrement_eq_matrixNorm (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    Optimization.newtonDecrement f x =
      matrixNorm (Optimization.hessianMat f x)⁻¹ (gradient f x).ofLp := by
  rw [Optimization.newtonDecrement_def, Optimization.hessianDualNorm_def, matrixNorm_def]

omit [DecidableEq ι] in
private lemma dotProduct_mul_mul_mulVec {R M : Matrix ι ι ℝ} (hR : R.IsSymm) (u : ι → ℝ) :
    u ⬝ᵥ ((R * M * R) *ᵥ u) = (R *ᵥ u) ⬝ᵥ (M *ᵥ (R *ᵥ u)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hR.eq, ← Matrix.mulVec_mulVec]

private lemma hessianMat_le_smul_prevAvgHessian {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordantNonneg f M) (L : ℝ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    Optimization.hessianMat f (sr1CSIter f M L x₀ k) ≤
      (1 + M * sr1CSPrevRadius f M L x₀ k / 2) • sr1CSPrevAvgHessian f M L x₀ k := by
  cases k with
  | zero => simp
  | succ m =>
    have hc : 0 < 1 + M * sr1CSRadius f M L x₀ m / 2 := by
      have := hf.nonneg; have := sr1CSRadius_nonneg f M L x₀ m; positivity
    have hr := (hf.averageHessianMat_sandwich_right
      (sr1CSIter f M L x₀ m) (sr1CSIter f M L x₀ (m + 1))).1
    rw [sr1CSIter_succ_sub, ← sr1CSRadius, ← sr1CSAvgHessian] at hr
    have hs := smul_le_smul_of_nonneg_left hr hc.le
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at hs
    simpa only [sr1CSPrevRadius_succ, sr1CSPrevAvgHessian_succ] using hs

private lemma prevAvgHessian_le_smul_hessianMat {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordantNonneg f M) (L : ℝ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    sr1CSPrevAvgHessian f M L x₀ k ≤
      (1 + M * sr1CSPrevRadius f M L x₀ k / 2) •
        Optimization.hessianMat f (sr1CSIter f M L x₀ k) := by
  cases k with
  | zero => simp
  | succ m =>
    have hr := (hf.averageHessianMat_sandwich_right
      (sr1CSIter f M L x₀ m) (sr1CSIter f M L x₀ (m + 1))).2
    rw [sr1CSIter_succ_sub, ← sr1CSRadius, ← sr1CSAvgHessian] at hr
    simpa only [sr1CSPrevRadius_succ, sr1CSPrevAvgHessian_succ] using hr

private lemma hessianMat_le_smul_avgHessian {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordantNonneg f M) (L : ℝ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    Optimization.hessianMat f (sr1CSIter f M L x₀ k) ≤
      (1 + M * sr1CSRadius f M L x₀ k / 2) • sr1CSAvgHessian f M L x₀ k := by
  have hc : 0 < 1 + M * sr1CSRadius f M L x₀ k / 2 := by
    have := hf.nonneg; have := sr1CSRadius_nonneg f M L x₀ k; positivity
  have hl := (hf.averageHessianMat_sandwich_left
    (sr1CSIter f M L x₀ k) (sr1CSIter f M L x₀ (k + 1))).1
  rw [sr1CSIter_succ_sub, ← sr1CSRadius, ← sr1CSAvgHessian] at hl
  have hs := smul_le_smul_of_nonneg_left hl hc.le
  rwa [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at hs

private lemma prevAvgHessian_le_factor_smul_avgHessian {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordantNonneg f M) (L : ℝ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    sr1CSPrevAvgHessian f M L x₀ k ≤
      sr1CSFactor f M L x₀ k • sr1CSAvgHessian f M L x₀ k := by
  have hc1 : 0 ≤ 1 + M * sr1CSPrevRadius f M L x₀ k / 2 := by
    have := hf.nonneg; have := sr1CSPrevRadius_nonneg f M L x₀ k; positivity
  have h1 := prevAvgHessian_le_smul_hessianMat hf L x₀ k
  have h2 := smul_le_smul_of_nonneg_left (hessianMat_le_smul_avgHessian hf L x₀ k) hc1
  rw [smul_smul] at h2
  exact h1.trans h2

/-- One-step Newton-decrement bound for `SR1_CS`:
`λ_f(x_{k+1}) ≤ (1 + M r_k / 2) θ(J_k, G_k, u_k) λ_f(x_k)`. -/
theorem newtonDecrement_sr1CS_succ_le [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ}
    (hμ : 0 < μ) (hf : IsStronglySelfConcordantNonneg f M)
    (hH : ∀ x : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
        Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ))
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    Optimization.newtonDecrement f (sr1CSIter f M L x₀ (k + 1)) ≤
      (1 + M * sr1CSRadius f M L x₀ k / 2) *
        qnStepMeasure (sr1CSAvgHessian f M L x₀ k) (sr1CSMat f M L x₀ k)
          (sr1CSDir f M L x₀ k).ofLp *
        Optimization.newtonDecrement f (sr1CSIter f M L x₀ k) := by
  have hstand := standing_hessian_bounds hμ hf.contDiff hH
  have hposH : ∀ x, (Optimization.hessianMat f x).PosDef := hstand.2.2.2.1
  have hJpos : (sr1CSAvgHessian f M L x₀ k).PosDef := hstand.2.2.2.2.2.2 _ _
  have hGpos : (sr1CSMat f M L x₀ k).PosDef := (sr1CS_unconditional_invariant hμ hf hH x₀ k).2.2
  set xk := sr1CSIter f M L x₀ k
  set xk1 := sr1CSIter f M L x₀ (k + 1)
  set uk := (sr1CSDir f M L x₀ k).ofLp
  set Jk := sr1CSAvgHessian f M L x₀ k
  set Gk := sr1CSMat f M L x₀ k
  set gk := (gradient f xk).ofLp
  set gk1 := (gradient f xk1).ofLp
  set c : ℝ := 1 + M * sr1CSRadius f M L x₀ k / 2
  have hc : 0 < c := by
    dsimp only [c]; have := hf.nonneg; have := sr1CSRadius_nonneg f M L x₀ k; positivity
  by_cases hgk : gk = 0
  · have hu0 : sr1CSDir f M L x₀ k = 0 := by
      apply (WithLp.ofLp_eq_zero _).mp
      rw [sr1CSDir_ofLp]
      change -(Gk⁻¹ *ᵥ gk) = 0
      rw [hgk, Matrix.mulVec_zero, neg_zero]
    have hxk1 : xk1 = xk := by
      dsimp only [xk1, xk]; rw [sr1CSIter_succ, hu0, add_zero]
    have hdec0 : Optimization.newtonDecrement f xk1 = 0 := by
      rw [newtonDecrement_eq_matrixNorm, hxk1]
      change matrixNorm (Optimization.hessianMat f xk)⁻¹ gk = 0
      rw [hgk, matrixNorm_zero]
    rw [hdec0]
    exact mul_nonneg (mul_nonneg hc.le (qnStepMeasure_nonneg _ _ _))
      (Optimization.newtonDecrement_nonneg _ _)
  · have hG_symm : Gk.IsSymm := Matrix.isHermitian_iff_isSymm.mp hGpos.isHermitian
    have hJ_symm : Jk.IsSymm := Matrix.isHermitian_iff_isSymm.mp hJpos.isHermitian
    have hden : uk ⬝ᵥ ((Gk * Jk⁻¹ * Gk) *ᵥ uk) = matrixNorm Jk⁻¹ gk ^ 2 := by
      rw [dotProduct_mul_mul_mulVec hG_symm uk, sr1CSMat_mulVec_dir hμ hf hH x₀ k,
        Matrix.mulVec_neg, neg_dotProduct_neg, sq_matrixNorm hJpos.inv.posSemidef]
    have hnum : uk ⬝ᵥ (((Gk - Jk) * Jk⁻¹ * (Gk - Jk)) *ᵥ uk) = matrixNorm Jk⁻¹ gk1 ^ 2 := by
      have hsub : (Gk - Jk) *ᵥ uk = -gk1 := by
        dsimp only [gk1, xk1]
        rw [gradient_sr1CSIter_succ_ofLp hμ hf hH x₀ k, neg_neg]
      rw [dotProduct_mul_mul_mulVec (hG_symm.sub hJ_symm) uk, hsub,
        Matrix.mulVec_neg, neg_dotProduct_neg, sq_matrixNorm hJpos.inv.posSemidef]
    have hngk_pos : 0 < matrixNorm Jk⁻¹ gk := (matrixNorm_pos_iff hJpos.inv gk).mpr hgk
    have hθ_eq : matrixNorm Jk⁻¹ gk1 = qnStepMeasure Jk Gk uk * matrixNorm Jk⁻¹ gk := by
      rw [qnStepMeasure_def, hnum, hden, Real.sqrt_div (sq_nonneg _),
        Real.sqrt_sq (matrixNorm_nonneg _ _), Real.sqrt_sq (matrixNorm_nonneg _ _),
        div_mul_cancel₀ _ hngk_pos.ne']
    have hJk_le : Jk ≤ c • Optimization.hessianMat f xk1 := by
      have hr := (hf.averageHessianMat_sandwich_right xk xk1).2
      dsimp only [xk, xk1] at hr
      rwa [sr1CSIter_succ_sub, ← sr1CSRadius, ← sr1CSAvgHessian] at hr
    have hHk_le : Optimization.hessianMat f xk ≤ c • Jk := hessianMat_le_smul_avgHessian hf L x₀ k
    have hb1 : Optimization.newtonDecrement f xk1 ≤ Real.sqrt c * matrixNorm Jk⁻¹ gk1 := by
      rw [newtonDecrement_eq_matrixNorm]
      exact matrixNorm_inv_le_of_le_smul hJpos hc hJk_le gk1
    have hb2 : matrixNorm Jk⁻¹ gk ≤ Real.sqrt c * Optimization.newtonDecrement f xk := by
      rw [newtonDecrement_eq_matrixNorm]
      exact matrixNorm_inv_le_of_le_smul (hposH xk) hc hHk_le gk
    calc Optimization.newtonDecrement f xk1
        ≤ Real.sqrt c * (qnStepMeasure Jk Gk uk * matrixNorm Jk⁻¹ gk) := by rwa [← hθ_eq]
      _ ≤ Real.sqrt c * (qnStepMeasure Jk Gk uk *
            (Real.sqrt c * Optimization.newtonDecrement f xk)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hb2 (qnStepMeasure_nonneg _ _ _)) (Real.sqrt_nonneg c)
      _ = (Real.sqrt c * Real.sqrt c) * qnStepMeasure Jk Gk uk *
            Optimization.newtonDecrement f xk := by ring
      _ = c * qnStepMeasure Jk Gk uk * Optimization.newtonDecrement f xk := by
          rw [Real.mul_self_sqrt hc.le]

/-- Local step-length upper bound for `SR1_CS`:
`r_k ≤ (1 + M r_{k-1} / 2) λ_f(x_k)`. -/
theorem sr1CSRadius_le [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ}
    (hμ : 0 < μ) (hf : IsStronglySelfConcordantNonneg f M)
    (hH : ∀ x : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
        Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ))
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    sr1CSRadius f M L x₀ k ≤
      (1 + M * sr1CSPrevRadius f M L x₀ k / 2) *
        Optimization.newtonDecrement f (sr1CSIter f M L x₀ k) := by
  have hstand := standing_hessian_bounds hμ hf.contDiff hH
  set xk := sr1CSIter f M L x₀ k
  set Hk := Optimization.hessianMat f xk
  set Gk := sr1CSMat f M L x₀ k
  set gk := (gradient f xk).ofLp
  set c : ℝ := 1 + M * sr1CSPrevRadius f M L x₀ k / 2
  have hc : 0 < c := by
    dsimp only [c]; have := hf.nonneg; have := sr1CSPrevRadius_nonneg f M L x₀ k; positivity
  have hHk : Hk.PosDef := hstand.2.2.2.1 xk
  have hinv_inv : Hk⁻¹⁻¹ = Hk :=
    Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul Hk ((Matrix.isUnit_iff_isUnit_det Hk).mp
      hHk.isUnit))
  obtain ⟨hJk_le_Gk, -, hGk⟩ := sr1CS_unconditional_invariant hμ hf hH x₀ k
  have hHk_le_cGk : Hk ≤ c • Gk :=
    (hessianMat_le_smul_prevAvgHessian hf L x₀ k).trans
      (smul_le_smul_of_nonneg_left hJk_le_Gk hc.le)
  have hGinv_le : Gk⁻¹ ≤ c • Hk⁻¹ := (inv_le_smul_inv_of_le_smul hHk hc hHk_le_cGk).2
  have hGinv_nn : (0 : ℝ) • Hk⁻¹ ≤ Gk⁻¹ := by
    rw [zero_smul]; exact Matrix.nonneg_iff_posSemidef.mpr hGk.inv.posSemidef
  have hGinv_symm : Gk⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hGk.inv.isHermitian
  have hsand := hHk.inv.mul_inv_mul_le hGinv_symm hGinv_nn hGinv_le
  have hmax : max |(0 : ℝ)| |c| = c := by rw [abs_zero, abs_of_pos hc, max_eq_right hc.le]
  rw [hinv_inv, hmax] at hsand
  have hquad := Matrix.dotProduct_mulVec_le_of_loewner hsand gk
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_mul_mul_mulVec hGinv_symm gk] at hquad
  have hrad_eq : sr1CSRadius f M L x₀ k =
      Real.sqrt ((Gk⁻¹ *ᵥ gk) ⬝ᵥ (Hk *ᵥ (Gk⁻¹ *ᵥ gk))) := by
    rw [sr1CSRadius, Optimization.hessianLocalNorm_def, sr1CSDir_ofLp,
      Matrix.mulVec_neg, neg_dotProduct_neg]
  rw [hrad_eq, newtonDecrement_eq_matrixNorm, matrixNorm_def]
  calc Real.sqrt ((Gk⁻¹ *ᵥ gk) ⬝ᵥ (Hk *ᵥ (Gk⁻¹ *ᵥ gk)))
      ≤ Real.sqrt (c ^ 2 * (gk ⬝ᵥ (Hk⁻¹ *ᵥ gk))) := Real.sqrt_le_sqrt hquad
    _ = c * Real.sqrt (gk ⬝ᵥ (Hk⁻¹ *ᵥ gk)) := by
        rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

/-- Null-space update stability of `SR1_CS`: if
`u_kᵀ (a_k • G_k - J_k) u_k = 0`, then `(a_k • G_k - J_k) *ᵥ u_k = 0` and
`G_{k+1} = a_k • G_k`. -/
theorem sr1CS_step_stable_of_dotProduct_eq_zero [Nonempty ι]
    {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ}
    (hμ : 0 < μ) (hf : IsStronglySelfConcordantNonneg f M)
    (hH : ∀ x : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
        Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ))
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ)
    (hdot : (sr1CSDir f M L x₀ k).ofLp ⬝ᵥ
      ((sr1CSCorrMat f M L x₀ k - sr1CSAvgHessian f M L x₀ k) *ᵥ
        (sr1CSDir f M L x₀ k).ofLp) = 0) :
    (sr1CSCorrMat f M L x₀ k - sr1CSAvgHessian f M L x₀ k) *ᵥ
      (sr1CSDir f M L x₀ k).ofLp = 0 ∧
      sr1CSMat f M L x₀ (k + 1) = sr1CSCorrMat f M L x₀ k := by
  have hle := (sr1CS_unconditional_invariant hμ hf hH x₀ k).2.1
  rw [sr1CSMat_succ]
  exact sr1Update_eq_of_dotProduct_eq_zero hle hdot

end MeasureAndLemmas

/-! ### 5. Local Stability and Linear Contraction (Theorem 4 and Corollary 5) -/

section LocalStability

private lemma log_three_div_two_le_five_div_twelve : Real.log (3 / 2) ≤ 5 / 12 := by
  have h1 : (101 / 96 : ℝ) ≤ Real.exp (5 / 96) := by
    linarith [Real.add_one_le_exp (5 / 96 : ℝ)]
  have h8 : (101 / 96 : ℝ) ^ 8 ≤ Real.exp (5 / 12) := by
    calc (101 / 96 : ℝ) ^ 8 ≤ Real.exp (5 / 96) ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
      _ = Real.exp ((8 : ℕ) * (5 / 96 : ℝ)) := (Real.exp_nat_mul _ 8).symm
      _ = Real.exp (5 / 12) := by norm_num
  have h32 : (3 / 2 : ℝ) ≤ Real.exp (5 / 12) := le_trans (by norm_num) h8
  simpa only [Real.log_exp] using Real.log_le_log (by norm_num) h32

private lemma log_three_div_two_le_half : Real.log (3 / 2) ≤ 1 / 2 := by
  linarith [log_three_div_two_le_five_div_twelve]

private lemma sum_pow_one_sub_inv_two_mul_le {κ : ℝ} (hκ : 1 ≤ κ) (m : ℕ) :
    ∑ i ∈ Finset.range m, (1 - 1 / (2 * κ)) ^ i ≤ 2 * κ := by
  set q : ℝ := 1 - 1 / (2 * κ)
  have hq_nn : 0 ≤ q := by
    have : 1 / (2 * κ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith); linarith
  have hident : ∀ n : ℕ, (1 - q) * ∑ i ∈ Finset.range n, q ^ i = 1 - q ^ n := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have h1q : 1 - q = 1 / (2 * κ) := by dsimp only [q]; ring
  have hprod : (1 / (2 * κ)) * ∑ i ∈ Finset.range m, q ^ i ≤ 1 := by
    linarith [hident m, h1q, pow_nonneg hq_nn m]
  have h2κ : 0 < 2 * κ := by linarith
  have hm := mul_le_mul_of_nonneg_left hprod h2κ.le
  rwa [← mul_assoc, mul_one_div_cancel h2κ.ne', one_mul, mul_one] at hm

private lemma one_add_half_mul_le_exp {M a b : ℝ} (ha : 0 ≤ 1 + M * a / 2)
    (hb : 0 ≤ 1 + M * b / 2) :
    (1 + M * a / 2) * (1 + M * b / 2) ≤ Real.exp (M * (a + b) / 2) ∧
      ((1 + M * a / 2) * (1 + M * b / 2)) ^ 2 ≤ Real.exp (M * (a + b)) := by
  have hm : (1 + M * a / 2) * (1 + M * b / 2) ≤ Real.exp (M * (a + b) / 2) := by
    have h1 : 1 + M * a / 2 ≤ Real.exp (M * a / 2) := by linarith [Real.add_one_le_exp (M * a / 2)]
    have h2 : 1 + M * b / 2 ≤ Real.exp (M * b / 2) := by linarith [Real.add_one_le_exp (M * b / 2)]
    have hmul := mul_le_mul h1 h2 hb (Real.exp_pos _).le
    rwa [← Real.exp_add, show M * a / 2 + M * b / 2 = M * (a + b) / 2 by ring] at hmul
  refine ⟨hm, (pow_le_pow_left₀ (mul_nonneg ha hb) hm 2).trans_eq ?_⟩
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private lemma local_stability_scalar_step {κ u rp rc xi : ℝ}
    (hκ : 1 ≤ κ) (hu_nn : 0 ≤ u) (hu : u ≤ Real.log (3 / 2) / (4 * κ))
    (hrp_nn : 0 ≤ rp) (hrp : rp ≤ u) (hrc_nn : 0 ≤ rc) (hrc : rc ≤ u)
    (hxi_lo : 1 ≤ xi) (hxi_hi : xi ≤ 3 / 2) :
    let a := (1 + rp / 2) * (1 + rc / 2)
    let α := a - 1
    let β := 1 - 1 / (κ * xi * a)
    0 ≤ α ∧ 0 ≤ β ∧ Real.exp rc * max α β ≤ 1 - 1 / (2 * κ) := by
  intro a α β
  have hκ_pos : 0 < κ := lt_of_lt_of_le one_pos hκ
  have hu_8κ : u ≤ 1 / (8 * κ) := by
    have h1 := div_le_div_of_nonneg_right log_three_div_two_le_half (by positivity : 0 ≤ 4 * κ)
    have h2 : (1 / 2 : ℝ) / (4 * κ) = 1 / (8 * κ) := by ring
    linarith
  have hu_8 : u ≤ 1 / 8 := hu_8κ.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have ha_ge : 1 ≤ a := by dsimp only [a]; nlinarith
  have hα_nn : 0 ≤ α := sub_nonneg.mpr ha_ge
  have hprod_ge : 1 ≤ κ * xi * a :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hκ hxi_lo) ha_ge
  have hβ_nn : 0 ≤ β := by
    dsimp only [β]; linarith [div_le_one (by positivity : 0 < κ * xi * a) |>.mpr hprod_ge]
  have hexp_u : Real.exp u ≤ 1 + (8 / 7 : ℝ) * u := by
    have hstep := exp_sub_one_le_div_one_sub (by linarith : u < 1)
    have hdiv : u / (1 - u) ≤ (8 / 7 : ℝ) * u := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hexp_u_7κ : Real.exp u ≤ 1 + 1 / (7 * κ) := by
    nlinarith [show (8 / 7 : ℝ) * (1 / (8 * κ)) = 1 / (7 * κ) by ring]
  have hexp_u_87 : Real.exp u ≤ 8 / 7 := by
    have : 1 / (7 * κ) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hexp_rc : Real.exp rc ≤ Real.exp u := Real.exp_le_exp.mpr hrc
  have hb1 : Real.exp rc * α ≤ 1 - 1 / (2 * κ) := by
    have hα_u : α ≤ (33 / 32 : ℝ) * u := by
      have hα_eq : α = rp / 2 + rc / 2 + (rp / 2) * (rc / 2) := by dsimp only [α, a]; ring
      have hmul_le : (rp / 2) * (rc / 2) ≤ (u / 2) * (u / 2) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have hu_sq : u ^ 2 ≤ (1 / 8 : ℝ) * u := by nlinarith
      nlinarith
    have hm1 : Real.exp rc * α ≤ (33 / 28 : ℝ) * u := by
      nlinarith [hexp_rc.trans hexp_u_87, show (8 / 7 : ℝ) * ((33 / 32 : ℝ) * u) =
        (33 / 28 : ℝ) * u by ring]
    have hm2 : (33 / 28 : ℝ) * u ≤ 33 / (224 * κ) := by
      nlinarith [show (33 / 28 : ℝ) * (1 / (8 * κ)) = 33 / (224 * κ) by ring]
    have hm3 : 33 / (224 * κ) ≤ 1 - 1 / (2 * κ) := by
      rw [div_le_iff₀ (by positivity)]
      have hsub : (1 - 1 / (2 * κ)) * (224 * κ) = 224 * κ - 112 := by field_simp [hκ_pos.ne']; ring
      linarith
    exact (hm1.trans hm2).trans hm3
  have hb2 : Real.exp rc * β ≤ 1 - 1 / (2 * κ) := by
    have ha_exp : a ≤ Real.exp u := by
      have ha1 := (one_add_half_mul_le_exp (M := 1) (a := rp) (b :=
        rc) (by linarith) (by linarith)).1
      simp only [one_mul] at ha1
      exact ha1.trans (Real.exp_le_exp.mpr (by linarith))
    have hden_le : κ * xi * a ≤ (3 / 2 : ℝ) * κ * Real.exp u :=
      mul_le_mul (by nlinarith) ha_exp (by positivity) (by positivity)
    have hβ_le : β ≤ 1 - 2 / (3 * κ * Real.exp u) := by
      dsimp only [β]
      have hdiv := one_div_le_one_div_of_le (by positivity : 0 < κ * xi * a) hden_le
      have hrew : 1 / ((3 / 2 : ℝ) * κ * Real.exp u) = 2 / (3 * κ * Real.exp u) := by ring
      linarith
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have hm1 := mul_le_mul_of_nonneg_right hexp_rc hβ_nn
    have hm2 := mul_le_mul_of_nonneg_left hβ_le hexp_pos.le
    have heq : Real.exp u * (1 - 2 / (3 * κ * Real.exp u)) = Real.exp u - 2 / (3 * κ) := by
      field_simp [hκ_pos.ne', hexp_pos.ne']
    have h11 : 1 / (2 * κ) ≤ 11 / (21 * κ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hring : 1 + 1 / (7 * κ) - 2 / (3 * κ) = 1 - 11 / (21 * κ) := by ring
    linarith
  refine ⟨hα_nn, hβ_nn, ?_⟩
  rcases max_choice α β with hmax | hmax <;> rwa [hmax]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cumulative exponential scaling factor
`ξ_k = exp(M ∑_{i < k} (r_{i-1} + r_i))` along `SR1_CS` iterates. -/
noncomputable def sr1CSXi (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : ℝ :=
  Real.exp (M * ∑ i ∈ Finset.range k, (sr1CSPrevRadius f M L x₀ i + sr1CSRadius f M L x₀ i))

theorem sr1CSXi_def (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    sr1CSXi f M L x₀ k =
      Real.exp
        (M * ∑ i ∈ Finset.range k, (sr1CSPrevRadius f M L x₀ i + sr1CSRadius f M L x₀ i)) :=
  rfl

@[simp, grind =]
theorem sr1CSXi_zero (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    sr1CSXi f M L x₀ 0 = 1 := by
  simp [sr1CSXi_def]

theorem sr1CSXi_succ (f : EuclideanSpace ℝ ι → ℝ) (M L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    sr1CSXi f M L x₀ (k + 1) =
      sr1CSXi f M L x₀ k *
        Real.exp (M * (sr1CSPrevRadius f M L x₀ k + sr1CSRadius f M L x₀ k)) := by
  rw [sr1CSXi_def, sr1CSXi_def, Finset.sum_range_succ, mul_add, Real.exp_add]

theorem one_le_sr1CSXi {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    1 ≤ sr1CSXi f M L x₀ k := by
  rw [sr1CSXi_def]
  refine Real.one_le_exp (mul_nonneg hM (Finset.sum_nonneg fun i _ ↦ add_nonneg ?_ ?_))
  · exact sr1CSPrevRadius_nonneg f M L x₀ i
  · exact sr1CSRadius_nonneg f M L x₀ i

/-- Local stability and linear contraction of `SR1_CS` under
`M λ_f(x₀) ≤ ln(3 / 2) / (4 κ)`: for every `k ≥ 0`,
`J_{k-1} ≤ G_k ≤ (ξ_k κ) • J_{k-1}`,
`exp(M r_{k-1} / 2) λ_f(x_k) ≤ (1 - 1 / (2 κ))^k λ_f(x₀)`,
`r_k ≤ (1 - 1 / (2 κ))^k λ_f(x₀)`, and `ξ_k ≤ 3 / 2`. -/
theorem sr1CS_local_stability [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ}
    (hμ : 0 < μ) (hf : IsStronglySelfConcordantNonneg f M)
    (hH : ∀ x : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
        Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ))
    {x₀ : EuclideanSpace ℝ ι}
    (hloc : M * Optimization.newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * conditionNumber μ L))
    (k : ℕ) :
    sr1CSPrevAvgHessian f M L x₀ k ≤ sr1CSMat f M L x₀ k ∧
      sr1CSMat f M L x₀ k ≤
        (sr1CSXi f M L x₀ k * conditionNumber μ L) • sr1CSPrevAvgHessian f M L x₀ k ∧
      Real.exp (M * sr1CSPrevRadius f M L x₀ k / 2) *
          Optimization.newtonDecrement f (sr1CSIter f M L x₀ k) ≤
        (1 - 1 / (2 * conditionNumber μ L)) ^ k * Optimization.newtonDecrement f x₀ ∧
      sr1CSRadius f M L x₀ k ≤
        (1 - 1 / (2 * conditionNumber μ L)) ^ k * Optimization.newtonDecrement f x₀ ∧
      sr1CSXi f M L x₀ k ≤ 3 / 2 := by
  have hstand := standing_hessian_bounds hμ hf.contDiff hH
  have hκ : 1 ≤ conditionNumber μ L := hstand.2.2.1
  have hJpos : ∀ x y, (Optimization.averageHessianMat f x y).PosDef := hstand.2.2.2.2.2.2
  set κ : ℝ := conditionNumber μ L
  set q : ℝ := 1 - 1 / (2 * κ)
  set lam0 : ℝ := Optimization.newtonDecrement f x₀
  have hM : 0 ≤ M := hf.nonneg
  have hlam0_nn : 0 ≤ lam0 := Optimization.newtonDecrement_nonneg f x₀
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have : 1 / (2 * κ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
    linarith
  have hq_le_one : q ≤ 1 := sub_le_self 1 (by positivity)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨(sr1CS_unconditional_invariant hμ hf hH x₀ 0).1, ?_, ?_, ?_, ?_⟩
      · simp only [sr1CSMat_zero, sr1CSXi_zero, one_mul, sr1CSPrevAvgHessian_zero]
        have hs := smul_le_smul_of_nonneg_left (hH x₀).1 (by linarith : 0 ≤ κ)
        dsimp only [κ] at hs
        rwa [smul_smul, conditionNumber_def, div_mul_cancel₀ L hμ.ne'] at hs
      · simp [lam0]
      · simpa using sr1CSRadius_le hμ hf hH x₀ 0
      · norm_num [sr1CSXi_zero]
    | succ m =>
      obtain ⟨-, hGm_hi, hlam_m, hrm, hxi_m⟩ := ih m (Nat.lt_succ_self m)
      have hprev_sum_le : ∑ i ∈ Finset.range (m + 1),
          (sr1CSPrevRadius f M L x₀ i + sr1CSRadius f M L x₀ i) ≤
            2 * ∑ i ∈ Finset.range (m + 1), sr1CSRadius f M L x₀ i := by
        have hsplit : ∑ i ∈ Finset.range (m + 1), sr1CSPrevRadius f M L x₀ i ≤
            ∑ i ∈ Finset.range (m + 1), sr1CSRadius f M L x₀ i := by
          rw [Finset.sum_range_succ', sr1CSPrevRadius_zero, add_zero]
          simp only [sr1CSPrevRadius_succ]
          rw [Finset.sum_range_succ]
          linarith [sr1CSRadius_nonneg f M L x₀ m]
        rw [Finset.sum_add_distrib]
        linarith
      have hrad_sum_le : ∑ i ∈ Finset.range (m + 1), sr1CSRadius f M L x₀ i ≤ 2 * κ * lam0 := by
        have hterm : ∀ i ∈ Finset.range (m + 1), sr1CSRadius f M L x₀ i ≤ q ^ i * lam0 :=
          fun i hi ↦ (ih i (Finset.mem_range.mp hi)).2.2.2.1
        calc ∑ i ∈ Finset.range (m + 1), sr1CSRadius f M L x₀ i
            ≤ ∑ i ∈ Finset.range (m + 1), q ^ i * lam0 := Finset.sum_le_sum hterm
          _ = (∑ i ∈ Finset.range (m + 1), q ^ i) * lam0 := (Finset.sum_mul _ _ _).symm
          _ ≤ (2 * κ) * lam0 :=
              mul_le_mul_of_nonneg_right (sum_pow_one_sub_inv_two_mul_le hκ (m + 1)) hlam0_nn
      have hxi_succ : sr1CSXi f M L x₀ (m + 1) ≤ 3 / 2 := by
        rw [sr1CSXi_def]
        have hsum_le : ∑ i ∈ Finset.range (m + 1),
            (sr1CSPrevRadius f M L x₀ i + sr1CSRadius f M L x₀ i) ≤ 2 * (2 * κ * lam0) := by
          linarith
        have h1 := mul_le_mul_of_nonneg_left hsum_le hM
        have h2 : M * (2 * (2 * κ * lam0)) = (4 * κ) * (M * lam0) := by ring
        have h3 : (4 * κ) * (M * lam0) ≤ Real.log (3 / 2) := by
          have hm := mul_le_mul_of_nonneg_left hloc (by positivity : 0 ≤ 4 * κ)
          rwa [mul_div_cancel₀ _ (by positivity : (4 * κ) ≠ 0)] at hm
        exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (by norm_num))
      set Jm := sr1CSAvgHessian f M L x₀ m; set Gm := sr1CSMat f M L x₀ m
      set am := sr1CSFactor f M L x₀ m; set xim := sr1CSXi f M L x₀ m
      have hJm_pos : Jm.PosDef := hJpos _ _
      obtain ⟨-, hJm_le_corr, hGm_pos⟩ := sr1CS_unconditional_invariant hμ hf hH x₀ m
      have ham_pos : 0 < am := sr1CSFactor_pos hM L x₀ m
      have hxim_ge : 1 ≤ xim := one_le_sr1CSXi hM L x₀ m
      have hGm_le_Jm : Gm ≤ (κ * xim * am) • Jm := by
        have hs := smul_le_smul_of_nonneg_left (prevAvgHessian_le_factor_smul_avgHessian hf L x₀ m)
          (mul_nonneg (by linarith : 0 ≤ xim) (by linarith : 0 ≤ κ))
        have htr := hGm_hi.trans hs
        rwa [smul_smul, mul_comm xim κ] at htr
      have hGm1_hi : sr1CSMat f M L x₀ (m + 1) ≤
          (sr1CSXi f M L x₀ (m + 1) * κ) • sr1CSPrevAvgHessian f M L x₀ (m + 1) := by
        rw [sr1CSPrevAvgHessian_succ, sr1CSMat_succ]
        have hle_corr : sr1Update Jm (sr1CSCorrMat f M L x₀ m) (sr1CSDir f M L x₀ m).ofLp ≤
            sr1CSCorrMat f M L x₀ m := sr1Update_le hJm_le_corr _
        have hcorr_le : sr1CSCorrMat f M L x₀ m ≤ (xim * am ^ 2 * κ) • Jm := by
          have hs := smul_le_smul_of_nonneg_left hGm_le_Jm ham_pos.le
          rw [smul_smul] at hs
          exact hs.trans_eq (by congr 1; dsimp only [am]; ring)
        have ha_sq : am ^ 2 ≤ Real.exp (M * (sr1CSPrevRadius f M L x₀ m +
            sr1CSRadius f M L x₀ m)) := by
          refine (one_add_half_mul_le_exp ?_ ?_).2
          · have := sr1CSPrevRadius_nonneg f M L x₀ m; positivity
          · have := sr1CSRadius_nonneg f M L x₀ m; positivity
        have hsc_le : xim * am ^ 2 * κ ≤ sr1CSXi f M L x₀ (m + 1) * κ := by
          rw [sr1CSXi_succ]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ha_sq (by linarith)) (by linarith)
        have hJm_smul : (xim * am ^ 2 * κ) • Jm ≤ (sr1CSXi f M L x₀ (m + 1) * κ) • Jm := by
          rw [Matrix.le_iff, ← sub_smul]
          exact hJm_pos.posSemidef.smul (sub_nonneg.mpr hsc_le)
        exact (hle_corr.trans hcorr_le).trans hJm_smul
      set αm : ℝ := am - 1; set βm : ℝ := 1 - 1 / (κ * xim * am)
      have hlo_θ : (-αm) • Gm ≤ Gm - Jm := by
        rw [Matrix.le_iff]; have hc := hJm_le_corr; rw [Matrix.le_iff] at hc
        convert hc using 1; dsimp only [sr1CSCorrMat, αm, am, Gm, Jm]
        rw [neg_smul, sub_smul, one_smul]; abel
      have hhi_θ : Gm - Jm ≤ βm • Gm := by
        have hpos_prod : 0 < κ * xim * am := by positivity
        have hinv_le := smul_le_smul_of_nonneg_left hGm_le_Jm (one_div_nonneg.mpr hpos_prod.le)
        rw [smul_smul, one_div_mul_cancel hpos_prod.ne', one_smul] at hinv_le
        rw [Matrix.le_iff] at hinv_le ⊢
        convert hinv_le using 1; dsimp only [βm]; rw [sub_smul, one_smul]; abel
      have hMr_prev : M * sr1CSPrevRadius f M L x₀ m ≤ M * lam0 := by
        cases m with
        | zero => simp [mul_nonneg hM hlam0_nn]
        | succ j =>
          rw [sr1CSPrevRadius_succ]
          have hrj := (ih j (by omega)).2.2.2.1
          have hqj : q ^ j ≤ 1 := pow_le_one₀ hq_nn hq_le_one
          exact mul_le_mul_of_nonneg_left (hrj.trans (by nlinarith)) hM
      have hMr_curr : M * sr1CSRadius f M L x₀ m ≤ M * lam0 := by
        have hqm : q ^ m ≤ 1 := pow_le_one₀ hq_nn hq_le_one
        exact mul_le_mul_of_nonneg_left (hrm.trans (by nlinarith)) hM
      obtain ⟨hα_nn, hβ_nn, hsc_step⟩ := local_stability_scalar_step hκ (mul_nonneg hM hlam0_nn)
        hloc (mul_nonneg hM (sr1CSPrevRadius_nonneg f M L x₀ m)) hMr_prev
        (mul_nonneg hM (sr1CSRadius_nonneg f M L x₀ m)) hMr_curr hxim_ge hxi_m
      have hθ_le : qnStepMeasure Jm Gm (sr1CSDir f M L x₀ m).ofLp ≤ max αm βm := by
        have hs := qnStepMeasure_le_of_sandwich hJm_pos hGm_pos hlo_θ hhi_θ
          (sr1CSDir f M L x₀ m).ofLp
        change 0 ≤ αm at hα_nn; change 0 ≤ βm at hβ_nn
        rwa [abs_of_nonneg hα_nn, abs_of_nonneg hβ_nn] at hs
      have hdec_step := newtonDecrement_sr1CS_succ_le hμ hf hH x₀ m
      set lamm := Optimization.newtonDecrement f (sr1CSIter f M L x₀ m)
      set lamm1 := Optimization.newtonDecrement f (sr1CSIter f M L x₀ (m + 1))
      have hlamm_nn : 0 ≤ lamm := Optimization.newtonDecrement_nonneg _ _
      have hlamm1_nn : 0 ≤ lamm1 := Optimization.newtonDecrement_nonneg _ _
      have h1_exp : 1 + M * sr1CSRadius f M L x₀ m / 2 ≤
          Real.exp (M * sr1CSRadius f M L x₀ m / 2) := by
        linarith [Real.add_one_le_exp (M * sr1CSRadius f M L x₀ m / 2)]
      have hlam_m_raw : lamm ≤ q ^ m * lam0 := by
        have h1 : 1 ≤ Real.exp (M * sr1CSPrevRadius f M L x₀ m / 2) :=
          Real.one_le_exp (by have := sr1CSPrevRadius_nonneg f M L x₀ m; positivity)
        nlinarith
      have hlam_succ : Real.exp (M * sr1CSPrevRadius f M L x₀ (m + 1) / 2) * lamm1 ≤
          q ^ (m + 1) * lam0 := by
        rw [sr1CSPrevRadius_succ]
        have hm1 := mul_le_mul h1_exp hθ_le (qnStepMeasure_nonneg _ _ _) (Real.exp_pos _).le
        have hstep1 : lamm1 ≤ Real.exp (M * sr1CSRadius f M L x₀ m / 2) * max αm βm * lamm :=
          hdec_step.trans (mul_le_mul_of_nonneg_right hm1 hlamm_nn)
        have hstep2 : Real.exp (M * sr1CSRadius f M L x₀ m / 2) * lamm1 ≤
            (Real.exp (M * sr1CSRadius f M L x₀ m) * max αm βm) * lamm := by
          have hm := mul_le_mul_of_nonneg_left hstep1
            (Real.exp_pos (M * sr1CSRadius f M L x₀ m / 2)).le
          have hexp2 : Real.exp (M * sr1CSRadius f M L x₀ m / 2) *
              Real.exp (M * sr1CSRadius f M L x₀ m / 2) =
                Real.exp (M * sr1CSRadius f M L x₀ m) := by
            rw [← Real.exp_add]; congr 1; ring
          have hassoc : Real.exp (M * sr1CSRadius f M L x₀ m / 2) *
              (Real.exp (M * sr1CSRadius f M L x₀ m / 2) * max αm βm * lamm) =
              (Real.exp (M * sr1CSRadius f M L x₀ m) * max αm βm) * lamm := by
            rw [← hexp2]; ring
          rwa [hassoc] at hm
        calc Real.exp (M * sr1CSRadius f M L x₀ m / 2) * lamm1
            ≤ (Real.exp (M * sr1CSRadius f M L x₀ m) * max αm βm) * lamm := hstep2
          _ ≤ q * lamm := mul_le_mul_of_nonneg_right hsc_step hlamm_nn
          _ ≤ q * (q ^ m * lam0) := mul_le_mul_of_nonneg_left hlam_m_raw hq_nn
          _ = q ^ (m + 1) * lam0 := by rw [pow_succ']; ring
      have hr_succ : sr1CSRadius f M L x₀ (m + 1) ≤ q ^ (m + 1) * lam0 := by
        have hr1 := sr1CSRadius_le hμ hf hH x₀ (m + 1)
        have hexp1 : 1 + M * sr1CSPrevRadius f M L x₀ (m + 1) / 2 ≤
            Real.exp (M * sr1CSPrevRadius f M L x₀ (m + 1) / 2) := by
          linarith [Real.add_one_le_exp (M * sr1CSPrevRadius f M L x₀ (m + 1) / 2)]
        exact (hr1.trans (mul_le_mul_of_nonneg_right hexp1 hlamm1_nn)).trans hlam_succ
      exact ⟨(sr1CS_unconditional_invariant hμ hf hH x₀ (m + 1)).1,
        hGm1_hi, hlam_succ, hr_succ, hxi_succ⟩

/-- Corrected-matrix lower bound and Hessian upper bound along `SR1_CS` iterates under
`M λ_f(x₀) ≤ ln(3 / 2) / (4 κ)`:
`J_k ≤ a_k • G_k` and `G_k ≤ (3 κ) • ∇²f(x_k)`. -/
theorem sr1CS_corr_and_hessian_bounds [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ}
    (hμ : 0 < μ) (hf : IsStronglySelfConcordantNonneg f M)
    (hH : ∀ x : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
        Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ))
    {x₀ : EuclideanSpace ℝ ι}
    (hloc : M * Optimization.newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * conditionNumber μ L))
    (k : ℕ) :
    sr1CSAvgHessian f M L x₀ k ≤ sr1CSCorrMat f M L x₀ k ∧
      sr1CSMat f M L x₀ k ≤
        (3 * conditionNumber μ L) • Optimization.hessianMat f (sr1CSIter f M L x₀ k) := by
  have hstand := standing_hessian_bounds hμ hf.contDiff hH
  have hκ : 1 ≤ conditionNumber μ L := hstand.2.2.1
  have hposH : (Optimization.hessianMat f (sr1CSIter f M L x₀ k)).PosDef := hstand.2.2.2.1 _
  obtain ⟨-, hGk_hi, -, -, hxi_k⟩ := sr1CS_local_stability hμ hf hH hloc k
  refine ⟨(sr1CS_unconditional_invariant hμ hf hH x₀ k).2.1, ?_⟩
  have hprev_le_two : 1 + M * sr1CSPrevRadius f M L x₀ k / 2 ≤ 2 := by
    cases k with
    | zero => norm_num
    | succ m =>
      rw [sr1CSPrevRadius_succ]
      have hrm := (sr1CS_local_stability hμ hf hH hloc m).2.2.2.1
      have hq_nn : 0 ≤ 1 - 1 / (2 * conditionNumber μ L) := by
        have : 1 / (2 * conditionNumber μ L) ≤ 1 / 2 :=
          one_div_le_one_div_of_le two_pos (by linarith)
        linarith
      have hq_le : (1 - 1 / (2 * conditionNumber μ L)) ^ m ≤ 1 :=
        pow_le_one₀ hq_nn (sub_le_self 1 (by positivity))
      have hMrm : M * sr1CSRadius f M L x₀ m ≤ M * Optimization.newtonDecrement f x₀ :=
        mul_le_mul_of_nonneg_left
          (hrm.trans (by nlinarith [Optimization.newtonDecrement_nonneg f x₀])) hf.nonneg
      have h1 := div_le_div_of_nonneg_right log_three_div_two_le_half
        (by positivity : 0 ≤ 4 * conditionNumber μ L)
      have h2 : (1 / 2 : ℝ) / (4 * conditionNumber μ L) = 1 / (8 * conditionNumber μ L) := by ring
      have h3 : 1 / (8 * conditionNumber μ L) ≤ 1 / 8 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
  have hxi_nn : 0 ≤ sr1CSXi f M L x₀ k := (one_le_sr1CSXi hf.nonneg L x₀ k).trans' zero_le_one
  have hstep1 := smul_le_smul_of_nonneg_left (prevAvgHessian_le_smul_hessianMat hf L x₀ k)
    (mul_nonneg hxi_nn (by linarith : (0 : ℝ) ≤ conditionNumber μ L))
  rw [smul_smul] at hstep1
  have hsc : (sr1CSXi f M L x₀ k * conditionNumber μ L) *
      (1 + M * sr1CSPrevRadius f M L x₀ k / 2) ≤ 3 * conditionNumber μ L := by
    have hc_nn : 0 ≤ 1 + M * sr1CSPrevRadius f M L x₀ k / 2 := by
      have := hf.nonneg; have := sr1CSPrevRadius_nonneg f M L x₀ k; positivity
    have h1 : sr1CSXi f M L x₀ k * (1 + M * sr1CSPrevRadius f M L x₀ k / 2) ≤ 3 := by nlinarith
    nlinarith
  have hstep2 : ((sr1CSXi f M L x₀ k * conditionNumber μ L) *
      (1 + M * sr1CSPrevRadius f M L x₀ k / 2)) •
        Optimization.hessianMat f (sr1CSIter f M L x₀ k) ≤
      (3 * conditionNumber μ L) • Optimization.hessianMat f (sr1CSIter f M L x₀ k) := by
    rw [Matrix.le_iff, ← sub_smul]
    exact hposH.posSemidef.smul (sub_nonneg.mpr hsc)
  exact (hGk_hi.trans hstep1).trans hstep2

/-- Direct `Optimization.IsStronglySelfConcordant` (`0 < M`) version of Theorem 4. -/
theorem sr1CS_local_stability_of_isStronglySelfConcordant [Nonempty ι]
    {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ} (hμ : 0 < μ)
    (hf : Optimization.IsStronglySelfConcordant f M)
    (hH : ∀ x : EuclideanSpace ℝ ι, μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
      Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ)) {x₀ : EuclideanSpace ℝ ι}
    (hloc : M * Optimization.newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * conditionNumber μ L))
    (k : ℕ) :
    sr1CSPrevAvgHessian f M L x₀ k ≤ sr1CSMat f M L x₀ k ∧
      sr1CSMat f M L x₀ k ≤
        (sr1CSXi f M L x₀ k * conditionNumber μ L) • sr1CSPrevAvgHessian f M L x₀ k ∧
      Real.exp (M * sr1CSPrevRadius f M L x₀ k / 2) *
          Optimization.newtonDecrement f (sr1CSIter f M L x₀ k) ≤
        (1 - 1 / (2 * conditionNumber μ L)) ^ k * Optimization.newtonDecrement f x₀ ∧
      sr1CSRadius f M L x₀ k ≤
        (1 - 1 / (2 * conditionNumber μ L)) ^ k * Optimization.newtonDecrement f x₀ ∧
      sr1CSXi f M L x₀ k ≤ 3 / 2 :=
  sr1CS_local_stability hμ (IsStronglySelfConcordantNonneg.of_isStronglySelfConcordant hf) hH hloc k

/-- Direct `Optimization.IsStronglySelfConcordant` (`0 < M`) version of Corollary 5. -/
theorem sr1CS_corr_and_hessian_bounds_of_isStronglySelfConcordant [Nonempty ι]
    {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ} (hμ : 0 < μ)
    (hf : Optimization.IsStronglySelfConcordant f M)
    (hH : ∀ x : EuclideanSpace ℝ ι, μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
      Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ)) {x₀ : EuclideanSpace ℝ ι}
    (hloc : M * Optimization.newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * conditionNumber μ L))
    (k : ℕ) :
    sr1CSAvgHessian f M L x₀ k ≤ sr1CSCorrMat f M L x₀ k ∧
      sr1CSMat f M L x₀ k ≤
        (3 * conditionNumber μ L) • Optimization.hessianMat f (sr1CSIter f M L x₀ k) :=
  sr1CS_corr_and_hessian_bounds hμ
    (IsStronglySelfConcordantNonneg.of_isStronglySelfConcordant hf) hH hloc k

/-- Direct `Optimization.IsStronglySelfConcordant` (`0 < M`) version of Proposition 1. -/
theorem sr1CS_step_stable_of_isStronglySelfConcordant [Nonempty ι]
    {f : EuclideanSpace ℝ ι → ℝ} {M μ L : ℝ} (hμ : 0 < μ)
    (hf : Optimization.IsStronglySelfConcordant f M)
    (hH : ∀ x : EuclideanSpace ℝ ι, μ • (1 : Matrix ι ι ℝ) ≤ Optimization.hessianMat f x ∧
      Optimization.hessianMat f x ≤ L • (1 : Matrix ι ι ℝ)) (x₀ : EuclideanSpace ℝ ι) (k : ℕ)
    (hdot : (sr1CSDir f M L x₀ k).ofLp ⬝ᵥ
      ((sr1CSCorrMat f M L x₀ k - sr1CSAvgHessian f M L x₀ k) *ᵥ
        (sr1CSDir f M L x₀ k).ofLp) = 0) :
    (sr1CSCorrMat f M L x₀ k - sr1CSAvgHessian f M L x₀ k) *ᵥ
      (sr1CSDir f M L x₀ k).ofLp = 0 ∧
      sr1CSMat f M L x₀ (k + 1) = sr1CSCorrMat f M L x₀ k :=
  sr1CS_step_stable_of_dotProduct_eq_zero hμ
    (IsStronglySelfConcordantNonneg.of_isStronglySelfConcordant hf) hH x₀ k hdot

/-- Non-vacuity witness for Proposition 1 (`sr1CS_step_stable_of_dotProduct_eq_zero`): on
`f(x) = (1 / 2) xᵀ diag(1, 2) x` with `M = 0`, `μ = 1`, `L = 2`, and `x₀ = (0, 1)`, step `0` has
`u₀ = (0, -1) ≠ 0`, `tildeG₀ = 2 I ≠ diag(1, 2) = J₀`, `u₀ᵀ (tildeG₀ - J₀) u₀ = 0`, and
`G₁ = tildeG₀`. -/
theorem sr1CS_step_stable_nonzero_dir_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp))
    let M : ℝ := 0
    let μ : ℝ := 1
    let L : ℝ := 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    0 < μ ∧ IsStronglySelfConcordantNonneg f M ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Optimization.hessianMat f x ∧
          Optimization.hessianMat f x ≤ L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (sr1CSDir f M L x₀ 0).ofLp = ![0, -1] ∧ sr1CSDir f M L x₀ 0 ≠ 0 ∧
      sr1CSCorrMat f M L x₀ 0 ≠ sr1CSAvgHessian f M L x₀ 0 ∧
      (sr1CSDir f M L x₀ 0).ofLp ⬝ᵥ
        ((sr1CSCorrMat f M L x₀ 0 - sr1CSAvgHessian f M L x₀ 0) *ᵥ
          (sr1CSDir f M L x₀ 0).ofLp) = 0 ∧
      sr1CSMat f M L x₀ 1 = sr1CSCorrMat f M L x₀ 0 := by
  intro A f M μ L x₀
  have hA_diag : A = Matrix.diagonal ![1, 2] := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA_pos : A.PosDef := by
    rw [hA_diag, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) + ⟪(0 : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ + 0
  have hfq : f = q := by ext x; simp [f, q]
  have hq1 := Optimization.isStronglySelfConcordant_quadratic hA_pos.posSemidef 0 0 one_pos
  have hHess : ∀ x, Optimization.hessianMat f x = A := fun x ↦ by
    rw [hfq]; exact Optimization.hessianMat_quadratic_one_div
      (Matrix.isHermitian_iff_isSymm.mp hA_pos.isHermitian) 0 0 x
  have hf_ssc : IsStronglySelfConcordantNonneg f M := by
    refine ⟨le_rfl, hfq ▸ hq1.contDiff, hfq ▸ hq1.convexOn, fun x y z w ↦ ?_⟩
    simp only [hHess, sub_self, M, zero_mul, zero_smul]; exact le_rfl
  have hH : ∀ x, μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Optimization.hessianMat f x ∧
      Optimization.hessianMat f x ≤ L • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun x ↦ by
    have h1 : Matrix.diagonal ![1, 2] - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![0, 1] := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [μ]
    have h2 : L • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.diagonal ![1, 2] =
        Matrix.diagonal ![1, 0] := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [L]
    rw [hHess x, hA_diag, Matrix.le_iff, Matrix.le_iff, h1, h2,
      Matrix.posSemidef_diagonal_iff, Matrix.posSemidef_diagonal_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
  have hJ0 : sr1CSAvgHessian f M L x₀ 0 = A := by
    rw [sr1CSAvgHessian_def, hf_ssc.averageHessianMat_eq_of_zero, hHess]
  have hgrad0 : (gradient f 0).ofLp = 0 := by
    have heven : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f (-x)) = f := by
      ext x; simp [f, Matrix.mulVec_neg]
    have h1 := (hf_ssc.contDiff.differentiable (by norm_num) _).hasFDerivAt.comp 0
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt
    rw [show f ∘ ⇑(-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) = f from heven] at h1
    have hfd0 : fderiv ℝ f 0 = 0 := by
      ext v; have hv := congrArg (fun T ↦ T v) h1.fderiv
      simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
        map_neg, neg_zero, zero_apply] at hv ⊢; linarith
    have hg0 : gradient f 0 = 0 := (InnerProductSpace.toDual ℝ _).injective
      (by rw [toDual_gradient, hfd0]; simp)
    simp [hg0]
  have hgrad_x0 : (gradient f x₀).ofLp = ![0, 2] := by
    have h := Optimization.gradient_ofLp_eq_add_averageHessianMat_mulVec hf_ssc.contDiff 0 x₀
    rw [hgrad0, zero_add, hf_ssc.averageHessianMat_eq_of_zero, hHess, sub_zero] at h
    ext i; fin_cases i <;> norm_num [h, A, x₀, Matrix.mulVec, Fin.sum_univ_two]
  have hdir0 : (sr1CSDir f M L x₀ 0).ofLp = ![0, -1] := by
    have hinv : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (2⁻¹ : ℝ) • 1 :=
      Matrix.inv_eq_right_inv (by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num [L])
    rw [sr1CSDir_ofLp, sr1CSMat_zero, sr1CSIter_zero, hgrad_x0, hinv,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i; fin_cases i <;> norm_num
  have hdir0_ne : sr1CSDir f M L x₀ 0 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
    rw [hdir0] at h1; norm_num at h1
  have hcorr0 : sr1CSCorrMat f M L x₀ 0 = (2 : ℝ) • 1 := by
    rw [sr1CSCorrMat_def, sr1CSFactor_def, sr1CSMat_zero]; norm_num [M, L]
  have hcorr_ne : sr1CSCorrMat f M L x₀ 0 ≠ sr1CSAvgHessian f M L x₀ 0 := fun heq ↦ by
    rw [hcorr0, hJ0] at heq; have h00 := congrFun (congrFun heq 0) 0; norm_num [A] at h00
  have hdot : (sr1CSDir f M L x₀ 0).ofLp ⬝ᵥ ((sr1CSCorrMat f M L x₀ 0 -
      sr1CSAvgHessian f M L x₀ 0) *ᵥ (sr1CSDir f M L x₀ 0).ofLp) = 0 := by
    rw [hdir0, hcorr0, hJ0]; norm_num [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  exact ⟨by norm_num [μ], hf_ssc, hH, hdir0, hdir0_ne, hcorr_ne, hdot,
    (sr1CS_step_stable_of_dotProduct_eq_zero (by norm_num [μ]) hf_ssc hH x₀ 0 hdot).2⟩

end LocalStability

end Papers.arxiv_2105_07162
