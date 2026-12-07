module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, "The Boundary
   Schwarz lemma for harmonic and pluriharmonic mappings and some generalisations",
   arXiv:2111.02384, https://arxiv.org/abs/2111.02384. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02384.SphericalMeasure
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Hyperbolic Laplacian Maximum Principle and Hyperbolic Poisson Integral (`arxiv-2111.02384`)

PDE and boundary-value theory for `hyperbolicLaplacian` (`Δ₀`) and `hyperbolicPoissonKernel` on
the unit ball `Bⁿ ⊂ ℝⁿ` from Section 4 of M. Mateljević and N. Mutavdžić, *"The Boundary Schwarz
lemma for harmonic and pluriharmonic mappings and some generalisations"* (`arXiv:2111.02384v5`,
source `SchNM_MM_Malay.tex`):

1. Algebraic rules, `LinearIsometryEquiv` invariance, non-divergence rewrite, and weak maximum,
   minimum, two-sided, and uniqueness principles on `closedBall 0 R` (`0 < R < 1`, `1 ≤ n`).
2. Joint `C^∞` smoothness of `hyperbolicPoissonKernel n` off the diagonal and `Δ₀`-harmonicity on
   `ball 0 1` (`1 ≤ n`, `‖η‖ = 1`).
3. Hyperbolic-harmonicity of `hyperbolicPoissonIntegral g` (`1 ≤ n`), far-field kernel bound,
   pointwise and uniform radial boundary recovery (`2 ≤ n`), Poisson representation (`2 ≤ n`),
   and the `L^∞` bound (`1 ≤ n`).

Note that `hyperbolicPoissonKernel 1 x η = (roundSphereVolume 0)⁻¹` is constant, so
`Δ₀`-harmonicity holds for `1 ≤ n` while boundary convergence and representation require `2 ≤ n`.

## Main declarations

* `Papers.«arxiv-2111.02384».hyperbolicLaplacian_const`,
  `Papers.«arxiv-2111.02384».hyperbolicLaplacian_add`,
  `Papers.«arxiv-2111.02384».hyperbolicLaplacian_comp_linearIsometryEquiv`,
  `Papers.«arxiv-2111.02384».IsHyperbolicHarmonicOn.comp_linearIsometryEquiv`
* `Papers.«arxiv-2111.02384».inv_quarter_mul_hyperbolicLaplacian_eq_nonDivergence`,
  `Papers.«arxiv-2111.02384».le_of_hyperbolicLaplacian_nonneg_closedBall`,
  `Papers.«arxiv-2111.02384».abs_le_of_isHyperbolicHarmonicOn_closedBall`,
  `Papers.«arxiv-2111.02384».eqOn_closedBall_of_isHyperbolicHarmonicOn`
* `Papers.«arxiv-2111.02384».contDiffOn_hyperbolicPoissonKernel`,
  `Papers.«arxiv-2111.02384».hyperbolicLaplacian_hyperbolicPoissonKernel_eq_zero`
* `Papers.«arxiv-2111.02384».isHyperbolicHarmonicOn_hyperbolicPoissonIntegral`,
  `Papers.«arxiv-2111.02384».hyperbolicPoissonKernel_le_of_dist_le_half_of_le_dist`,
  `Papers.«arxiv-2111.02384».tendsto_hyperbolicPoissonIntegral`,
  `Papers.«arxiv-2111.02384».tendstoUniformly_hyperbolicPoissonIntegral_smul`,
  `Papers.«arxiv-2111.02384».eqOn_hyperbolicPoissonIntegral_of_isHyperbolicHarmonicOn`,
  `Papers.«arxiv-2111.02384».abs_hyperbolicPoissonIntegral_le`

## Source correspondence

* `SchNM_MM_Malay.tex:931-943`: `Δ₀`, hyperbolic-harmonicity, and `P_hyp[f]`.
* `SchNM_MM_Malay.tex:1133-1157`: non-divergence form `L u = a^{ij} D_{ij} u + b^i D_i u`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_02384

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### 1. Algebraic, Symmetry, and Maximum Principle API for `hyperbolicLaplacian` -/

section HyperbolicLaplacianAPI

private lemma inner_gradient_self_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : E → ℝ) (x y : E) : inner ℝ x (∇ u y) = fderiv ℝ u y x := by
  rw [real_inner_comm, inner_gradient_left]

/-- `hyperbolicLaplacian` vanishes on constant functions. -/
@[simp]
theorem hyperbolicLaplacian_const (n : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicLaplacian n (fun _ ↦ c) x = 0 := by
  rw [hyperbolicLaplacian_def, laplacian_const, Pi.zero_apply, gradient_fun_const,
    inner_zero_right, mul_zero, add_zero, mul_zero]

/-- `hyperbolicLaplacian` vanishes on the zero function. -/
@[simp]
theorem hyperbolicLaplacian_zero (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicLaplacian n (0 : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
  simpa only [Pi.zero_def] using hyperbolicLaplacian_const n 0 x

/-- Additivity of `hyperbolicLaplacian` at a `C²` point. -/
theorem hyperbolicLaplacian_add {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    hyperbolicLaplacian n (u + v) x =
      hyperbolicLaplacian n u x + hyperbolicLaplacian n v x := by
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def, hyperbolicLaplacian_def,
    hu.laplacian_add hv, inner_gradient_self_eq (u + v),
    fderiv_add (hu.differentiableAt two_ne_zero) (hv.differentiableAt two_ne_zero),
    add_apply, ← inner_gradient_self_eq u, ← inner_gradient_self_eq v]
  ring

/-- Subtractivity of `hyperbolicLaplacian` at a `C²` point. -/
theorem hyperbolicLaplacian_sub {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    hyperbolicLaplacian n (u - v) x =
      hyperbolicLaplacian n u x - hyperbolicLaplacian n v x := by
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def, hyperbolicLaplacian_def,
    hu.laplacian_sub hv, inner_gradient_self_eq (u - v),
    fderiv_sub (hu.differentiableAt two_ne_zero) (hv.differentiableAt two_ne_zero),
    sub_apply, ← inner_gradient_self_eq u, ← inner_gradient_self_eq v]
  ring

/-- Negation commutes with `hyperbolicLaplacian`. -/
@[simp]
theorem hyperbolicLaplacian_neg (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicLaplacian n (-u) x = -hyperbolicLaplacian n u x := by
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def, laplacian_neg, Pi.neg_apply,
    inner_gradient_self_eq (-u), fderiv_neg, neg_apply, ← inner_gradient_self_eq u]
  ring

/-- Scalar multiplication commutes with `hyperbolicLaplacian` at a `C²` point. -/
theorem hyperbolicLaplacian_smul {n : ℕ} (c : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    hyperbolicLaplacian n (c • u) x = c * hyperbolicLaplacian n u x := by
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def, laplacian_smul c hu, smul_eq_mul,
    inner_gradient_self_eq (c • u), fderiv_const_smul (hu.differentiableAt two_ne_zero) c,
    smul_apply, smul_eq_mul, ← inner_gradient_self_eq u]
  ring

/-- Congruence of `hyperbolicLaplacian` on a neighborhood. -/
theorem hyperbolicLaplacian_congr_nhds {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : u =ᶠ[𝓝 x] v) :
    hyperbolicLaplacian n u =ᶠ[𝓝 x] hyperbolicLaplacian n v := by
  filter_upwards [laplacian_congr_nhds h, h.eventuallyEq_nhds] with y hlap hy
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def, hlap, inner_gradient_self_eq u,
    inner_gradient_self_eq v, hy.fderiv_eq]

/-- Constant functions are hyperbolic-harmonic on any set. -/
@[simp]
theorem IsHyperbolicHarmonicOn.const (n : ℕ) (c : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsHyperbolicHarmonicOn n (fun _ ↦ c) Ω := by
  rw [isHyperbolicHarmonicOn_def]
  exact ⟨contDiffOn_const, fun x _ ↦ hyperbolicLaplacian_const n c x⟩

/-- Sums of hyperbolic-harmonic functions on an open set are hyperbolic-harmonic. -/
theorem IsHyperbolicHarmonicOn.add {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hu : IsHyperbolicHarmonicOn n u Ω)
    (hv : IsHyperbolicHarmonicOn n v Ω) : IsHyperbolicHarmonicOn n (u + v) Ω := by
  rw [isHyperbolicHarmonicOn_def] at hu hv ⊢
  refine ⟨hu.1.add hv.1, fun x hx ↦ ?_⟩
  rw [hyperbolicLaplacian_add (hu.1.contDiffAt (hΩ.mem_nhds hx))
    (hv.1.contDiffAt (hΩ.mem_nhds hx)), hu.2 x hx, hv.2 x hx, add_zero]

/-- Differences of hyperbolic-harmonic functions on an open set are hyperbolic-harmonic. -/
theorem IsHyperbolicHarmonicOn.sub {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hu : IsHyperbolicHarmonicOn n u Ω)
    (hv : IsHyperbolicHarmonicOn n v Ω) : IsHyperbolicHarmonicOn n (u - v) Ω := by
  rw [isHyperbolicHarmonicOn_def] at hu hv ⊢
  refine ⟨hu.1.sub hv.1, fun x hx ↦ ?_⟩
  rw [hyperbolicLaplacian_sub (hu.1.contDiffAt (hΩ.mem_nhds hx))
    (hv.1.contDiffAt (hΩ.mem_nhds hx)), hu.2 x hx, hv.2 x hx, sub_zero]

/-- Negatives of hyperbolic-harmonic functions are hyperbolic-harmonic. -/
theorem IsHyperbolicHarmonicOn.neg {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hu : IsHyperbolicHarmonicOn n u Ω) :
    IsHyperbolicHarmonicOn n (-u) Ω := by
  rw [isHyperbolicHarmonicOn_def] at hu ⊢
  exact ⟨hu.1.neg, fun x hx ↦ by rw [hyperbolicLaplacian_neg, hu.2 x hx, neg_zero]⟩

/-- Scalar multiples of hyperbolic-harmonic functions on an open set are hyperbolic-harmonic. -/
theorem IsHyperbolicHarmonicOn.smul {n : ℕ} (c : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hu : IsHyperbolicHarmonicOn n u Ω) :
    IsHyperbolicHarmonicOn n (c • u) Ω := by
  rw [isHyperbolicHarmonicOn_def] at hu ⊢
  refine ⟨hu.1.const_smul c, fun x hx ↦ ?_⟩
  rw [hyperbolicLaplacian_smul c (hu.1.contDiffAt (hΩ.mem_nhds hx)), hu.2 x hx, mul_zero]

/-- Restriction of hyperbolic-harmonicity to a subset. -/
theorem IsHyperbolicHarmonicOn.mono {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} (hu : IsHyperbolicHarmonicOn n u Ω₂)
    (hsub : Ω₁ ⊆ Ω₂) : IsHyperbolicHarmonicOn n u Ω₁ := by
  rw [isHyperbolicHarmonicOn_def] at hu ⊢
  exact ⟨hu.1.mono hsub, fun x hx ↦ hu.2 x (hsub hx)⟩

/-- Orthogonal invariance of `hyperbolicLaplacian` under a linear isometry equivalence. -/
theorem hyperbolicLaplacian_comp_linearIsometryEquiv {n : ℕ}
    (l : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u (l x)) :
    hyperbolicLaplacian n (u ∘ l) x = hyperbolicLaplacian n u (l x) := by
  have hud := hu.differentiableAt two_ne_zero
  have hf : fderiv ℝ (u ∘ l) x = (fderiv ℝ u (l x)).comp l.toContinuousLinearMap :=
    (hud.hasFDerivAt.comp x l.toContinuousLinearMap.hasFDerivAt).fderiv
  have hlx : l.toContinuousLinearMap x = l x := rfl
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def, l.norm_map x,
    congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right l u) x, Function.comp_apply,
    inner_gradient_self_eq (u ∘ l), hf, ContinuousLinearMap.comp_apply, hlx,
    ← inner_gradient_self_eq u]

/-- Orthogonal invariance of `IsHyperbolicHarmonicOn` on the unit ball `Metric.ball 0 1`. -/
theorem IsHyperbolicHarmonicOn.comp_linearIsometryEquiv {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsHyperbolicHarmonicOn n u (Metric.ball 0 1))
    (l : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsHyperbolicHarmonicOn n (u ∘ l) (Metric.ball 0 1) := by
  rw [isHyperbolicHarmonicOn_def] at hu ⊢
  have hmaps : MapsTo l (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (Metric.ball 0 1) :=
    fun x hx ↦ by simpa [mem_ball_zero_iff, l.norm_map] using hx
  refine ⟨hu.1.comp l.toContinuousLinearMap.contDiff.contDiffOn hmaps, fun x hx ↦ ?_⟩
  rw [hyperbolicLaplacian_comp_linearIsometryEquiv l
    (hu.1.contDiffAt (isOpen_ball.mem_nhds (hmaps hx)))]
  exact hu.2 (l x) (hmaps hx)

/-- Away from the unit sphere (`‖x‖ ≠ 1`), `((1 - ‖x‖²) / 4)⁻¹ * Δ₀ u(x)` equals the
non-divergence elliptic operator `∑ᵢⱼ δᵢⱼ ∂ᵢ∂ⱼu(x) + ∂_{b(x)} u(x)` with radial drift
`b(x) = (2(n - 2) / (1 - ‖x‖²)) • x`. -/
theorem inv_quarter_mul_hyperbolicLaplacian_eq_nonDivergence {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≠ 1) :
    ((1 - ‖x‖ ^ 2) / 4)⁻¹ * hyperbolicLaplacian n u x =
      (∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        fderiv ℝ u x ((2 * ((n : ℝ) - 2) / (1 - ‖x‖ ^ 2)) • x) := by
  have h1x : 1 - ‖x‖ ^ 2 ≠ 0 := fun h0 ↦ hx (by nlinarith [norm_nonneg x])
  rw [hyperbolicLaplacian_def, inv_mul_cancel_left₀ (div_ne_zero h1x (by norm_num))]
  have hlap : Δ u x = ∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j *
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u
      (EuclideanSpace.basisFun (Fin n) ℝ)) x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.basisFun_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hlap, inner_gradient_self_eq u x x, map_smul, smul_eq_mul]

/-- Weak maximum principle for `hyperbolicLaplacian` on `closedBall 0 R` (`1 ≤ n`,
`0 < R < 1`). -/
theorem le_of_hyperbolicLaplacian_nonneg_closedBall {n : ℕ} (hn : 1 ≤ n) {R m : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn u (closedBall 0 R)) (hcd : ContDiffOn ℝ 2 u (ball 0 R))
    (hsub : ∀ x ∈ ball 0 R, 0 ≤ hyperbolicLaplacian n u x)
    (hbdry : ∀ y ∈ sphere 0 R, u y ≤ m) : ∀ x ∈ closedBall 0 R, u x ≤ m := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (by omega)⟩⟩
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - m
  have hInt : interior (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) = ball 0 R :=
    interior_closedBall 0 hR0.ne'
  have hFr : frontier (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) = sphere 0 R :=
    frontier_closedBall 0 hR0.ne'
  let b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (2 * ((n : ℝ) - 2) / (1 - ‖x‖ ^ 2)) • x
  let β : ℝ := 2 * |(n : ℝ) - 2| * R / (1 - R ^ 2)
  have h1R : 0 < 1 - R ^ 2 := by nlinarith
  have hf_sub : ∀ ⦃x⦄, x ∈ interior (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) →
      (0 : ℝ) * f x ≤
        (∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j *
          fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          fderiv ℝ f x (b x) := by
    intro x hx
    rw [hInt] at hx
    have hx1 : ‖x‖ < 1 := (mem_ball_zero_iff.mp hx).trans hR1
    have hq_pos : 0 < (1 - ‖x‖ ^ 2) / 4 := by nlinarith [norm_nonneg x]
    have huf : hyperbolicLaplacian n f x = hyperbolicLaplacian n u x := by
      rw [show f = u - fun _ ↦ m from rfl,
        hyperbolicLaplacian_sub (hcd.contDiffAt (isOpen_ball.mem_nhds hx)) contDiffAt_const,
        hyperbolicLaplacian_const, sub_zero]
    rw [zero_mul, ← inv_quarter_mul_hyperbolicLaplacian_eq_nonDivergence hx1.ne, huf]
    exact mul_nonneg (inv_pos.mpr hq_pos).le (hsub x hx)
  have hb_bound : ∀ ⦃x⦄, x ∈ interior (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) →
      ‖b x‖ ≤ β := fun x hx ↦ by
    rw [hInt] at hx
    have hxR : ‖x‖ < R := mem_ball_zero_iff.mp hx
    have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hcoeff : |2 * ((n : ℝ) - 2) / (1 - ‖x‖ ^ 2)| ≤ 2 * |(n : ℝ) - 2| / (1 - R ^ 2) := by
      rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos h1x]
      exact div_le_div_of_nonneg_left (by positivity) h1R (by nlinarith [norm_nonneg x])
    dsimp [b, β]
    rw [norm_smul, Real.norm_eq_abs, show 2 * |(n : ℝ) - 2| * R / (1 - R ^ 2) =
      (2 * |(n : ℝ) - 2| / (1 - R ^ 2)) * R by ring]
    exact mul_le_mul hcoeff hxR.le (norm_nonneg x) (by positivity)
  have hf_cont : ContinuousOn f (closedBall 0 R) := hcont.sub continuousOn_const
  have hf_cd : ∀ ⦃x⦄, x ∈ interior (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) →
      ContDiffAt ℝ 2 f x := fun x hx ↦ by
    rw [hInt] at hx; exact (hcd.contDiffAt (isOpen_ball.mem_nhds hx)).sub contDiffAt_const
  have hf_bdry : ∀ y ∈ frontier (closedBall (0 : EuclideanSpace ℝ (Fin n)) R), f y ≤ 0 :=
    fun y hy ↦ by rw [hFr] at hy; exact sub_nonpos.mpr (hbdry y hy)
  have hle := TauCeti.PDE.le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier
    (K := closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (a := fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) (b := b) (c := fun _ ↦ (0 : ℝ))
    (f := f) (lam := 1) (β := β) (m := 0) (isCompact_closedBall 0 R) one_pos
    (fun _ _ ξ ↦ by rw [TauCeti.PDE.toQuadraticForm'_one, one_mul]) hb_bound (fun _ _ ↦ le_rfl)
    le_rfl hf_cont hf_cd hf_sub hf_bdry
  exact fun x hx ↦ sub_nonpos.mp (hle hx)

/-- Weak minimum principle for `hyperbolicLaplacian` on `closedBall 0 R` (`1 ≤ n`,
`0 < R < 1`). -/
theorem ge_of_hyperbolicLaplacian_nonpos_closedBall {n : ℕ} (hn : 1 ≤ n) {R m : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn u (closedBall 0 R)) (hcd : ContDiffOn ℝ 2 u (ball 0 R))
    (hsuper : ∀ x ∈ ball 0 R, hyperbolicLaplacian n u x ≤ 0)
    (hbdry : ∀ y ∈ sphere 0 R, m ≤ u y) : ∀ x ∈ closedBall 0 R, m ≤ u x := by
  have hle := le_of_hyperbolicLaplacian_nonneg_closedBall hn hR0 hR1 (u := -u) (m := -m)
    hcont.neg hcd.neg
    (fun x hx ↦ by rw [hyperbolicLaplacian_neg]; exact neg_nonneg.mpr (hsuper x hx))
    (fun y hy ↦ neg_le_neg (hbdry y hy))
  exact fun x hx ↦ neg_le_neg_iff.mp (hle x hx)

/-- Two-sided bound for hyperbolic-harmonic functions on `closedBall 0 R` (`1 ≤ n`,
`0 < R < 1`). -/
theorem abs_le_of_isHyperbolicHarmonicOn_closedBall {n : ℕ} (hn : 1 ≤ n) {R M : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn u (closedBall 0 R)) (hu : IsHyperbolicHarmonicOn n u (ball 0 R))
    (hbdry : ∀ y ∈ sphere 0 R, |u y| ≤ M) : ∀ x ∈ closedBall 0 R, |u x| ≤ M := by
  rw [isHyperbolicHarmonicOn_def] at hu
  exact fun x hx ↦ abs_le.mpr
    ⟨ge_of_hyperbolicLaplacian_nonpos_closedBall hn hR0 hR1 hcont hu.1
      (fun y hy ↦ (hu.2 y hy).le) (fun y hy ↦ (abs_le.mp (hbdry y hy)).1) x hx,
     le_of_hyperbolicLaplacian_nonneg_closedBall hn hR0 hR1 hcont hu.1
      (fun y hy ↦ (hu.2 y hy).ge) (fun y hy ↦ (abs_le.mp (hbdry y hy)).2) x hx⟩

/-- Uniqueness on `closedBall 0 R` (`1 ≤ n`, `0 < R < 1`) for functions hyperbolic-harmonic on
`ball 0 R` and agreeing on `sphere 0 R`. -/
theorem eqOn_closedBall_of_isHyperbolicHarmonicOn {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (closedBall 0 R)) (hv_cont : ContinuousOn v (closedBall 0 R))
    (hu : IsHyperbolicHarmonicOn n u (ball 0 R)) (hv : IsHyperbolicHarmonicOn n v (ball 0 R))
    (hbdry : EqOn u v (sphere 0 R)) : EqOn u v (closedBall 0 R) := fun x hx ↦ by
  have habs := abs_le_of_isHyperbolicHarmonicOn_closedBall hn hR0 hR1 (u := u - v) (M := 0)
    (hu_cont.sub hv_cont) (hu.sub isOpen_ball hv)
    (fun y hy ↦ by rw [Pi.sub_apply, hbdry hy, sub_self, abs_zero]) x hx
  rwa [Pi.sub_apply, abs_nonpos_iff, sub_eq_zero] at habs

end HyperbolicLaplacianAPI

/-! ### 2. Smoothness and `Δ₀`-Harmonicity of `hyperbolicPoissonKernel` -/

section HyperbolicPoissonKernel

/-- Joint smoothness of `hyperbolicPoissonKernel n` away from the diagonal `{p | p.1 ≠ p.2}`. -/
theorem contDiffOn_hyperbolicPoissonKernel {n : ℕ} {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hyperbolicPoissonKernel n p.1 p.2) {p | p.1 ≠ p.2} := by
  intro p hp
  have hdist_pos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  have hvol_pos : 0 < TauCeti.roundSphereVolume (n - 1) := TauCeti.roundSphereVolume_pos (n - 1)
  have hden : TauCeti.roundSphereVolume (n - 1) * (‖p.1 - p.2‖ ^ 2) ^ (n - 1) ≠ 0 := by
    positivity
  have hfun : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hyperbolicPoissonKernel n q.1 q.2) =
      fun q ↦ (1 - ‖q.1‖ ^ 2) ^ (n - 1) /
        (TauCeti.roundSphereVolume (n - 1) * (‖q.1 - q.2‖ ^ 2) ^ (n - 1)) := by
    ext q; rw [hyperbolicPoissonKernel_def, pow_mul]
  rw [hfun]
  exact ContDiffAt.contDiffWithinAt (ContDiffAt.div
    ((contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.comp p contDiffAt_fst)).pow (n - 1))
    (contDiffAt_const.mul
      (((contDiff_norm_sq ℝ).contDiffAt.comp p (contDiffAt_fst.sub contDiffAt_snd)).pow (n - 1)))
    hden)

private lemma fderiv_one_sub_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : HasFDerivAt (fun y : E ↦ (1 : ℝ) - ‖y‖ ^ 2) ((-2 : ℝ) • innerSL ℝ x) x := by
  refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub (1 : ℝ)).congr_fderiv ?_
  ext v; simp

private lemma fderiv_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x η : E) : HasFDerivAt (fun y : E ↦ ‖y - η‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - η)) x := by
  refine ((hasStrictFDerivAt_norm_sq (x - η)).hasFDerivAt.comp x
    (hasFDerivAt_id x |>.sub (hasFDerivAt_const η x))).congr_fderiv ?_
  ext v; simp

private lemma laplacian_one_sub_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ) - ‖y‖ ^ 2) x = -2 * (n : ℝ) := by
  have hsub : (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ) - ‖y‖ ^ 2) =
      (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) - fun y ↦ ‖y‖ ^ 2 := rfl
  rw [hsub, (contDiffAt_const (c := (1 : ℝ))).laplacian_sub (contDiff_norm_sq ℝ).contDiffAt,
    laplacian_const, Pi.zero_apply, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
  ring

private lemma laplacian_norm_sub_sq {n : ℕ} (x η : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - η‖ ^ 2) x = 2 * (n : ℝ) := by
  have hcomp : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - η‖ ^ 2) =
      fun y ↦ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) (y + (-η)) := by
    ext y; rw [sub_eq_add_neg]
  rw [hcomp, congrFun (TauCeti.laplacian_comp_add_right
    (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) (-η)) x, TauCeti.laplacian_norm_sq,
    finrank_euclideanSpace_fin]

private lemma deriv_deriv_rpow_const_of_ne {t p : ℝ} (ht : t ≠ 0) :
    deriv (deriv (fun s : ℝ ↦ s ^ p)) t = p * (p - 1) * t ^ (p - 2) := by
  rw [Real.deriv_rpow_const' p,
    deriv_const_mul p (Real.differentiableAt_rpow_const_of_ne (p - 1) ht),
    Real.deriv_rpow_const t (p - 1)]
  ring_nf

private lemma rpow_sub_one_eq_div {t k : ℝ} (ht : 0 < t) : t ^ (k - 1) = t ^ k / t := by
  rw [eq_div_iff ht.ne', ← Real.rpow_add_one ht.ne', sub_add_cancel]

private lemma rpow_sub_two_eq_div {t k : ℝ} (ht : 0 < t) : t ^ (k - 2) = t ^ k / t ^ 2 := by
  rw [eq_div_iff (pow_pos ht 2).ne', ← Real.rpow_natCast t 2, ← Real.rpow_add ht]
  congr 1; norm_num

/-- For `1 ≤ n` and a boundary point `‖η‖ = 1`, the hyperbolic Poisson kernel
`y ↦ hyperbolicPoissonKernel n y η` is `Δ₀`-harmonic on the open unit ball (`‖x‖ < 1`). -/
theorem hyperbolicLaplacian_hyperbolicPoissonKernel_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {η x : EuclideanSpace ℝ (Fin n)} (hη : ‖η‖ = 1) (hx : ‖x‖ < 1) :
    hyperbolicLaplacian n (fun y ↦ hyperbolicPoissonKernel n y η) x = 0 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hconst : (fun y : EuclideanSpace ℝ (Fin 1) ↦ hyperbolicPoissonKernel 1 y η) =
        fun _ ↦ (TauCeti.roundSphereVolume 0)⁻¹ := by
      ext y; rw [hyperbolicPoissonKernel_def]; simp
    rw [hconst, hyperbolicLaplacian_const]
  · set k : ℝ := (n : ℝ) - 1
    set c : ℝ := (TauCeti.roundSphereVolume (n - 1))⁻¹
    set u : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (1 : ℝ) - ‖y‖ ^ 2
    set v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y - η‖ ^ 2
    set f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (u y) ^ k
    set g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (v y) ^ (-k)
    have hU : 0 < u x := by dsimp [u]; nlinarith [norm_nonneg x]
    have hxη : x - η ≠ 0 := fun h0 ↦ by rw [sub_eq_zero.mp h0, hη] at hx; exact lt_irrefl 1 hx
    have hV : 0 < v x := sq_pos_of_pos (norm_pos_iff.mpr hxη)
    have hu_cd : ContDiffAt ℝ 2 u x := contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt
    have hv_cd : ContDiffAt ℝ 2 v x :=
      (contDiff_norm_sq ℝ).contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
    have hf_cd : ContDiffAt ℝ 2 f x := hu_cd.rpow_const_of_ne hU.ne'
    have hg_cd : ContDiffAt ℝ 2 g x := hv_cd.rpow_const_of_ne hV.ne'
    have hnear : (fun y ↦ hyperbolicPoissonKernel n y η) =ᶠ[𝓝 x] fun y ↦ c * (f y * g y) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
      have hk_nat : k = ((n - 1 : ℕ) : ℝ) := by
        dsimp [k]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hfk : f y = (1 - ‖y‖ ^ 2) ^ (n - 1) := by dsimp [f, u]; rw [hk_nat, Real.rpow_natCast]
      have hgk : g y = (‖y - η‖ ^ (2 * (n - 1)))⁻¹ := by
        dsimp [g, v]; rw [Real.rpow_neg (sq_nonneg _), hk_nat, Real.rpow_natCast, pow_mul]
      rw [hyperbolicPoissonKernel_def, hfk, hgk, div_eq_mul_inv, mul_inv]; dsimp [c]; ring
    rw [(hyperbolicLaplacian_congr_nhds hnear).eq_of_nhds,
      show (fun y ↦ c * (f y * g y)) = c • (fun y ↦ f y * g y) from rfl,
      hyperbolicLaplacian_smul c (hf_cd.mul hg_cd)]
    suffices hzero : hyperbolicLaplacian n (fun y ↦ f y * g y) x = 0 by rw [hzero, mul_zero]
    have hud : HasFDerivAt u ((-2 : ℝ) • innerSL ℝ x) x := fderiv_one_sub_norm_sq x
    have hvd : HasFDerivAt v ((2 : ℝ) • innerSL ℝ (x - η)) x := fderiv_norm_sub_sq x η
    have hfd : HasFDerivAt f ((k * (u x) ^ (k - 1)) • ((-2 : ℝ) • innerSL ℝ x)) x :=
      hud.rpow_const (Or.inl hU.ne')
    have hgd : HasFDerivAt g (((-k) * (v x) ^ (-k - 1)) • ((2 : ℝ) • innerSL ℝ (x - η))) x :=
      hvd.rpow_const (Or.inl hV.ne')
    have hfgd : HasFDerivAt (fun y ↦ f y * g y)
        (f x • (((-k) * (v x) ^ (-k - 1)) • ((2 : ℝ) • innerSL ℝ (x - η))) +
          g x • ((k * (u x) ^ (k - 1)) • ((-2 : ℝ) • innerSL ℝ x))) x := hfd.mul hgd
    have hinner_id : 2 * inner ℝ x (x - η) = v x - u x := by
      dsimp [v, u]; rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hη]; ring
    have hfx : fderiv ℝ f x x = -2 * k * (u x) ^ (k - 1) * (1 - u x) := by
      rw [hfd.fderiv]; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
        real_inner_self_eq_norm_sq]; dsimp [u]; ring
    have hgx : fderiv ℝ g x x = -k * (v x) ^ (-k - 1) * (v x - u x) := by
      rw [hgd.fderiv]; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      rw [real_inner_comm x (x - η)]
      calc (-k * (v x) ^ (-k - 1)) * (2 * inner ℝ x (x - η))
          = (-k * (v x) ^ (-k - 1)) * (v x - u x) := by rw [hinner_id]
        _ = -k * (v x) ^ (-k - 1) * (v x - u x) := by ring
    have hgrad_fg : inner ℝ x (∇ (fun y ↦ f y * g y) x) =
        f x * fderiv ℝ g x x + g x * fderiv ℝ f x x := by
      rw [inner_gradient_self_eq, hfgd.fderiv, hfd.fderiv, hgd.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
    have hgrad_u_sq : ‖∇ u x‖ ^ 2 = 4 * (1 - u x) := by
      rw [← real_inner_self_eq_norm_sq, inner_gradient_left, hud.fderiv, smul_apply, smul_eq_mul,
        innerSL_apply_apply, real_inner_comm, inner_gradient_left, hud.fderiv, smul_apply,
        smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]
      dsimp [u]; ring
    have hgrad_v_sq : ‖∇ v x‖ ^ 2 = 4 * v x := by
      rw [← real_inner_self_eq_norm_sq, inner_gradient_left, hvd.fderiv, smul_apply, smul_eq_mul,
        innerSL_apply_apply, real_inner_comm, inner_gradient_left, hvd.fderiv, smul_apply,
        smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]
      dsimp [v]; ring
    have hgrad_fg_inner : inner ℝ (∇ f x) (∇ g x) =
        2 * k ^ 2 * (u x) ^ (k - 1) * (v x) ^ (-k - 1) * (v x - u x) := by
      rw [inner_gradient_left, hfd.fderiv, smul_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
        smul_eq_mul, inner_gradient_self_eq g x x, hgx]
      ring
    have hn1 : (n : ℝ) = k + 1 := by dsimp [k]; ring
    have hlap_f : Δ f x = k * (k - 1) * (u x) ^ (k - 2) * (4 * (1 - u x)) +
        k * (u x) ^ (k - 1) * (-2 * (k + 1)) := by
      rw [show f = (fun s : ℝ ↦ s ^ k) ∘ u from rfl,
        (Real.contDiffAt_rpow_const_of_ne hU.ne').laplacian_comp hu_cd,
        deriv_deriv_rpow_const_of_ne hU.ne', Real.deriv_rpow_const (u x) k, hgrad_u_sq,
        laplacian_one_sub_norm_sq x, hn1]
    have hlap_g : Δ g x = (-k) * (-k - 1) * (v x) ^ (-k - 2) * (4 * v x) +
        (-k) * (v x) ^ (-k - 1) * (2 * (k + 1)) := by
      rw [show g = (fun s : ℝ ↦ s ^ (-k)) ∘ v from rfl,
        (Real.contDiffAt_rpow_const_of_ne hV.ne').laplacian_comp hv_cd,
        deriv_deriv_rpow_const_of_ne hV.ne', Real.deriv_rpow_const (v x) (-k), hgrad_v_sq,
        laplacian_norm_sub_sq x η, hn1]
    rw [hyperbolicLaplacian_def, hf_cd.laplacian_fun_mul hg_cd, hgrad_fg, hlap_f, hlap_g,
      hgrad_fg_inner, hfx, hgx, rpow_sub_one_eq_div hU, rpow_sub_two_eq_div hU,
      rpow_sub_one_eq_div hV, rpow_sub_two_eq_div hV,
      show 1 - ‖x‖ ^ 2 = u x from rfl, show (n : ℝ) - 2 = k - 1 by dsimp [k]; ring]
    field_simp [hU.ne', hV.ne']; ring

end HyperbolicPoissonKernel

/-! ### 3. Hyperbolic Poisson Integral: Harmonicity, Boundary Recovery, and Representation -/

section HyperbolicPoissonIntegral

/-- The hyperbolic Poisson integral `hyperbolicPoissonIntegral g` of any `σ`-integrable
boundary function `g` is hyperbolic-harmonic on `Metric.ball 0 1` (`1 ≤ n`). -/
theorem isHyperbolicHarmonicOn_hyperbolicPoissonIntegral {n : ℕ} (hn : 1 ≤ n)
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg : Integrable g volume.toSphere) :
    IsHyperbolicHarmonicOn n (hyperbolicPoissonIntegral g) (ball 0 1) := by
  let W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := {p | p.1 ≠ p.2}
  have hW : IsOpen W := isOpen_ne_fun continuous_fst continuous_snd
  let F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ hyperbolicPoissonKernel n p.1 p.2
  have hF2 : ContDiffOn ℝ ((2 : ℕ) : ℕ∞) F W :=
    contDiffOn_hyperbolicPoissonKernel (k := ((2 : ℕ) : ℕ∞))
  have hF2' : ContDiffOn ℝ 2 F W := contDiffOn_hyperbolicPoissonKernel (k := 2)
  have hF1 : ContDiffOn ℝ 1 F W := contDiffOn_hyperbolicPoissonKernel (k := 1)
  have hUW : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (x, (y : EuclideanSpace ℝ (Fin n))) ∈ W :=
    fun x hx y hxy ↦ by
      dsimp only [W, Set.mem_ofPred_eq] at hxy
      have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
      rw [hxy, norm_eq_of_mem_sphere y] at hx'
      exact lt_irrefl (1 : ℝ) hx'
  have hP : hyperbolicPoissonIntegral g =
      fun x ↦ ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g y • F (x, y) ∂volume.toSphere := by
    ext x; rw [hyperbolicPoissonIntegral_def]; simp only [F, smul_eq_mul, mul_comm (g _)]
  rw [isHyperbolicHarmonicOn_def, hP]
  refine ⟨TauCeti.contDiffOn_integral_smul_of_contDiffOn hg continuous_subtype_val hW hF2 hUW,
    fun x hx ↦ ?_⟩
  have hD : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ (fun z ↦ F (z, p.2)) p.1) W := ContDiffOn.fderiv_partial_of_isOpen (m := 1) hF2' hW
  have hD_int : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      g y • fderiv ℝ (fun z ↦ F (z, (y : EuclideanSpace ℝ (Fin n)))) x) volume.toSphere :=
    TauCeti.integrable_smul_of_continuousOn hg continuous_subtype_val
      (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hF1) hW).continuousOn (hUW x hx)
  have hlap_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Δ (fun z ↦ F (z, p.2)) p.1) W :=
    (TauCeti.traceL.continuous.comp_continuousOn
      (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hD) hW).continuousOn).congr
      fun p _ ↦ TauCeti.laplacian_eq_traceL (fun z ↦ F (z, p.2)) p.1
  have hlap_int : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      g y • Δ (fun z ↦ F (z, (y : EuclideanSpace ℝ (Fin n)))) x) volume.toSphere :=
    TauCeti.integrable_smul_of_continuousOn hg continuous_subtype_val hlap_cont (hUW x hx)
  have hgrad_int : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      g y • inner ℝ x (∇ (fun z ↦ F (z, (y : EuclideanSpace ℝ (Fin n)))) x)) volume.toSphere := by
    have heq : (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        g y • inner ℝ x (∇ (fun z ↦ F (z, (y : EuclideanSpace ℝ (Fin n)))) x)) =
        fun y ↦ (g y • fderiv ℝ (fun z ↦ F (z, (y : EuclideanSpace ℝ (Fin n)))) x) x := by
      ext y; rw [smul_apply, inner_gradient_self_eq]
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ x).integrable_comp hD_int
  have hlap_eq := TauCeti.laplacian_integral_smul_of_contDiffOn hg continuous_subtype_val hW hF2'
    (hUW x hx)
  have hfderiv_eq := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hg continuous_subtype_val
    hW hF1 (hUW x hx)
  have hgrad_eq : inner ℝ x (∇ (fun z ↦ ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      g y • F (z, y) ∂volume.toSphere) x) =
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g y • inner ℝ x (∇ (fun z ↦ F (z, y)) x) ∂volume.toSphere := by
    rw [inner_gradient_self_eq, hfderiv_eq.fderiv, ContinuousLinearMap.integral_apply hD_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [smul_apply, inner_gradient_self_eq]
  rw [hyperbolicLaplacian_def, hlap_eq, hgrad_eq,
    ← integral_const_mul (2 * ((n : ℝ) - 2) / (1 - ‖x‖ ^ 2)),
    ← integral_add hlap_int (hgrad_int.const_mul _)]
  have hzero : (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      g y • Δ (fun z ↦ F (z, y)) x +
        2 * ((n : ℝ) - 2) / (1 - ‖x‖ ^ 2) * (g y • inner ℝ x (∇ (fun z ↦ F (z, y)) x))) =
      fun _ ↦ (0 : ℝ) := by
    ext y
    have hker := hyperbolicLaplacian_hyperbolicPoissonKernel_eq_zero hn (norm_eq_of_mem_sphere y)
      (mem_ball_zero_iff.mp hx)
    have h1x : (1 - ‖x‖ ^ 2) / 4 ≠ 0 := by
      have : ‖x‖ < 1 := mem_ball_zero_iff.mp hx; nlinarith [norm_nonneg x]
    rw [hyperbolicLaplacian_def, mul_eq_zero] at hker
    simp only [F, smul_eq_mul]
    linear_combination g y * (hker.resolve_left h1x)
  rw [hzero, integral_zero, mul_zero]

/-- Far-field upper bound on `hyperbolicPoissonKernel`: away from `z`, if `dist x z ≤ δ / 2` and
`δ ≤ dist y z` with `‖x‖ ≤ 1`, then `hyperbolicPoissonKernel n x y` is at most
`(1 - ‖x‖²) ^ (n - 1) / (σ(S^{n-1}) * (δ / 2) ^ (2(n - 1)))`. -/
theorem hyperbolicPoissonKernel_le_of_dist_le_half_of_le_dist {n : ℕ}
    {x z y : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 < δ) (hx : ‖x‖ ≤ 1)
    (hnear : dist x z ≤ δ / 2) (hfar : δ ≤ dist y z) :
    hyperbolicPoissonKernel n x y ≤
      (1 - ‖x‖ ^ 2) ^ (n - 1) / (TauCeti.roundSphereVolume (n - 1) * (δ / 2) ^ (2 * (n - 1))) := by
  have hnorm : δ / 2 ≤ ‖x - y‖ := by
    rw [← dist_eq_norm]; have htri := dist_triangle y x z; rw [dist_comm y x] at htri; linarith
  have hpow : (δ / 2) ^ (2 * (n - 1)) ≤ ‖x - y‖ ^ (2 * (n - 1)) :=
    pow_le_pow_left₀ (by positivity) hnorm _
  have hnum : 0 ≤ (1 - ‖x‖ ^ 2) ^ (n - 1) := pow_nonneg (by nlinarith [norm_nonneg x]) _
  have hvol : 0 < TauCeti.roundSphereVolume (n - 1) := TauCeti.roundSphereVolume_pos (n - 1)
  rw [hyperbolicPoissonKernel_def]
  exact div_le_div_of_nonneg_left hnum (by positivity) (mul_le_mul_of_nonneg_left hpow hvol.le)

private lemma abs_hyperbolicPoissonIntegral_sub_le_of_dist_le_half {n : ℕ} (hn : 1 ≤ n)
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg : Integrable g volume.toSphere)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) {z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {C ε δ : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) (hC0 : 0 ≤ C)
    (hxz : dist x (z : EuclideanSpace ℝ (Fin n)) ≤ δ / 2)
    (hC : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |g y - g z| ≤ C)
    (hnear : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, dist y z < δ → |g y - g z| < ε) :
    |hyperbolicPoissonIntegral g x - g z| ≤
      ε + ((1 - ‖x‖ ^ 2) ^ (n - 1) /
        (TauCeti.roundSphereVolume (n - 1) * (δ / 2) ^ (2 * (n - 1)))) * C *
        volume.toSphere.real (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  let B : ℝ := (1 - ‖x‖ ^ 2) ^ (n - 1) /
    (TauCeti.roundSphereVolume (n - 1) * (δ / 2) ^ (2 * (n - 1)))
  have hvol : 0 < TauCeti.roundSphereVolume (n - 1) := TauCeti.roundSphereVolume_pos (n - 1)
  have h1x : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hB : 0 ≤ B := div_nonneg (pow_nonneg h1x _) (by positivity)
  have hKi : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      hyperbolicPoissonKernel n x y) volume.toSphere := by
    simpa only [mul_one] using integrable_hyperbolicPoissonKernel_mul (integrable_const (1 : ℝ))
      hx.ne
  have hpt : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |hyperbolicPoissonKernel n x y * (g y - g z)| ≤
        ε * hyperbolicPoissonKernel n x y + B * C := by
    intro y
    have hK := (hyperbolicPoissonKernel_pos_on_sphere hn x hx y).le
    rw [abs_mul, abs_of_nonneg hK]
    by_cases hyz : dist y z < δ
    · rw [mul_comm ε]
      exact (mul_le_mul_of_nonneg_left (hnear y hyz).le hK).trans
        (le_add_of_nonneg_right (mul_nonneg hB hC0))
    · have hKle := hyperbolicPoissonKernel_le_of_dist_le_half_of_le_dist hδ hx.le hxz
        (y := (y : EuclideanSpace ℝ (Fin n))) (by rw [← Subtype.dist_eq]; exact not_lt.mp hyz)
      exact (mul_le_mul hKle (hC y) (abs_nonneg _) hB).trans
        (le_add_of_nonneg_left (mul_nonneg hε hK))
  rw [hyperbolicPoissonIntegral_sub_const hn hg hx]
  calc
    |∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        hyperbolicPoissonKernel n x y * (g y - g z) ∂volume.toSphere|
      ≤ ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          |hyperbolicPoissonKernel n x y * (g y - g z)| ∂volume.toSphere :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (ε * hyperbolicPoissonKernel n x y + B * C) ∂volume.toSphere :=
        integral_mono (integrable_hyperbolicPoissonKernel_mul
          (hg.sub (integrable_const _)) hx.ne).abs ((hKi.const_mul ε).add (integrable_const _)) hpt
    _ = ε + B * C *
          volume.toSphere.real (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
        rw [integral_add (hKi.const_mul ε) (integrable_const _), integral_const_mul,
          integral_hyperbolicPoissonKernel hn hx, mul_one, integral_const, smul_eq_mul,
          mul_comm _ (B * C)]

private lemma continuous_sphere_osc_bound {n : ℕ}
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg : Continuous g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |g y - g w| ≤ C := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨2 * max M 0, by positivity, fun y w ↦ ?_⟩
  have hy : |g y| ≤ max M 0 := (hM y (mem_univ y)).trans (le_max_left M 0)
  have hw : |g w| ≤ max M 0 := (hM w (mem_univ w)).trans (le_max_left M 0)
  calc |g y - g w| ≤ |g y| + |g w| := abs_sub _ _
    _ ≤ 2 * max M 0 := by linarith

/-- For `2 ≤ n` and continuous boundary data `g` on the unit sphere, `hyperbolicPoissonIntegral g`
tends to `g z` as `x` tends to `z` from inside `Metric.ball 0 1`. -/
theorem tendsto_hyperbolicPoissonIntegral {n : ℕ} (hn : 2 ≤ n)
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg : Continuous g)
    (z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Tendsto (hyperbolicPoissonIntegral g)
      (𝓝[ball 0 1] (z : EuclideanSpace ℝ (Fin n))) (𝓝 (g z)) := by
  have hn1 : 1 ≤ n := by omega
  have hgi : Integrable g volume.toSphere := hg.integrable_of_hasCompactSupport (.of_compactSpace g)
  obtain ⟨C, hC0, hC⟩ := continuous_sphere_osc_bound hg
  have hgunif := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hg)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := hgunif (ε / 2) (half_pos hε)
  set σ := volume.toSphere.real (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
  let B : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 - ‖x‖ ^ 2) ^ (n - 1) /
    (TauCeti.roundSphereVolume (n - 1) * (δ / 2) ^ (2 * (n - 1)))
  have hBlim : Tendsto (fun x ↦ B x * C * σ) (𝓝[ball 0 1] (z : EuclideanSpace ℝ (Fin n)))
      (𝓝 0) := by
    have hcont : Continuous (fun x ↦ B x * C * σ) := by dsimp [B]; fun_prop
    have hn_ne : n - 1 ≠ 0 := by omega
    have hBz : B z * C * σ = 0 := by simp [B, norm_eq_of_mem_sphere z, hn_ne]
    simpa only [hBz] using (hcont.tendsto (z : EuclideanSpace ℝ (Fin n))).mono_left
      nhdsWithin_le_nhds
  have hsmall := hBlim.eventually_lt_const (half_pos hε)
  have hnear : ∀ᶠ x in 𝓝[ball 0 1] (z : EuclideanSpace ℝ (Fin n)),
      dist x (z : EuclideanSpace ℝ (Fin n)) ≤ δ / 2 :=
    eventually_nhdsWithin_of_eventually_nhds (closedBall_mem_nhds _ (half_pos hδ))
  filter_upwards [self_mem_nhdsWithin, hsmall, hnear] with x hx hxsmall hxnear
  rw [mem_ball_zero_iff] at hx
  rw [Real.dist_eq]
  have hbound := abs_hyperbolicPoissonIntegral_sub_le_of_dist_le_half hn1 hgi hx hδ
    (half_pos hε).le hC0 hxnear (fun y ↦ hC y z) (fun y hy ↦ by simpa [Real.dist_eq] using hδg hy)
  dsimp only [B] at hxsmall; linarith

/-- For `2 ≤ n` and continuous boundary data `g`, `w ↦ hyperbolicPoissonIntegral g (r • w)`
converges uniformly to `g` on the unit sphere as `r → 1⁻`. -/
theorem tendstoUniformly_hyperbolicPoissonIntegral_smul {n : ℕ} (hn : 2 ≤ n)
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg : Continuous g) :
    TendstoUniformly (fun (r : ℝ) (w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
      hyperbolicPoissonIntegral g (r • (w : EuclideanSpace ℝ (Fin n)))) g (𝓝[<] 1) := by
  have hn1 : 1 ≤ n := by omega
  have hgi : Integrable g volume.toSphere := hg.integrable_of_hasCompactSupport (.of_compactSpace g)
  obtain ⟨C, hC0, hC⟩ := continuous_sphere_osc_bound hg
  have hgunif := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hg)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := hgunif (ε / 2) (half_pos hε)
  set σ := volume.toSphere.real (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
  let B : ℝ → ℝ := fun r ↦ (1 - r ^ 2) ^ (n - 1) /
    (TauCeti.roundSphereVolume (n - 1) * (δ / 2) ^ (2 * (n - 1)))
  have hBlim : Tendsto (fun r ↦ B r * C * σ) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun r ↦ B r * C * σ) := by dsimp [B]; fun_prop
    have hn_ne : n - 1 ≠ 0 := by omega
    have hB1 : B 1 * C * σ = 0 := by simp [B, hn_ne]
    simpa only [hB1] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hsmall := hBlim.eventually_lt_const (half_pos hε)
  have hr_nonneg : ∀ᶠ r in 𝓝[<] (1 : ℝ), (0 : ℝ) ≤ r :=
    Filter.Eventually.mono (Ico_mem_nhdsLT zero_lt_one) fun _ hr ↦ hr.1
  have hr_near : ∀ᶠ r in 𝓝[<] (1 : ℝ), 1 - r ≤ δ / 2 :=
    Filter.Eventually.mono (Ico_mem_nhdsLT (by linarith : 1 - δ / 2 < 1))
      fun _ hr ↦ by linarith [hr.1]
  filter_upwards [self_mem_nhdsWithin, hr_nonneg, hr_near, hsmall] with r hr1 hr0 hrδ hxsmall
  have hr1' : r < 1 := hr1
  intro w
  have hw_norm : ‖(w : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere w
  have hnorm_rw : ‖r • (w : EuclideanSpace ℝ (Fin n))‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr0, hw_norm, mul_one]
  have hrx : ‖r • (w : EuclideanSpace ℝ (Fin n))‖ < 1 := by rw [hnorm_rw]; exact hr1'
  have hdist_rw :
      dist (r • (w : EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n)) ≤ δ / 2 := by
    rw [dist_eq_norm, show r • (w : EuclideanSpace ℝ (Fin n)) - (w : EuclideanSpace ℝ (Fin n)) =
      (r - 1) • (w : EuclideanSpace ℝ (Fin n)) by module, norm_smul, Real.norm_eq_abs, hw_norm,
      mul_one, abs_of_nonpos (sub_nonpos.mpr hr1'.le)]
    linarith
  have hbound := abs_hyperbolicPoissonIntegral_sub_le_of_dist_le_half hn1 hgi hrx hδ
    (half_pos hε).le hC0 hdist_rw (fun y ↦ hC y w) (fun y hy ↦ by simpa [Real.dist_eq] using hδg hy)
  rw [hnorm_rw] at hbound; rw [Real.dist_eq, abs_sub_comm]; dsimp only [B] at hxsmall; linarith

/-- Poisson integral representation of hyperbolic-harmonic functions on the unit ball (`2 ≤ n`):
if `u` is continuous on `closedBall 0 1` and hyperbolic-harmonic on `ball 0 1`, then `u` agrees
with `hyperbolicPoissonIntegral (fun y ↦ u y)` on `ball 0 1`. -/
theorem eqOn_hyperbolicPoissonIntegral_of_isHyperbolicHarmonicOn {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hc : ContinuousOn u (closedBall 0 1))
    (hu : IsHyperbolicHarmonicOn n u (ball 0 1)) :
    EqOn u (hyperbolicPoissonIntegral fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ u y)
      (ball 0 1) := by
  let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun y ↦ u y
  have hg : Continuous g :=
    hc.comp_continuous continuous_subtype_val fun y ↦ sphere_subset_closedBall y.2
  have hv := isHyperbolicHarmonicOn_hyperbolicPoissonIntegral (by omega)
    (hg.integrable_of_hasCompactSupport (.of_compactSpace g))
  have hu_unif : UniformContinuousOn u (closedBall 0 1) :=
    (isCompact_closedBall 0 1).uniformContinuousOn_of_continuous hc
  intro x hx
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  suffices hle : ∀ ε > 0, |u x - hyperbolicPoissonIntegral g x| ≤ ε from
    sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hle ε hε))
  intro ε hε
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp hu_unif (ε / 2) (half_pos hε)
  have hv_unif := Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_hyperbolicPoissonIntegral_smul hn hg) (ε / 2) (half_pos hε)
  set m : ℝ := max (1 / 2) (max ‖x‖ (1 - δ / 2))
  have hlt : m < 1 := by
    dsimp [m]; simp only [max_lt_iff]; exact ⟨by norm_num, hx1, by linarith⟩
  have hr1_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
  have hr_lo_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), m < r :=
    Filter.Eventually.mono (Ioo_mem_nhdsLT hlt) fun _ h ↦ h.1
  obtain ⟨r, hr1, hr_lo, hv_r⟩ := (hr1_ev.and (hr_lo_ev.and hv_unif)).exists
  have hm_ge_half : (1 / 2 : ℝ) ≤ m := le_max_left _ _
  have hm_ge_x : ‖x‖ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm_ge_delta : 1 - δ / 2 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hr0 : 0 < r := by linarith
  have hxr : ‖x‖ ≤ r := by linarith
  have hrδ : 1 - r < δ := by linarith
  have hball_sub : ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ ball 0 1 := ball_subset_ball hr1.le
  have hv_cont_ball : ContinuousOn (hyperbolicPoissonIntegral g) (ball 0 1) := by
    rw [isHyperbolicHarmonicOn_def] at hv; exact hv.1.continuousOn
  have hbdry : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      |(u - hyperbolicPoissonIntegral g) y| ≤ ε := fun y hy ↦ by
    let w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨r⁻¹ • y, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr0).le,
          mem_sphere_zero_iff_norm.mp hy, inv_mul_cancel₀ hr0.ne']⟩
    have hrw : r • (w : EuclideanSpace ℝ (Fin n)) = y := by
      dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    have hwu : |u (r • (w : EuclideanSpace ℝ (Fin n))) - g w| < ε / 2 := by
      have hdist :
          dist (r • (w : EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n)) < δ := by
        rw [dist_eq_norm, show r • (w : EuclideanSpace ℝ (Fin n)) - (w : EuclideanSpace ℝ (Fin n)) =
          (r - 1) • (w : EuclideanSpace ℝ (Fin n)) by module, norm_smul, Real.norm_eq_abs,
          norm_eq_of_mem_sphere w, mul_one, abs_of_nonpos (sub_nonpos.mpr hr1.le)]
        linarith
      have hmem_rw : r • (w : EuclideanSpace ℝ (Fin n)) ∈ closedBall 0 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere w,
          mul_one]; exact hr1.le
      have hdu := hδu _ hmem_rw _ (sphere_subset_closedBall w.2) hdist
      rw [Real.dist_eq] at hdu; exact hdu
    have hwv :
        |hyperbolicPoissonIntegral g (r • (w : EuclideanSpace ℝ (Fin n))) - g w| < ε / 2 := by
      have hdist := hv_r w; rw [Real.dist_eq, abs_sub_comm] at hdist; exact hdist
    rw [Pi.sub_apply, ← hrw]
    calc
      |u (r • (w : EuclideanSpace ℝ (Fin n))) -
          hyperbolicPoissonIntegral g (r • (w : EuclideanSpace ℝ (Fin n)))|
        = |(u (r • (w : EuclideanSpace ℝ (Fin n))) - g w) -
            (hyperbolicPoissonIntegral g (r • (w : EuclideanSpace ℝ (Fin n))) - g w)| := by ring_nf
      _ ≤ |u (r • (w : EuclideanSpace ℝ (Fin n))) - g w| +
            |hyperbolicPoissonIntegral g (r • (w : EuclideanSpace ℝ (Fin n))) - g w| := abs_sub _ _
      _ ≤ ε := by linarith
  exact abs_le_of_isHyperbolicHarmonicOn_closedBall (by omega) hr0 hr1
    ((hc.mono (closedBall_subset_closedBall hr1.le)).sub
      (hv_cont_ball.mono (closedBall_subset_ball hr1)))
    ((hu.mono hball_sub).sub isOpen_ball (hv.mono hball_sub)) hbdry x
    (mem_closedBall_zero_iff.mpr hxr)

/-- Supremum bound for `hyperbolicPoissonIntegral` on `Metric.ball 0 1` (`1 ≤ n`): if `|g| ≤ M`
almost everywhere w.r.t. `volume.toSphere`, then `|hyperbolicPoissonIntegral g x| ≤ M` for all
`x ∈ ball 0 1`. -/
theorem abs_hyperbolicPoissonIntegral_le {n : ℕ} (hn : 1 ≤ n)
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg : Integrable g volume.toSphere)
    {M : ℝ} (hle : ∀ᵐ y ∂volume.toSphere, |g y| ≤ M) :
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, |hyperbolicPoissonIntegral g x| ≤ M := by
  intro x hx
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hKi : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      hyperbolicPoissonKernel n x y * M) volume.toSphere :=
    integrable_hyperbolicPoissonKernel_mul (integrable_const M) hx1.ne
  have hpt : ∀ᵐ (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∂volume.toSphere,
      |hyperbolicPoissonKernel n x y * g y| ≤ hyperbolicPoissonKernel n x y * M := by
    filter_upwards [hle] with y hy
    have hK := (hyperbolicPoissonKernel_pos_on_sphere hn x hx1 y).le
    rw [abs_mul, abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left hy hK
  rw [hyperbolicPoissonIntegral_def]
  calc
    |∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        hyperbolicPoissonKernel n x y * g y ∂volume.toSphere|
      ≤ ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          |hyperbolicPoissonKernel n x y * g y| ∂volume.toSphere :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          hyperbolicPoissonKernel n x y * M ∂volume.toSphere :=
        integral_mono_ae (integrable_hyperbolicPoissonKernel_mul hg hx1.ne).abs hKi hpt
    _ = M := by
        rw [integral_mul_const, integral_hyperbolicPoissonKernel hn hx1, one_mul]

end HyperbolicPoissonIntegral

end Papers.arxiv_2111_02384
end
