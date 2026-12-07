module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saskia Dietze, Martin A. Grepl, "Reduced
   Order Model Predictive Control for Parametrized Parabolic Partial Differential Equations",
   arXiv:2111.00597, https://arxiv.org/abs/2111.00597. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00597.AdaptiveRbMpc
public import Papers.arxiv_2111_00597.ExponentialTransform
public import Papers.arxiv_2111_00597.DiscreteWeaklyCoercive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 5 PDE Instantiations, Effectivity Metrics, and Joint Non-Vacuity Witnesses

Formalizes the Section 5 (`5.1` and `5.2`) PDE variational models, relative error and effectivity
metrics, and joint main-theorem non-vacuity witnesses of Saskia Dietze and Martin A. Grepl,
*"Reduced Order Model Predictive Control for Parametrized Parabolic Partial Differential Equations"*
(`arXiv:2111.00597v2`, updated `2022-10-25`, compiled source `rb_mpc_arxiv.tex`), under
standard Lean axioms:

- Pointwise relative cost/control errors, bounds, and effectivity indices (`1 ≤ η`).
- Section 5.1 1D reaction–diffusion problem on `Ω = (0, 1)`: mass, stiffness, reaction–diffusion
  bilinear form, boundary control functional, affine representation, Gårding identity, exact
  open-loop instability criterion `π² / 4 ≤ μ₁` on `sin(π x / 2)`, and 2-mode spectral Galerkin
  `WeaklyCoerciveParabolicOcp`, `ContinuousParabolicOcp`, and `TimeVaryingParabolicOcp`
  instantiations (`dim Y = 2`, `dim Y_N = 1`).
- Section 5.2 2D welding convection–diffusion problem on `Ω = (0, 5) × (0, 1)`: Péclet velocity,
  multi-step horizon `τ_con = 5 τ = 1 / 10`, Gaussian torch source, measurement average output,
  laser control box `[0, 80]`, affine decomposition, inflow integration by parts, and coercivity
  lower bound `min(μ₁, 1)`.
- Explicit zero-hypothesis non-vacuity witnesses exercising `WeaklyCoerciveParabolicOcp`
  (Section 4.2), `ContinuousParabolicOcp` on `TauCeti.EvolutionSpace` (Section 4.1), and all
  four discrete RB-MPC closed-loop stability theorems (`dim Y = 2`, `dim Y_N = 1`).
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators ENNReal Topology

namespace Papers.arxiv_2111_00597

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private lemma inner_fin2 (w v : E2) : ⟪w, v⟫_ℝ = w 0 * v 0 + w 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial]; ring
private lemma norm_sq_fin2 (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring
private lemma norm_sq_fin1 (v : E1) : ‖v‖ ^ 2 = v 0 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_one]
  simp only [star_trivial]; ring

/-! ### 1. Relative Error, Relative Bound, and Effectivity Metrics -/

/-- Pointwise relative optimal cost functional error `|J*(μ) - J_N*(μ)| / J_N*(μ)`. -/
def relCostError (J_star J_N_star : ℝ) : ℝ := |J_star - J_N_star| / J_N_star
/-- Pointwise relative optimal cost functional error bound `Δ_N^{J,*}(μ) / J_N*(μ)`. -/
def relCostBound (delta_J J_N_star : ℝ) : ℝ := delta_J / J_N_star
/-- Pointwise optimal cost functional effectivity index `Δ_N^{J,*}(μ) / |J*(μ) - J_N*(μ)|`. -/
def costEffectivity (delta_J J_star J_N_star : ℝ) : ℝ := delta_J / |J_star - J_N_star|
/-- Pointwise relative optimal control error `‖u*(μ) - u_N*(μ)‖_U / ‖u_N*(μ)‖_U`. -/
def relControlError {K m : ℕ} (τ : ℝ) (u_star u_N_star : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  controlNorm τ (u_star - u_N_star) / controlNorm τ u_N_star
/-- Pointwise relative optimal control error bound `Δ_N^{u,*}(μ) / ‖u_N*(μ)‖_U`. -/
def relControlBound {K m : ℕ} (τ delta_u : ℝ) (u_N_star : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  delta_u / controlNorm τ u_N_star
/-- Pointwise optimal control effectivity index `Δ_N^{u,*}(μ) / ‖u*(μ) - u_N*(μ)‖_U`. -/
def controlEffectivity {K m : ℕ} (τ delta_u : ℝ)
    (u_star u_N_star : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  delta_u / controlNorm τ (u_star - u_N_star)
/-- Certified cost error bounds have effectivity at least `1` whenever `0 < |J* - J_N*|`. -/
theorem one_le_costEffectivity {delta_J J_star J_N_star : ℝ}
    (herr : 0 < |J_star - J_N_star|) (hbnd : |J_star - J_N_star| ≤ delta_J) :
    1 ≤ costEffectivity delta_J J_star J_N_star := (one_le_div herr).mpr hbnd
/-- Certified cost error bounds dominate the relative cost error when `0 < J_N*`. -/
theorem relCostError_le_relCostBound {delta_J J_star J_N_star : ℝ}
    (hJ : 0 < J_N_star) (hbnd : |J_star - J_N_star| ≤ delta_J) :
    relCostError J_star J_N_star ≤ relCostBound delta_J J_N_star :=
  div_le_div_of_nonneg_right hbnd hJ.le
/-- Certified control error bounds have effectivity at least `1` when `0 < ‖u* - u_N*‖_U`. -/
theorem one_le_controlEffectivity {K m : ℕ} {τ delta_u : ℝ}
    {u_star u_N_star : Fin K → EuclideanSpace ℝ (Fin m)}
    (herr : 0 < controlNorm τ (u_star - u_N_star))
    (hbnd : controlNorm τ (u_star - u_N_star) ≤ delta_u) :
    1 ≤ controlEffectivity τ delta_u u_star u_N_star := (one_le_div herr).mpr hbnd
/-- Certified control error bounds dominate the relative control error when `0 < ‖u_N*‖_U`. -/
theorem relControlError_le_relControlBound {K m : ℕ} {τ delta_u : ℝ}
    {u_star u_N_star : Fin K → EuclideanSpace ℝ (Fin m)}
    (hu : 0 < controlNorm τ u_N_star) (hbnd : controlNorm τ (u_star - u_N_star) ≤ delta_u) :
    relControlError τ u_star u_N_star ≤ relControlBound τ delta_u u_N_star :=
  div_le_div_of_nonneg_right hbnd hu.le

/-! ### 2. One-Dimensional Reaction–Diffusion Equation on `Ω = (0, 1)` -/

/-- The `L²(0, 1)` mass bilinear form `m(w, v) = ∫ x in 0..1, w x * v x` (`eq. (91)`). -/
def reactionDiffusionMass (w v : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, w x * v x
/-- The `H¹(0, 1)` stiffness bilinear form `∫ x in 0..1, deriv w x * deriv v x`. -/
def reactionDiffusionStiffness (w v : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, deriv w x * deriv v x
/-- Parametrized 1D reaction–diffusion bilinear form `a(w, v; μ₁)` (`eq. (91)`). -/
def reactionDiffusionForm (μ₁ : ℝ) (w v : ℝ → ℝ) : ℝ :=
  reactionDiffusionStiffness w v - μ₁ * reactionDiffusionMass w v
/-- Neumann right-boundary control functional `b(v) = v(1)` (`eq. (91)`). -/
def reactionDiffusionBoundaryControl (v : ℝ → ℝ) : ℝ := v 1
/-- Benchmark initial profile `y₀(x) = (1 / 5) * sin(π x)` on `Ω = (0, 1)` (`L1303`). -/
def reactionDiffusionInit (x : ℝ) : ℝ := (1 / 5 : ℝ) * Real.sin (Real.pi * x)
theorem reactionDiffusionInit_zero : reactionDiffusionInit 0 = 0 := by simp [reactionDiffusionInit]
theorem reactionDiffusionInit_one : reactionDiffusionInit 1 = 0 := by
  simp [reactionDiffusionInit, Real.sin_pi]
/-- Parameter-affine decomposition (`Q_a = 2`, `Θ_a¹(μ) = 1`, `Θ_a²(μ) = -μ₁`, `L1330`). -/
theorem reactionDiffusionForm_affine (μ₁ : ℝ) (w v : ℝ → ℝ) :
    reactionDiffusionForm μ₁ w v =
      1 * reactionDiffusionStiffness w v + (-μ₁) * reactionDiffusionMass w v := by
  unfold reactionDiffusionForm; ring
/-- Exact Gårding identity `a(v, v; μ₁) + μ₁ m(v, v) = ∫_0^1 (v'(x))² dx` (`δ = μ₁, α = 1`). -/
theorem reactionDiffusionForm_garding_eq (μ₁ : ℝ) (v : ℝ → ℝ) :
    reactionDiffusionForm μ₁ v v + μ₁ * reactionDiffusionMass v v =
      reactionDiffusionStiffness v v := by unfold reactionDiffusionForm; ring
/-- Nonnegativity of the `H¹` stiffness quadratic form on `(0, 1)`. -/
theorem reactionDiffusionStiffness_self_nonneg (v : ℝ → ℝ) : 0 ≤ reactionDiffusionStiffness v v :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ ↦ mul_self_nonneg _
private lemma hasDerivAt_sin_half (c x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (c * s / 2)) ((c / 2) * Real.cos (c * x / 2)) x := by
  convert (((hasDerivAt_id' x).const_mul c).div_const 2).sin using 1; ring
private lemma integral_fourier_even (a₀ a₁ a₂ a₃ : ℝ) :
    (∫ x in (0 : ℝ)..1, (a₀ + a₁ * Real.cos (Real.pi * x) + a₂ * Real.cos (2 * Real.pi * x) +
      a₃ * Real.cos (3 * Real.pi * x))) = a₀ := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  let F : ℝ → ℝ := fun x ↦ a₀ * x + (a₁ / Real.pi) * Real.sin (Real.pi * x) +
    (a₂ / (2 * Real.pi)) * Real.sin (2 * Real.pi * x) +
    (a₃ / (3 * Real.pi)) * Real.sin (3 * Real.pi * x)
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (a₀ + a₁ * Real.cos (Real.pi * x) +
      a₂ * Real.cos (2 * Real.pi * x) + a₃ * Real.cos (3 * Real.pi * x)) x := fun x _ ↦ by
    have hs : ∀ c : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sin (c * s)) (c * Real.cos (c * x)) x :=
      fun c ↦ by convert ((hasDerivAt_id' x).const_mul c).sin using 1; ring
    exact ((((hasDerivAt_id' x).const_mul a₀).fun_add ((hs Real.pi).const_mul
      (a₁ / Real.pi))).fun_add ((hs (2 * Real.pi)).const_mul (a₂ / (2 * Real.pi)))).fun_add
      ((hs (3 * Real.pi)).const_mul (a₃ / (3 * Real.pi))) |>.congr_deriv (by field_simp [hpi])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  have hs3 : Real.sin (3 * Real.pi) = 0 := by simpa using Real.sin_nat_mul_pi 3
  dsimp only [F]; simp only [mul_zero, mul_one, Real.sin_zero, Real.sin_pi, Real.sin_two_pi, hs3]
  ring
private lemma mode_bilinear (a₀ a₁ b₀ b₁ : ℝ) :
    (∫ x in (0 : ℝ)..1, (a₀ * Real.sin (Real.pi * x / 2) + a₁ * Real.sin (3 * Real.pi * x / 2)) *
      (b₀ * Real.sin (Real.pi * x / 2) + b₁ * Real.sin (3 * Real.pi * x / 2))) =
      (a₀ * b₀ + a₁ * b₁) / 2 ∧
    (∫ x in (0 : ℝ)..1, (a₀ * Real.cos (Real.pi * x / 2) + a₁ * Real.cos (3 * Real.pi * x / 2)) *
      (b₀ * Real.cos (Real.pi * x / 2) + b₁ * Real.cos (3 * Real.pi * x / 2))) =
      (a₀ * b₀ + a₁ * b₁) / 2 := by
  have hss : ∀ u v : ℝ, Real.sin u * Real.sin v = (Real.cos (u - v) - Real.cos (u + v)) / 2 :=
    fun u v ↦ by linarith [Real.cos_sub u v, Real.cos_add u v]
  have hcc : ∀ u v : ℝ, Real.cos u * Real.cos v = (Real.cos (u - v) + Real.cos (u + v)) / 2 :=
    fun u v ↦ by linarith [Real.cos_sub u v, Real.cos_add u v]
  have harg : ∀ x : ℝ, Real.pi * x / 2 - Real.pi * x / 2 = 0 ∧
      Real.pi * x / 2 + Real.pi * x / 2 = Real.pi * x ∧
      3 * Real.pi * x / 2 - Real.pi * x / 2 = Real.pi * x ∧
      3 * Real.pi * x / 2 + Real.pi * x / 2 = 2 * Real.pi * x ∧
      3 * Real.pi * x / 2 - 3 * Real.pi * x / 2 = 0 ∧
      3 * Real.pi * x / 2 + 3 * Real.pi * x / 2 = 3 * Real.pi * x := fun x ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  constructor
  · rw [show (fun x : ℝ ↦ (a₀ * Real.sin (Real.pi * x / 2) + a₁ * Real.sin (3 * Real.pi * x / 2)) *
        (b₀ * Real.sin (Real.pi * x / 2) + b₁ * Real.sin (3 * Real.pi * x / 2))) = fun x ↦
      ((a₀ * b₀ + a₁ * b₁) / 2) + ((-a₀ * b₀ + a₀ * b₁ + a₁ * b₀) / 2) * Real.cos (Real.pi * x) +
      (-(a₀ * b₁ + a₁ * b₀) / 2) * Real.cos (2 * Real.pi * x) +
      (-a₁ * b₁ / 2) * Real.cos (3 * Real.pi * x) from funext fun x ↦ by
      have s1 := hss (Real.pi * x / 2) (Real.pi * x / 2)
      have s2 := hss (3 * Real.pi * x / 2) (Real.pi * x / 2)
      have s3 := hss (3 * Real.pi * x / 2) (3 * Real.pi * x / 2)
      have h := harg x; rw [h.1, Real.cos_zero, h.2.1] at s1
      rw [h.2.2.1, h.2.2.2.1] at s2; rw [h.2.2.2.2.1, Real.cos_zero, h.2.2.2.2.2] at s3
      linear_combination a₀ * b₀ * s1 + (a₀ * b₁ + a₁ * b₀) * s2 + a₁ * b₁ * s3]
    exact integral_fourier_even _ _ _ _
  · rw [show (fun x : ℝ ↦ (a₀ * Real.cos (Real.pi * x / 2) + a₁ * Real.cos (3 * Real.pi * x / 2)) *
        (b₀ * Real.cos (Real.pi * x / 2) + b₁ * Real.cos (3 * Real.pi * x / 2))) = fun x ↦
      ((a₀ * b₀ + a₁ * b₁) / 2) + ((a₀ * b₀ + a₀ * b₁ + a₁ * b₀) / 2) * Real.cos (Real.pi * x) +
      ((a₀ * b₁ + a₁ * b₀) / 2) * Real.cos (2 * Real.pi * x) +
      (a₁ * b₁ / 2) * Real.cos (3 * Real.pi * x) from funext fun x ↦ by
      have c1 := hcc (Real.pi * x / 2) (Real.pi * x / 2)
      have c2 := hcc (3 * Real.pi * x / 2) (Real.pi * x / 2)
      have c3 := hcc (3 * Real.pi * x / 2) (3 * Real.pi * x / 2)
      have h := harg x; rw [h.1, Real.cos_zero, h.2.1] at c1
      rw [h.2.2.1, h.2.2.2.1] at c2; rw [h.2.2.2.2.1, Real.cos_zero, h.2.2.2.2.2] at c3
      linear_combination a₀ * b₀ * c1 + (a₀ * b₁ + a₁ * b₀) * c2 + a₁ * b₁ * c3]
    exact integral_fourier_even _ _ _ _
/-- Principal mixed Dirichlet–Neumann eigenmode `φ(x) = sin(π x / 2)` on `Ω = (0, 1)`. -/
def reactionDiffusionMode1 (x : ℝ) : ℝ := Real.sin (Real.pi * x / 2)
theorem reactionDiffusionMode1_zero : reactionDiffusionMode1 0 = 0 := by
  simp [reactionDiffusionMode1]
theorem deriv_reactionDiffusionMode1 (x : ℝ) :
    deriv reactionDiffusionMode1 x = (Real.pi / 2) * Real.cos (Real.pi * x / 2) :=
  (hasDerivAt_sin_half Real.pi x).deriv
theorem deriv_reactionDiffusionMode1_one : deriv reactionDiffusionMode1 1 = 0 := by
  rw [deriv_reactionDiffusionMode1, mul_one, Real.cos_pi_div_two, mul_zero]
theorem reactionDiffusionMass_mode1 :
    reactionDiffusionMass reactionDiffusionMode1 reactionDiffusionMode1 = 1 / 2 := by
  simpa [reactionDiffusionMass, reactionDiffusionMode1] using (mode_bilinear 1 0 1 0).1
theorem reactionDiffusionStiffness_mode1 :
    reactionDiffusionStiffness reactionDiffusionMode1 reactionDiffusionMode1 = Real.pi ^ 2 / 8 := by
  unfold reactionDiffusionStiffness; have h := (mode_bilinear (Real.pi / 2) 0 (Real.pi / 2) 0).2
  simp only [deriv_reactionDiffusionMode1, zero_mul, add_zero] at h ⊢; linarith
theorem reactionDiffusionForm_mode1 (μ₁ : ℝ) :
    reactionDiffusionForm μ₁ reactionDiffusionMode1 reactionDiffusionMode1 =
      (1 / 2) * (Real.pi ^ 2 / 4 - μ₁) := by
  rw [reactionDiffusionForm, reactionDiffusionStiffness_mode1, reactionDiffusionMass_mode1]; ring
/-- Open-loop instability criterion (`L1303`): `a(φ, φ; μ₁) ≤ 0 ↔ π² / 4 ≤ μ₁`. -/
theorem reactionDiffusionForm_mode1_nonpos_iff (μ₁ : ℝ) :
    reactionDiffusionForm μ₁ reactionDiffusionMode1 reactionDiffusionMode1 ≤ 0 ↔
      Real.pi ^ 2 / 4 ≤ μ₁ := by
  rw [reactionDiffusionForm_mode1]; constructor <;> intro h <;> linarith
/-- Spectral synthesis map from isometric `H¹`-coordinates `c ∈ ℝ²` to smooth mixed-BC functions
spanned by `√2 sin(π x / 2)` and `√2 sin(3 π x / 2)` on `Ω = (0, 1)`. -/
def evalMode1D (c : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : ℝ :=
  (2 * Real.sqrt 2 / Real.pi) * c 0 * Real.sin (Real.pi * x / 2) +
    (2 * Real.sqrt 2 / (3 * Real.pi)) * c 1 * Real.sin (3 * Real.pi * x / 2)
theorem evalMode1D_zero (c : EuclideanSpace ℝ (Fin 2)) : evalMode1D c 0 = 0 := by simp [evalMode1D]
theorem deriv_evalMode1D (c : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    deriv (evalMode1D c) x = Real.sqrt 2 * c 0 * Real.cos (Real.pi * x / 2) +
      Real.sqrt 2 * c 1 * Real.cos (3 * Real.pi * x / 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h1 := (hasDerivAt_sin_half Real.pi x).const_mul ((2 * Real.sqrt 2 / Real.pi) * c 0)
  have h2 := (hasDerivAt_sin_half (3 * Real.pi) x).const_mul
    ((2 * Real.sqrt 2 / (3 * Real.pi)) * c 1)
  exact ((h1.fun_add h2).congr_deriv (by field_simp [hpi])).deriv
theorem deriv_evalMode1D_one (c : EuclideanSpace ℝ (Fin 2)) : deriv (evalMode1D c) 1 = 0 := by
  rw [deriv_evalMode1D]
  have hc3 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  simp [mul_one, Real.cos_pi_div_two, hc3]
theorem inner_eq_reactionDiffusionStiffness (c d : EuclideanSpace ℝ (Fin 2)) :
    ⟪c, d⟫_ℝ = reactionDiffusionStiffness (evalMode1D c) (evalMode1D d) := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  unfold reactionDiffusionStiffness; simp_rw [deriv_evalMode1D]
  rw [(mode_bilinear _ _ _ _).2, inner_fin2]
  calc c 0 * d 0 + c 1 * d 1 = (Real.sqrt 2 * Real.sqrt 2 / 2) * (c 0 * d 0 + c 1 * d 1) := by
        rw [hsq2]; ring
    _ = _ := by ring
/-- Diagonal `L²(0, 1)` mass embedding `c ↦ ((2 / π) c₀, (2 / (3 π)) c₁)` on the 2-mode space. -/
def reactionDiffusionEmbed : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj 0).smulRight ((2 / Real.pi) • EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj 1).smulRight ((2 / (3 * Real.pi)) • EuclideanSpace.single 1 1)
private lemma reactionDiffusionEmbed_coords (c : E2) :
    reactionDiffusionEmbed c 0 = (2 / Real.pi) * c 0 ∧
      reactionDiffusionEmbed c 1 = (2 / (3 * Real.pi)) * c 1 := by
  constructor <;> simp [reactionDiffusionEmbed, ContinuousLinearMap.smulRight_apply, mul_comm]
theorem inner_reactionDiffusionEmbed_eq_mass (c d : EuclideanSpace ℝ (Fin 2)) :
    ⟪reactionDiffusionEmbed c, reactionDiffusionEmbed d⟫_ℝ =
      reactionDiffusionMass (evalMode1D c) (evalMode1D d) := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  unfold reactionDiffusionMass evalMode1D
  rw [(mode_bilinear _ _ _ _).1, inner_fin2, (reactionDiffusionEmbed_coords c).1,
    (reactionDiffusionEmbed_coords c).2, (reactionDiffusionEmbed_coords d).1,
    (reactionDiffusionEmbed_coords d).2]
  calc 2 / Real.pi * c 0 * (2 / Real.pi * d 0) + 2 / (3 * Real.pi) * c 1 * (2 / (3 * Real.pi) * d 1)
      = 2 * (Real.sqrt 2 * Real.sqrt 2) / Real.pi ^ 2 * (c 0 * d 0) +
          2 * (Real.sqrt 2 * Real.sqrt 2) / (9 * Real.pi ^ 2) * (c 1 * d 1) := by rw [hsq2]; ring
    _ = _ := by ring
/-- Continuous linear boundary control functional representing `v ↦ v(1)` on the 2-mode space. -/
def reactionDiffusionControlDual : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (2 * Real.sqrt 2 / Real.pi) • EuclideanSpace.proj 0 -
    (2 * Real.sqrt 2 / (3 * Real.pi)) • EuclideanSpace.proj 1
theorem reactionDiffusionControlDual_eq_boundaryControl (c : EuclideanSpace ℝ (Fin 2)) :
    reactionDiffusionControlDual c = reactionDiffusionBoundaryControl (evalMode1D c) := by
  have hs3 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [reactionDiffusionControlDual, reactionDiffusionBoundaryControl, evalMode1D,
    show Real.pi * 1 / 2 = Real.pi / 2 by ring, show 3 * Real.pi * 1 / 2 = 3 * Real.pi / 2 by ring,
    Real.sin_pi_div_two, hs3]; simp; ring
private lemma norm_reactionDiffusionEmbed_le (c : E2) :
    ‖reactionDiffusionEmbed c‖ ≤ (2 / Real.pi) * ‖c‖ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity) ?_
  rw [mul_pow, norm_sq_fin2, norm_sq_fin2, (reactionDiffusionEmbed_coords c).1,
    (reactionDiffusionEmbed_coords c).2]
  have hle : (2 / (3 * Real.pi)) ^ 2 ≤ (2 / Real.pi) ^ 2 :=
    pow_le_pow_left₀ (by positivity) ((div_le_div_iff₀ (by positivity) hpi).mpr (by linarith)) 2
  nlinarith [sq_nonneg (c 1)]
/-- Weakly coercive (Gårding) discrete `WeaklyCoerciveParabolicOcp` (`τ = 1 / 100`, `σ₁ = 1`,
`σ₂ = 0`, `δ = μ₁`, `α_LB = 1`) for the 2-mode Section 5.1 reaction–diffusion problem. -/
def reactionDiffusionWeakOcp (μ₁ : ℝ) (hμ₁ : 0 ≤ μ₁) (lam : ℝ) (hlam : 0 < lam) :
    WeaklyCoerciveParabolicOcp (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) 1 where
  embed := reactionDiffusionEmbed
  obs := reactionDiffusionEmbed
  cD := 2 / Real.pi
  hC_D_nonneg := div_nonneg zero_le_two Real.pi_pos.le
  hobs_le_C_D := norm_reactionDiffusionEmbed_le
  hobs_le_embed := fun _ ↦ le_rfl
  a := (ContinuousLinearMap.id ℝ E2).gelfandDual -
    μ₁ • (reactionDiffusionEmbed.gelfandDual.comp reactionDiffusionEmbed)
  δ := μ₁
  hδ_nonneg := hμ₁
  αLB := 1
  hαLB_pos := zero_lt_one
  ha_garding := fun v ↦ by
    simp only [one_mul, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq, smul_eq_mul]
    linarith
  b := fun _ ↦ reactionDiffusionControlDual
  τ := 1 / 100
  hτ_pos := by norm_num
  σ₁ := 1
  hσ₁_nonneg := zero_le_one
  σ₂ := 0
  hσ₂_nonneg := le_rfl
  lam := lam
  hlam_pos := hlam
theorem reactionDiffusionWeakOcp_a_eq {μ₁ : ℝ} (hμ₁ : 0 ≤ μ₁) {lam : ℝ} (hlam : 0 < lam)
    (w v : EuclideanSpace ℝ (Fin 2)) :
    (reactionDiffusionWeakOcp μ₁ hμ₁ lam hlam).a w v =
      reactionDiffusionForm μ₁ (evalMode1D w) (evalMode1D v) := by
  dsimp only [reactionDiffusionWeakOcp]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [inner_eq_reactionDiffusionStiffness, inner_reactionDiffusionEmbed_eq_mass]
  rfl
/-- Base shifted coercive `ParabolicOcp` (`τ = 1 / 100`, `σ₁_max = exp(2 μ₁ K / 100)`, `σ₂ = 0`)
for the 2-mode Section 5.1 reaction–diffusion problem. -/
def reactionDiffusionShiftedOcp (μ₁ lam : ℝ) (hlam : 0 < lam) (K : ℕ) :
    ParabolicOcp (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) 1 :=
  { embed := reactionDiffusionEmbed, obs := reactionDiffusionEmbed, a := innerSL ℝ, αLB := 1
    hαLB_pos := zero_lt_one
    ha_coercive := fun v ↦ by rw [one_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]
    hobs_le_embed := fun _ ↦ le_rfl, cD := 2 / Real.pi
    hC_D_nonneg := div_nonneg zero_le_two Real.pi_pos.le
    hobs_le_C_D := norm_reactionDiffusionEmbed_le, b := fun _ ↦ reactionDiffusionControlDual
    τ := 1 / 100, hτ_pos := by norm_num
    σ₁ := Real.exp (2 * μ₁ * ((K : ℝ) * (1 / 100 : ℝ))), hσ₁_nonneg := (Real.exp_pos _).le
    σ₂ := 0, hσ₂_nonneg := le_rfl, lam := lam, hlam_pos := hlam }
/-- Exponentially transformed coercive `TimeVaryingParabolicOcp` (`τ = 1 / 100`, `σ₁ = 1`,
`σ₂ = 0`) on the 2-mode mixed-BC reaction–diffusion space for `0 ≤ μ₁` and `0 < lam`. -/
def reactionDiffusionTvOcp (μ₁ : ℝ) (hμ₁ : 0 ≤ μ₁) (lam : ℝ) (hlam : 0 < lam) (K : ℕ) :
    TimeVaryingParabolicOcp (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) 1 K :=
  (reactionDiffusionWeakOcp μ₁ hμ₁ lam hlam).toTimeVaryingParabolicOcp K
theorem reactionDiffusionTvOcp_base_components (μ₁ : ℝ) (hμ₁ : 0 ≤ μ₁) (lam : ℝ) (hlam : 0 < lam)
    (K : ℕ) :
    let B := (reactionDiffusionTvOcp μ₁ hμ₁ lam hlam K).base
    let S := reactionDiffusionShiftedOcp μ₁ lam hlam K
    B.embed = S.embed ∧ B.obs = S.obs ∧ B.a = S.a ∧ B.τ = S.τ ∧
      B.σ₁ = S.σ₁ ∧ B.σ₂ = S.σ₂ ∧ B.lam = S.lam := by
  dsimp only [reactionDiffusionTvOcp]
  simp only [WeaklyCoerciveParabolicOcp.toTimeVaryingParabolicOcp_base,
    WeaklyCoerciveParabolicOcp.toParabolicOcp_embed, WeaklyCoerciveParabolicOcp.toParabolicOcp_obs,
    WeaklyCoerciveParabolicOcp.toParabolicOcp_a, WeaklyCoerciveParabolicOcp.shiftedForm_def,
    WeaklyCoerciveParabolicOcp.toParabolicOcp_τ, WeaklyCoerciveParabolicOcp.toParabolicOcp_σ₁,
    WeaklyCoerciveParabolicOcp.toParabolicOcp_σ₂, WeaklyCoerciveParabolicOcp.toParabolicOcp_lam,
    reactionDiffusionWeakOcp, reactionDiffusionShiftedOcp, mul_zero, true_and, and_true]
  refine ⟨?_, ?_⟩
  · ext w v
    simp only [ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.id_apply, sub_add_cancel]
    change ⟪w, v⟫_ℝ = innerSL ℝ w v
    rw [innerSL_apply_apply]
  · ring_nf
/-- Continuous space-time `ContinuousParabolicOcp` (`δ = μ₁`, `αe = 1`) for the 2-mode
Section 5.1 reaction–diffusion problem on `Ω = (0, 1)`. -/
def reactionDiffusionContOcp (μ₁ : ℝ) (hμ₁ : 0 ≤ μ₁) (σ₁ σ₂ lam : ℝ) (hσ₁ : 0 ≤ σ₁)
    (hσ₂ : 0 ≤ σ₂) (hlam : 0 < lam) :
    ContinuousParabolicOcp (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) 1 where
  embed := reactionDiffusionEmbed
  obs := reactionDiffusionEmbed
  obsH := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  hobs_eq := rfl
  hobsH_le := fun _ ↦ le_rfl
  a := (ContinuousLinearMap.id ℝ E2).gelfandDual -
    μ₁ • (reactionDiffusionEmbed.gelfandDual.comp reactionDiffusionEmbed)
  δ := μ₁
  hδ_nonneg := hμ₁
  αe := 1
  hα_pos := zero_lt_one
  ha_garding := fun v ↦ by
    simp only [one_mul, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq, smul_eq_mul]
    linarith
  b := fun _ ↦ reactionDiffusionControlDual
  σ₁ := σ₁
  hσ₁_nonneg := hσ₁
  σ₂ := σ₂
  hσ₂_nonneg := hσ₂
  lam := lam
  hlam_pos := hlam
theorem reactionDiffusionContOcp_a_eq {μ₁ : ℝ} (hμ₁ : 0 ≤ μ₁) {σ₁ σ₂ lam : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hlam : 0 < lam) (w v : EuclideanSpace ℝ (Fin 2)) :
    (reactionDiffusionContOcp μ₁ hμ₁ σ₁ σ₂ lam hσ₁ hσ₂ hlam).a w v =
      reactionDiffusionForm μ₁ (evalMode1D w) (evalMode1D v) := by
  dsimp only [reactionDiffusionContOcp]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [inner_eq_reactionDiffusionStiffness, inner_reactionDiffusionEmbed_eq_mass]
  rfl
/-- One-dimensional reduced basis subspace `Y_N = ℝ ∙ e₀` inside `Y = EuclideanSpace ℝ (Fin 2)`. -/
def mode0Subspace : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))
theorem finrank_stateSpace2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
  finrank_euclideanSpace_fin
theorem finrank_mode0Subspace : Module.finrank ℝ mode0Subspace = 1 := by
  refine finrank_span_singleton fun h0 ↦ ?_
  have h1 := congr_arg (fun v : E2 ↦ v.ofLp 0) h0; simp at h1
theorem isCoercive_reactionDiffusionMass_mode0 (μ₁ lam : ℝ) (hlam : 0 < lam) (K : ℕ) :
    IsCoercive ((reactionDiffusionShiftedOcp μ₁ lam hlam K).massBilin.bilinearComp
      mode0Subspace.subtypeL mode0Subspace.subtypeL) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨(2 / Real.pi) ^ 2, by positivity, fun x ↦ ?_⟩
  have hv : (x : E2) ∈ ℝ ∙ (EuclideanSpace.single 0 1 : E2) := x.2
  rw [Submodule.mem_span_singleton] at hv; obtain ⟨s, hs⟩ := hv
  let u : E2 := s • EuclideanSpace.single 0 1
  have hu : u 0 = s ∧ u 1 = 0 := by simp [u]
  rw [mul_assoc, ← sq, show ‖x‖ = ‖u‖ by simp [u, hs], ContinuousLinearMap.bilinearComp_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype, ParabolicOcp.massBilin_apply,
    ParabolicOcp.mass_def, ← hs]
  dsimp [reactionDiffusionShiftedOcp]
  rw [real_inner_self_eq_norm_sq, norm_sq_fin2, norm_sq_fin2, (reactionDiffusionEmbed_coords u).1,
    (reactionDiffusionEmbed_coords u).2, hu.1, hu.2]; nlinarith
theorem isCoercive_reactionDiffusionWeakMass_mode0 (μ₁ : ℝ) (hμ₁ : 0 ≤ μ₁) (lam : ℝ)
    (hlam : 0 < lam) (K : ℕ) :
    IsCoercive (((reactionDiffusionWeakOcp μ₁ hμ₁ lam hlam).toTimeVaryingParabolicOcp
      K).base.massBilin.bilinearComp mode0Subspace.subtypeL mode0Subspace.subtypeL) := by
  have heq :
      (((reactionDiffusionWeakOcp μ₁ hμ₁ lam hlam).toTimeVaryingParabolicOcp
        K).base.massBilin.bilinearComp mode0Subspace.subtypeL mode0Subspace.subtypeL) =
        ((reactionDiffusionShiftedOcp μ₁ lam hlam K).massBilin.bilinearComp
          mode0Subspace.subtypeL mode0Subspace.subtypeL) := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp [ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL,
      ParabolicOcp.massBilin_apply, ParabolicOcp.mass_def,
      WeaklyCoerciveParabolicOcp.toTimeVaryingParabolicOcp_base,
      WeaklyCoerciveParabolicOcp.toParabolicOcp_embed, reactionDiffusionWeakOcp,
      reactionDiffusionShiftedOcp]
  rw [heq]
  exact isCoercive_reactionDiffusionMass_mode0 μ₁ lam hlam K

/-! ### 3. Two-Dimensional Welding Convection–Diffusion Process on `Ω = (0, 5) × (0, 1)` -/

/-- Péclet convective velocity `Pe = 3.65` in Section 5.2 (`L1570`). -/
def weldingPe : ℝ := 365 / 100
/-- Implicit Euler time step `τ = 0.02` in Section 5.2 (`L1570`). -/
def weldingTau : ℝ := 1 / 50
/-- Multi-step control horizon step count `n = 5` (`L1649`). -/
def weldingMultiStepN : ℕ := 5
/-- Control horizon duration `τ_con = n * τ` (`L1649`). -/
def weldingControlHorizon : ℝ := weldingMultiStepN * weldingTau
theorem weldingControlHorizon_eq : weldingControlHorizon = 1 / 10 := by
  unfold weldingControlHorizon weldingMultiStepN weldingTau; norm_num
/-- Gaussian laser heat flux distribution `q(x)` centered at `x^T = (3.5, 1)` (`eq. (98)`). -/
def weldingTorchSource (x : ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * Real.exp (-(1 / 2) * ((x.1 - 7 / 2) ^ 2 + (x.2 - 1) ^ 2))
theorem weldingTorchSource_pos (x : ℝ × ℝ) : 0 < weldingTorchSource x :=
  mul_pos (div_pos zero_lt_one (mul_pos zero_lt_two Real.pi_pos)) (Real.exp_pos _)
/-- Area `|Ω_s|` of the measurement subdomain `Ω_s = [1.42, 1.58] × [0.47, 0.53]` (`L1649`). -/
def weldingObsArea : ℝ := (158 / 100 - 142 / 100) * (53 / 100 - 47 / 100)
theorem weldingObsArea_eq : weldingObsArea = 96 / 10000 := by unfold weldingObsArea; norm_num
/-- Average temperature output `s(v) = |Ω_s|⁻¹ ∫_{1.42}^{1.58} ∫_{0.47}^{0.53} v(x₁, x₂) dx₂ dx₁`.
-/
def weldingOutput (v : ℝ × ℝ → ℝ) : ℝ :=
  weldingObsArea⁻¹ *
    ∫ x₁ in (142 / 100 : ℝ)..(158 / 100), ∫ x₂ in (47 / 100 : ℝ)..(53 / 100), v (x₁, x₂)
theorem weldingOutput_const (c : ℝ) : weldingOutput (fun _ ↦ c) = c := by
  rw [weldingOutput, weldingObsArea_eq]; simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring
theorem weldingOutput_const_one : weldingOutput (fun _ ↦ 1) = 1 := weldingOutput_const 1
/-- Laser power box-constraint set `U_ad = {u | 0 ≤ u^k ≤ 80}` (`L1655`). -/
def weldingControlBox (K : ℕ) : Set (Fin K → EuclideanSpace ℝ (Fin 1)) :=
  admissibleSet 0 (fun _ ↦ EuclideanSpace.single 0 80)
@[simp, grind =]
theorem mem_weldingControlBox_iff {K : ℕ} (u : Fin K → EuclideanSpace ℝ (Fin 1)) :
    u ∈ weldingControlBox K ↔ ∀ k, 0 ≤ u k 0 ∧ u k 0 ≤ 80 := by
  rw [weldingControlBox, mem_admissibleSet_iff]
  refine ⟨fun h k ↦ by simpa [PiLp.single_apply] using h k 0, fun h k i ↦ ?_⟩
  fin_cases i; simpa [PiLp.single_apply] using h k
theorem nonempty_weldingControlBox (K : ℕ) : (weldingControlBox K).Nonempty := ⟨0, by simp⟩
theorem isClosed_weldingControlBox (K : ℕ) : IsClosed (weldingControlBox K) :=
  isClosed_admissibleSet _ _
theorem convex_weldingControlBox (K : ℕ) : Convex ℝ (weldingControlBox K) :=
  convex_admissibleSet _ _
/-- Symmetric diffusive part `∫_Ω ∇u · ∇v dx` on `Ω = (0, 5) × (0, 1)`. -/
def weldingDiffusiveForm (u v : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x₁ in (0 : ℝ)..5, ∫ x₂ in (0 : ℝ)..1,
    (deriv (fun s ↦ u (s, x₂)) x₁ * deriv (fun s ↦ v (s, x₂)) x₁ +
      deriv (fun s ↦ u (x₁, s)) x₂ * deriv (fun s ↦ v (x₁, s)) x₂)
/-- Convective part `∫_Ω v (vel₁ ∂_{x₁} u) dx` on `Ω = (0, 5) × (0, 1)`. -/
def weldingConvectiveForm (vel₁ : ℝ) (u v : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x₁ in (0 : ℝ)..5, ∫ x₂ in (0 : ℝ)..1, v (x₁, x₂) * (vel₁ * deriv (fun s ↦ u (s, x₂)) x₁)
/-- Parametrized 2D convection–diffusion bilinear form `a(u, v; μ₁)` on `Ω = (0, 5) × (0, 1)`. -/
def weldingForm (vel₁ μ₁ : ℝ) (u v : ℝ × ℝ → ℝ) : ℝ :=
  μ₁ * (∫ x₁ in (0 : ℝ)..5, ∫ x₂ in (0 : ℝ)..1,
      (deriv (fun s ↦ u (s, x₂)) x₁ * deriv (fun s ↦ v (s, x₂)) x₁ +
        deriv (fun s ↦ u (x₁, s)) x₂ * deriv (fun s ↦ v (x₁, s)) x₂)) +
    ∫ x₁ in (0 : ℝ)..5, ∫ x₂ in (0 : ℝ)..1, v (x₁, x₂) * (vel₁ * deriv (fun s ↦ u (s, x₂)) x₁)
theorem weldingForm_affine (vel₁ μ₁ : ℝ) (u v : ℝ × ℝ → ℝ) :
    weldingForm vel₁ μ₁ u v =
      μ₁ * weldingDiffusiveForm u v + 1 * weldingConvectiveForm vel₁ u v := by
  unfold weldingForm weldingDiffusiveForm weldingConvectiveForm; ring
/-- Reference `Y`-inner product `(u, v)_Y = (1 / 2) * (a(u, v; 1) + a(v, u; 1))` (`L1576`). -/
def weldingRefInner (vel₁ : ℝ) (u v : ℝ × ℝ → ℝ) : ℝ :=
  (1 / 2) * (weldingForm vel₁ 1 u v + weldingForm vel₁ 1 v u)
theorem weldingRefInner_self (vel₁ : ℝ) (u : ℝ × ℝ → ℝ) :
    weldingRefInner vel₁ u u = weldingForm vel₁ 1 u u := by unfold weldingRefInner; ring
/-- Integration-by-parts identity along `x₁ ∈ (0, 5)` for the inflow convective slice (`u(5,x₂)=0`).
-/
theorem welding_convective_slice_eq {u : ℝ × ℝ → ℝ} {x₂ : ℝ}
    (hu : ContDiff ℝ 1 (fun s : ℝ ↦ u (s, x₂))) (hD : u (5, x₂) = 0) :
    (∫ x₁ in (0 : ℝ)..5, u (x₁, x₂) * (-weldingPe * deriv (fun s ↦ u (s, x₂)) x₁)) =
      (weldingPe / 2) * (u (0, x₂)) ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ -(weldingPe / 2) * (u (s, x₂)) ^ 2
  have hd : ∀ x₁ ∈ Set.uIcc (0 : ℝ) 5,
      HasDerivAt g (u (x₁, x₂) * (-weldingPe * deriv (fun s ↦ u (s, x₂)) x₁)) x₁ := fun x₁ _ ↦ by
    have hu_d := ((hu.differentiable one_ne_zero) x₁).hasDerivAt
    exact ((hu_d.pow 2).const_mul (-(weldingPe / 2))).congr_deriv (by push_cast; ring)
  have hcont : Continuous (fun x₁ : ℝ ↦
      u (x₁, x₂) * (-weldingPe * deriv (fun s ↦ u (s, x₂)) x₁)) :=
    hu.continuous.mul (continuous_const.mul (hu.continuous_deriv le_rfl))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 5)]
  dsimp only [g]; rw [hD]; ring
theorem welding_convective_slice_nonneg {u : ℝ × ℝ → ℝ} {x₂ : ℝ}
    (hu : ContDiff ℝ 1 (fun s : ℝ ↦ u (s, x₂))) (hD : u (5, x₂) = 0) :
    0 ≤ ∫ x₁ in (0 : ℝ)..5, u (x₁, x₂) * (-weldingPe * deriv (fun s ↦ u (s, x₂)) x₁) := by
  rw [welding_convective_slice_eq hu hD]; unfold weldingPe; positivity
private lemma deriv_slice_fst_eq_fderiv {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (p : ℝ × ℝ) :
    deriv (fun s : ℝ ↦ u (s, p.2)) p.1 = fderiv ℝ u p (1, 0) := by
  have hg : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (((hu.differentiable one_ne_zero) p).hasFDerivAt.comp_hasDerivAt p.1 hg).deriv
/-- Coercivity lower bound `0 < min(μ₁, 1)` and `min(μ₁, 1) * a(u, u; 1) ≤ a(u, u; μ₁)` (`L1576`).
-/
theorem weldingForm_coercive_min {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hD : ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, u (5, x₂) = 0) {μ₁ : ℝ} (hμ₁ : 0 < μ₁) :
    0 < min μ₁ 1 ∧
      min μ₁ 1 * weldingForm (-weldingPe) 1 u u ≤ weldingForm (-weldingPe) μ₁ u u := by
  refine ⟨lt_min hμ₁ zero_lt_one, ?_⟩
  have hdiff_nn : 0 ≤ weldingDiffusiveForm u u :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) fun _ ↦
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ ↦
        add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hconv_nn : 0 ≤ weldingConvectiveForm (-weldingPe) u u := by
    unfold weldingConvectiveForm
    let F : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ u (x₁, x₂) * (-weldingPe * deriv (fun s ↦ u (s, x₂)) x₁)
    have hcontF : Continuous F.uncurry := by
      have heq : F.uncurry = fun p : ℝ × ℝ ↦ u p * (-weldingPe * fderiv ℝ u p (1, 0)) := by
        ext p; simp [F, Function.uncurry, deriv_slice_fst_eq_fderiv hu p]
      rw [heq]
      exact hu.continuous.mul (continuous_const.mul ((ContinuousLinearMap.apply ℝ ℝ
        (1, 0)).continuous.comp (hu.continuous_fderiv one_ne_zero)))
    have hint : MeasureTheory.IntegrableOn F.uncurry (Set.uIoc 0 5 ×ˢ Set.uIoc 0 1) :=
      (hcontF.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
    change 0 ≤ ∫ x₁ in (0 : ℝ)..5, ∫ x₂ in (0 : ℝ)..1, F x₁ x₂
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hint]
    exact intervalIntegral.integral_nonneg zero_le_one fun x₂ hx₂ ↦
      welding_convective_slice_nonneg (hu.comp (contDiff_id.prodMk contDiff_const)) (hD x₂ hx₂)
  rw [weldingForm_affine, weldingForm_affine, one_mul, one_mul]
  linarith [mul_le_mul_of_nonneg_right (min_le_left μ₁ 1) hdiff_nn,
    mul_le_mul_of_nonneg_right (min_le_right μ₁ 1) hconv_nn]
/-- Smooth 2D temperature mode satisfying `u = 0` on `Γ_D = {5} × [0, 1]`. -/
def weldingTestMode (x : ℝ × ℝ) : ℝ := Real.cos (Real.pi * x.1 / 10) * Real.cos (Real.pi * x.2)
theorem contDiff_weldingTestMode : ContDiff ℝ 1 weldingTestMode := by
  unfold weldingTestMode; fun_prop
theorem weldingTestMode_dirichlet (x₂ : ℝ) : weldingTestMode (5, x₂) = 0 := by
  rw [weldingTestMode, show Real.pi * 5 / 10 = Real.pi / 2 by ring, Real.cos_pi_div_two, zero_mul]
theorem weldingTestMode_coercive {μ₁ : ℝ} (hμ₁ : 0 < μ₁) :
    0 < min μ₁ 1 ∧ min μ₁ 1 * weldingForm (-weldingPe) 1 weldingTestMode weldingTestMode ≤
      weldingForm (-weldingPe) μ₁ weldingTestMode weldingTestMode :=
  weldingForm_coercive_min contDiff_weldingTestMode (fun x₂ _ ↦ weldingTestMode_dirichlet x₂) hμ₁

/-! ### 4. Joint Main-Theorem Hypothesis Inhabitation (`dim Y = 2`, `dim Y_N = 1`) -/

/-- Quadratic scaling `r ↦ c * r ^ 2` (`0 < c`) belongs to class `𝓚_∞`. -/
theorem isClassKInf_mul_sq {c : ℝ} (hc : 0 < c) : ODE.IsClassKInf (fun r : ℝ ↦ c * r ^ 2) :=
  (ODE.isClassKInf_pow (by decide : (2 : ℕ) ≠ 0)).const_mul hc
/-- Concrete 2D Hilbert-space `ParabolicOcp` (`dim Y = 2`, `m = 1`, active control `b₀ = proj₀`,
`τ = 1`, `σ₁ = 2`, `σ₂ = 0`, `lam = 1`) used for joint main-theorem non-vacuity verification. -/
def modelParabolicOcp :
    ParabolicOcp (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) 1 :=
  { embed := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    obs := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    a := innerSL ℝ, αLB := 1, hαLB_pos := zero_lt_one
    ha_coercive := fun v ↦ by rw [one_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]
    hobs_le_embed := fun _ ↦ le_rfl, cD := 1, hC_D_nonneg := zero_le_one
    hobs_le_C_D := fun v ↦ by simp, b := fun _ ↦ EuclideanSpace.proj 0
    τ := 1, hτ_pos := zero_lt_one, σ₁ := 2, hσ₁_nonneg := zero_le_two
    σ₂ := 0, hσ₂_nonneg := le_rfl, lam := 1, hlam_pos := zero_lt_one }
theorem isCoercive_modelMass_mode0 :
    IsCoercive (modelParabolicOcp.massBilin.bilinearComp
      mode0Subspace.subtypeL mode0Subspace.subtypeL) := by
  refine ⟨1, zero_lt_one, fun ⟨v, _⟩ ↦ ?_⟩
  simp [ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL,
    ParabolicOcp.massBilin_apply, modelParabolicOcp, sq]
/-- Non-zero initial state `-e₀ + e₁` with non-zero component outside `mode0Subspace`. -/
def modelOffSubspaceInit : EuclideanSpace ℝ (Fin 2) :=
  -EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
theorem modelOffSubspaceInit_not_mem : modelOffSubspaceInit ∉ mode0Subspace := by
  rw [mode0Subspace, Submodule.mem_span_singleton]; rintro ⟨s, hs⟩
  have h1 := congr_arg (fun v : E2 ↦ v.ofLp 1) hs; simp [modelOffSubspaceInit] at h1
/-- Non-zero initial state `-e₀` generating an active positive control sequence in `[0, 80]`. -/
def modelReducedInit : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single 0 1
theorem modelReducedInit_ne_zero : modelReducedInit ≠ 0 := by
  intro h0; have h1 := congr_arg (fun v : E2 ↦ v.ofLp 0) h0; simp [modelReducedInit] at h1
@[simp] private lemma windowState_zero (i K : ℕ) :
    windowState (0 : ℕ → E2) i K = 0 := by ext k; simp
@[simp] private lemma windowControl_zero (i K : ℕ) :
    windowControl (0 : ℕ → E1) i K = 0 := by ext k; simp
private lemma model_stateStep_eq (y : E2) (u : E1) :
    modelParabolicOcp.stateStep y u = (1 / 2 : ℝ) • y + (u 0 / 2) • EuclideanSpace.single 0 1 := by
  symm; refine modelParabolicOcp.eq_stateStep fun φ ↦ ?_
  let z : E2 := (1 / 2 : ℝ) • y + (u 0 / 2) • EuclideanSpace.single 0 1
  rw [ParabolicOcp.mass_def, ParabolicOcp.controlForm_def, Fin.sum_univ_one]
  dsimp [modelParabolicOcp]; rw [innerSL_apply_apply, inner_fin2, inner_fin2]
  have hz : z 0 = (1 / 2) * y 0 + u 0 / 2 ∧ z 1 = (1 / 2) * y 1 := by simp [z]
  have hzy : (z - y) 0 = z 0 - y 0 ∧ (z - y) 1 = z 1 - y 1 := ⟨rfl, rfl⟩
  rw [hzy.1, hzy.2, hz.1, hz.2]; ring
private def modelOptControl1 (y₀ : E2) : Fin 1 → E1 := fun _ ↦ EuclideanSpace.single 0 (-y₀ 0 / 3)
private def modelNextState (y₀ : E2) : E2 :=
  (1 / 2 : ℝ) • y₀ + (-y₀ 0 / 6) • EuclideanSpace.single 0 1
private lemma modelNextState_coords (y₀ : E2) :
    modelNextState y₀ 0 = y₀ 0 / 3 ∧ modelNextState y₀ 1 = y₀ 1 / 2 :=
  ⟨by simp [modelNextState]; ring, by simp [modelNextState]; ring⟩
private def modelOptAdjoint1 (y₀ : E2) : Fin 1 → E2 := fun _ ↦ -modelNextState y₀
private lemma model_stateTrajectory_one_succ (y₀ : E2) :
    modelParabolicOcp.stateTrajectory y₀ (modelOptControl1 y₀) 1 = modelNextState y₀ := by
  change modelParabolicOcp.stateTrajectory y₀ (modelOptControl1 y₀) (0 : Fin 1).succ = _
  rw [modelParabolicOcp.stateTrajectory_succ, show (0 : Fin 1).castSucc = 0 from rfl,
    modelParabolicOcp.stateTrajectory_zero, model_stateStep_eq]
  ext i; fin_cases i <;> simp [modelOptControl1, modelNextState]; ring
private lemma model_isOptimalityTriple_one {U_ad : Set (Fin 1 → E1)} (y₀ : E2)
    (hu_mem : modelOptControl1 y₀ ∈ U_ad) :
    modelParabolicOcp.IsOptimalityTriple zero_lt_one U_ad y₀ 0 0
      (modelParabolicOcp.stateTrajectory y₀ (modelOptControl1 y₀))
      (modelOptAdjoint1 y₀) (modelOptControl1 y₀) := by
  refine ⟨modelParabolicOcp.isStateSolution_stateTrajectory y₀ _, ⟨fun _ hk ↦ by omega, fun φ ↦ ?_⟩,
    hu_mem, fun _ _ ↦ ?_⟩
  · rw [Subsingleton.elim (ParabolicOcp.lastStep (zero_lt_one : 0 < 1)) 0,
      show (Fin.last 1 : Fin 2) = 1 from rfl, model_stateTrajectory_one_succ,
      ParabolicOcp.mass_def, ParabolicOcp.obsInner_def]
    change ⟪φ, -modelNextState y₀⟫_ℝ + 1 * ((innerSL ℝ) φ) (-modelNextState y₀) =
      (1 * 2 + 0) * ⟪0 - modelNextState y₀, φ⟫_ℝ
    rw [innerSL_apply_apply, zero_sub, inner_neg_right, inner_neg_left, real_inner_comm φ]; ring
  · have h0 : modelParabolicOcp.controlResidualCoeff 0 (modelOptAdjoint1 y₀)
        (modelOptControl1 y₀) = 0 := by
      ext k i; fin_cases k; fin_cases i
      simp [ParabolicOcp.controlResidualCoeff_apply, modelParabolicOcp, modelOptControl1,
        modelOptAdjoint1, modelNextState]; ring
    rw [ParabolicOcp.controlResidualCoeff_def] at h0; rw [h0, controlInner_zero_left]
private lemma model_isReducedOptimalityTriple_one {U_ad : Set (Fin 1 → E1)} {y₀ : E2}
    (hy₀ : y₀ ∈ mode0Subspace) (hu_mem : modelOptControl1 y₀ ∈ U_ad) :
    modelParabolicOcp.IsReducedOptimalityTriple mode0Subspace zero_lt_one U_ad y₀ 0 0
      (modelParabolicOcp.stateTrajectory y₀ (modelOptControl1 y₀))
      (modelOptAdjoint1 y₀) (modelOptControl1 y₀) := by
  have hfull := model_isOptimalityTriple_one y₀ hu_mem
  have hnext : modelNextState y₀ ∈ mode0Subspace := mode0Subspace.add_mem
    (mode0Subspace.smul_mem _ hy₀) (mode0Subspace.smul_mem _ (Submodule.subset_span rfl))
  refine ⟨⟨fun j ↦ ?_, fun _ _ ↦ by simp, fun k φ _ ↦ hfull.1.2 k φ⟩,
    ⟨fun k ↦ ?_, fun _ hk ↦ by omega, fun φ _ ↦ hfull.2.1.2 φ⟩, hfull.2.2⟩
  · fin_cases j
    · simpa using hy₀
    · change modelParabolicOcp.stateTrajectory y₀ (modelOptControl1 y₀) 1 ∈ mode0Subspace
      rwa [model_stateTrajectory_one_succ]
  · fin_cases k; exact mode0Subspace.neg_mem hnext
private lemma model_costFunctional_eq (y₀ : E2) :
    modelParabolicOcp.costFunctional zero_lt_one 0 0
      (modelParabolicOcp.stateTrajectory y₀ (modelOptControl1 y₀)) (modelOptControl1 y₀) =
      (1 / 6) * (y₀ 0) ^ 2 + (1 / 4) * (y₀ 1) ^ 2 := by
  rw [ParabolicOcp.costFunctional_def, Fin.sum_univ_one,
    show (0 : Fin 1).succ = (1 : Fin 2) from rfl, model_stateTrajectory_one_succ,
    controlNormSq_def, Fin.sum_univ_one, ParabolicOcp.obsInner_def]
  change (2 / 2 * 1) * ⟪modelNextState y₀ - 0, modelNextState y₀ - 0⟫_ℝ + 0 / 2 * _ +
    (1 / 2) * (1 * ‖modelOptControl1 y₀ 0 - 0‖ ^ 2) = _
  rw [sub_zero, sub_zero, real_inner_self_eq_norm_sq, norm_sq_fin2, norm_sq_fin1,
    (modelNextState_coords y₀).1, (modelNextState_coords y₀).2]
  have hu : modelOptControl1 y₀ 0 0 = -y₀ 0 / 3 := by simp [modelOptControl1]
  rw [hu]; ring
private lemma model_optimalValue_eq {U_ad : Set (Fin 1 → E1)} (hne : U_ad.Nonempty)
    (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad) (y₀ : E2)
    (hu_mem : modelOptControl1 y₀ ∈ U_ad) :
    modelParabolicOcp.optimalValue zero_lt_one hne hclosed hconv y₀ 0 0 =
      (1 / 6) * (y₀ 0) ^ 2 + (1 / 4) * (y₀ 1) ^ 2 := by
  rw [ParabolicOcp.optimalValue_def, ← modelParabolicOcp.eq_optimalTriple zero_lt_one hne hclosed
    hconv (model_isOptimalityTriple_one y₀ hu_mem), model_costFunctional_eq]
private lemma model_optimalValue_bounds (y : E2) :
    (1 / 6) * ‖y‖ ^ 2 ≤ modelParabolicOcp.optimalValue zero_lt_one Set.univ_nonempty
        isClosed_univ convex_univ y 0 0 ∧ modelParabolicOcp.optimalValue zero_lt_one
        Set.univ_nonempty isClosed_univ convex_univ y 0 0 ≤ (1 / 4) * ‖y‖ ^ 2 := by
  rw [model_optimalValue_eq Set.univ_nonempty isClosed_univ convex_univ y (Set.mem_univ _),
    norm_sq_fin2]; exact ⟨by nlinarith [sq_nonneg (y 1)], by nlinarith [sq_nonneg (y 0)]⟩
private lemma model_runningCost_ge (y : E2) (u : E1) :
    ‖y‖ ^ 2 ≤ modelParabolicOcp.runningCost 0 0 y u := by
  rw [ParabolicOcp.runningCost_def, ParabolicOcp.obsInner_def]
  change ‖y‖ ^ 2 ≤ (2 / 2 * 1) * ⟪y - 0, y - 0⟫_ℝ + (1 / 2 * 1) * ‖u - 0‖ ^ 2
  rw [sub_zero, sub_zero, real_inner_self_eq_norm_sq]; linarith [sq_nonneg ‖u‖]
/-- Horizon-`1` unconstrained truth optimal feedback on `modelParabolicOcp`. -/
abbrev modelOptFeedback : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
  modelParabolicOcp.optimalFeedback zero_lt_one Set.univ_nonempty isClosed_univ convex_univ 0 0
private lemma model_univ_step_lyapunov (y : E2) :
    modelParabolicOcp.optimalValue zero_lt_one Set.univ_nonempty isClosed_univ convex_univ
        (modelParabolicOcp.stateStep y (modelOptFeedback y)) 0 0 +
      (1 / 10 : ℝ) * modelParabolicOcp.runningCost 0 0 y (modelOptFeedback y) ≤
    modelParabolicOcp.optimalValue zero_lt_one Set.univ_nonempty isClosed_univ convex_univ
      y 0 0 := by
  have hκ : modelOptFeedback y = modelOptControl1 y 0 := by
    rw [modelOptFeedback, ParabolicOcp.optimalFeedback_def,
      ← modelParabolicOcp.eq_optimalTriple zero_lt_one Set.univ_nonempty isClosed_univ convex_univ
        (model_isOptimalityTriple_one y (Set.mem_univ _))]; rfl
  have hstep : modelParabolicOcp.stateStep y (modelOptFeedback y) = modelNextState y := by
    rw [hκ, model_stateStep_eq]; ext i; fin_cases i <;> simp [modelOptControl1, modelNextState]
    ring
  rw [hstep, model_optimalValue_eq _ _ _ (modelNextState y) (Set.mem_univ _),
    model_optimalValue_eq _ _ _ y (Set.mem_univ _), hκ,
    ParabolicOcp.runningCost_def, ParabolicOcp.obsInner_def]
  change _ + (1 / 10) * ((2 / 2 * 1) * ⟪y - 0, y - 0⟫_ℝ +
    (1 / 2 * 1) * ‖modelOptControl1 y 0 - 0‖ ^ 2) ≤ _
  rw [sub_zero, sub_zero, real_inner_self_eq_norm_sq, norm_sq_fin2, norm_sq_fin1,
    (modelNextState_coords y).1, (modelNextState_coords y).2]
  have hu : modelOptControl1 y 0 0 = -y 0 / 3 := by simp [modelOptControl1]
  rw [hu]; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
/-- **Witness 1 (`relaxedDpp_globalAsymptoticStability`)**: joint inhabitation of Proposition 1.8
on `dim Y = 2` starting at `modelOffSubspaceInit ∉ mode0Subspace`. -/
theorem witness_relaxedDpp_globalAsymptoticStability :
    let y_d : ℕ → EuclideanSpace ℝ (Fin 2) := 0; let u_d : ℕ → EuclideanSpace ℝ (Fin 1) := 0
    let V : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ z ↦
      modelParabolicOcp.optimalValue zero_lt_one Set.univ_nonempty isClosed_univ convex_univ z 0 0
    let hρ₂ := isClassKInf_mul_sq (by norm_num : (0 : ℝ) < 1 / 6)
    (ENNReal.ofReal (1 / 10 : ℝ) * modelParabolicOcp.infiniteOptimalValue Set.univ y_d u_d
          modelOffSubspaceInit ≤ ENNReal.ofReal (1 / 10 : ℝ) *
          modelParabolicOcp.closedLoopInfiniteCost modelOptFeedback y_d u_d modelOffSubspaceInit ∧
      ENNReal.ofReal (1 / 10 : ℝ) * modelParabolicOcp.closedLoopInfiniteCost modelOptFeedback y_d
          u_d modelOffSubspaceInit ≤ ENNReal.ofReal (V 0 modelOffSubspaceInit)) ∧
    (∀ k : ℕ, ‖modelParabolicOcp.closedLoopTrajectory modelOptFeedback modelOffSubspaceInit k -
          y_d k‖ ≤ Dynamics.invClassKInf (fun r ↦ (1 / 6) * r ^ 2) hρ₂
          ((1 / 4) * ‖modelOffSubspaceInit - y_d 0‖ ^ 2)) ∧
      Filter.Tendsto (fun k ↦ ‖modelParabolicOcp.closedLoopTrajectory modelOptFeedback
        modelOffSubspaceInit k - y_d k‖) Filter.atTop (nhds 0) :=
  modelParabolicOcp.relaxedDpp_globalAsymptoticStability (U_step := Set.univ)
    (κ := modelOptFeedback) (y_d := 0) (u_d := 0)
    (V := fun _ z ↦ modelParabolicOcp.optimalValue zero_lt_one Set.univ_nonempty isClosed_univ
      convex_univ z 0 0) (ω := 1 / 10)
    (ρ₁ := fun r ↦ (1 / 4) * r ^ 2) (ρ₂ := fun r ↦ (1 / 6) * r ^ 2) (ρ₃ := fun r ↦ 1 * r ^ 2)
    ⟨by norm_num, by norm_num⟩ (fun _ ↦ Set.mem_univ _)
    (isClassKInf_mul_sq (by norm_num)) (isClassKInf_mul_sq (by norm_num))
    (isClassKInf_mul_sq zero_lt_one) (fun _ y ↦ model_univ_step_lyapunov y)
    (fun _ y ↦ by simpa using (model_optimalValue_bounds y).2)
    (fun _ y ↦ by simpa using (model_optimalValue_bounds y).1)
    (fun _ y u _ ↦ by simpa using model_runningCost_ge y u) modelOffSubspaceInit
/-- **Witness 2 (`nStepRelaxedDpp_globalAsymptoticStability`)**: joint inhabitation of multi-step
relaxed DPP stability (`n = 2`) starting at `modelOffSubspaceInit ∉ mode0Subspace`. -/
theorem witness_nStepRelaxedDpp_globalAsymptoticStability :
    let y_d : ℕ → EuclideanSpace ℝ (Fin 2) := 0
    let κ₂ : ℕ → EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ y i ↦
      if i.val = 0 then modelOptFeedback y
      else modelOptFeedback (modelParabolicOcp.stateStep y (modelOptFeedback y))
    let hρ₂ := isClassKInf_mul_sq (by norm_num : (0 : ℝ) < 1 / 6)
    (∀ q : ℕ, ‖modelParabolicOcp.nStepMacroTrajectory κ₂ modelOffSubspaceInit q - y_d (q * 2)‖ ≤
        Dynamics.invClassKInf (fun r ↦ (1 / 6) * r ^ 2) hρ₂
          ((1 / 4) * ‖modelOffSubspaceInit - y_d 0‖ ^ 2)) ∧
      Filter.Tendsto (fun k ↦ ‖modelParabolicOcp.nStepClosedLoopTrajectory (by decide : 0 < 2) κ₂
        modelOffSubspaceInit k - y_d k‖) Filter.atTop (nhds 0) := by
  intro y_d κ₂ hρ₂
  let V_val : E2 → ℝ := fun z ↦
    modelParabolicOcp.optimalValue zero_lt_one Set.univ_nonempty isClosed_univ convex_univ z 0 0
  let V : ℕ → ℝ := fun q ↦ V_val (modelParabolicOcp.nStepMacroTrajectory κ₂ modelOffSubspaceInit q)
  refine modelParabolicOcp.nStepRelaxedDpp_globalAsymptoticStability (by decide : 0 < 2)
    (κ_n := κ₂) (y_d := y_d) (u_d := 0) (V := V) (y₀ := modelOffSubspaceInit) (ω := 1 / 10)
    ⟨by norm_num, by norm_num⟩ (isClassKInf_mul_sq (by norm_num)) hρ₂
    (isClassKInf_mul_sq zero_lt_one) (fun q ↦ ?_)
    (by simpa [V, V_val, y_d] using (model_optimalValue_bounds modelOffSubspaceInit).2)
    (fun q ↦ by simpa [V, V_val, y_d] using (model_optimalValue_bounds _).1)
    (fun k ↦ by simpa [y_d] using model_runningCost_ge _ _)
  intro y_q v_q
  have hv0 : v_q 0 = modelOptFeedback y_q := rfl
  have hv1 : v_q 1 = modelOptFeedback (modelParabolicOcp.stateStep y_q (modelOptFeedback y_q)) :=
    rfl
  have hy1 : modelParabolicOcp.stateTrajectory y_q v_q 1 =
      modelParabolicOcp.stateStep y_q (modelOptFeedback y_q) := by
    change modelParabolicOcp.stateTrajectory y_q v_q (0 : Fin 2).succ = _
    rw [modelParabolicOcp.stateTrajectory_succ, show (0 : Fin 2).castSucc = 0 from rfl,
      modelParabolicOcp.stateTrajectory_zero, hv0]
  have hVq1 : V (q + 1) = V_val (modelParabolicOcp.stateStep
      (modelParabolicOcp.stateStep y_q (modelOptFeedback y_q)) (v_q 1)) := by
    simp only [V, ParabolicOcp.nStepMacroTrajectory_succ]
    change V_val (modelParabolicOcp.stateTrajectory y_q v_q (1 : Fin 2).succ) = _
    rw [modelParabolicOcp.stateTrajectory_succ, show (1 : Fin 2).castSucc = 1 from rfl, hy1]
  rw [Fin.sum_univ_two, hVq1, show (0 : Fin 2).castSucc = 0 from rfl,
    modelParabolicOcp.stateTrajectory_zero, show (1 : Fin 2).castSucc = 1 from rfl, hy1, hv0, hv1]
  have hl1 := model_univ_step_lyapunov y_q
  have hl2 := model_univ_step_lyapunov (modelParabolicOcp.stateStep y_q (modelOptFeedback y_q))
  dsimp only [V_val, y_q, y_d] at hl1 hl2 ⊢; simp only [Pi.zero_apply]; linarith
private lemma model_zero_cost_bounds (y₀ : E2) :
    modelParabolicOcp.deltaOptCostUnconstrained zero_lt_one y₀ 0 (modelParabolicOcp.stateTrajectory
        y₀ (modelOptControl1 y₀)) (modelOptAdjoint1 y₀) (modelOptControl1 y₀) = 0 ∧
      modelParabolicOcp.deltaOptCostConstrained zero_lt_one y₀ 0 0
        (modelParabolicOcp.stateTrajectory y₀ (modelOptControl1 y₀))
        (modelOptAdjoint1 y₀) (modelOptControl1 y₀) = 0 := by
  set y_N := modelParabolicOcp.stateTrajectory y₀ (modelOptControl1 y₀)
  set p_N := modelOptAdjoint1 y₀; set u_N := modelOptControl1 y₀
  have hfull := model_isOptimalityTriple_one (U_ad := Set.univ) y₀ (Set.mem_univ _)
  have hry : ∀ k : Fin 1, modelParabolicOcp.stateResidual y_N u_N k = 0 := fun k ↦ by
    ext φ; rw [ParabolicOcp.stateResidual_apply, zero_apply]
    have h := hfull.1.2 k φ; have hτ : modelParabolicOcp.τ = 1 := rfl
    rw [hτ] at h ⊢; simp only [div_one, one_mul] at h ⊢; linarith
  have hrp : ∀ k : Fin 1, modelParabolicOcp.adjointResidual 0 y_N p_N k = 0 := fun k ↦ by
    fin_cases k; ext φ
    rw [Subsingleton.elim ((fun i : Fin 1 ↦ i) ⟨0, zero_lt_one⟩)
        (ParabolicOcp.lastStep zero_lt_one),
      modelParabolicOcp.adjointResidual_apply_last zero_lt_one, zero_apply]
    have h := hfull.2.1.2 φ
    have hτ : modelParabolicOcp.τ = 1 := rfl; have hσ₂ : modelParabolicOcp.σ₂ = 0 := rfl
    dsimp only [y_N, p_N] at *; rw [hτ, hσ₂] at h ⊢
    simp only [div_one, one_mul, add_zero] at h ⊢; linarith
  have hinit : modelParabolicOcp.initErrorNorm y₀ y_N = 0 := by
    simp [ParabolicOcp.initErrorNorm_def, y_N]
  have hsrn : modelParabolicOcp.stateResidualNorm y_N u_N = 0 := by
    simp [ParabolicOcp.stateResidualNorm_def, hry]
  have harn : modelParabolicOcp.adjointResidualNorm 0 y_N p_N = 0 := by
    simp [ParabolicOcp.adjointResidualNorm_def, hrp]
  have hdc : modelParabolicOcp.deltaControl y₀ 0 y_N p_N u_N = 0 := by
    simp [ParabolicOcp.deltaControl_def, ParabolicOcp.controlErrC1_def,
      ParabolicOcp.controlErrC2_def, hsrn, harn, hinit]
  have hdos : modelParabolicOcp.deltaOptState y₀ 0 y_N p_N u_N
      (ParabolicOcp.lastStep zero_lt_one) = 0 := by
    simp [ParabolicOcp.deltaOptState_def, hry, hdc, hinit]
  have huc : modelParabolicOcp.deltaOptCostUnconstrained zero_lt_one y₀ 0 y_N p_N u_N = 0 := by
    rw [ParabolicOcp.deltaOptCostUnconstrained_def]
    simp [ParabolicOcp.deltaState_def, ParabolicOcp.deltaAdjoint_def,
      ParabolicOcp.deltaOptAdjoint_def, hry, hrp, hinit, hdos]
  exact ⟨huc, by rw [ParabolicOcp.deltaOptCostConstrained_eq_unconstrained_add, huc, hdc,
    mul_zero, add_zero]⟩
private def modelModeState (i : ℕ) : E2 := -((1 / 3 : ℝ) ^ i) • EuclideanSpace.single 0 1
private lemma modelModeState_mem (i : ℕ) : modelModeState i ∈ mode0Subspace := by
  change (-((1 / 3 : ℝ) ^ i)) • (EuclideanSpace.single 0 1 : E2) ∈ mode0Subspace
  exact mode0Subspace.smul_mem _ (Submodule.subset_span (Set.mem_singleton _))
private lemma modelOptControl1_mem_weldingBox (i : ℕ) :
    modelOptControl1 (modelModeState i) ∈ weldingControlBox 1 := by
  rw [mem_weldingControlBox_iff]; intro k; fin_cases k
  have hu : modelOptControl1 (modelModeState i) 0 0 = (1 / 3 : ℝ) ^ i / 3 := by
    simp [modelOptControl1, modelModeState]
  rw [show (⟨0, zero_lt_one⟩ : Fin 1) = 0 from rfl, hu]
  have hp : (1 / 3 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨by positivity, by linarith⟩
private lemma model_step_modeState (i : ℕ) :
    modelParabolicOcp.stateStep (modelModeState i) (modelOptControl1 (modelModeState i) 0) =
      modelModeState (i + 1) := by
  rw [model_stateStep_eq]; ext j; fin_cases j <;> simp [modelModeState, modelOptControl1, pow_succ]
  ring
private lemma model_reducedOptimal_eq {U_ad : Set (Fin 1 → E1)} (hne : U_ad.Nonempty)
    (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad) {y₀ : E2} (hy₀ : y₀ ∈ mode0Subspace)
    (hu_mem : modelOptControl1 y₀ ∈ U_ad) :
    modelParabolicOcp.reducedOptimalTriple mode0Subspace isCoercive_modelMass_mode0
        zero_lt_one hne hclosed hconv y₀ 0 0 = (modelParabolicOcp.stateTrajectory y₀
        (modelOptControl1 y₀), modelOptAdjoint1 y₀, modelOptControl1 y₀) ∧
      modelParabolicOcp.reducedOptimalFeedback mode0Subspace isCoercive_modelMass_mode0
        zero_lt_one hne hclosed hconv 0 0 y₀ = modelOptControl1 y₀ 0 := by
  have htr := (modelParabolicOcp.eq_reducedOptimalTriple mode0Subspace isCoercive_modelMass_mode0
    zero_lt_one hne hclosed hconv (model_isReducedOptimalityTriple_one hy₀ hu_mem)).symm
  exact ⟨htr, by rw [ParabolicOcp.reducedOptimalFeedback_def, htr]; rfl⟩
private lemma adaptiveHorizonOrMax_one_eq (ω_min : ℝ) (ω_tilde : ℕ → ℝ) :
    adaptiveHorizonOrMax ω_min 1 ω_tilde = 1 := by
  have h1 := adaptiveHorizonOrMax_pos zero_lt_one ω_tilde (ω_min := ω_min)
  have h2 := adaptiveHorizonOrMax_le (ω_min := ω_min) 1 ω_tilde; omega
private lemma reducedOptimalFeedback_congr_one {U_ad : ∀ K : ℕ, Set (Fin K → E1)}
    (hne : ∀ K, (U_ad K).Nonempty) (hclosed : ∀ K, IsClosed (U_ad K))
    (hconv : ∀ K, Convex ℝ (U_ad K)) (i : ℕ) (y : E2) {K_i : ℕ} (hK_eq : K_i = 1) (hKi : 0 < K_i) :
    modelParabolicOcp.reducedOptimalFeedback mode0Subspace isCoercive_modelMass_mode0
        hKi (hne K_i) (hclosed K_i) (hconv K_i) (windowState 0 i K_i) (windowControl 0 i K_i) y =
      modelParabolicOcp.reducedOptimalFeedback mode0Subspace isCoercive_modelMass_mode0
        zero_lt_one (hne 1) (hclosed 1) (hconv 1) 0 0 y := by
  subst hK_eq; rw [windowState_zero, windowControl_zero]
/-- Unconstrained `alg:Adaptive_RB_MPC` feedback law on `modelParabolicOcp`. -/
abbrev modelFeedbackUC : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
  modelParabolicOcp.adaptiveRbMpcFeedbackUC mode0Subspace isCoercive_modelMass_mode0
    (1 / 10) zero_lt_one 0 0
/-- Box-constrained `alg:Adaptive_RB_MPC` feedback law on `modelParabolicOcp`. -/
abbrev modelFeedbackC : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
  modelParabolicOcp.adaptiveRbMpcFeedbackC mode0Subspace isCoercive_modelMass_mode0
    (fun _ K _ ↦ nonempty_weldingControlBox K) (fun _ K _ ↦ isClosed_weldingControlBox K)
    (fun _ K _ ↦ convex_weldingControlBox K) (1 / 10) zero_lt_one 0 0
private lemma model_closedLoop_eq (i : ℕ) :
    modelParabolicOcp.timeVaryingClosedLoop modelFeedbackUC modelReducedInit i = modelModeState i ∧
      modelParabolicOcp.timeVaryingClosedLoop modelFeedbackC modelReducedInit i =
        modelModeState i := by
  induction i with
  | zero => simp [modelModeState, modelReducedInit]
  | succ i ih =>
    constructor
    · rw [ParabolicOcp.timeVaryingClosedLoop_succ, ih.1, modelFeedbackUC,
        ParabolicOcp.adaptiveRbMpcFeedbackUC_def,
        reducedOptimalFeedback_congr_one (U_ad := fun _ ↦ Set.univ) (fun _ ↦ Set.univ_nonempty)
          (fun _ ↦ isClosed_univ) (fun _ ↦ convex_univ) i _ (adaptiveHorizonOrMax_one_eq _ _) _,
        (model_reducedOptimal_eq Set.univ_nonempty isClosed_univ convex_univ
          (modelModeState_mem i) (Set.mem_univ _)).2, model_step_modeState]
    · rw [ParabolicOcp.timeVaryingClosedLoop_succ, ih.2, modelFeedbackC,
        ParabolicOcp.adaptiveRbMpcFeedbackC_def,
        reducedOptimalFeedback_congr_one (U_ad := weldingControlBox) nonempty_weldingControlBox
          isClosed_weldingControlBox convex_weldingControlBox i _
          (adaptiveHorizonOrMax_one_eq _ _) _,
        (model_reducedOptimal_eq (nonempty_weldingControlBox 1) (isClosed_weldingControlBox 1)
          (convex_weldingControlBox 1) (modelModeState_mem i)
          (modelOptControl1_mem_weldingBox i)).2, model_step_modeState]
private lemma model_rbCandidateDegree_eq (i : ℕ) :
    modelParabolicOcp.rbCandidateDegreeUC mode0Subspace isCoercive_modelMass_mode0 0 0 i
        (modelModeState i) 1 = 8 / 57 ∧
      modelParabolicOcp.rbCandidateDegreeC mode0Subspace isCoercive_modelMass_mode0
        (fun _ K _ ↦ nonempty_weldingControlBox K) (fun _ K _ ↦ isClosed_weldingControlBox K)
        (fun _ K _ ↦ convex_weldingControlBox K) 0 0 i (modelModeState i) 1 = 8 / 57 := by
  have huc0 := model_reducedOptimal_eq Set.univ_nonempty isClosed_univ convex_univ
    (modelModeState_mem i) (Set.mem_univ _)
  have huc1 := model_reducedOptimal_eq Set.univ_nonempty isClosed_univ convex_univ
    (modelModeState_mem (i + 1)) (Set.mem_univ _)
  have hc0 := model_reducedOptimal_eq (nonempty_weldingControlBox 1) (isClosed_weldingControlBox 1)
    (convex_weldingControlBox 1) (modelModeState_mem i) (modelOptControl1_mem_weldingBox i)
  have hc1 := model_reducedOptimal_eq (nonempty_weldingControlBox 1) (isClosed_weldingControlBox 1)
    (convex_weldingControlBox 1) (modelModeState_mem (i + 1))
    (modelOptControl1_mem_weldingBox (i + 1))
  have hb0 := model_zero_cost_bounds (modelModeState i)
  have hb1 := model_zero_cost_bounds (modelModeState (i + 1))
  have hpow_ne : ((1 / 3 : ℝ) ^ i) ^ 2 ≠ 0 := by positivity
  have hm : ∀ k : ℕ, modelModeState k 0 = -((1 / 3 : ℝ) ^ k) ∧ modelModeState k 1 = 0 := fun k ↦ by
    simp [modelModeState]
  have hrc : modelParabolicOcp.runningCost 0 0 (modelModeState i)
      (modelOptControl1 (modelModeState i) 0) = (19 / 18) * ((1 / 3 : ℝ) ^ i) ^ 2 := by
    rw [ParabolicOcp.runningCost_def, ParabolicOcp.obsInner_def]
    change (2 / 2 * 1) * ⟪modelModeState i - 0, modelModeState i - 0⟫_ℝ +
      (1 / 2 * 1) * ‖modelOptControl1 (modelModeState i) 0 - 0‖ ^ 2 = _
    rw [sub_zero, sub_zero, real_inner_self_eq_norm_sq, norm_sq_fin2, norm_sq_fin1]
    have hu : modelOptControl1 (modelModeState i) 0 0 = -modelModeState i 0 / 3 := by
      simp [modelOptControl1]
    rw [hu, (hm i).1, (hm i).2]; ring
  have hj0 : modelParabolicOcp.costFunctional zero_lt_one 0 0
      (modelParabolicOcp.stateTrajectory (modelModeState i) (modelOptControl1 (modelModeState i)))
      (modelOptControl1 (modelModeState i)) = (1 / 6) * ((1 / 3 : ℝ) ^ i) ^ 2 := by
    rw [model_costFunctional_eq, (hm i).1, (hm i).2]; ring
  have hj1 : modelParabolicOcp.costFunctional zero_lt_one 0 0 (modelParabolicOcp.stateTrajectory
        (modelModeState (i + 1)) (modelOptControl1 (modelModeState (i + 1))))
      (modelOptControl1 (modelModeState (i + 1))) = (1 / 54) * ((1 / 3 : ℝ) ^ i) ^ 2 := by
    rw [model_costFunctional_eq, (hm (i + 1)).1, (hm (i + 1)).2, pow_succ]; ring
  constructor
  · rw [ParabolicOcp.rbCandidateDegreeUC_def]
    simp only [zero_lt_one, ↓reduceDIte, windowState_zero, windowControl_zero, Pi.zero_apply,
      ParabolicOcp.rbSuboptimalityDegreeUC_def, ParabolicOcp.rbSuboptimalityNumUC_def]
    rw [huc0.2, model_step_modeState, ParabolicOcp.reducedOptimalValue_def,
      ParabolicOcp.reducedOptimalValue_def, huc0.1, huc1.1, hb0.1, hb1.1, hj0, hj1, hrc]
    field_simp [hpow_ne]; ring
  · rw [ParabolicOcp.rbCandidateDegreeC_def]
    simp only [zero_lt_one, ↓reduceDIte, windowState_zero, windowControl_zero, Pi.zero_apply,
      ParabolicOcp.rbSuboptimalityDegreeC_def, ParabolicOcp.rbSuboptimalityNumC_def]
    rw [hc0.2, model_step_modeState, ParabolicOcp.reducedOptimalValue_def,
      ParabolicOcp.reducedOptimalValue_def, huc0.1, hc1.1, hb0.1, hb1.2, hj0, hj1, hrc]
    field_simp [hpow_ne]; ring
/-- **Witness 3 (`adaptiveRbMpcUC_trajectory_stability`)**: joint inhabitation of unconstrained
adaptive-horizon RB-MPC trajectory suboptimality and GAS on `dim Y = 2`, `dim Y_N = 1`. -/
theorem witness_adaptiveRbMpcUC_trajectory_stability :
    let y_d : ℕ → EuclideanSpace ℝ (Fin 2) := 0; let u_d : ℕ → EuclideanSpace ℝ (Fin 1) := 0
    let y := modelParabolicOcp.timeVaryingClosedLoop modelFeedbackUC modelReducedInit
    let u := fun i ↦ modelFeedbackUC i (y i)
    let V₀ := modelParabolicOcp.optimalValue zero_lt_one Set.univ_nonempty isClosed_univ
      convex_univ modelReducedInit (windowState y_d 0 1) (windowControl u_d 0 1)
    let hρ₂ := isClassKInf_mul_sq (by norm_num : (0 : ℝ) < 1 / 6)
    min (1 / 10 : ℝ) 1 ∈ Set.Ioc (0 : ℝ) 1 ∧
      (ENNReal.ofReal (min (1 / 10 : ℝ) 1) *
            modelParabolicOcp.infiniteOptimalValue Set.univ y_d u_d modelReducedInit ≤
          ENNReal.ofReal (min (1 / 10 : ℝ) 1) * modelParabolicOcp.infiniteCost y_d u_d y u ∧
        ENNReal.ofReal (min (1 / 10 : ℝ) 1) * modelParabolicOcp.infiniteCost y_d u_d y u ≤
          ENNReal.ofReal V₀) ∧
      (∀ k : ℕ, ‖y k - y_d k‖ ≤ Dynamics.invClassKInf (fun r ↦ (1 / 6) * r ^ 2) hρ₂
            ((1 / 4) * ‖modelReducedInit - y_d 0‖ ^ 2)) ∧
      Filter.Tendsto (fun k ↦ ‖y k - y_d k‖) Filter.atTop (nhds 0) := by
  refine modelParabolicOcp.adaptiveRbMpcUC_trajectory_stability mode0Subspace
    isCoercive_modelMass_mode0 (ω_min := 1 / 10) (by norm_num) (K_max := 1) zero_lt_one
    (y_d := 0) (u_d := 0) (y₀ := modelReducedInit) (K_sel := fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    (fun i ↦ ?_) (fun _ ↦ le_rfl)
    (isClassKInf_mul_sq (by norm_num)) (isClassKInf_mul_sq (by norm_num))
    (isClassKInf_mul_sq zero_lt_one)
    (by simpa using (model_optimalValue_bounds modelReducedInit).2)
    (fun i ↦ by simpa using (model_optimalValue_bounds _).1)
    (fun _ z v ↦ by simpa using model_runningCost_ge z v)
  change adaptiveHorizon (1 / 10) 1 _ = some 1
  rw [(model_closedLoop_eq i).1, adaptiveHorizon_eq_some_iff]
  refine ⟨le_rfl, le_rfl, ?_, fun _ _ hlt ↦ by omega⟩
  rw [(model_rbCandidateDegree_eq i).1]; norm_num
/-- **Witness 4 (`adaptiveRbMpcC_trajectory_stability`)**: joint inhabitation of box-constrained
adaptive-horizon RB-MPC trajectory suboptimality and GAS (`weldingControlBox`, `dim Y = 2`,
`dim Y_N = 1`). -/
theorem witness_adaptiveRbMpcC_trajectory_stability :
    let y_d : ℕ → EuclideanSpace ℝ (Fin 2) := 0; let u_d : ℕ → EuclideanSpace ℝ (Fin 1) := 0
    let U_step : Set (EuclideanSpace ℝ (Fin 1)) := {v | 0 ≤ v 0 ∧ v 0 ≤ 80}
    let y := modelParabolicOcp.timeVaryingClosedLoop modelFeedbackC modelReducedInit
    let u := fun i ↦ modelFeedbackC i (y i)
    let V₀ := modelParabolicOcp.optimalValue zero_lt_one (nonempty_weldingControlBox 1)
      (isClosed_weldingControlBox 1) (convex_weldingControlBox 1) modelReducedInit
      (windowState y_d 0 1) (windowControl u_d 0 1)
    let hρ₂ := isClassKInf_mul_sq (by norm_num : (0 : ℝ) < 1 / 6)
    min (1 / 10 : ℝ) 1 ∈ Set.Ioc (0 : ℝ) 1 ∧
      (ENNReal.ofReal (min (1 / 10 : ℝ) 1) *
            modelParabolicOcp.infiniteOptimalValue U_step y_d u_d modelReducedInit ≤
          ENNReal.ofReal (min (1 / 10 : ℝ) 1) * modelParabolicOcp.infiniteCost y_d u_d y u ∧
        ENNReal.ofReal (min (1 / 10 : ℝ) 1) * modelParabolicOcp.infiniteCost y_d u_d y u ≤
          ENNReal.ofReal V₀) ∧
      (∀ k : ℕ, ‖y k - y_d k‖ ≤ Dynamics.invClassKInf (fun r ↦ (1 / 6) * r ^ 2) hρ₂
            ((1 / 4) * ‖modelReducedInit - y_d 0‖ ^ 2)) ∧
      Filter.Tendsto (fun k ↦ ‖y k - y_d k‖) Filter.atTop (nhds 0) := by
  have hV_c_eq : ∀ i, modelParabolicOcp.optimalValue zero_lt_one (nonempty_weldingControlBox 1)
        (isClosed_weldingControlBox 1) (convex_weldingControlBox 1) (modelModeState i)
        (windowState 0 i 1) (windowControl 0 i 1) =
      modelParabolicOcp.optimalValue zero_lt_one Set.univ_nonempty isClosed_univ convex_univ
        (modelModeState i) 0 0 := fun i ↦ by
    rw [windowState_zero, windowControl_zero,
      model_optimalValue_eq _ _ _ (modelModeState i) (modelOptControl1_mem_weldingBox i),
      model_optimalValue_eq _ _ _ (modelModeState i) (Set.mem_univ _)]
  refine modelParabolicOcp.adaptiveRbMpcC_trajectory_stability mode0Subspace
    isCoercive_modelMass_mode0 (U_step := {v | 0 ≤ v 0 ∧ v 0 ≤ 80})
    (U_ad := fun _ K _ ↦ weldingControlBox K) (fun _ K _ ↦ nonempty_weldingControlBox K)
    (fun _ K _ ↦ isClosed_weldingControlBox K) (fun _ K _ ↦ convex_weldingControlBox K)
    (fun _ _ hK v hv ↦ (mem_weldingControlBox_iff v).mp hv ⟨0, hK⟩)
    (ω_min := 1 / 10) (by norm_num) (K_max := 1) zero_lt_one
    (y_d := 0) (u_d := 0) (y₀ := modelReducedInit) (K_sel := fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    (fun i ↦ ?_) (fun _ ↦ le_rfl)
    (isClassKInf_mul_sq (by norm_num)) (isClassKInf_mul_sq (by norm_num))
    (isClassKInf_mul_sq zero_lt_one) ?_ (fun i ↦ ?_)
    (fun _ z v _ ↦ by simpa using model_runningCost_ge z v)
  · change adaptiveHorizon (1 / 10) 1 _ = some 1
    rw [(model_closedLoop_eq i).2, adaptiveHorizon_eq_some_iff]
    refine ⟨le_rfl, le_rfl, ?_, fun _ _ hlt ↦ by omega⟩
    rw [(model_rbCandidateDegree_eq i).2]; norm_num
  · have h0 : modelReducedInit = modelModeState 0 := by simp [modelModeState, modelReducedInit]
    rw [h0, hV_c_eq 0]; simpa using (model_optimalValue_bounds (modelModeState 0)).2
  · dsimp only; rw [(model_closedLoop_eq i).2, hV_c_eq i]
    simpa using (model_optimalValue_bounds (modelModeState i)).1

/-! ### 5. Continuous and Weakly Coercive Section 4 Non-Vacuity Witnesses -/

/-- **Witness 5 (`WeaklyCoerciveParabolicOcp` & Section 4.2)**: non-vacuity instantiation of
`WeaklyCoerciveParabolicOcp` in the open-loop unstable reaction–diffusion regime (`μ₁ = 3 > π² / 4`,
`δ = 3 > 0`, `dim Y = 2`, `dim Y_N = 1`, `y₀ ∉ mode0Subspace`), verifying non-coercivity of `W.a`,
box/unconstrained control feasibility, and all three Section 4.2 error bounds. -/
theorem witness_weaklyCoercive_errorBounds :
    let W := reactionDiffusionWeakOcp 3 (by norm_num) 1 zero_lt_one
    let hm := isCoercive_reactionDiffusionWeakMass_mode0 3 (by norm_num) 1 zero_lt_one 1
    let y_d : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
    let u_d : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    let t_C := W.reconstructedOptimalTriple zero_lt_one (nonempty_weldingControlBox 1)
      (isClosed_weldingControlBox 1) (convex_weldingControlBox 1) modelOffSubspaceInit y_d u_d
    let t_NC := W.reconstructedReducedOptimalTriple mode0Subspace hm zero_lt_one
      (nonempty_weldingControlBox 1) (isClosed_weldingControlBox 1) (convex_weldingControlBox 1)
      modelOffSubspaceInit y_d u_d
    let t_hatC := W.transformedOptimalTriple zero_lt_one (nonempty_weldingControlBox 1)
      (isClosed_weldingControlBox 1) (convex_weldingControlBox 1) modelOffSubspaceInit y_d u_d
    let t_NhatC := W.transformedReducedOptimalTriple mode0Subspace hm zero_lt_one
      (nonempty_weldingControlBox 1) (isClosed_weldingControlBox 1) (convex_weldingControlBox 1)
      modelOffSubspaceInit y_d u_d
    let t_U := W.reconstructedOptimalTriple zero_lt_one Set.univ_nonempty isClosed_univ
      convex_univ modelOffSubspaceInit y_d u_d
    let t_NU := W.reconstructedReducedOptimalTriple mode0Subspace hm zero_lt_one
      Set.univ_nonempty isClosed_univ convex_univ modelOffSubspaceInit y_d u_d
    let t_hatU := W.transformedOptimalTriple zero_lt_one Set.univ_nonempty isClosed_univ
      convex_univ modelOffSubspaceInit y_d u_d
    let t_NhatU := W.transformedReducedOptimalTriple mode0Subspace hm zero_lt_one
      Set.univ_nonempty isClosed_univ convex_univ modelOffSubspaceInit y_d u_d
    (0 < W.δ ∧ reactionDiffusionForm 3 reactionDiffusionMode1 reactionDiffusionMode1 < 0 ∧
      t_C.1 0 ≠ t_NC.1 0 ∧ t_C.2.2 ∈ weldingControlBox 1 ∧ t_NC.2.2 ∈ weldingControlBox 1) ∧
    (controlNorm W.τ (t_C.2.2 - t_NC.2.2) ≤
        Real.exp (W.δ * (1 : ℝ) * W.τ) * controlNorm W.τ (t_hatC.2.2 - t_NhatC.2.2) ∧
      Real.exp (W.δ * (1 : ℝ) * W.τ) * controlNorm W.τ (t_hatC.2.2 - t_NhatC.2.2) ≤
        Real.exp (W.δ * (1 : ℝ) * W.τ) *
          (W.toTimeVaryingParabolicOcp 1).tvDeltaControl modelOffSubspaceInit
            (W.transformedDesiredState y_d) t_NhatC.1 t_NhatC.2.1 t_NhatC.2.2) ∧
    W.reconstructedOptimalValue zero_lt_one (nonempty_weldingControlBox 1)
        (isClosed_weldingControlBox 1) (convex_weldingControlBox 1)
        modelOffSubspaceInit y_d u_d -
      W.reconstructedReducedOptimalValue mode0Subspace hm zero_lt_one
        (nonempty_weldingControlBox 1) (isClosed_weldingControlBox 1) (convex_weldingControlBox 1)
        modelOffSubspaceInit y_d u_d ≤
      (W.toTimeVaryingParabolicOcp 1).tvDeltaOptCostConstrained zero_lt_one modelOffSubspaceInit
        (W.transformedDesiredState y_d) (WeaklyCoerciveParabolicOcp.expScaleControl (-W.δ) W.τ u_d)
        t_NhatC.1 t_NhatC.2.1 t_NhatC.2.2 ∧
    (controlNorm W.τ (t_U.2.2 - t_NU.2.2) ≤
        Real.exp (W.δ * (1 : ℝ) * W.τ) * controlNorm W.τ (t_hatU.2.2 - t_NhatU.2.2) ∧
      Real.exp (W.δ * (1 : ℝ) * W.τ) * controlNorm W.τ (t_hatU.2.2 - t_NhatU.2.2) ≤
        Real.exp (W.δ * (1 : ℝ) * W.τ) *
          (W.toTimeVaryingParabolicOcp 1).tvDeltaControl modelOffSubspaceInit
            (W.transformedDesiredState y_d) t_NhatU.1 t_NhatU.2.1 t_NhatU.2.2) ∧
    |W.reconstructedOptimalValue zero_lt_one Set.univ_nonempty isClosed_univ convex_univ
        modelOffSubspaceInit y_d u_d -
      W.reconstructedReducedOptimalValue mode0Subspace hm zero_lt_one Set.univ_nonempty
        isClosed_univ convex_univ modelOffSubspaceInit y_d u_d| ≤
      (W.toTimeVaryingParabolicOcp 1).tvDeltaOptCostUnconstrained zero_lt_one modelOffSubspaceInit
        (W.transformedDesiredState y_d) t_NhatU.1 t_NhatU.2.1 t_NhatU.2.2 := by
  intro W hm y_d u_d t_C t_NC t_hatC t_NhatC t_U t_NU t_hatU t_NhatU
  have hδ : 0 < W.δ := by dsimp only [W, reactionDiffusionWeakOcp]; norm_num
  have hnoncoercive :
      reactionDiffusionForm 3 reactionDiffusionMode1 reactionDiffusionMode1 < 0 := by
    rw [reactionDiffusionForm_mode1]
    have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
    linarith
  have hspecC := ((W.toTimeVaryingParabolicOcp 1).isTvOptimalityTriple_iff zero_lt_one _
    modelOffSubspaceInit (W.transformedDesiredState y_d)
    (WeaklyCoerciveParabolicOcp.expScaleControl (-W.δ) W.τ u_d) _ _ _).mp
    ((W.toTimeVaryingParabolicOcp 1).tvOptimalTriple_spec zero_lt_one
      (WeaklyCoerciveParabolicOcp.nonempty_image_expScaleControl (-W.δ) W.τ
        (nonempty_weldingControlBox 1))
      (WeaklyCoerciveParabolicOcp.isClosed_image_expScaleControl (-W.δ) W.τ
        (isClosed_weldingControlBox 1))
      (WeaklyCoerciveParabolicOcp.convex_image_expScaleControl (-W.δ) W.τ
        (convex_weldingControlBox 1))
      modelOffSubspaceInit (W.transformedDesiredState y_d)
      (WeaklyCoerciveParabolicOcp.expScaleControl (-W.δ) W.τ u_d))
  have hspecNC := ((W.toTimeVaryingParabolicOcp 1).isReducedTvOptimalityTriple_iff mode0Subspace
    zero_lt_one _ modelOffSubspaceInit (W.transformedDesiredState y_d)
    (WeaklyCoerciveParabolicOcp.expScaleControl (-W.δ) W.τ u_d) _ _ _).mp
    ((W.toTimeVaryingParabolicOcp 1).reducedTvOptimalTriple_spec mode0Subspace hm zero_lt_one
      (WeaklyCoerciveParabolicOcp.nonempty_image_expScaleControl (-W.δ) W.τ
        (nonempty_weldingControlBox 1))
      (WeaklyCoerciveParabolicOcp.isClosed_image_expScaleControl (-W.δ) W.τ
        (isClosed_weldingControlBox 1))
      (WeaklyCoerciveParabolicOcp.convex_image_expScaleControl (-W.δ) W.τ
        (convex_weldingControlBox 1))
      modelOffSubspaceInit (W.transformedDesiredState y_d)
      (WeaklyCoerciveParabolicOcp.expScaleControl (-W.δ) W.τ u_d))
  have hne_init : t_C.1 0 ≠ t_NC.1 0 := by
    dsimp only [t_C, t_NC]
    rw [WeaklyCoerciveParabolicOcp.reconstructedOptimalTriple_def,
      WeaklyCoerciveParabolicOcp.reconstructedReducedOptimalTriple_def]
    dsimp only
    rw [WeaklyCoerciveParabolicOcp.expScaleState_zero,
      WeaklyCoerciveParabolicOcp.expScaleState_zero,
      WeaklyCoerciveParabolicOcp.transformedOptimalTriple_def,
      WeaklyCoerciveParabolicOcp.transformedReducedOptimalTriple_def, hspecC.1.1]
    exact fun heq ↦ modelOffSubspaceInit_not_mem (heq ▸ hspecNC.1.1 0)
  refine ⟨⟨hδ, hnoncoercive, hne_init,
      W.reconstructedOptimalControl_mem zero_lt_one (nonempty_weldingControlBox 1)
        (isClosed_weldingControlBox 1) (convex_weldingControlBox 1) modelOffSubspaceInit y_d u_d,
      W.reconstructedReducedOptimalControl_mem mode0Subspace hm zero_lt_one
        (nonempty_weldingControlBox 1) (isClosed_weldingControlBox 1) (convex_weldingControlBox 1)
        modelOffSubspaceInit y_d u_d⟩, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_one] using W.expControlError_le_deltaControl mode0Subspace hm zero_lt_one
      (nonempty_weldingControlBox 1) (isClosed_weldingControlBox 1) (convex_weldingControlBox 1)
      modelOffSubspaceInit y_d u_d
  · exact W.reconstructedOptimalValue_sub_le_tvDeltaOptCostConstrained mode0Subspace hm zero_lt_one
      (nonempty_weldingControlBox 1) (isClosed_weldingControlBox 1) (convex_weldingControlBox 1)
      modelOffSubspaceInit y_d u_d
  · simpa only [Nat.cast_one] using W.expControlError_le_deltaControl mode0Subspace hm zero_lt_one
      Set.univ_nonempty isClosed_univ convex_univ modelOffSubspaceInit y_d u_d
  · exact W.abs_reconstructedOptimalValue_sub_le_tvDeltaOptCostUnconstrained mode0Subspace hm
      zero_lt_one Set.univ_nonempty isClosed_univ convex_univ rfl modelOffSubspaceInit y_d u_d

private lemma memLp_Ioo_const {F : Type*} [NormedAddCommGroup F] (c : F) :
    MeasureTheory.MemLp (fun _ : ℝ ↦ c) 2
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have : Fact (MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  exact MeasureTheory.memLp_const c

private def constEvolution (ι : E2 →L[ℝ] E2) (v : E2) : TauCeti.EvolutionSpace ι 0 1 :=
  TauCeti.EvolutionSpace.mk ((memLp_Ioo_const v).toLp (fun _ ↦ v)) 0
    (((TauCeti.hasWeakLineDerivOn_const (ι.gelfandDual (ι v))).congr_ae
      (by filter_upwards [(memLp_Ioo_const v).coeFn_toLp] with t ht; rw [ht])).congr_ae_deriv
      (by
        filter_upwards [MeasureTheory.Lp.coeFn_zero (StrongDual ℝ E2) 2
          (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))] with t ht
        exact ht.symm))

private lemma value_constEvolution (ι : E2 →L[ℝ] E2) (v : E2) :
    TauCeti.EvolutionSpace.value (constEvolution ι v) = (memLp_Ioo_const v).toLp (fun _ ↦ v) :=
  TauCeti.EvolutionSpace.value_mk _ _ _

private lemma timeDeriv_constEvolution (ι : E2 →L[ℝ] E2) (v : E2) :
    TauCeti.EvolutionSpace.timeDeriv (constEvolution ι v) = 0 :=
  TauCeti.EvolutionSpace.timeDeriv_mk _ _ _

private lemma toContinuousMap_constEvolution (ι : E2 →L[ℝ] E2) (v : E2) (t : Set.Icc (0 : ℝ) 1) :
    TauCeti.EvolutionSpace.toContinuousMap zero_lt_one (constEvolution ι v) t = ι v := by
  have hmap : TauCeti.EvolutionSpace.toContinuousMap zero_lt_one (constEvolution ι v) =
      ContinuousMap.const (Set.Icc (0 : ℝ) 1) (ι v) := by
    rw [TauCeti.EvolutionSpace.toContinuousMap_eq_iff]
    filter_upwards [(memLp_Ioo_const v).coeFn_toLp] with s hs
    rw [value_constEvolution, hs, ContinuousMap.const_apply]
  rw [hmap, ContinuousMap.const_apply]

private lemma reactionDiffusionCont_pi_denoms :
    1 - (2 / Real.pi) ^ 2 ≠ 0 ∧ 1 - (2 / (3 * Real.pi)) ^ 2 ≠ 0 := by
  have hlt1 : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hlt2 : 2 / (3 * Real.pi) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
  exact ⟨by nlinarith [div_pos zero_lt_two Real.pi_pos],
    by nlinarith [div_pos zero_lt_two (by positivity : 0 < 3 * Real.pi)]⟩

private lemma reactionDiffusionCont_adj_alg (p₀ φ₀ : ℝ) :
    (1 - (2 / Real.pi) ^ 2) * (φ₀ * p₀) =
      (Real.pi ^ 2 / 4 - 1) * ((2 / Real.pi) * p₀ * ((2 / Real.pi) * φ₀)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]; ring

private abbrev contExS : ContinuousParabolicOcp E2 E2 E2 1 :=
  reactionDiffusionContOcp 1 zero_le_one (Real.pi ^ 2 / 4 - 1) 1 1
    (by nlinarith [Real.pi_gt_three]) zero_le_one zero_lt_one

private abbrev contExYVal : E2 :=
  ((2 * Real.sqrt 2 / Real.pi) / (1 - (2 / Real.pi) ^ 2)) • EuclideanSpace.single 0 1 +
    (-(2 * Real.sqrt 2 / (3 * Real.pi)) / (1 - (2 / (3 * Real.pi)) ^ 2)) •
      EuclideanSpace.single 1 1

private abbrev contExPVal : E2 := (Real.pi / (2 * Real.sqrt 2)) • EuclideanSpace.single 0 1

private abbrev contExUVal : E1 := EuclideanSpace.single 0 1

private lemma contExYVal_coords :
    contExYVal 0 = (2 * Real.sqrt 2 / Real.pi) / (1 - (2 / Real.pi) ^ 2) ∧
      contExYVal 1 = -(2 * Real.sqrt 2 / (3 * Real.pi)) / (1 - (2 / (3 * Real.pi)) ^ 2) := by
  constructor <;> simp [contExYVal, neg_div]

private lemma contExPVal_coords :
    contExPVal 0 = Real.pi / (2 * Real.sqrt 2) ∧ contExPVal 1 = 0 := by
  constructor <;> simp [contExPVal]

private lemma contExS_a_apply (w v : E2) :
    contExS.a w v =
      (1 - (2 / Real.pi) ^ 2) * (w 0 * v 0) + (1 - (2 / (3 * Real.pi)) ^ 2) * (w 1 * v 1) := by
  dsimp only [contExS, reactionDiffusionContOcp]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.id_apply, smul_eq_mul, one_mul]
  rw [inner_fin2, inner_fin2, (reactionDiffusionEmbed_coords w).1,
    (reactionDiffusionEmbed_coords w).2, (reactionDiffusionEmbed_coords v).1,
    (reactionDiffusionEmbed_coords v).2]
  ring

private lemma contEx_isState :
    contExS.IsContStateSolution zero_lt_one (contExS.embed contExYVal)
      ((memLp_Ioo_const contExUVal).toLp (fun _ ↦ contExUVal))
      (constEvolution contExS.embed contExYVal) := by
  obtain ⟨hd0, hd1⟩ := reactionDiffusionCont_pi_denoms
  rw [contExS.isContStateSolution_iff]
  refine ⟨toContinuousMap_constEvolution contExS.embed contExYVal ⟨0, le_rfl, zero_le_one⟩, ?_⟩
  filter_upwards [MeasureTheory.Lp.coeFn_zero (StrongDual ℝ E2) 2
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)),
    (memLp_Ioo_const contExYVal).coeFn_toLp, (memLp_Ioo_const contExUVal).coeFn_toLp]
    with t htd hvy huv φ
  have htd0 : TauCeti.EvolutionSpace.timeDeriv (constEvolution contExS.embed contExYVal) t φ =
      0 := by
    rw [timeDeriv_constEvolution, htd]; rfl
  have hvy0 : TauCeti.EvolutionSpace.value (constEvolution contExS.embed contExYVal) t =
      contExYVal := by
    rw [value_constEvolution, hvy]
  rw [htd0, zero_add, hvy0, huv, contExS_a_apply, contExYVal_coords.1, contExYVal_coords.2,
    ContinuousParabolicOcp.controlForm_def, Fin.sum_univ_one]
  have hu0 : contExUVal 0 = 1 := by simp [contExUVal]
  have hdiv0 : (1 - (2 / Real.pi) ^ 2) *
      (((2 * Real.sqrt 2 / Real.pi) / (1 - (2 / Real.pi) ^ 2)) * φ 0) =
      (2 * Real.sqrt 2 / Real.pi) * φ 0 := by rw [← mul_assoc, mul_div_cancel₀ _ hd0]
  have hdiv1 : (1 - (2 / (3 * Real.pi)) ^ 2) *
      ((-(2 * Real.sqrt 2 / (3 * Real.pi)) / (1 - (2 / (3 * Real.pi)) ^ 2)) * φ 1) =
      -(2 * Real.sqrt 2 / (3 * Real.pi)) * φ 1 := by rw [← mul_assoc, mul_div_cancel₀ _ hd1]
  change (1 - (2 / Real.pi) ^ 2) * (_ * φ 0) + (1 - (2 / (3 * Real.pi)) ^ 2) * (_ * φ 1) =
    reactionDiffusionControlDual φ * contExUVal 0
  rw [hdiv0, hdiv1, hu0, mul_one, reactionDiffusionControlDual]
  simp; ring

private lemma contEx_isAdj :
    contExS.IsContAdjointSolution zero_lt_one (fun _ ↦ contExS.embed (contExYVal + contExPVal))
      (constEvolution contExS.embed contExYVal) (constEvolution contExS.embed contExPVal) := by
  rw [contExS.isContAdjointSolution_def, contExS.isWeightedContAdjointSolution_iff]
  refine ⟨?_, fun φ ↦ ?_⟩
  · filter_upwards [MeasureTheory.Lp.coeFn_zero (StrongDual ℝ E2) 2
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)),
      (memLp_Ioo_const contExYVal).coeFn_toLp, (memLp_Ioo_const contExPVal).coeFn_toLp]
      with t htd hvy hvp φ
    have htd0 : TauCeti.EvolutionSpace.timeDeriv (constEvolution contExS.embed contExPVal) t φ =
        0 := by
      rw [timeDeriv_constEvolution, htd]; rfl
    have hvy0 : TauCeti.EvolutionSpace.value (constEvolution contExS.embed contExYVal) t =
        contExYVal := by
      rw [value_constEvolution, hvy]
    have hvp0 : TauCeti.EvolutionSpace.value (constEvolution contExS.embed contExPVal) t =
        contExPVal := by
      rw [value_constEvolution, hvp]
    rw [htd0, neg_zero, zero_add, hvp0, hvy0, contExS_a_apply, contExPVal_coords.2, mul_zero,
      mul_zero, add_zero]
    change (1 - (2 / Real.pi) ^ 2) * (φ 0 * contExPVal 0) = (Real.pi ^ 2 / 4 - 1) *
      ⟪reactionDiffusionEmbed (contExYVal + contExPVal) - reactionDiffusionEmbed contExYVal,
        reactionDiffusionEmbed φ⟫_ℝ
    rw [← map_sub, add_sub_cancel_left, inner_fin2, (reactionDiffusionEmbed_coords contExPVal).1,
      (reactionDiffusionEmbed_coords contExPVal).2, (reactionDiffusionEmbed_coords φ).1,
      (reactionDiffusionEmbed_coords φ).2, contExPVal_coords.2, mul_zero, zero_mul, add_zero]
    exact reactionDiffusionCont_adj_alg (contExPVal 0) (φ 0)
  · rw [toContinuousMap_constEvolution contExS.embed contExPVal ⟨1, zero_le_one, le_rfl⟩,
      toContinuousMap_constEvolution contExS.embed contExYVal ⟨1, zero_le_one, le_rfl⟩]
    change ⟪reactionDiffusionEmbed φ, reactionDiffusionEmbed contExPVal⟫_ℝ =
      1 * ⟪reactionDiffusionEmbed (contExYVal + contExPVal) - reactionDiffusionEmbed contExYVal,
        reactionDiffusionEmbed φ⟫_ℝ
    rw [one_mul, ← map_sub, add_sub_cancel_left, real_inner_comm]

private lemma contEx_grad_zero :
    contExS.lam • (((memLp_Ioo_const contExUVal).toLp (fun _ ↦ contExUVal)) - 0) -
      contExS.contControlAdjoint 1
        (TauCeti.EvolutionSpace.value (constEvolution contExS.embed contExPVal)) = 0 := by
  let u_star : ContControl 1 1 := (memLp_Ioo_const contExUVal).toLp (fun _ ↦ contExUVal)
  apply MeasureTheory.Lp.ext
  filter_upwards [MeasureTheory.Lp.coeFn_sub (contExS.lam • (u_star - 0))
        (contExS.contControlAdjoint 1
          (TauCeti.EvolutionSpace.value (constEvolution contExS.embed contExPVal))),
      MeasureTheory.Lp.coeFn_smul contExS.lam (u_star - 0),
      contExS.contControlAdjoint_ae 1
        (TauCeti.EvolutionSpace.value (constEvolution contExS.embed contExPVal)),
      (memLp_Ioo_const contExUVal).coeFn_toLp, (memLp_Ioo_const contExPVal).coeFn_toLp,
      MeasureTheory.Lp.coeFn_zero E1 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))]
    with t hsub hsmul hadj hu hv hz
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, sub_zero, hu, hadj, hz]
  change (1 : ℝ) • contExUVal - contExS.controlAdjointVecL
    (TauCeti.EvolutionSpace.value (constEvolution contExS.embed contExPVal) t) = 0
  rw [value_constEvolution, hv, one_smul, sub_eq_zero]
  ext i; fin_cases i
  simp only [Fin.mk_zero, ContinuousParabolicOcp.controlAdjointVecL_apply]
  change contExUVal 0 = reactionDiffusionControlDual contExPVal
  simp [contExUVal, reactionDiffusionControlDual]

private lemma constEvolution_ne_zero (ι : E2 →L[ℝ] E2) {v : E2} (hv : v ≠ 0) :
    constEvolution ι v ≠ 0 := by
  intro h0
  have hv0 : TauCeti.EvolutionSpace.value (constEvolution ι v) = 0 := by
    rw [h0, TauCeti.EvolutionSpace.value_zero]
  rw [value_constEvolution] at hv0
  have hae : ∀ᵐ _ : ℝ ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)), v = 0 := by
    filter_upwards [(memLp_Ioo_const v).coeFn_toLp,
      MeasureTheory.Lp.coeFn_zero E2 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))]
      with t ht1 ht0
    calc v = ((memLp_Ioo_const v).toLp (fun _ ↦ v)) t := ht1.symm
      _ = (0 : MeasureTheory.Lp E2 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) t := by
        rw [hv0]
      _ = 0 := ht0
  have hne : MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1) ≠ 0 := by
    intro hμ
    have h1 := congr_arg (fun m ↦ m Set.univ) hμ
    simp [Real.volume_Ioo] at h1
  have : NeZero (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨hne⟩
  obtain ⟨_, h⟩ := hae.exists
  exact hv h

private lemma contEx_hy_ne : constEvolution contExS.embed contExYVal ≠ 0 := by
  refine constEvolution_ne_zero _ fun h0 ↦ ?_
  obtain ⟨hd0, -⟩ := reactionDiffusionCont_pi_denoms
  have h0' := congr_arg (fun v : E2 ↦ v 0) h0
  rw [contExYVal_coords.1, PiLp.zero_apply] at h0'
  exact div_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr zero_lt_two).ne')
    Real.pi_pos.ne') hd0 h0'

private lemma contEx_hp_ne : constEvolution contExS.embed contExPVal ≠ 0 := by
  refine constEvolution_ne_zero _ fun h0 ↦ ?_
  have h0' := congr_arg (fun v : E2 ↦ v 0) h0
  rw [contExPVal_coords.1, PiLp.zero_apply] at h0'
  exact div_ne_zero Real.pi_pos.ne' (mul_ne_zero two_ne_zero
    (Real.sqrt_pos.mpr zero_lt_two).ne') h0'

private lemma contEx_hu_norm :
    ‖(memLp_Ioo_const contExUVal).toLp (fun _ ↦ contExUVal)‖ ^ 2 = 1 := by
  let u_star : ContControl 1 1 := (memLp_Ioo_const contExUVal).toLp (fun _ ↦ contExUVal)
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  have hint : (fun t ↦ ⟪u_star t, u_star t⟫_ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 1)]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [(memLp_Ioo_const contExUVal).coeFn_toLp] with t ht
    rw [ht, real_inner_self_eq_norm_sq, norm_sq_fin1]; simp [contExUVal]
  rw [MeasureTheory.integral_congr_ae hint, MeasureTheory.integral_const, smul_eq_mul, mul_one,
    MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioo,
    sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]

private lemma contEx_hu_ne : (memLp_Ioo_const contExUVal).toLp (fun _ ↦ contExUVal) ≠ 0 := by
  intro h0
  have hn := contEx_hu_norm
  rw [h0, norm_zero, zero_pow two_ne_zero] at hn
  exact zero_ne_one hn

private lemma contEx_hopt :
    contExS.IsContOptimalityTriple zero_lt_one
      (contAdmissibleSet 1 (fun _ ↦ 0) (fun _ ↦ EuclideanSpace.single 0 80))
      (contExS.embed contExYVal) (fun _ ↦ contExS.embed (contExYVal + contExPVal)) 0
      (constEvolution contExS.embed contExYVal) (constEvolution contExS.embed contExPVal)
      ((memLp_Ioo_const contExUVal).toLp (fun _ ↦ contExUVal)) := by
  rw [contExS.isContOptimalityTriple_iff, contExS.isContControlOptimal_iff]
  refine ⟨contEx_isState, contEx_isAdj, ?_, fun ψ _ ↦ by
    rw [contEx_grad_zero, contControlInner_eq_inner, inner_zero_left]⟩
  rw [mem_contAdmissibleSet_iff]
  filter_upwards [(memLp_Ioo_const contExUVal).coeFn_toLp] with t ht i
  fin_cases i; rw [ht]; simp [contExUVal]

private lemma contEx_hcost_pos :
    0 < contExS.contCostFunctional zero_lt_one
      (fun _ ↦ contExS.embed (contExYVal + contExPVal)) 0
      (constEvolution contExS.embed contExYVal)
      ((memLp_Ioo_const contExUVal).toLp (fun _ ↦ contExUVal)) := by
  rw [contExS.contCostFunctional_def]
  have h1 : 0 ≤ (contExS.σ₁ / 2) * ∫ t in Set.Ioo (0 : ℝ) 1,
      ‖contExS.obsH (contExS.embed
        (TauCeti.EvolutionSpace.value (constEvolution contExS.embed contExYVal) t) -
        contExS.embed (contExYVal + contExPVal))‖ ^ 2 :=
    mul_nonneg (div_nonneg contExS.hσ₁_nonneg zero_le_two)
      (MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ (contExS.σ₂ / 2) * ‖contExS.obsH
      (TauCeti.EvolutionSpace.toContinuousMap zero_lt_one (constEvolution contExS.embed contExYVal)
        ⟨1, zero_le_one, le_rfl⟩ - contExS.embed (contExYVal + contExPVal))‖ ^ 2 :=
    mul_nonneg (div_nonneg contExS.hσ₂_nonneg zero_le_two) (sq_nonneg _)
  have h3 : (contExS.lam / 2) *
      ‖(memLp_Ioo_const contExUVal).toLp (fun _ ↦ contExUVal) - 0‖ ^ 2 = 1 / 2 := by
    change ((1 : ℝ) / 2) * _ = 1 / 2
    rw [sub_zero, contEx_hu_norm, mul_one]
  linarith

/-- **Witness 6 (`ContinuousParabolicOcp` & Section 4.1)**: non-vacuity instantiation of
`ContinuousParabolicOcp` on the 2-mode Section 5.1 reaction–diffusion problem (`μ₁ = 1`,
`δ = 1 > 0`, `dim Y = 2`), establishing coercivity of `S.shiftedForm` and an explicit nonzero
optimality triple `(y*, p*, u*)` in `TauCeti.EvolutionSpace × TauCeti.EvolutionSpace × ContControl`
satisfying Section 4.1 exponential equivalence, cost invariance (`0 < J_e`), uniqueness, and KKT
optimality. -/
theorem witness_continuous_expTransform :
    let S := reactionDiffusionContOcp 1 zero_le_one (Real.pi ^ 2 / 4 - 1) 1 1
      (by nlinarith [Real.pi_gt_three]) zero_le_one zero_lt_one
    let y_val : EuclideanSpace ℝ (Fin 2) :=
      ((2 * Real.sqrt 2 / Real.pi) / (1 - (2 / Real.pi) ^ 2)) • EuclideanSpace.single 0 1 +
      (-(2 * Real.sqrt 2 / (3 * Real.pi)) / (1 - (2 / (3 * Real.pi)) ^ 2)) •
        EuclideanSpace.single 1 1
    let p_val : EuclideanSpace ℝ (Fin 2) :=
      (Real.pi / (2 * Real.sqrt 2)) • EuclideanSpace.single 0 1
    let y₀ : EuclideanSpace ℝ (Fin 2) := S.embed y_val
    let y_d : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ S.embed (y_val + p_val)
    let u_a : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let u_b : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 80
    let U_ad := contAdmissibleSet 1 u_a u_b
    0 < S.δ ∧ IsCoercive S.shiftedForm ∧
    ∃ (y_star p_star : TauCeti.EvolutionSpace S.embed 0 1) (u_star : ContControl 1 1),
      y_star ≠ 0 ∧ p_star ≠ 0 ∧ u_star ≠ 0 ∧
      S.IsContOptimalityTriple zero_lt_one U_ad y₀ y_d 0 y_star p_star u_star ∧
      S.shiftedProblem.IsWeightedContOptimalityTriple
        (fun t ↦ Real.exp (2 * S.δ * t) * S.σ₁) (Real.exp (2 * S.δ * 1) * S.σ₂)
        (fun t ↦ Real.exp (2 * S.δ * t) * S.lam) zero_lt_one
        (contAdmissibleSet 1 (expScaleFun (-S.δ) u_a) (expScaleFun (-S.δ) u_b))
        y₀ (expScaleFun (-S.δ) y_d) (expScaleControl (-S.δ) 1 0)
        (S.expScaleEvolution (-S.δ) 1 y_star) (S.expScaleEvolution S.δ 1 p_star)
        (expScaleControl (-S.δ) 1 u_star) ∧
      (S.shiftedProblem.weightedContCost
          (fun t ↦ Real.exp (2 * S.δ * t) * S.σ₁) (Real.exp (2 * S.δ * 1) * S.σ₂)
          (fun t ↦ Real.exp (2 * S.δ * t) * S.lam) zero_lt_one (expScaleFun (-S.δ) y_d)
          (expScaleControl (-S.δ) 1 0) (S.expScaleEvolution (-S.δ) 1 y_star)
          (expScaleControl (-S.δ) 1 u_star) =
        S.contCostFunctional zero_lt_one y_d 0 y_star u_star ∧
        0 < S.contCostFunctional zero_lt_one y_d 0 y_star u_star) ∧
      (∀ y' p' u', S.IsContOptimalityTriple zero_lt_one U_ad y₀ y_d 0 y' p' u' →
        y_star = y' ∧ p_star = p' ∧ u_star = u') ∧
      (∀ u' ∈ U_ad, ∀ y', S.IsContStateSolution zero_lt_one y₀ u' y' →
        S.contCostFunctional zero_lt_one y_d 0 y_star u_star ≤
          S.contCostFunctional zero_lt_one y_d 0 y' u') := by
  intro S y_val p_val y₀ y_d u_a u_b U_ad
  refine ⟨by norm_num [S, reactionDiffusionContOcp], S.isCoercive_shiftedForm,
    constEvolution S.embed y_val, constEvolution S.embed p_val,
    (memLp_Ioo_const contExUVal).toLp (fun _ ↦ contExUVal),
    contEx_hy_ne, contEx_hp_ne, contEx_hu_ne, contEx_hopt,
    (S.isContOptimalityTriple_iff_transformed zero_lt_one u_a u_b y₀ y_d 0 _ _ _).mpr contEx_hopt,
    ⟨S.contCost_eq_transformedCost zero_lt_one y_d 0 _ _, contEx_hcost_pos⟩,
    fun y' p' u' hopt' ↦ S.eq_of_isContOptimalityTriple zero_lt_one
      (memLp_Ioo_const (S.embed (y_val + p_val))) contEx_hopt hopt',
    fun u' hu' y' hy' ↦ S.contCostFunctional_le_of_isContOptimalityTriple zero_lt_one
      (memLp_Ioo_const (S.embed (y_val + p_val))) contEx_hopt hy' hu'⟩

end Papers.arxiv_2111_00597

