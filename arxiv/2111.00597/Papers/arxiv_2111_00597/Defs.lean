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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Reduced-Order Model Predictive Control for Parametrized Parabolic PDEs: Definitions

Core mathematical definitions and APIs for the time-discrete finite element ("truth") and reduced
basis (RB) parabolic optimal control problems, residuals, and energy norms from Sections 1.4 and 2
of Saskia Dietze and Martin A. Grepl, *"Reduced Order Model Predictive Control for Parametrized
Parabolic Partial Differential Equations"* (`arXiv:2111.00597v2`, updated `2022-10-25`,
compiled source `rb_mpc_arxiv.tex`).

## Main declarations

- `Papers.arxiv_2111_00597.controlInner`, `Papers.arxiv_2111_00597.controlNormSq`,
  `Papers.arxiv_2111_00597.controlNorm`, `Papers.arxiv_2111_00597.admissibleSet`:
  the $\tau$-weighted discrete control inner product $(u, v)_U$, squared/unsquared norm
  $\|u\|_U$, and box-constrained admissible control set $U_{\mathrm{ad}}$.
- `Papers.arxiv_2111_00597.ParabolicOcp`: bundled mathematical data of the parametrized coercive
  time-discrete parabolic optimal control problem on a real Hilbert space $Y$ with pivot space
  $H$, observation space $H_D$, coercive form $a$, coercivity lower bound $\alpha_{\mathrm{LB}}$,
  and embedding constant $C_D$.
- `Papers.arxiv_2111_00597.ParabolicOcp.mass`, `Papers.arxiv_2111_00597.ParabolicOcp.obsInner`,
  `Papers.arxiv_2111_00597.ParabolicOcp.controlForm`,
  `Papers.arxiv_2111_00597.ParabolicOcp.controlAdjoint`,
  `Papers.arxiv_2111_00597.ParabolicOcp.stepForm`: bilinear/dual operators and coercivity of the
  implicit Euler step form `m + τ a`.
- `Papers.arxiv_2111_00597.ParabolicOcp.runningCost`,
  `Papers.arxiv_2111_00597.ParabolicOcp.costFunctional`: stage cost $l$ and finite-horizon cost
  functional $J(y, u; \mu)$.
- `Papers.arxiv_2111_00597.ParabolicOcp.IsStateSolution`,
  `Papers.arxiv_2111_00597.ParabolicOcp.IsAdjointSolution`,
  `Papers.arxiv_2111_00597.ParabolicOcp.IsControlOptimal`,
  `Papers.arxiv_2111_00597.ParabolicOcp.IsOptimalityTriple`,
  `Papers.arxiv_2111_00597.ParabolicOcp.IsReducedStateSolution`,
  `Papers.arxiv_2111_00597.ParabolicOcp.IsReducedAdjointSolution`,
  `Papers.arxiv_2111_00597.ParabolicOcp.IsReducedOptimalityTriple`: truth and reduced basis
  first-order optimality systems.

## Source correspondence

- `rb_mpc_arxiv.tex`:
  - Section 1.4 (`eq:truth_ellipticity`–`eq:FE_OCPSystem`): `ParabolicOcp`, `controlInner`,
    `controlNorm`, `admissibleSet`, `runningCost`, `costFunctional`, `IsStateSolution`,
    `IsAdjointSolution`, `IsControlOptimal`, `IsOptimalityTriple`.
  - Section 2.1 (`eq:RB_OCP`–`eq:RB_OCPSystem`): `IsReducedStateSolution`,
    `IsReducedAdjointSolution`, `IsReducedOptimalityTriple`.

## Formalization Notes

None in the definitions contained in this module; see `README.md#formalization-notes` for
statement discrepancies in downstream bounds (`lem:OptAdjointErrBound`, `prop:OptCostInitErrBound`,
and Section 4.2).
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2111_00597

/-! ### 1. Discrete Control Space Inner Product, Norm, and Admissible Set -/

section ControlSpace

variable {K m : ℕ}

/-- The $\tau$-weighted discrete control inner product
`(u, v)_U = τ * ∑ k : Fin K, ⟪u k, v k⟫_ℝ` on `Fin K → EuclideanSpace ℝ (Fin m)`. -/
def controlInner (τ : ℝ) (u v : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  τ * ∑ k : Fin K, ⟪u k, v k⟫_ℝ

/-- Definitional unfolding of `controlInner`. -/
theorem controlInner_def (τ : ℝ) (u v : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlInner τ u v = τ * ∑ k : Fin K, ⟪u k, v k⟫_ℝ := by rfl

/-- The squared discrete control norm `‖u‖_U² = τ * ∑ k : Fin K, ‖u k‖²`. -/
def controlNormSq (τ : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  τ * ∑ k : Fin K, ‖u k‖ ^ 2

/-- Definitional unfolding of `controlNormSq`. -/
theorem controlNormSq_def (τ : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlNormSq τ u = τ * ∑ k : Fin K, ‖u k‖ ^ 2 := by rfl

/-- The discrete control norm `‖u‖_U = √(τ * ∑ k : Fin K, ‖u k‖²)`. -/
def controlNorm (τ : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (controlNormSq τ u)

/-- Definitional unfolding of `controlNorm`. -/
theorem controlNorm_def (τ : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlNorm τ u = Real.sqrt (controlNormSq τ u) := by rfl

@[simp, grind =]
theorem controlInner_self (τ : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlInner τ u u = controlNormSq τ u := by
  simp only [controlInner_def, controlNormSq_def, real_inner_self_eq_norm_sq]

theorem controlInner_comm (τ : ℝ) (u v : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlInner τ u v = controlInner τ v u := by
  simp only [controlInner_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ real_inner_comm _ _

theorem controlInner_add_left (τ : ℝ) (u₁ u₂ v : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlInner τ (u₁ + u₂) v = controlInner τ u₁ v + controlInner τ u₂ v := by
  simp only [controlInner_def, Pi.add_apply, inner_add_left, Finset.sum_add_distrib, mul_add]

theorem controlInner_sub_left (τ : ℝ) (u₁ u₂ v : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlInner τ (u₁ - u₂) v = controlInner τ u₁ v - controlInner τ u₂ v := by
  simp only [controlInner_def, Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib, mul_sub]

theorem controlInner_add_right (τ : ℝ) (u v₁ v₂ : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlInner τ u (v₁ + v₂) = controlInner τ u v₁ + controlInner τ u v₂ := by
  simp only [controlInner_def, Pi.add_apply, inner_add_right, Finset.sum_add_distrib, mul_add]

theorem controlInner_sub_right (τ : ℝ) (u v₁ v₂ : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlInner τ u (v₁ - v₂) = controlInner τ u v₁ - controlInner τ u v₂ := by
  simp only [controlInner_def, Pi.sub_apply, inner_sub_right, Finset.sum_sub_distrib, mul_sub]

theorem controlInner_smul_left (τ c : ℝ) (u v : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlInner τ (c • u) v = c * controlInner τ u v := by
  simp only [controlInner_def, Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum]
  ring

theorem controlInner_smul_right (τ c : ℝ) (u v : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlInner τ u (c • v) = c * controlInner τ u v := by
  rw [controlInner_comm, controlInner_smul_left, controlInner_comm]

theorem controlInner_neg_right (τ : ℝ) (u v : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlInner τ u (-v) = -controlInner τ u v := by
  simp only [controlInner_def, Pi.neg_apply, inner_neg_right, Finset.sum_neg_distrib, mul_neg]

@[simp, grind =]
theorem controlInner_zero_left (τ : ℝ) (v : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlInner τ 0 v = 0 := by simp [controlInner_def]

@[simp, grind =]
theorem controlInner_zero_right (τ : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlInner τ u 0 = 0 := by simp [controlInner_def]

theorem controlNormSq_nonneg {τ : ℝ} (hτ : 0 ≤ τ)
    (u : Fin K → EuclideanSpace ℝ (Fin m)) : 0 ≤ controlNormSq τ u := by
  rw [controlNormSq_def]
  exact mul_nonneg hτ (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)

theorem controlNormSq_sub_rev (τ : ℝ) (u v : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlNormSq τ (u - v) = controlNormSq τ (v - u) := by
  simp only [controlNormSq_def, Pi.sub_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [norm_sub_rev]

theorem controlNorm_nonneg (τ : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    0 ≤ controlNorm τ u :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem controlNorm_sq {τ : ℝ} (hτ : 0 ≤ τ) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlNorm τ u ^ 2 = controlNormSq τ u :=
  Real.sq_sqrt (controlNormSq_nonneg hτ u)

theorem controlNormSq_eq_sum_coords (τ : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlNormSq τ u = τ * ∑ k : Fin K, ∑ i : Fin m, (u k i) ^ 2 := by
  rw [controlNormSq_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Cauchy–Schwarz inequality for `controlInner` and `controlNorm`. -/
theorem abs_controlInner_le {τ : ℝ} (hτ : 0 ≤ τ)
    (u v : Fin K → EuclideanSpace ℝ (Fin m)) :
    |controlInner τ u v| ≤ controlNorm τ u * controlNorm τ v := by
  rw [controlInner_def, controlNorm_def, controlNorm_def, controlNormSq_def, controlNormSq_def]
  rw [abs_mul, abs_of_nonneg hτ]
  have hcs : |∑ k : Fin K, ⟪u k, v k⟫_ℝ| ≤
      Real.sqrt (∑ k : Fin K, ‖u k‖ ^ 2) * Real.sqrt (∑ k : Fin K, ‖v k‖ ^ 2) := by
    calc |∑ k : Fin K, ⟪u k, v k⟫_ℝ|
        ≤ ∑ k : Fin K, |⟪u k, v k⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin K, ‖u k‖ * ‖v k‖ :=
          Finset.sum_le_sum fun k _ ↦ abs_real_inner_le_norm (u k) (v k)
      _ ≤ Real.sqrt (∑ k : Fin K, ‖u k‖ ^ 2) * Real.sqrt (∑ k : Fin K, ‖v k‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k ↦ ‖u k‖) (fun k ↦ ‖v k‖)
  calc τ * |∑ k : Fin K, ⟪u k, v k⟫_ℝ|
      ≤ τ * (Real.sqrt (∑ k : Fin K, ‖u k‖ ^ 2) * Real.sqrt (∑ k : Fin K, ‖v k‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hτ
    _ = Real.sqrt τ ^ 2 *
          (Real.sqrt (∑ k : Fin K, ‖u k‖ ^ 2) * Real.sqrt (∑ k : Fin K, ‖v k‖ ^ 2)) := by
        rw [Real.sq_sqrt hτ]
    _ = (Real.sqrt τ * Real.sqrt (∑ k : Fin K, ‖u k‖ ^ 2)) *
          (Real.sqrt τ * Real.sqrt (∑ k : Fin K, ‖v k‖ ^ 2)) := by ring
    _ = Real.sqrt (τ * ∑ k : Fin K, ‖u k‖ ^ 2) * Real.sqrt (τ * ∑ k : Fin K, ‖v k‖ ^ 2) := by
        rw [← Real.sqrt_mul hτ, ← Real.sqrt_mul hτ]

theorem controlInner_le_mul_controlNorm {τ : ℝ} (hτ : 0 ≤ τ)
    (u v : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlInner τ u v ≤ controlNorm τ u * controlNorm τ v :=
  (le_abs_self _).trans (abs_controlInner_le hτ u v)

/-- Box-constrained admissible control set
`U_ad = {u | ∀ k i, u_a k i ≤ u k i ∧ u k i ≤ u_b k i}`. -/
def admissibleSet (u_a u_b : Fin K → EuclideanSpace ℝ (Fin m)) :
    Set (Fin K → EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ k i, u_a k i ≤ u k i ∧ u k i ≤ u_b k i}

theorem admissibleSet_def (u_a u_b : Fin K → EuclideanSpace ℝ (Fin m)) :
    admissibleSet u_a u_b = {u | ∀ k i, u_a k i ≤ u k i ∧ u k i ≤ u_b k i} := by rfl

@[simp, grind =]
theorem mem_admissibleSet_iff (u_a u_b u : Fin K → EuclideanSpace ℝ (Fin m)) :
    u ∈ admissibleSet u_a u_b ↔ ∀ k i, u_a k i ≤ u k i ∧ u k i ≤ u_b k i := by exact Iff.rfl

/-- `admissibleSet u_a u_b` is convex in `Fin K → EuclideanSpace ℝ (Fin m)`. -/
theorem convex_admissibleSet (u_a u_b : Fin K → EuclideanSpace ℝ (Fin m)) :
    Convex ℝ (admissibleSet u_a u_b) := by
  intro u hu v hv a b ha hb hab k i
  have h1 := hu k i
  have h2 := hv k i
  simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · calc u_a k i = (a + b) * u_a k i := by rw [hab, one_mul]
      _ = a * u_a k i + b * u_a k i := add_mul a b _
      _ ≤ a * u k i + b * v k i :=
        add_le_add (mul_le_mul_of_nonneg_left h1.1 ha) (mul_le_mul_of_nonneg_left h2.1 hb)
  · calc a * u k i + b * v k i
        ≤ a * u_b k i + b * u_b k i :=
          add_le_add (mul_le_mul_of_nonneg_left h1.2 ha) (mul_le_mul_of_nonneg_left h2.2 hb)
      _ = (a + b) * u_b k i := (add_mul a b _).symm
      _ = u_b k i := by rw [hab, one_mul]

/-- `admissibleSet u_a u_b` is closed in `Fin K → EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_admissibleSet (u_a u_b : Fin K → EuclideanSpace ℝ (Fin m)) :
    IsClosed (admissibleSet u_a u_b) := by
  rw [show admissibleSet u_a u_b =
      ⋂ (k : Fin K) (i : Fin m),
        {u : Fin K → EuclideanSpace ℝ (Fin m) | u_a k i ≤ u k i ∧ u k i ≤ u_b k i} by
    ext u; simp [mem_admissibleSet_iff]]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun i ↦ ?_
  have heval : Continuous (fun u : Fin K → EuclideanSpace ℝ (Fin m) ↦ u k i) :=
    (EuclideanSpace.proj i).continuous.comp (continuous_apply k)
  exact isClosed_Icc.preimage heval

/-- The lower bound `u_a` lies in `admissibleSet u_a u_b` whenever `u_a ≤ u_b` pointwise. -/
theorem left_mem_admissibleSet {u_a u_b : Fin K → EuclideanSpace ℝ (Fin m)}
    (hle : ∀ k i, u_a k i ≤ u_b k i) : u_a ∈ admissibleSet u_a u_b :=
  fun k i ↦ ⟨le_rfl, hle k i⟩

theorem nonempty_admissibleSet {u_a u_b : Fin K → EuclideanSpace ℝ (Fin m)}
    (hle : ∀ k i, u_a k i ≤ u_b k i) : (admissibleSet u_a u_b).Nonempty :=
  ⟨u_a, left_mem_admissibleSet hle⟩

end ControlSpace

/-! ### 2. Parametrized Coercive Time-Discrete Parabolic Optimal Control Problem -/

/-- Mathematical specification of the time-discrete finite element parabolic optimal control
problem (`eq:FE_OCP`) on a real Hilbert space `Y` (truth FE space) embedded in a pivot Hilbert
space `H` ($L^2(\Omega)$) with observation restriction into `H_D` ($L^2(D)$), coercive bilinear
form `a`, control input functionals `b : Fin m → StrongDual ℝ Y`, time step `τ > 0`, and quadratic
cost weights `σ₁ ≥ 0`, `σ₂ ≥ 0`, `λ > 0`.

This structure models the fixed-parameter slice at a given $\mu \in \mathcal{D}$; parametric
dependence on $\mu$ is captured by passing families `μ ↦ P μ`. -/
structure ParabolicOcp (Y H H_D : Type*) (m : ℕ)
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H_D] [InnerProductSpace ℝ H_D] where
  /-- Embedding `ι : Y →L[ℝ] H` inducing the $L^2(\Omega)$ mass form `m(w, v) = ⟪ι w, ι v⟫_H`. -/
  embed : Y →L[ℝ] H
  /-- Observation restriction `ι_D : Y →L[ℝ] H_D` inducing `(w, v)_D = ⟪ι_D w, ι_D v⟫_{H_D}`. -/
  obs : Y →L[ℝ] H_D
  /-- Continuous bilinear form `a(·, ·; μ) : Y →L[ℝ] Y →L[ℝ] ℝ`. -/
  a : Y →L[ℝ] Y →L[ℝ] ℝ
  /-- Coercivity lower bound `α_LB(μ) > 0` for `a`. -/
  αLB : ℝ
  /-- Positivity of `α_LB`. -/
  hαLB_pos : 0 < αLB
  /-- Coercivity estimate `α_LB * ‖v‖_Y² ≤ a(v, v)` for all `v : Y`. -/
  ha_coercive : ∀ v : Y, αLB * ‖v‖ ^ 2 ≤ a v v
  /-- Observation subdomain norm domination `‖ι_D v‖_{H_D} ≤ ‖ι v‖_H` (reflecting `D ⊆ Ω`). -/
  hobs_le_embed : ∀ v : Y, ‖obs v‖ ≤ ‖embed v‖
  /-- Embedding constant `cD ≥ 0` bounding `‖ι_D v‖_{H_D} ≤ cD * ‖v‖_Y` (`eq:ConstantC_D`). -/
  cD : ℝ
  /-- Nonnegativity of `cD`. -/
  hC_D_nonneg : 0 ≤ cD
  /-- Subdomain-to-`Y` norm bound `‖ι_D v‖_{H_D} ≤ cD * ‖v‖_Y`. -/
  hobs_le_C_D : ∀ v : Y, ‖obs v‖ ≤ cD * ‖v‖
  /-- Control input linear functionals `b_1, ..., b_m ∈ Y'`. -/
  b : Fin m → StrongDual ℝ Y
  /-- Time step size `τ > 0`. -/
  τ : ℝ
  /-- Positivity of `τ`. -/
  hτ_pos : 0 < τ
  /-- Distributed state cost weight `σ₁ ≥ 0`. -/
  σ₁ : ℝ
  /-- Nonnegativity of `σ₁`. -/
  hσ₁_nonneg : 0 ≤ σ₁
  /-- Terminal state cost weight `σ₂ ≥ 0`. -/
  σ₂ : ℝ
  /-- Nonnegativity of `σ₂`. -/
  hσ₂_nonneg : 0 ≤ σ₂
  /-- Control regularization weight `λ > 0`. -/
  lam : ℝ
  /-- Positivity of `λ`. -/
  hlam_pos : 0 < lam

namespace ParabolicOcp

variable {Y H H_D : Type*} {m K : ℕ}
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup H_D] [InnerProductSpace ℝ H_D]
variable (S : ParabolicOcp Y H H_D m)

/-- Convenience index for the final time step `K - 1 : Fin K` when `0 < K`. -/
def lastStep (hK : 0 < K) : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩

@[simp, grind =]
theorem lastStep_succ (hK : 0 < K) : (lastStep hK).succ = Fin.last K := by
  ext; simp only [lastStep, Fin.val_succ, Fin.val_last]; omega

@[simp, grind =]
theorem lastStep_val (hK : 0 < K) : (lastStep hK).val = K - 1 := by rfl

theorem not_lastStep_add_lt (hK : 0 < K) : ¬ (lastStep hK).val + 1 < K := by
  simp only [lastStep_val]; omega

/-- The $L^2(\Omega)$ mass bilinear form `m(w, v) = ⟪ι w, ι v⟫_H`. -/
def mass (w v : Y) : ℝ := ⟪S.embed w, S.embed v⟫_ℝ

theorem mass_def (w v : Y) : S.mass w v = ⟪S.embed w, S.embed v⟫_ℝ := by rfl

@[simp, grind =]
theorem mass_self (v : Y) : S.mass v v = ‖S.embed v‖ ^ 2 := by
  rw [mass_def, real_inner_self_eq_norm_sq]

theorem mass_comm (w v : Y) : S.mass w v = S.mass v w := by
  rw [mass_def, mass_def, real_inner_comm]

theorem mass_self_nonneg (v : Y) : 0 ≤ S.mass v v := by
  rw [mass_self]; positivity

theorem mass_add_left (w₁ w₂ v : Y) : S.mass (w₁ + w₂) v = S.mass w₁ v + S.mass w₂ v := by
  simp only [mass_def, map_add, inner_add_left]

theorem mass_sub_left (w₁ w₂ v : Y) : S.mass (w₁ - w₂) v = S.mass w₁ v - S.mass w₂ v := by
  simp only [mass_def, map_sub, inner_sub_left]

theorem mass_add_right (w v₁ v₂ : Y) : S.mass w (v₁ + v₂) = S.mass w v₁ + S.mass w v₂ := by
  simp only [mass_def, map_add, inner_add_right]

theorem mass_sub_right (w v₁ v₂ : Y) : S.mass w (v₁ - v₂) = S.mass w v₁ - S.mass w v₂ := by
  simp only [mass_def, map_sub, inner_sub_right]

theorem mass_smul_left (c : ℝ) (w v : Y) : S.mass (c • w) v = c * S.mass w v := by
  simp only [mass_def, map_smul, real_inner_smul_left]

theorem mass_smul_right (c : ℝ) (w v : Y) : S.mass w (c • v) = c * S.mass w v := by
  simp only [mass_def, map_smul, real_inner_smul_right]

@[simp, grind =]
theorem mass_zero_left (v : Y) : S.mass 0 v = 0 := by simp [mass_def]

@[simp, grind =]
theorem mass_zero_right (w : Y) : S.mass w 0 = 0 := by simp [mass_def]

theorem abs_mass_le (w v : Y) : |S.mass w v| ≤ ‖S.embed w‖ * ‖S.embed v‖ :=
  abs_real_inner_le_norm (S.embed w) (S.embed v)

theorem two_mul_mass_le (w v : Y) : 2 * S.mass w v ≤ S.mass w w + S.mass v v := by
  have h : 0 ≤ S.mass (w - v) (w - v) := S.mass_self_nonneg (w - v)
  rw [S.mass_sub_left, S.mass_sub_right, S.mass_sub_right, S.mass_comm v w] at h
  linarith

/-- The mass bilinear form bundled as a continuous bilinear map `Y →L[ℝ] Y →L[ℝ] ℝ`. -/
def massBilin : Y →L[ℝ] Y →L[ℝ] ℝ := S.embed.gelfandDual.comp S.embed

theorem massBilin_def : S.massBilin = S.embed.gelfandDual.comp S.embed := by rfl

@[simp, grind =]
theorem massBilin_apply (w v : Y) : S.massBilin w v = S.mass w v := by
  simp [massBilin_def, mass_def]

/-- The observation subdomain inner product `(w, v)_D = ⟪ι_D w, ι_D v⟫_{H_D}`. -/
def obsInner (w v : Y) : ℝ := ⟪S.obs w, S.obs v⟫_ℝ

theorem obsInner_def (w v : Y) : S.obsInner w v = ⟪S.obs w, S.obs v⟫_ℝ := by rfl

@[simp, grind =]
theorem obsInner_self (v : Y) : S.obsInner v v = ‖S.obs v‖ ^ 2 := by
  rw [obsInner_def, real_inner_self_eq_norm_sq]

theorem obsInner_comm (w v : Y) : S.obsInner w v = S.obsInner v w := by
  rw [obsInner_def, obsInner_def, real_inner_comm]

theorem obsInner_add_left (w₁ w₂ v : Y) :
    S.obsInner (w₁ + w₂) v = S.obsInner w₁ v + S.obsInner w₂ v := by
  simp only [obsInner_def, map_add, inner_add_left]

theorem obsInner_sub_left (w₁ w₂ v : Y) :
    S.obsInner (w₁ - w₂) v = S.obsInner w₁ v - S.obsInner w₂ v := by
  simp only [obsInner_def, map_sub, inner_sub_left]

theorem obsInner_self_nonneg (v : Y) : 0 ≤ S.obsInner v v := by
  rw [obsInner_self]; positivity

theorem obsInner_self_le_mass (v : Y) : S.obsInner v v ≤ S.mass v v := by
  rw [obsInner_self, mass_self]
  exact pow_le_pow_left₀ (norm_nonneg _) (S.hobs_le_embed v) 2

theorem obsInner_self_le_C_D_sq (v : Y) : S.obsInner v v ≤ S.cD ^ 2 * ‖v‖ ^ 2 := by
  rw [obsInner_self, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (S.hobs_le_C_D v) 2

theorem abs_obsInner_le (w v : Y) : |S.obsInner w v| ≤ ‖S.obs w‖ * ‖S.obs v‖ :=
  abs_real_inner_le_norm (S.obs w) (S.obs v)

/-- The control input bilinear form `b(u, v) = ∑ i : Fin m, b_i(v) * u_i`. -/
def controlForm (u : EuclideanSpace ℝ (Fin m)) (v : Y) : ℝ :=
  ∑ i : Fin m, S.b i v * u i

theorem controlForm_def (u : EuclideanSpace ℝ (Fin m)) (v : Y) :
    S.controlForm u v = ∑ i : Fin m, S.b i v * u i := by rfl

theorem controlForm_add_left (u₁ u₂ : EuclideanSpace ℝ (Fin m)) (v : Y) :
    S.controlForm (u₁ + u₂) v = S.controlForm u₁ v + S.controlForm u₂ v := by
  simp only [controlForm_def, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem controlForm_sub_left (u₁ u₂ : EuclideanSpace ℝ (Fin m)) (v : Y) :
    S.controlForm (u₁ - u₂) v = S.controlForm u₁ v - S.controlForm u₂ v := by
  simp only [controlForm_def, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem controlForm_smul_left (c : ℝ) (u : EuclideanSpace ℝ (Fin m)) (v : Y) :
    S.controlForm (c • u) v = c * S.controlForm u v := by
  simp only [controlForm_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem controlForm_add_right (u : EuclideanSpace ℝ (Fin m)) (v₁ v₂ : Y) :
    S.controlForm u (v₁ + v₂) = S.controlForm u v₁ + S.controlForm u v₂ := by
  simp only [controlForm_def, map_add, add_mul, Finset.sum_add_distrib]

theorem controlForm_sub_right (u : EuclideanSpace ℝ (Fin m)) (v₁ v₂ : Y) :
    S.controlForm u (v₁ - v₂) = S.controlForm u v₁ - S.controlForm u v₂ := by
  simp only [controlForm_def, map_sub, sub_mul, Finset.sum_sub_distrib]

/-- The discrete adjoint control operator `(B⋆ v)_i = b_i(v)` mapping `Y` to
`EuclideanSpace ℝ (Fin m)`. -/
def controlAdjointVec (v : Y) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ S.b i v)

theorem controlAdjointVec_def (v : Y) :
    S.controlAdjointVec v = WithLp.toLp 2 (fun i : Fin m ↦ S.b i v) := by rfl

@[simp, grind =]
theorem controlAdjointVec_apply (v : Y) (i : Fin m) :
    S.controlAdjointVec v i = S.b i v := by rfl

theorem controlAdjointVec_sub (v₁ v₂ : Y) :
    S.controlAdjointVec (v₁ - v₂) = S.controlAdjointVec v₁ - S.controlAdjointVec v₂ := by
  ext i; simp [controlAdjointVec_apply]

/-- The time-vectorized adjoint operator `B⋆ : (Fin K → Y) → (Fin K → EuclideanSpace ℝ (Fin m))`
given by `(B⋆ p)^k_i = b_i(p^k)`. -/
def controlAdjoint (p : Fin K → Y) : Fin K → EuclideanSpace ℝ (Fin m) :=
  fun k ↦ S.controlAdjointVec (p k)

theorem controlAdjoint_def (p : Fin K → Y) :
    S.controlAdjoint p = fun k ↦ S.controlAdjointVec (p k) := by rfl

@[simp, grind =]
theorem controlAdjoint_apply (p : Fin K → Y) (k : Fin K) (i : Fin m) :
    S.controlAdjoint p k i = S.b i (p k) := by rfl

theorem controlAdjoint_sub (p₁ p₂ : Fin K → Y) :
    S.controlAdjoint (p₁ - p₂) = S.controlAdjoint p₁ - S.controlAdjoint p₂ := by
  funext k; exact S.controlAdjointVec_sub (p₁ k) (p₂ k)

/-- Adjoint identity `⟪B⋆ v, u⟫_{ℝ^m} = b(u, v)`. -/
theorem inner_controlAdjointVec (v : Y) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪S.controlAdjointVec v, u⟫_ℝ = S.controlForm u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, controlForm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [star_trivial, controlAdjointVec_apply, mul_comm]

/-- Time-summed adjoint identity `(B⋆ p, u)_U = τ * ∑ k, b(u^k, p^k)`. -/
theorem controlInner_controlAdjoint (p : Fin K → Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlInner S.τ (S.controlAdjoint p) u = S.τ * ∑ k : Fin K, S.controlForm (u k) (p k) := by
  rw [controlInner_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ S.inner_controlAdjointVec (p k) (u k)

/-- The sum of squared dual norms of the control functionals `∑ i, ‖b_i‖_{Y'}²`. -/
def controlDualNormSq : ℝ := ∑ i : Fin m, ‖S.b i‖ ^ 2

theorem controlDualNormSq_def : S.controlDualNormSq = ∑ i : Fin m, ‖S.b i‖ ^ 2 := by rfl

theorem controlDualNormSq_nonneg : 0 ≤ S.controlDualNormSq :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Cauchy–Schwarz bound `|b(u, v)| ≤ (∑ i, ‖b_i‖²) ^ (1/2) * ‖u‖_{ℝ^m} * ‖v‖_Y`. -/
theorem abs_controlForm_le (u : EuclideanSpace ℝ (Fin m)) (v : Y) :
    |S.controlForm u v| ≤ Real.sqrt S.controlDualNormSq * ‖u‖ * ‖v‖ := by
  rw [controlForm_def, controlDualNormSq_def]
  have h1 : |∑ i : Fin m, S.b i v * u i| ≤ ∑ i : Fin m, ‖S.b i‖ * ‖v‖ * |u i| := by
    calc |∑ i : Fin m, S.b i v * u i|
        ≤ ∑ i : Fin m, |S.b i v * u i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, |S.b i v| * |u i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin m, (‖S.b i‖ * ‖v‖) * |u i| := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right ((S.b i).le_opNorm v) (abs_nonneg _)
  have h2 : ∑ i : Fin m, ‖S.b i‖ * |u i| ≤
      Real.sqrt (∑ i : Fin m, ‖S.b i‖ ^ 2) * ‖u‖ := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i : Fin m ↦ ‖S.b i‖)
      (fun i : Fin m ↦ |u i|)
    have hu : Real.sqrt (∑ i : Fin m, |u i| ^ 2) = ‖u‖ := by
      rw [EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs]
    simpa only [hu] using hcs
  calc |∑ i : Fin m, S.b i v * u i|
      ≤ ∑ i : Fin m, ‖S.b i‖ * ‖v‖ * |u i| := h1
    _ = (∑ i : Fin m, ‖S.b i‖ * |u i|) * ‖v‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ Real.sqrt (∑ i : Fin m, ‖S.b i‖ ^ 2) * ‖u‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg v)

/-- Coercivity of `S.a` in the sense of Mathlib's `IsCoercive`. -/
theorem isCoercive_a : IsCoercive S.a := by
  refine ⟨S.αLB, S.hαLB_pos, fun v ↦ ?_⟩
  simpa only [mul_assoc, sq] using S.ha_coercive v

/-- The single-step implicit Euler bilinear form `M_τ(w, v) = m(w, v) + τ * a(w, v)`. -/
def stepForm : Y →L[ℝ] Y →L[ℝ] ℝ := S.massBilin + S.τ • S.a

theorem stepForm_def : S.stepForm = S.massBilin + S.τ • S.a := by rfl

@[simp, grind =]
theorem stepForm_apply (w v : Y) : S.stepForm w v = S.mass w v + S.τ * S.a w v := by
  simp [stepForm_def]

/-- The single-step Euler bilinear form `m + τ a` is coercive with constant `τ * α_LB > 0`. -/
theorem isCoercive_stepForm : IsCoercive S.stepForm := by
  refine ⟨S.τ * S.αLB, mul_pos S.hτ_pos S.hαLB_pos, fun v ↦ ?_⟩
  rw [stepForm_apply]
  have hm := S.mass_self_nonneg v
  have ha := S.ha_coercive v
  have h1 : S.τ * (S.αLB * ‖v‖ ^ 2) ≤ S.τ * S.a v v :=
    mul_le_mul_of_nonneg_left ha S.hτ_pos.le
  nlinarith

/-- The control input linear functional `v ↦ b(u, v)` as an element of `StrongDual ℝ Y`. -/
def controlDual (u : EuclideanSpace ℝ (Fin m)) : StrongDual ℝ Y :=
  ∑ i : Fin m, u i • S.b i

theorem controlDual_def (u : EuclideanSpace ℝ (Fin m)) :
    S.controlDual u = ∑ i : Fin m, u i • S.b i := by rfl

@[simp, grind =]
theorem controlDual_apply (u : EuclideanSpace ℝ (Fin m)) (v : Y) :
    S.controlDual u v = S.controlForm u v := by
  simp only [controlDual_def, controlForm_def, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The observation linear functional `v ↦ (z, v)_D` as an element of `StrongDual ℝ Y`. -/
def obsDual (z : Y) : StrongDual ℝ Y :=
  S.obs.gelfandDual (S.obs z)

theorem obsDual_def (z : Y) : S.obsDual z = S.obs.gelfandDual (S.obs z) := by rfl

@[simp, grind =]
theorem obsDual_apply (z v : Y) : S.obsDual z v = S.obsInner z v := by
  simp [obsDual_def, obsInner_def]

/-! ### 3. Cost Functional and Running Cost -/

/-- Stage (running) cost `l(y, u; y_d, u_d) = (σ₁/2) τ |y - y_d|_D² + (λ/2) τ ‖u - u_d‖²`
(Section 1.4, Eq. (17)). -/
def runningCost (y_d : Y) (u_d : EuclideanSpace ℝ (Fin m))
    (y : Y) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (S.σ₁ / 2) * S.τ * S.obsInner (y - y_d) (y - y_d) +
    (S.lam / 2) * S.τ * ‖u - u_d‖ ^ 2

theorem runningCost_def (y_d : Y) (u_d : EuclideanSpace ℝ (Fin m))
    (y : Y) (u : EuclideanSpace ℝ (Fin m)) :
    S.runningCost y_d u_d y u =
      (S.σ₁ / 2) * S.τ * S.obsInner (y - y_d) (y - y_d) +
        (S.lam / 2) * S.τ * ‖u - u_d‖ ^ 2 := by rfl

theorem runningCost_nonneg (y_d : Y) (u_d : EuclideanSpace ℝ (Fin m))
    (y : Y) (u : EuclideanSpace ℝ (Fin m)) :
    0 ≤ S.runningCost y_d u_d y u := by
  rw [runningCost_def]
  have h1 := S.obsInner_self_nonneg (y - y_d)
  have h2 := S.hσ₁_nonneg
  have h3 := S.hτ_pos.le
  have h4 := S.hlam_pos.le
  positivity

/-- Finite-horizon discretized cost functional `J(y, u; μ)` (`eq:FE_cost_functional`):
`(σ₁/2) τ ∑_{k=1}^K |y^k - y_d^k|_D² + (σ₂/2) |y^K - y_d^K|_D² + (λ/2) τ ∑_{k=1}^K ‖u^k - u_d^k‖²`.
-/
def costFunctional (hK : 0 < K)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y : Fin (K + 1) → Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (S.σ₁ / 2) * S.τ * ∑ k : Fin K, S.obsInner (y k.succ - y_d k) (y k.succ - y_d k) +
    (S.σ₂ / 2) * S.obsInner (y (Fin.last K) - y_d (lastStep hK))
      (y (Fin.last K) - y_d (lastStep hK)) +
    (S.lam / 2) * controlNormSq S.τ (u - u_d)

theorem costFunctional_def (hK : 0 < K)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y : Fin (K + 1) → Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.costFunctional hK y_d u_d y u =
      (S.σ₁ / 2) * S.τ * ∑ k : Fin K, S.obsInner (y k.succ - y_d k) (y k.succ - y_d k) +
        (S.σ₂ / 2) * S.obsInner (y (Fin.last K) - y_d (lastStep hK))
          (y (Fin.last K) - y_d (lastStep hK)) +
        (S.lam / 2) * controlNormSq S.τ (u - u_d) := by rfl

theorem costFunctional_nonneg (hK : 0 < K)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y : Fin (K + 1) → Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    0 ≤ S.costFunctional hK y_d u_d y u := by
  rw [costFunctional_def]
  have h1 : 0 ≤ ∑ k : Fin K, S.obsInner (y k.succ - y_d k) (y k.succ - y_d k) :=
    Finset.sum_nonneg fun k _ ↦ S.obsInner_self_nonneg _
  have h2 := S.obsInner_self_nonneg (y (Fin.last K) - y_d (lastStep hK))
  have h3 := controlNormSq_nonneg S.hτ_pos.le (u - u_d)
  have hσ1 := S.hσ₁_nonneg
  have hσ2 := S.hσ₂_nonneg
  have hτ := S.hτ_pos.le
  have hlam := S.hlam_pos.le
  positivity

/-! ### 4. Truth and Reduced Basis First-Order Optimality Systems -/

/-- Truth discrete state equation (`eq:FE_OCPSystem`a–b) with initial condition `y^0 = y₀`:
`m(y^k - y^{k-1}, φ) + τ a(y^k, φ) = τ b(u^k, φ)` for all `φ ∈ Y` and `k ∈ {1, ..., K}`. -/
@[expose] def IsStateSolution (y₀ : Y) (u : Fin K → EuclideanSpace ℝ (Fin m))
    (y : Fin (K + 1) → Y) : Prop :=
  y 0 = y₀ ∧
    ∀ (k : Fin K) (φ : Y),
      S.mass (y k.succ - y k.castSucc) φ + S.τ * S.a (y k.succ) φ = S.τ * S.controlForm (u k) φ

theorem isStateSolution_iff (y₀ : Y) (u : Fin K → EuclideanSpace ℝ (Fin m))
    (y : Fin (K + 1) → Y) :
    S.IsStateSolution y₀ u y ↔
      y 0 = y₀ ∧
        ∀ (k : Fin K) (φ : Y),
          S.mass (y k.succ - y k.castSucc) φ + S.τ * S.a (y k.succ) φ =
            S.τ * S.controlForm (u k) φ := by exact Iff.rfl

/-- Truth discrete adjoint equation (`eq:FE_OCPSystem`c–d):
for `k < K - 1`, `m(φ, p^k - p^{k+1}) + τ a(φ, p^k) = τ σ₁ (y_d^k - y^k, φ)_D`;
at `k = K - 1`, `m(φ, p^K) + τ a(φ, p^K) = (τ σ₁ + σ₂) (y_d^K - y^K, φ)_D`. -/
@[expose] def IsAdjointSolution (hK : 0 < K) (y_d : Fin K → Y)
    (y : Fin (K + 1) → Y) (p : Fin K → Y) : Prop :=
  (∀ (k : Fin K) (hk : k.val + 1 < K) (φ : Y),
    S.mass φ (p k - p ⟨k.val + 1, hk⟩) + S.τ * S.a φ (p k) =
      S.τ * S.σ₁ * S.obsInner (y_d k - y k.succ) φ) ∧
  (∀ φ : Y,
    S.mass φ (p (lastStep hK)) + S.τ * S.a φ (p (lastStep hK)) =
      (S.τ * S.σ₁ + S.σ₂) * S.obsInner (y_d (lastStep hK) - y (Fin.last K)) φ)

theorem isAdjointSolution_iff (hK : 0 < K) (y_d : Fin K → Y)
    (y : Fin (K + 1) → Y) (p : Fin K → Y) :
    S.IsAdjointSolution hK y_d y p ↔
      (∀ (k : Fin K) (hk : k.val + 1 < K) (φ : Y),
        S.mass φ (p k - p ⟨k.val + 1, hk⟩) + S.τ * S.a φ (p k) =
          S.τ * S.σ₁ * S.obsInner (y_d k - y k.succ) φ) ∧
      (∀ φ : Y,
        S.mass φ (p (lastStep hK)) + S.τ * S.a φ (p (lastStep hK)) =
          (S.τ * S.σ₁ + S.σ₂) * S.obsInner (y_d (lastStep hK) - y (Fin.last K)) φ) := by
  exact Iff.rfl

/-- Control optimality variational inequality (`eq:FE_OCPOptimalityInequality` /
`eq:RB_OCPOptimalityInequality`):
`u ∈ U_ad` and `(λ (u - u_d) - B⋆ p, ψ - u)_U ≥ 0` for all `ψ ∈ U_ad`. -/
@[expose] def IsControlOptimal (U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m)))
    (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (p : Fin K → Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) : Prop :=
  u ∈ U_ad ∧
    ∀ ψ ∈ U_ad, 0 ≤ controlInner S.τ (S.lam • (u - u_d) - S.controlAdjoint p) (ψ - u)

theorem isControlOptimal_iff (U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m)))
    (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (p : Fin K → Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.IsControlOptimal U_ad u_d p u ↔
      u ∈ U_ad ∧
        ∀ ψ ∈ U_ad, 0 ≤ controlInner S.τ (S.lam • (u - u_d) - S.controlAdjoint p) (ψ - u) := by
  exact Iff.rfl

/-- Truth first-order optimality triple `(y*, p*, u*)` satisfying (`eq:FE_OCPSystem`). -/
@[expose] def IsOptimalityTriple (hK : 0 < K) (U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m)))
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y : Fin (K + 1) → Y) (p : Fin K → Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) : Prop :=
  S.IsStateSolution y₀ u y ∧
  S.IsAdjointSolution hK y_d y p ∧
  S.IsControlOptimal U_ad u_d p u

theorem isOptimalityTriple_iff (hK : 0 < K) (U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m)))
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y : Fin (K + 1) → Y) (p : Fin K → Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.IsOptimalityTriple hK U_ad y₀ y_d u_d y p u ↔
      S.IsStateSolution y₀ u y ∧
        S.IsAdjointSolution hK y_d y p ∧
        S.IsControlOptimal U_ad u_d p u := by exact Iff.rfl

/-- Reduced basis discrete state equation (`eq:RB_OCPSystem`a–b) on a subspace `Y_N ≤ Y`:
`y_N^k ∈ Y_N`, `m(y_N^0, φ) = m(y₀, φ)` for `φ ∈ Y_N`, and
`m(y_N^k - y_N^{k-1}, φ) + τ a(y_N^k, φ) = τ b(u_N^k, φ)` for `φ ∈ Y_N`. -/
@[expose] def IsReducedStateSolution (Y_N : Submodule ℝ Y) (y₀ : Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (y_N : Fin (K + 1) → Y) : Prop :=
  (∀ k : Fin (K + 1), y_N k ∈ Y_N) ∧
  (∀ φ ∈ Y_N, S.mass (y_N 0) φ = S.mass y₀ φ) ∧
  (∀ (k : Fin K) (φ : Y), φ ∈ Y_N →
    S.mass (y_N k.succ - y_N k.castSucc) φ + S.τ * S.a (y_N k.succ) φ =
      S.τ * S.controlForm (u_N k) φ)

theorem isReducedStateSolution_iff (Y_N : Submodule ℝ Y) (y₀ : Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) (y_N : Fin (K + 1) → Y) :
    S.IsReducedStateSolution Y_N y₀ u_N y_N ↔
      (∀ k : Fin (K + 1), y_N k ∈ Y_N) ∧
      (∀ φ ∈ Y_N, S.mass (y_N 0) φ = S.mass y₀ φ) ∧
      (∀ (k : Fin K) (φ : Y), φ ∈ Y_N →
        S.mass (y_N k.succ - y_N k.castSucc) φ + S.τ * S.a (y_N k.succ) φ =
          S.τ * S.controlForm (u_N k) φ) := by exact Iff.rfl

/-- Reduced basis discrete adjoint equation (`eq:RB_OCPSystem`c–d) on a subspace `Y_N ≤ Y`. -/
@[expose] def IsReducedAdjointSolution (Y_N : Submodule ℝ Y) (hK : 0 < K) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) : Prop :=
  (∀ k : Fin K, p_N k ∈ Y_N) ∧
  (∀ (k : Fin K) (hk : k.val + 1 < K) (φ : Y), φ ∈ Y_N →
    S.mass φ (p_N k - p_N ⟨k.val + 1, hk⟩) + S.τ * S.a φ (p_N k) =
      S.τ * S.σ₁ * S.obsInner (y_d k - y_N k.succ) φ) ∧
  (∀ φ ∈ Y_N,
    S.mass φ (p_N (lastStep hK)) + S.τ * S.a φ (p_N (lastStep hK)) =
      (S.τ * S.σ₁ + S.σ₂) * S.obsInner (y_d (lastStep hK) - y_N (Fin.last K)) φ)

theorem isReducedAdjointSolution_iff (Y_N : Submodule ℝ Y) (hK : 0 < K) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) :
    S.IsReducedAdjointSolution Y_N hK y_d y_N p_N ↔
      (∀ k : Fin K, p_N k ∈ Y_N) ∧
      (∀ (k : Fin K) (hk : k.val + 1 < K) (φ : Y), φ ∈ Y_N →
        S.mass φ (p_N k - p_N ⟨k.val + 1, hk⟩) + S.τ * S.a φ (p_N k) =
          S.τ * S.σ₁ * S.obsInner (y_d k - y_N k.succ) φ) ∧
      (∀ φ ∈ Y_N,
        S.mass φ (p_N (lastStep hK)) + S.τ * S.a φ (p_N (lastStep hK)) =
          (S.τ * S.σ₁ + S.σ₂) * S.obsInner (y_d (lastStep hK) - y_N (Fin.last K)) φ) := by
  exact Iff.rfl

/-- Reduced basis first-order optimality triple `(y_N*, p_N*, u_N*)` satisfying
(`eq:RB_OCPSystem`). -/
@[expose] def IsReducedOptimalityTriple (Y_N : Submodule ℝ Y) (hK : 0 < K)
    (U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m)))
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : Prop :=
  S.IsReducedStateSolution Y_N y₀ u_N y_N ∧
  S.IsReducedAdjointSolution Y_N hK y_d y_N p_N ∧
  S.IsControlOptimal U_ad u_d p_N u_N

theorem isReducedOptimalityTriple_iff (Y_N : Submodule ℝ Y) (hK : 0 < K)
    (U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m)))
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.IsReducedOptimalityTriple Y_N hK U_ad y₀ y_d u_d y_N p_N u_N ↔
      S.IsReducedStateSolution Y_N y₀ u_N y_N ∧
        S.IsReducedAdjointSolution Y_N hK y_d y_N p_N ∧
        S.IsControlOptimal U_ad u_d p_N u_N := by exact Iff.rfl

end ParabolicOcp

end Papers.arxiv_2111_00597
