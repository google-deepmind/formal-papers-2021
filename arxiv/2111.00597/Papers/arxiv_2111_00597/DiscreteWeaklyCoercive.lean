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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2111_00597.TimeVaryingErrorBounds

/-!
# Discrete Weakly Coercive Parabolic Optimal Control via Exponential Time-Scaling

Formalizes Section 4.2 (`Reduced Basis Approximation and A Posteriori Error Estimation`,
`rb_mpc_arxiv.tex`, lines 1207–1282) of Saskia Dietze and Martin A. Grepl, *"Reduced Order Model
Predictive Control for Parametrized Parabolic Partial Differential Equations"*
(`arXiv:2111.00597v2`, updated `2022-10-25`), under standard Lean axioms:

- `WeaklyCoerciveParabolicOcp`: discrete parabolic optimal control data whose spatial bilinear
  form satisfies a Gårding inequality `αLB * ‖v‖² ≤ a(v, v) + δ * ⟪embed v, embed v⟫_ℝ` with
  `δ ≥ 0` and `αLB > 0`.
- Discrete temporal exponential transformations `expScaleControl`, `expScaleState`, and continuous
  linear equivalence `expScaleControlEquiv` preserving nonemptiness, closedness, convexity, full
  space `Set.univ`, and box constraints, together with the horizon control-norm bound
  `controlNorm_expScaleControl_le` (eq. (82), line 1219).
- Weakly coercive cost functional `weakCostFunctional`, coercive shifted problems `toParabolicOcp`
  and `toTimeVaryingParabolicOcp` (verifying eq. (81), lines 1214–1216), exact cost identity
  `weakCostFunctional_expScale_eq_tvCostFunctional` (eq. (87), line 1250), and the rescaled
  Backward Euler equation satisfied by exponentially reconstructed trajectories.
- Reconstructed truth and reduced optimal triples and optimal values (`reconstructedOptimalTriple`,
  `reconstructedReducedOptimalTriple`, `reconstructedOptimalValue`,
  `reconstructedReducedOptimalValue`), the optimal control error bound
  `expControlError_le_deltaControl` (`prop:ExpOptControlErrBound`, eq. (83), line 1225), and the
  exponential-factor-free cost functional error bounds
  `reconstructedOptimalValue_sub_le_tvDeltaOptCostConstrained` and
  `abs_reconstructedOptimalValue_sub_le_tvDeltaOptCostUnconstrained` (eqs. (88)–(89),
  lines 1257–1281).

## Source correspondence

- `rb_mpc_arxiv.tex`: Section 4.2 (`1207–1282`, eqs. (81)–(89),
  `prop:ExpOptControlErrBound`, cost functional error bound Proposition 4.2).

## Formalization Notes

Because continuous exponential scaling `ŷ(t) = e^{-δ t} y(t)` does not commute with standard
Backward Euler time-stepping when `δ > 0` and `τ > 0`, the discrete error bounds hold sharply for
the trajectories reconstructed from `(\hat{P})` and `(\hat{P}_N)` (satisfying the rescaled Backward
Euler equation `rescaled_stateSolution_iff`); see `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2111_00597

/-- Parametrized weakly coercive (Gårding) time-discrete parabolic optimal control problem
(Section 4.2), where `a` satisfies `αLB * ‖v‖² ≤ a(v, v) + δ * ⟪embed v, embed v⟫_ℝ` with `δ ≥ 0`
and `αLB > 0`. -/
structure WeaklyCoerciveParabolicOcp (Y H H_D : Type*) (m : ℕ)
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H_D] [InnerProductSpace ℝ H_D] where
  /-- Embedding `ι : Y →L[ℝ] H` inducing the $L^2(\Omega)$ mass inner product. -/
  embed : Y →L[ℝ] H
  /-- Subdomain observation restriction `ι_D : Y →L[ℝ] H_D`. -/
  obs : Y →L[ℝ] H_D
  /-- Observation-to-`Y` embedding constant `cD ≥ 0`. -/
  cD : ℝ
  /-- Nonnegativity of `cD`. -/
  hC_D_nonneg : 0 ≤ cD
  /-- Subdomain-to-`Y` norm bound `‖obs v‖ ≤ cD * ‖v‖`. -/
  hobs_le_C_D : ∀ v : Y, ‖obs v‖ ≤ cD * ‖v‖
  /-- Subdomain-to-`H` norm domination `‖obs v‖ ≤ ‖embed v‖`. -/
  hobs_le_embed : ∀ v : Y, ‖obs v‖ ≤ ‖embed v‖
  /-- Continuous spatial bilinear form `a : Y →L[ℝ] Y →L[ℝ] ℝ`. -/
  a : Y →L[ℝ] Y →L[ℝ] ℝ
  /-- Gårding shift parameter `δ ≥ 0`. -/
  δ : ℝ
  /-- Nonnegativity of `δ`. -/
  hδ_nonneg : 0 ≤ δ
  /-- Coercivity lower bound `α_LB > 0` for the shifted form `a + δ m`. -/
  αLB : ℝ
  /-- Positivity of `α_LB`. -/
  hαLB_pos : 0 < αLB
  /-- Gårding inequality `αLB * ‖v‖² ≤ a(v, v) + δ * ⟪embed v, embed v⟫_ℝ`. -/
  ha_garding : ∀ v : Y, αLB * ‖v‖ ^ 2 ≤ a v v + δ * ⟪embed v, embed v⟫_ℝ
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

namespace WeaklyCoerciveParabolicOcp

/-! ### 1. Discrete Temporal Exponential Transformations -/

section ExpScale

variable {Y : Type*} {m K : ℕ}

/-- Discrete exponential control scaling `(expScaleControl r τ u)^k = exp(r (k + 1) τ) • u^k` at
time `t^{k+1} = (k.val + 1) τ` (`rb_mpc_arxiv.tex`, lines 1218, 1249). -/
def expScaleControl (r τ : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K) :
    EuclideanSpace ℝ (Fin m) :=
  Real.exp (r * ((k.val : ℝ) + 1) * τ) • u k

theorem expScaleControl_def (r τ : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    expScaleControl r τ u = fun k ↦ Real.exp (r * ((k.val : ℝ) + 1) * τ) • u k := by rfl

@[simp, grind =]
theorem expScaleControl_apply (r τ : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin m)) (k : Fin K) :
    expScaleControl r τ u k = Real.exp (r * ((k.val : ℝ) + 1) * τ) • u k := by rfl

/-- Discrete exponential state scaling `(expScaleState r τ y)^i = exp(r i τ) • y^i` for
`i : Fin (K + 1)` (`rb_mpc_arxiv.tex`, line 1249). -/
def expScaleState [SMul ℝ Y] (r τ : ℝ) (y : Fin (K + 1) → Y) (i : Fin (K + 1)) : Y :=
  Real.exp (r * (i.val : ℝ) * τ) • y i

theorem expScaleState_def [SMul ℝ Y] (r τ : ℝ) (y : Fin (K + 1) → Y) :
    expScaleState r τ y = fun i ↦ Real.exp (r * (i.val : ℝ) * τ) • y i := by rfl

@[simp, grind =]
theorem expScaleState_apply [SMul ℝ Y] (r τ : ℝ) (y : Fin (K + 1) → Y) (i : Fin (K + 1)) :
    expScaleState r τ y i = Real.exp (r * (i.val : ℝ) * τ) • y i := by rfl

theorem expScaleState_zero [MulAction ℝ Y] (r τ : ℝ) (y : Fin (K + 1) → Y) :
    expScaleState r τ y 0 = y 0 := by
  simp [expScaleState_apply]

theorem expScaleState_succ [SMul ℝ Y] (r τ : ℝ) (y : Fin (K + 1) → Y) (k : Fin K) :
    expScaleState r τ y k.succ = Real.exp (r * ((k.val : ℝ) + 1) * τ) • y k.succ := by
  simp [expScaleState_apply, Nat.cast_add, Nat.cast_one]

theorem expScaleState_last [SMul ℝ Y] (r τ : ℝ) (y : Fin (K + 1) → Y) :
    expScaleState r τ y (Fin.last K) = Real.exp (r * (K : ℝ) * τ) • y (Fin.last K) := by
  simp [expScaleState_apply]

@[simp, grind =]
theorem expScaleControl_neg_cancel (r τ : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    expScaleControl (-r) τ (expScaleControl r τ u) = u := by
  funext k; simp only [expScaleControl_apply, smul_smul, ← Real.exp_add]
  have h : -r * ((k.val : ℝ) + 1) * τ + r * ((k.val : ℝ) + 1) * τ = 0 := by ring
  rw [h, Real.exp_zero, one_smul]

@[simp, grind =]
theorem expScaleControl_cancel_neg (r τ : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    expScaleControl r τ (expScaleControl (-r) τ u) = u := by
  simpa only [neg_neg] using expScaleControl_neg_cancel (-r) τ u

@[simp, grind =]
theorem expScaleState_neg_cancel [MulAction ℝ Y] (r τ : ℝ) (y : Fin (K + 1) → Y) :
    expScaleState (-r) τ (expScaleState r τ y) = y := by
  funext i; simp only [expScaleState_apply, smul_smul, ← Real.exp_add]
  have h : -r * (i.val : ℝ) * τ + r * (i.val : ℝ) * τ = 0 := by ring
  rw [h, Real.exp_zero, one_smul]

@[simp, grind =]
theorem expScaleState_cancel_neg [MulAction ℝ Y] (r τ : ℝ) (y : Fin (K + 1) → Y) :
    expScaleState r τ (expScaleState (-r) τ y) = y := by
  simpa only [neg_neg] using expScaleState_neg_cancel (-r) τ y

theorem expScaleControl_add (r τ : ℝ) (u v : Fin K → EuclideanSpace ℝ (Fin m)) :
    expScaleControl r τ (u + v) = expScaleControl r τ u + expScaleControl r τ v := by
  funext k; simp [expScaleControl_apply, smul_add]

theorem expScaleControl_sub (r τ : ℝ) (u v : Fin K → EuclideanSpace ℝ (Fin m)) :
    expScaleControl r τ (u - v) = expScaleControl r τ u - expScaleControl r τ v := by
  funext k; simp [expScaleControl_apply, smul_sub]

theorem expScaleControl_smul (r τ c : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    expScaleControl r τ (c • u) = c • expScaleControl r τ u := by
  funext k; simp only [expScaleControl_apply, Pi.smul_apply, smul_smul]; rw [mul_comm]

theorem expScaleState_add [AddCommGroup Y] [Module ℝ Y] (r τ : ℝ) (y z : Fin (K + 1) → Y) :
    expScaleState r τ (y + z) = expScaleState r τ y + expScaleState r τ z := by
  funext i; simp [expScaleState_apply, smul_add]

theorem expScaleState_sub [AddCommGroup Y] [Module ℝ Y] (r τ : ℝ) (y z : Fin (K + 1) → Y) :
    expScaleState r τ (y - z) = expScaleState r τ y - expScaleState r τ z := by
  funext i; simp [expScaleState_apply, smul_sub]

theorem expScaleState_smul [AddCommGroup Y] [Module ℝ Y] (r τ c : ℝ) (y : Fin (K + 1) → Y) :
    expScaleState r τ (c • y) = c • expScaleState r τ y := by
  funext i; simp only [expScaleState_apply, Pi.smul_apply, smul_smul]; rw [mul_comm]

private lemma continuous_expScaleControl (r τ : ℝ) :
    Continuous (expScaleControl r τ :
      (Fin K → EuclideanSpace ℝ (Fin m)) → (Fin K → EuclideanSpace ℝ (Fin m))) :=
  continuous_pi fun k ↦
    (continuous_const : Continuous fun _ : Fin K → EuclideanSpace ℝ (Fin m) ↦
      Real.exp (r * ((k.val : ℝ) + 1) * τ)).smul (continuous_apply k)

/-- Discrete exponential control scaling as a continuous linear equivalence on
`Fin K → EuclideanSpace ℝ (Fin m)`. -/
def expScaleControlEquiv (r τ : ℝ) :
    (Fin K → EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (Fin K → EuclideanSpace ℝ (Fin m)) where
  toLinearEquiv :=
    { toFun := expScaleControl r τ
      map_add' := expScaleControl_add r τ
      map_smul' := expScaleControl_smul r τ
      invFun := expScaleControl (-r) τ
      left_inv := expScaleControl_neg_cancel r τ
      right_inv := expScaleControl_cancel_neg r τ }
  continuous_toFun := continuous_expScaleControl r τ
  continuous_invFun := continuous_expScaleControl (-r) τ

@[simp, grind =]
theorem expScaleControlEquiv_apply (r τ : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    expScaleControlEquiv r τ u = expScaleControl r τ u := by rfl

@[simp, grind =]
theorem expScaleControlEquiv_symm_apply (r τ : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    (expScaleControlEquiv r τ).symm u = expScaleControl (-r) τ u := by rfl

theorem nonempty_image_expScaleControl (r τ : ℝ)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} (hne : U_ad.Nonempty) :
    (expScaleControl r τ '' U_ad).Nonempty := hne.image _

theorem isClosed_image_expScaleControl (r τ : ℝ)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} (hclosed : IsClosed U_ad) :
    IsClosed (expScaleControl r τ '' U_ad) :=
  (expScaleControlEquiv r τ).toHomeomorph.isClosed_image.mpr hclosed

theorem convex_image_expScaleControl (r τ : ℝ)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))} (hconv : Convex ℝ U_ad) :
    Convex ℝ (expScaleControl r τ '' U_ad) :=
  hconv.linear_image (expScaleControlEquiv r τ).toLinearMap

theorem image_expScaleControl_univ (r τ : ℝ) :
    expScaleControl r τ '' (Set.univ : Set (Fin K → EuclideanSpace ℝ (Fin m))) = Set.univ :=
  Set.image_univ_of_surjective (expScaleControlEquiv r τ).surjective

theorem image_expScaleControl_admissibleSet (r τ : ℝ)
    (u_a u_b : Fin K → EuclideanSpace ℝ (Fin m)) :
    expScaleControl r τ '' admissibleSet u_a u_b =
      admissibleSet (expScaleControl r τ u_a) (expScaleControl r τ u_b) := by
  ext v; simp only [Set.mem_image, mem_admissibleSet_iff]
  refine ⟨?_, fun hv ↦ ⟨expScaleControl (-r) τ v, fun k i ↦ ?_,
    expScaleControl_cancel_neg r τ v⟩⟩
  · rintro ⟨u, hu, rfl⟩ k i
    simp only [expScaleControl_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hu k i).1 (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_left (hu k i).2 (Real.exp_pos _).le⟩
  · have hvi := hv k i
    simp only [expScaleControl_apply, PiLp.smul_apply, smul_eq_mul] at hvi ⊢
    have hmul : ∀ a : ℝ,
        Real.exp (-r * ((k.val : ℝ) + 1) * τ) * (Real.exp (r * ((k.val : ℝ) + 1) * τ) * a) =
          a := fun a ↦ by
      rw [← mul_assoc, ← Real.exp_add,
        show -r * ((k.val : ℝ) + 1) * τ + r * ((k.val : ℝ) + 1) * τ = 0 by ring,
        Real.exp_zero, one_mul]
    have hexp_nn := (Real.exp_pos (-r * ((k.val : ℝ) + 1) * τ)).le
    exact ⟨(hmul (u_a k i)).symm.trans_le (mul_le_mul_of_nonneg_left hvi.1 hexp_nn),
      (mul_le_mul_of_nonneg_left hvi.2 hexp_nn).trans_eq (hmul (u_b k i))⟩

private lemma step_le_horizon {K : ℕ} (k : Fin K) : (k.val : ℝ) + 1 ≤ (K : ℝ) := by
  exact_mod_cast Nat.succ_le_of_lt k.isLt

/-- Discrete control energy norm bound under exponential scaling (Section 4.2, eq. (82),
line 1219): for `0 ≤ δ` and `0 ≤ τ`,
`‖expScaleControl δ τ u_hat‖_U ≤ exp(δ K τ) * ‖u_hat‖_U`. -/
theorem controlNorm_expScaleControl_le {δ τ : ℝ} (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (u_hat : Fin K → EuclideanSpace ℝ (Fin m)) :
    controlNorm τ (expScaleControl δ τ u_hat) ≤
      Real.exp (δ * (K : ℝ) * τ) * controlNorm τ u_hat := by
  have hsq : controlNormSq τ (expScaleControl δ τ u_hat) ≤
      Real.exp (δ * (K : ℝ) * τ) ^ 2 * controlNormSq τ u_hat := by
    rw [controlNormSq_def, controlNormSq_def, ← mul_assoc,
      mul_comm (Real.exp (δ * (K : ℝ) * τ) ^ 2) τ, mul_assoc, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [expScaleControl_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
    have hexp : Real.exp (δ * ((k.val : ℝ) + 1) * τ) ≤ Real.exp (δ * (K : ℝ) * τ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (step_le_horizon k) hδ) hτ)
    have hpow : Real.exp (δ * ((k.val : ℝ) + 1) * τ) ^ 2 * ‖u_hat k‖ ^ 2 ≤
        Real.exp (δ * (K : ℝ) * τ) ^ 2 * ‖u_hat k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hexp 2) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left hpow hτ).trans_eq (by ring)
  rw [controlNorm_def, controlNorm_def, ← Real.sqrt_sq (Real.exp_pos _).le,
    ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

end ExpScale

/-! ### 2. Weakly Coercive Cost Functional and Transformed Coercive Problem -/

variable {Y H H_D : Type*} {m K : ℕ}
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup H_D] [InnerProductSpace ℝ H_D]
variable (W : WeaklyCoerciveParabolicOcp Y H H_D m)

/-- Weakly coercive finite-horizon discrete cost functional `J(y, u; μ)` (`eq:FE_cost_functional`,
Section 4.2 line 1250). -/
def weakCostFunctional (hK : 0 < K)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y : Fin (K + 1) → Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (W.σ₁ / 2) * W.τ * ∑ k : Fin K, ⟪W.obs (y k.succ - y_d k), W.obs (y k.succ - y_d k)⟫_ℝ +
    (W.σ₂ / 2) * ⟪W.obs (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK)),
      W.obs (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK))⟫_ℝ +
    (W.lam / 2) * controlNormSq W.τ (u - u_d)

theorem weakCostFunctional_def (hK : 0 < K)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y : Fin (K + 1) → Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    W.weakCostFunctional hK y_d u_d y u =
      (W.σ₁ / 2) * W.τ * ∑ k : Fin K, ⟪W.obs (y k.succ - y_d k), W.obs (y k.succ - y_d k)⟫_ℝ +
        (W.σ₂ / 2) * ⟪W.obs (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK)),
          W.obs (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK))⟫_ℝ +
        (W.lam / 2) * controlNormSq W.τ (u - u_d) := by rfl

theorem weakCostFunctional_nonneg (hK : 0 < K)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y : Fin (K + 1) → Y) (u : Fin K → EuclideanSpace ℝ (Fin m)) :
    0 ≤ W.weakCostFunctional hK y_d u_d y u := by
  rw [weakCostFunctional_def]
  have h1 : 0 ≤ ∑ k : Fin K, ⟪W.obs (y k.succ - y_d k), W.obs (y k.succ - y_d k)⟫_ℝ :=
    Finset.sum_nonneg fun k _ ↦ by rw [real_inner_self_eq_norm_sq]; positivity
  have h2 : 0 ≤ ⟪W.obs (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK)),
      W.obs (y (Fin.last K) - y_d (ParabolicOcp.lastStep hK))⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]; positivity
  have h3 := controlNormSq_nonneg W.hτ_pos.le (u - u_d)
  have hσ₁ := W.hσ₁_nonneg; have hσ₂ := W.hσ₂_nonneg
  have hτ := W.hτ_pos.le; have hlam := W.hlam_pos.le
  positivity

/-- Shifted coercive bilinear form `\hat{a}(w, v) = a(w, v) + δ ⟪embed w, embed v⟫_ℝ`. -/
def shiftedForm : Y →L[ℝ] Y →L[ℝ] ℝ :=
  W.a + W.δ • (W.embed.gelfandDual.comp W.embed)

theorem shiftedForm_def :
    W.shiftedForm = W.a + W.δ • (W.embed.gelfandDual.comp W.embed) := by rfl

@[simp, grind =]
theorem shiftedForm_apply (w v : Y) :
    W.shiftedForm w v = W.a w v + W.δ * ⟪W.embed w, W.embed v⟫_ℝ := by
  simp [shiftedForm_def]

/-- Coercive base `ParabolicOcp` associated with `W` on horizon `K`, storing the extremal cost
bounds `\hat{σ}_{1,\max} = exp(2 δ K τ) σ₁`, `\hat{σ}_2(T) = exp(2 δ K τ) σ₂`, and
`\hat{λ}_{\min} = λ` (Section 4.2, eq. (81), lines 1214–1216). -/
def toParabolicOcp (K : ℕ) : ParabolicOcp Y H H_D m where
  embed := W.embed
  obs := W.obs
  a := W.shiftedForm
  αLB := W.αLB
  hαLB_pos := W.hαLB_pos
  ha_coercive := fun v ↦ by simpa only [shiftedForm_apply] using W.ha_garding v
  hobs_le_embed := W.hobs_le_embed
  cD := W.cD
  hC_D_nonneg := W.hC_D_nonneg
  hobs_le_C_D := W.hobs_le_C_D
  b := W.b
  τ := W.τ
  hτ_pos := W.hτ_pos
  σ₁ := Real.exp (2 * W.δ * (K : ℝ) * W.τ) * W.σ₁
  hσ₁_nonneg := mul_nonneg (Real.exp_pos _).le W.hσ₁_nonneg
  σ₂ := Real.exp (2 * W.δ * (K : ℝ) * W.τ) * W.σ₂
  hσ₂_nonneg := mul_nonneg (Real.exp_pos _).le W.hσ₂_nonneg
  lam := W.lam
  hlam_pos := W.hlam_pos

@[simp, grind =]
theorem toParabolicOcp_embed (K : ℕ) : (W.toParabolicOcp K).embed = W.embed := by rfl

@[simp, grind =]
theorem toParabolicOcp_obs (K : ℕ) : (W.toParabolicOcp K).obs = W.obs := by rfl

@[simp, grind =]
theorem toParabolicOcp_a (K : ℕ) : (W.toParabolicOcp K).a = W.shiftedForm := by rfl

@[simp, grind =]
theorem toParabolicOcp_τ (K : ℕ) : (W.toParabolicOcp K).τ = W.τ := by rfl

@[simp, grind =]
theorem toParabolicOcp_σ₁ (K : ℕ) :
    (W.toParabolicOcp K).σ₁ = Real.exp (2 * W.δ * (K : ℝ) * W.τ) * W.σ₁ := by rfl

@[simp, grind =]
theorem toParabolicOcp_σ₂ (K : ℕ) :
    (W.toParabolicOcp K).σ₂ = Real.exp (2 * W.δ * (K : ℝ) * W.τ) * W.σ₂ := by rfl

@[simp, grind =]
theorem toParabolicOcp_lam (K : ℕ) : (W.toParabolicOcp K).lam = W.lam := by rfl

/-- Time-varying coercive discrete optimal control problem `(\hat{P})` associated with `W` on
horizon `K`, with step weights `\hat{σ}_1^k = exp(2 δ (k + 1) τ) σ₁` and
`\hat{λ}^k = exp(2 δ (k + 1) τ) λ` satisfying eq. (81) (lines 1214–1216). -/
def toTimeVaryingParabolicOcp (K : ℕ) : TimeVaryingParabolicOcp Y H H_D m K where
  base := W.toParabolicOcp K
  σ₁Step := fun k ↦ Real.exp (2 * W.δ * ((k.val : ℝ) + 1) * W.τ) * W.σ₁
  hσ₁_step_nonneg := fun _ ↦ mul_nonneg (Real.exp_pos _).le W.hσ₁_nonneg
  hσ₁_step_le := fun k ↦ by
    dsimp only [toParabolicOcp]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) W.hσ₁_nonneg
    have hδ := W.hδ_nonneg; have hτ := W.hτ_pos.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (step_le_horizon k) (by positivity)) hτ
  lamStep := fun k ↦ Real.exp (2 * W.δ * ((k.val : ℝ) + 1) * W.τ) * W.lam
  hlam_step_ge := fun k ↦ by
    dsimp only [toParabolicOcp]
    have hδ := W.hδ_nonneg; have hτ := W.hτ_pos.le
    have h1 : (1 : ℝ) ≤ Real.exp (2 * W.δ * ((k.val : ℝ) + 1) * W.τ) := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 W.hlam_pos.le

@[simp, grind =]
theorem toTimeVaryingParabolicOcp_base (K : ℕ) :
    (W.toTimeVaryingParabolicOcp K).base = W.toParabolicOcp K := by rfl

@[simp, grind =]
theorem toTimeVaryingParabolicOcp_σ₁_step (K : ℕ) (k : Fin K) :
    (W.toTimeVaryingParabolicOcp K).σ₁Step k =
      Real.exp (2 * W.δ * ((k.val : ℝ) + 1) * W.τ) * W.σ₁ := by rfl

@[simp, grind =]
theorem toTimeVaryingParabolicOcp_lam_step (K : ℕ) (k : Fin K) :
    (W.toTimeVaryingParabolicOcp K).lamStep k =
      Real.exp (2 * W.δ * ((k.val : ℝ) + 1) * W.τ) * W.lam := by rfl

/-- Exponentially transformed desired state trajectory
`\hat{y}_d^k = exp(-δ (k + 1) τ) • y_d^k`. -/
def transformedDesiredState (y_d : Fin K → Y) : Fin K → Y :=
  fun k ↦ Real.exp (-W.δ * ((k.val : ℝ) + 1) * W.τ) • y_d k

theorem transformedDesiredState_def (y_d : Fin K → Y) :
    W.transformedDesiredState y_d =
      fun k ↦ Real.exp (-W.δ * ((k.val : ℝ) + 1) * W.τ) • y_d k := by rfl

@[simp, grind =]
theorem transformedDesiredState_apply (y_d : Fin K → Y) (k : Fin K) :
    W.transformedDesiredState y_d k =
      Real.exp (-W.δ * ((k.val : ℝ) + 1) * W.τ) • y_d k := by rfl

/-! ### 3. Exact Cost Identity and Rescaled Backward Euler Equation -/

private lemma exp_pos_mul_neg_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (δ t : ℝ) (a b : E) :
    Real.exp (δ * t) • a - b = Real.exp (δ * t) • (a - Real.exp (-δ * t) • b) := by
  rw [smul_sub, smul_smul, ← Real.exp_add, show δ * t + -δ * t = 0 by ring,
    Real.exp_zero, one_smul]

private lemma exp_sq_eq_exp_two (δ t : ℝ) :
    Real.exp (δ * t) * Real.exp (δ * t) = Real.exp (2 * δ * t) := by
  rw [← Real.exp_add]; congr 1; ring

/-- **Exact discrete cost identity** (Section 4.2, eq. (87), line 1250): for
`y = expScaleState W.δ W.τ y_hat`, `u = expScaleControl W.δ W.τ u_hat`,
`y_d_hat = fun k ↦ exp(-δ (k + 1) τ) • y_d k`, and `u_d_hat = expScaleControl (-W.δ) W.τ u_d`,
`J(y, u) = \hat{J}(y_hat, u_hat)`. -/
theorem weakCostFunctional_expScale_eq_tvCostFunctional (hK : 0 < K)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_hat : Fin (K + 1) → Y) (u_hat : Fin K → EuclideanSpace ℝ (Fin m)) :
    W.weakCostFunctional hK y_d u_d
        (expScaleState W.δ W.τ y_hat) (expScaleControl W.δ W.τ u_hat) =
      (W.toTimeVaryingParabolicOcp K).tvCostFunctional hK
        (fun k ↦ Real.exp (-W.δ * ((k.val : ℝ) + 1) * W.τ) • y_d k)
        (expScaleControl (-W.δ) W.τ u_d) y_hat u_hat := by
  set y_d_hat : Fin K → Y := fun k ↦ Real.exp (-W.δ * ((k.val : ℝ) + 1) * W.τ) • y_d k
  set u_d_hat := expScaleControl (-W.δ) W.τ u_d
  have hobs_sum : ∑ k : Fin K, ⟪W.obs (expScaleState W.δ W.τ y_hat k.succ - y_d k),
        W.obs (expScaleState W.δ W.τ y_hat k.succ - y_d k)⟫_ℝ =
      ∑ k : Fin K, Real.exp (2 * W.δ * ((k.val : ℝ) + 1) * W.τ) *
        (W.toParabolicOcp K).obsInner (y_hat k.succ - y_d_hat k)
          (y_hat k.succ - y_d_hat k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [expScaleState_succ,
      show W.δ * ((k.val : ℝ) + 1) * W.τ = W.δ * (((k.val : ℝ) + 1) * W.τ) by ring,
      exp_pos_mul_neg_smul W.δ (((k.val : ℝ) + 1) * W.τ) (y_hat k.succ) (y_d k),
      show -W.δ * (((k.val : ℝ) + 1) * W.τ) = -W.δ * ((k.val : ℝ) + 1) * W.τ by ring]
    change ⟪W.obs (Real.exp (W.δ * (((k.val : ℝ) + 1) * W.τ)) • (y_hat k.succ - y_d_hat k)),
      W.obs (Real.exp (W.δ * (((k.val : ℝ) + 1) * W.τ)) • (y_hat k.succ - y_d_hat k))⟫_ℝ = _
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      exp_sq_eq_exp_two, show 2 * W.δ * (((k.val : ℝ) + 1) * W.τ) =
        2 * W.δ * ((k.val : ℝ) + 1) * W.τ by ring, ParabolicOcp.obsInner_def]; rfl
  have hlast_idx : (((ParabolicOcp.lastStep hK).val : ℝ) + 1) = (K : ℝ) := by
    rw [ParabolicOcp.lastStep_val]; exact_mod_cast Nat.sub_add_cancel hK
  have hobs_last : ⟪W.obs (expScaleState W.δ W.τ y_hat (Fin.last K) -
          y_d (ParabolicOcp.lastStep hK)),
        W.obs (expScaleState W.δ W.τ y_hat (Fin.last K) -
          y_d (ParabolicOcp.lastStep hK))⟫_ℝ =
      Real.exp (2 * W.δ * (K : ℝ) * W.τ) *
        (W.toParabolicOcp K).obsInner
          (y_hat (Fin.last K) - y_d_hat (ParabolicOcp.lastStep hK))
          (y_hat (Fin.last K) - y_d_hat (ParabolicOcp.lastStep hK)) := by
    have hyd : y_d_hat (ParabolicOcp.lastStep hK) =
        Real.exp (-W.δ * ((K : ℝ) * W.τ)) • y_d (ParabolicOcp.lastStep hK) := by
      dsimp only [y_d_hat]; rw [hlast_idx, mul_assoc]
    rw [expScaleState_last, show W.δ * (K : ℝ) * W.τ = W.δ * ((K : ℝ) * W.τ) by ring,
      exp_pos_mul_neg_smul W.δ ((K : ℝ) * W.τ) (y_hat (Fin.last K))
        (y_d (ParabolicOcp.lastStep hK)), ← hyd, map_smul, real_inner_smul_left,
      real_inner_smul_right, ← mul_assoc, exp_sq_eq_exp_two,
      show 2 * W.δ * ((K : ℝ) * W.τ) = 2 * W.δ * (K : ℝ) * W.τ by ring,
      ParabolicOcp.obsInner_def]; rfl
  have hctrl_sum : ∑ k : Fin K, ‖expScaleControl W.δ W.τ u_hat k - u_d k‖ ^ 2 =
      ∑ k : Fin K, Real.exp (2 * W.δ * ((k.val : ℝ) + 1) * W.τ) *
        ‖u_hat k - u_d_hat k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [expScaleControl_apply,
      show W.δ * ((k.val : ℝ) + 1) * W.τ = W.δ * (((k.val : ℝ) + 1) * W.τ) by ring,
      exp_pos_mul_neg_smul W.δ (((k.val : ℝ) + 1) * W.τ) (u_hat k) (u_d k),
      show -W.δ * (((k.val : ℝ) + 1) * W.τ) = -W.δ * ((k.val : ℝ) + 1) * W.τ by ring]
    change ‖Real.exp (W.δ * (((k.val : ℝ) + 1) * W.τ)) • (u_hat k - u_d_hat k)‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, sq, exp_sq_eq_exp_two,
      show 2 * W.δ * (((k.val : ℝ) + 1) * W.τ) = 2 * W.δ * ((k.val : ℝ) + 1) * W.τ by ring]
  rw [weakCostFunctional_def, TimeVaryingParabolicOcp.tvCostFunctional_def, controlNormSq_def]
  simp only [Pi.sub_apply, toTimeVaryingParabolicOcp_base, toParabolicOcp_τ, toParabolicOcp_σ₂,
    toTimeVaryingParabolicOcp_σ₁_step, toTimeVaryingParabolicOcp_lam_step]
  rw [hobs_sum, hobs_last, hctrl_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  have hs1 : ∑ k : Fin K, (W.σ₁ / 2 * W.τ) * (Real.exp (2 * W.δ * ((k.val : ℝ) + 1) * W.τ) *
        (W.toParabolicOcp K).obsInner (y_hat k.succ - y_d_hat k) (y_hat k.succ - y_d_hat k)) =
      ∑ k : Fin K, W.τ / 2 * (Real.exp (2 * W.δ * ((k.val : ℝ) + 1) * W.τ) * W.σ₁ *
        (W.toParabolicOcp K).obsInner (y_hat k.succ - y_d_hat k)
          (y_hat k.succ - y_d_hat k)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs2 : ∑ k : Fin K, (W.lam / 2) * (W.τ * (Real.exp (2 * W.δ * ((k.val : ℝ) + 1) * W.τ) *
        ‖u_hat k - u_d_hat k‖ ^ 2)) =
      ∑ k : Fin K, (W.τ / 2) * (Real.exp (2 * W.δ * ((k.val : ℝ) + 1) * W.τ) * W.lam *
        ‖u_hat k - u_d_hat k‖ ^ 2) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs1, show W.τ / 2 * ∑ x : Fin K, Real.exp (2 * W.δ * ((x.val : ℝ) + 1) * W.τ) *
      W.lam * ‖u_hat x - u_d_hat x‖ ^ 2 =
    ∑ k : Fin K, (W.τ / 2) * (Real.exp (2 * W.δ * ((k.val : ℝ) + 1) * W.τ) * W.lam *
      ‖u_hat k - u_d_hat k‖ ^ 2) from Finset.mul_sum _ _ _, hs2]; ring

/-- Rescaled Backward Euler equation satisfied by `y = expScaleState W.δ W.τ y_hat` and
`u = expScaleControl W.δ W.τ u_hat` whenever `y_hat` solves
`(W.toParabolicOcp K).IsStateSolution y₀ u_hat y_hat`. -/
theorem rescaled_stateSolution_iff (y₀ : Y)
    (u_hat : Fin K → EuclideanSpace ℝ (Fin m)) (y_hat : Fin (K + 1) → Y) :
    let y := expScaleState W.δ W.τ y_hat
    let u := expScaleControl W.δ W.τ u_hat
    (W.toParabolicOcp K).IsStateSolution y₀ u_hat y_hat ↔
      y 0 = y₀ ∧
        ∀ (k : Fin K) (φ : Y),
          Real.exp (-W.δ * W.τ) * ⟪W.embed (y k.succ), W.embed φ⟫_ℝ -
              ⟪W.embed (y k.castSucc), W.embed φ⟫_ℝ +
            W.τ * Real.exp (-W.δ * W.τ) *
              (W.a (y k.succ) φ + W.δ * ⟪W.embed (y k.succ), W.embed φ⟫_ℝ) =
            W.τ * Real.exp (-W.δ * W.τ) * (W.toParabolicOcp K).controlForm (u k) φ := by
  dsimp only
  rw [expScaleState_zero]
  refine and_congr Iff.rfl (forall_congr' fun k ↦ forall_congr' fun φ ↦ ?_)
  set ek := Real.exp (W.δ * (k.val : ℝ) * W.τ)
  set ek1 := Real.exp (W.δ * ((k.val : ℝ) + 1) * W.τ)
  have he_rel : Real.exp (-W.δ * W.τ) * ek1 = ek := by
    dsimp only [ek, ek1]; rw [← Real.exp_add]; congr 1; ring
  have h1 : ⟪W.embed (expScaleState W.δ W.τ y_hat k.succ), W.embed φ⟫_ℝ =
      ek1 * ⟪W.embed (y_hat k.succ), W.embed φ⟫_ℝ := by
    rw [expScaleState_succ, map_smul, real_inner_smul_left]
  have h2 : ⟪W.embed (expScaleState W.δ W.τ y_hat k.castSucc), W.embed φ⟫_ℝ =
      ek * ⟪W.embed (y_hat k.castSucc), W.embed φ⟫_ℝ := by
    rw [expScaleState_apply, Fin.val_castSucc, map_smul, real_inner_smul_left]
  have h3 : W.a (expScaleState W.δ W.τ y_hat k.succ) φ = ek1 * W.a (y_hat k.succ) φ := by
    rw [expScaleState_succ, map_smul, smul_apply, smul_eq_mul]
  have h4 : (W.toParabolicOcp K).controlForm (expScaleControl W.δ W.τ u_hat k) φ =
      ek1 * (W.toParabolicOcp K).controlForm (u_hat k) φ := by
    rw [expScaleControl_apply, (W.toParabolicOcp K).controlForm_smul_left]
  rw [h1, h2, h3, h4]
  change (W.toParabolicOcp K).mass (y_hat k.succ - y_hat k.castSucc) φ +
      W.τ * (W.toParabolicOcp K).a (y_hat k.succ) φ =
      W.τ * (W.toParabolicOcp K).controlForm (u_hat k) φ ↔ _
  rw [(W.toParabolicOcp K).mass_sub_left, ParabolicOcp.mass_def, ParabolicOcp.mass_def,
    toParabolicOcp_embed, toParabolicOcp_a, shiftedForm_apply]
  have hfactor :
      Real.exp (-W.δ * W.τ) * (ek1 * ⟪W.embed (y_hat k.succ), W.embed φ⟫_ℝ) -
          ek * ⟪W.embed (y_hat k.castSucc), W.embed φ⟫_ℝ +
        W.τ * Real.exp (-W.δ * W.τ) *
          (ek1 * W.a (y_hat k.succ) φ + W.δ * (ek1 * ⟪W.embed (y_hat k.succ), W.embed φ⟫_ℝ)) -
        W.τ * Real.exp (-W.δ * W.τ) * (ek1 * (W.toParabolicOcp K).controlForm (u_hat k) φ) =
      ek * ((⟪W.embed (y_hat k.succ), W.embed φ⟫_ℝ -
          ⟪W.embed (y_hat k.castSucc), W.embed φ⟫_ℝ) +
        W.τ * (W.a (y_hat k.succ) φ + W.δ * ⟪W.embed (y_hat k.succ), W.embed φ⟫_ℝ) -
        W.τ * (W.toParabolicOcp K).controlForm (u_hat k) φ) := by
    calc _ = (Real.exp (-W.δ * W.τ) * ek1) * ⟪W.embed (y_hat k.succ), W.embed φ⟫_ℝ -
            ek * ⟪W.embed (y_hat k.castSucc), W.embed φ⟫_ℝ +
          W.τ * ((Real.exp (-W.δ * W.τ) * ek1) * W.a (y_hat k.succ) φ +
            W.δ * ((Real.exp (-W.δ * W.τ) * ek1) * ⟪W.embed (y_hat k.succ), W.embed φ⟫_ℝ)) -
          W.τ * ((Real.exp (-W.δ * W.τ) * ek1) *
            (W.toParabolicOcp K).controlForm (u_hat k) φ) := by ring
      _ = _ := by rw [he_rel]; ring
  have hek_ne : ek ≠ 0 := Real.exp_ne_zero _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : ek * ((⟪W.embed (y_hat k.succ), W.embed φ⟫_ℝ -
          ⟪W.embed (y_hat k.castSucc), W.embed φ⟫_ℝ) +
        W.τ * (W.a (y_hat k.succ) φ + W.δ * ⟪W.embed (y_hat k.succ), W.embed φ⟫_ℝ) -
        W.τ * (W.toParabolicOcp K).controlForm (u_hat k) φ) = 0 := by
      rw [h, sub_self, mul_zero]
    linarith
  · have h0 : ek * ((⟪W.embed (y_hat k.succ), W.embed φ⟫_ℝ -
          ⟪W.embed (y_hat k.castSucc), W.embed φ⟫_ℝ) +
        W.τ * (W.a (y_hat k.succ) φ + W.δ * ⟪W.embed (y_hat k.succ), W.embed φ⟫_ℝ) -
        W.τ * (W.toParabolicOcp K).controlForm (u_hat k) φ) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hek_ne)

/-! ### 4. Reconstructed Optimal Triples, Control Bounds, and Cost Bounds -/

/-- Truth optimal triple `(ŷ*, p̂*, û*)` of the transformed problem `(\hat{P})`. -/
def transformedOptimalTriple (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    (Fin (K + 1) → Y) × (Fin K → Y) × (Fin K → EuclideanSpace ℝ (Fin m)) :=
  (W.toTimeVaryingParabolicOcp K).tvOptimalTriple hK
    (nonempty_image_expScaleControl (-W.δ) W.τ hne)
    (isClosed_image_expScaleControl (-W.δ) W.τ hclosed)
    (convex_image_expScaleControl (-W.δ) W.τ hconv)
    y₀ (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d)

theorem transformedOptimalTriple_def (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    W.transformedOptimalTriple hK hne hclosed hconv y₀ y_d u_d =
      (W.toTimeVaryingParabolicOcp K).tvOptimalTriple hK
        (nonempty_image_expScaleControl (-W.δ) W.τ hne)
        (isClosed_image_expScaleControl (-W.δ) W.τ hclosed)
        (convex_image_expScaleControl (-W.δ) W.τ hconv)
        y₀ (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d) := by rfl

/-- Reduced optimal triple `(ŷ_N*, p̂_N*, û_N*)` of the transformed RB problem `(\hat{P}_N)`. -/
def transformedReducedOptimalTriple (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive ((W.toTimeVaryingParabolicOcp K).base.massBilin.bilinearComp
      Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    (Fin (K + 1) → Y) × (Fin K → Y) × (Fin K → EuclideanSpace ℝ (Fin m)) :=
  (W.toTimeVaryingParabolicOcp K).reducedTvOptimalTriple Y_N hm hK
    (nonempty_image_expScaleControl (-W.δ) W.τ hne)
    (isClosed_image_expScaleControl (-W.δ) W.τ hclosed)
    (convex_image_expScaleControl (-W.δ) W.τ hconv)
    y₀ (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d)

theorem transformedReducedOptimalTriple_def (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive ((W.toTimeVaryingParabolicOcp K).base.massBilin.bilinearComp
      Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    W.transformedReducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d =
      (W.toTimeVaryingParabolicOcp K).reducedTvOptimalTriple Y_N hm hK
        (nonempty_image_expScaleControl (-W.δ) W.τ hne)
        (isClosed_image_expScaleControl (-W.δ) W.τ hclosed)
        (convex_image_expScaleControl (-W.δ) W.τ hconv)
        y₀ (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d) := by rfl

/-- Reconstructed truth optimal triple `(y*, p*, u*)` obtained by inverse exponential scaling
`y*^i = e^{δ i τ} ŷ*^i`, `p*^k = e^{-δ (k + 1) τ} p̂*^k`, `u*^k = e^{δ (k + 1) τ} û*^k`
(Section 4.2, line 1249). -/
def reconstructedOptimalTriple (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    (Fin (K + 1) → Y) × (Fin K → Y) × (Fin K → EuclideanSpace ℝ (Fin m)) :=
  let t := W.transformedOptimalTriple hK hne hclosed hconv y₀ y_d u_d
  (expScaleState W.δ W.τ t.1,
    fun k ↦ Real.exp (-W.δ * ((k.val : ℝ) + 1) * W.τ) • t.2.1 k,
    expScaleControl W.δ W.τ t.2.2)

theorem reconstructedOptimalTriple_def (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    W.reconstructedOptimalTriple hK hne hclosed hconv y₀ y_d u_d =
      let t := W.transformedOptimalTriple hK hne hclosed hconv y₀ y_d u_d
      (expScaleState W.δ W.τ t.1,
        fun k ↦ Real.exp (-W.δ * ((k.val : ℝ) + 1) * W.τ) • t.2.1 k,
        expScaleControl W.δ W.τ t.2.2) := by rfl

/-- Reconstructed reduced optimal triple `(y_N*, p_N*, u_N*)` obtained from `(\hat{P}_N)`. -/
def reconstructedReducedOptimalTriple (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive ((W.toTimeVaryingParabolicOcp K).base.massBilin.bilinearComp
      Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    (Fin (K + 1) → Y) × (Fin K → Y) × (Fin K → EuclideanSpace ℝ (Fin m)) :=
  let t_N := W.transformedReducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d
  (expScaleState W.δ W.τ t_N.1,
    fun k ↦ Real.exp (-W.δ * ((k.val : ℝ) + 1) * W.τ) • t_N.2.1 k,
    expScaleControl W.δ W.τ t_N.2.2)

theorem reconstructedReducedOptimalTriple_def (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive ((W.toTimeVaryingParabolicOcp K).base.massBilin.bilinearComp
      Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    W.reconstructedReducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d =
      let t_N := W.transformedReducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d
      (expScaleState W.δ W.τ t_N.1,
        fun k ↦ Real.exp (-W.δ * ((k.val : ℝ) + 1) * W.τ) • t_N.2.1 k,
        expScaleControl W.δ W.τ t_N.2.2) := by rfl

theorem reconstructedOptimalControl_mem (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    (W.reconstructedOptimalTriple hK hne hclosed hconv y₀ y_d u_d).2.2 ∈ U_ad := by
  have hspec := (W.toTimeVaryingParabolicOcp K).tvOptimalTriple_spec hK
    (nonempty_image_expScaleControl (-W.δ) W.τ hne)
    (isClosed_image_expScaleControl (-W.δ) W.τ hclosed)
    (convex_image_expScaleControl (-W.δ) W.τ hconv)
    y₀ (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d)
  obtain ⟨-, -, hu_opt⟩ :=
    ((W.toTimeVaryingParabolicOcp K).isTvOptimalityTriple_iff hK _ y₀
      (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d) _ _ _).mp hspec
  obtain ⟨hu_mem, -⟩ :=
    ((W.toTimeVaryingParabolicOcp K).isTvControlOptimal_iff _ _ _ _).mp hu_opt
  obtain ⟨u, hu, heq⟩ := hu_mem
  rw [reconstructedOptimalTriple_def]
  dsimp only
  rw [transformedOptimalTriple_def, ← heq, expScaleControl_cancel_neg]
  exact hu

theorem reconstructedReducedOptimalControl_mem (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive ((W.toTimeVaryingParabolicOcp K).base.massBilin.bilinearComp
      Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    (W.reconstructedReducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d).2.2 ∈ U_ad := by
  have hspec := (W.toTimeVaryingParabolicOcp K).reducedTvOptimalTriple_spec Y_N hm hK
    (nonempty_image_expScaleControl (-W.δ) W.τ hne)
    (isClosed_image_expScaleControl (-W.δ) W.τ hclosed)
    (convex_image_expScaleControl (-W.δ) W.τ hconv)
    y₀ (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d)
  obtain ⟨-, -, hu_opt⟩ :=
    ((W.toTimeVaryingParabolicOcp K).isReducedTvOptimalityTriple_iff Y_N hK _ y₀
      (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d) _ _ _).mp hspec
  obtain ⟨hu_mem, -⟩ :=
    ((W.toTimeVaryingParabolicOcp K).isTvControlOptimal_iff _ _ _ _).mp hu_opt
  obtain ⟨u, hu, heq⟩ := hu_mem
  rw [reconstructedReducedOptimalTriple_def]
  dsimp only
  rw [transformedReducedOptimalTriple_def, ← heq, expScaleControl_cancel_neg]
  exact hu

/-- Reconstructed truth optimal cost value `J* = J(y*, u*; μ)` (Section 4.2, line 1256). -/
def reconstructedOptimalValue (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  let t := W.reconstructedOptimalTriple hK hne hclosed hconv y₀ y_d u_d
  W.weakCostFunctional hK y_d u_d t.1 t.2.2

theorem reconstructedOptimalValue_def (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    W.reconstructedOptimalValue hK hne hclosed hconv y₀ y_d u_d =
      let t := W.reconstructedOptimalTriple hK hne hclosed hconv y₀ y_d u_d
      W.weakCostFunctional hK y_d u_d t.1 t.2.2 := by rfl

/-- Reconstructed reduced optimal cost value `J_N* = J(y_N*, u_N*; μ)` (Section 4.2, line 1256). -/
def reconstructedReducedOptimalValue (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive ((W.toTimeVaryingParabolicOcp K).base.massBilin.bilinearComp
      Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  let t_N := W.reconstructedReducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d
  W.weakCostFunctional hK y_d u_d t_N.1 t_N.2.2

theorem reconstructedReducedOptimalValue_def (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive ((W.toTimeVaryingParabolicOcp K).base.massBilin.bilinearComp
      Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    W.reconstructedReducedOptimalValue Y_N hm hK hne hclosed hconv y₀ y_d u_d =
      let t_N := W.reconstructedReducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d
      W.weakCostFunctional hK y_d u_d t_N.1 t_N.2.2 := by rfl

/-- Exact equality `J(y*, u*) = \hat{J}(ŷ*, û*)` (eq. (87), line 1250). -/
theorem reconstructedOptimalValue_eq_tvOptimalValue (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    W.reconstructedOptimalValue hK hne hclosed hconv y₀ y_d u_d =
      (W.toTimeVaryingParabolicOcp K).tvOptimalValue hK
        (nonempty_image_expScaleControl (-W.δ) W.τ hne)
        (isClosed_image_expScaleControl (-W.δ) W.τ hclosed)
        (convex_image_expScaleControl (-W.δ) W.τ hconv)
        y₀ (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d) := by
  rw [reconstructedOptimalValue_def, reconstructedOptimalTriple_def,
    TimeVaryingParabolicOcp.tvOptimalValue_def, ← transformedOptimalTriple_def,
    W.weakCostFunctional_expScale_eq_tvCostFunctional, ← transformedDesiredState_def]

/-- Exact equality `J(y_N*, u_N*) = \hat{J}(ŷ_N*, û_N*)` (Section 4.2, line 1253). -/
theorem reconstructedReducedOptimalValue_eq_reducedTvOptimalValue
    (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive ((W.toTimeVaryingParabolicOcp K).base.massBilin.bilinearComp
      Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    W.reconstructedReducedOptimalValue Y_N hm hK hne hclosed hconv y₀ y_d u_d =
      (W.toTimeVaryingParabolicOcp K).reducedTvOptimalValue Y_N hm hK
        (nonempty_image_expScaleControl (-W.δ) W.τ hne)
        (isClosed_image_expScaleControl (-W.δ) W.τ hclosed)
        (convex_image_expScaleControl (-W.δ) W.τ hconv)
        y₀ (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d) := by
  rw [reconstructedReducedOptimalValue_def, reconstructedReducedOptimalTriple_def,
    TimeVaryingParabolicOcp.reducedTvOptimalValue_def, ← transformedReducedOptimalTriple_def,
    W.weakCostFunctional_expScale_eq_tvCostFunctional, ← transformedDesiredState_def]

/-- **Optimal control error bound for weakly coercive problems** (`prop:ExpOptControlErrBound`,
Section 4.2, eq. (83), line 1225): proves both inequalities in
`‖u* - u_N*‖_U ≤ e^{δ K τ} ‖û* - û_N*‖_U ≤ e^{δ K τ} \hat{Δ}_N^{u,*}(μ)`. -/
theorem expControlError_le_deltaControl (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive ((W.toTimeVaryingParabolicOcp K).base.massBilin.bilinearComp
      Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    let t := W.reconstructedOptimalTriple hK hne hclosed hconv y₀ y_d u_d
    let t_N := W.reconstructedReducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d
    let t_hat := W.transformedOptimalTriple hK hne hclosed hconv y₀ y_d u_d
    let t_N_hat := W.transformedReducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d
    controlNorm W.τ (t.2.2 - t_N.2.2) ≤
        Real.exp (W.δ * (K : ℝ) * W.τ) * controlNorm W.τ (t_hat.2.2 - t_N_hat.2.2) ∧
      Real.exp (W.δ * (K : ℝ) * W.τ) * controlNorm W.τ (t_hat.2.2 - t_N_hat.2.2) ≤
        Real.exp (W.δ * (K : ℝ) * W.τ) *
          (W.toTimeVaryingParabolicOcp K).tvDeltaControl y₀ (W.transformedDesiredState y_d)
            t_N_hat.1 t_N_hat.2.1 t_N_hat.2.2 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [reconstructedOptimalTriple_def, reconstructedReducedOptimalTriple_def]
    dsimp only; rw [← expScaleControl_sub]
    exact controlNorm_expScaleControl_le W.hδ_nonneg W.hτ_pos.le _
  · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have ht := (W.toTimeVaryingParabolicOcp K).tvOptimalTriple_spec hK
      (nonempty_image_expScaleControl (-W.δ) W.τ hne)
      (isClosed_image_expScaleControl (-W.δ) W.τ hclosed)
      (convex_image_expScaleControl (-W.δ) W.τ hconv)
      y₀ (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d)
    have ht_N := (W.toTimeVaryingParabolicOcp K).reducedTvOptimalTriple_spec Y_N hm hK
      (nonempty_image_expScaleControl (-W.δ) W.τ hne)
      (isClosed_image_expScaleControl (-W.δ) W.τ hclosed)
      (convex_image_expScaleControl (-W.δ) W.τ hconv)
      y₀ (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d)
    obtain ⟨-, -, hu_N⟩ :=
      ((W.toTimeVaryingParabolicOcp K).isReducedTvOptimalityTriple_iff Y_N hK _ y₀
        (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d) _ _ _).mp ht_N
    simpa only [transformedOptimalTriple_def, transformedReducedOptimalTriple_def,
      toTimeVaryingParabolicOcp_base, toParabolicOcp_τ] using
      (W.toTimeVaryingParabolicOcp K).tvControlError_le_deltaControl hK ht hu_N

/-- **Constrained cost functional error bound for weakly coercive problems** (Section 4.2, eq. (88),
lines 1257–1268): `J* - J_N* ≤ \hat{Δ}_N^{J,*,c}(y₀; μ)` with no exponential prefactor. -/
theorem reconstructedOptimalValue_sub_le_tvDeltaOptCostConstrained
    (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive ((W.toTimeVaryingParabolicOcp K).base.massBilin.bilinearComp
      Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    let t_N_hat := W.transformedReducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d
    W.reconstructedOptimalValue hK hne hclosed hconv y₀ y_d u_d -
        W.reconstructedReducedOptimalValue Y_N hm hK hne hclosed hconv y₀ y_d u_d ≤
      (W.toTimeVaryingParabolicOcp K).tvDeltaOptCostConstrained hK y₀
        (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d)
        t_N_hat.1 t_N_hat.2.1 t_N_hat.2.2 := by
  rw [W.reconstructedOptimalValue_eq_tvOptimalValue,
    W.reconstructedReducedOptimalValue_eq_reducedTvOptimalValue]
  simpa only [transformedReducedOptimalTriple_def] using
    (W.toTimeVaryingParabolicOcp K).tvOptimalValue_sub_reducedTvOptimalValue_le Y_N hm hK
      (nonempty_image_expScaleControl (-W.δ) W.τ hne)
      (isClosed_image_expScaleControl (-W.δ) W.τ hclosed)
      (convex_image_expScaleControl (-W.δ) W.τ hconv)
      y₀ (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d)

/-- **Unconstrained cost functional error bound for weakly coercive problems** (Section 4.2,
eq. (89), lines 1270–1281): when `U_ad = Set.univ`, `|J* - J_N*| ≤ \hat{Δ}_N^{J,*,uc}(y₀; μ)` with
no exponential prefactor. -/
theorem abs_reconstructedOptimalValue_sub_le_tvDeltaOptCostUnconstrained
    (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
    (hm : IsCoercive ((W.toTimeVaryingParabolicOcp K).base.massBilin.bilinearComp
      Y_N.subtypeL Y_N.subtypeL))
    (hK : 0 < K) {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (huniv : U_ad = Set.univ)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    let t_N_hat := W.transformedReducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d
    |W.reconstructedOptimalValue hK hne hclosed hconv y₀ y_d u_d -
        W.reconstructedReducedOptimalValue Y_N hm hK hne hclosed hconv y₀ y_d u_d| ≤
      (W.toTimeVaryingParabolicOcp K).tvDeltaOptCostUnconstrained hK y₀
        (W.transformedDesiredState y_d) t_N_hat.1 t_N_hat.2.1 t_N_hat.2.2 := by
  subst huniv
  rw [W.reconstructedOptimalValue_eq_tvOptimalValue,
    W.reconstructedReducedOptimalValue_eq_reducedTvOptimalValue]
  have hu_eq : expScaleControl (-W.δ) W.τ ''
      (Set.univ : Set (Fin K → EuclideanSpace ℝ (Fin m))) = Set.univ :=
    image_expScaleControl_univ _ _
  have ht := (W.toTimeVaryingParabolicOcp K).tvOptimalTriple_spec hK
    (nonempty_image_expScaleControl (-W.δ) W.τ hne)
    (isClosed_image_expScaleControl (-W.δ) W.τ hclosed)
    (convex_image_expScaleControl (-W.δ) W.τ hconv)
    y₀ (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d)
  have ht_N := (W.toTimeVaryingParabolicOcp K).reducedTvOptimalTriple_spec Y_N hm hK
    (nonempty_image_expScaleControl (-W.δ) W.τ hne)
    (isClosed_image_expScaleControl (-W.δ) W.τ hclosed)
    (convex_image_expScaleControl (-W.δ) W.τ hconv)
    y₀ (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d)
  obtain ⟨hy, hp, hu⟩ := ((W.toTimeVaryingParabolicOcp K).isTvOptimalityTriple_iff hK _ y₀
    (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d) _ _ _).mp ht
  obtain ⟨hy_N, hp_N, hu_N⟩ :=
    ((W.toTimeVaryingParabolicOcp K).isReducedTvOptimalityTriple_iff Y_N hK _ y₀
      (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d) _ _ _).mp ht_N
  obtain ⟨hu_mem, hu_vi⟩ :=
    ((W.toTimeVaryingParabolicOcp K).isTvControlOptimal_iff _ _ _ _).mp hu
  obtain ⟨huN_mem, huN_vi⟩ :=
    ((W.toTimeVaryingParabolicOcp K).isTvControlOptimal_iff _ _ _ _).mp hu_N
  have hu' : (W.toTimeVaryingParabolicOcp K).IsTvControlOptimal Set.univ
      (expScaleControl (-W.δ) W.τ u_d) _ _ :=
    ((W.toTimeVaryingParabolicOcp K).isTvControlOptimal_iff Set.univ _ _ _).mpr
      ⟨Set.mem_univ _, fun v _ ↦ hu_vi v (by rw [hu_eq]; exact Set.mem_univ _)⟩
  have hu_N' : (W.toTimeVaryingParabolicOcp K).IsTvControlOptimal Set.univ
      (expScaleControl (-W.δ) W.τ u_d) _ _ :=
    ((W.toTimeVaryingParabolicOcp K).isTvControlOptimal_iff Set.univ _ _ _).mpr
      ⟨Set.mem_univ _, fun v _ ↦ huN_vi v (by rw [hu_eq]; exact Set.mem_univ _)⟩
  have ht' : (W.toTimeVaryingParabolicOcp K).IsTvOptimalityTriple hK Set.univ y₀
      (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d) _ _ _ :=
    ((W.toTimeVaryingParabolicOcp K).isTvOptimalityTriple_iff hK Set.univ y₀
      (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d) _ _ _).mpr
      ⟨hy, hp, hu'⟩
  have ht_N' : (W.toTimeVaryingParabolicOcp K).IsReducedTvOptimalityTriple Y_N hK Set.univ y₀
      (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d) _ _ _ :=
    ((W.toTimeVaryingParabolicOcp K).isReducedTvOptimalityTriple_iff Y_N hK Set.univ y₀
      (W.transformedDesiredState y_d) (expScaleControl (-W.δ) W.τ u_d) _ _ _).mpr
      ⟨hy_N, hp_N, hu_N'⟩
  rw [TimeVaryingParabolicOcp.tvOptimalValue_def, TimeVaryingParabolicOcp.reducedTvOptimalValue_def,
    transformedReducedOptimalTriple_def]
  exact (W.toTimeVaryingParabolicOcp K).abs_tvCostFunctional_sub_le_deltaOptCostUnconstrained
    hK ht' ht_N'

end WeaklyCoerciveParabolicOcp

end Papers.arxiv_2111_00597
