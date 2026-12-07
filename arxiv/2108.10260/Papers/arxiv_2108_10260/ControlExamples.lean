module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Yu, Purnanand Elango, Ufuk Topcu,
   Behçet Açıkmeşe, "Proportional-Integral Projected Gradient Method for Conic Optimization",
   arXiv:2108.10260, https://arxiv.org/abs/2108.10260. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2108_10260.OptimalControl

import Mathlib.Analysis.Normed.Field.Instances

/-!
# Oscillating Masses and Quadrotor Path Planning Optimal Control Models

Formalizes the two constrained optimal control application models of Section 4.1
(`experiment/experiment.tex:44–147`), their diagram-backed obstacle halfspace geometry
(`experiment/mass-spring.tex`, `experiment/quadcopter.tex`, `experiment/obstacle.tex`), and the
benchmark parameter specification and uniqueness proof of Appendix F (`appendix/param.tex:1–40`)
of *Proportional-Integral Projected Gradient Method for Conic Optimization* (`arXiv:2108.10260v2`).

## Main declarations

- `Papers.arxiv_2108_10260.oscillatingMassesLaplacian`,
  `Papers.arxiv_2108_10260.oscillatingMassesAc`,
  `Papers.arxiv_2108_10260.oscillatingMassesBc`,
  `Papers.arxiv_2108_10260.oscillatingMassesStateSet`,
  `Papers.arxiv_2108_10260.oscillatingMassesInputSet`, and
  `Papers.arxiv_2108_10260.oscillatingMassesMPC`: mechanical `N`-mass chain dynamics, box sets
  (`\eqref{eqn: mass param}`), and the `N = 4, τ = 30` `MPCProblem` instance.
- `Papers.arxiv_2108_10260.oscillatingMassesMPC_regularity_and_feasibility`: proves positive
  definiteness of `Q, R`, closedness and convexity of `X, U`, feasibility of the zero trajectory,
  and `MPCProblem.regularity_toConicProblem` for `oscillatingMassesMPC`.
- `Papers.arxiv_2108_10260.quadrotorInputSet` and
  `Papers.arxiv_2108_10260.quadrotorStateSet`: second-order thrust-pointing/magnitude constraint
  set (`\eqref{eqn: quad u consraints}`) and position-velocity state set
  (`\eqref{eqn: quad x constraints}`), together with `quadrotorInputSet_regularity` and
  `quadrotorStateSet_regularity`.
- `Papers.arxiv_2108_10260.norm_sub_sq_eq_halfspace_gap` and
  `Papers.arxiv_2108_10260.obstacle_avoidance_of_halfspace`: exact algebraic identity and convex
  inner-approximation soundness proving that `\eqref{eqn: halfspace}` implies cylindrical obstacle
  avoidance `\eqref{eqn: nonconvex 2}` (`experiment/obstacle.tex`, `appendix/param.tex:27`).
- `Papers.arxiv_2108_10260.quadrotorRefHorizPos_ne_obstacleCenter`,
  `Papers.arxiv_2108_10260.quadrotorObstacle_atMostOne_active`,
  `Papers.arxiv_2108_10260.existsUnique_quadrotorLinearizationPoint`, and
  `Papers.arxiv_2108_10260.quadrotorLinearizationPoint_outside_obstacles`: verification of the
  `Appendix \ref{app: param}` (`appendix/param.tex:40`) claim that `r̂_t ≠ o^i` for all `t, i` and
  at most one obstacle disk contains any point, making `r̃_t` uniquely well-defined and outside all
  open obstacle disks.
- `Papers.arxiv_2108_10260.quadrotorMPC` and
  `Papers.arxiv_2108_10260.quadrotorMPC_regularity_and_obstacle_safety`: full `τ = 30` 3DoF
  quadrotor `MPCProblem` instance, its conic regularity, and soundness of obstacle avoidance along
  every feasible trajectory.

## Source correspondence

- `experiment/experiment.tex:46–73`, `experiment/mass-spring.tex`, `appendix/param.tex:3–7`:
  oscillating masses model and `\eqref{eqn: mass param}`.
- `experiment/experiment.tex:75–147`, `experiment/quadcopter.tex`, `experiment/obstacle.tex`,
  `appendix/param.tex:9–40`: 3DoF quadrotor model, `\eqref{eqn: quad u consraints}`,
  `\eqref{eqn: nonconvex 2}`, `\eqref{eqn: halfspace}`, `\eqref{eqn: quad x constraints}`, and
  well-definedness/uniqueness of `r̃_t`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2108_10260

open scoped InnerProductSpace Matrix Kronecker Matrix.Norms.L2Operator

/-! ### Shared Positive-Definiteness Helpers -/

private lemma posDef_smul_one {ι : Type*} [DecidableEq ι] {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix ι ι ℝ)).PosDef := by
  refine ⟨by ext i j; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm], fun x hx ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, x i₀ ≠ 0 := by
    by_contra! h
    exact hx (Finsupp.ext h)
  have hmem : i₀ ∈ x.support := Finsupp.mem_support_iff.mpr hi₀
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
      star xi * (c • (1 : Matrix ι ι ℝ)) i j * xj) =
      ∑ i ∈ x.support, c * (x i) ^ 2 := by
    simp only [Finsupp.sum, star_trivial, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [Ne.symm hji]
    · intro hni; exact (hni hi).elim
  rw [hsum]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg hc.le (sq_nonneg _))
    ⟨i₀, hmem, mul_pos hc (sq_pos_of_ne_zero hi₀)⟩

private lemma posDef_one {ι : Type*} [DecidableEq ι] : (1 : Matrix ι ι ℝ).PosDef := by
  simpa using posDef_smul_one (ι := ι) one_pos

/-! ### Section 4.1.1: Oscillating Masses Control -/

section OscillatingMasses

/-- Symmetric tridiagonal spring-coupling matrix `L_N ∈ ℝ^{N × N}` with `2` on the main diagonal
and `-1` on the first sub-diagonal and super-diagonal. -/
def oscillatingMassesLaplacian (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then 2
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
    else 0

/-- Symmetry of `oscillatingMassesLaplacian N`. -/
lemma oscillatingMassesLaplacian_isSymm (N : ℕ) :
    (oscillatingMassesLaplacian N).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, oscillatingMassesLaplacian, Matrix.of_apply,
    eq_comm (a := j.1), or_comm]

/-- Continuous-time state matrix `A_c = [[0, I_N], [-L_N, 0]]` for the `N`-mass chain. -/
def oscillatingMassesAc (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 1 (-oscillatingMassesLaplacian N) 0

/-- Continuous-time input matrix `B_c = [0; I_N]` for external forces on the `N` masses. -/
def oscillatingMassesBc (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N) ℝ :=
  Matrix.of fun row j ↦
    match row with
    | Sum.inl _ => 0
    | Sum.inr i => if i = j then 1 else 0

/-- Box state constraint set `X = {r ∈ ℝ^N | ‖r‖_∞ ≤ δ₁} × {s ∈ ℝ^N | ‖s‖_∞ ≤ δ₂}` for positions
and velocities of the `N`-mass chain. -/
def oscillatingMassesStateSet (N : ℕ) (δ₁ δ₂ : ℝ) :
    Set (EuclideanSpace ℝ (Fin N ⊕ Fin N)) :=
  {x | (∀ i : Fin N, |x.ofLp (Sum.inl i)| ≤ δ₁) ∧
       (∀ i : Fin N, |x.ofLp (Sum.inr i)| ≤ δ₂)}

/-- Box input constraint set `U = {u ∈ ℝ^N | ‖u‖_∞ ≤ ρ}` for external forces on the `N` masses. -/
def oscillatingMassesInputSet (N : ℕ) (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {u | ∀ i : Fin N, |u.ofLp i| ≤ ρ}

/-- Nonemptiness, closedness, and convexity of `oscillatingMassesStateSet N δ₁ δ₂` for
`0 ≤ δ₁` and `0 ≤ δ₂`. -/
theorem oscillatingMassesStateSet_regularity (N : ℕ) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    (oscillatingMassesStateSet N δ₁ δ₂).Nonempty ∧
      IsClosed (oscillatingMassesStateSet N δ₁ δ₂) ∧
      Convex ℝ (oscillatingMassesStateSet N δ₁ δ₂) := by
  refine ⟨⟨0, ⟨fun _ ↦ by simpa using hδ₁, fun _ ↦ by simpa using hδ₂⟩⟩, ?_, ?_⟩
  · have heq : oscillatingMassesStateSet N δ₁ δ₂ =
        (⋂ i : Fin N, {x : EuclideanSpace ℝ (Fin N ⊕ Fin N) | |x.ofLp (Sum.inl i)| ≤ δ₁}) ∩
        (⋂ i : Fin N, {x : EuclideanSpace ℝ (Fin N ⊕ Fin N) | |x.ofLp (Sum.inr i)| ≤ δ₂}) := by
      ext x; simp [oscillatingMassesStateSet]
    rw [heq]
    refine (isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const).inter
      (isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const)
    · exact (PiLp.continuous_apply 2 (fun _ : Fin N ⊕ Fin N ↦ ℝ) (Sum.inl i)).abs
    · exact (PiLp.continuous_apply 2 (fun _ : Fin N ⊕ Fin N ↦ ℝ) (Sum.inr i)).abs
  · intro x hx y hy a b ha hb hab
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · calc |(a • x + b • y).ofLp (Sum.inl i)|
          = |a * x.ofLp (Sum.inl i) + b * y.ofLp (Sum.inl i)| := rfl
        _ ≤ |a * x.ofLp (Sum.inl i)| + |b * y.ofLp (Sum.inl i)| := abs_add_le _ _
        _ = a * |x.ofLp (Sum.inl i)| + b * |y.ofLp (Sum.inl i)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * δ₁ + b * δ₁ :=
            add_le_add (mul_le_mul_of_nonneg_left (hx.1 i) ha)
              (mul_le_mul_of_nonneg_left (hy.1 i) hb)
        _ = δ₁ := by rw [← add_mul, hab, one_mul]
    · calc |(a • x + b • y).ofLp (Sum.inr i)|
          = |a * x.ofLp (Sum.inr i) + b * y.ofLp (Sum.inr i)| := rfl
        _ ≤ |a * x.ofLp (Sum.inr i)| + |b * y.ofLp (Sum.inr i)| := abs_add_le _ _
        _ = a * |x.ofLp (Sum.inr i)| + b * |y.ofLp (Sum.inr i)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * δ₂ + b * δ₂ :=
            add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) ha)
              (mul_le_mul_of_nonneg_left (hy.2 i) hb)
        _ = δ₂ := by rw [← add_mul, hab, one_mul]

/-- Nonemptiness, closedness, and convexity of `oscillatingMassesInputSet N ρ` for `0 ≤ ρ`. -/
theorem oscillatingMassesInputSet_regularity (N : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (oscillatingMassesInputSet N ρ).Nonempty ∧
      IsClosed (oscillatingMassesInputSet N ρ) ∧
      Convex ℝ (oscillatingMassesInputSet N ρ) := by
  refine ⟨⟨0, fun _ ↦ by simpa using hρ⟩, ?_, ?_⟩
  · have heq : oscillatingMassesInputSet N ρ =
        ⋂ i : Fin N, {u : EuclideanSpace ℝ (Fin N) | |u.ofLp i| ≤ ρ} := by
      ext u; simp [oscillatingMassesInputSet]
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).abs continuous_const
  · intro u₁ hu₁ u₂ hu₂ a b ha hb hab i
    calc |(a • u₁ + b • u₂).ofLp i|
        = |a * u₁.ofLp i + b * u₂.ofLp i| := rfl
      _ ≤ |a * u₁.ofLp i| + |b * u₂.ofLp i| := abs_add_le _ _
      _ = a * |u₁.ofLp i| + b * |u₂.ofLp i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * ρ + b * ρ :=
          add_le_add (mul_le_mul_of_nonneg_left (hu₁ i) ha)
            (mul_le_mul_of_nonneg_left (hu₂ i) hb)
      _ = ρ := by rw [← add_mul, hab, one_mul]

/-- Concrete `N = 4, τ = 30` oscillating-masses `MPCProblem` with sampling period `Δ = 1/4`,
`Q = I₈`, `R = I₄`, `x₀ = 0`, reference `x̂_{t+1} = [1₄; 0₄]`, `û_t = 0`, slew-rate limit
`γ = 1/2`, and box bounds `δ₁ = δ₂ = ρ = 2`. -/
noncomputable def oscillatingMassesMPC :
    MPCProblem (Fin 4 ⊕ Fin 4) (Fin 4) Empty Empty 30 where
  stateMat := Dynamics.zohStateMat (oscillatingMassesAc 4) (1 / 4)
  inputMat := Dynamics.zohInputMat (oscillatingMassesAc 4) (oscillatingMassesBc 4) (1 / 4)
  affineVec := fun _ ↦ WithLp.toLp 2 (zohAffineVec (oscillatingMassesAc 4) 0 (1 / 4))
  initState := 0
  stateWeight := 1
  inputWeight := 1
  refState := fun _ ↦ WithLp.toLp 2 (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
  refInput := fun _ ↦ 0
  inputRateBound := 1 / 2
  stateConMat := fun _ ↦ Matrix.of fun i _ ↦ i.elim
  stateConVec := fun _ ↦ WithLp.toLp 2 fun i ↦ i.elim
  inputConMat := fun _ ↦ Matrix.of fun i _ ↦ i.elim
  inputConVec := fun _ ↦ WithLp.toLp 2 fun i ↦ i.elim
  stateSet := oscillatingMassesStateSet 4 2 2
  inputSet := oscillatingMassesInputSet 4 2

/-- Symmetry of the condensed Hessian of `oscillatingMassesMPC`. -/
lemma oscillatingMassesMPC_condensedHessian_isHermitian :
    oscillatingMassesMPC.condensedHessian.IsHermitian :=
  oscillatingMassesMPC.condensedHessian_isHermitian Matrix.isSymm_one Matrix.isSymm_one

/-- Positive definiteness of `Q, R`, feasibility of the zero trajectory, and full conic regularity
(`HasGradientAt`, `Continuous`, `0 < μ ≤ λ`, `IsStronglyConvex`, `IsSmooth`, `IsClosed`, `Convex`)
for the `N = 4, τ = 30` `oscillatingMassesMPC` benchmark problem. -/
theorem oscillatingMassesMPC_regularity_and_feasibility :
    let M := oscillatingMassesMPC
    let hH := oscillatingMassesMPC_condensedHessian_isHermitian
    let mu : ℝ := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
    let lam : ℝ := Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues
    M.stateWeight.PosDef ∧
      M.inputWeight.PosDef ∧
      M.IsMPCFeasible (fun _ ↦ 0) (fun _ ↦ 0) ∧
      M.toConicProblem.IsFeasible 0 ∧
      0 < mu ∧ mu ≤ lam ∧
      IsStronglyConvex M.toConicProblem.obj M.toConicProblem.grad mu ∧
      IsSmooth M.toConicProblem.obj M.toConicProblem.grad lam ∧
      IsClosed M.toConicProblem.domain ∧
      Convex ℝ M.toConicProblem.domain := by
  intro M hH mu lam
  have hX := oscillatingMassesStateSet_regularity 4
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)
  have hU := oscillatingMassesInputSet_regularity 4 (by norm_num : (0 : ℝ) ≤ 2)
  have hne_idx : Nonempty (MPCProblem.PrimalIdx (Fin 4 ⊕ Fin 4) (Fin 4) 30) :=
    ⟨Sum.inr (0, 0)⟩
  have hreg := M.regularity_toConicProblem posDef_one posDef_one hX.2.1 hX.2.2 hU.2.1 hU.2.2 hne_idx
  have haff0 : zohAffineVec (oscillatingMassesAc 4) 0 (4⁻¹) = 0 := by
    rw [zohAffineVec_eq_integral_mulVec, Matrix.mulVec_zero]
  have hfeas : M.IsMPCFeasible (fun _ ↦ 0) (fun _ ↦ 0) := by
    refine ⟨fun t ↦ ?_, fun _ _ ↦ by norm_num [M, oscillatingMassesMPC],
      fun _ i ↦ i.elim, fun _ i ↦ i.elim,
      fun _ ↦ ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩,
      fun _ _ ↦ by norm_num⟩
    ext idx
    simp [M, oscillatingMassesMPC, haff0]
  have hfeas_conic : M.toConicProblem.IsFeasible 0 := by
    rw [M.isFeasible_toConicProblem_iff]
    have hx0 : MPCProblem.unpackState
        (0 : EuclideanSpace ℝ (MPCProblem.PrimalIdx (Fin 4 ⊕ Fin 4) (Fin 4) 30)) = fun _ ↦ 0 := by
      funext t; ext i; rfl
    have hu0 : MPCProblem.unpackInput
        (0 : EuclideanSpace ℝ (MPCProblem.PrimalIdx (Fin 4 ⊕ Fin 4) (Fin 4) 30)) = fun _ ↦ 0 := by
      funext t; ext i; rfl
    rwa [hx0, hu0]
  exact ⟨posDef_one, posDef_one, hfeas, hfeas_conic, hreg.2.2.1, hreg.2.2.2.1,
    hreg.2.2.2.2.1, hreg.2.2.2.2.2.1, hreg.2.2.2.2.2.2.1, hreg.2.2.2.2.2.2.2⟩

end OscillatingMasses

/-! ### Section 4.1.2 & Appendix F: Quadrotor Path Planning and Obstacle Linearization -/

section QuadrotorPathPlanning

/-- Continuous-time double-integrator state matrix `A_c = [[0, I_3], [0, 0]]` for the 3DoF
quadrotor center-of-mass dynamics. -/
def quadrotorAc : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks 0 1 0 0

/-- Continuous-time thrust input matrix `B_c = (1 / m₀) [0; I_3]` for quadrotor mass `m₀`. -/
noncomputable def quadrotorBc (m0 : ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3) ℝ :=
  (1 / m0) • Matrix.of fun row j ↦
    match row with
    | Sum.inl _ => 0
    | Sum.inr i => if i = j then 1 else 0

/-- Continuous-time gravitational acceleration vector `h_c = [0, 0, 0, 0, 0, -g₀]`. -/
def quadrotorHc (g0 : ℝ) : Fin 3 ⊕ Fin 3 → ℝ :=
  Sum.elim (fun _ ↦ 0) ![0, 0, -g0]

/-- Vertical unit vector `e = [0, 0, 1] ∈ ℝ³`. -/
noncomputable def quadrotorUnitVec : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, 1]

/-- Quadrotor thrust constraint set `U = {u ∈ ℝ³ | ‖u‖ cos θ ≤ ⟪u, e⟫ ∧ ‖u‖ ≤ ρ₁}`, intersecting a
vertical second-order cone of half-angle `θ` with the closed Euclidean ball of radius `ρ₁`. -/
def quadrotorInputSet (θ ρ₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | ‖u‖ * Real.cos θ ≤ ⟪u, quadrotorUnitVec⟫_ℝ ∧ ‖u‖ ≤ ρ₁}

/-- Quadrotor state constraint set `X = {r ∈ ℝ³ | ‖r‖_∞ ≤ δ₁} × {s ∈ ℝ³ | ‖s‖_2 ≤ δ₂}`. -/
def quadrotorStateSet (δ₁ δ₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 3 ⊕ Fin 3)) :=
  {x | (∀ i : Fin 3, |x.ofLp (Sum.inl i)| ≤ δ₁) ∧
       ‖(WithLp.toLp 2 fun i : Fin 3 ↦ x.ofLp (Sum.inr i) : EuclideanSpace ℝ (Fin 3))‖ ≤ δ₂}

/-- Nonemptiness, closedness, and convexity of `quadrotorInputSet θ ρ₁` whenever `0 ≤ cos θ`
(in particular for all `θ ∈ [0, π / 2]`) and `0 ≤ ρ₁`. -/
theorem quadrotorInputSet_regularity {θ ρ₁ : ℝ} (hcos : 0 ≤ Real.cos θ) (hρ₁ : 0 ≤ ρ₁) :
    (quadrotorInputSet θ ρ₁).Nonempty ∧
      IsClosed (quadrotorInputSet θ ρ₁) ∧
      Convex ℝ (quadrotorInputSet θ ρ₁) := by
  refine ⟨⟨0, ⟨by simp, by simpa using hρ₁⟩⟩, ?_, ?_⟩
  · exact (isClosed_le (continuous_norm.mul continuous_const)
      (continuous_id.inner continuous_const)).inter
      (isClosed_le continuous_norm continuous_const)
  · intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    have htri : ‖a • u₁ + b • u₂‖ ≤ a * ‖u₁‖ + b * ‖u₂‖ := by
      calc ‖a • u₁ + b • u₂‖
          ≤ ‖a • u₁‖ + ‖b • u₂‖ := norm_add_le _ _
        _ = a * ‖u₁‖ + b * ‖u₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    refine ⟨?_, ?_⟩
    · calc ‖a • u₁ + b • u₂‖ * Real.cos θ
          ≤ (a * ‖u₁‖ + b * ‖u₂‖) * Real.cos θ := mul_le_mul_of_nonneg_right htri hcos
        _ = a * (‖u₁‖ * Real.cos θ) + b * (‖u₂‖ * Real.cos θ) := by ring
        _ ≤ a * ⟪u₁, quadrotorUnitVec⟫_ℝ + b * ⟪u₂, quadrotorUnitVec⟫_ℝ :=
            add_le_add (mul_le_mul_of_nonneg_left hu₁.1 ha)
              (mul_le_mul_of_nonneg_left hu₂.1 hb)
        _ = ⟪a • u₁ + b • u₂, quadrotorUnitVec⟫_ℝ := by
            rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    · calc ‖a • u₁ + b • u₂‖
          ≤ a * ‖u₁‖ + b * ‖u₂‖ := htri
        _ ≤ a * ρ₁ + b * ρ₁ :=
            add_le_add (mul_le_mul_of_nonneg_left hu₁.2 ha)
              (mul_le_mul_of_nonneg_left hu₂.2 hb)
        _ = ρ₁ := by rw [← add_mul, hab, one_mul]

/-- Nonemptiness, closedness, and convexity of `quadrotorStateSet δ₁ δ₂` for `0 ≤ δ₁` and
`0 ≤ δ₂`. -/
theorem quadrotorStateSet_regularity {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    (quadrotorStateSet δ₁ δ₂).Nonempty ∧
      IsClosed (quadrotorStateSet δ₁ δ₂) ∧
      Convex ℝ (quadrotorStateSet δ₁ δ₂) := by
  let vel : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 fun i ↦ x.ofLp (Sum.inr i)
  have hvel_cont : Continuous vel :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ)).comp
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Sum.inr i))
  refine ⟨⟨0, ⟨fun _ ↦ by simpa using hδ₁, ?_⟩⟩, ?_, ?_⟩
  · have hv0 : vel 0 = 0 := by ext i; rfl
    change ‖vel 0‖ ≤ δ₂
    rw [hv0, norm_zero]
    exact hδ₂
  · have heq : quadrotorStateSet δ₁ δ₂ =
        (⋂ i : Fin 3, {x : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) | |x.ofLp (Sum.inl i)| ≤ δ₁}) ∩
        {x : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) | ‖vel x‖ ≤ δ₂} := by
      ext x; simp [quadrotorStateSet, vel]
    rw [heq]
    refine (isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const).inter
      (isClosed_le hvel_cont.norm continuous_const)
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ⊕ Fin 3 ↦ ℝ) (Sum.inl i)).abs
  · intro x hx y hy a b ha hb hab
    refine ⟨fun i ↦ ?_, ?_⟩
    · calc |(a • x + b • y).ofLp (Sum.inl i)|
          = |a * x.ofLp (Sum.inl i) + b * y.ofLp (Sum.inl i)| := rfl
        _ ≤ |a * x.ofLp (Sum.inl i)| + |b * y.ofLp (Sum.inl i)| := abs_add_le _ _
        _ = a * |x.ofLp (Sum.inl i)| + b * |y.ofLp (Sum.inl i)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * δ₁ + b * δ₁ :=
            add_le_add (mul_le_mul_of_nonneg_left (hx.1 i) ha)
              (mul_le_mul_of_nonneg_left (hy.1 i) hb)
        _ = δ₁ := by rw [← add_mul, hab, one_mul]
    · have hvel_lin : vel (a • x + b • y) = a • vel x + b • vel y := by ext i; rfl
      change ‖vel (a • x + b • y)‖ ≤ δ₂
      rw [hvel_lin]
      calc ‖a • vel x + b • vel y‖
          ≤ ‖a • vel x‖ + ‖b • vel y‖ := norm_add_le _ _
        _ = a * ‖vel x‖ + b * ‖vel y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * δ₂ + b * δ₂ :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
              (mul_le_mul_of_nonneg_left hy.2 hb)
        _ = δ₂ := by rw [← add_mul, hab, one_mul]

/-- Horizontal `(x, y)` position projection matrix `M = [I₂, 0_{2×4}] ∈ ℝ^{2 × 6}`. -/
def quadrotorHorizProj : Matrix (Fin 2) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.of fun i col ↦
    match col with
    | Sum.inl j => if i.1 = j.1 then 1 else 0
    | Sum.inr _ => 0

/-- Linearized obstacle-avoidance halfspace normal vector `c = 2 Mᵀ (r̃ - o)`. -/
noncomputable def obstacleHalfspaceNormal {nx np : Type*} [Fintype np]
    (M : Matrix np nx ℝ) (rTilde o : EuclideanSpace ℝ np) : EuclideanSpace ℝ nx :=
  (2 : ℝ) • WithLp.toLp 2 (Mᵀ *ᵥ (rTilde - o).ofLp)

/-- Linearized obstacle-avoidance halfspace scalar offset `a = ‖r̃‖² + ρ² - ‖o‖²`. -/
noncomputable def obstacleHalfspaceOffset {np : Type*} [Fintype np]
    (rTilde o : EuclideanSpace ℝ np) (ρ : ℝ) : ℝ :=
  ‖rTilde‖ ^ 2 + ρ ^ 2 - ‖o‖ ^ 2

/-- Exact algebraic decomposition of cylindrical obstacle clearance around any reference point `r̃`:
`‖M x - o‖² - ρ² = ‖M x - r̃‖² + (⟪2 Mᵀ (r̃ - o), x⟫ - (‖r̃‖² + ρ² - ‖o‖²))`. -/
theorem norm_sub_sq_eq_halfspace_gap {nx np : Type*} [Fintype nx] [Fintype np]
    (M : Matrix np nx ℝ) (rTilde o : EuclideanSpace ℝ np) (ρ : ℝ)
    (x : EuclideanSpace ℝ nx) :
    let p : EuclideanSpace ℝ np := WithLp.toLp 2 (M *ᵥ x.ofLp)
    ‖p - o‖ ^ 2 - ρ ^ 2 =
      ‖p - rTilde‖ ^ 2 +
        (⟪obstacleHalfspaceNormal M rTilde o, x⟫_ℝ - obstacleHalfspaceOffset rTilde o ρ) := by
  intro p
  have hnsq : ∀ u v : EuclideanSpace ℝ np,
      ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := fun u v ↦ by
    rw [sq, ← real_inner_self_eq_norm_mul_norm, sq, ← real_inner_self_eq_norm_mul_norm,
      sq, ← real_inner_self_eq_norm_mul_norm, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm v u]
    ring
  have hadj : ⟪obstacleHalfspaceNormal M rTilde o, x⟫_ℝ = 2 * ⟪rTilde - o, p⟫_ℝ := by
    rw [obstacleHalfspaceNormal, real_inner_smul_left]
    congr 1
    simp only [p, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
    have hdot := Matrix.dotProduct_mulVec (rTilde - o).ofLp M x.ofLp
    simp only [dotProduct] at hdot ⊢
    calc
      ∑ i, x.ofLp i * (Mᵀ *ᵥ (rTilde - o).ofLp) i
        = ∑ i, ((rTilde - o).ofLp ᵥ* M) i * x.ofLp i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.mulVec_transpose, mul_comm]
      _ = ∑ i, (rTilde - o).ofLp i * (M *ᵥ x.ofLp) i := hdot.symm
      _ = ∑ i, (M *ᵥ x.ofLp) i * (rTilde - o).ofLp i :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hnsq p o, hnsq p rTilde, hadj, obstacleHalfspaceOffset, inner_sub_left,
    real_inner_comm p rTilde, real_inner_comm p o]
  ring

/-- Soundness of the convex halfspace inner approximation: every state `x` satisfying the linear
halfspace inequality `a ≤ ⟪c, x⟫` automatically satisfies the nonconvex cylindrical obstacle
avoidance constraint `ρ² ≤ ‖M x - o‖²`. -/
theorem obstacle_avoidance_of_halfspace {nx np : Type*} [Fintype nx] [Fintype np]
    {M : Matrix np nx ℝ} {rTilde o : EuclideanSpace ℝ np} {ρ : ℝ}
    {x : EuclideanSpace ℝ nx}
    (hhalf : obstacleHalfspaceOffset rTilde o ρ ≤ ⟪obstacleHalfspaceNormal M rTilde o, x⟫_ℝ) :
    ρ ^ 2 ≤ ‖(WithLp.toLp 2 (M *ᵥ x.ofLp) : EuclideanSpace ℝ np) - o‖ ^ 2 := by
  have hid := norm_sub_sq_eq_halfspace_gap M rTilde o ρ x
  dsimp only at hid
  nlinarith [sq_nonneg ‖(WithLp.toLp 2 (M *ᵥ x.ofLp) : EuclideanSpace ℝ np) - rTilde‖]

/-- Centers `o¹ = (-3/2, -3/2)`, `o² = (6/5, -6/5)`, `o³ = (3/2, 3/2)` of the three cylindrical
obstacles. -/
noncomputable def quadrotorObstacleCenter : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[-3 / 2, -3 / 2], !₂[6 / 5, -6 / 5], !₂[3 / 2, 3 / 2]]

/-- Radii `ρ¹ = 4/5`, `ρ² = 6/5`, `ρ³ = 4/5` of the three cylindrical obstacles. -/
noncomputable def quadrotorObstacleRadius : Fin 3 → ℝ :=
  ![4 / 5, 6 / 5, 4 / 5]

/-- Horizontal reference line `s ↦ s [5/2, 3/2] + (1 - s) [-3/2, -5/2]` interpolated between
initial and target positions (`s = (t + 1) / 30` at discrete steps `t = 0, ..., 29`). -/
noncomputable def quadrotorRefHorizLine (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  s • !₂[5 / 2, 3 / 2] + (1 - s) • !₂[-3 / 2, -5 / 2]

/-- Discrete horizontal reference positions `r̂_{t+1}` for `t : Fin 30`. -/
noncomputable def quadrotorRefHorizPos (t : Fin 30) : EuclideanSpace ℝ (Fin 2) :=
  quadrotorRefHorizLine (((t.1 : ℝ) + 1) / 30)

/-- Every point on `quadrotorRefHorizLine s` is distinct from all three obstacle centers `o^i`
(in particular `r̂_{t+1} ≠ o^i` for all `t : Fin 30` and `i : Fin 3`). -/
theorem quadrotorRefHorizLine_ne_obstacleCenter (s : ℝ) (i : Fin 3) :
    quadrotorRefHorizLine s ≠ quadrotorObstacleCenter i := by
  intro heq
  have hdiff : (quadrotorRefHorizLine s).ofLp 0 - (quadrotorRefHorizLine s).ofLp 1 = 1 := by
    simp only [quadrotorRefHorizLine, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  rw [heq] at hdiff
  fin_cases i
  · norm_num [quadrotorObstacleCenter] at hdiff
  · norm_num [quadrotorObstacleCenter] at hdiff
  · norm_num [quadrotorObstacleCenter] at hdiff

/-- Specialization of `quadrotorRefHorizLine_ne_obstacleCenter` to discrete steps `t : Fin 30`. -/
theorem quadrotorRefHorizPos_ne_obstacleCenter (t : Fin 30) (i : Fin 3) :
    quadrotorRefHorizPos t ≠ quadrotorObstacleCenter i :=
  quadrotorRefHorizLine_ne_obstacleCenter _ i

private lemma quadrotorObstacle_center_dist_sq_gt {i j : Fin 3} (hij : i ≠ j) :
    (quadrotorObstacleRadius i + quadrotorObstacleRadius j) ^ 2 <
      ‖quadrotorObstacleCenter i - quadrotorObstacleCenter j‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simp [quadrotorObstacleCenter, quadrotorObstacleRadius, Real.norm_eq_abs, sq_abs]; norm_num
  · simp [quadrotorObstacleCenter, quadrotorObstacleRadius, Real.norm_eq_abs, sq_abs]; norm_num
  · simp [quadrotorObstacleCenter, quadrotorObstacleRadius, Real.norm_eq_abs, sq_abs]; norm_num
  · exact (hij rfl).elim
  · simp [quadrotorObstacleCenter, quadrotorObstacleRadius, Real.norm_eq_abs, sq_abs]; norm_num
  · simp [quadrotorObstacleCenter, quadrotorObstacleRadius, Real.norm_eq_abs, sq_abs]; norm_num
  · simp [quadrotorObstacleCenter, quadrotorObstacleRadius, Real.norm_eq_abs, sq_abs]; norm_num
  · exact (hij rfl).elim

/-- The three open obstacle disks `{p ∈ ℝ² | ‖p - o^i‖ < ρ^i}` are pairwise disjoint: for every
`p ∈ ℝ²`, at most one `i : Fin 3` satisfies `‖p - o^i‖ < ρ^i`. -/
theorem quadrotorObstacle_atMostOne_active (p : EuclideanSpace ℝ (Fin 2)) {i j : Fin 3}
    (hi : ‖p - quadrotorObstacleCenter i‖ < quadrotorObstacleRadius i)
    (hj : ‖p - quadrotorObstacleCenter j‖ < quadrotorObstacleRadius j) :
    i = j := by
  by_contra hij
  have hsep := quadrotorObstacle_center_dist_sq_gt hij
  have htri : ‖quadrotorObstacleCenter i - quadrotorObstacleCenter j‖ ≤
      ‖p - quadrotorObstacleCenter i‖ + ‖p - quadrotorObstacleCenter j‖ := by
    calc ‖quadrotorObstacleCenter i - quadrotorObstacleCenter j‖
        = ‖(p - quadrotorObstacleCenter j) - (p - quadrotorObstacleCenter i)‖ := by
            congr 1; abel
      _ ≤ ‖p - quadrotorObstacleCenter j‖ + ‖p - quadrotorObstacleCenter i‖ := norm_sub_le _ _
      _ = ‖p - quadrotorObstacleCenter i‖ + ‖p - quadrotorObstacleCenter j‖ := add_comm _ _
  have hlt : ‖quadrotorObstacleCenter i - quadrotorObstacleCenter j‖ <
      quadrotorObstacleRadius i + quadrotorObstacleRadius j :=
    htri.trans_lt (add_lt_add hi hj)
  have hnn : 0 ≤ ‖quadrotorObstacleCenter i - quadrotorObstacleCenter j‖ := norm_nonneg _
  nlinarith

/-- Relational specification of the boundary-projected linearization point `r̃` associated with a
reference position `p ∈ ℝ²`: equals `p` if `p` lies outside all open obstacle disks, and equals
`o^i + (ρ^i / ‖p - o^i‖) (p - o^i)` whenever `‖p - o^i‖ < ρ^i`. -/
def IsQuadrotorLinearizationPoint (p rTilde : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ((∀ i : Fin 3, quadrotorObstacleRadius i ≤ ‖p - quadrotorObstacleCenter i‖) ∧ rTilde = p) ∨
  (∃ i : Fin 3, ‖p - quadrotorObstacleCenter i‖ < quadrotorObstacleRadius i ∧
    rTilde = quadrotorObstacleCenter i +
      (quadrotorObstacleRadius i / ‖p - quadrotorObstacleCenter i‖) •
        (p - quadrotorObstacleCenter i))

/-- Explicit computation of the unique boundary-projected linearization point `r̃` from `p ∈ ℝ²`. -/
noncomputable def quadrotorLinearizationPoint (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if ‖p - quadrotorObstacleCenter 0‖ < quadrotorObstacleRadius 0 then
    quadrotorObstacleCenter 0 +
      (quadrotorObstacleRadius 0 / ‖p - quadrotorObstacleCenter 0‖) •
        (p - quadrotorObstacleCenter 0)
  else if ‖p - quadrotorObstacleCenter 1‖ < quadrotorObstacleRadius 1 then
    quadrotorObstacleCenter 1 +
      (quadrotorObstacleRadius 1 / ‖p - quadrotorObstacleCenter 1‖) •
        (p - quadrotorObstacleCenter 1)
  else if ‖p - quadrotorObstacleCenter 2‖ < quadrotorObstacleRadius 2 then
    quadrotorObstacleCenter 2 +
      (quadrotorObstacleRadius 2 / ‖p - quadrotorObstacleCenter 2‖) •
        (p - quadrotorObstacleCenter 2)
  else p

/-- Well-definedness and uniqueness of the linearization point `r̃_t` at every step `t : Fin 30`:
`r̂_{t+1} ≠ o^i` for all `i : Fin 3`, and `quadrotorLinearizationPoint (quadrotorRefHorizPos t)` is
the unique vector satisfying `IsQuadrotorLinearizationPoint (quadrotorRefHorizPos t)`. -/
theorem existsUnique_quadrotorLinearizationPoint (t : Fin 30) :
    (∀ i : Fin 3, ‖quadrotorRefHorizPos t - quadrotorObstacleCenter i‖ ≠ 0) ∧
    ∃! rTilde : EuclideanSpace ℝ (Fin 2),
      IsQuadrotorLinearizationPoint (quadrotorRefHorizPos t) rTilde := by
  let p := quadrotorRefHorizPos t
  have hne : ∀ i : Fin 3, ‖p - quadrotorObstacleCenter i‖ ≠ 0 := fun i ↦
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (quadrotorRefHorizPos_ne_obstacleCenter t i))
  have hexists : IsQuadrotorLinearizationPoint p (quadrotorLinearizationPoint p) := by
    dsimp only [quadrotorLinearizationPoint]
    split_ifs with h0 h1 h2
    · exact Or.inr ⟨0, h0, rfl⟩
    · exact Or.inr ⟨1, h1, rfl⟩
    · exact Or.inr ⟨2, h2, rfl⟩
    · refine Or.inl ⟨fun i ↦ ?_, rfl⟩
      fin_cases i
      · exact not_lt.mp h0
      · exact not_lt.mp h1
      · exact not_lt.mp h2
  refine ⟨hne, quadrotorLinearizationPoint p, hexists, fun y hy ↦ ?_⟩
  rcases hy with ⟨hall_y, rfl⟩ | ⟨i, hi_y, rfl⟩
  · rcases hexists with ⟨_, heq⟩ | ⟨j, hj, _⟩
    · exact heq.symm
    · exact (not_lt_of_ge (hall_y j) hj).elim
  · rcases hexists with ⟨hall_x, _⟩ | ⟨j, hj_x, heq⟩
    · exact (not_lt_of_ge (hall_x i) hi_y).elim
    · have hij : i = j := quadrotorObstacle_atMostOne_active p hi_y hj_x
      subst hij
      exact heq.symm

/-- Every step's linearization point `r̃_t = quadrotorLinearizationPoint (quadrotorRefHorizPos t)`
lies outside the open interior of all three obstacle disks (`ρ^i ≤ ‖r̃_t - o^i‖` for all `i`),
and hence the zero-velocity state `[r̃_t, 0; 0₃]` simultaneously satisfies all three linearized
halfspace inequalities `a_t^i ≤ ⟪c_t^i, x⟫` at time step `t`. -/
theorem quadrotorLinearizationPoint_outside_obstacles (t : Fin 30) (i : Fin 3) :
    let rTilde := quadrotorLinearizationPoint (quadrotorRefHorizPos t)
    let xTilde : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) :=
      WithLp.toLp 2 (Sum.elim ![rTilde.ofLp 0, rTilde.ofLp 1, 0] (fun _ ↦ 0))
    quadrotorObstacleRadius i ≤ ‖rTilde - quadrotorObstacleCenter i‖ ∧
      obstacleHalfspaceOffset rTilde (quadrotorObstacleCenter i) (quadrotorObstacleRadius i) ≤
        ⟪obstacleHalfspaceNormal quadrotorHorizProj rTilde (quadrotorObstacleCenter i),
          xTilde⟫_ℝ := by
  intro rTilde xTilde
  let p := quadrotorRefHorizPos t
  have hspec := (existsUnique_quadrotorLinearizationPoint t)
  have hne : ∀ j : Fin 3, ‖p - quadrotorObstacleCenter j‖ ≠ 0 := hspec.1
  have hexists : IsQuadrotorLinearizationPoint p rTilde := by
    dsimp only [rTilde, p, quadrotorLinearizationPoint]
    split_ifs with h0 h1 h2
    · exact Or.inr ⟨0, h0, rfl⟩
    · exact Or.inr ⟨1, h1, rfl⟩
    · exact Or.inr ⟨2, h2, rfl⟩
    · refine Or.inl ⟨fun j ↦ ?_, rfl⟩
      fin_cases j
      · exact not_lt.mp h0
      · exact not_lt.mp h1
      · exact not_lt.mp h2
  have hrad_nn : 0 ≤ quadrotorObstacleRadius i := by
    fin_cases i <;> norm_num [quadrotorObstacleRadius]
  have hout : quadrotorObstacleRadius i ≤ ‖rTilde - quadrotorObstacleCenter i‖ := by
    rcases hexists with ⟨hall, hr⟩ | ⟨j, hj, hr⟩
    · rw [hr]; exact hall i
    · have hrad_j : 0 ≤ quadrotorObstacleRadius j := by
        fin_cases j <;> norm_num [quadrotorObstacleRadius]
      have hon_j : ‖rTilde - quadrotorObstacleCenter j‖ = quadrotorObstacleRadius j := by
        rw [hr, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
          (div_nonneg hrad_j (norm_nonneg _)), div_mul_cancel₀ _ (hne j)]
      rcases eq_or_ne i j with rfl | hij
      · exact hon_j.ge
      · have hsep := quadrotorObstacle_center_dist_sq_gt hij
        have htri : ‖quadrotorObstacleCenter i - quadrotorObstacleCenter j‖ ≤
            ‖rTilde - quadrotorObstacleCenter i‖ + ‖rTilde - quadrotorObstacleCenter j‖ := by
          calc ‖quadrotorObstacleCenter i - quadrotorObstacleCenter j‖
              = ‖(rTilde - quadrotorObstacleCenter j) - (rTilde - quadrotorObstacleCenter i)‖ := by
                  congr 1; abel
            _ ≤ ‖rTilde - quadrotorObstacleCenter j‖ +
                  ‖rTilde - quadrotorObstacleCenter i‖ := norm_sub_le _ _
            _ = ‖rTilde - quadrotorObstacleCenter i‖ +
                  ‖rTilde - quadrotorObstacleCenter j‖ := add_comm _ _
        rw [hon_j] at htri
        have hsep_norm : quadrotorObstacleRadius i + quadrotorObstacleRadius j <
            ‖quadrotorObstacleCenter i - quadrotorObstacleCenter j‖ := by
          by_contra! hle
          have hsq : ‖quadrotorObstacleCenter i - quadrotorObstacleCenter j‖ ^ 2 ≤
              (quadrotorObstacleRadius i + quadrotorObstacleRadius j) ^ 2 := by
            nlinarith [norm_nonneg (quadrotorObstacleCenter i - quadrotorObstacleCenter j)]
          linarith
        linarith
  refine ⟨hout, ?_⟩
  have hMx : (WithLp.toLp 2 (quadrotorHorizProj *ᵥ xTilde.ofLp) : EuclideanSpace ℝ (Fin 2)) =
      rTilde := by
    ext k
    fin_cases k <;>
      simp [quadrotorHorizProj, xTilde, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_three]
  have hid := norm_sub_sq_eq_halfspace_gap quadrotorHorizProj rTilde
    (quadrotorObstacleCenter i) (quadrotorObstacleRadius i) xTilde
  dsimp only at hid
  rw [hMx, sub_self, norm_zero] at hid
  have hsq : quadrotorObstacleRadius i ^ 2 ≤ ‖rTilde - quadrotorObstacleCenter i‖ ^ 2 := by
    nlinarith [norm_nonneg (rTilde - quadrotorObstacleCenter i)]
  linarith

/-- Concrete `τ = 30` 3DoF quadrotor path-planning `MPCProblem` with `m₀ = 0.35`, `g₀ = 9.8`,
`Δ = 1/4`, `Q = blkdiag(I₃, 2.5 I₃)`, `R = 0.5 I₃`, `γ = 3`, `θ = π/4`, `δ₁ = 3`, `δ₂ = 5`,
`ρ₁ = 5`, `ρ₂ = 2`, and linearized cylindrical obstacle constraints generated by
`quadrotorLinearizationPoint (quadrotorRefHorizPos t)`. -/
noncomputable def quadrotorMPC (x0 : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3)) :
    MPCProblem (Fin 3 ⊕ Fin 3) (Fin 3) (Fin 3) (Fin 1) 30 where
  stateMat := Dynamics.zohStateMat quadrotorAc (1 / 4)
  inputMat := Dynamics.zohInputMat quadrotorAc (quadrotorBc (7 / 20)) (1 / 4)
  affineVec := fun _ ↦ WithLp.toLp 2 (zohAffineVec quadrotorAc (quadrotorHc (49 / 5)) (1 / 4))
  initState := x0
  stateWeight := Matrix.fromBlocks 1 0 0 ((5 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
  inputWeight := (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  refState := fun t ↦
    let r2 := quadrotorRefHorizPos t
    WithLp.toLp 2 (Sum.elim ![r2.ofLp 0, r2.ofLp 1, 0] (fun _ ↦ 0))
  refInput := fun _ ↦ 0
  inputRateBound := 3
  stateConMat := fun t ↦ Matrix.of fun i col ↦
    (obstacleHalfspaceNormal quadrotorHorizProj
      (quadrotorLinearizationPoint (quadrotorRefHorizPos t))
      (quadrotorObstacleCenter i)).ofLp col
  stateConVec := fun t ↦ WithLp.toLp 2 fun i ↦
    obstacleHalfspaceOffset
      (quadrotorLinearizationPoint (quadrotorRefHorizPos t))
      (quadrotorObstacleCenter i) (quadrotorObstacleRadius i)
  inputConMat := fun _ ↦ Matrix.of fun _ j ↦ quadrotorUnitVec.ofLp j
  inputConVec := fun _ ↦ WithLp.toLp 2 fun _ ↦ 2
  stateSet := quadrotorStateSet 3 5
  inputSet := quadrotorInputSet (Real.pi / 4) 5

/-- Symmetry of the condensed Hessian of `quadrotorMPC x0`. -/
lemma quadrotorMPC_condensedHessian_isHermitian
    (x0 : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3)) :
    (quadrotorMPC x0).condensedHessian.IsHermitian :=
  (quadrotorMPC x0).condensedHessian_posDef
    (posDef_fromBlocks_diag posDef_one (posDef_smul_one (by norm_num)))
    (posDef_smul_one (by norm_num)) |>.isHermitian

/-- Conic regularity (`Q ≻ 0`, `R ≻ 0`, `0 < μ ≤ λ`, `IsStronglyConvex`, `IsSmooth`, `IsClosed`,
`Convex`) and cylindrical obstacle-avoidance safety for `quadrotorMPC x0`: every trajectory
`(x, u)` satisfying `(quadrotorMPC x0).IsMPCFeasible x u` avoids the interiors of all three
cylindrical obstacles (`(ρ^i)² ≤ ‖M x_t - o^i‖²`) at every discrete time step `t : Fin 30`. -/
theorem quadrotorMPC_regularity_and_obstacle_safety
    (x0 : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3)) :
    let M := quadrotorMPC x0
    let hH := quadrotorMPC_condensedHessian_isHermitian x0
    let mu : ℝ := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
    let lam : ℝ := Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues
    M.stateWeight.PosDef ∧
      M.inputWeight.PosDef ∧
      0 < mu ∧ mu ≤ lam ∧
      IsStronglyConvex M.toConicProblem.obj M.toConicProblem.grad mu ∧
      IsSmooth M.toConicProblem.obj M.toConicProblem.grad lam ∧
      IsClosed M.toConicProblem.domain ∧
      Convex ℝ M.toConicProblem.domain ∧
      ∀ x u, M.IsMPCFeasible x u → ∀ (t : Fin 30) (i : Fin 3),
        quadrotorObstacleRadius i ^ 2 ≤
          ‖(WithLp.toLp 2 (quadrotorHorizProj *ᵥ (x t).ofLp) : EuclideanSpace ℝ (Fin 2)) -
            quadrotorObstacleCenter i‖ ^ 2 := by
  intro M hH mu lam
  have hQ : M.stateWeight.PosDef :=
    posDef_fromBlocks_diag posDef_one (posDef_smul_one (by norm_num))
  have hR : M.inputWeight.PosDef := posDef_smul_one (by norm_num)
  have hcos : 0 ≤ Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    positivity
  have hX := quadrotorStateSet_regularity
    (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 5)
  have hU := quadrotorInputSet_regularity hcos (by norm_num : (0 : ℝ) ≤ 5)
  have hne_idx : Nonempty (MPCProblem.PrimalIdx (Fin 3 ⊕ Fin 3) (Fin 3) 30) :=
    ⟨Sum.inr (0, 0)⟩
  have hreg := M.regularity_toConicProblem hQ hR hX.2.1 hX.2.2 hU.2.1 hU.2.2 hne_idx
  refine ⟨hQ, hR, hreg.2.2.1, hreg.2.2.2.1, hreg.2.2.2.2.1, hreg.2.2.2.2.2.1,
    hreg.2.2.2.2.2.2.1, hreg.2.2.2.2.2.2.2, fun x u hfeas t i ↦ ?_⟩
  have hsc := hfeas.2.2.1 t i
  apply obstacle_avoidance_of_halfspace
      (rTilde := quadrotorLinearizationPoint (quadrotorRefHorizPos t))
  have hip : ⟪obstacleHalfspaceNormal quadrotorHorizProj
      (quadrotorLinearizationPoint (quadrotorRefHorizPos t)) (quadrotorObstacleCenter i),
      x t⟫_ℝ = ((M.stateConMat t) *ᵥ (x t).ofLp) i := by
    simp only [M, quadrotorMPC, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hip]
  exact hsc

end QuadrotorPathPlanning

end Papers.arxiv_2108_10260
