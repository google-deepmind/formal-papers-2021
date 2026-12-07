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

public import PaperLib.Optimization.Control.ZeroOrderHold
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2108_10260.Convergence
public import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

import Mathlib.Analysis.Normed.Field.Instances

/-!
# Zero-Order Hold Discretization and Conic Optimal Control Reduction

Formalizes Section 4.1 (`subsec: optimal control`), Appendix E (`app: matrices`), and the
product-set projection splitting lemma of Section 4.2 (`subsec: numerics`) of
*Proportional-Integral Projected Gradient Method for Conic Optimization* (`arXiv:2108.10260v2`).

## Main declarations

- `Papers.arxiv_2108_10260.zohAffineVec`: affine ZOH term
  `h = (∫_0^Δ exp(A_c s) ds) h_c` (`\eqref{eqn: ZOH}`).
- `Papers.arxiv_2108_10260.eq_zohStateMat_mulVec_add_zohInputMat_add_zohAffineVec_of_hasDerivAt`,
  `Papers.arxiv_2108_10260.eq_zoh_affine_trajectory_of_piecewiseConst`, and
  `Papers.arxiv_2108_10260.exists_zoh_affine_ode_of_discrete_trajectory`: bidirectional
  continuous-to-discrete equivalence between `\eqref{sys: CT ATI}` and `\eqref{sys: DT ATI}` over
  uniform step size `Δ`.
- `Papers.arxiv_2108_10260.MPCProblem`: finite-horizon discrete-time constrained optimal control
  problem `\eqref{opt: mpc}`, with `IsMPCFeasible` and `IsMPCOptimal`.
- `Papers.arxiv_2108_10260.MPCProblem.toConicProblem`: repaired conic-optimization reduction
  (`Appendix \ref{app: matrices}`), using `0`-based reference `û_0,...,û_{τ-1}`, `p = -P ẑ`, and
  objective shift `(1/2) ‖ẑ‖_P²`.
- `Papers.arxiv_2108_10260.MPCProblem.isFeasible_toConicProblem_iff`,
  `Papers.arxiv_2108_10260.MPCProblem.isOptimal_toConicProblem_iff`,
  `Papers.arxiv_2108_10260.MPCProblem.assumptions_toConicProblem`, and
  `Papers.arxiv_2108_10260.MPCProblem.pipg_stronglyConvex_rate_toConicProblem`: exact
  feasibility/optimality equivalences, strong convexity and smoothness (`μ = min eig > 0`,
  `λ = max eig`), KKT/Assumptions verification, and PIPG convergence for `\eqref{opt: mpc}`.
- `Papers.arxiv_2108_10260.metricProj_prodSet_sum`: product-set projection splitting on
  `EuclideanSpace ℝ (ι₁ ⊕ ι₂)` (`\pi_{D₁ × D₂}[x₁; x₂] = [\pi_{D₁}[x₁]; \pi_{D₂}[x₂]]`).

## Source correspondence

- `experiment/experiment.tex`: `\eqref{sys: CT ATI}`, `\eqref{sys: DT ATI}`, `\eqref{eqn: ZOH}`,
  `\eqref{opt: mpc}` (`\eqref{mpc: cost}`–`\eqref{mpc: input}`), and Section 4.2.1 product-set
  projection splitting (`experiment/experiment.tex:176–186`).
- `appendix/matrix.tex`: transformation of `\eqref{opt: mpc}` into `\eqref{opt: conic}`.

## Formalization Notes

In `Appendix \ref{app: matrices}` (`appendix/matrix.tex:11, 16–18`), `p` is written as
`[x̂_1ᵀ ... x̂_τᵀ û_1ᵀ ... û_τᵀ]ᵀ` without the `-P` factor and with `1`-based `û` indices.
To match `\eqref{mpc: cost}` (`experiment/experiment.tex:33`), `MPCProblem.toConicProblem` uses
`p = -P ẑ` with `0`-based `û_0,...,û_{τ-1}` and adds the constant `(1/2) ⟨ẑ, P ẑ⟩`, so that the
condensed objective equals `\eqref{mpc: cost}` identically; see
`Papers/arxiv_2108_10260/Errata.lean` (`erratum_appendix_mpc_quadratic_mismatch`) for a compiling
disproof of the unadjusted formula.
-/

@[expose] public section

namespace Papers.arxiv_2108_10260

open scoped InnerProductSpace Matrix Kronecker Matrix.Norms.L2Operator

/-! ### Affine Zero-Order Hold Discretization (`\eqref{sys: CT ATI}`–`\eqref{eqn: ZOH}`) -/

section AffineZOH

variable {nx nu : Type*}

/-- Affine zero-order hold offset vector `h = (∫_0^Δ exp(s A_c) ds) h_c`. -/
noncomputable def zohAffineVec [Fintype nx] [DecidableEq nx]
    (Ac : Matrix nx nx ℝ) (hc : nx → ℝ) (Δ : ℝ) : nx → ℝ :=
  Dynamics.zohInputMat Ac (Matrix.of fun i (_ : Unit) ↦ hc i) Δ *ᵥ (fun _ ↦ 1)

/-- Definitional formula for `zohAffineVec`. -/
lemma zohAffineVec_def [Fintype nx] [DecidableEq nx]
    (Ac : Matrix nx nx ℝ) (hc : nx → ℝ) (Δ : ℝ) :
    zohAffineVec Ac hc Δ =
      Dynamics.zohInputMat Ac (Matrix.of fun i (_ : Unit) ↦ hc i) Δ *ᵥ (fun _ ↦ 1) := rfl

/-- Integral representation `zohAffineVec Ac hc Δ = (∫ τ in 0..Δ, exp(τ A_c)) *ᵥ hc`. -/
theorem zohAffineVec_eq_integral_mulVec [Fintype nx] [DecidableEq nx]
    (Ac : Matrix nx nx ℝ) (hc : nx → ℝ) (Δ : ℝ) :
    zohAffineVec Ac hc Δ = (∫ τ in (0 : ℝ)..Δ, NormedSpace.exp (τ • Ac)) *ᵥ hc := by
  rw [zohAffineVec_def, Dynamics.zohInputMat_eq_integral_exp_mul, ← Matrix.mulVec_mulVec]
  congr 1
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- Augmented `(nx × (nu ⊕ Unit))` continuous input matrix `[B_c | h_c]` reducing affine dynamics
`x' = A_c x + B_c u + h_c` to linear dynamics with input `(u, 1)`. -/
private noncomputable def augInputMat (Bc : Matrix nx nu ℝ) (hc : nx → ℝ) :
    Matrix nx (nu ⊕ Unit) ℝ :=
  Matrix.of fun i ↦ Sum.elim (Bc i) (fun _ ↦ hc i)

private lemma augInputMat_mulVec [Fintype nu] (Bc : Matrix nx nu ℝ) (hc : nx → ℝ) (u : nu → ℝ) :
    augInputMat Bc hc *ᵥ Sum.elim u (fun _ ↦ 1) = Bc *ᵥ u + hc := by
  ext i
  simp [augInputMat, Matrix.mulVec, dotProduct]

private lemma zohInputMat_augInputMat_mulVec [Fintype nx] [DecidableEq nx] [Fintype nu]
    (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (hc : nx → ℝ) (Δ : ℝ) (u : nu → ℝ) :
    Dynamics.zohInputMat Ac (augInputMat Bc hc) Δ *ᵥ Sum.elim u (fun _ ↦ 1) =
      Dynamics.zohInputMat Ac Bc Δ *ᵥ u + zohAffineVec Ac hc Δ := by
  rw [Dynamics.zohInputMat_eq_integral_exp_mul, zohAffineVec_eq_integral_mulVec,
    Dynamics.zohInputMat_eq_integral_exp_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    augInputMat_mulVec, Matrix.mulVec_add]

/-- Single-step continuous-to-discrete affine ZOH identity: on `[a, b]` (`a ≤ b`), if `x` is
continuous on `[a, b]` and `x'(t) = A_c x(t) + B_c u + h_c` on `(a, b)`, then
`x(b) = exp((b - a) A_c) x(a) + B_d(b - a) u + h(b - a)`. -/
theorem eq_zohStateMat_mulVec_add_zohInputMat_add_zohAffineVec_of_hasDerivAt
    [Fintype nx] [DecidableEq nx] [Fintype nu]
    {Ac : Matrix nx nx ℝ} {Bc : Matrix nx nu ℝ} {hc : nx → ℝ}
    {x : ℝ → nx → ℝ} {u : nu → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : ContinuousOn x (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt x (Ac *ᵥ x t + Bc *ᵥ u + hc) t) :
    x b = Dynamics.zohStateMat Ac (b - a) *ᵥ x a +
      Dynamics.zohInputMat Ac Bc (b - a) *ᵥ u + zohAffineVec Ac hc (b - a) := by
  have hd : ∀ t ∈ Set.Ioo a b,
      HasDerivAt x (Ac *ᵥ x t + augInputMat Bc hc *ᵥ Sum.elim u (fun _ ↦ 1)) t := by
    intro t ht
    rw [augInputMat_mulVec, ← add_assoc]
    exact hderiv t ht
  have hlin := Dynamics.eq_zohStateMat_mulVec_add_zohInputMat_of_hasDerivAt hab hx hd
  rw [zohInputMat_augInputMat_mulVec, ← add_assoc] at hlin
  exact hlin

/-- Multi-step continuous-to-discrete equivalence on uniform grid `t ↦ a + t Δ` (`0 ≤ Δ`, `N : ℕ`):
under piecewise-constant input `u(s) = u_t` on `[a + t Δ, a + (t+1) Δ)` (`t < N`), any continuous
solution of `x'(s) = A_c x(s) + B_c u(s) + h_c` on `[a, a + N Δ]` differentiable off the grid
nodes satisfies `x_{t+1} = A x_t + B u_t + h` at every step `t < N`. -/
theorem eq_zoh_affine_trajectory_of_piecewiseConst
    [Fintype nx] [DecidableEq nx] [Fintype nu]
    {Ac : Matrix nx nx ℝ} {Bc : Matrix nx nu ℝ} {hc : nx → ℝ}
    {x : ℝ → nx → ℝ} {u : ℕ → nu → ℝ} {a Δ : ℝ} {N : ℕ} (hΔ : 0 ≤ Δ)
    (hx : ContinuousOn x (Set.Icc a (a + N * Δ)))
    (hderiv : ∀ t ∈ Set.Ioo a (a + N * Δ) \
        (Dynamics.gridNodesFinset a (a + N * Δ) N : Set ℝ),
      HasDerivAt x (Ac *ᵥ x t +
        Bc *ᵥ Dynamics.piecewiseConstFun a (a + N * Δ) N u t + hc) t) :
    ∀ t < N,
      x (Dynamics.timeGridNode a (a + N * Δ) N (t + 1)) =
        Dynamics.zohStateMat Ac Δ *ᵥ x (Dynamics.timeGridNode a (a + N * Δ) N t) +
          Dynamics.zohInputMat Ac Bc Δ *ᵥ u t + zohAffineVec Ac hc Δ := by
  intro t ht
  have hab : a ≤ a + N * Δ := by
    have : 0 ≤ (N : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg N) hΔ
    linarith
  have hstep_val : Dynamics.timeGridStep a (a + N * Δ) N = Δ := by
    have hN : N ≠ 0 := by omega
    rw [Dynamics.timeGridStep_apply, add_sub_cancel_left]
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    field_simp [hNr]
  let uAug : ℕ → nu ⊕ Unit → ℝ := fun k ↦ Sum.elim (u k) (fun _ ↦ 1)
  have hpc_aug : ∀ s, Dynamics.piecewiseConstFun a (a + N * Δ) N uAug s =
      Sum.elim (Dynamics.piecewiseConstFun a (a + N * Δ) N u s) (fun _ ↦ 1) := by
    intro s
    simp only [Dynamics.piecewiseConstFun_apply, uAug]
  have hd_aug : ∀ s ∈ Set.Ioo a (a + N * Δ) \
      (Dynamics.gridNodesFinset a (a + N * Δ) N : Set ℝ),
      HasDerivAt x (Ac *ᵥ x s +
        augInputMat Bc hc *ᵥ Dynamics.piecewiseConstFun a (a + N * Δ) N uAug s) s := by
    intro s hs
    rw [hpc_aug s, augInputMat_mulVec, ← add_assoc]
    exact hderiv s hs
  have hlin := Dynamics.eq_zoh_step_of_piecewiseConstFun hab hx hd_aug t ht
  rw [hstep_val] at hlin
  dsimp only [uAug] at hlin
  rw [zohInputMat_augInputMat_mulVec, ← add_assoc] at hlin
  exact hlin

/-- Converse discrete-to-continuous affine ZOH reconstruction on uniform grid `t ↦ a + t Δ`
(`0 ≤ Δ`, `N : ℕ`): for any discrete trajectory `x_d : ℕ → nx → ℝ` and `u : ℕ → nu → ℝ` satisfying
`x_d (t + 1) = A x_d t + B u_t + h` for all `t < N`, the continuous variation-of-constants curve
`x(s) = Matrix.linearVariationOfConstants A_c (s ↦ B_c u(s) + h_c) a (x_d 0) s` is continuous on
`[a, a + N Δ]`, satisfies `x'(s) = A_c x(s) + B_c u(s) + h_c` off the grid nodes, and matches
`x(a + t Δ) = x_d t` for every `t ≤ N`. -/
theorem exists_zoh_affine_ode_of_discrete_trajectory
    [Fintype nx] [DecidableEq nx] [Fintype nu]
    {Ac : Matrix nx nx ℝ} {Bc : Matrix nx nu ℝ} {hc : nx → ℝ}
    {xd : ℕ → nx → ℝ} {u : ℕ → nu → ℝ} {a Δ : ℝ} {N : ℕ} (hΔ : 0 ≤ Δ)
    (hdyn : ∀ t < N, xd (t + 1) =
      Dynamics.zohStateMat Ac Δ *ᵥ xd t +
        Dynamics.zohInputMat Ac Bc Δ *ᵥ u t + zohAffineVec Ac hc Δ) :
    let x : ℝ → nx → ℝ := Matrix.linearVariationOfConstants Ac
      (fun s ↦ Bc *ᵥ Dynamics.piecewiseConstFun a (a + N * Δ) N u s + hc) a (xd 0)
    ContinuousOn x (Set.Icc a (a + N * Δ)) ∧
      (∀ t ∈ Set.Ioo a (a + N * Δ) \
          (Dynamics.gridNodesFinset a (a + N * Δ) N : Set ℝ),
        HasDerivAt x (Ac *ᵥ x t +
          Bc *ᵥ Dynamics.piecewiseConstFun a (a + N * Δ) N u t + hc) t) ∧
      (∀ t ≤ N, x (Dynamics.timeGridNode a (a + N * Δ) N t) = xd t) := by
  intro x
  have hab : a ≤ a + N * Δ := by
    have : 0 ≤ (N : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg N) hΔ
    linarith
  let uAug : ℕ → nu ⊕ Unit → ℝ := fun k ↦ Sum.elim (u k) (fun _ ↦ 1)
  have hf_eq : (fun s ↦ augInputMat Bc hc *ᵥ
      Dynamics.piecewiseConstFun a (a + N * Δ) N uAug s) =
      (fun s ↦ Bc *ᵥ Dynamics.piecewiseConstFun a (a + N * Δ) N u s + hc) := by
    funext s
    have hpc : Dynamics.piecewiseConstFun a (a + N * Δ) N uAug s =
        Sum.elim (Dynamics.piecewiseConstFun a (a + N * Δ) N u s) (fun _ ↦ 1) := by
      simp [Dynamics.piecewiseConstFun_apply, uAug]
    rw [hpc, augInputMat_mulVec]
  have hvoc := Dynamics.hasDerivAt_linearVariationOfConstants_piecewiseConstFun
    Ac (augInputMat Bc hc) hab N (xd 0) uAug
  dsimp only at hvoc
  rw [hf_eq] at hvoc
  refine ⟨hvoc.1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hderiv := hvoc.2.1 t ht
    rw [congr_fun hf_eq t, ← add_assoc] at hderiv
    exact hderiv
  · dsimp only [x]
    rw [hvoc.2.2 t ht]
    induction t with
    | zero => simp
    | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le ht
      have hstep_val : Dynamics.timeGridStep a (a + N * Δ) N = Δ := by
        have hN : N ≠ 0 := by omega
        rw [Dynamics.timeGridStep_apply, add_sub_cancel_left]
        have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
        field_simp [hNr]
      rw [Matrix.controlTrajectory_succ, ih hkN.le, hstep_val]
      dsimp only [uAug]
      rw [zohInputMat_augInputMat_mulVec, ← add_assoc, ← hdyn k hkN]

end AffineZOH

/-! ### Matrix Spectral Bounds and Block Positive Definiteness -/

section MatrixSpectrumAndBlocks

open scoped Matrix.Norms.L2Operator

/-- Every eigenvalue of a positive definite real symmetric matrix is strictly positive. -/
lemma eigenvalues_pos_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (i : ι) : 0 < hP.isHermitian.eigenvalues i := by
  let v := hP.isHermitian.eigenvectorBasis i
  have hv_ne : v.ofLp ≠ 0 := by
    intro h0
    have hn := hP.isHermitian.eigenvectorBasis.norm_eq_one i
    have hv0 : v = 0 := WithLp.ofLp_injective 2 h0
    change ‖v‖ = 1 at hn
    rw [hv0, norm_zero] at hn
    norm_num at hn
  have hpos := hP.dotProduct_mulVec_pos hv_ne
  rw [Matrix.IsHermitian.eigenvalues_eq]
  simpa using hpos

/-- Spectral quadratic form expansion for a Hermitian real matrix `P`:
`⟪x, P *ᵥ x⟫ = ∑ i, λ_i ⟪v_i, x⟫^2`. -/
private lemma inner_mulVec_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) (x : EuclideanSpace ℝ ι) :
    ⟪x, WithLp.toLp 2 (P *ᵥ x.ofLp)⟫_ℝ =
      ∑ i : ι, hP.eigenvalues i * ⟪hP.eigenvectorBasis i, x⟫_ℝ ^ 2 := by
  let b := hP.eigenvectorBasis
  have hx : x = ∑ i : ι, ⟪b i, x⟫_ℝ • b i := (b.sum_repr' x).symm
  have hPx : WithLp.toLp 2 (P *ᵥ x.ofLp) =
      ∑ i : ι, (hP.eigenvalues i * ⟪b i, x⟫_ℝ) • b i := by
    apply WithLp.ofLp_injective 2
    have hxof : x.ofLp = ∑ i : ι, ⟪b i, x⟫_ℝ • (b i).ofLp := by
      calc x.ofLp = (∑ i : ι, ⟪b i, x⟫_ℝ • b i).ofLp := by rw [← hx]
        _ = ∑ i : ι, ⟪b i, x⟫_ℝ • (b i).ofLp := by simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
    rw [hxof, Matrix.mulVec_sum]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, hP.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
  rw [hPx, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, real_inner_comm x (b i)]
  have hsq : hP.eigenvalues i * ⟪b i, x⟫_ℝ * ⟪b i, x⟫_ℝ =
      hP.eigenvalues i * ⟪b i, x⟫_ℝ ^ 2 := by ring
  simpa only [real_inner_comm (b i) x] using hsq

/-- Rayleigh quotient lower and upper bounds in terms of uniform eigenvalue bounds. -/
private lemma rayleigh_bounds_of_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) {mu lam : ℝ}
    (hlo : ∀ i : ι, mu ≤ hP.eigenvalues i) (hhi : ∀ i : ι, hP.eigenvalues i ≤ lam)
    (x : EuclideanSpace ℝ ι) :
    mu * ‖x‖ ^ 2 ≤ ⟪x, WithLp.toLp 2 (P *ᵥ x.ofLp)⟫_ℝ ∧
      ⟪x, WithLp.toLp 2 (P *ᵥ x.ofLp)⟫_ℝ ≤ lam * ‖x‖ ^ 2 := by
  rw [inner_mulVec_eq_sum_eigenvalues hP x]
  have hnorm : ∑ i : ι, ⟪hP.eigenvectorBasis i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using hP.eigenvectorBasis.sum_sq_norm_inner_right x
  rw [← hnorm, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_right (hlo i) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (hhi i) (sq_nonneg _)

/-- Block-diagonal matrix `fromBlocks A 0 0 D` is `PosDef` when both `A` and `D` are `PosDef`. -/
lemma posDef_fromBlocks_diag {ι₁ ι₂ : Type*}
    {A : Matrix ι₁ ι₁ ℝ} {D : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A (0 : Matrix ι₁ ι₂ ℝ) (0 : Matrix ι₂ ι₁ ℝ) D).PosDef := by
  classical
  refine ⟨Matrix.IsHermitian.fromBlocks hA.isHermitian (by simp) hD.isHermitian, fun x hx ↦ ?_⟩
  let x₁ : ι₁ →₀ ℝ := x.comapDomain Sum.inl Sum.inl_injective.injOn
  let x₂ : ι₂ →₀ ℝ := x.comapDomain Sum.inr Sum.inr_injective.injOn
  have hsum_eq : ∀ f : ι₁ ⊕ ι₂ →₀ ℝ, ∀ g : ι₁ ⊕ ι₂ → ℝ → ℝ,
      f.sum g = (f.comapDomain Sum.inl Sum.inl_injective.injOn).sum (fun i a ↦ g (Sum.inl i) a) +
        (f.comapDomain Sum.inr Sum.inr_injective.injOn).sum (fun j a ↦ g (Sum.inr j) a) := by
    intro f g
    simp only [Finsupp.sum, Finsupp.comapDomain_apply]
    have hsub : f.support ⊆
        Finset.image Sum.inl (f.comapDomain Sum.inl Sum.inl_injective.injOn).support ∪
          Finset.image Sum.inr (f.comapDomain Sum.inr Sum.inr_injective.injOn).support := by
      intro s hs
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      cases s with
      | inl i =>
        left
        exact ⟨i, by simpa using hs, rfl⟩
      | inr j =>
        right
        exact ⟨j, by simpa using hs, rfl⟩
    have hdisj : Disjoint
        (Finset.image Sum.inl (f.comapDomain Sum.inl Sum.inl_injective.injOn).support)
        (Finset.image Sum.inr (f.comapDomain Sum.inr Sum.inr_injective.injOn).support) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      rcases Finset.mem_image.mp hs1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hs2 with ⟨_, _, hcon⟩
      cases hcon
    have hsplit : (Finset.image Sum.inl
        (f.comapDomain Sum.inl Sum.inl_injective.injOn).support).sum (fun s ↦ g s (f s)) +
        (Finset.image Sum.inr
        (f.comapDomain Sum.inr Sum.inr_injective.injOn).support).sum (fun s ↦ g s (f s)) =
        f.support.sum (fun s ↦ g s (f s)) := by
      rw [← Finset.sum_union hdisj]
      refine (Finset.sum_subset hsub ?_).symm
      intro s hs hnot
      simp only [Finset.mem_union, Finset.mem_image] at hs
      rcases hs with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · exact False.elim (hnot (by simpa using hi))
      · exact False.elim (hnot (by simpa using hj))
    rw [← hsplit, Finset.sum_image (fun a _ b _ h ↦ Sum.inl_injective h),
      Finset.sum_image (fun a _ b _ h ↦ Sum.inr_injective h)]
  have hquad : (x.sum fun s xs ↦ x.sum fun t xt ↦
      star xs * Matrix.fromBlocks A (0 : Matrix ι₁ ι₂ ℝ) (0 : Matrix ι₂ ι₁ ℝ) D s t * xt) =
      (x₁.sum fun i xi ↦ x₁.sum fun j xj ↦ star xi * A i j * xj) +
        (x₂.sum fun i xi ↦ x₂.sum fun j xj ↦ star xi * D i j * xj) := by
    rw [hsum_eq x]
    simp_rw [hsum_eq x]
    simp only [x₁, x₂, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      mul_zero, zero_mul, Finsupp.sum]
    simp only [Finset.sum_const_zero, add_zero, zero_add]
  rw [hquad]
  have hne : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hx
    ext s
    cases s with
    | inl i => exact congrFun (congrArg DFunLike.coe hboth.1) i
    | inr j => exact congrFun (congrArg DFunLike.coe hboth.2) j
  rcases hne with h1 | h2
  · have ha := hA.2 h1
    have hd : 0 ≤ x₂.sum fun i xi ↦ x₂.sum fun j xj ↦ star xi * D i j * xj := by
      rcases eq_or_ne x₂ 0 with h2eq | h2ne
      · simp [h2eq]
      · exact (hD.2 h2ne).le
    linarith
  · have ha : 0 ≤ x₁.sum fun i xi ↦ x₁.sum fun j xj ↦ star xi * A i j * xj := by
      rcases eq_or_ne x₁ 0 with h1eq | h1ne
      · simp [h1eq]
      · exact (hA.2 h1ne).le
    have hd := hD.2 h2
    linarith

end MatrixSpectrumAndBlocks

/-! ### Constrained Optimal Control Problem (`\eqref{opt: mpc}`) & Conic Reduction -/

section MPCReduction

/-- Finite-horizon discrete-time constrained linear-quadratic model predictive control problem:
minimize `(1/2) ∑_{t=0}^{τ-1} (‖x_{t+1} - x̂_{t+1}‖_Q² + ‖u_t - û_t‖_R²)` subject to
- `x_{t+1} = A x_t + B u_t + h_t` (`0 ≤ t < τ`),
- `‖u_{t+1} - u_t‖_∞ ≤ γ` (`0 ≤ t < τ - 1`),
- `C_t x_{t+1} - a_t ≥ 0`, `x_{t+1} ∈ X` (`0 ≤ t < τ`),
- `D_t u_t - b_t ≥ 0`, `u_t ∈ U` (`0 ≤ t < τ`). -/
structure MPCProblem (nx nu px pu : Type*) (tau : ℕ)
    [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu] where
  /-- State dynamics matrix `A ∈ ℝ^{n_x × n_x}`. -/
  stateMat : Matrix nx nx ℝ
  /-- Input matrix `B ∈ ℝ^{n_x × n_u}`. -/
  inputMat : Matrix nx nu ℝ
  /-- Affine dynamics disturbance/offset `t ↦ h_t ∈ ℝ^{n_x}` (allows `h_t ≡ h` or time-varying). -/
  affineVec : Fin tau → EuclideanSpace ℝ nx
  /-- Initial state `x_0 ∈ ℝ^{n_x}`. -/
  initState : EuclideanSpace ℝ nx
  /-- Symmetric positive definite state cost weight `Q ∈ ℝ^{n_x × n_x}`. -/
  stateWeight : Matrix nx nx ℝ
  /-- Symmetric positive definite input cost weight `R ∈ ℝ^{n_u × n_u}`. -/
  inputWeight : Matrix nu nu ℝ
  /-- Reference state trajectory `t ↦ x̂_{t+1} ∈ ℝ^{n_x}` (`t = 0,...,τ-1`). -/
  refState : Fin tau → EuclideanSpace ℝ nx
  /-- Reference input trajectory `t ↦ û_t ∈ ℝ^{n_u}` (`t = 0,...,τ-1`). -/
  refInput : Fin tau → EuclideanSpace ℝ nu
  /-- Input slew-rate limit `γ ≥ 0`. -/
  inputRateBound : ℝ
  /-- Linear state constraint matrices `t ↦ C_{t+1} ∈ ℝ^{p_x × n_x}`. -/
  stateConMat : Fin tau → Matrix px nx ℝ
  /-- Linear state constraint offsets `t ↦ a_{t+1} ∈ ℝ^{p_x}`. -/
  stateConVec : Fin tau → EuclideanSpace ℝ px
  /-- Linear input constraint matrices `t ↦ D_t ∈ ℝ^{p_u × n_u}`. -/
  inputConMat : Fin tau → Matrix pu nu ℝ
  /-- Linear input constraint offsets `t ↦ b_t ∈ ℝ^{p_u}`. -/
  inputConVec : Fin tau → EuclideanSpace ℝ pu
  /-- Closed convex state constraint set `X ⊆ ℝ^{n_x}`. -/
  stateSet : Set (EuclideanSpace ℝ nx)
  /-- Closed convex input constraint set `U ⊆ ℝ^{n_u}`. -/
  inputSet : Set (EuclideanSpace ℝ nu)

namespace MPCProblem

variable {nx nu px pu : Type*} {tau : ℕ}

/-- Primal optimization index type for stacked trajectories `(x_{1:τ}, u_{0:τ-1})`. -/
abbrev PrimalIdx (nx nu : Type*) (tau : ℕ) :=
  (Fin tau × nx) ⊕ (Fin tau × nu)

/-- Dual constraint index type for the 5-block condensed constraint formulation:
1. dynamics equality residuals `Fin tau × nx`,
2. upper slew-rate inequalities `Fin (tau - 1) × nu`,
3. lower slew-rate inequalities `Fin (tau - 1) × nu`,
4. state linear conic constraints `Fin tau × px`,
5. input linear conic constraints `Fin tau × pu`. -/
abbrev DualIdx (nx nu px pu : Type*) (tau : ℕ) :=
  (Fin tau × nx) ⊕
  (Fin (tau - 1) × nu) ⊕
  (Fin (tau - 1) × nu) ⊕
  (Fin tau × px) ⊕
  (Fin tau × pu)

/-- Pack trajectories `x : Fin tau → EuclideanSpace ℝ nx` (representing `x_1,...,x_τ`) and
`u : Fin tau → EuclideanSpace ℝ nu` (representing `u_0,...,u_{τ-1}`) into a vector in
`EuclideanSpace ℝ (PrimalIdx nx nu tau)`. -/
noncomputable def packPrimal (x : Fin tau → EuclideanSpace ℝ nx)
    (u : Fin tau → EuclideanSpace ℝ nu) : EuclideanSpace ℝ (PrimalIdx nx nu tau) :=
  WithLp.toLp 2 (Sum.elim (fun p ↦ (x p.1).ofLp p.2) (fun q ↦ (u q.1).ofLp q.2))

@[simp]
lemma packPrimal_inl (x : Fin tau → EuclideanSpace ℝ nx)
    (u : Fin tau → EuclideanSpace ℝ nu) (t : Fin tau) (i : nx) :
    (packPrimal x u).ofLp (Sum.inl (t, i)) = (x t).ofLp i := rfl

@[simp]
lemma packPrimal_inr (x : Fin tau → EuclideanSpace ℝ nx)
    (u : Fin tau → EuclideanSpace ℝ nu) (t : Fin tau) (i : nu) :
    (packPrimal x u).ofLp (Sum.inr (t, i)) = (u t).ofLp i := rfl

/-- Extract the state sequence `x_1,...,x_τ` from a stacked primal vector `z`. -/
noncomputable def unpackState (z : EuclideanSpace ℝ (PrimalIdx nx nu tau)) :
    Fin tau → EuclideanSpace ℝ nx :=
  fun t ↦ WithLp.toLp 2 fun i ↦ z.ofLp (Sum.inl (t, i))

@[simp]
lemma unpackState_apply (z : EuclideanSpace ℝ (PrimalIdx nx nu tau)) (t : Fin tau) (i : nx) :
    (unpackState z t).ofLp i = z.ofLp (Sum.inl (t, i)) := rfl

/-- Extract the input sequence `u_0,...,u_{τ-1}` from a stacked primal vector `z`. -/
noncomputable def unpackInput (z : EuclideanSpace ℝ (PrimalIdx nx nu tau)) :
    Fin tau → EuclideanSpace ℝ nu :=
  fun t ↦ WithLp.toLp 2 fun i ↦ z.ofLp (Sum.inr (t, i))

@[simp]
lemma unpackInput_apply (z : EuclideanSpace ℝ (PrimalIdx nx nu tau)) (t : Fin tau) (i : nu) :
    (unpackInput z t).ofLp i = z.ofLp (Sum.inr (t, i)) := rfl

@[simp]
lemma unpackState_packPrimal (x : Fin tau → EuclideanSpace ℝ nx)
    (u : Fin tau → EuclideanSpace ℝ nu) (t : Fin tau) :
    unpackState (packPrimal x u) t = x t := by
  ext i; rfl

lemma unpackState_packPrimal_eq (x : Fin tau → EuclideanSpace ℝ nx)
    (u : Fin tau → EuclideanSpace ℝ nu) :
    unpackState (packPrimal x u) = x :=
  funext (unpackState_packPrimal x u)

@[simp]
lemma unpackInput_packPrimal (x : Fin tau → EuclideanSpace ℝ nx)
    (u : Fin tau → EuclideanSpace ℝ nu) (t : Fin tau) :
    unpackInput (packPrimal x u) t = u t := by
  ext i; rfl

lemma unpackInput_packPrimal_eq (x : Fin tau → EuclideanSpace ℝ nx)
    (u : Fin tau → EuclideanSpace ℝ nu) :
    unpackInput (packPrimal x u) = u :=
  funext (unpackInput_packPrimal x u)

@[simp]
lemma packPrimal_unpack (z : EuclideanSpace ℝ (PrimalIdx nx nu tau)) :
    packPrimal (unpackState z) (unpackInput z) = z := by
  ext idx
  cases idx with
  | inl p => rfl
  | inr q => rfl

/-- Quadratic tracking cost on trajectories `(x, u)`:
`(1/2) ∑_{t=0}^{τ-1} (‖x_{t+1} - x̂_{t+1}‖_Q² + ‖u_t - û_t‖_R²)`, where
`‖v‖_M² = ⟨v, M v⟩`. -/
noncomputable def mpcObj [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu]
    (M : MPCProblem nx nu px pu tau)
    (x : Fin tau → EuclideanSpace ℝ nx) (u : Fin tau → EuclideanSpace ℝ nu) : ℝ :=
  (1 / 2 : ℝ) * ∑ t : Fin tau,
    (⟪x t - M.refState t, WithLp.toLp 2 (M.stateWeight *ᵥ (x t - M.refState t).ofLp)⟫_ℝ +
     ⟪u t - M.refInput t, WithLp.toLp 2 (M.inputWeight *ᵥ (u t - M.refInput t).ofLp)⟫_ℝ)

/-- Definitional formula for `MPCProblem.mpcObj`. -/
lemma mpcObj_def [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu]
    (M : MPCProblem nx nu px pu tau)
    (x : Fin tau → EuclideanSpace ℝ nx) (u : Fin tau → EuclideanSpace ℝ nu) :
    M.mpcObj x u = (1 / 2 : ℝ) * ∑ t : Fin tau,
      (⟪x t - M.refState t, WithLp.toLp 2 (M.stateWeight *ᵥ (x t - M.refState t).ofLp)⟫_ℝ +
       ⟪u t - M.refInput t, WithLp.toLp 2 (M.inputWeight *ᵥ (u t - M.refInput t).ofLp)⟫_ℝ) := rfl

/-- Feasibility of trajectory `(x, u)` for `MPCProblem`: affine dynamics, input slew-rate bounds
`‖u_{t+1} - u_t‖_∞ ≤ γ` (`0 ≤ t < τ - 1`), linear inequality constraints, and set memberships in
`stateSet` and `inputSet`. -/
def IsMPCFeasible [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu]
    (M : MPCProblem nx nu px pu tau)
    (x : Fin tau → EuclideanSpace ℝ nx) (u : Fin tau → EuclideanSpace ℝ nu) : Prop :=
  (∀ t : Fin tau,
    x t =
      (if t.1 = 0 then WithLp.toLp 2 (M.stateMat *ᵥ M.initState.ofLp)
       else WithLp.toLp 2 (M.stateMat *ᵥ (x ⟨t.1 - 1, by omega⟩).ofLp)) +
      WithLp.toLp 2 (M.inputMat *ᵥ (u t).ofLp) + M.affineVec t) ∧
  (∀ t : Fin (tau - 1), ∀ j : nu,
    |(u ⟨t.1 + 1, by omega⟩).ofLp j - (u ⟨t.1, by omega⟩).ofLp j| ≤ M.inputRateBound) ∧
  (∀ t : Fin tau, ∀ i : px,
    (M.stateConVec t).ofLp i ≤ ((M.stateConMat t) *ᵥ (x t).ofLp) i) ∧
  (∀ t : Fin tau, ∀ i : pu,
    (M.inputConVec t).ofLp i ≤ ((M.inputConMat t) *ᵥ (u t).ofLp) i) ∧
  (∀ t : Fin tau, x t ∈ M.stateSet) ∧
  (∀ t : Fin tau, u t ∈ M.inputSet)

/-- Definitional characterization of `MPCProblem.IsMPCFeasible`. -/
lemma isMPCFeasible_def [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu]
    (M : MPCProblem nx nu px pu tau)
    (x : Fin tau → EuclideanSpace ℝ nx) (u : Fin tau → EuclideanSpace ℝ nu) :
    M.IsMPCFeasible x u =
      ((∀ t : Fin tau,
        x t =
          (if t.1 = 0 then WithLp.toLp 2 (M.stateMat *ᵥ M.initState.ofLp)
           else WithLp.toLp 2 (M.stateMat *ᵥ (x ⟨t.1 - 1, by omega⟩).ofLp)) +
          WithLp.toLp 2 (M.inputMat *ᵥ (u t).ofLp) + M.affineVec t) ∧
      (∀ t : Fin (tau - 1), ∀ j : nu,
        |(u ⟨t.1 + 1, by omega⟩).ofLp j - (u ⟨t.1, by omega⟩).ofLp j| ≤ M.inputRateBound) ∧
      (∀ t : Fin tau, ∀ i : px,
        (M.stateConVec t).ofLp i ≤ ((M.stateConMat t) *ᵥ (x t).ofLp) i) ∧
      (∀ t : Fin tau, ∀ i : pu,
        (M.inputConVec t).ofLp i ≤ ((M.inputConMat t) *ᵥ (u t).ofLp) i) ∧
      (∀ t : Fin tau, x t ∈ M.stateSet) ∧
      (∀ t : Fin tau, u t ∈ M.inputSet)) := rfl

/-- Global optimality of a feasible trajectory `(x⋆, u⋆)` for `MPCProblem`. -/
def IsMPCOptimal [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu]
    (M : MPCProblem nx nu px pu tau)
    (xStar : Fin tau → EuclideanSpace ℝ nx) (uStar : Fin tau → EuclideanSpace ℝ nu) : Prop :=
  M.IsMPCFeasible xStar uStar ∧
    ∀ x u, M.IsMPCFeasible x u → M.mpcObj xStar uStar ≤ M.mpcObj x u

/-- Condensed block-diagonal Hessian `P = blkdiag(I_τ ⊗ Q, I_τ ⊗ R)`. -/
noncomputable def condensedHessian [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu]
    (M : MPCProblem nx nu px pu tau) :
    Matrix (PrimalIdx nx nu tau) (PrimalIdx nx nu tau) ℝ :=
  Matrix.fromBlocks
    ((1 : Matrix (Fin tau) (Fin tau) ℝ) ⊗ₖ M.stateWeight) 0
    0 ((1 : Matrix (Fin tau) (Fin tau) ℝ) ⊗ₖ M.inputWeight)

/-- Definitional formula for `MPCProblem.condensedHessian`. -/
lemma condensedHessian_def [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu]
    (M : MPCProblem nx nu px pu tau) :
    M.condensedHessian =
      Matrix.fromBlocks
        ((1 : Matrix (Fin tau) (Fin tau) ℝ) ⊗ₖ M.stateWeight) 0
        0 ((1 : Matrix (Fin tau) (Fin tau) ℝ) ⊗ₖ M.inputWeight) := rfl

/-- Reference stacked vector `ẑ = (x̂_1,...,x̂_τ, û_0,...,û_{τ-1})`. -/
noncomputable def refStackedVec [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu]
    (M : MPCProblem nx nu px pu tau) :
    EuclideanSpace ℝ (PrimalIdx nx nu tau) :=
  packPrimal M.refState M.refInput

/-- Definitional formula for `MPCProblem.refStackedVec`. -/
lemma refStackedVec_def [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu]
    (M : MPCProblem nx nu px pu tau) :
    M.refStackedVec = packPrimal M.refState M.refInput := rfl

/-- Linear objective vector `p = -P ẑ` matching the quadratic tracking cost `(1/2) ‖z - ẑ‖_P²`. -/
noncomputable def condensedLinearVec [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu]
    (M : MPCProblem nx nu px pu tau) :
    EuclideanSpace ℝ (PrimalIdx nx nu tau) :=
  -WithLp.toLp 2 (M.condensedHessian *ᵥ M.refStackedVec.ofLp)

/-- Condensed 5-block constraint matrix `H` defined entrywise without requiring decidable equality
on `px` or `pu`. -/
noncomputable def condensedConstraintMatrix [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu]
    (M : MPCProblem nx nu px pu tau) [DecidableEq nx] [DecidableEq nu] :
    Matrix (DualIdx nx nu px pu tau) (PrimalIdx nx nu tau) ℝ :=
  Matrix.of fun row col ↦
    match row with
    | Sum.inl (t, i) =>
        match col with
        | Sum.inl (s, j) =>
            (if t = s ∧ i = j then 1 else 0) -
            (if t.1 = s.1 + 1 then M.stateMat i j else 0)
        | Sum.inr (s, j) => if t = s then -M.inputMat i j else 0
    | Sum.inr (Sum.inl (t, i)) =>
        match col with
        | Sum.inl _ => 0
        | Sum.inr (s, j) =>
            if i = j then
              (if s.1 = t.1 then 1 else 0) - (if s.1 = t.1 + 1 then 1 else 0)
            else 0
    | Sum.inr (Sum.inr (Sum.inl (t, i))) =>
        match col with
        | Sum.inl _ => 0
        | Sum.inr (s, j) =>
            if i = j then
              (if s.1 = t.1 + 1 then 1 else 0) - (if s.1 = t.1 then 1 else 0)
            else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, i)))) =>
        match col with
        | Sum.inl (s, j) => if t = s then M.stateConMat t i j else 0
        | Sum.inr _ => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (t, i)))) =>
        match col with
        | Sum.inl _ => 0
        | Sum.inr (s, j) => if t = s then M.inputConMat t i j else 0

/-- Condensed constraint offset vector `g = [h̄, -γ 1, -γ 1, ā, b̄]`. -/
noncomputable def condensedConstraintVec [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu]
    (M : MPCProblem nx nu px pu tau) :
    EuclideanSpace ℝ (DualIdx nx nu px pu tau) :=
  WithLp.toLp 2 fun row ↦
    match row with
    | Sum.inl (t, i) =>
        if t.1 = 0 then (M.stateMat *ᵥ M.initState.ofLp) i + (M.affineVec t).ofLp i
        else (M.affineVec t).ofLp i
    | Sum.inr (Sum.inl _) => -M.inputRateBound
    | Sum.inr (Sum.inr (Sum.inl _)) => -M.inputRateBound
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, i)))) => (M.stateConVec t).ofLp i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (t, i)))) => (M.inputConVec t).ofLp i

/-- Condensed feasible domain `D = X^τ × U^τ`. -/
def condensedDomain [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu]
    (M : MPCProblem nx nu px pu tau) :
    Set (EuclideanSpace ℝ (PrimalIdx nx nu tau)) :=
  {z | (∀ t : Fin tau, unpackState z t ∈ M.stateSet) ∧
       (∀ t : Fin tau, unpackInput z t ∈ M.inputSet)}

@[simp]
lemma mem_condensedDomain_iff [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu]
    (M : MPCProblem nx nu px pu tau) (z : EuclideanSpace ℝ (PrimalIdx nx nu tau)) :
    z ∈ M.condensedDomain ↔
      (∀ t : Fin tau, unpackState z t ∈ M.stateSet) ∧
      (∀ t : Fin tau, unpackInput z t ∈ M.inputSet) := .rfl

/-- Condensed product cone `K = {0}_{τ n_x} × ℝ_+^{2 n_u (τ - 1) + τ (p_x + p_u)}`. -/
def condensedCone (nx nu px pu : Type*) (tau : ℕ) :
    ProperCone ℝ (EuclideanSpace ℝ (DualIdx nx nu px pu tau)) where
  carrier := {w | (∀ r : Fin tau × nx, w.ofLp (Sum.inl r) = 0) ∧
                  (∀ r, 0 ≤ w.ofLp (Sum.inr r))}
  add_mem' {a b} ha hb :=
    ⟨fun r ↦ by simp [ha.1 r, hb.1 r], fun r ↦ add_nonneg (ha.2 r) (hb.2 r)⟩
  zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ le_rfl⟩
  smul_mem' c {a} ha :=
    ⟨fun r ↦ by simp [ha.1 r], fun r ↦ mul_nonneg c.2 (ha.2 r)⟩
  isClosed' := by
    have heq : {w : EuclideanSpace ℝ (DualIdx nx nu px pu tau) |
        (∀ r : Fin tau × nx, w.ofLp (Sum.inl r) = 0) ∧ (∀ r, 0 ≤ w.ofLp (Sum.inr r))} =
        (⋂ r : Fin tau × nx, (fun w : EuclideanSpace ℝ (DualIdx nx nu px pu tau) ↦
            w.ofLp (Sum.inl r)) ⁻¹' {0}) ∩
        (⋂ r, (fun w : EuclideanSpace ℝ (DualIdx nx nu px pu tau) ↦
            w.ofLp (Sum.inr r)) ⁻¹' Set.Ici 0) := by
      ext w; simp
    rw [heq]
    exact (isClosed_iInter fun r ↦ isClosed_singleton.preimage
        (PiLp.continuous_apply 2 _ (Sum.inl r))).inter
      (isClosed_iInter fun r ↦ isClosed_Ici.preimage
        (PiLp.continuous_apply 2 _ (Sum.inr r)))

@[simp]
lemma mem_condensedCone_iff
    {w : EuclideanSpace ℝ (DualIdx nx nu px pu tau)} :
    w ∈ condensedCone nx nu px pu tau ↔
      (∀ r : Fin tau × nx, w.ofLp (Sum.inl r) = 0) ∧ (∀ r, 0 ≤ w.ofLp (Sum.inr r)) := .rfl

/-- Conic optimization reduction of `MPCProblem` with linear vector `p = -P ẑ` and constant offset
`(1/2) ⟪ẑ, P ẑ⟫`, so `f(z) = (1/2) ⟪z, P z⟫ + ⟪p, z⟫ + (1/2) ⟪ẑ, P ẑ⟫ = (1/2) ‖z - ẑ‖_P²`. -/
noncomputable def toConicProblem [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu]
    (M : MPCProblem nx nu px pu tau) [DecidableEq nx] [DecidableEq nu] :
    ConicProblem (PrimalIdx nx nu tau) (DualIdx nx nu px pu tau) where
  obj := fun z ↦
    (1 / 2 : ℝ) * ⟪z, WithLp.toLp 2 (M.condensedHessian *ᵥ z.ofLp)⟫_ℝ +
      ⟪M.condensedLinearVec, z⟫_ℝ +
      (1 / 2 : ℝ) * ⟪M.refStackedVec,
        WithLp.toLp 2 (M.condensedHessian *ᵥ M.refStackedVec.ofLp)⟫_ℝ
  grad := fun z ↦
    WithLp.toLp 2 (M.condensedHessian *ᵥ z.ofLp) + M.condensedLinearVec
  constraintMatrix := M.condensedConstraintMatrix
  constraintVec := M.condensedConstraintVec
  domain := M.condensedDomain
  cone := condensedCone nx nu px pu tau

private lemma condensedHessian_mulVec_packPrimal
    [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu]
    (M : MPCProblem nx nu px pu tau)
    (x : Fin tau → EuclideanSpace ℝ nx) (u : Fin tau → EuclideanSpace ℝ nu) :
    WithLp.toLp 2 (M.condensedHessian *ᵥ (packPrimal x u).ofLp) =
      packPrimal (fun t ↦ WithLp.toLp 2 (M.stateWeight *ᵥ (x t).ofLp))
                 (fun t ↦ WithLp.toLp 2 (M.inputWeight *ᵥ (u t).ofLp)) := by
  ext idx
  simp only [condensedHessian]
  cases idx with
  | inl p =>
    rcases p with ⟨t, i⟩
    simp only [packPrimal_inl]
    change (Matrix.fromBlocks ((1 : Matrix (Fin tau) (Fin tau) ℝ) ⊗ₖ M.stateWeight) 0 0
      ((1 : Matrix (Fin tau) (Fin tau) ℝ) ⊗ₖ M.inputWeight) *ᵥ
        (packPrimal x u).ofLp) (Sum.inl (t, i)) = _
    simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Sum.elim_inl]
    change (((1 : Matrix (Fin tau) (Fin tau) ℝ) ⊗ₖ M.stateWeight) *ᵥ
      fun s ↦ (x s.1).ofLp s.2) (t, i) = _
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  | inr q =>
    rcases q with ⟨t, j⟩
    simp only [packPrimal_inr]
    change (Matrix.fromBlocks ((1 : Matrix (Fin tau) (Fin tau) ℝ) ⊗ₖ M.stateWeight) 0 0
      ((1 : Matrix (Fin tau) (Fin tau) ℝ) ⊗ₖ M.inputWeight) *ᵥ
        (packPrimal x u).ofLp) (Sum.inr (t, j)) = _
    simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, Sum.elim_inr]
    change (((1 : Matrix (Fin tau) (Fin tau) ℝ) ⊗ₖ M.inputWeight) *ᵥ
      fun s ↦ (u s.1).ofLp s.2) (t, j) = _
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

private lemma inner_packPrimal [Fintype nx] [Fintype nu]
    (x₁ x₂ : Fin tau → EuclideanSpace ℝ nx)
    (u₁ u₂ : Fin tau → EuclideanSpace ℝ nu) :
    ⟪packPrimal x₁ u₁, packPrimal x₂ u₂⟫_ℝ =
      ∑ t : Fin tau, (⟪x₁ t, x₂ t⟫_ℝ + ⟪u₁ t, u₂ t⟫_ℝ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
    Fintype.sum_sum_type, Fintype.sum_prod_type, packPrimal_inl, packPrimal_inr]
  simp only [← Finset.sum_add_distrib]

/-- Symmetry of the condensed Hessian `M.condensedHessian`. -/
lemma condensedHessian_isHermitian
    [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu]
    (M : MPCProblem nx nu px pu tau)
    (hQsymm : M.stateWeight.IsSymm) (hRsymm : M.inputWeight.IsSymm) :
    M.condensedHessian.IsHermitian := by
  refine Matrix.IsHermitian.fromBlocks ?_ (by simp) ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact Matrix.IsSymm.kronecker Matrix.isSymm_one hQsymm
  · rw [Matrix.isHermitian_iff_isSymm]
    exact Matrix.IsSymm.kronecker Matrix.isSymm_one hRsymm

/-- Positive definiteness of `M.condensedHessian` whenever `Q` and `R` are positive definite. -/
lemma condensedHessian_posDef
    [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu]
    (M : MPCProblem nx nu px pu tau)
    (hQpos : M.stateWeight.PosDef) (hRpos : M.inputWeight.PosDef) :
    M.condensedHessian.PosDef :=
  posDef_fromBlocks_diag (Matrix.PosDef.one_kronecker hQpos) (Matrix.PosDef.one_kronecker hRpos)

/-- Exact equality between the condensed conic objective `(M.toConicProblem).obj` and the
MPC tracking cost `M.mpcObj` whenever `Q` and `R` are symmetric. -/
theorem toConicProblem_obj_eq_mpcObj
    [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu] [DecidableEq nx] [DecidableEq nu]
    (M : MPCProblem nx nu px pu tau)
    (hQsymm : M.stateWeight.IsSymm) (hRsymm : M.inputWeight.IsSymm)
    (z : EuclideanSpace ℝ (PrimalIdx nx nu tau)) :
    M.toConicProblem.obj z = M.mpcObj (unpackState z) (unpackInput z) := by
  have hPsymm : M.condensedHessian.IsSymm := (M.condensedHessian_isHermitian hQsymm hRsymm).isSymm
  let zHat := M.refStackedVec
  have hPz_comm : ⟪z, WithLp.toLp 2 (M.condensedHessian *ᵥ zHat.ofLp)⟫_ℝ =
      ⟪zHat, WithLp.toLp 2 (M.condensedHessian *ᵥ z.ofLp)⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
    have hdot := Matrix.dotProduct_mulVec zHat.ofLp M.condensedHessian z.ofLp
    have hdot2 := Matrix.dotProduct_mulVec z.ofLp M.condensedHessian zHat.ofLp
    have htr : M.condensedHessianᵀ = M.condensedHessian := hPsymm.eq
    simp only [dotProduct] at hdot hdot2 ⊢
    calc
      ∑ i, (M.condensedHessian *ᵥ zHat.ofLp) i * z.ofLp i
        = ∑ i, z.ofLp i * (M.condensedHessian *ᵥ zHat.ofLp) i :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = ∑ i, (z.ofLp ᵥ* M.condensedHessian) i * zHat.ofLp i := hdot2
      _ = ∑ i, (M.condensedHessian *ᵥ z.ofLp) i * zHat.ofLp i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Matrix.mulVec_transpose, htr]
  have hdiff : M.toConicProblem.obj z =
      (1 / 2 : ℝ) * ⟪z - zHat, WithLp.toLp 2 (M.condensedHessian *ᵥ (z - zHat).ofLp)⟫_ℝ := by
    have hlin : WithLp.toLp 2 (M.condensedHessian *ᵥ (z - zHat).ofLp) =
        WithLp.toLp 2 (M.condensedHessian *ᵥ z.ofLp) -
          WithLp.toLp 2 (M.condensedHessian *ᵥ zHat.ofLp) := by
      ext i
      simp [WithLp.ofLp_sub, Matrix.mulVec_sub]
    rw [hlin]
    dsimp only [toConicProblem, condensedLinearVec, zHat] at hPz_comm ⊢
    simp only [inner_neg_left, inner_sub_left, inner_sub_right]
    rw [real_inner_comm z (WithLp.toLp 2 (M.condensedHessian *ᵥ M.refStackedVec.ofLp)), hPz_comm]
    ring
  rw [hdiff]
  have hzeq : z - zHat = packPrimal (fun t ↦ unpackState z t - M.refState t)
      (fun t ↦ unpackInput z t - M.refInput t) := by
    ext idx
    cases idx with
    | inl p => rfl
    | inr q => rfl
  rw [hzeq, condensedHessian_mulVec_packPrimal, inner_packPrimal, mpcObj_def]

/-- Exact evaluation of `H z - g` on the 5 dual blocks of `M.toConicProblem`. -/
private lemma condensedApplyMatrix_sub_vec
    [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu] [DecidableEq nx] [DecidableEq nu]
    (M : MPCProblem nx nu px pu tau) (z : EuclideanSpace ℝ (PrimalIdx nx nu tau)) :
    let x := unpackState z
    let u := unpackInput z
    let r := M.toConicProblem.applyMatrix z - M.toConicProblem.constraintVec
    (∀ (t : Fin tau) (i : nx), r.ofLp (Sum.inl (t, i)) =
      (x t).ofLp i -
        ((if t.1 = 0 then (M.stateMat *ᵥ M.initState.ofLp) i
          else (M.stateMat *ᵥ (x ⟨t.1 - 1, by omega⟩).ofLp) i) +
          (M.inputMat *ᵥ (u t).ofLp) i + (M.affineVec t).ofLp i)) ∧
    (∀ (t : Fin (tau - 1)) (j : nu), r.ofLp (Sum.inr (Sum.inl (t, j))) =
      M.inputRateBound - ((u ⟨t.1 + 1, by omega⟩).ofLp j - (u ⟨t.1, by omega⟩).ofLp j)) ∧
    (∀ (t : Fin (tau - 1)) (j : nu), r.ofLp (Sum.inr (Sum.inr (Sum.inl (t, j)))) =
      M.inputRateBound + ((u ⟨t.1 + 1, by omega⟩).ofLp j - (u ⟨t.1, by omega⟩).ofLp j)) ∧
    (∀ (t : Fin tau) (i : px), r.ofLp (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, i))))) =
      (M.stateConMat t *ᵥ (x t).ofLp) i - (M.stateConVec t).ofLp i) ∧
    (∀ (t : Fin tau) (i : pu), r.ofLp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (t, i))))) =
      (M.inputConMat t *ᵥ (u t).ofLp) i - (M.inputConVec t).ofLp i) := by
  intro x u r
  have hz_eq : z = packPrimal x u := (packPrimal_unpack z).symm
  have hr_def : ∀ idx : DualIdx nx nu px pu tau,
      r.ofLp idx = (M.condensedConstraintMatrix *ᵥ z.ofLp) idx -
        M.condensedConstraintVec.ofLp idx := fun _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t i
    rw [hr_def, hz_eq]
    simp only [condensedConstraintMatrix, condensedConstraintVec, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.of_apply, packPrimal_inl, packPrimal_inr]
    have hs1 : ∑ s : Fin tau, ∑ j : nx,
        ((if t = s ∧ i = j then (1 : ℝ) else 0) -
          (if t.1 = s.1 + 1 then M.stateMat i j else 0)) * (x s).ofLp j =
        (x t).ofLp i -
          if t.1 = 0 then 0 else (M.stateMat *ᵥ (x ⟨t.1 - 1, by omega⟩).ofLp) i := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      have ha : ∑ s : Fin tau, ∑ j : nx,
          (if t = s ∧ i = j then (1 : ℝ) else 0) * (x s).ofLp j = (x t).ofLp i := by
        rw [Finset.sum_eq_single t]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro hi; exact (hi (Finset.mem_univ _)).elim
        · intro s _ hs; simp [hs.symm]
        · intro ht; exact (ht (Finset.mem_univ _)).elim
      have hb : ∑ s : Fin tau, ∑ j : nx,
          (if t.1 = s.1 + 1 then M.stateMat i j else 0) * (x s).ofLp j =
          if t.1 = 0 then 0 else (M.stateMat *ᵥ (x ⟨t.1 - 1, by omega⟩).ofLp) i := by
        split_ifs with h0
        · refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : t.1 ≠ s.1 + 1 := by omega
          simp [hne]
        · let tm : Fin tau := ⟨t.1 - 1, by omega⟩
          rw [Finset.sum_eq_single tm]
          · have heq : t.1 = tm.1 + 1 := by dsimp [tm]; omega
            simp only [heq, ↓reduceIte, Matrix.mulVec, dotProduct]
            rfl
          · intro s _ hs
            have hne : t.1 ≠ s.1 + 1 := fun heq ↦ hs (Fin.ext (by dsimp [tm]; omega))
            simp [hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [ha, hb]
    have hs2 : ∑ s : Fin tau, ∑ j : nu,
        (if t = s then -M.inputMat i j else 0) * (u s).ofLp j =
        -(M.inputMat *ᵥ (u t).ofLp) i := by
      rw [Finset.sum_eq_single t]
      · simp [Matrix.mulVec, dotProduct, neg_mul]
      · intro s _ hs; simp [hs.symm]
      · intro ht; exact (ht (Finset.mem_univ _)).elim
    rw [hs1, hs2]
    split_ifs with h0
    · simp only [sub_zero, Matrix.mulVec, dotProduct]
      ring
    · simp only [Matrix.mulVec, dotProduct]
      ring
  · intro t j
    rw [hr_def, hz_eq]
    simp only [condensedConstraintMatrix, condensedConstraintVec, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.of_apply, packPrimal_inr,
      zero_mul, Finset.sum_const_zero, zero_add]
    have hs : ∑ s : Fin tau, ∑ k : nu,
        (if j = k then (if s.1 = t.1 then (1 : ℝ) else 0) -
          (if s.1 = t.1 + 1 then 1 else 0) else 0) * (u s).ofLp k =
        (u ⟨t.1, by omega⟩).ofLp j - (u ⟨t.1 + 1, by omega⟩).ofLp j := by
      have h1 : ∀ s : Fin tau,
          ∑ k : nu, (if j = k then (if s.1 = t.1 then (1 : ℝ) else 0) -
            (if s.1 = t.1 + 1 then 1 else 0) else 0) * (u s).ofLp k =
          ((if s.1 = t.1 then (1 : ℝ) else 0) - (if s.1 = t.1 + 1 then 1 else 0)) *
            (u s).ofLp j := by
        intro s
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro hj; exact (hj (Finset.mem_univ _)).elim
      simp only [h1, sub_mul, Finset.sum_sub_distrib]
      have ha : ∑ s : Fin tau, (if s.1 = t.1 then (1 : ℝ) else 0) * (u s).ofLp j =
          (u ⟨t.1, by omega⟩).ofLp j := by
        rw [Finset.sum_eq_single (⟨t.1, by omega⟩ : Fin tau)]
        · simp
        · intro s _ hs; have hne : s.1 ≠ t.1 := fun h ↦ hs (Fin.ext h); simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hb : ∑ s : Fin tau, (if s.1 = t.1 + 1 then (1 : ℝ) else 0) * (u s).ofLp j =
          (u ⟨t.1 + 1, by omega⟩).ofLp j := by
        rw [Finset.sum_eq_single (⟨t.1 + 1, by omega⟩ : Fin tau)]
        · simp
        · intro s _ hs; have hne : s.1 ≠ t.1 + 1 := fun h ↦ hs (Fin.ext h); simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [ha, hb]
    rw [hs]
    simp only [sub_neg_eq_add]
    ring
  · intro t j
    rw [hr_def, hz_eq]
    simp only [condensedConstraintMatrix, condensedConstraintVec, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.of_apply, packPrimal_inr,
      zero_mul, Finset.sum_const_zero, zero_add]
    have hs : ∑ s : Fin tau, ∑ k : nu,
        (if j = k then (if s.1 = t.1 + 1 then (1 : ℝ) else 0) -
          (if s.1 = t.1 then 1 else 0) else 0) * (u s).ofLp k =
        (u ⟨t.1 + 1, by omega⟩).ofLp j - (u ⟨t.1, by omega⟩).ofLp j := by
      have h1 : ∀ s : Fin tau,
          ∑ k : nu, (if j = k then (if s.1 = t.1 + 1 then (1 : ℝ) else 0) -
            (if s.1 = t.1 then 1 else 0) else 0) * (u s).ofLp k =
          ((if s.1 = t.1 + 1 then (1 : ℝ) else 0) - (if s.1 = t.1 then 1 else 0)) *
            (u s).ofLp j := by
        intro s
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro hj; exact (hj (Finset.mem_univ _)).elim
      simp only [h1, sub_mul, Finset.sum_sub_distrib]
      have ha : ∑ s : Fin tau, (if s.1 = t.1 + 1 then (1 : ℝ) else 0) * (u s).ofLp j =
          (u ⟨t.1 + 1, by omega⟩).ofLp j := by
        rw [Finset.sum_eq_single (⟨t.1 + 1, by omega⟩ : Fin tau)]
        · simp
        · intro s _ hs; have hne : s.1 ≠ t.1 + 1 := fun h ↦ hs (Fin.ext h); simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hb : ∑ s : Fin tau, (if s.1 = t.1 then (1 : ℝ) else 0) * (u s).ofLp j =
          (u ⟨t.1, by omega⟩).ofLp j := by
        rw [Finset.sum_eq_single (⟨t.1, by omega⟩ : Fin tau)]
        · simp
        · intro s _ hs; have hne : s.1 ≠ t.1 := fun h ↦ hs (Fin.ext h); simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [ha, hb]
    rw [hs]
    simp only [sub_neg_eq_add]
    ring
  · intro t i
    rw [hr_def, hz_eq]
    simp only [condensedConstraintMatrix, condensedConstraintVec, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.of_apply, packPrimal_inl,
      zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single t]
    · simp only [↓reduceIte]
    · intro s _ hs; simp [hs.symm]
    · intro ht; exact (ht (Finset.mem_univ _)).elim
  · intro t i
    rw [hr_def, hz_eq]
    simp only [condensedConstraintMatrix, condensedConstraintVec, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.of_apply, packPrimal_inr,
      zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single t]
    · simp only [↓reduceIte]
    · intro s _ hs; simp [hs.symm]
    · intro ht; exact (ht (Finset.mem_univ _)).elim

/-- Exact feasibility equivalence between `MPCProblem.IsMPCFeasible` and the conic reduction
`M.toConicProblem.IsFeasible`. -/
theorem isFeasible_toConicProblem_iff
    [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu] [DecidableEq nx] [DecidableEq nu]
    (M : MPCProblem nx nu px pu tau) (z : EuclideanSpace ℝ (PrimalIdx nx nu tau)) :
    M.toConicProblem.IsFeasible z ↔ M.IsMPCFeasible (unpackState z) (unpackInput z) := by
  rw [ConicProblem.isFeasible_iff]
  have hmat := condensedApplyMatrix_sub_vec M z
  dsimp only at hmat
  have hmemD : z ∈ M.toConicProblem.domain ↔
      (∀ t : Fin tau, unpackState z t ∈ M.stateSet) ∧
      (∀ t : Fin tau, unpackInput z t ∈ M.inputSet) := Iff.rfl
  have hmemK : M.toConicProblem.applyMatrix z - M.toConicProblem.constraintVec ∈
      M.toConicProblem.cone ↔
      (∀ t : Fin tau, unpackState z t =
        (if t.1 = 0 then WithLp.toLp 2 (M.stateMat *ᵥ M.initState.ofLp)
         else WithLp.toLp 2 (M.stateMat *ᵥ (unpackState z ⟨t.1 - 1, by omega⟩).ofLp)) +
        WithLp.toLp 2 (M.inputMat *ᵥ (unpackInput z t).ofLp) + M.affineVec t) ∧
      (∀ t : Fin (tau - 1), ∀ j : nu,
        |(unpackInput z ⟨t.1 + 1, by omega⟩).ofLp j - (unpackInput z ⟨t.1, by omega⟩).ofLp j| ≤
          M.inputRateBound) ∧
      (∀ t : Fin tau, ∀ i : px,
        (M.stateConVec t).ofLp i ≤ ((M.stateConMat t) *ᵥ (unpackState z t).ofLp) i) ∧
      (∀ t : Fin tau, ∀ i : pu,
        (M.inputConVec t).ofLp i ≤ ((M.inputConMat t) *ᵥ (unpackInput z t).ofLp) i) := by
    change M.toConicProblem.applyMatrix z - M.toConicProblem.constraintVec ∈
      condensedCone nx nu px pu tau ↔ _
    rw [mem_condensedCone_iff]
    constructor
    · rintro ⟨h0, hnn⟩
      refine ⟨fun t ↦ ?_, fun t j ↦ ?_, fun t i ↦ ?_, fun t i ↦ ?_⟩
      · ext i
        have hi := h0 (t, i)
        rw [hmat.1 t i, sub_eq_zero] at hi
        rw [hi]
        split_ifs with ht0 <;> simp
      · have ha := hnn (Sum.inl (t, j))
        have hb := hnn (Sum.inr (Sum.inl (t, j)))
        rw [hmat.2.1 t j] at ha
        rw [hmat.2.2.1 t j] at hb
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hc := hnn (Sum.inr (Sum.inr (Sum.inl (t, i))))
        rw [hmat.2.2.2.1 t i] at hc
        linarith
      · have hd := hnn (Sum.inr (Sum.inr (Sum.inr (t, i))))
        rw [hmat.2.2.2.2 t i] at hd
        linarith
    · rintro ⟨hdyn, hrate, hsc, hic⟩
      refine ⟨fun ⟨t, i⟩ ↦ ?_, fun r ↦ ?_⟩
      · rw [hmat.1 t i]
        have hi := congrArg (fun v : EuclideanSpace ℝ nx ↦ v.ofLp i) (hdyn t)
        by_cases ht0 : t.1 = 0
        · simp only [ht0, ↓reduceIte, WithLp.ofLp_add, Pi.add_apply] at hi ⊢
          linarith
        · simp only [ht0, ↓reduceIte, WithLp.ofLp_add, Pi.add_apply] at hi ⊢
          linarith
      · rcases r with ⟨t, j⟩ | ⟨t, j⟩ | ⟨t, i⟩ | ⟨t, i⟩
        · rw [hmat.2.1 t j]
          linarith [(abs_le.mp (hrate t j)).2]
        · rw [hmat.2.2.1 t j]
          linarith [(abs_le.mp (hrate t j)).1]
        · rw [hmat.2.2.2.1 t i]
          linarith [hsc t i]
        · rw [hmat.2.2.2.2 t i]
          linarith [hic t i]
  rw [hmemD, hmemK]
  dsimp only [IsMPCFeasible]
  tauto

/-- Exact optimality equivalence between `MPCProblem.IsMPCOptimal` and its conic reduction
`M.toConicProblem.IsOptimal` when `Q` and `R` are symmetric. -/
theorem isOptimal_toConicProblem_iff
    [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu] [DecidableEq nx] [DecidableEq nu]
    (M : MPCProblem nx nu px pu tau)
    (hQsymm : M.stateWeight.IsSymm) (hRsymm : M.inputWeight.IsSymm)
    (zStar : EuclideanSpace ℝ (PrimalIdx nx nu tau)) :
    M.toConicProblem.IsOptimal zStar ↔
      M.IsMPCOptimal (unpackState zStar) (unpackInput zStar) := by
  rw [ConicProblem.isOptimal_iff, M.isFeasible_toConicProblem_iff]
  refine ⟨fun ⟨hf, hmin⟩ ↦ ⟨hf, fun x u hxu ↦ ?_⟩, fun ⟨hf, hmin⟩ ↦ ⟨hf, fun z hz ↦ ?_⟩⟩
  · have hzf : M.toConicProblem.IsFeasible (packPrimal x u) := by
      rw [M.isFeasible_toConicProblem_iff, unpackState_packPrimal_eq, unpackInput_packPrimal_eq]
      exact hxu
    have hle := hmin (packPrimal x u) hzf
    rw [M.toConicProblem_obj_eq_mpcObj hQsymm hRsymm,
      M.toConicProblem_obj_eq_mpcObj hQsymm hRsymm,
      unpackState_packPrimal_eq, unpackInput_packPrimal_eq] at hle
    exact hle
  · rw [M.isFeasible_toConicProblem_iff] at hz
    have hle := hmin (unpackState z) (unpackInput z) hz
    rwa [M.toConicProblem_obj_eq_mpcObj hQsymm hRsymm,
      M.toConicProblem_obj_eq_mpcObj hQsymm hRsymm]

/-- Gradient, `μ`-strong convexity, `λ`-smoothness, and domain regularity of `M.toConicProblem`
when `Q.PosDef` and `R.PosDef` (`0 < μ ≤ λ` from minimum and maximum eigenvalues of `P`). -/
theorem regularity_toConicProblem
    [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu] [DecidableEq nx] [DecidableEq nu]
    (M : MPCProblem nx nu px pu tau)
    (hQpos : M.stateWeight.PosDef) (hRpos : M.inputWeight.PosDef)
    (hXclosed : IsClosed M.stateSet) (hXconv : Convex ℝ M.stateSet)
    (hUclosed : IsClosed M.inputSet) (hUconv : Convex ℝ M.inputSet)
    (hne_idx : Nonempty (PrimalIdx nx nu tau)) :
    let hP : M.condensedHessian.PosDef := M.condensedHessian_posDef hQpos hRpos
    let hH : M.condensedHessian.IsHermitian := hP.isHermitian
    let mu : ℝ := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
    let lam : ℝ := Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues
    (∀ z, HasGradientAt M.toConicProblem.obj (M.toConicProblem.grad z) z) ∧
      Continuous M.toConicProblem.grad ∧
      0 < mu ∧ mu ≤ lam ∧
      IsStronglyConvex M.toConicProblem.obj M.toConicProblem.grad mu ∧
      IsSmooth M.toConicProblem.obj M.toConicProblem.grad lam ∧
      IsClosed M.toConicProblem.domain ∧
      Convex ℝ M.toConicProblem.domain := by
  intro hP hH mu lam
  have hPsymm : M.condensedHessian.IsSymm := hH.isSymm
  have hcomm_fn : ∀ u v : EuclideanSpace ℝ (PrimalIdx nx nu tau),
      ⟪u, WithLp.toLp 2 (M.condensedHessian *ᵥ v.ofLp)⟫_ℝ =
        ⟪v, WithLp.toLp 2 (M.condensedHessian *ᵥ u.ofLp)⟫_ℝ := by
    intro u v
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
    have hdot := Matrix.dotProduct_mulVec u.ofLp M.condensedHessian v.ofLp
    have htr : M.condensedHessianᵀ = M.condensedHessian := hPsymm.eq
    simp only [dotProduct] at hdot ⊢
    calc
      ∑ i, (M.condensedHessian *ᵥ v.ofLp) i * u.ofLp i
        = ∑ i, u.ofLp i * (M.condensedHessian *ᵥ v.ofLp) i :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = ∑ i, (u.ofLp ᵥ* M.condensedHessian) i * v.ofLp i := hdot
      _ = ∑ i, (M.condensedHessian *ᵥ u.ofLp) i * v.ofLp i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Matrix.mulVec_transpose, htr]
  have hgrad : ∀ z, HasGradientAt M.toConicProblem.obj (M.toConicProblem.grad z) z := by
    intro z
    rw [PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL,
      hasFDerivAt_iff_tendsto]
    have hdiff_id : ∀ y : EuclideanSpace ℝ (PrimalIdx nx nu tau),
        M.toConicProblem.obj y - M.toConicProblem.obj z -
            (innerSL ℝ (M.toConicProblem.grad z)) (y - z) =
          (1 / 2 : ℝ) *
            ⟪y - z, WithLp.toLp 2 (M.condensedHessian *ᵥ (y - z).ofLp)⟫_ℝ := by
      intro y
      have hcomm := hcomm_fn y z
      have hPsub : WithLp.toLp 2 (M.condensedHessian *ᵥ (y - z).ofLp) =
          WithLp.toLp 2 (M.condensedHessian *ᵥ y.ofLp) -
            WithLp.toLp 2 (M.condensedHessian *ᵥ z.ofLp) := by
        ext i; simp [WithLp.ofLp_sub, Matrix.mulVec_sub]
      dsimp only [toConicProblem]
      simp only [hPsub, innerSL_apply_apply, inner_add_left, inner_sub_left, inner_sub_right]
      rw [real_inner_comm z (WithLp.toLp 2 (M.condensedHessian *ᵥ z.ofLp)),
        real_inner_comm y (WithLp.toLp 2 (M.condensedHessian *ᵥ z.ofLp)),
        hcomm]
      ring
    have hhi : ∀ i, hH.eigenvalues i ≤ lam := fun i ↦
      Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)
    have hlo : ∀ i, mu ≤ hH.eigenvalues i := fun i ↦
      Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)
    have hmu_pos_loc : 0 < mu := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
      change mu = hH.eigenvalues i₀ at hi₀
      rw [hi₀]
      exact eigenvalues_pos_of_posDef hP i₀
    have hquad_nn : ∀ u : EuclideanSpace ℝ (PrimalIdx nx nu tau),
        0 ≤ ⟪u, WithLp.toLp 2 (M.condensedHessian *ᵥ u.ofLp)⟫_ℝ := fun u ↦ by
      have hrb := rayleigh_bounds_of_eigenvalues hH hlo hhi u
      exact (mul_nonneg hmu_pos_loc.le (sq_nonneg _)).trans hrb.1
    have hbd : ∀ y : EuclideanSpace ℝ (PrimalIdx nx nu tau),
        ‖y - z‖⁻¹ * ‖M.toConicProblem.obj y - M.toConicProblem.obj z -
            (innerSL ℝ (M.toConicProblem.grad z)) (y - z)‖ ≤
          (lam / 2) * ‖y - z‖ := by
      intro y
      rw [hdiff_id y, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hquad_nn _))]
      rcases eq_or_ne y z with rfl | hne
      · simp
      · have hpos : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hupper := (rayleigh_bounds_of_eigenvalues hH hlo hhi (y - z)).2
        rw [inv_mul_le_iff₀ hpos]
        nlinarith [sq_nonneg ‖y - z‖]
    have htend : Filter.Tendsto (fun y : EuclideanSpace ℝ (PrimalIdx nx nu tau) ↦
        (lam / 2) * ‖y - z‖) (nhds z) (nhds 0) := by
      have h0 : (lam / 2 : ℝ) * ‖z - z‖ = 0 := by simp
      rw [← h0]
      exact tendsto_const_nhds.mul
        ((continuous_id.sub (continuous_const :
          Continuous fun _ : EuclideanSpace ℝ (PrimalIdx nx nu tau) ↦ z)).norm.tendsto z)
    refine squeeze_zero_norm' ?_ htend
    filter_upwards with y
    rw [Real.norm_of_nonneg (by positivity)]
    exact hbd y
  have hcont : Continuous M.toConicProblem.grad := by
    let T : EuclideanSpace ℝ (PrimalIdx nx nu tau) →ₗ[ℝ]
        EuclideanSpace ℝ (PrimalIdx nx nu tau) :=
      { toFun := fun z ↦ WithLp.toLp 2 (M.condensedHessian *ᵥ z.ofLp)
        map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul] }
    change Continuous fun z ↦ T z + M.condensedLinearVec
    exact T.continuous_of_finiteDimensional.add continuous_const
  have hmu_pos : 0 < mu := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
    change mu = hH.eigenvalues i₀ at hi₀
    rw [hi₀]
    exact eigenvalues_pos_of_posDef hP i₀
  have hmu_le_lam : mu ≤ lam := by
    obtain ⟨i₀⟩ := hne_idx
    exact (Finset.inf'_le hH.eigenvalues (Finset.mem_univ i₀)).trans
      (Finset.le_sup' hH.eigenvalues (Finset.mem_univ i₀))
  have hbreg : ∀ z z' : EuclideanSpace ℝ (PrimalIdx nx nu tau),
      bregman M.toConicProblem.obj M.toConicProblem.grad z z' =
        (1 / 2 : ℝ) * ⟪z - z', WithLp.toLp 2 (M.condensedHessian *ᵥ (z - z').ofLp)⟫_ℝ := by
    intro z z'
    have hcomm := hcomm_fn z z'
    have hPsub : WithLp.toLp 2 (M.condensedHessian *ᵥ (z - z').ofLp) =
        WithLp.toLp 2 (M.condensedHessian *ᵥ z.ofLp) -
          WithLp.toLp 2 (M.condensedHessian *ᵥ z'.ofLp) := by
      ext i; simp [WithLp.ofLp_sub, Matrix.mulVec_sub]
    rw [bregman_def]
    dsimp only [toConicProblem]
    simp only [hPsub, inner_add_left, inner_sub_left, inner_sub_right]
    rw [real_inner_comm z' (WithLp.toLp 2 (M.condensedHessian *ᵥ z'.ofLp)),
      real_inner_comm z (WithLp.toLp 2 (M.condensedHessian *ᵥ z'.ofLp)),
      hcomm]
    ring
  have hlo_b : ∀ i, mu ≤ hH.eigenvalues i := fun i ↦
    Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)
  have hhi_b : ∀ i, hH.eigenvalues i ≤ lam := fun i ↦
    Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)
  have hsc : IsStronglyConvex M.toConicProblem.obj M.toConicProblem.grad mu := by
    refine ⟨hmu_pos.le, fun z z' ↦ ?_⟩
    rw [hbreg]
    have hrb := rayleigh_bounds_of_eigenvalues hH hlo_b hhi_b (z - z')
    linarith
  have hsm : IsSmooth M.toConicProblem.obj M.toConicProblem.grad lam := by
    refine ⟨hmu_pos.le.trans hmu_le_lam, fun z z' ↦ ?_⟩
    rw [hbreg]
    have hrb := rayleigh_bounds_of_eigenvalues hH hlo_b hhi_b (z - z')
    linarith
  have hDclosed : IsClosed M.toConicProblem.domain := by
    change IsClosed M.condensedDomain
    have heq : M.condensedDomain =
        (⋂ t : Fin tau, (fun z : EuclideanSpace ℝ (PrimalIdx nx nu tau) ↦ unpackState z t) ⁻¹'
          M.stateSet) ∩
        (⋂ t : Fin tau, (fun z : EuclideanSpace ℝ (PrimalIdx nx nu tau) ↦ unpackInput z t) ⁻¹'
          M.inputSet) := by
      ext z; simp [condensedDomain]
    rw [heq]
    have hc1 : ∀ t : Fin tau, Continuous fun z : EuclideanSpace ℝ (PrimalIdx nx nu tau) ↦
        unpackState z t := fun t ↦ by
      have hc_fun : Continuous (fun z : EuclideanSpace ℝ (PrimalIdx nx nu tau) ↦
          fun i : nx ↦ z.ofLp (Sum.inl (t, i))) :=
        continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Sum.inl (t, i))
      exact (PiLp.continuous_toLp (p := 2) (β := fun _ : nx ↦ ℝ)).comp hc_fun
    have hc2 : ∀ t : Fin tau, Continuous fun z : EuclideanSpace ℝ (PrimalIdx nx nu tau) ↦
        unpackInput z t := fun t ↦ by
      have hc_fun : Continuous (fun z : EuclideanSpace ℝ (PrimalIdx nx nu tau) ↦
          fun i : nu ↦ z.ofLp (Sum.inr (t, i))) :=
        continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Sum.inr (t, i))
      exact (PiLp.continuous_toLp (p := 2) (β := fun _ : nu ↦ ℝ)).comp hc_fun
    exact (isClosed_iInter fun t ↦ hXclosed.preimage (hc1 t)).inter
      (isClosed_iInter fun t ↦ hUclosed.preimage (hc2 t))
  have hDconv : Convex ℝ M.toConicProblem.domain := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    have hst : ∀ t : Fin tau, unpackState (a • z₁ + b • z₂) t =
        a • unpackState z₁ t + b • unpackState z₂ t := fun t ↦ by ext i; rfl
    have hin : ∀ t : Fin tau, unpackInput (a • z₁ + b • z₂) t =
        a • unpackInput z₁ t + b • unpackInput z₂ t := fun t ↦ by ext i; rfl
    exact ⟨fun t ↦ by rw [hst t]; exact hXconv (hz₁.1 t) (hz₂.1 t) ha hb hab,
      fun t ↦ by rw [hin t]; exact hUconv (hz₁.2 t) (hz₂.2 t) ha hb hab⟩
  exact ⟨hgrad, hcont, hmu_pos, hmu_le_lam, hsc, hsm, hDclosed, hDconv⟩

/-- Standing assumptions `ConicProblem.Assumptions` for `M.toConicProblem` given any saddle
point `(z⋆, w⋆)` (in addition to `Q, R ≻ 0` and closed convex `X, U`). -/
theorem assumptions_toConicProblem
    [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu] [DecidableEq nx] [DecidableEq nu]
    (M : MPCProblem nx nu px pu tau)
    (hQpos : M.stateWeight.PosDef) (hRpos : M.inputWeight.PosDef)
    (hXclosed : IsClosed M.stateSet) (hXconv : Convex ℝ M.stateSet)
    (hUclosed : IsClosed M.inputSet) (hUconv : Convex ℝ M.inputSet)
    (hne_idx : Nonempty (PrimalIdx nx nu tau))
    {zStar : EuclideanSpace ℝ (PrimalIdx nx nu tau)}
    {wStar : EuclideanSpace ℝ (DualIdx nx nu px pu tau)}
    (hsaddle : M.toConicProblem.IsSaddlePoint zStar wStar) :
    let hH := (M.condensedHessian_posDef hQpos hRpos).isHermitian
    M.toConicProblem.Assumptions
      (Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues)
      (Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues) zStar wStar := by
  have hreg := M.regularity_toConicProblem hQpos hRpos hXclosed hXconv hUclosed hUconv hne_idx
  exact ⟨hreg.1, hreg.2.1, hreg.2.2.1.le, hreg.2.2.2.1, hreg.2.2.2.2.1,
    hreg.2.2.2.2.2.1, hreg.2.2.2.2.2.2.1, hreg.2.2.2.2.2.2.2, hsaddle⟩

/-- Direct PIPG strongly convex `O(1/k^3)` constraint-violation and repaired `O(1/k^2)`
primal-dual gap convergence theorem specialized to the MPC conic reduction `M.toConicProblem`. -/
theorem pipg_stronglyConvex_rate_toConicProblem
    [Fintype nx] [Fintype nu] [Fintype px] [Fintype pu] [DecidableEq nx] [DecidableEq nu]
    (M : MPCProblem nx nu px pu tau)
    (hQpos : M.stateWeight.PosDef) (hRpos : M.inputWeight.PosDef)
    (hXclosed : IsClosed M.stateSet) (hXconv : Convex ℝ M.stateSet)
    (hUclosed : IsClosed M.inputSet) (hUconv : Convex ℝ M.inputSet)
    (hne_idx : Nonempty (PrimalIdx nx nu tau))
    {zStar : EuclideanSpace ℝ (PrimalIdx nx nu tau)}
    {wStar : EuclideanSpace ℝ (DualIdx nx nu px pu tau)}
    (hsaddle : M.toConicProblem.IsSaddlePoint zStar wStar)
    {sigma : ℝ} (hsigma : ‖M.toConicProblem.constraintMatrix‖ ^ 2 < sigma)
    {z1 : EuclideanSpace ℝ (PrimalIdx nx nu tau)} (hz1 : z1 ∈ M.toConicProblem.domain)
    (v1 : EuclideanSpace ℝ (DualIdx nx nu px pu tau))
    {k : ℕ} (hk : 0 < k) :
    let hH := (M.condensedHessian_posDef hQpos hRpos).isHermitian
    let mu : ℝ := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
    let lam : ℝ := Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues
    let alpha : ℕ → ℝ := fun j ↦ 2 / (((j + 2 : ℕ) : ℝ) * mu + 2 * lam)
    let beta : ℕ → ℝ := fun j ↦ ((j + 2 : ℕ) : ℝ) * mu / (2 * sigma)
    let kappa : ℝ := lam / mu
    let traj := M.toConicProblem.pipgIter alpha beta z1 v1
    let zTilde : EuclideanSpace ℝ (PrimalIdx nx nu tau) :=
      (3 / ((k : ℝ) * ((k : ℝ) ^ 2 + 6 * k + 11))) •
        ∑ j ∈ Finset.range k, (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) • (traj j).z
    let zHat : EuclideanSpace ℝ (PrimalIdx nx nu tau) :=
      (2 / ((k : ℝ) * ((k : ℝ) + 1 + 4 * kappa))) •
        ∑ j ∈ Finset.range k, (((j + 1 : ℕ) : ℝ) + 2 * kappa) • (traj (j + 1)).z
    let wHat : EuclideanSpace ℝ (DualIdx nx nu px pu tau) :=
      (2 / ((k : ℝ) * ((k : ℝ) + 1 + 4 * kappa))) •
        ∑ j ∈ Finset.range k, (((j + 1 : ℕ) : ℝ) + 2 * kappa) • (traj (j + 1)).w
    let V1 : EuclideanSpace ℝ (PrimalIdx nx nu tau) →
        EuclideanSpace ℝ (DualIdx nx nu px pu tau) → ℝ :=
      fun z w ↦ ((mu + 2 * lam) / 4) * ‖z1 - z‖ ^ 2 + (sigma / mu) * ‖v1 - w‖ ^ 2
    zTilde ∈ M.toConicProblem.domain ∧ zHat ∈ M.toConicProblem.domain ∧
      wHat ∈ M.toConicProblem.polarCone ∧
      M.toConicProblem.quadDist (M.toConicProblem.applyMatrix zTilde -
          M.toConicProblem.constraintVec) ≤
        12 * lam * sigma * V1 zStar wStar / (mu ^ 2 * k * ((k : ℝ) ^ 2 + 6 * k + 11)) ∧
      ∀ z ∈ M.toConicProblem.domain, ∀ w ∈ M.toConicProblem.polarCone,
        M.toConicProblem.lagrangian zHat w - M.toConicProblem.lagrangian z wHat ≤
          4 * lam * V1 z w / (k * ((k + 1 : ℝ) * mu + 4 * lam)) := by
  have hreg := M.regularity_toConicProblem hQpos hRpos hXclosed hXconv hUclosed hUconv hne_idx
  have hasp :=
    M.assumptions_toConicProblem hQpos hRpos hXclosed hXconv hUclosed hUconv hne_idx hsaddle
  exact M.toConicProblem.pipg_stronglyConvex_rate hasp hreg.2.2.1 hsigma hz1 v1 hk

end MPCProblem

end MPCReduction

/-! ### Cartesian Product Projection Splitting (`experiment/experiment.tex:176–186`) -/

section ProductProjection

private def sumProdEquiv (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] :
    EuclideanSpace ℝ (ι₁ ⊕ ι₂) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ x.ofLp (Sum.inl i)),
    WithLp.toLp 2 (fun j ↦ x.ofLp (Sum.inr j)))
  invFun p := WithLp.toLp 2 (Sum.elim (fun i ↦ p.fst.ofLp i) (fun j ↦ p.snd.ofLp j))
  left_inv x := by
    ext idx
    cases idx <;> rfl
  right_inv p := by
    apply (WithLp.equiv 2 _).injective
    ext <;> rfl
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    ext <;> rfl
  map_smul' c x := by
    apply (WithLp.equiv 2 _).injective
    ext <;> rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp [Fintype.sum_sum_type]

/-- **Product-set projection splitting**:
for nonempty closed convex sets `D₁ ⊆ ℝ^{n₁}` and `D₂ ⊆ ℝ^{n₂}`, the Euclidean projection of
`[x₁; x₂]` onto `D₁ × D₂` equals `[π_{D₁}[x₁]; π_{D₂}[x₂]]`. -/
theorem metricProj_prodSet_sum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {D₁ : Set (EuclideanSpace ℝ ι₁)} {D₂ : Set (EuclideanSpace ℝ ι₂)}
    (h1ne : D₁.Nonempty) (h1cl : IsClosed D₁) (h1cv : Convex ℝ D₁)
    (h2ne : D₂.Nonempty) (h2cl : IsClosed D₂) (h2cv : Convex ℝ D₂)
    (x₁ : EuclideanSpace ℝ ι₁) (x₂ : EuclideanSpace ℝ ι₂) :
    let Dprod : Set (EuclideanSpace ℝ (ι₁ ⊕ ι₂)) :=
      {z | WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i)) ∈ D₁ ∧
           WithLp.toLp 2 (fun j ↦ z.ofLp (Sum.inr j)) ∈ D₂}
    Optimization.metricProj Dprod
        (WithLp.toLp 2 (Sum.elim x₁.ofLp x₂.ofLp)) =
      WithLp.toLp 2 (Sum.elim (Optimization.metricProj D₁ x₁).ofLp
        (Optimization.metricProj D₂ x₂).ofLp) := by
  intro Dprod
  symm
  have hne : Dprod.Nonempty := by
    obtain ⟨y₁, hy₁⟩ := h1ne
    obtain ⟨y₂, hy₂⟩ := h2ne
    exact ⟨WithLp.toLp 2 (Sum.elim y₁.ofLp y₂.ofLp), by simpa [Dprod] using ⟨hy₁, hy₂⟩⟩
  have hcl : IsClosed Dprod := by
    let p1 : EuclideanSpace ℝ (ι₁ ⊕ ι₂) →L[ℝ] EuclideanSpace ℝ ι₁ :=
      (WithLp.fstL 2 ℝ (EuclideanSpace ℝ ι₁) (EuclideanSpace ℝ ι₂)).comp
        (sumProdEquiv ι₁ ι₂).toContinuousLinearEquiv.toContinuousLinearMap
    let p2 : EuclideanSpace ℝ (ι₁ ⊕ ι₂) →L[ℝ] EuclideanSpace ℝ ι₂ :=
      (WithLp.sndL 2 ℝ (EuclideanSpace ℝ ι₁) (EuclideanSpace ℝ ι₂)).comp
        (sumProdEquiv ι₁ ι₂).toContinuousLinearEquiv.toContinuousLinearMap
    change IsClosed ((p1 ⁻¹' D₁) ∩ (p2 ⁻¹' D₂))
    exact (h1cl.preimage p1.continuous).inter (h2cl.preimage p2.continuous)
  have hcv : Convex ℝ Dprod := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    have hfst : WithLp.toLp 2 (fun i ↦ (a • y₁ + b • y₂).ofLp (Sum.inl i)) =
        a • WithLp.toLp 2 (fun i ↦ y₁.ofLp (Sum.inl i)) +
          b • WithLp.toLp 2 (fun i ↦ y₂.ofLp (Sum.inl i)) := by ext i; rfl
    have hsnd : WithLp.toLp 2 (fun j ↦ (a • y₁ + b • y₂).ofLp (Sum.inr j)) =
        a • WithLp.toLp 2 (fun j ↦ y₁.ofLp (Sum.inr j)) +
          b • WithLp.toLp 2 (fun j ↦ y₂.ofLp (Sum.inr j)) := by ext j; rfl
    exact ⟨hfst ▸ h1cv hy₁.1 hy₂.1 ha hb hab, hsnd ▸ h2cv hy₁.2 hy₂.2 ha hb hab⟩
  rw [Optimization.eq_metricProj_iff hne hcl hcv]
  refine ⟨⟨?_, ?_⟩, fun y hy ↦ ?_⟩
  · simpa [Dprod] using Optimization.metricProj_mem h1ne h1cl h1cv x₁
  · simpa [Dprod] using Optimization.metricProj_mem h2ne h2cl h2cv x₂
  · rw [PiLp.inner_apply, Fintype.sum_sum_type]
    have h1 := Optimization.inner_sub_metricProj_le_zero h1ne h1cl h1cv x₁ hy.1
    have h2 := Optimization.inner_sub_metricProj_le_zero h2ne h2cl h2cv x₂ hy.2
    rw [PiLp.inner_apply] at h1 h2
    have hs1 : ∑ i : ι₁, ⟪(WithLp.toLp 2 (Sum.elim x₁.ofLp x₂.ofLp) -
        WithLp.toLp 2 (Sum.elim (Optimization.metricProj D₁ x₁).ofLp
          (Optimization.metricProj D₂ x₂).ofLp)).ofLp (Sum.inl i),
        (y - WithLp.toLp 2 (Sum.elim (Optimization.metricProj D₁ x₁).ofLp
          (Optimization.metricProj D₂ x₂).ofLp)).ofLp (Sum.inl i)⟫_ℝ =
        ∑ i : ι₁, ⟪(x₁ - Optimization.metricProj D₁ x₁).ofLp i,
          (WithLp.toLp 2 (fun i' ↦ y.ofLp (Sum.inl i')) -
            Optimization.metricProj D₁ x₁).ofLp i⟫_ℝ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rfl
    have hs2 : ∑ j : ι₂, ⟪(WithLp.toLp 2 (Sum.elim x₁.ofLp x₂.ofLp) -
        WithLp.toLp 2 (Sum.elim (Optimization.metricProj D₁ x₁).ofLp
          (Optimization.metricProj D₂ x₂).ofLp)).ofLp (Sum.inr j),
        (y - WithLp.toLp 2 (Sum.elim (Optimization.metricProj D₁ x₁).ofLp
          (Optimization.metricProj D₂ x₂).ofLp)).ofLp (Sum.inr j)⟫_ℝ =
        ∑ j : ι₂, ⟪(x₂ - Optimization.metricProj D₂ x₂).ofLp j,
          (WithLp.toLp 2 (fun j' ↦ y.ofLp (Sum.inr j')) -
            Optimization.metricProj D₂ x₂).ofLp j⟫_ℝ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rfl
    rw [hs1, hs2]
    exact add_nonpos h1 h2

end ProductProjection

end Papers.arxiv_2108_10260
