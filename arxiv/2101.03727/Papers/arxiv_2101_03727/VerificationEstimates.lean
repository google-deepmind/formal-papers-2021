module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuefeng Liu, Mitsuhiro T. Nakao, Shin'ichi
   Oishi, "Computer-assisted proof for the stationary solution existence of the Navier-Stokes
   equation over 3D domains", arXiv:2101.03727v2, https://arxiv.org/abs/2101.03727v2, DOI:
   https://doi.org/10.1016/j.cnsns.2021.106223. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03727.NakaoInverseBound
public import Papers.arxiv_2101_03727.NewtonKantorovich
public import Papers.arxiv_2101_03727.PlumAndGiraultRaviart
public import Papers.arxiv_2101_03727.StokesPragerSynge

import Papers.arxiv_2101_03727.EigenvalueAndSubspaceNorm

/-!
# Quantitative Verification Estimates, Saddle-Point Formulation, and End-to-End Existence Theorem

Formalization in Lean under standard Lean axioms of Section 3.3 (eqs. 24–25, lines
633–690), Section 4 (Steps 1–4 for $\hat{\mathbf{u}}$,
$K$, $\delta$, and $G$, lines 693–877),
and the end-to-end computer-assisted stationary Navier--Stokes existence and uniqueness theorem of
Xuefeng Liu, Mitsuhiro T. Nakao, and Shin'ichi Oishi, *Computer-assisted proof for the stationary
solution existence of the Navier--Stokes equation over 3D domains* (`arXiv:2101.03727v2`).

## Main declarations

* **Saddle-point formulation & discrete operator-norm equality for `τ`**:
  `Papers.arxiv_2101_03727.scottVogeliusSpace`,
  `Papers.arxiv_2101_03727.mem_scottVogeliusSpace_of_saddle_point`,
  `Papers.arxiv_2101_03727.scottVogelius_tau_eq_opNorm_M`.
* **Step 1 (`\hat{\mathbf{u}} \in \mathbf{V}_h`) & Step 2 (`\nu_1, \nu_2, \nu_3, K`)**:
  `Papers.arxiv_2101_03727.approx_sol_mem_scottVogeliusSpace`,
  `Papers.arxiv_2101_03727.abs_convective_left_le_three_mul`,
  `Papers.arxiv_2101_03727.abs_convective_right_le_sqrt_three_mul`,
  `Papers.arxiv_2101_03727.nsNu3Bound`,
  `Papers.arxiv_2101_03727.nsNu3Bound_def`,
  `Papers.arxiv_2101_03727.nsNu2Bound`,
  `Papers.arxiv_2101_03727.nsNu2Bound_def`,
  `Papers.arxiv_2101_03727.nsNu1Bound`,
  `Papers.arxiv_2101_03727.nsNu1Bound_def`,
  `Papers.arxiv_2101_03727.nsInverseNormBound`,
  `Papers.arxiv_2101_03727.nsInverseNormBound_def`,
  `Papers.arxiv_2101_03727.one_div_le_nsInverseNormBound`,
  `Papers.arxiv_2101_03727.ns_linearized_invertible_and_inverse_norm_le`.
* **Step 3 (`\delta`) & End-to-End Verification Theorem**:
  `Papers.arxiv_2101_03727.nsResidualBound`,
  `Papers.arxiv_2101_03727.nsResidualBound_def`,
  `Papers.arxiv_2101_03727.norm_nsOperator_le_nsResidualBound`,
  `Papers.arxiv_2101_03727.verified_stationary_ns_existence_uniqueness`.

## Source correspondence

* `manuscript.tex` (`arXiv:2101.03727v2`):
  * Section 3.3 (eqs. 24–25, lines 633–690):
    `scottVogeliusSpace`, `mem_scottVogeliusSpace_of_saddle_point`,
    `scottVogelius_tau_eq_opNorm_M`.
  * Section 4.1 (lines 697–709): `approx_sol_mem_scottVogeliusSpace`.
  * Section 4.2 (lines 710–812): `abs_convective_left_le_three_mul`,
    `abs_convective_right_le_sqrt_three_mul`, `nsNu3Bound`, `nsNu2Bound`, `nsNu1Bound`,
    `nsInverseNormBound`, `one_div_le_nsInverseNormBound`,
    `ns_linearized_invertible_and_inverse_norm_le`.
  * Section 4.3 (lines 813–850): `nsResidualBound`,
    `norm_nsOperator_le_nsResidualBound`.
  * Section 5.3 (lines 1028–1034): `verified_stationary_ns_existence_uniqueness`.

## Formalization Notes

To instantiate the sharp repaired Theorem 3 (`nakao_inverse_norm_of_viscosity`) from
`NakaoInverseBound.lean`, Section 4.2 (`manuscript.tex`, lines 766, 790, 802) is repaired from
dual $V^\ast$-norm estimates to $(L^2(\Omega))^3$-pivot norm bounds with explicit $1/\varepsilon$
viscosity scaling:
1. `nsNu2Bound` is $3 C_P \|\nabla \hat{\mathbf{u}}\|_\infty + \sqrt{3} \|\hat{\mathbf{u}}\|_\infty$
   (instead of
   $3 C_P^2 \|\nabla \hat{\mathbf{u}}\|_\infty + \sqrt{3} C_P \|\hat{\mathbf{u}}\|_\infty$).
2. `nsNu3Bound` is $3 C_h \|\nabla \hat{\mathbf{u}}\|_\infty + \sqrt{3} \|\hat{\mathbf{u}}\|_\infty$
   (instead of
   $(3 C_P \|\nabla \hat{\mathbf{u}}\|_\infty + \sqrt{3} \|\hat{\mathbf{u}}\|_\infty) C_h$),
   changing the asymptotic convergence rate of $\kappa$ from $O(h^{2r})$ to $O(h^r)$.
3. `nsInverseNormBound` is $\|R\|_2 / \varepsilon$, which always satisfies
   `1 / ε ≤ nsInverseNormBound ε Cp Ch τ Uinf DUinf` (`one_div_le_nsInverseNormBound`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2101_03727

open TauCeti TauCeti.PDE

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- Local `NormedAddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance instVESobolevNormedAddCommGroup
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance

/-- Local `InnerProductSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance instVESobolevInnerProductSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `NormedSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance instVESobolevNormedSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `NormedAddCommGroup` shortcut on `L2Vec3 Ω`. -/
local instance instVEL2Vec3NormedAddCommGroup
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : NormedAddCommGroup (L2Vec3 Ω) := inferInstance

/-- Local `InnerProductSpace` shortcut on `L2Vec3 Ω`. -/
local instance instVEL2Vec3InnerProductSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : InnerProductSpace ℝ (L2Vec3 Ω) := inferInstance

/-- Local `NormedSpace` shortcut on `L2Vec3 Ω`. -/
local instance instVEL2Vec3NormedSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : NormedSpace ℝ (L2Vec3 Ω) := inferInstance

/-! ### Section 1: Scott–Vogelius Saddle-Point Formulation & Discrete Operator-Norm Equality -/

section ScottVogeliusSaddlePoint

variable {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
  [hΩ : Fact (IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))]

/-- Local `NormedAddCommGroup` shortcut on `SolenoidalSpace Ω`. -/
local instance instVESSolenoidalNormedAddCommGroup :
    NormedAddCommGroup (SolenoidalSpace Ω) := Submodule.normedAddCommGroup _

/-- Local `InnerProductSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instVESSolenoidalInnerProductSpace :
    InnerProductSpace ℝ (SolenoidalSpace Ω) := Submodule.innerProductSpace _

/-- Local `NormedSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instVESSolenoidalNormedSpace :
    NormedSpace ℝ (SolenoidalSpace Ω) := InnerProductSpace.toNormedSpace

/-- The Scott–Vogelius discretely divergence-free subspace
`V_h = {v_h ∈ U_{h,0} | (div v_h, q_h) = 0 ∀ q_h ∈ X_h}` (Section 3, line 328). -/
def scottVogeliusSpace (Uh0 : Submodule ℝ (DirichletH10Vec Ω))
    (Xh : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))) :
    Submodule ℝ Uh0 where
  carrier := {vh | ∀ qh ∈ Xh, ⟪dirichletDivCLM vh.1, qh⟫_ℝ = 0}
  zero_mem' qh _ := by simp
  add_mem' {u v} hu hv qh hq := by
    rw [Submodule.coe_add, map_add, inner_add_left, hu qh hq, hv qh hq, add_zero]
  smul_mem' c {u} hu qh hq := by
    rw [SetLike.val_smul, map_smul, real_inner_smul_left, hu qh hq, mul_zero]

@[simp, grind =]
theorem mem_scottVogeliusSpace_iff (Uh0 : Submodule ℝ (DirichletH10Vec Ω))
    (Xh : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))))
    (vh : Uh0) :
    vh ∈ scottVogeliusSpace Uh0 Xh ↔ ∀ qh ∈ Xh, ⟪dirichletDivCLM vh.1, qh⟫_ℝ = 0 := Iff.rfl

/-- **Saddle-point equivalence for the Scott–Vogelius Lagrange-multiplier system (Section 3.3,
lines 651–657)**: if `(u_h, p_h) ∈ U_{h,0} × X_{h,0}` solves the mixed variational problem and
`X_h` decomposes as `X_{h,0}` together with constant pressures orthogonal to `div(U_{h,0})`, then
`u_h ∈ V_h` and `b(u_h, v_h) = (∇w_h, ∇v_h)` for all `v_h ∈ V_h`. -/
theorem mem_scottVogeliusSpace_of_saddle_point
    (Uh0 : Submodule ℝ (DirichletH10Vec Ω))
    (Xh Xh0 : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))))
    (hXh0_le : Xh0 ≤ Xh)
    (hXh_span : ∀ q ∈ Xh, ∃ q₀ ∈ Xh0,
      ∃ c : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))),
      q = q₀ + c ∧ ∀ vh : Uh0, ⟪dirichletDivCLM vh.1, c⟫_ℝ = 0)
    (b : Uh0 →ₗ[ℝ] Uh0 →ₗ[ℝ] ℝ) (wh uh : Uh0) (ph : Xh0)
    (hsaddle : ∀ (vh : Uh0) (qh : Xh0),
      b uh vh + ⟪dirichletDivCLM uh.1, qh.1⟫_ℝ + ⟪dirichletDivCLM vh.1, ph.1⟫_ℝ = ⟪wh, vh⟫_ℝ) :
    uh ∈ scottVogeliusSpace Uh0 Xh ∧
      ∀ vh ∈ scottVogeliusSpace Uh0 Xh, b uh vh = ⟪wh, vh⟫_ℝ := by
  have huh0 : ∀ qh : Xh0, ⟪dirichletDivCLM uh.1, qh.1⟫_ℝ = 0 := fun qh ↦ by
    have h0 := hsaddle 0 qh
    simp only [Submodule.coe_zero, map_zero, zero_add, inner_zero_left, add_zero,
      inner_zero_right] at h0
    exact h0
  have huh : uh ∈ scottVogeliusSpace Uh0 Xh := fun q hq ↦ by
    obtain ⟨q₀, hq₀, c, rfl, hc⟩ := hXh_span q hq
    rw [inner_add_right, huh0 ⟨q₀, hq₀⟩, hc uh, add_zero]
  refine ⟨huh, fun vh hvh ↦ ?_⟩
  have h1 := hsaddle vh 0
  simp only [Submodule.coe_zero, inner_zero_right, add_zero] at h1
  have hph : ⟪dirichletDivCLM vh.1, ph.1⟫_ℝ = 0 := hvh ph.1 (hXh0_le ph.2)
  linarith

/-- **Step 1 Divergence-Free Correction (Section 4.1, lines 704–708)**: if `(uHat, p_h) ∈
U_{h,0} × X_h` solves the mixed Stokes projection of `u_h ∈ U_{h,0}`, then `uHat ∈ V_h`, `uHat` is
the `V_h`-orthogonal projection of `u_h`, and when `div(uHat) ∈ X_h` (Scott–Vogelius condition
`div(U_{h,0}) ≤ X_h`), `div(uHat) = 0` so `uHat.1 ∈ V(Ω)`. -/
theorem approx_sol_mem_scottVogeliusSpace
    (Uh0 : Submodule ℝ (DirichletH10Vec Ω))
    (Xh : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))))
    (uh uHat : Uh0) (ph : Xh)
    (hmix : ∀ (vh : Uh0) (qh : Xh),
      ⟪uHat, vh⟫_ℝ + ⟪dirichletDivCLM uHat.1, qh.1⟫_ℝ + ⟪dirichletDivCLM vh.1, ph.1⟫_ℝ =
        ⟪uh, vh⟫_ℝ) :
    uHat ∈ scottVogeliusSpace Uh0 Xh ∧
      (∀ vh ∈ scottVogeliusSpace Uh0 Xh, ⟪uHat - uh, vh⟫_ℝ = 0) ∧
      (dirichletDivCLM uHat.1 ∈ Xh → uHat.1 ∈ SolenoidalSpace Ω) := by
  have huHat : uHat ∈ scottVogeliusSpace Uh0 Xh := fun qh hqh ↦ by
    have h0 := hmix 0 ⟨qh, hqh⟩
    simp only [Submodule.coe_zero, inner_zero_right, zero_add, map_zero, inner_zero_left,
      add_zero] at h0
    exact h0
  refine ⟨huHat, fun vh hvh ↦ ?_, fun hdiv_mem ↦ ?_⟩
  · have h1 := hmix vh 0
    simp only [Submodule.coe_zero, inner_zero_right, add_zero] at h1
    rw [hvh ph.1 ph.2, add_zero] at h1
    rw [inner_sub_left, h1, sub_self]
  · have hnorm0 : ⟪dirichletDivCLM uHat.1, dirichletDivCLM uHat.1⟫_ℝ = 0 :=
      huHat (dirichletDivCLM uHat.1) hdiv_mem
    have hdiv0 : dirichletDivCLM uHat.1 = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp hnorm0
    rw [dirichletDivCLM_apply] at hdiv0
    exact (mem_solenoidalSpace_iff uHat.1).mpr hdiv0

/-- **Section 3.3 Discrete Operator-Norm Reduction (lines 661–675)**: on a
finite-dimensional conforming space `Uh0` with subspace `Vh ≤ Uh0`, if `M, M* : Uh0 →L[ℝ] Uh0`
both map into `Vh` and satisfy the primal and dual variational problems (eqs. 24–25) with
respect to a bilinear form `b : Uh0 →ₗ[ℝ] Uh0 →ₗ[ℝ] ℝ` on `Vh`, and `M` restricts to the inverse
of `T : Vh →L[ℝ] Vh`, then `range(M*) ≤ Vh` and `‖T⁻¹‖ = ‖M‖`. -/
theorem scottVogelius_tau_eq_opNorm_M
    {Uh0 : Type*} [NormedAddCommGroup Uh0] [InnerProductSpace ℝ Uh0] [FiniteDimensional ℝ Uh0]
    (Vh : Submodule ℝ Uh0) (b : Uh0 →ₗ[ℝ] Uh0 →ₗ[ℝ] ℝ)
    (T : Vh →L[ℝ] Vh) (M Mstar : Uh0 →L[ℝ] Uh0)
    (hM_mem : ∀ wh : Uh0, M wh ∈ Vh)
    (hMstar_mem : ∀ wh : Uh0, Mstar wh ∈ Vh)
    (hM_var : ∀ (wh : Uh0) (vh : Vh), b (M wh) vh.1 = ⟪wh, vh.1⟫_ℝ)
    (hMstar_var : ∀ (wh : Uh0) (vh : Vh), b vh.1 (Mstar wh) = ⟪wh, vh.1⟫_ℝ)
    (hTM : ∀ vh : Vh, T ⟨M vh.1, hM_mem vh.1⟩ = vh)
    (hMT : ∀ vh : Vh, (⟨M (T vh).1, hM_mem (T vh).1⟩ : Vh) = vh) :
    T.IsInvertible ∧
      LinearMap.range (ContinuousLinearMap.adjoint M).toLinearMap ≤ Vh ∧
      ‖T.inverse‖ = ‖M‖ := by
  have hadj_eq : ContinuousLinearMap.adjoint M = Mstar := by
    refine ContinuousLinearMap.ext fun w₂ ↦ ext_inner_left ℝ fun w₁ ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    have h1 := hM_var w₁ ⟨Mstar w₂, hMstar_mem w₂⟩
    have h2 := hMstar_var w₂ ⟨M w₁, hM_mem w₁⟩
    rw [real_inner_comm]
    exact h2.symm.trans h1
  have hrange_adj : LinearMap.range (ContinuousLinearMap.adjoint M).toLinearMap ≤ Vh := by
    rw [hadj_eq]
    rintro _ ⟨w, rfl⟩
    exact hMstar_mem w
  let Minv : Vh →L[ℝ] Vh :=
    { toFun := fun vh ↦ ⟨M vh.1, hM_mem vh.1⟩
      map_add' := fun u v ↦ Subtype.ext (map_add M u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul M c u.1)
      cont := (M.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hTMinv : T.comp Minv = ContinuousLinearMap.id ℝ Vh :=
    ContinuousLinearMap.ext fun vh ↦ hTM vh
  have hMinvT : Minv.comp T = ContinuousLinearMap.id ℝ Vh :=
    ContinuousLinearMap.ext fun vh ↦ hMT vh
  have hTInv : T.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse hTMinv hMinvT
  have hTinv_eq : T.inverse = Minv := ContinuousLinearMap.inverse_eq hTMinv hMinvT
  have hnorm_Minv : ‖Minv‖ = ‖M.comp Vh.subtypeL‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun vh ↦ ?_
      exact (M.comp Vh.subtypeL).le_opNorm vh
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun vh ↦ ?_
      exact Minv.le_opNorm vh
  refine ⟨hTInv, hrange_adj, ?_⟩
  rw [hTinv_eq, hnorm_Minv, subspace_opNorm_eq_of_finiteDimensional hrange_adj]

end ScottVogeliusSaddlePoint

/-! ### Section 2: Step 2 (`ν₁, ν₂, ν₃, K`) and Step 3 (`δ`) Explicit Bounds -/

section QuantitativeBounds

variable {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
  [hΩ : Fact (IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))]

/-- Local `NormedAddCommGroup` shortcut on `SolenoidalSpace Ω`. -/
local instance instVEQBSolenoidalNormedAddCommGroup :
    NormedAddCommGroup (SolenoidalSpace Ω) := Submodule.normedAddCommGroup _

/-- Local `InnerProductSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instVEQBSolenoidalInnerProductSpace :
    InnerProductSpace ℝ (SolenoidalSpace Ω) := Submodule.innerProductSpace _

/-- Local `NormedSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instVEQBSolenoidalNormedSpace :
    NormedSpace ℝ (SolenoidalSpace Ω) := InnerProductSpace.toNormedSpace

private lemma abs_integral_linf_mul_l2_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a f g : α → ℝ} (ha_meas : AEStronglyMeasurable a μ) {M : ℝ} (hM : 0 ≤ M)
    (ha_bdd : ∀ᵐ x ∂μ, |a x| ≤ M) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, a x * f x * g x ∂μ| ≤ M * (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have ha_inf : MemLp a ∞ μ := memLp_top_of_bound ha_meas M ha_bdd
  have haf : MemLp (a * f) 2 μ := ha_inf.mul hf
  have hafg : MemLp ((a * f) * g) 1 μ := haf.mul hg
  have hint : Integrable (fun x ↦ a x * f x * g x) μ := memLp_one_iff_integrable.mp hafg
  have h1 : |∫ x, a x * f x * g x ∂μ| ≤ ∫ x, M * (|f x| * |g x|) ∂μ := by
    calc |∫ x, a x * f x * g x ∂μ|
        ≤ ∫ x, ‖a x * f x * g x‖ ∂μ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ x, M * (|f x| * |g x|) ∂μ := by
          refine integral_mono_ae hint.norm ((hf.norm.integrable_mul hg.norm).const_mul M) ?_
          filter_upwards [ha_bdd] with x hx
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          calc |a x| * |f x| * |g x|
              ≤ M * |f x| * |g x| :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hx (abs_nonneg _)) (abs_nonneg _)
            _ = M * (|f x| * |g x|) := by ring
  have hnorm_eq (φ : α → ℝ) (hφ : MemLp φ 2 μ) :
      (∫ x, |φ x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = (eLpNorm φ 2 μ).toReal := by
    have he := hφ.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)
    rw [he, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
    simp [Real.norm_eq_abs, one_div]
  have h2 : ∫ x, |f x| * |g x| ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by simpa using hf.norm) (by simpa using hg.norm)
    rwa [hnorm_eq f hf, hnorm_eq g hg] at h
  rw [integral_const_mul] at h1
  calc |∫ x, a x * f x * g x ∂μ|
      ≤ M * ∫ x, |f x| * |g x| ∂μ := h1
    _ ≤ M * ((eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal) :=
        mul_le_mul_of_nonneg_left h2 hM
    _ = M * (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by ring

/-- **Convective `L∞`–`H¹`–`L²` bound `|((u · ∇) uHat, v)| ≤ 3 ‖∇uHat‖_∞ ‖u‖_{L²} ‖v‖_{L²}`**
(Section 4.2, line 748). -/
theorem abs_convective_left_le_three_mul (u uHat v : SolenoidalSpace Ω)
    {DUinf : ℝ} (hDU : 0 ≤ DUinf)
    (hgrad_bdd : ∀ i j : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |(w1pPartialDerivL (Ω := Ω) i (uHat.1.toSobolev j : W1p volume Ω 2) :
          EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ DUinf) :
    |convectiveBilinOp u uHat v| ≤
      3 * DUinf * ‖solenoidalToL2CLM u‖ * ‖solenoidalToL2CLM v‖ := by
  set μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  let U : Fin 3 → ℝ := fun i ↦ ‖W1p.value (u.1.toSobolev i : W1p volume Ω 2)‖
  let V : Fin 3 → ℝ := fun j ↦ ‖W1p.value (v.1.toSobolev j : W1p volume Ω 2)‖
  have hterm (i j : Fin 3) :
      |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        W1p.value (u.1.toSobolev i : W1p volume Ω 2) x *
          w1pPartialDerivL (Ω := Ω) i (uHat.1.toSobolev j : W1p volume Ω 2) x *
          W1p.value (v.1.toSobolev j : W1p volume Ω 2) x| ≤
        DUinf * U i * V j := by
    have hcongr : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        W1p.value (u.1.toSobolev i : W1p volume Ω 2) x *
          w1pPartialDerivL (Ω := Ω) i (uHat.1.toSobolev j : W1p volume Ω 2) x *
          W1p.value (v.1.toSobolev j : W1p volume Ω 2) x) =
        ∫ x, (w1pPartialDerivL (Ω := Ω) i (uHat.1.toSobolev j : W1p volume Ω 2) :
          EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (W1p.value (u.1.toSobolev i : W1p volume Ω 2) : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (W1p.value (v.1.toSobolev j : W1p volume Ω 2) : EuclideanSpace ℝ (Fin 3) → ℝ) x ∂μ :=
      integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
    rw [hcongr]
    have h := abs_integral_linf_mul_l2_l2 (Lp.aestronglyMeasurable _) hDU (hgrad_bdd i j)
      (Lp.memLp (W1p.value (u.1.toSobolev i : W1p volume Ω 2)))
      (Lp.memLp (W1p.value (v.1.toSobolev j : W1p volume Ω 2)))
    rw [← Lp.norm_def, ← Lp.norm_def] at h
    exact h
  have hsum : |convectiveBilinOp u uHat v| ≤ DUinf * (∑ i : Fin 3, U i) * (∑ j : Fin 3, V j) := by
    rw [convectiveBilinOp_apply, sobolevConvectiveForm_apply]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j).trans_eq ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  have hU_sum : ∑ i : Fin 3, U i ≤ Real.sqrt 3 * ‖solenoidalToL2CLM u‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 3 ↦ (1 : ℝ)) U
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), solenoidalToL2CLM_apply,
      norm_sobolevH10VecValueL_sq_eq]
    simpa using hcs
  have hV_sum : ∑ j : Fin 3, V j ≤ Real.sqrt 3 * ‖solenoidalToL2CLM v‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 3 ↦ (1 : ℝ)) V
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), solenoidalToL2CLM_apply,
      norm_sobolevH10VecValueL_sq_eq]
    simpa using hcs
  calc |convectiveBilinOp u uHat v|
      ≤ DUinf * (∑ i : Fin 3, U i) * (∑ j : Fin 3, V j) := hsum
    _ ≤ DUinf * (Real.sqrt 3 * ‖solenoidalToL2CLM u‖) * (Real.sqrt 3 * ‖solenoidalToL2CLM v‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hU_sum hDU) hV_sum
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    _ = (Real.sqrt 3 * Real.sqrt 3) * DUinf * ‖solenoidalToL2CLM u‖ * ‖solenoidalToL2CLM v‖ := by
        ring
    _ = 3 * DUinf * ‖solenoidalToL2CLM u‖ * ‖solenoidalToL2CLM v‖ := by
        rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- **Convective `L∞`–`H¹`–`L²` bound `|((uHat · ∇) u, v)| ≤ √3 ‖uHat‖_∞ ‖u‖_{V} ‖v‖_{L²}`**
(Section 4.2, line 753). -/
theorem abs_convective_right_le_sqrt_three_mul (uHat u v : SolenoidalSpace Ω)
    {Uinf : ℝ} (hU : 0 ≤ Uinf)
    (hu_bdd : ∀ i : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |(W1p.value (uHat.1.toSobolev i : W1p volume Ω 2) :
          EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ Uinf) :
    |convectiveBilinOp uHat u v| ≤
      Real.sqrt 3 * Uinf * ‖u‖ * ‖solenoidalToL2CLM v‖ := by
  set μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  let D : Fin 3 → Fin 3 → ℝ := fun i j ↦
    ‖w1pPartialDerivL (Ω := Ω) i (u.1.toSobolev j : W1p volume Ω 2)‖
  let V : Fin 3 → ℝ := fun j ↦ ‖W1p.value (v.1.toSobolev j : W1p volume Ω 2)‖
  have hterm (i j : Fin 3) :
      |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        W1p.value (uHat.1.toSobolev i : W1p volume Ω 2) x *
          w1pPartialDerivL (Ω := Ω) i (u.1.toSobolev j : W1p volume Ω 2) x *
          W1p.value (v.1.toSobolev j : W1p volume Ω 2) x| ≤
        Uinf * (D i j * V j) := by
    have h := abs_integral_linf_mul_l2_l2 (Lp.aestronglyMeasurable _) hU (hu_bdd i)
      (Lp.memLp (w1pPartialDerivL (Ω := Ω) i (u.1.toSobolev j : W1p volume Ω 2)))
      (Lp.memLp (W1p.value (v.1.toSobolev j : W1p volume Ω 2)))
    simpa only [D, V, μ, ← Lp.norm_def, mul_assoc] using h
  have hsum1 : |convectiveBilinOp uHat u v| ≤
      Uinf * ∑ p : Fin 3 × Fin 3, D p.1 p.2 * V p.2 := by
    rw [convectiveBilinOp_apply, sobolevConvectiveForm_apply]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j).trans_eq ?_
    rw [← Finset.univ_product_univ, Finset.sum_product]
    dsimp only
    simp_rw [← Finset.mul_sum]
  have hD_sq : ∑ p : Fin 3 × Fin 3, D p.1 p.2 ^ 2 = ‖u‖ ^ 2 := by
    rw [← Submodule.norm_coe, DirichletH10Vec.norm_eq, PiLp.norm_sq_eq_of_L2]
    simp_rw [PiLp.norm_sq_eq_of_L2, sobolevH10VecGradL_apply]
    rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
  have hV_sq : ∑ p : Fin 3 × Fin 3, V p.2 ^ 2 = 3 * ‖solenoidalToL2CLM v‖ ^ 2 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      solenoidalToL2CLM_apply, norm_sobolevH10VecValueL_sq_eq]
  have hcs : ∑ p : Fin 3 × Fin 3, D p.1 p.2 * V p.2 ≤
      Real.sqrt 3 * ‖u‖ * ‖solenoidalToL2CLM v‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (∑ p : Fin 3 × Fin 3, D p.1 p.2 * V p.2) ^ 2
        ≤ (∑ p : Fin 3 × Fin 3, D p.1 p.2 ^ 2) * ∑ p : Fin 3 × Fin 3, V p.2 ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun p : Fin 3 × Fin 3 ↦ D p.1 p.2) (fun p : Fin 3 × Fin 3 ↦ V p.2)
      _ = ‖u‖ ^ 2 * (3 * ‖solenoidalToL2CLM v‖ ^ 2) := by rw [hD_sq, hV_sq]
      _ = (Real.sqrt 3 * ‖u‖ * ‖solenoidalToL2CLM v‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  calc |convectiveBilinOp uHat u v|
      ≤ Uinf * ∑ p : Fin 3 × Fin 3, D p.1 p.2 * V p.2 := hsum1
    _ ≤ Uinf * (Real.sqrt 3 * ‖u‖ * ‖solenoidalToL2CLM v‖) :=
        mul_le_mul_of_nonneg_left hcs hU
    _ = Real.sqrt 3 * Uinf * ‖u‖ * ‖solenoidalToL2CLM v‖ := by ring

/-- Explicit `L²`-pivot orthogonal-subspace upper bound `ν₃ = 3 C_h ‖∇uHat‖_∞ + √3 ‖uHat‖_∞`
(`‖L_X u_c‖_{L²} ≤ ν₃ ‖u_c‖_V` for `u_c ∈ V_h^⊥`, repaired Section 4.2, line 790). -/
def nsNu3Bound (Ch Uinf DUinf : ℝ) : ℝ :=
  3 * Ch * DUinf + Real.sqrt 3 * Uinf

/-- Unfolding formula for `nsNu3Bound`. -/
theorem nsNu3Bound_def (Ch Uinf DUinf : ℝ) :
    nsNu3Bound Ch Uinf DUinf = 3 * Ch * DUinf + Real.sqrt 3 * Uinf := by
  unfold nsNu3Bound; rfl

/-- Explicit `L²`-pivot upper bound `ν₂ = 3 C_P ‖∇uHat‖_∞ + √3 ‖uHat‖_∞` (repaired Section 4.2,
line 766, without the redundant `C_P` dual-embedding factor). -/
def nsNu2Bound (Cp Uinf DUinf : ℝ) : ℝ :=
  3 * Cp * DUinf + Real.sqrt 3 * Uinf

/-- Unfolding formula for `nsNu2Bound`. -/
theorem nsNu2Bound_def (Cp Uinf DUinf : ℝ) :
    nsNu2Bound Cp Uinf DUinf = 3 * Cp * DUinf + Real.sqrt 3 * Uinf := by
  unfold nsNu2Bound; rfl

/-- Explicit upper bound `ν₁ = (3 C_P ‖∇uHat‖_∞ + √3 ‖uHat‖_∞) C_h / ε` (Section 4.2, line 740). -/
def nsNu1Bound (ε Cp Ch Uinf DUinf : ℝ) : ℝ :=
  (3 * Cp * DUinf + Real.sqrt 3 * Uinf) * Ch / ε

/-- Unfolding formula for `nsNu1Bound`. -/
theorem nsNu1Bound_def (ε Cp Ch Uinf DUinf : ℝ) :
    nsNu1Bound ε Cp Ch Uinf DUinf = (3 * Cp * DUinf + Real.sqrt 3 * Uinf) * Ch / ε := by
  unfold nsNu1Bound; rfl

/-- Explicit inverse-operator norm bound `K = ‖R‖₂ / ε` obtained from Nakao's theorem with
`C_{h,𝒜} = C_h / ε` (Section 2.1 Theorem 3 & Section 4.2, lines 485, 740, 800). -/
def nsInverseNormBound (ε Cp Ch τ Uinf DUinf : ℝ) : ℝ :=
  matrixSpectralNorm2
    (nakaoMatrix τ (nsNu1Bound ε Cp Ch Uinf DUinf) (nsNu2Bound Cp Uinf DUinf)
      (nsNu3Bound Ch Uinf DUinf) (Ch / ε)) / ε

/-- Unfolding formula for `nsInverseNormBound`. -/
theorem nsInverseNormBound_def (ε Cp Ch τ Uinf DUinf : ℝ) :
    nsInverseNormBound ε Cp Ch τ Uinf DUinf =
      matrixSpectralNorm2
        (nakaoMatrix τ (nsNu1Bound ε Cp Ch Uinf DUinf) (nsNu2Bound Cp Uinf DUinf)
          (nsNu3Bound Ch Uinf DUinf) (Ch / ε)) / ε := by
  unfold nsInverseNormBound; rfl

/-- Whenever `0 < ε`, `0 ≤ Cp, Ch, τ, Uinf, DUinf`, and the repaired Nakao contraction constant
satisfies `κ < 1`, the repaired inverse-operator bound satisfies
`1 / ε ≤ nsInverseNormBound ε Cp Ch τ Uinf DUinf`. -/
theorem one_div_le_nsInverseNormBound {ε Cp Ch τ Uinf DUinf : ℝ}
    (hε : 0 < ε) (hCp : 0 ≤ Cp) (hCh : 0 ≤ Ch) (hτ : 0 ≤ τ)
    (hU : 0 ≤ Uinf) (hDU : 0 ≤ DUinf)
    (hκ : nakaoKappa τ (nsNu1Bound ε Cp Ch Uinf DUinf) (nsNu2Bound Cp Uinf DUinf)
      (nsNu3Bound Ch Uinf DUinf) (Ch / ε) < 1) :
    1 / ε ≤ nsInverseNormBound ε Cp Ch τ Uinf DUinf := by
  rw [nsInverseNormBound_def, one_div]
  have hR : 1 ≤ matrixSpectralNorm2 (nakaoMatrix τ (nsNu1Bound ε Cp Ch Uinf DUinf)
      (nsNu2Bound Cp Uinf DUinf) (nsNu3Bound Ch Uinf DUinf) (Ch / ε)) := by
    refine one_le_matrixSpectralNorm2_nakaoMatrix hτ ?_ ?_ ?_ (div_nonneg hCh hε.le) hκ
    · rw [nsNu1Bound_def]; positivity
    · rw [nsNu2Bound_def]; positivity
    · rw [nsNu3Bound_def]; positivity
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hR (inv_nonneg.mpr hε.le)

private def nsLinearizedPivotIntegrand (uHat u : SolenoidalSpace Ω) (j : Fin 3) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun x ↦ -(∑ i : Fin 3,
    (((solenoidalToL2CLM uHat).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
      (((solenoidalGradLI u).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x +
    ((solenoidalToL2CLM u).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
      (((solenoidalGradLI uHat).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x))

private lemma memLp_nsLinearizedPivotIntegrand (uHat u : SolenoidalSpace Ω) {Uinf DUinf : ℝ}
    (hu_bdd : ∀ i : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |((solenoidalToL2CLM uHat).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ Uinf)
    (hgrad_bdd : ∀ i j : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |(((solenoidalGradLI uHat).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ DUinf)
    (j : Fin 3) :
    MemLp (nsLinearizedPivotIntegrand uHat u j) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) := by
  have hterm (i : Fin 3) : MemLp (fun x ↦
      ((solenoidalToL2CLM uHat).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
        (((solenoidalGradLI u).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x +
      ((solenoidalToL2CLM u).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
        (((solenoidalGradLI uHat).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    ((memLp_top_of_bound (Lp.aestronglyMeasurable ((solenoidalToL2CLM uHat).ofLp i))
      Uinf (hu_bdd i)).mul (r := 2) (Lp.memLp (((solenoidalGradLI u).ofLp j).ofLp i))).add
      ((Lp.memLp ((solenoidalToL2CLM u).ofLp i)).mul (r := 2)
        (memLp_top_of_bound
          (Lp.aestronglyMeasurable (((solenoidalGradLI uHat).ofLp j).ofLp i))
          DUinf (hgrad_bdd i j)))
  unfold nsLinearizedPivotIntegrand
  simp_rw [Fin.sum_univ_three]
  exact (((hterm 0).add (hterm 1)).add (hterm 2)).neg

omit hΩ in
private lemma integrable_add_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ :=
  hf.add hg

omit hΩ in
private lemma integral_add_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, (f x + g x) ∂μ) = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) :=
  integral_add hf hg

private lemma norm_nsLinearizedPivotVec_comp_le (uHat u : SolenoidalSpace Ω) (gL2 w : L2Vec3 Ω)
    {Uinf DUinf : ℝ} (hU : 0 ≤ Uinf) (hDU : 0 ≤ DUinf)
    (hu_bdd : ∀ i : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |((solenoidalToL2CLM uHat).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ Uinf)
    (hgrad_bdd : ∀ i j : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |(((solenoidalGradLI uHat).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ DUinf)
    (hgL2_ae : ∀ j : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        (gL2.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x =
          nsLinearizedPivotIntegrand uHat u j x)
    (j : Fin 3) :
    |⟪gL2.ofLp j, w.ofLp j⟫_ℝ| ≤
      ∑ i : Fin 3, (Uinf * ‖((solenoidalGradLI u).ofLp j).ofLp i‖ +
        DUinf * ‖(solenoidalToL2CLM u).ofLp i‖) * ‖w.ofLp j‖ := by
  set μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  rw [MeasureTheory.L2.inner_def]
  have hint1 (i : Fin 3) : Integrable (fun x ↦
      ((solenoidalToL2CLM uHat).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
        (((solenoidalGradLI u).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
        (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x) μ :=
    ((memLp_top_of_bound (Lp.aestronglyMeasurable ((solenoidalToL2CLM uHat).ofLp i))
      Uinf (hu_bdd i)).mul (r := 2)
      (Lp.memLp (((solenoidalGradLI u).ofLp j).ofLp i))).integrable_mul
      (Lp.memLp (w.ofLp j))
  have hint2 (i : Fin 3) : Integrable (fun x ↦
      (((solenoidalGradLI uHat).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
        ((solenoidalToL2CLM u).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
        (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x) μ :=
    ((memLp_top_of_bound
      (Lp.aestronglyMeasurable (((solenoidalGradLI uHat).ofLp j).ofLp i))
      DUinf (hgrad_bdd i j)).mul (r := 2)
      (Lp.memLp ((solenoidalToL2CLM u).ofLp i))).integrable_mul
      (Lp.memLp (w.ofLp j))
  have hcongr_w : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      ⟪(gL2.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x,
        (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ) =
      -(∫ x, ∑ i : Fin 3,
        (((solenoidalToL2CLM uHat).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (((solenoidalGradLI u).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x +
          (((solenoidalGradLI uHat).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            ((solenoidalToL2CLM u).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x) ∂μ) := by
    change (∫ x, ⟪(gL2.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x,
        (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ ∂μ) = _
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hgL2_ae j] with x hx
    change (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x *
        (gL2.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x = _
    rw [hx]
    unfold nsLinearizedPivotIntegrand
    rw [mul_neg, Finset.mul_sum]
    refine congrArg Neg.neg (Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_)
    ring
  have hterm (i : Fin 3) :
      |∫ x, (((solenoidalToL2CLM uHat).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (((solenoidalGradLI u).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x +
        (((solenoidalGradLI uHat).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          ((solenoidalToL2CLM u).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x) ∂μ| ≤
        (Uinf * ‖((solenoidalGradLI u).ofLp j).ofLp i‖ +
          DUinf * ‖(solenoidalToL2CLM u).ofLp i‖) * ‖w.ofLp j‖ := by
    have hsplit : (∫ x, (((solenoidalToL2CLM uHat).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (((solenoidalGradLI u).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x +
        (((solenoidalGradLI uHat).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          ((solenoidalToL2CLM u).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x) ∂μ) =
        (∫ x, ((solenoidalToL2CLM uHat).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (((solenoidalGradLI u).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x ∂μ) +
        (∫ x, (((solenoidalGradLI uHat).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          ((solenoidalToL2CLM u).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x ∂μ) :=
      integral_add (hint1 i) (hint2 i)
    rw [hsplit]
    have b1 := abs_integral_linf_mul_l2_l2
      (Lp.aestronglyMeasurable ((solenoidalToL2CLM uHat).ofLp i)) hU (hu_bdd i)
      (Lp.memLp (((solenoidalGradLI u).ofLp j).ofLp i))
      (Lp.memLp (w.ofLp j))
    have b2 := abs_integral_linf_mul_l2_l2
      (Lp.aestronglyMeasurable (((solenoidalGradLI uHat).ofLp j).ofLp i))
      hDU (hgrad_bdd i j)
      (Lp.memLp ((solenoidalToL2CLM u).ofLp i))
      (Lp.memLp (w.ofLp j))
    rw [← Lp.norm_def, ← Lp.norm_def] at b1 b2
    exact (abs_add_le _ _).trans ((add_le_add b1 b2).trans_eq (by ring))
  rw [hcongr_w, abs_neg]
  simp only [Fin.sum_univ_three]
  have hsum_int : (∫ x,
        ((((solenoidalToL2CLM uHat).ofLp 0 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (((solenoidalGradLI u).ofLp j).ofLp 0 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x +
          (((solenoidalGradLI uHat).ofLp j).ofLp 0 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            ((solenoidalToL2CLM u).ofLp 0 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x) +
         (((solenoidalToL2CLM uHat).ofLp 1 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (((solenoidalGradLI u).ofLp j).ofLp 1 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x +
          (((solenoidalGradLI uHat).ofLp j).ofLp 1 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            ((solenoidalToL2CLM u).ofLp 1 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x) +
         (((solenoidalToL2CLM uHat).ofLp 2 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (((solenoidalGradLI u).ofLp j).ofLp 2 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x +
          (((solenoidalGradLI uHat).ofLp j).ofLp 2 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            ((solenoidalToL2CLM u).ofLp 2 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x)) ∂μ) =
      (∫ x, (((solenoidalToL2CLM uHat).ofLp 0 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (((solenoidalGradLI u).ofLp j).ofLp 0 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x +
        (((solenoidalGradLI uHat).ofLp j).ofLp 0 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          ((solenoidalToL2CLM u).ofLp 0 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x) ∂μ) +
      ((∫ x, (((solenoidalToL2CLM uHat).ofLp 1 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (((solenoidalGradLI u).ofLp j).ofLp 1 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x +
        (((solenoidalGradLI uHat).ofLp j).ofLp 1 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          ((solenoidalToL2CLM u).ofLp 1 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x) ∂μ) +
       (∫ x, (((solenoidalToL2CLM uHat).ofLp 2 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (((solenoidalGradLI u).ofLp j).ofLp 2 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x +
        (((solenoidalGradLI uHat).ofLp j).ofLp 2 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          ((solenoidalToL2CLM u).ofLp 2 : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (w.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x) ∂μ)) := by
    rw [integral_add_fn
        (integrable_add_fn (integrable_add_fn (hint1 0) (hint2 0))
          (integrable_add_fn (hint1 1) (hint2 1)))
        (integrable_add_fn (hint1 2) (hint2 2)),
      integral_add_fn (integrable_add_fn (hint1 0) (hint2 0))
        (integrable_add_fn (hint1 1) (hint2 1)),
      add_assoc]
  rw [hsum_int, add_assoc]
  exact (abs_add_le _ _).trans
    (add_le_add (hterm 0) ((abs_add_le _ _).trans (add_le_add (hterm 1) (hterm 2))))

private lemma sum_solenoidalGrad_norm_sq (u : SolenoidalSpace Ω) :
    ∑ p : Fin 3 × Fin 3, ‖((solenoidalGradLI u).ofLp p.2).ofLp p.1‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [← solenoidalGradLI.norm_map u, PiLp.norm_sq_eq_of_L2]
  simp_rw [PiLp.norm_sq_eq_of_L2]
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]

omit hΩ in
private lemma sum_l2Vec3_comp_norm_sq (w : L2Vec3 Ω) :
    ∑ p : Fin 3 × Fin 3, ‖w.ofLp p.2‖ ^ 2 = 3 * ‖w‖ ^ 2 := by
  rw [← Finset.univ_product_univ, Finset.sum_product]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, PiLp.norm_sq_eq_of_L2]

private lemma norm_nsLinearizedPivotVec_test (uHat u : SolenoidalSpace Ω) (gL2 w : L2Vec3 Ω)
    {Uinf DUinf : ℝ} (hU : 0 ≤ Uinf) (hDU : 0 ≤ DUinf)
    (hu_bdd : ∀ i : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |((solenoidalToL2CLM uHat).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ Uinf)
    (hgrad_bdd : ∀ i j : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |(((solenoidalGradLI uHat).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ DUinf)
    (hgL2_ae : ∀ j : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        (gL2.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x =
          nsLinearizedPivotIntegrand uHat u j x) :
    |⟪gL2, w⟫_ℝ| ≤ (3 * DUinf * ‖solenoidalToL2CLM u‖ + Real.sqrt 3 * Uinf * ‖u‖) * ‖w‖ := by
  rw [PiLp.inner_apply]
  have hsum_j : |∑ j : Fin 3, ⟪gL2.ofLp j, w.ofLp j⟫_ℝ| ≤
      DUinf * (∑ i : Fin 3, ‖(solenoidalToL2CLM u).ofLp i‖) * (∑ j : Fin 3, ‖w.ofLp j‖) +
      Uinf * ∑ p : Fin 3 × Fin 3,
        ‖((solenoidalGradLI u).ofLp p.2).ofLp p.1‖ * ‖w.ofLp p.2‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
      norm_nsLinearizedPivotVec_comp_le uHat u gL2 w hU hDU hu_bdd hgrad_bdd hgL2_ae j).trans_eq ?_)
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_mul]
    rw [add_comm]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hU_sum : ∑ i : Fin 3, ‖(solenoidalToL2CLM u).ofLp i‖ ≤
      Real.sqrt 3 * ‖solenoidalToL2CLM u‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 3 ↦ (1 : ℝ))
      (fun i : Fin 3 ↦ ‖(solenoidalToL2CLM u).ofLp i‖)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), PiLp.norm_sq_eq_of_L2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, one_pow, one_mul, mul_one] at hcs
    exact hcs
  have hw_sum : ∑ j : Fin 3, ‖w.ofLp j‖ ≤ Real.sqrt 3 * ‖w‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 3 ↦ (1 : ℝ))
      (fun j : Fin 3 ↦ ‖w.ofLp j‖)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), PiLp.norm_sq_eq_of_L2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, one_pow, one_mul, mul_one] at hcs
    exact hcs
  have hcs2 : ∑ p : Fin 3 × Fin 3,
      ‖((solenoidalGradLI u).ofLp p.2).ofLp p.1‖ * ‖w.ofLp p.2‖ ≤
      Real.sqrt 3 * ‖u‖ * ‖w‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (∑ p : Fin 3 × Fin 3,
            ‖((solenoidalGradLI u).ofLp p.2).ofLp p.1‖ * ‖w.ofLp p.2‖) ^ 2
        ≤ (∑ p : Fin 3 × Fin 3,
            ‖((solenoidalGradLI u).ofLp p.2).ofLp p.1‖ ^ 2) *
          ∑ p : Fin 3 × Fin 3, ‖w.ofLp p.2‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = ‖u‖ ^ 2 * (3 * ‖w‖ ^ 2) := by
          rw [sum_solenoidalGrad_norm_sq, sum_l2Vec3_comp_norm_sq]
      _ = (Real.sqrt 3 * ‖u‖ * ‖w‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have h1_part : DUinf * (∑ i : Fin 3, ‖(solenoidalToL2CLM u).ofLp i‖) *
      (∑ j : Fin 3, ‖w.ofLp j‖) ≤ 3 * DUinf * ‖solenoidalToL2CLM u‖ * ‖w‖ := by
    calc DUinf * (∑ i : Fin 3, ‖(solenoidalToL2CLM u).ofLp i‖) * (∑ j : Fin 3, ‖w.ofLp j‖)
        ≤ DUinf * (Real.sqrt 3 * ‖solenoidalToL2CLM u‖) * (Real.sqrt 3 * ‖w‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hU_sum hDU) hw_sum
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      _ = (Real.sqrt 3 * Real.sqrt 3) * DUinf * ‖solenoidalToL2CLM u‖ * ‖w‖ := by ring
      _ = 3 * DUinf * ‖solenoidalToL2CLM u‖ * ‖w‖ := by
          rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  calc |∑ j : Fin 3, ⟪gL2.ofLp j, w.ofLp j⟫_ℝ|
      ≤ 3 * DUinf * ‖solenoidalToL2CLM u‖ * ‖w‖ +
          Uinf * (Real.sqrt 3 * ‖u‖ * ‖w‖) :=
        hsum_j.trans (add_le_add h1_part (mul_le_mul_of_nonneg_left hcs2 hU))
    _ = (3 * DUinf * ‖solenoidalToL2CLM u‖ + Real.sqrt 3 * Uinf * ‖u‖) * ‖w‖ := by ring

private lemma norm_nsLinearizedPivotVec_aux (uHat u : SolenoidalSpace Ω) (gL2 : L2Vec3 Ω)
    {Uinf DUinf : ℝ} (hU : 0 ≤ Uinf) (hDU : 0 ≤ DUinf)
    (hu_bdd : ∀ i : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |((solenoidalToL2CLM uHat).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ Uinf)
    (hgrad_bdd : ∀ i j : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |(((solenoidalGradLI uHat).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ DUinf)
    (hgL2_ae : ∀ j : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        (gL2.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x =
          nsLinearizedPivotIntegrand uHat u j x) :
    ‖gL2‖ ≤ 3 * DUinf * ‖solenoidalToL2CLM u‖ + Real.sqrt 3 * Uinf * ‖u‖ := by
  rcases eq_or_lt_of_le (norm_nonneg gL2) with hg0 | hg_pos
  · rw [← hg0]; positivity
  · have hsq := norm_nsLinearizedPivotVec_test uHat u gL2 gL2 hU hDU hu_bdd hgrad_bdd hgL2_ae
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hsq
    exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hsq) hg_pos

private lemma norm_nsLinearizedPivotVec_le (uHat u : SolenoidalSpace Ω) {Uinf DUinf : ℝ}
    (hU : 0 ≤ Uinf) (hDU : 0 ≤ DUinf)
    (hu_bdd : ∀ i : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |((solenoidalToL2CLM uHat).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ Uinf)
    (hgrad_bdd : ∀ i j : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |(((solenoidalGradLI uHat).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ DUinf) :
    ‖WithLp.toLp 2 (fun j : Fin 3 ↦
      (memLp_nsLinearizedPivotIntegrand uHat u hu_bdd hgrad_bdd j).toLp)‖ ≤
      3 * DUinf * ‖solenoidalToL2CLM u‖ + Real.sqrt 3 * Uinf * ‖u‖ :=
  norm_nsLinearizedPivotVec_aux uHat u _ hU hDU hu_bdd hgrad_bdd fun j ↦
    (memLp_nsLinearizedPivotIntegrand uHat u hu_bdd hgrad_bdd j).coeFn_toLp

private lemma innerDualEmbed_nsLinearizedPivotVec_comp (uHat u : SolenoidalSpace Ω)
    (gL2 : L2Vec3 Ω) {Uinf DUinf : ℝ}
    (hu_bdd : ∀ i : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |((solenoidalToL2CLM uHat).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ Uinf)
    (hgrad_bdd : ∀ i j : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |(((solenoidalGradLI uHat).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ DUinf)
    (hgL2_ae : ∀ j : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        (gL2.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x =
          nsLinearizedPivotIntegrand uHat u j x)
    (v : SolenoidalSpace Ω) (j : Fin 3) :
    ⟪gL2.ofLp j, (solenoidalToL2CLM v).ofLp j⟫_ℝ =
      -∑ i : Fin 3,
        ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
            (solenoidalToL2CLM uHat).ofLp i x * ((solenoidalGradLI u).ofLp j).ofLp i x *
              (solenoidalToL2CLM v).ofLp j x) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
            (solenoidalToL2CLM u).ofLp i x * ((solenoidalGradLI uHat).ofLp j).ofLp i x *
              (solenoidalToL2CLM v).ofLp j x)) := by
  rw [MeasureTheory.L2.inner_def]
  have hint_i1 (i : Fin 3) : Integrable (fun x ↦
      (solenoidalToL2CLM uHat).ofLp i x * ((solenoidalGradLI u).ofLp j).ofLp i x *
        (solenoidalToL2CLM v).ofLp j x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    ((memLp_top_of_bound (Lp.aestronglyMeasurable ((solenoidalToL2CLM uHat).ofLp i))
      Uinf (hu_bdd i)).mul (r := 2)
      (Lp.memLp (((solenoidalGradLI u).ofLp j).ofLp i))).integrable_mul
      (Lp.memLp ((solenoidalToL2CLM v).ofLp j))
  have hint_i2 (i : Fin 3) : Integrable (fun x ↦
      (solenoidalToL2CLM u).ofLp i x * ((solenoidalGradLI uHat).ofLp j).ofLp i x *
        (solenoidalToL2CLM v).ofLp j x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    ((Lp.memLp ((solenoidalToL2CLM u).ofLp i)).mul (r := 2)
      (memLp_top_of_bound
        (Lp.aestronglyMeasurable (((solenoidalGradLI uHat).ofLp j).ofLp i))
        DUinf (hgrad_bdd i j))).integrable_mul
      (Lp.memLp ((solenoidalToL2CLM v).ofLp j))
  have hint_i (i : Fin 3) : Integrable (fun x ↦
      ((solenoidalToL2CLM uHat).ofLp i x * ((solenoidalGradLI u).ofLp j).ofLp i x +
        (solenoidalToL2CLM u).ofLp i x * ((solenoidalGradLI uHat).ofLp j).ofLp i x) *
        (solenoidalToL2CLM v).ofLp j x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) := by
    refine ((hint_i1 i).add (hint_i2 i)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, add_mul]
  have hcongr_int : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      ⟪(gL2.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x,
        (solenoidalToL2CLM v).ofLp j x⟫_ℝ) =
      -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))), ∑ i : Fin 3,
        ((solenoidalToL2CLM uHat).ofLp i x * ((solenoidalGradLI u).ofLp j).ofLp i x +
          (solenoidalToL2CLM u).ofLp i x * ((solenoidalGradLI uHat).ofLp j).ofLp i x) *
          (solenoidalToL2CLM v).ofLp j x) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hgL2_ae j] with x hx
    change (solenoidalToL2CLM v).ofLp j x *
        (gL2.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x = _
    rw [hx]
    unfold nsLinearizedPivotIntegrand
    rw [mul_neg, Finset.mul_sum]
    refine congrArg Neg.neg (Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_)
    ring
  rw [hcongr_int]
  congr 1
  simp only [Fin.sum_univ_three]
  rw [integral_add_fn (integrable_add_fn (hint_i 0) (hint_i 1)) (hint_i 2),
    integral_add_fn (hint_i 0) (hint_i 1)]
  have h_each (i : Fin 3) :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        ((solenoidalToL2CLM uHat).ofLp i x * ((solenoidalGradLI u).ofLp j).ofLp i x +
          (solenoidalToL2CLM u).ofLp i x * ((solenoidalGradLI uHat).ofLp j).ofLp i x) *
          (solenoidalToL2CLM v).ofLp j x) =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        (solenoidalToL2CLM uHat).ofLp i x * ((solenoidalGradLI u).ofLp j).ofLp i x *
          (solenoidalToL2CLM v).ofLp j x) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        (solenoidalToL2CLM u).ofLp i x * ((solenoidalGradLI uHat).ofLp j).ofLp i x *
          (solenoidalToL2CLM v).ofLp j x) := by
    rw [← integral_add_fn (hint_i1 i) (hint_i2 i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [add_mul]
  rw [h_each 0, h_each 1, h_each 2]

private lemma innerDualEmbed_nsLinearizedPivotVec_aux (uHat u : SolenoidalSpace Ω) (gL2 : L2Vec3 Ω)
    {Uinf DUinf : ℝ}
    (hu_bdd : ∀ i : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |((solenoidalToL2CLM uHat).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ Uinf)
    (hgrad_bdd : ∀ i j : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |(((solenoidalGradLI uHat).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ DUinf)
    (hgL2_ae : ∀ j : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        (gL2.ofLp j : EuclideanSpace ℝ (Fin 3) → ℝ) x =
          nsLinearizedPivotIntegrand uHat u j x) :
    innerDualEmbed (solenoidalToL2CLM (Ω := Ω)) gL2 = nsNonlinearDerivOp uHat u := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [innerDualEmbed_apply, PiLp.inner_apply, nsNonlinearDerivOp_apply_apply,
    convectiveBilinOp_apply, convectiveBilinOp_apply, sobolevConvectiveForm_apply,
    sobolevConvectiveForm_apply]
  simp only [← sobolevH10VecValueL_apply, ← solenoidalToL2CLM_apply,
    ← sobolevH10VecGradL_apply, ← solenoidalGradLI_apply]
  have hsum_comm : (∑ i : Fin 3, ∑ j : Fin 3,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        (solenoidalToL2CLM uHat).ofLp i x * ((solenoidalGradLI u).ofLp j).ofLp i x *
          (solenoidalToL2CLM v).ofLp j x) +
      (∑ i : Fin 3, ∑ j : Fin 3,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
          (solenoidalToL2CLM u).ofLp i x * ((solenoidalGradLI uHat).ofLp j).ofLp i x *
            (solenoidalToL2CLM v).ofLp j x) =
      ∑ j : Fin 3, ∑ i : Fin 3,
        ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
            (solenoidalToL2CLM uHat).ofLp i x * ((solenoidalGradLI u).ofLp j).ofLp i x *
              (solenoidalToL2CLM v).ofLp j x) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
            (solenoidalToL2CLM u).ofLp i x * ((solenoidalGradLI uHat).ofLp j).ofLp i x *
              (solenoidalToL2CLM v).ofLp j x)) := by
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib).symm).trans Finset.sum_comm
  rw [hsum_comm, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr (M := ℝ) rfl fun j _ ↦
    innerDualEmbed_nsLinearizedPivotVec_comp uHat u gL2 hu_bdd hgrad_bdd hgL2_ae v j

private lemma innerDualEmbed_nsLinearizedPivotVec_eq (uHat u : SolenoidalSpace Ω) {Uinf DUinf : ℝ}
    (hu_bdd : ∀ i : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |((solenoidalToL2CLM uHat).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ Uinf)
    (hgrad_bdd : ∀ i j : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |(((solenoidalGradLI uHat).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ DUinf) :
    innerDualEmbed (solenoidalToL2CLM (Ω := Ω))
      (WithLp.toLp 2 (fun j : Fin 3 ↦
        (memLp_nsLinearizedPivotIntegrand uHat u hu_bdd hgrad_bdd j).toLp)) =
      nsNonlinearDerivOp uHat u :=
  innerDualEmbed_nsLinearizedPivotVec_aux uHat u _ hu_bdd hgrad_bdd fun j ↦
    (memLp_nsLinearizedPivotIntegrand uHat u hu_bdd hgrad_bdd j).coeFn_toLp

private lemma nsLinearizedPivotIntegrand_pointwise_add (uHat u₁ u₂ : SolenoidalSpace Ω)
    (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    nsLinearizedPivotIntegrand uHat u₁ j x + nsLinearizedPivotIntegrand uHat u₂ j x =
      -∑ i : Fin 3,
        (((solenoidalToL2CLM uHat).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            ((((solenoidalGradLI u₁).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x +
              (((solenoidalGradLI u₂).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x) +
          (((solenoidalToL2CLM u₁).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x +
              ((solenoidalToL2CLM u₂).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x) *
            (((solenoidalGradLI uHat).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x) := by
  simp only [nsLinearizedPivotIntegrand, Fin.sum_univ_three]
  ring

private lemma toLp_nsLinearizedPivotIntegrand_add (uHat u₁ u₂ : SolenoidalSpace Ω)
    {Uinf DUinf : ℝ}
    (hu_bdd : ∀ i : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |((solenoidalToL2CLM uHat).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ Uinf)
    (hgrad_bdd : ∀ i j : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |(((solenoidalGradLI uHat).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ DUinf)
    (j : Fin 3) :
    (memLp_nsLinearizedPivotIntegrand uHat (u₁ + u₂) hu_bdd hgrad_bdd j).toLp =
      (memLp_nsLinearizedPivotIntegrand uHat u₁ hu_bdd hgrad_bdd j).toLp +
        (memLp_nsLinearizedPivotIntegrand uHat u₂ hu_bdd hgrad_bdd j).toLp := by
  set h₁ := memLp_nsLinearizedPivotIntegrand uHat u₁ hu_bdd hgrad_bdd j
  set h₂ := memLp_nsLinearizedPivotIntegrand uHat u₂ hu_bdd hgrad_bdd j
  set h₁₂ := memLp_nsLinearizedPivotIntegrand uHat (u₁ + u₂) hu_bdd hgrad_bdd j
  rw [← MemLp.toLp_add h₁ h₂]
  refine h₁₂.toLp_congr (h₁.add h₂) ?_
  have hval_eq (i : Fin 3) :
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        ((solenoidalToL2CLM (u₁ + u₂)).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x =
        ((solenoidalToL2CLM u₁).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x +
          ((solenoidalToL2CLM u₂).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
    have heq : (solenoidalToL2CLM (u₁ + u₂)).ofLp i =
        (solenoidalToL2CLM u₁).ofLp i + (solenoidalToL2CLM u₂).ofLp i := by
      rw [map_add, PiLp.add_apply]
    rw [heq]
    filter_upwards [Lp.coeFn_add ((solenoidalToL2CLM u₁).ofLp i) _] with x hx
    exact hx
  have hder_eq (i : Fin 3) :
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        (((solenoidalGradLI (u₁ + u₂)).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x =
        (((solenoidalGradLI u₁).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x +
          (((solenoidalGradLI u₂).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
    have heq : ((solenoidalGradLI (u₁ + u₂)).ofLp j).ofLp i =
        ((solenoidalGradLI u₁).ofLp j).ofLp i + ((solenoidalGradLI u₂).ofLp j).ofLp i := by
      rw [map_add, PiLp.add_apply, PiLp.add_apply]
    rw [heq]
    filter_upwards [Lp.coeFn_add (((solenoidalGradLI u₁).ofLp j).ofLp i) _] with x hx
    exact hx
  filter_upwards [hval_eq 0, hval_eq 1, hval_eq 2, hder_eq 0, hder_eq 1, hder_eq 2] with
    x h0 h1 h2 g0 g1 g2
  rw [Pi.add_apply, nsLinearizedPivotIntegrand_pointwise_add]
  simp only [nsLinearizedPivotIntegrand, Fin.sum_univ_three, h0, h1, h2, g0, g1, g2]

private lemma toLp_nsLinearizedPivotIntegrand_smul (uHat : SolenoidalSpace Ω) (c : ℝ)
    (u : SolenoidalSpace Ω) {Uinf DUinf : ℝ}
    (hu_bdd : ∀ i : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |((solenoidalToL2CLM uHat).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ Uinf)
    (hgrad_bdd : ∀ i j : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |(((solenoidalGradLI uHat).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ DUinf)
    (j : Fin 3) :
    (memLp_nsLinearizedPivotIntegrand uHat (c • u) hu_bdd hgrad_bdd j).toLp =
      c • (memLp_nsLinearizedPivotIntegrand uHat u hu_bdd hgrad_bdd j).toLp := by
  set h := memLp_nsLinearizedPivotIntegrand uHat u hu_bdd hgrad_bdd j
  set hc := memLp_nsLinearizedPivotIntegrand uHat (c • u) hu_bdd hgrad_bdd j
  rw [← MemLp.toLp_const_smul c h]
  refine hc.toLp_congr (h.const_smul c) ?_
  have hval_eq (i : Fin 3) :
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        ((solenoidalToL2CLM (c • u)).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x =
        c * ((solenoidalToL2CLM u).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
    have heq : (solenoidalToL2CLM (c • u)).ofLp i = c • (solenoidalToL2CLM u).ofLp i := by
      rw [map_smul, PiLp.smul_apply]
    rw [heq]
    filter_upwards [Lp.coeFn_smul c ((solenoidalToL2CLM u).ofLp i)] with x hx
    exact hx
  have hder_eq (i : Fin 3) :
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        (((solenoidalGradLI (c • u)).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x =
        c * (((solenoidalGradLI u).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
    have heq : ((solenoidalGradLI (c • u)).ofLp j).ofLp i =
        c • ((solenoidalGradLI u).ofLp j).ofLp i := by
      rw [map_smul, PiLp.smul_apply, PiLp.smul_apply]
    rw [heq]
    filter_upwards [Lp.coeFn_smul c (((solenoidalGradLI u).ofLp j).ofLp i)] with x hx
    exact hx
  filter_upwards [hval_eq 0, hval_eq 1, hval_eq 2, hder_eq 0, hder_eq 1, hder_eq 2] with
    x h0 h1 h2 g0 g1 g2
  simp only [nsLinearizedPivotIntegrand, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  rw [h0, h1, h2, g0, g1, g2]
  ring

/-- **Section 4.2 Inverse Operator Bound `‖ℱ'[uHat]⁻¹‖_{V* → V} ≤ K`**: combining the `L∞` bounds
on `uHat` and `∇uHat`, the Poincaré constant `C_P`, the Stokes a priori constant `C_h`, and the
discrete Galerkin inverse bound `τ` via `nakao_inverse_norm_of_viscosity`, `ℱ'[uHat]` is
invertible and `‖ℱ'[uHat]⁻¹‖_{V* → V} ≤ nsInverseNormBound ε Cp Ch τ Uinf DUinf`. -/
theorem ns_linearized_invertible_and_inverse_norm_le
    (Vh : Submodule ℝ (SolenoidalSpace Ω)) [Vh.HasOrthogonalProjection]
    (uHat : SolenoidalSpace Ω) {ε Cp Ch τ Uinf DUinf : ℝ}
    (hε : 0 < ε) (hCp : 0 ≤ Cp) (hCh : 0 ≤ Ch) (hτ : 0 ≤ τ) (hU : 0 ≤ Uinf) (hDU : 0 ≤ DUinf)
    (hpoin : ∀ v : SolenoidalSpace Ω, ‖solenoidalToL2CLM v‖ ≤ Cp * ‖v‖)
    (hapriori_grad : ∀ f : L2Vec3 Ω,
      ‖Vhᗮ.orthogonalProjectionOnto
        ((stokesLinearEquiv (Ω := Ω) hε.ne').symm (l2ToSolenoidalDualCLM f))‖ ≤
        (Ch / ε) * ‖f‖)
    (hapriori_orth_l2 : ∀ u_c : Vhᗮ, ‖solenoidalToL2CLM u_c.1‖ ≤ Ch * ‖u_c‖)
    (hu_bdd : ∀ i : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |(W1p.value (uHat.1.toSobolev i : W1p volume Ω 2) :
          EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ Uinf)
    (hgrad_bdd : ∀ i j : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |(w1pPartialDerivL (Ω := Ω) i (uHat.1.toSobolev j : W1p volume Ω 2) :
          EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ DUinf)
    (hTInv : (nakaoGalerkinOp Vh
      ((stokesLinearEquiv (Ω := Ω) hε.ne').symm.toContinuousLinearMap.comp
        (nsNonlinearDerivOp uHat))).IsInvertible)
    (hTNorm : ‖(nakaoGalerkinOp Vh
      ((stokesLinearEquiv (Ω := Ω) hε.ne').symm.toContinuousLinearMap.comp
        (nsNonlinearDerivOp uHat))).inverse‖ ≤ τ)
    (hκ : nakaoKappa τ (nsNu1Bound ε Cp Ch Uinf DUinf) (nsNu2Bound Cp Uinf DUinf)
      (nsNu3Bound Ch Uinf DUinf) (Ch / ε) < 1) :
    (nsLinearizedOp ε uHat).IsInvertible ∧
      ‖(nsLinearizedOp ε uHat).inverse‖ ≤ nsInverseNormBound ε Cp Ch τ Uinf DUinf := by
  have hu_bdd' : ∀ i : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |((solenoidalToL2CLM uHat).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ Uinf :=
    fun i ↦ by simpa only [← sobolevH10VecValueL_apply, ← solenoidalToL2CLM_apply] using hu_bdd i
  have hgrad_bdd' : ∀ i j : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |(((solenoidalGradLI uHat).ofLp j).ofLp i : EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ DUinf :=
    fun i j ↦ by
      simpa only [← sobolevH10VecGradL_apply, ← solenoidalGradLI_apply] using hgrad_bdd i j
  let L_X : SolenoidalSpace Ω →L[ℝ] L2Vec3 Ω :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ WithLp.toLp 2 (fun j : Fin 3 ↦
          (memLp_nsLinearizedPivotIntegrand uHat u hu_bdd' hgrad_bdd' j).toLp)
        map_add' := fun u₁ u₂ ↦ PiLp.ext fun j ↦ by
          rw [PiLp.add_apply]
          exact toLp_nsLinearizedPivotIntegrand_add uHat u₁ u₂ hu_bdd' hgrad_bdd' j
        map_smul' := fun c u ↦ PiLp.ext fun j ↦ by
          rw [PiLp.smul_apply]
          exact toLp_nsLinearizedPivotIntegrand_smul uHat c u hu_bdd' hgrad_bdd' j }
      (nsNu2Bound Cp Uinf DUinf)
      fun u ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        calc ‖WithLp.toLp 2 (fun j : Fin 3 ↦
              (memLp_nsLinearizedPivotIntegrand uHat u hu_bdd' hgrad_bdd' j).toLp)‖
            ≤ 3 * DUinf * ‖solenoidalToL2CLM u‖ + Real.sqrt 3 * Uinf * ‖u‖ :=
              norm_nsLinearizedPivotVec_le uHat u hU hDU hu_bdd' hgrad_bdd'
          _ ≤ 3 * DUinf * (Cp * ‖u‖) + Real.sqrt 3 * Uinf * ‖u‖ :=
              add_le_add (mul_le_mul_of_nonneg_left (hpoin u) (by positivity)) le_rfl
          _ = nsNu2Bound Cp Uinf DUinf * ‖u‖ := by dsimp [nsNu2Bound]; ring
  have hfactor : (innerDualEmbed (solenoidalToL2CLM (Ω := Ω))).comp L_X = nsNonlinearDerivOp uHat :=
    ContinuousLinearMap.ext fun u ↦ innerDualEmbed_nsLinearizedPivotVec_eq uHat u hu_bdd' hgrad_bdd'
  have hν₂_nonneg : 0 ≤ nsNu2Bound Cp Uinf DUinf := by rw [nsNu2Bound]; positivity
  have hν₂Bnd : ∀ u : SolenoidalSpace Ω, ‖L_X u‖ ≤ nsNu2Bound Cp Uinf DUinf * ‖u‖ :=
    fun u ↦ (L_X.le_opNorm u).trans (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ hν₂_nonneg _) (norm_nonneg u))
  have hν₃Bnd : ∀ u_c : Vhᗮ, ‖L_X u_c.1‖ ≤ nsNu3Bound Ch Uinf DUinf * ‖u_c‖ := fun u_c ↦ by
    calc ‖L_X u_c.1‖
        ≤ 3 * DUinf * ‖solenoidalToL2CLM u_c.1‖ + Real.sqrt 3 * Uinf * ‖u_c.1‖ :=
          norm_nsLinearizedPivotVec_le uHat u_c.1 hU hDU hu_bdd' hgrad_bdd'
      _ ≤ 3 * DUinf * (Ch * ‖u_c‖) + Real.sqrt 3 * Uinf * ‖u_c‖ := by
          rw [Submodule.norm_coe]
          exact add_le_add (mul_le_mul_of_nonneg_left (hapriori_orth_l2 u_c) (by positivity)) le_rfl
      _ = nsNu3Bound Ch Uinf DUinf * ‖u_c‖ := by dsimp [nsNu3Bound]; ring
  have hν₁Bnd : ∀ u_c : Vhᗮ,
      ‖Vh.orthogonalProjectionOnto
        ((stokesLinearEquiv (Ω := Ω) hε.ne').symm
          ((innerDualEmbed (solenoidalToL2CLM (Ω := Ω))).comp L_X u_c.1))‖ ≤
        nsNu1Bound ε Cp Ch Uinf DUinf * ‖u_c‖ := fun u_c ↦ by
    rw [hfactor]
    set wh : Vh := Vh.orthogonalProjectionOnto
      ((stokesLinearEquiv (Ω := Ω) hε.ne').symm (nsNonlinearDerivOp uHat u_c.1))
    rcases eq_or_lt_of_le (norm_nonneg wh) with hw0 | hw_pos
    · rw [← hw0]; dsimp [nsNu1Bound]; positivity
    · have hinner : ε * ‖wh‖ ^ 2 = nsNonlinearDerivOp uHat u_c.1 wh.1 := by
        have hst := congrArg (fun f : StrongDual ℝ (SolenoidalSpace Ω) ↦ f wh.1)
          (stokesLinearEquiv_apply (Ω := Ω) hε.ne'
            ((stokesLinearEquiv (Ω := Ω) hε.ne').symm (nsNonlinearDerivOp uHat u_c.1)))
        rw [ContinuousLinearEquiv.apply_symm_apply] at hst
        have horth : ⟪(stokesLinearEquiv (Ω := Ω) hε.ne').symm (nsNonlinearDerivOp uHat u_c.1) -
            wh.1, wh.1⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact Submodule.inner_right_of_mem_orthogonal wh.2
            (Submodule.sub_starProjection_mem_orthogonal _)
        rw [inner_sub_left, sub_eq_zero] at horth
        rw [stokesLinearOp_apply, horth, real_inner_self_eq_norm_sq] at hst
        exact hst.symm
      have hpair_le : |nsNonlinearDerivOp uHat u_c.1 wh.1| ≤
          ((3 * Cp * DUinf + Real.sqrt 3 * Uinf) * Ch) * ‖u_c‖ * ‖wh‖ := by
        rw [nsNonlinearDerivOp_apply_apply, convectiveBilinOp_skew uHat u_c.1 wh.1]
        have hb1 := abs_convective_left_le_three_mul u_c.1 uHat wh.1 hDU hgrad_bdd
        have hb2 := abs_convective_right_le_sqrt_three_mul uHat wh.1 u_c.1 hU hu_bdd
        have h1 : |convectiveBilinOp u_c.1 uHat wh.1| ≤
            3 * DUinf * (Ch * ‖u_c‖) * (Cp * ‖wh.1‖) :=
          hb1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hapriori_orth_l2 u_c) (by positivity))
            (hpoin wh.1) (norm_nonneg _) (by positivity))
        have h2 : |-convectiveBilinOp uHat wh.1 u_c.1| ≤
            Real.sqrt 3 * Uinf * ‖wh.1‖ * (Ch * ‖u_c‖) := by
          rw [abs_neg]
          exact hb2.trans (mul_le_mul_of_nonneg_left (hapriori_orth_l2 u_c) (by positivity))
        rw [abs_neg]
        refine (abs_add_le _ _).trans ((add_le_add h2 h1).trans_eq ?_)
        rw [Submodule.norm_coe]
        ring
      have hmul : ε * ‖wh‖ ^ 2 ≤
          (((3 * Cp * DUinf + Real.sqrt 3 * Uinf) * Ch) * ‖u_c‖) * ‖wh‖ := by
        rw [hinner]; exact (le_abs_self _).trans hpair_le
      rw [sq, ← mul_assoc] at hmul
      have hdiv := le_of_mul_le_mul_right hmul hw_pos
      dsimp [nsNu1Bound]
      rw [div_mul_eq_mul_div, le_div_iff₀ hε, mul_comm]
      exact hdiv
  have hTInv' : (nakaoGalerkinOp Vh
      ((stokesLinearEquiv (Ω := Ω) hε.ne').symm.toContinuousLinearMap.comp
        ((innerDualEmbed (solenoidalToL2CLM (Ω := Ω))).comp L_X))).IsInvertible := by
    rwa [hfactor]
  have hTNorm' : ‖(nakaoGalerkinOp Vh
      ((stokesLinearEquiv (Ω := Ω) hε.ne').symm.toContinuousLinearMap.comp
        ((innerDualEmbed (solenoidalToL2CLM (Ω := Ω))).comp L_X))).inverse‖ ≤ τ := by
    rwa [hfactor]
  have himbed_eq : innerDualEmbed (solenoidalToL2CLM (Ω := Ω)) = l2ToSolenoidalDualCLM :=
    ContinuousLinearMap.ext fun f ↦ ContinuousLinearMap.ext fun v ↦
      (innerDualEmbed_apply _ f v).trans (l2ToSolenoidalDualCLM_apply f v).symm
  have hapriori_grad' : ∀ f : L2Vec3 Ω,
      ‖Vhᗮ.orthogonalProjectionOnto
        ((stokesLinearEquiv (Ω := Ω) hε.ne').symm
          (innerDualEmbed (solenoidalToL2CLM (Ω := Ω)) f))‖ ≤
        (Ch / ε) * ‖f‖ := fun f ↦ by
    rw [himbed_eq]
    exact hapriori_grad f
  have hres := nakao_inverse_norm_of_viscosity Vh (solenoidalToL2CLM (Ω := Ω))
    (stokesLinearEquiv (Ω := Ω) hε.ne') L_X hε
    (fun u v ↦ (congrArg (fun f : StrongDual ℝ (SolenoidalSpace Ω) ↦ f v)
      (stokesLinearEquiv_apply (Ω := Ω) hε.ne' u)).trans (stokesLinearOp_apply ε u v))
    hτ (by dsimp [nsNu1Bound]; positivity) hν₂_nonneg
    (by dsimp [nsNu3Bound]; positivity) (div_nonneg hCh hε.le)
    hapriori_grad' hν₁Bnd hν₂Bnd hν₃Bnd hTInv' hTNorm' hκ
  rw [hfactor] at hres
  have hlin_eq : ((stokesLinearEquiv (Ω := Ω) hε.ne' :
      SolenoidalSpace Ω →L[ℝ] StrongDual ℝ (SolenoidalSpace Ω)) - nsNonlinearDerivOp uHat) =
      nsLinearizedOp ε uHat := by
    rw [nsLinearizedOp_def]
    congr 1
    exact ContinuousLinearMap.ext (stokesLinearEquiv_apply (Ω := Ω) hε.ne')
  rwa [hlin_eq] at hres

/-- Explicit residual upper bound
`δ = ε ‖∇uHat - pHat‖ + C_{0,h} ‖(I - π_h) g‖ + C_P ‖π_h g - ε div pHat‖`
(Section 4.3, line 843). -/
def nsResidualBound (ε C0h Cp : ℝ) (uHat : SolenoidalSpace Ω) (pHat : HDivMat3 Ω)
    (g : L2Vec3 Ω) (πh : L2Vec3 Ω →L[ℝ] L2Vec3 Ω) : ℝ :=
  ε * ‖solenoidalGradLI uHat - pHat.field‖ + C0h * ‖g - πh g‖ +
    Cp * ‖πh g - ε • pHat.div‖

/-- Unfolding formula for `nsResidualBound`. -/
theorem nsResidualBound_def (ε C0h Cp : ℝ) (uHat : SolenoidalSpace Ω) (pHat : HDivMat3 Ω)
    (g : L2Vec3 Ω) (πh : L2Vec3 Ω →L[ℝ] L2Vec3 Ω) :
    nsResidualBound ε C0h Cp uHat pHat g πh =
      ε * ‖solenoidalGradLI uHat - pHat.field‖ + C0h * ‖g - πh g‖ +
        Cp * ‖πh g - ε • pHat.div‖ := by
  let _ := pHat.field; unfold nsResidualBound; rfl

private lemma nsOperator_stokes_split (ε : ℝ) (uHat : SolenoidalSpace Ω) (pHat : HDivMat3 Ω)
    (g : L2Vec3 Ω) (πh : L2Vec3 Ω →L[ℝ] L2Vec3 Ω) (v : SolenoidalSpace Ω) :
    ε * ⟪solenoidalGradLI uHat, solenoidalGradLI v⟫_ℝ + ⟪πh g, solenoidalToL2CLM v⟫_ℝ =
      ε * ⟪solenoidalGradLI uHat - pHat.field, solenoidalGradLI v⟫_ℝ +
        ⟪πh g - ε • pHat.div, solenoidalToL2CLM v⟫_ℝ := by
  have hdiv_inner : ⟪pHat.div, solenoidalToL2CLM v⟫_ℝ =
      -⟪pHat.field, solenoidalGradLI v⟫_ℝ := by
    rw [solenoidalToL2CLM_apply, solenoidalGradLI_apply, ← dirichletValueCLM_apply,
      ← dirichletGradLI_apply]
    exact inner_div_dirichletValueCLM_eq_neg_inner_grad pHat v.1
  rw [inner_sub_left (x := solenoidalGradLI uHat),
    inner_sub_left (x := πh g) (y := ε • pHat.div),
    real_inner_smul_left, hdiv_inner]
  ring

private lemma nsOperator_residual_decomp (ε : ℝ) (uHat : SolenoidalSpace Ω) (pHat : HDivMat3 Ω)
    (f g : L2Vec3 Ω) (πh : L2Vec3 Ω →L[ℝ] L2Vec3 Ω)
    (hg_spec : ∀ v : SolenoidalSpace Ω,
      ⟪g, solenoidalToL2CLM v⟫_ℝ = convectiveBilinOp uHat uHat v - ⟪f, solenoidalToL2CLM v⟫_ℝ)
    (hπ_orth : ∀ a b : L2Vec3 Ω, ⟪a - πh a, πh b⟫_ℝ = 0)
    (v : SolenoidalSpace Ω) :
    nsOperator ε f uHat v =
      ε * ⟪solenoidalGradLI uHat - pHat.field, solenoidalGradLI v⟫_ℝ +
        ⟪g - πh g, solenoidalToL2CLM v - πh (solenoidalToL2CLM v)⟫_ℝ +
        ⟪πh g - ε • pHat.div, solenoidalToL2CLM v⟫_ℝ := by
  have hgrad_inner : ⟪uHat, v⟫_ℝ = ⟪solenoidalGradLI uHat, solenoidalGradLI v⟫_ℝ :=
    (solenoidalGradLI.inner_map_map uHat v).symm
  have hg_split : ⟪g, solenoidalToL2CLM v⟫_ℝ =
      ⟪g - πh g, solenoidalToL2CLM v - πh (solenoidalToL2CLM v)⟫_ℝ +
        ⟪πh g, solenoidalToL2CLM v⟫_ℝ := by
    have ha : ⟪g, solenoidalToL2CLM v⟫_ℝ =
        ⟪g - πh g, solenoidalToL2CLM v⟫_ℝ + ⟪πh g, solenoidalToL2CLM v⟫_ℝ := by
      rw [← inner_add_left, sub_add_cancel]
    have hb : ⟪g - πh g, solenoidalToL2CLM v⟫_ℝ =
        ⟪g - πh g, solenoidalToL2CLM v - πh (solenoidalToL2CLM v)⟫_ℝ +
          ⟪g - πh g, πh (solenoidalToL2CLM v)⟫_ℝ := by
      rw [← inner_add_right, sub_add_cancel]
    rw [ha, hb, hπ_orth g (solenoidalToL2CLM v), add_zero]
  calc nsOperator ε f uHat v
      = ε * ⟪uHat, v⟫_ℝ + (convectiveBilinOp uHat uHat v - ⟪f, solenoidalToL2CLM v⟫_ℝ) := by
        rw [nsOperator_apply]; ring
    _ = ε * ⟪solenoidalGradLI uHat, solenoidalGradLI v⟫_ℝ +
          ⟪g, solenoidalToL2CLM v⟫_ℝ := by
        rw [hgrad_inner, ← hg_spec v]
    _ = (ε * ⟪solenoidalGradLI uHat, solenoidalGradLI v⟫_ℝ +
          ⟪πh g, solenoidalToL2CLM v⟫_ℝ) +
          ⟪g - πh g, solenoidalToL2CLM v - πh (solenoidalToL2CLM v)⟫_ℝ := by
        rw [hg_split]; ring
    _ = ε * ⟪solenoidalGradLI uHat - pHat.field, solenoidalGradLI v⟫_ℝ +
          ⟪g - πh g, solenoidalToL2CLM v - πh (solenoidalToL2CLM v)⟫_ℝ +
          ⟪πh g - ε • pHat.div, solenoidalToL2CLM v⟫_ℝ := by
        rw [nsOperator_stokes_split]; ring

/-- **Section 4.3 Residual Estimate (line 843)**: when
`g = (uHat · ∇) uHat - f` in the weak pairing `⟪g, v⟫ = ((uHat · ∇) uHat, v) - (f, v)` and
`π_h` is `L²`-orthogonal (`⟪a - π_h a, π_h b⟫ = 0`),
`‖ℱ[uHat]‖_{V*} ≤ nsResidualBound ε C0h Cp uHat pHat g πh`. -/
theorem norm_nsOperator_le_nsResidualBound {ε C0h Cp : ℝ} (hε : 0 ≤ ε) (hC0h : 0 ≤ C0h)
    (hCp : 0 ≤ Cp) (uHat : SolenoidalSpace Ω) (pHat : HDivMat3 Ω)
    (f g : L2Vec3 Ω) (πh : L2Vec3 Ω →L[ℝ] L2Vec3 Ω)
    (hg_spec : ∀ v : SolenoidalSpace Ω,
      ⟪g, solenoidalToL2CLM v⟫_ℝ = convectiveBilinOp uHat uHat v - ⟪f, solenoidalToL2CLM v⟫_ℝ)
    (hπ_err : ∀ v : SolenoidalSpace Ω,
      ‖solenoidalToL2CLM v - πh (solenoidalToL2CLM v)‖ ≤ C0h * ‖v‖)
    (hπ_orth : ∀ a b : L2Vec3 Ω, ⟪a - πh a, πh b⟫_ℝ = 0)
    (hpoin : ∀ v : SolenoidalSpace Ω, ‖solenoidalToL2CLM v‖ ≤ Cp * ‖v‖) :
    ‖nsOperator ε f uHat‖ ≤ nsResidualBound ε C0h Cp uHat pHat g πh := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (by dsimp [nsResidualBound]; positivity) fun v ↦ ?_
  rw [Real.norm_eq_abs, nsOperator_residual_decomp ε uHat pHat f g πh hg_spec hπ_orth v]
  have b1 : |ε * ⟪solenoidalGradLI uHat - pHat.field, solenoidalGradLI v⟫_ℝ| ≤
      ε * ‖solenoidalGradLI uHat - pHat.field‖ * ‖v‖ := by
    rw [abs_mul, abs_of_nonneg hε]
    calc ε * |⟪solenoidalGradLI uHat - pHat.field, solenoidalGradLI v⟫_ℝ|
        ≤ ε * (‖solenoidalGradLI uHat - pHat.field‖ * ‖solenoidalGradLI v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hε
      _ = ε * ‖solenoidalGradLI uHat - pHat.field‖ * ‖v‖ := by
          rw [solenoidalGradLI.norm_map]; ring
  have b2 : |⟪g - πh g, solenoidalToL2CLM v - πh (solenoidalToL2CLM v)⟫_ℝ| ≤
      C0h * ‖g - πh g‖ * ‖v‖ := by
    calc |⟪g - πh g, solenoidalToL2CLM v - πh (solenoidalToL2CLM v)⟫_ℝ|
        ≤ ‖g - πh g‖ * ‖solenoidalToL2CLM v - πh (solenoidalToL2CLM v)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖g - πh g‖ * (C0h * ‖v‖) :=
          mul_le_mul_of_nonneg_left (hπ_err v) (norm_nonneg _)
      _ = C0h * ‖g - πh g‖ * ‖v‖ := by ring
  have b3 : |⟪πh g - ε • pHat.div, solenoidalToL2CLM v⟫_ℝ| ≤
      Cp * ‖πh g - ε • pHat.div‖ * ‖v‖ := by
    calc |⟪πh g - ε • pHat.div, solenoidalToL2CLM v⟫_ℝ|
        ≤ ‖πh g - ε • pHat.div‖ * ‖solenoidalToL2CLM v‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖πh g - ε • pHat.div‖ * (Cp * ‖v‖) :=
          mul_le_mul_of_nonneg_left (hpoin v) (norm_nonneg _)
      _ = Cp * ‖πh g - ε • pHat.div‖ * ‖v‖ := by ring
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add b1 b2) b3).trans_eq (by dsimp [nsResidualBound]; ring))

/-- **End-to-End Computer-Assisted 3D Stationary Navier–Stokes Existence & Uniqueness Theorem
(Section 2, Section 3, Section 4, and Section 5.3)**: on any bounded open 3D domain `Ω`, given
viscosity `ε > 0`, body force `f ∈ (L²(Ω))³`, divergence-free FEM approximation `uHat ∈ V_h`,
`H(div; Ω)³` flux `pHat`, and verified bounds `(λ₁, C_{0,h}, κ_h, τ, U_∞, DU_∞)` such that
`κ < 1` and `K² G δ ≤ 1 / 2`, there exists a **unique** exact stationary Navier–Stokes velocity
field `uStar ∈ V(Ω)` inside `Metric.closedBall uHat (kantorovichVerificationRadius (K * δ) (K * G))`
solving `ℱ[uStar] = 0`. -/
theorem verified_stationary_ns_existence_uniqueness
    (Vh : Submodule ℝ (SolenoidalSpace Ω)) [Vh.HasOrthogonalProjection]
    (uHat : SolenoidalSpace Ω) (pHat : HDivMat3 Ω) (f g : L2Vec3 Ω)
    (πh : L2Vec3 Ω →L[ℝ] L2Vec3 Ω)
    {ε lam1 C0h κh τ Uinf DUinf : ℝ}
    (hε : 0 < ε) (hlam : 0 < lam1) (hC0h : 0 ≤ C0h) (hκh : 0 ≤ κh) (hτ : 0 ≤ τ)
    (hU : 0 ≤ Uinf) (hDU : 0 ≤ DUinf)
    (heig : ∀ v : SolenoidalSpace Ω, lam1 * ‖solenoidalToL2CLM v‖ ^ 2 ≤ ‖v‖ ^ 2)
    (hπ_orth : ∀ a b : L2Vec3 Ω, ⟪a - πh a, πh b⟫_ℝ = 0)
    (hπ_err : ∀ v : SolenoidalSpace Ω,
      ‖solenoidalToL2CLM v - πh (solenoidalToL2CLM v)‖ ≤ C0h * ‖v‖)
    (hκ_est : ∀ a : L2Vec3 Ω,
      ‖stokesInvOp Ω (πh a) -
        (Vh.orthogonalProjectionOnto (stokesInvOp Ω (πh a)) : SolenoidalSpace Ω)‖ ≤
        κh * ‖πh a‖)
    (hu_bdd : ∀ i : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |(W1p.value (uHat.1.toSobolev i : W1p volume Ω 2) :
          EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ Uinf)
    (hgrad_bdd : ∀ i j : Fin 3,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |(w1pPartialDerivL (Ω := Ω) i (uHat.1.toSobolev j : W1p volume Ω 2) :
          EuclideanSpace ℝ (Fin 3) → ℝ) x| ≤ DUinf)
    (hg_spec : ∀ v : SolenoidalSpace Ω,
      ⟪g, solenoidalToL2CLM v⟫_ℝ = convectiveBilinOp uHat uHat v - ⟪f, solenoidalToL2CLM v⟫_ℝ)
    (hTInv : (nakaoGalerkinOp Vh
      ((stokesLinearEquiv (Ω := Ω) hε.ne').symm.toContinuousLinearMap.comp
        (nsNonlinearDerivOp uHat))).IsInvertible)
    (hTNorm : ‖(nakaoGalerkinOp Vh
      ((stokesLinearEquiv (Ω := Ω) hε.ne').symm.toContinuousLinearMap.comp
        (nsNonlinearDerivOp uHat))).inverse‖ ≤ τ)
    (hK_pos : 0 < nsInverseNormBound ε (stokesPoincareConstOfEig lam1)
      (stokesAPrioriConst κh C0h) τ Uinf DUinf)
    (hκ : nakaoKappa τ
      (nsNu1Bound ε (stokesPoincareConstOfEig lam1) (stokesAPrioriConst κh C0h) Uinf DUinf)
      (nsNu2Bound (stokesPoincareConstOfEig lam1) Uinf DUinf)
      (nsNu3Bound (stokesAPrioriConst κh C0h) Uinf DUinf)
      (stokesAPrioriConst κh C0h / ε) < 1)
    (hKanto :
      nsInverseNormBound ε (stokesPoincareConstOfEig lam1)
        (stokesAPrioriConst κh C0h) τ Uinf DUinf ^ 2 *
      plumSpectralLipConst lam1 *
      nsResidualBound ε C0h (stokesPoincareConstOfEig lam1) uHat pHat g πh ≤ 1 / 2) :
    ∃! uStar : SolenoidalSpace Ω,
      uStar ∈ Metric.closedBall uHat (kantorovichVerificationRadius
        (nsInverseNormBound ε (stokesPoincareConstOfEig lam1)
          (stokesAPrioriConst κh C0h) τ Uinf DUinf *
          nsResidualBound ε C0h (stokesPoincareConstOfEig lam1) uHat pHat g πh)
        (nsInverseNormBound ε (stokesPoincareConstOfEig lam1)
          (stokesAPrioriConst κh C0h) τ Uinf DUinf *
          plumSpectralLipConst lam1)) ∧
        nsOperator ε f uStar = 0 := by
  let Cp := stokesPoincareConstOfEig lam1
  let Ch := stokesAPrioriConst κh C0h
  let K := nsInverseNormBound ε Cp Ch τ Uinf DUinf
  let δ := nsResidualBound ε C0h Cp uHat pHat g πh
  let G := plumSpectralLipConst lam1
  have hK_pos' : 0 < K := by dsimp only [K, Cp, Ch]; exact hK_pos
  have hKanto' : K ^ 2 * G * δ ≤ 1 / 2 := by dsimp only [K, G, δ, Cp, Ch]; exact hKanto
  have hCp : 0 ≤ Cp := stokesPoincareConstOfEig_nonneg lam1
  have hCh : 0 ≤ Ch := stokesAPrioriConst_nonneg κh C0h
  have hpoin : ∀ v : SolenoidalSpace Ω, ‖solenoidalToL2CLM v‖ ≤ Cp * ‖v‖ :=
    norm_solenoidalToL2CLM_le_of_stokes_eig hlam heig
  have hapriori_grad := stokes_viscosity_apriori_grad_error_le Vh πh hε hκh hC0h hπ_orth
    hπ_err hκ_est
  have hapriori_orth_l2 : ∀ u_c : Vhᗮ, ‖solenoidalToL2CLM u_c.1‖ ≤ Ch * ‖u_c‖ := fun u_c ↦ by
    set eL2 : L2Vec3 Ω := solenoidalToL2CLM u_c.1
    set w : SolenoidalSpace Ω := stokesInvOp Ω eL2
    set wh : SolenoidalSpace Ω := (Vh.orthogonalProjectionOnto w : SolenoidalSpace Ω)
    rcases eq_or_lt_of_le (norm_nonneg eL2) with he0 | he_pos
    · rw [← he0]; positivity
    · have hwh_orth : ⟪wh, u_c.1⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Vh.orthogonalProjectionOnto w).2 u_c.2
      have heL2_sq : ‖eL2‖ ^ 2 = ⟪w - wh, u_c.1⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, ← inner_stokesInvOp_eq eL2 u_c.1, inner_sub_left,
          hwh_orth, sub_zero]
      have hw_est : ‖w - wh‖ ≤ Ch * ‖eL2‖ :=
        stokes_apriori_grad_error_le Vh πh hκh hC0h hπ_orth hπ_err hκ_est eL2
      have hmul : ‖eL2‖ ^ 2 ≤ (Ch * ‖u_c‖) * ‖eL2‖ := by
        calc ‖eL2‖ ^ 2 = ⟪w - wh, u_c.1⟫_ℝ := heL2_sq
          _ ≤ |⟪w - wh, u_c.1⟫_ℝ| := le_abs_self _
          _ ≤ ‖w - wh‖ * ‖u_c.1‖ := abs_real_inner_le_norm _ _
          _ ≤ (Ch * ‖eL2‖) * ‖u_c‖ :=
              mul_le_mul_of_nonneg_right hw_est (norm_nonneg _)
          _ = (Ch * ‖u_c‖) * ‖eL2‖ := by ring
      exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hmul) he_pos
  obtain ⟨hInv, hInvNorm⟩ := ns_linearized_invertible_and_inverse_norm_le Vh uHat hε hCp hCh hτ
    hU hDU hpoin hapriori_grad hapriori_orth_l2 hu_bdd hgrad_bdd hTInv hTNorm hκ
  have hRes : ‖nsOperator ε f uHat‖ ≤ δ :=
    norm_nsOperator_le_nsResidualBound hε.le hC0h hCp uHat pHat f g πh hg_spec hπ_err hπ_orth hpoin
  have hLip : ∀ v ∈ Metric.ball uHat (2 * (K * δ) + 1),
      ∀ w ∈ Metric.ball uHat (2 * (K * δ) + 1),
      ‖fderiv ℝ (nsOperator ε f) v - fderiv ℝ (nsOperator ε f) w‖ ≤ G * ‖v - w‖ := fun v _ w _ ↦ by
    rw [fderiv_nsOperator, fderiv_nsOperator]
    exact norm_nsLinearizedOp_sub_le_of_stokes_eig ε hlam heig v w
  have hBall : Metric.closedBall uHat (2 * (K * δ)) ⊆ Metric.ball uHat (2 * (K * δ) + 1) :=
    Metric.closedBall_subset_ball (by linarith)
  have hInv' : (fderiv ℝ (nsOperator ε f) uHat).IsInvertible := by
    rwa [fderiv_nsOperator]
  have hInvNorm' : ‖(fderiv ℝ (nsOperator ε f) uHat).inverse‖ ≤ K := by
    rwa [fderiv_nsOperator]
  have hgoal := newton_kantorovich_of_K_delta_G hInv' hK_pos'
    (by dsimp [δ, nsResidualBound]; positivity)
    (plumSpectralLipConst_pos hlam) hBall
    (fun v _ ↦ differentiable_nsOperator ε f v)
    hInvNorm' hRes hLip hKanto'
  dsimp only [Cp, Ch, K, δ, G] at hgoal
  exact hgoal

end QuantitativeBounds

end Papers.arxiv_2101_03727

