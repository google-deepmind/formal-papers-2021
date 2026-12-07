module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianguo Huang, Haoqin Wang, Tao Zhou, "An
   augmented Lagrangian deep learning method for variational problems with essential boundary
   conditions", arXiv:2106.14348, https://arxiv.org/abs/2106.14348, DOI:
   https://doi.org/10.4208/cicp.OA-2021-0176. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import PaperLib.Analysis.EllipticBoundarySystems.DirichletNeumann
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Primal-Dual Augmented Lagrangian Formulation and Dual Least-Squares Updates

Infinite-dimensional Hilbert-space primal-dual theory, quadratic elliptic saddle-point
solvability, and dual least-squares update analysis for variational problems with essential
boundary conditions (`arXiv:2106.14348`, Sections 1, 2.1, 2.2.1, and 3).

## Main declarations

* `Papers.arxiv_2106_14348.hardBoundaryAnsatz`,
  `Papers.arxiv_2106_14348.hardBoundaryAnsatz_eq_on_of_eq_zero_on`: hard-constraint trial ansatz.
* `Papers.arxiv_2106_14348.feasibleSet`, `Papers.arxiv_2106_14348.IsVariationalSol`,
  `Papers.arxiv_2106_14348.hilbertAugLag`, `Papers.arxiv_2106_14348.iSup_hilbertAugLag_ereal`,
  `Papers.arxiv_2106_14348.iInf_iSup_hilbertAugLag_ereal`: constrained problem and supremum
  dichotomy.
* `Papers.arxiv_2106_14348.IsMinimaxSol`,
  `Papers.arxiv_2106_14348.exists_isMinimaxSol_iff_isVariationalSol`,
  `Papers.arxiv_2106_14348.IsAugSaddlePoint`, `Papers.arxiv_2106_14348.dualObjective`,
  `Papers.arxiv_2106_14348.IsAugSaddlePoint.saddle_chain_ereal`: minimax equivalence and duality.
* `Papers.arxiv_2106_14348.quadFunctional`,
  `Papers.arxiv_2106_14348.existsUnique_isVariationalSol_quadFunctional`,
  `Papers.arxiv_2106_14348.isAugSaddlePoint_quadFunctional_iff_flux`,
  `Papers.arxiv_2106_14348.IsAugSaddlePoint.unique_quadFunctional_of_denseRange`,
  `Papers.arxiv_2106_14348.existsUnique_isAugSaddlePoint_quadFunctional`: quadratic saddle-point
  theory.
* `Papers.arxiv_2106_14348.almDualUpdate`, `Papers.arxiv_2106_14348.almPenaltySchedule`,
  `Papers.arxiv_2106_14348.IsInexactALMRollout`, `Papers.arxiv_2106_14348.paperDualLS`,
  `Papers.arxiv_2106_14348.repairedDualLS`,
  `Papers.arxiv_2106_14348.isMinOn_repairedDualLS_submodule_iff`,
  `Papers.arxiv_2106_14348.tendsto_repairedScalarIter`,
  `Papers.arxiv_2106_14348.tendsto_abs_paperScalarIter_fst_sub_one_atTop`: Algorithm 1 and `J_λ`.

## Source correspondence

Corresponds to `revision.tex` (`arXiv:2106.14348`):
* Section 1, Eq. (1.1) (lines 94--98) and Section 4.3 (line 927):
  `Papers.arxiv_2106_14348.hardBoundaryAnsatz`,
  `Papers.arxiv_2106_14348.hardBoundaryAnsatz_eq_on_of_eq_zero_on`,
  `Papers.arxiv_2106_14348.hardBoundaryAnsatz_eq_zero_on_of_eq_zero_on`.
* Section 2 & Section 2.1, Eqs. (2.1) and (2.5) (lines 117--164):
  `Papers.arxiv_2106_14348.feasibleSet`, `Papers.arxiv_2106_14348.IsVariationalSol`,
  `Papers.arxiv_2106_14348.hilbertAugLag`, `Papers.arxiv_2106_14348.iSup_hilbertAugLag_ereal`,
  `Papers.arxiv_2106_14348.iInf_iSup_hilbertAugLag_ereal`,
  `Papers.arxiv_2106_14348.IsMinimaxSol`,
  `Papers.arxiv_2106_14348.exists_isMinimaxSol_iff_isVariationalSol`,
  `Papers.arxiv_2106_14348.IsAugSaddlePoint`, `Papers.arxiv_2106_14348.dualObjective`,
  `Papers.arxiv_2106_14348.dualObjective_le_iInf_feasibleSet`,
  `Papers.arxiv_2106_14348.IsAugSaddlePoint.saddle_chain_ereal`,
  `Papers.arxiv_2106_14348.IsAugSaddlePoint.le_dualObjective`.
* Section 2.2.1, Eqs. (2.7) and (2.8) and saddle-point existence/uniqueness
  citing Ciarlet (lines 244--266):
  `Papers.arxiv_2106_14348.quadFunctional`,
  `Papers.arxiv_2106_14348.existsUnique_isVariationalSol_quadFunctional`,
  `Papers.arxiv_2106_14348.isAugSaddlePoint_quadFunctional_iff_flux`,
  `Papers.arxiv_2106_14348.IsAugSaddlePoint.unique_quadFunctional_of_denseRange`,
  `Papers.arxiv_2106_14348.existsUnique_isAugSaddlePoint_quadFunctional`.
* Section 3, Algorithm 1 (lines 358--373) and dual least-squares objective `J_λ`
  in Eq. (3.1) and Eq. (3.3) (lines 393--401, 450--458):
  `Papers.arxiv_2106_14348.almDualUpdate`, `Papers.arxiv_2106_14348.almPenaltySchedule`,
  `Papers.arxiv_2106_14348.IsInexactALMRollout`, `Papers.arxiv_2106_14348.paperDualLS`,
  `Papers.arxiv_2106_14348.repairedDualLS`,
  `Papers.arxiv_2106_14348.isMinOn_repairedDualLS_univ_iff`,
  `Papers.arxiv_2106_14348.isMinOn_repairedDualLS_submodule_iff`,
  `Papers.arxiv_2106_14348.isMinOn_paperDualLS_univ_iff`,
  `Papers.arxiv_2106_14348.paperDualLS_minimizer_ne_almDualUpdate`,
  `Papers.arxiv_2106_14348.repairedScalarIter`, `Papers.arxiv_2106_14348.paperScalarIter`,
  `Papers.arxiv_2106_14348.tendsto_repairedScalarIter`,
  `Papers.arxiv_2106_14348.tendsto_abs_paperScalarIter_fst_sub_one_atTop`,
  `Papers.arxiv_2106_14348.tendsto_abs_paperScalarIter_snd_sub_one_atTop`.

## Formalization Notes

* **Minimax attainment when `V_g` is empty (Section 2.1, lines 150--151)**: At the extended-real
  value level, `⨅ v, ⨆ μ, L_β(v, μ) = ⨅ v ∈ V_g, J(v)` holds unconditionally
  (`iInf_iSup_hilbertAugLag_ereal`, both sides being `⊤` when `V_g = ∅`). For finite attainment by
  `(u, λ) ∈ V × W`, `IsMinimaxSol` explicitly excludes `(⨆ μ, L_β(u, μ)) = ⊤` (automatic once
  `V_g` is nonempty via `isMinimaxSol_iff_of_nonempty`); conversely, when `u` solves Eq. (2.1),
  every `λ ∈ W` attains the inner supremum in Eq. (2.3) (`isMinimaxSol_of_isVariationalSol`).
* **Penalty-residual sign in `J_λ` (Section 3, Eq. (3.1), line 400, and Eq. (3.3),
  line 452)**: Algorithm 1 (`(\star)`, line 366) and line 393 specify the target
  `μ_k - β_k (B v_k - g)`, whereas Eq. (3.1) omits parentheses and writes
  `‖ϕ^ν - ϕ^μ_k - β_k (B ϕ^v_k - g)‖_{L^2(Γ)}^2` (`paperDualLS`), whose unconstrained minimizer is
  `μ_k + β_k (B v_k - g)` (`isMinOn_paperDualLS_univ_iff`) rather than `almDualUpdate`. Restoring
  parentheses gives `repairedDualLS` (`‖ν - (μ_k - β_k (B v_k - g))‖_W^2`), which converges to
  `(1, 1)` on `J(v) = v^2 / 2`, `B = id`, `g = 1` for every `β > 0` while `paperDualLS` diverges
  to `+∞` for every `β > 0`.
* **Iterate penalty index in Algorithm 1 (Section 3, line 367)**: The primal step inside the loop
  updating `β_{k+1} = α β_k` writes `L_β(v, μ_{k+1})` with unindexed `β`; `IsInexactALMRollout`
  uses the active iterate penalty `β_k = α^k β_0` (`almPenaltySchedule`).
-/

public section

noncomputable section

open scoped InnerProductSpace
open LinearMap (ker)

namespace Papers.arxiv_2106_14348

/-! ### Hard-constraint boundary trial ansatz -/

section HardBoundaryAnsatz

/-- Hard-constraint boundary trial ansatz `ϕ(x) = ℓ(x) * ψ(x) + ḡ(x)`. -/
def hardBoundaryAnsatz {X : Type*} (ℓ gBar ψ : X → ℝ) (x : X) : ℝ := ℓ x * ψ x + gBar x

/-- Definitional expansion of `hardBoundaryAnsatz`. -/
theorem hardBoundaryAnsatz_def {X : Type*} (ℓ gBar ψ : X → ℝ) :
    hardBoundaryAnsatz ℓ gBar ψ = fun x ↦ ℓ x * ψ x + gBar x := by rfl

@[simp, grind =]
theorem hardBoundaryAnsatz_apply {X : Type*} (ℓ gBar ψ : X → ℝ) (x : X) :
    hardBoundaryAnsatz ℓ gBar ψ x = ℓ x * ψ x + gBar x := by rfl

/-- Homogeneous zero-extension evaluation of `hardBoundaryAnsatz`. -/
@[grind =]
theorem hardBoundaryAnsatz_zero_ext {X : Type*} (ℓ ψ : X → ℝ) (x : X) :
    hardBoundaryAnsatz ℓ 0 ψ x = ℓ x * ψ x := by simp

/-- If `ℓ` vanishes on `Γ` and `ḡ` agrees with `g` on `Γ`, then `hardBoundaryAnsatz ℓ gBar ψ`
equals `g` pointwise on `Γ` for every trial function `ψ`. -/
theorem hardBoundaryAnsatz_eq_on_of_eq_zero_on {X : Type*} {Γ : Set X} {ℓ gBar g : X → ℝ}
    (hℓ : ∀ x ∈ Γ, ℓ x = 0) (hg : ∀ x ∈ Γ, gBar x = g x) (ψ : X → ℝ) :
    ∀ x ∈ Γ, hardBoundaryAnsatz ℓ gBar ψ x = g x := fun x hx ↦ by simp [hℓ x hx, hg x hx]

/-- Homogeneous boundary specialization: if `ℓ` vanishes on `Γ`, then `hardBoundaryAnsatz ℓ 0 ψ`
vanishes identically on `Γ` for every trial function `ψ`. -/
theorem hardBoundaryAnsatz_eq_zero_on_of_eq_zero_on {X : Type*} {Γ : Set X} {ℓ : X → ℝ}
    (hℓ : ∀ x ∈ Γ, ℓ x = 0) (ψ : X → ℝ) :
    ∀ x ∈ Γ, hardBoundaryAnsatz ℓ 0 ψ x = 0 :=
  hardBoundaryAnsatz_eq_on_of_eq_zero_on hℓ (fun _ _ ↦ rfl) ψ

end HardBoundaryAnsatz

/-! ### Constrained variational problem and affine feasible set -/

section FeasibleSet
variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Affine feasible set `V_g = {v : V | B v = g}` determined by `B : V →L[ℝ] W` and `g : W`. -/
def feasibleSet (B : V →L[ℝ] W) (g : W) : Set V := {v : V | B v = g}

/-- Definitional expansion of `feasibleSet`. -/
theorem feasibleSet_def (B : V →L[ℝ] W) (g : W) : feasibleSet B g = {v : V | B v = g} := by rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {B : V →L[ℝ] W} {g : W} {v : V} :
    v ∈ feasibleSet B g ↔ B v = g := by exact Iff.rfl

/-- The affine feasible set `feasibleSet B g` is closed in `V`. -/
theorem isClosed_feasibleSet (B : V →L[ℝ] W) (g : W) : IsClosed (feasibleSet B g) :=
  isClosed_eq B.continuous continuous_const

/-- The affine feasible set `feasibleSet B g` is convex over `ℝ`. -/
theorem convex_feasibleSet (B : V →L[ℝ] W) (g : W) : Convex ℝ (feasibleSet B g) := by
  intro u hu v hv a b _ _ hab
  rw [mem_feasibleSet_iff] at hu hv ⊢
  rw [map_add, map_smul, map_smul, hu, hv, ← add_smul, hab, one_smul]

/-- Relative to `v₀ ∈ feasibleSet B g`, `v ∈ feasibleSet B g` iff `v - v₀ ∈ B.ker`. -/
theorem mem_feasibleSet_sub_iff_mem_ker {B : V →L[ℝ] W} {g : W} {v₀ : V}
    (hv₀ : v₀ ∈ feasibleSet B g) {v : V} :
    v ∈ feasibleSet B g ↔ v - v₀ ∈ B.ker := by
  rw [mem_feasibleSet_iff] at hv₀ ⊢
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hv₀, sub_eq_zero]

/-- Constrained variational minimizer `u ∈ V_g` solving `min_{v ∈ V_g} J(v)`. -/
def IsVariationalSol (J : V → ℝ) (B : V →L[ℝ] W) (g : W) (u : V) : Prop :=
  u ∈ feasibleSet B g ∧ IsMinOn J (feasibleSet B g) u

/-- Definitional expansion of `IsVariationalSol`. -/
theorem isVariationalSol_def (J : V → ℝ) (B : V →L[ℝ] W) (g : W) (u : V) :
    IsVariationalSol J B g u = (u ∈ feasibleSet B g ∧ IsMinOn J (feasibleSet B g) u) := by rfl

@[simp, grind =]
theorem isVariationalSol_iff {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {u : V} :
    IsVariationalSol J B g u ↔ u ∈ feasibleSet B g ∧ IsMinOn J (feasibleSet B g) u := by
  exact Iff.rfl

/-- When `u` solves `IsVariationalSol J B g u`, the constrained extended-real infimum equals
`(J u : EReal)`. -/
theorem IsVariationalSol.iInf_ereal_eq {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {u : V}
    (h : IsVariationalSol J B g u) :
    (⨅ v ∈ feasibleSet B g, (J v : EReal)) = (J u : EReal) :=
  le_antisymm (iInf₂_le u h.1) (le_iInf₂ fun _ hv ↦ EReal.coe_le_coe_iff.mpr (h.2 hv))

end FeasibleSet

/-! ### Hilbert augmented Lagrangian, minimax equivalence, and saddle-point duality -/

section AugmentedLagrangianDuality
variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Augmented Lagrangian `L_β(v, μ) = J(v) - ⟪μ, B v - g⟫_ℝ + (β / 2) * ‖B v - g‖ ^ 2`. -/
def hilbertAugLag (J : V → ℝ) (B : V →L[ℝ] W) (g : W) (β : ℝ) (v : V) (μ : W) : ℝ :=
  J v - ⟪μ, B v - g⟫_ℝ + (β / 2) * ‖B v - g‖ ^ 2

/-- Definitional expansion of `hilbertAugLag`. -/
theorem hilbertAugLag_def (J : V → ℝ) (B : V →L[ℝ] W) (g : W) (β : ℝ) (v : V) (μ : W) :
    hilbertAugLag J B g β v μ = J v - ⟪μ, B v - g⟫_ℝ + (β / 2) * ‖B v - g‖ ^ 2 := by rfl

@[simp, grind =]
theorem hilbertAugLag_zero_dual (J : V → ℝ) (B : V →L[ℝ] W) (g : W) (β : ℝ) (v : V) :
    hilbertAugLag J B g β v 0 = J v + (β / 2) * ‖B v - g‖ ^ 2 := by simp [hilbertAugLag_def]

/-- On `feasibleSet B g`, `hilbertAugLag` reduces identically to `J v`. -/
theorem hilbertAugLag_eq_of_mem_feasibleSet {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {β : ℝ}
    {v : V} (hv : v ∈ feasibleSet B g) (μ : W) :
    hilbertAugLag J B g β v μ = J v := by
  rw [mem_feasibleSet_iff] at hv; simp [hilbertAugLag_def, hv]

/-- Dual-argument difference identity `L_β(v, μ₁) - L_β(v, μ₂) = -⟪μ₁ - μ₂, B v - g⟫_ℝ`. -/
theorem hilbertAugLag_sub_dual (J : V → ℝ) (B : V →L[ℝ] W) (g : W) (β : ℝ)
    (v : V) (μ₁ μ₂ : W) :
    hilbertAugLag J B g β v μ₁ - hilbertAugLag J B g β v μ₂ = -⟪μ₁ - μ₂, B v - g⟫_ℝ := by
  rw [hilbertAugLag_def, hilbertAugLag_def, inner_sub_left]; ring

/-- Monotonicity of `hilbertAugLag` with respect to the penalty parameter `β`. -/
theorem hilbertAugLag_mono_penalty {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {β₁ β₂ : ℝ}
    (hβ : β₁ ≤ β₂) (v : V) (μ : W) :
    hilbertAugLag J B g β₁ v μ ≤ hilbertAugLag J B g β₂ v μ := by
  rw [hilbertAugLag_def, hilbertAugLag_def]
  linarith [mul_le_mul_of_nonneg_right (by linarith : β₁ / 2 ≤ β₂ / 2) (sq_nonneg ‖B v - g‖)]

/-- For fixed `v : V`, the dual map `μ ↦ hilbertAugLag J B g β v μ` is concave on `W`. -/
theorem concaveOn_hilbertAugLag_dual (J : V → ℝ) (B : V →L[ℝ] W) (g : W) (β : ℝ) (v : V) :
    ConcaveOn ℝ Set.univ (fun μ ↦ hilbertAugLag J B g β v μ) := by
  refine ⟨convex_univ, fun μ₁ _ μ₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
  simp only [hilbertAugLag_def, smul_eq_mul, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  calc
    a * (J v - ⟪μ₁, B v - g⟫_ℝ + β / 2 * ‖B v - g‖ ^ 2) +
        b * (J v - ⟪μ₂, B v - g⟫_ℝ + β / 2 * ‖B v - g‖ ^ 2)
      = (a + b) * (J v + β / 2 * ‖B v - g‖ ^ 2) -
          (a * ⟪μ₁, B v - g⟫_ℝ + b * ⟪μ₂, B v - g⟫_ℝ) := by ring
    _ = J v - (a * ⟪μ₁, B v - g⟫_ℝ + b * ⟪μ₂, B v - g⟫_ℝ) + β / 2 * ‖B v - g‖ ^ 2 := by
        rw [hab]; ring

/-- Fréchet derivative of `μ ↦ hilbertAugLag J B g β v μ` at `μ : W`, sending `δμ : W` to
`-⟪δμ, B v - g⟫_ℝ`. -/
theorem hasFDerivAt_hilbertAugLag_dual (J : V → ℝ) (B : V →L[ℝ] W) (g : W) (β : ℝ)
    (v : V) (μ : W) :
    HasFDerivAt (fun ν ↦ hilbertAugLag J B g β v ν)
      (-(innerSL ℝ (E := W)).flip (B v - g)) μ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hzero : (fun δμ ↦ hilbertAugLag J B g β v (μ + δμ) - hilbertAugLag J B g β v μ -
      (-(innerSL ℝ (E := W)).flip (B v - g)) δμ) = fun _ ↦ 0 := by
    ext δμ; rw [hilbertAugLag_sub_dual, add_sub_cancel_left]
    simp only [neg_apply, ContinuousLinearMap.flip_apply, innerSL_apply_apply]; ring
  rw [hzero]
  exact Asymptotics.isLittleO_zero _ _

/-- For feasible `v ∈ feasibleSet B g`, `⨆ μ : W, L_β(v, μ) = (J v : EReal)`. -/
theorem iSup_hilbertAugLag_ereal_of_mem {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {β : ℝ}
    {v : V} (hv : v ∈ feasibleSet B g) :
    (⨆ μ : W, (hilbertAugLag J B g β v μ : EReal)) = (J v : EReal) := by
  have hcongr : ∀ μ : W, (hilbertAugLag J B g β v μ : EReal) = (J v : EReal) := fun μ ↦ by
    rw [hilbertAugLag_eq_of_mem_feasibleSet hv μ]
  simp [hcongr]

/-- For infeasible `v ∉ feasibleSet B g`, `⨆ μ : W, L_β(v, μ) = ⊤` via `μ_t = -t • (B v - g)`. -/
theorem iSup_hilbertAugLag_ereal_of_not_mem {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {β : ℝ}
    {v : V} (hv : v ∉ feasibleSet B g) :
    (⨆ μ : W, (hilbertAugLag J B g β v μ : EReal)) = ⊤ := by
  rw [mem_feasibleSet_iff] at hv
  have hw_pos : 0 < ‖B v - g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv))
  rw [EReal.eq_top_iff_forall_lt]
  intro M
  let c : ℝ := J v + (β / 2) * ‖B v - g‖ ^ 2
  let t : ℝ := (M + 1 - c) / ‖B v - g‖ ^ 2
  let μ : W := (-t) • (B v - g)
  have hval : hilbertAugLag J B g β v μ = M + 1 := by
    rw [hilbertAugLag_def]
    simp only [μ, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hts : t * ‖B v - g‖ ^ 2 = M + 1 - c := div_mul_cancel₀ _ hw_pos.ne'
    dsimp only [c] at hts; linarith
  calc
    (M : EReal) < ((M + 1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
    _ = (hilbertAugLag J B g β v μ : EReal) := by rw [hval]
    _ ≤ ⨆ ν : W, (hilbertAugLag J B g β v ν : EReal) :=
        le_iSup (fun ν : W ↦ (hilbertAugLag J B g β v ν : EReal)) μ

/-- **Extended-real supremum dichotomy**: `⨆ μ : W, L_β(v, μ)` equals `J(v)` on `feasibleSet B g`
and `⊤` (`+∞`) outside `feasibleSet B g`, for every `β : ℝ`. -/
theorem iSup_hilbertAugLag_ereal (J : V → ℝ) (B : V →L[ℝ] W) (g : W) (β : ℝ) (v : V) :
    (⨆ μ : W, (hilbertAugLag J B g β v μ : EReal)) =
      let _ := Classical.propDecidable (v ∈ feasibleSet B g)
      if v ∈ feasibleSet B g then (J v : EReal) else ⊤ := by
  classical
  split_ifs with hv
  · exact iSup_hilbertAugLag_ereal_of_mem hv
  · exact iSup_hilbertAugLag_ereal_of_not_mem hv

/-- `Set.range (hilbertAugLag J B g β v)` is bounded above in `ℝ` iff `v ∈ feasibleSet B g`. -/
theorem bddAbove_range_hilbertAugLag_iff {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {β : ℝ} {v : V} :
    BddAbove (Set.range (hilbertAugLag J B g β v)) ↔ v ∈ feasibleSet B g := by
  refine ⟨fun ⟨M, hM⟩ ↦ ?_, fun hv ↦ ⟨J v, ?_⟩⟩
  · by_contra hv
    have htop := iSup_hilbertAugLag_ereal_of_not_mem (J := J) (β := β) hv
    have hle : (⨆ μ : W, (hilbertAugLag J B g β v μ : EReal)) ≤ (M : EReal) :=
      iSup_le fun μ ↦ EReal.coe_le_coe_iff.mpr (hM ⟨μ, rfl⟩)
    rw [htop, top_le_iff] at hle
    exact EReal.coe_ne_top M hle
  · rintro _ ⟨μ, rfl⟩; exact (hilbertAugLag_eq_of_mem_feasibleSet hv μ).le

/-- **Minimax value identity**: `⨅ v : V, ⨆ μ : W, L_β(v, μ) = ⨅ v ∈ feasibleSet B g, J(v)`. -/
theorem iInf_iSup_hilbertAugLag_ereal (J : V → ℝ) (B : V →L[ℝ] W) (g : W) (β : ℝ) :
    (⨅ v : V, ⨆ μ : W, (hilbertAugLag J B g β v μ : EReal)) =
      ⨅ v ∈ feasibleSet B g, (J v : EReal) := by
  classical
  refine iInf_congr fun v ↦ ?_
  rw [iSup_hilbertAugLag_ereal]
  by_cases hv : v ∈ feasibleSet B g <;> simp [hv]

/-- Solution `(u, lam) ∈ V × W` of the minimax problem `min_{v ∈ V} max_{μ ∈ W} L_β(v, μ)`. -/
def IsMinimaxSol (J : V → ℝ) (B : V →L[ℝ] W) (g : W) (β : ℝ) (u : V) (lam : W) : Prop :=
  (⨆ μ : W, (hilbertAugLag J B g β u μ : EReal)) ≠ ⊤ ∧
    (∀ v : V, (⨆ μ : W, (hilbertAugLag J B g β u μ : EReal)) ≤
      ⨆ μ : W, (hilbertAugLag J B g β v μ : EReal)) ∧
    (hilbertAugLag J B g β u lam : EReal) = ⨆ μ : W, (hilbertAugLag J B g β u μ : EReal)

/-- Definitional expansion of `IsMinimaxSol`. -/
theorem isMinimaxSol_def (J : V → ℝ) (B : V →L[ℝ] W) (g : W) (β : ℝ) (u : V) (lam : W) :
    IsMinimaxSol J B g β u lam =
      ((⨆ μ : W, (hilbertAugLag J B g β u μ : EReal)) ≠ ⊤ ∧
        (∀ v : V, (⨆ μ : W, (hilbertAugLag J B g β u μ : EReal)) ≤
          ⨆ μ : W, (hilbertAugLag J B g β v μ : EReal)) ∧
        (hilbertAugLag J B g β u lam : EReal) =
          ⨆ μ : W, (hilbertAugLag J B g β u μ : EReal)) := by rfl

/-- When `feasibleSet B g` is nonempty, `(⨆ μ, L_β(u, μ)) ≠ ⊤` in `IsMinimaxSol` is automatic. -/
theorem isMinimaxSol_iff_of_nonempty {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {β : ℝ}
    (hne : (feasibleSet B g).Nonempty) {u : V} {lam : W} :
    IsMinimaxSol J B g β u lam ↔
      (∀ v : V, (⨆ μ : W, (hilbertAugLag J B g β u μ : EReal)) ≤
        ⨆ μ : W, (hilbertAugLag J B g β v μ : EReal)) ∧
      (hilbertAugLag J B g β u lam : EReal) =
        ⨆ μ : W, (hilbertAugLag J B g β u μ : EReal) := by
  refine ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun ⟨hmin, hatt⟩ ↦ ⟨?_, hmin, hatt⟩⟩
  obtain ⟨v₀, hv₀⟩ := hne
  have hle := hmin v₀
  rw [iSup_hilbertAugLag_ereal_of_mem hv₀] at hle
  intro htop; rw [htop, top_le_iff] at hle; exact EReal.coe_ne_top (J v₀) hle

/-- If `(u, lam)` solves `IsMinimaxSol J B g β u lam`, then `u` solves
`IsVariationalSol J B g u`. -/
theorem isVariationalSol_of_isMinimaxSol {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {β : ℝ}
    {u : V} {lam : W} (h : IsMinimaxSol J B g β u lam) :
    IsVariationalSol J B g u := by
  have hu : u ∈ feasibleSet B g := by
    by_contra hnot; exact h.1 (iSup_hilbertAugLag_ereal_of_not_mem hnot)
  refine ⟨hu, fun v hv ↦ ?_⟩
  have hle := h.2.1 v
  rw [iSup_hilbertAugLag_ereal_of_mem hu, iSup_hilbertAugLag_ereal_of_mem hv] at hle
  exact EReal.coe_le_coe_iff.mp hle

/-- If `u` solves `IsVariationalSol J B g u`, then `(u, lam)` solves `IsMinimaxSol J B g β u lam`
for every multiplier `lam : W`. -/
theorem isMinimaxSol_of_isVariationalSol {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {β : ℝ}
    {u : V} (h : IsVariationalSol J B g u) (lam : W) :
    IsMinimaxSol J B g β u lam := by
  classical
  have hsup_u := iSup_hilbertAugLag_ereal_of_mem (J := J) (β := β) h.1
  refine ⟨hsup_u ▸ EReal.coe_ne_top (J u), fun v ↦ ?_, ?_⟩
  · rw [hsup_u, iSup_hilbertAugLag_ereal]
    split_ifs with hv
    · exact EReal.coe_le_coe_iff.mpr (h.2 hv)
    · exact le_top
  · rw [hsup_u, hilbertAugLag_eq_of_mem_feasibleSet h.1 lam]

/-- `(∃ lam : W, IsMinimaxSol J B g β u lam)` is equivalent to `IsVariationalSol J B g u`. -/
theorem exists_isMinimaxSol_iff_isVariationalSol {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {β : ℝ}
    {u : V} :
    (∃ lam : W, IsMinimaxSol J B g β u lam) ↔ IsVariationalSol J B g u :=
  ⟨fun ⟨_, h⟩ ↦ isVariationalSol_of_isMinimaxSol h,
    fun h ↦ ⟨0, isMinimaxSol_of_isVariationalSol h 0⟩⟩

/-- Saddle point `(u, lam) ∈ V × W` of `hilbertAugLag J B g β`. -/
def IsAugSaddlePoint (J : V → ℝ) (B : V →L[ℝ] W) (g : W) (β : ℝ) (u : V) (lam : W) : Prop :=
  ∀ (v : V) (μ : W),
    hilbertAugLag J B g β u μ ≤ hilbertAugLag J B g β u lam ∧
      hilbertAugLag J B g β u lam ≤ hilbertAugLag J B g β v lam

/-- Definitional expansion of `IsAugSaddlePoint`. -/
theorem isAugSaddlePoint_def (J : V → ℝ) (B : V →L[ℝ] W) (g : W) (β : ℝ) (u : V) (lam : W) :
    IsAugSaddlePoint J B g β u lam =
      ∀ (v : V) (μ : W),
        hilbertAugLag J B g β u μ ≤ hilbertAugLag J B g β u lam ∧
          hilbertAugLag J B g β u lam ≤ hilbertAugLag J B g β v lam := by rfl

@[simp, grind =]
theorem isAugSaddlePoint_iff {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {β : ℝ} {u : V} {lam : W} :
    IsAugSaddlePoint J B g β u lam ↔
      ∀ (v : V) (μ : W),
        hilbertAugLag J B g β u μ ≤ hilbertAugLag J B g β u lam ∧
          hilbertAugLag J B g β u lam ≤ hilbertAugLag J B g β v lam := by exact Iff.rfl

/-- Extended-real dual objective `F_β(μ) = ⨅ v : V, L_β(v, μ)` of the augmented Lagrangian. -/
def dualObjective (J : V → ℝ) (B : V →L[ℝ] W) (g : W) (β : ℝ) (μ : W) : EReal :=
  ⨅ v : V, (hilbertAugLag J B g β v μ : EReal)

/-- Definitional expansion of `dualObjective`. -/
theorem dualObjective_def (J : V → ℝ) (B : V →L[ℝ] W) (g : W) (β : ℝ) (μ : W) :
    dualObjective J B g β μ = ⨅ v : V, (hilbertAugLag J B g β v μ : EReal) := by rfl

/-- **Weak duality**: `dualObjective J B g β μ ≤ ⨅ v ∈ feasibleSet B g, (J v : EReal)`. -/
theorem dualObjective_le_iInf_feasibleSet (J : V → ℝ) (B : V →L[ℝ] W) (g : W) (β : ℝ) (μ : W) :
    dualObjective J B g β μ ≤ ⨅ v ∈ feasibleSet B g, (J v : EReal) :=
  le_iInf₂ fun v hv ↦ (iInf_le _ v).trans_eq (by rw [hilbertAugLag_eq_of_mem_feasibleSet hv μ])

/-- Every saddle point `(u, lam)` of `hilbertAugLag` has primal component `u ∈ feasibleSet B g`. -/
theorem IsAugSaddlePoint.mem_feasibleSet {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {β : ℝ}
    {u : V} {lam : W} (h : IsAugSaddlePoint J B g β u lam) : u ∈ feasibleSet B g :=
  (bddAbove_range_hilbertAugLag_iff (J := J) (β := β)).mp
    ⟨hilbertAugLag J B g β u lam, by rintro _ ⟨μ, rfl⟩; exact (h u μ).1⟩

/-- At any saddle point `(u, lam)`, `hilbertAugLag J B g β u lam = J u`. -/
theorem IsAugSaddlePoint.hilbertAugLag_eq {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {β : ℝ}
    {u : V} {lam : W} (h : IsAugSaddlePoint J B g β u lam) : hilbertAugLag J B g β u lam = J u :=
  hilbertAugLag_eq_of_mem_feasibleSet h.mem_feasibleSet lam

/-- The primal component `u` of any saddle point `(u, lam)` solves `IsVariationalSol J B g u`. -/
theorem IsAugSaddlePoint.isVariationalSol {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {β : ℝ}
    {u : V} {lam : W} (h : IsAugSaddlePoint J B g β u lam) : IsVariationalSol J B g u :=
  ⟨h.mem_feasibleSet, isMinOn_iff.mpr fun v hv ↦ by
    calc
      J u = hilbertAugLag J B g β u lam := h.hilbertAugLag_eq.symm
      _ ≤ hilbertAugLag J B g β v lam := (h v lam).2
      _ = J v := hilbertAugLag_eq_of_mem_feasibleSet hv lam⟩

/-- Every saddle point `(u, lam)` solves `IsMinimaxSol J B g β u lam`. -/
theorem IsAugSaddlePoint.isMinimaxSol {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {β : ℝ}
    {u : V} {lam : W} (h : IsAugSaddlePoint J B g β u lam) : IsMinimaxSol J B g β u lam :=
  isMinimaxSol_of_isVariationalSol h.isVariationalSol lam

/-- At a saddle point `(u, lam)`, `dualObjective J B g β lam = (J u : EReal)`. -/
theorem IsAugSaddlePoint.dualObjective_eq {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {β : ℝ}
    {u : V} {lam : W} (h : IsAugSaddlePoint J B g β u lam) :
    dualObjective J B g β lam = (J u : EReal) :=
  le_antisymm ((iInf_le _ u).trans_eq (by rw [h.hilbertAugLag_eq]))
    (le_iInf fun v ↦ h.hilbertAugLag_eq ▸ EReal.coe_le_coe_iff.mpr (h v lam).2)

/-- The dual component `lam` of a saddle point `(u, lam)` maximizes `dualObjective J B g β`. -/
theorem IsAugSaddlePoint.le_dualObjective {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {β : ℝ}
    {u : V} {lam : W} (h : IsAugSaddlePoint J B g β u lam) (μ : W) :
    dualObjective J B g β μ ≤ dualObjective J B g β lam := by
  rw [h.dualObjective_eq]
  exact (iInf_le _ u).trans_eq (by rw [hilbertAugLag_eq_of_mem_feasibleSet h.mem_feasibleSet μ])

/-- **Strong saddle-point duality chain**: at a saddle point `(u, lam)`,
`⨅ v, ⨆ μ, L_β(v, μ) = L_β(u, lam) = ⨆ μ, dualObjective J B g β μ`. -/
theorem IsAugSaddlePoint.saddle_chain_ereal {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {β : ℝ}
    {u : V} {lam : W} (h : IsAugSaddlePoint J B g β u lam) :
    (⨅ v : V, ⨆ μ : W, (hilbertAugLag J B g β v μ : EReal)) =
        (hilbertAugLag J B g β u lam : EReal) ∧
      (hilbertAugLag J B g β u lam : EReal) = ⨆ μ : W, dualObjective J B g β μ := by
  refine ⟨?_, ?_⟩
  · rw [iInf_iSup_hilbertAugLag_ereal, h.isVariationalSol.iInf_ereal_eq, h.hilbertAugLag_eq]
  · rw [h.hilbertAugLag_eq, ← h.dualObjective_eq]
    exact le_antisymm (le_iSup (dualObjective J B g β) lam) (iSup_le h.le_dualObjective)

/-- Increasing the penalty parameter `β₁ ≤ β₂` preserves every saddle point `(u, lam)`. -/
theorem IsAugSaddlePoint.mono_penalty {J : V → ℝ} {B : V →L[ℝ] W} {g : W} {β₁ β₂ : ℝ}
    (hβ : β₁ ≤ β₂) {u : V} {lam : W} (h : IsAugSaddlePoint J B g β₁ u lam) :
    IsAugSaddlePoint J B g β₂ u lam := by
  intro v μ
  have hu : u ∈ feasibleSet B g := h.mem_feasibleSet
  refine ⟨?_, ?_⟩
  · rw [hilbertAugLag_eq_of_mem_feasibleSet hu μ, hilbertAugLag_eq_of_mem_feasibleSet hu lam]
  · calc
      hilbertAugLag J B g β₂ u lam = J u := hilbertAugLag_eq_of_mem_feasibleSet hu lam
      _ = hilbertAugLag J B g β₁ u lam := h.hilbertAugLag_eq.symm
      _ ≤ hilbertAugLag J B g β₁ v lam := (h v lam).2
      _ ≤ hilbertAugLag J B g β₂ v lam := hilbertAugLag_mono_penalty hβ v lam

end AugmentedLagrangianDuality

/-! ### Quadratic variational functional and Ciarlet's saddle-point theorem -/

private lemma eq_zero_of_forall_mul_add_sq_nonneg {d c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t * d + t ^ 2 * c) : d = 0 := by
  by_contra hd
  let M : ℝ := |c| + 1
  have hM_pos : 0 < M := by positivity
  have hc_le : c ≤ M := (le_abs_self c).trans (by dsimp only [M]; linarith)
  have ht := h (-d / (2 * M))
  have hmul : (-d / (2 * M)) ^ 2 * c ≤ (-d / (2 * M)) ^ 2 * M :=
    mul_le_mul_of_nonneg_left hc_le (sq_nonneg _)
  have hsimp : (-d / (2 * M)) * d + (-d / (2 * M)) ^ 2 * M = -(d ^ 2 / (4 * M)) := by
    field_simp [hM_pos.ne']; ring
  have hd_pos : 0 < d ^ 2 / (4 * M) := by positivity
  linarith

section QuadNormed
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Quadratic Ritz energy functional `J(v) = (1 / 2) * a v v - ℓ v`. -/
def quadFunctional (a : V →L[ℝ] V →L[ℝ] ℝ) (ℓ : V →L[ℝ] ℝ) (v : V) : ℝ :=
  (1 / 2) * a v v - ℓ v

/-- Definitional expansion of `quadFunctional`. -/
theorem quadFunctional_def (a : V →L[ℝ] V →L[ℝ] ℝ) (ℓ : V →L[ℝ] ℝ) :
    quadFunctional a ℓ = fun v ↦ (1 / 2) * a v v - ℓ v := by rfl

@[simp, grind =]
theorem quadFunctional_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (ℓ : V →L[ℝ] ℝ) (v : V) :
    quadFunctional a ℓ v = (1 / 2) * a v v - ℓ v := by rfl

/-- Exact second-order Taylor expansion of `quadFunctional a ℓ` when `a` is symmetric. -/
theorem quadFunctional_add_of_symm {a : V →L[ℝ] V →L[ℝ] ℝ}
    (hsym : ∀ u v : V, a u v = a v u) (ℓ : V →L[ℝ] ℝ) (u w : V) :
    quadFunctional a ℓ (u + w) - quadFunctional a ℓ u = a u w - ℓ w + (1 / 2) * a w w := by
  simp only [quadFunctional_apply, map_add, add_apply, hsym w u]; ring

/-- Fréchet derivative of `quadFunctional a ℓ` at `u : V` for symmetric `a`. -/
theorem hasFDerivAt_quadFunctional {a : V →L[ℝ] V →L[ℝ] ℝ}
    (hsym : ∀ u v : V, a u v = a v u) (ℓ : V →L[ℝ] ℝ) (u : V) :
    HasFDerivAt (quadFunctional a ℓ) (a u - ℓ) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : (fun w ↦ quadFunctional a ℓ (u + w) - quadFunctional a ℓ u - (a u - ℓ) w) =
      fun w ↦ (1 / 2) * a w w := by
    ext w; rw [quadFunctional_add_of_symm hsym ℓ u w, sub_apply]; ring
  rw [hrem, Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := (1 / 2) * ‖a‖ + 1
  have hM_pos : 0 < M := by positivity
  refine Metric.eventually_nhds_iff.mpr ⟨ε / M, by positivity, fun w hw ↦ ?_⟩
  rw [dist_zero_right] at hw
  have hw_le : ‖w‖ ≤ ε / M := hw.le
  have hM_ge : (1 / 2) * ‖a‖ ≤ M := by dsimp only [M]; linarith
  calc
    ‖(1 / 2) * a w w‖ = (1 / 2) * ‖a w w‖ := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (1 / 2) * (‖a‖ * ‖w‖ * ‖w‖) := by gcongr; exact a.le_opNorm₂ w w
    _ = ((1 / 2) * ‖a‖) * ‖w‖ ^ 2 := by ring
    _ ≤ M * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hM_ge (sq_nonneg _)
    _ = (M * ‖w‖) * ‖w‖ := by ring
    _ ≤ (M * (ε / M)) * ‖w‖ := by gcongr
    _ = ε * ‖w‖ := by rw [mul_div_cancel₀ _ hM_pos.ne']

end QuadNormed

section QuadConstrainedNormed
variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Euler--Lagrange characterization of constrained quadratic minimization: for symmetric `a`
nonnegative on `B.ker`, `IsVariationalSol (quadFunctional a ℓ) B g u` holds iff
`u ∈ feasibleSet B g` and `∀ w ∈ B.ker, a u w = ℓ w`. -/
theorem isVariationalSol_quadFunctional_iff {a : V →L[ℝ] V →L[ℝ] ℝ} {ℓ : V →L[ℝ] ℝ}
    {B : V →L[ℝ] W} {g : W} (hsym : ∀ u v : V, a u v = a v u)
    (hpos₀ : ∀ w ∈ B.ker, 0 ≤ a w w) {u : V} :
    IsVariationalSol (quadFunctional a ℓ) B g u ↔
      u ∈ feasibleSet B g ∧ ∀ w ∈ B.ker, a u w = ℓ w := by
  simp only [isVariationalSol_iff, isMinOn_iff]
  refine ⟨fun ⟨hu, hmin⟩ ↦ ⟨hu, fun w hw ↦ ?_⟩, fun ⟨hu, hEL⟩ ↦ ⟨hu, fun v hv ↦ ?_⟩⟩
  · refine sub_eq_zero.mp (eq_zero_of_forall_mul_add_sq_nonneg (c := (1 / 2) * a w w) fun t ↦ ?_)
    have hfeas : u + t • w ∈ feasibleSet B g := by
      rw [mem_feasibleSet_sub_iff_mem_ker hu, add_sub_cancel_left]
      exact Submodule.smul_mem _ t hw
    have hle : 0 ≤ quadFunctional a ℓ (u + t • w) - quadFunctional a ℓ u :=
      sub_nonneg.mpr (hmin (u + t • w) hfeas)
    have hexp := quadFunctional_add_of_symm hsym ℓ u (t • w)
    have hquad : a u (t • w) - ℓ (t • w) + 1 / 2 * a (t • w) (t • w) =
        t * (a u w - ℓ w) + t ^ 2 * ((1 / 2) * a w w) := by
      simp only [map_smul, smul_apply, smul_eq_mul]; ring
    linarith
  · have hw : v - u ∈ B.ker := (mem_feasibleSet_sub_iff_mem_ker hu).mp hv
    have hexp := quadFunctional_add_of_symm hsym ℓ u (v - u)
    rw [add_sub_cancel] at hexp
    linarith [sub_eq_zero.mpr (hEL (v - u) hw), hpos₀ (v - u) hw]

/-- Under zero-trace coercivity `IsCoercive (ContinuousLinearMap.zeroTraceForm a B)`, a feasible
element `u ∈ feasibleSet B g` solves `IsVariationalSol (quadFunctional a ℓ) B g u` iff
`∀ w ∈ B.ker, a u w = ℓ w`. -/
theorem isVariationalSol_quadFunctional_iff_of_isCoercive {a : V →L[ℝ] V →L[ℝ] ℝ}
    {ℓ : V →L[ℝ] ℝ} {B : V →L[ℝ] W} {g : W} (hsym : ∀ u v : V, a u v = a v u)
    (ha₀ : IsCoercive (ContinuousLinearMap.zeroTraceForm a B))
    {u : V} (hu : u ∈ feasibleSet B g) :
    IsVariationalSol (quadFunctional a ℓ) B g u ↔ ∀ w ∈ B.ker, a u w = ℓ w := by
  rw [isVariationalSol_quadFunctional_iff hsym (fun w hw ↦ ha₀.apply_self_nonneg ⟨w, hw⟩)]
  exact and_iff_right hu

end QuadConstrainedNormed

section QuadConstrainedHilbert
variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Constrained Lax--Milgram variational solvability**: on a real Hilbert space `V`, if `a` is
symmetric, `ContinuousLinearMap.zeroTraceForm a B` is coercive on `B.ker`, and `feasibleSet B g`
is nonempty, then there exists a unique `u : V` solving
`IsVariationalSol (quadFunctional a ℓ) B g u`. -/
theorem existsUnique_isVariationalSol_quadFunctional {a : V →L[ℝ] V →L[ℝ] ℝ} {ℓ : V →L[ℝ] ℝ}
    {B : V →L[ℝ] W} {g : W} (hsym : ∀ u v : V, a u v = a v u)
    (ha₀ : IsCoercive (ContinuousLinearMap.zeroTraceForm a B))
    (hne : (feasibleSet B g).Nonempty) :
    ∃! u : V, IsVariationalSol (quadFunctional a ℓ) B g u := by
  obtain ⟨v₀, hv₀⟩ := hne
  have hpos₀ : ∀ w ∈ B.ker, 0 ≤ a w w := fun w hw ↦ ha₀.apply_self_nonneg ⟨w, hw⟩
  let rhs : StrongDual ℝ B.ker := (ℓ - a v₀).comp B.ker.subtypeL
  let u₀ : B.ker := ha₀.solutionOfFunctional rhs
  let u : V := v₀ + (u₀ : V)
  have hu_feas : u ∈ feasibleSet B g := by
    rw [mem_feasibleSet_sub_iff_mem_ker hv₀]; simp [u]
  have hu_sol : IsVariationalSol (quadFunctional a ℓ) B g u := by
    rw [isVariationalSol_quadFunctional_iff_of_isCoercive hsym ha₀ hu_feas]
    intro w hw
    have hsol := ha₀.apply_solutionOfFunctional_eq rhs ⟨w, hw⟩
    simp only [ContinuousLinearMap.zeroTraceForm_apply, rhs, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, sub_apply] at hsol
    have hadd : a u w = a v₀ w + a (u₀ : V) w := by simp [u, map_add, add_apply]
    linarith
  refine ⟨u, hu_sol, fun u' hu' ↦ ?_⟩
  rw [isVariationalSol_quadFunctional_iff hsym hpos₀] at hu_sol hu'
  have hz_mem : u' - u ∈ B.ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
      mem_feasibleSet_iff.mp hu'.1, mem_feasibleSet_iff.mp hu_sol.1, sub_self]
  let z : B.ker := ⟨u' - u, hz_mem⟩
  have haz : a (z : V) (z : V) = 0 := by
    calc
      a (z : V) (z : V) = a u' (z : V) - a u (z : V) := by
        change (a (u' - u)) (z : V) = _; rw [a.map_sub, sub_apply]
      _ = 0 := by rw [hu'.2 (z : V) z.2, hu_sol.2 (z : V) z.2, sub_self]
  rcases ha₀ with ⟨c₀, hc₀, hcoer⟩
  have hle : c₀ * ‖z‖ * ‖z‖ ≤ 0 := by
    simpa [ContinuousLinearMap.zeroTraceForm_apply, haz] using hcoer z
  have hz_norm : ‖z‖ = 0 := by
    by_contra hne_z
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hne_z)
    linarith [mul_pos (mul_pos hc₀ hpos) hpos]
  exact sub_eq_zero.mp (congrArg Subtype.val (norm_eq_zero.mp hz_norm))

end QuadConstrainedHilbert

section QuadSaddleNormed
variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- First-order Green-flux identity for any saddle point `(u, lam)` of `quadFunctional a ℓ`. -/
theorem IsAugSaddlePoint.quadFunctional_flux_eq {a : V →L[ℝ] V →L[ℝ] ℝ} {ℓ : V →L[ℝ] ℝ}
    {B : V →L[ℝ] W} {g : W} {β : ℝ} (hsym : ∀ u v : V, a u v = a v u)
    {u : V} {lam : W} (h : IsAugSaddlePoint (quadFunctional a ℓ) B g β u lam) (w : V) :
    a u w - ℓ w = ⟪lam, B w⟫_ℝ := by
  have hu : B u = g := h.mem_feasibleSet
  refine sub_eq_zero.mp (eq_zero_of_forall_mul_add_sq_nonneg
    (c := (1 / 2) * a w w + (β / 2) * ‖B w‖ ^ 2) fun t ↦ ?_)
  have hle : 0 ≤ hilbertAugLag (quadFunctional a ℓ) B g β (u + t • w) lam -
      quadFunctional a ℓ u := by
    have h₂ := (h (u + t • w) lam).2; rw [h.hilbertAugLag_eq] at h₂; linarith
  have hBw : B (u + t • w) - g = t • B w := by rw [map_add, map_smul, hu, add_sub_cancel_left]
  have hnorm : ‖t • B w‖ ^ 2 = t ^ 2 * ‖B w‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hilbertAugLag_def, hBw, inner_smul_right, hnorm] at hle
  have hquad : quadFunctional a ℓ (u + t • w) - quadFunctional a ℓ u =
      t * (a u w - ℓ w) + t ^ 2 * ((1 / 2) * a w w) := by
    rw [quadFunctional_add_of_symm hsym ℓ u (t • w)]
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  linarith

/-- **Green-flux saddle-point criterion**: for symmetric nonnegative `a` and `0 ≤ β`, `(u, lam)`
is a saddle point of `quadFunctional a ℓ` iff `B u = g ∧ ∀ w : V, a u w - ℓ w = ⟪lam, B w⟫_ℝ`. -/
theorem isAugSaddlePoint_quadFunctional_iff_flux {a : V →L[ℝ] V →L[ℝ] ℝ} {ℓ : V →L[ℝ] ℝ}
    {B : V →L[ℝ] W} {g : W} (hsym : ∀ u v : V, a u v = a v u)
    (hpos : ∀ w : V, 0 ≤ a w w) {β : ℝ} (hβ : 0 ≤ β) {u : V} {lam : W} :
    IsAugSaddlePoint (quadFunctional a ℓ) B g β u lam ↔
      B u = g ∧ ∀ w : V, a u w - ℓ w = ⟪lam, B w⟫_ℝ := by
  refine ⟨fun h ↦ ⟨h.mem_feasibleSet, h.quadFunctional_flux_eq hsym⟩, fun ⟨hu, hflux⟩ v μ ↦ ?_⟩
  have hu_mem : u ∈ feasibleSet B g := hu
  refine ⟨?_, ?_⟩
  · rw [hilbertAugLag_eq_of_mem_feasibleSet hu_mem μ,
      hilbertAugLag_eq_of_mem_feasibleSet hu_mem lam]
  · rw [hilbertAugLag_eq_of_mem_feasibleSet hu_mem lam, hilbertAugLag_def]
    let w : V := v - u
    have hBw : B v - g = B w := by simp [w, map_sub, hu]
    have hexp := quadFunctional_add_of_symm hsym ℓ u w
    rw [add_sub_cancel] at hexp
    have hpen_nn : 0 ≤ (β / 2) * ‖B w‖ ^ 2 := by positivity
    rw [hBw]; linarith [hflux w, hpos w]

/-- **Saddle-point uniqueness under dense boundary range**: if `a` is symmetric and strictly
positive on nonzero vectors of `B.ker` and `B` has dense range in `W`, then at most one pair
`(u, lam) : V × W` satisfies `IsAugSaddlePoint (quadFunctional a ℓ) B g β u lam`. -/
theorem IsAugSaddlePoint.unique_quadFunctional_of_denseRange {a : V →L[ℝ] V →L[ℝ] ℝ}
    {ℓ : V →L[ℝ] ℝ} {B : V →L[ℝ] W} {g : W} {β : ℝ}
    (hsym : ∀ u v : V, a u v = a v u)
    (hpos_ker : ∀ w ∈ B.ker, w ≠ 0 → 0 < a w w)
    (hdense : DenseRange B) {p₁ p₂ : V × W}
    (hp₁ : IsAugSaddlePoint (quadFunctional a ℓ) B g β p₁.1 p₁.2)
    (hp₂ : IsAugSaddlePoint (quadFunctional a ℓ) B g β p₂.1 p₂.2) :
    p₁ = p₂ := by
  rcases p₁ with ⟨u₁, lam₁⟩; rcases p₂ with ⟨u₂, lam₂⟩
  have hu₁ : B u₁ = g := hp₁.mem_feasibleSet
  have hu₂ : B u₂ = g := hp₂.mem_feasibleSet
  have hf₁ := hp₁.quadFunctional_flux_eq hsym
  have hf₂ := hp₂.quadFunctional_flux_eq hsym
  have hu_eq : u₁ = u₂ := by
    by_contra hne
    have hz_ne : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
    have hz_ker : u₁ - u₂ ∈ B.ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hu₁, hu₂, sub_self]
    have hB0 : B (u₁ - u₂) = 0 := hz_ker
    have h₁ := hf₁ (u₁ - u₂); have h₂ := hf₂ (u₁ - u₂)
    rw [hB0, inner_zero_right] at h₁ h₂
    have haz : a (u₁ - u₂) (u₁ - u₂) = 0 := by
      rw [a.map_sub, sub_apply]; dsimp only at h₁ h₂; linarith
    linarith [hpos_ker (u₁ - u₂) hz_ker hz_ne]
  subst hu_eq
  have hlam_eq : lam₁ = lam₂ := by
    let φ : W →L[ℝ] ℝ := innerSL ℝ (lam₁ - lam₂)
    have hφ_range : ∀ w : V, φ (B w) = 0 := fun w ↦ by
      simp only [φ, innerSL_apply_apply, inner_sub_left]; dsimp only at hf₁ hf₂
      rw [← hf₁ w, ← hf₂ w, sub_self]
    have heq : φ = 0 := ContinuousLinearMap.ext fun z ↦
      DenseRange.induction_on hdense z (isClosed_eq φ.continuous continuous_const) hφ_range
    have hself : ⟪lam₁ - lam₂, lam₁ - lam₂⟫_ℝ = 0 := DFunLike.congr_fun heq (lam₁ - lam₂)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  exact Prod.ext rfl hlam_eq

end QuadSaddleNormed

section QuadSaddleHilbert
variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- **Ciarlet's saddle-point existence and uniqueness theorem**: on real Hilbert spaces `V` and
`W`, if `B : V →L[ℝ] W` is surjective, `a` is symmetric and nonnegative on `V`, and
`ContinuousLinearMap.zeroTraceForm a B` is coercive on `B.ker`, then for every forcing
`ℓ : V →L[ℝ] ℝ`, boundary datum `g : W`, and positive penalty `0 < β`, there exists a unique
saddle point `(u, lam) : V × W` of `hilbertAugLag (quadFunctional a ℓ) B g β`. -/
theorem existsUnique_isAugSaddlePoint_quadFunctional {a : V →L[ℝ] V →L[ℝ] ℝ} {B : V →L[ℝ] W}
    (hB : Function.Surjective B) (hsym : ∀ u v : V, a u v = a v u)
    (hpos : ∀ w : V, 0 ≤ a w w)
    (ha₀ : IsCoercive (ContinuousLinearMap.zeroTraceForm a B))
    (ℓ : V →L[ℝ] ℝ) (g : W) {β : ℝ} (hβ : 0 < β) :
    ∃! p : V × W, IsAugSaddlePoint (quadFunctional a ℓ) B g β p.1 p.2 := by
  obtain ⟨u, hu_sol, -⟩ := existsUnique_isVariationalSol_quadFunctional (g := g) hsym ha₀ (hB g)
  have hu_feas : B u = g := hu_sol.1
  have hu_EL : ∀ w ∈ B.ker, a u w = ℓ w :=
    (isVariationalSol_quadFunctional_iff_of_isCoercive hsym ha₀ hu_sol.1).mp hu_sol
  let F : StrongDual ℝ V := a u - ℓ
  let H : W →L[ℝ] V := ha₀.harmonicLift hB
  let lam : W := (InnerProductSpace.toDual ℝ W).symm (F.comp H)
  have hflux : ∀ w : V, a u w - ℓ w = ⟪lam, B w⟫_ℝ := fun w ↦ by
    have hker : w - H (B w) ∈ B.ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
        ha₀.trace_harmonicLift hB (B w), sub_self]
    have hF_zero : F (w - H (B w)) = 0 := by
      simp only [F, sub_apply, sub_eq_zero]; exact hu_EL (w - H (B w)) hker
    have hF_eq : F w = F (H (B w)) := sub_eq_zero.mp (by rw [← map_sub]; exact hF_zero)
    have hriesz : ⟪lam, B w⟫_ℝ = (F.comp H) (B w) := InnerProductSpace.toDual_symm_apply
    rw [ContinuousLinearMap.comp_apply, ← hF_eq] at hriesz
    exact hriesz.symm
  have hsaddle : IsAugSaddlePoint (quadFunctional a ℓ) B g β u lam :=
    (isAugSaddlePoint_quadFunctional_iff_flux hsym hpos hβ.le).mpr ⟨hu_feas, hflux⟩
  have hpos_ker : ∀ w ∈ B.ker, w ≠ 0 → 0 < a w w := by
    rcases ha₀ with ⟨c₀, hc₀, hcoer⟩
    intro w hw hw_ne
    have hnw : 0 < ‖(⟨w, hw⟩ : B.ker)‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mp hw_ne)
    exact lt_of_lt_of_le (mul_pos (mul_pos hc₀ hnw) hnw) (hcoer ⟨w, hw⟩)
  exact ⟨(u, lam), hsaddle, fun p hp ↦
    hp.unique_quadFunctional_of_denseRange hsym hpos_ker hB.denseRange hsaddle⟩

end QuadSaddleHilbert

/-! ### Inexact augmented Lagrangian rollout and dual least-squares projection -/

section PenaltySchedule

/-- Geometric penalty schedule `β_k = α ^ k * β₀` of Algorithm 1. -/
def almPenaltySchedule (β₀ α : ℝ) (k : ℕ) : ℝ := α ^ k * β₀

/-- Definitional expansion of `almPenaltySchedule`. -/
theorem almPenaltySchedule_def (β₀ α : ℝ) (k : ℕ) : almPenaltySchedule β₀ α k = α ^ k * β₀ := by rfl

@[simp, grind =]
theorem almPenaltySchedule_zero (β₀ α : ℝ) : almPenaltySchedule β₀ α 0 = β₀ := by
  simp [almPenaltySchedule_def]

@[simp, grind =]
theorem almPenaltySchedule_succ (β₀ α : ℝ) (k : ℕ) :
    almPenaltySchedule β₀ α (k + 1) = α * almPenaltySchedule β₀ α k := by
  rw [almPenaltySchedule_def, almPenaltySchedule_def, pow_succ']; ring

/-- Strict positivity of `almPenaltySchedule β₀ α k` when `0 < β₀` and `0 < α`. -/
theorem almPenaltySchedule_pos {β₀ α : ℝ} (hβ₀ : 0 < β₀) (hα : 0 < α) (k : ℕ) :
    0 < almPenaltySchedule β₀ α k := by rw [almPenaltySchedule_def]; positivity

/-- Monotonicity of `almPenaltySchedule β₀ α` when `0 ≤ β₀` and `1 ≤ α`. -/
theorem monotone_almPenaltySchedule {β₀ α : ℝ} (hβ₀ : 0 ≤ β₀) (hα : 1 ≤ α) :
    Monotone (almPenaltySchedule β₀ α) := fun _ _ hmn ↦ by
  rw [almPenaltySchedule_def, almPenaltySchedule_def]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hα hmn) hβ₀

end PenaltySchedule

private lemma isMinOn_norm_sub_sq_univ_iff {W : Type*} [NormedAddCommGroup W] {z ν : W} :
    IsMinOn (fun ν' : W ↦ ‖ν' - z‖ ^ 2) Set.univ ν ↔ ν = z := by
  rw [isMinOn_iff]
  refine ⟨fun h ↦ ?_, fun h ν' _ ↦ ?_⟩
  · have hle : ‖ν - z‖ ^ 2 ≤ ‖z - z‖ ^ 2 := h z (Set.mem_univ z)
    rw [sub_self, norm_zero, zero_pow two_ne_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))
  · rw [h, sub_self, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _

private lemma norm_sub_sq_eq_add_starProjection {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (K : Submodule ℝ W) [CompleteSpace K]
    (z : W) {ν : W} (hν : ν ∈ K) :
    ‖ν - z‖ ^ 2 = ‖K.starProjection z - z‖ ^ 2 + ‖ν - K.starProjection z‖ ^ 2 := by
  let p : W := K.starProjection z
  have horth : ⟪ν - p, z - p⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact K.starProjection_inner_eq_zero z (ν - p) (K.sub_mem hν (K.starProjection_apply_mem z))
  have hsplit : ν - z = (ν - p) - (z - p) := by abel
  rw [hsplit, norm_sub_sq_real, horth, norm_sub_rev z p]; ring

private lemma isMinOn_norm_sub_sq_submodule_iff {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (K : Submodule ℝ W) [CompleteSpace K]
    {z ν : W} :
    (ν ∈ K ∧ IsMinOn (fun ν' : W ↦ ‖ν' - z‖ ^ 2) (K : Set W) ν) ↔
      ν = K.starProjection z := by
  rw [isMinOn_iff]
  refine ⟨fun ⟨hν, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hle : ‖ν - z‖ ^ 2 ≤ ‖K.starProjection z - z‖ ^ 2 :=
      hmin (K.starProjection z) (K.starProjection_apply_mem z)
    rw [norm_sub_sq_eq_add_starProjection K z hν] at hle
    exact sub_eq_zero.mp
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))
  · subst h
    refine ⟨K.starProjection_apply_mem z, fun ν' hν' ↦ ?_⟩
    rw [norm_sub_sq_eq_add_starProjection K z hν']
    linarith [sq_nonneg ‖ν' - K.starProjection z‖]

section DualUpdateNormed
variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Dual multiplier update `μ - β • (B v - g)` from step `(⋆)` of Algorithm 1. -/
def almDualUpdate (B : V →L[ℝ] W) (g : W) (β : ℝ) (μ : W) (v : V) : W :=
  μ - β • (B v - g)

/-- Definitional expansion of `almDualUpdate`. -/
theorem almDualUpdate_def (B : V →L[ℝ] W) (g : W) (β : ℝ) (μ : W) :
    almDualUpdate B g β μ = fun v ↦ μ - β • (B v - g) := by rfl

@[simp, grind =]
theorem almDualUpdate_apply (B : V →L[ℝ] W) (g : W) (β : ℝ) (μ : W) (v : V) :
    almDualUpdate B g β μ v = μ - β • (B v - g) := by rfl

/-- Literal dual least-squares functional `‖ν - μ - β • (B v - g)‖ ^ 2` from Eq. (3.1). -/
def paperDualLS (B : V →L[ℝ] W) (g : W) (β : ℝ) (ν μ : W) (v : V) : ℝ :=
  ‖ν - μ - β • (B v - g)‖ ^ 2

/-- Definitional expansion of `paperDualLS`. -/
theorem paperDualLS_def (B : V →L[ℝ] W) (g : W) (β : ℝ) (ν μ : W) :
    paperDualLS B g β ν μ = fun v ↦ ‖ν - μ - β • (B v - g)‖ ^ 2 := by rfl

@[simp, grind =]
theorem paperDualLS_apply (B : V →L[ℝ] W) (g : W) (β : ℝ) (ν μ : W) (v : V) :
    paperDualLS B g β ν μ v = ‖ν - μ - β • (B v - g)‖ ^ 2 := by rfl

/-- Parenthesized dual least-squares functional `‖ν - almDualUpdate B g β μ v‖ ^ 2`. -/
def repairedDualLS (B : V →L[ℝ] W) (g : W) (β : ℝ) (ν μ : W) (v : V) : ℝ :=
  ‖ν - almDualUpdate B g β μ v‖ ^ 2

/-- Definitional expansion of `repairedDualLS`. -/
theorem repairedDualLS_def (B : V →L[ℝ] W) (g : W) (β : ℝ) (ν μ : W) :
    repairedDualLS B g β ν μ = fun v ↦ ‖ν - almDualUpdate B g β μ v‖ ^ 2 := by rfl

@[simp, grind =]
theorem repairedDualLS_apply (B : V →L[ℝ] W) (g : W) (β : ℝ) (ν μ : W) (v : V) :
    repairedDualLS B g β ν μ v = ‖ν - almDualUpdate B g β μ v‖ ^ 2 := by rfl

/-- Expanded form `‖ν - μ + β • (B v - g)‖ ^ 2` of `repairedDualLS`. -/
theorem repairedDualLS_eq_norm_add_sq (B : V →L[ℝ] W) (g : W) (β : ℝ) (ν μ : W) (v : V) :
    repairedDualLS B g β ν μ v = ‖ν - μ + β • (B v - g)‖ ^ 2 := by
  rw [repairedDualLS_apply, almDualUpdate_apply]; congr 2; abel

/-- Minimizing `repairedDualLS` over `W` recovers `almDualUpdate B g β μ v` uniquely. -/
theorem isMinOn_repairedDualLS_univ_iff (B : V →L[ℝ] W) (g : W) (β : ℝ) (ν μ : W) (v : V) :
    IsMinOn (fun ν' ↦ repairedDualLS B g β ν' μ v) Set.univ ν ↔ ν = almDualUpdate B g β μ v :=
  isMinOn_norm_sub_sq_univ_iff

/-- Minimizing `paperDualLS` over `W` yields `μ + β • (B v - g)` rather than `almDualUpdate`. -/
theorem isMinOn_paperDualLS_univ_iff (B : V →L[ℝ] W) (g : W) (β : ℝ) (ν μ : W) (v : V) :
    IsMinOn (fun ν' ↦ paperDualLS B g β ν' μ v) Set.univ ν ↔ ν = μ + β • (B v - g) := by
  have hfun : (fun ν' ↦ paperDualLS B g β ν' μ v) =
      fun ν' ↦ ‖ν' - (μ + β • (B v - g))‖ ^ 2 := by ext ν'; rw [paperDualLS_apply, sub_sub]
  rw [hfun]
  exact isMinOn_norm_sub_sq_univ_iff

/-- Whenever `β ≠ 0` and `B v ≠ g`, `μ + β • (B v - g) ≠ almDualUpdate B g β μ v`. -/
theorem paperDualLS_minimizer_ne_almDualUpdate {B : V →L[ℝ] W} {g : W} {β : ℝ}
    (hβ : β ≠ 0) {v : V} (hfeas : B v ≠ g) (μ : W) :
    μ + β • (B v - g) ≠ almDualUpdate B g β μ v := by
  rw [almDualUpdate_apply]
  intro heq
  have htwo : (2 * β) • (B v - g) = 0 := by
    have h0 : (μ + β • (B v - g)) - (μ - β • (B v - g)) = 0 := sub_eq_zero.mpr heq
    have h1 : (μ + β • (B v - g)) - (μ - β • (B v - g)) = (2 * β) • (B v - g) := by
      rw [two_mul, add_smul]; abel
    rwa [h1] at h0
  rcases smul_eq_zero.mp htwo with h2β | hsub
  · exact mul_ne_zero two_ne_zero hβ h2β
  · exact hfeas (sub_eq_zero.mp hsub)

end DualUpdateNormed

section DualUpdateInner
variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **Subspace orthogonal projection of `repairedDualLS`**: over a complete subspace
`K : Submodule ℝ W`, `ν` belongs to `K` and minimizes `repairedDualLS` on `K` iff
`ν = K.starProjection (almDualUpdate B g β μ v)`. -/
theorem isMinOn_repairedDualLS_submodule_iff (B : V →L[ℝ] W) (g : W) (β : ℝ)
    (K : Submodule ℝ W) [CompleteSpace K] (ν μ : W) (v : V) :
    (ν ∈ K ∧ IsMinOn (fun ν' ↦ repairedDualLS B g β ν' μ v) (K : Set W) ν) ↔
      ν = K.starProjection (almDualUpdate B g β μ v) :=
  isMinOn_norm_sub_sq_submodule_iff K

/-- **Inexact Hilbert-space augmented Lagrangian rollout** (Algorithm 1). -/
def IsInexactALMRollout (J : V → ℝ) (B : V →L[ℝ] W) (g : W)
    (β₀ α : ℝ) (τ : ℕ → ℝ) (v : ℕ → V) (μ : ℕ → W) : Prop :=
  ∀ k : ℕ,
    μ (k + 1) = almDualUpdate B g (almPenaltySchedule β₀ α k) (μ k) (v k) ∧
      ∃ dL : V →L[ℝ] ℝ,
        HasFDerivAt (fun w ↦ hilbertAugLag J B g (almPenaltySchedule β₀ α k) w (μ (k + 1)))
          dL (v (k + 1)) ∧ ‖dL‖ ≤ τ k

/-- Definitional expansion of `IsInexactALMRollout`. -/
theorem isInexactALMRollout_def (J : V → ℝ) (B : V →L[ℝ] W) (g : W)
    (β₀ α : ℝ) (τ : ℕ → ℝ) (v : ℕ → V) (μ : ℕ → W) :
    IsInexactALMRollout J B g β₀ α τ v μ =
      ∀ k : ℕ,
        μ (k + 1) = almDualUpdate B g (almPenaltySchedule β₀ α k) (μ k) (v k) ∧
          ∃ dL : V →L[ℝ] ℝ,
            HasFDerivAt (fun w ↦ hilbertAugLag J B g (almPenaltySchedule β₀ α k) w (μ (k + 1)))
              dL (v (k + 1)) ∧ ‖dL‖ ≤ τ k := by rfl

@[simp, grind =]
theorem isInexactALMRollout_iff {J : V → ℝ} {B : V →L[ℝ] W} {g : W}
    {β₀ α : ℝ} {τ : ℕ → ℝ} {v : ℕ → V} {μ : ℕ → W} :
    IsInexactALMRollout J B g β₀ α τ v μ ↔
      ∀ k : ℕ,
        μ (k + 1) = almDualUpdate B g (almPenaltySchedule β₀ α k) (μ k) (v k) ∧
          ∃ dL : V →L[ℝ] ℝ,
            HasFDerivAt (fun w ↦ hilbertAugLag J B g (almPenaltySchedule β₀ α k) w (μ (k + 1)))
              dL (v (k + 1)) ∧ ‖dL‖ ≤ τ k := by exact Iff.rfl

end DualUpdateInner

/-! ### Explicit scalar convergence-versus-divergence benchmark (`V = W = ℝ`) -/

section ScalarBenchmark

/-- Scalar quadratic energy `J(v) = v ^ 2 / 2` on `ℝ` for the `B = id`, `g = 1` benchmark. -/
def scalarQuadEnergy (v : ℝ) : ℝ := v ^ 2 / 2

/-- Definitional expansion of `scalarQuadEnergy`. -/
theorem scalarQuadEnergy_def : scalarQuadEnergy = fun v : ℝ ↦ v ^ 2 / 2 := by rfl

@[simp, grind =]
theorem scalarQuadEnergy_apply (v : ℝ) : scalarQuadEnergy v = v ^ 2 / 2 := by rfl

/-- Explicit polynomial formula for `hilbertAugLag scalarQuadEnergy (.id ℝ ℝ) 1 β w μ`. -/
theorem hilbertAugLag_scalarQuadEnergy (β w μ : ℝ) :
    hilbertAugLag scalarQuadEnergy (.id ℝ ℝ) 1 β w μ =
      w ^ 2 / 2 - μ * (w - 1) + (β / 2) * (w - 1) ^ 2 := by
  rw [hilbertAugLag_def, scalarQuadEnergy_apply]
  simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply, RCLike.conj_to_real,
    Real.norm_eq_abs, sq_abs]
  ring

/-- Exact primal minimizer characterization on `V = W = ℝ`: for `0 < β`, `v` minimizes
`w ↦ hilbertAugLag scalarQuadEnergy (.id ℝ ℝ) 1 β w μ` over `ℝ` iff `v = (μ + β) / (1 + β)`. -/
theorem isMinOn_scalarQuadEnergy_augLag_univ_iff {β : ℝ} (hβ : 0 < β) (μ v : ℝ) :
    IsMinOn (fun w : ℝ ↦ hilbertAugLag scalarQuadEnergy (.id ℝ ℝ) 1 β w μ) Set.univ v ↔
      v = (μ + β) / (1 + β) := by
  rw [isMinOn_iff]
  let vStar : ℝ := (μ + β) / (1 + β)
  have h1β : 0 < 1 + β := by linarith
  have hsq_id : ∀ w : ℝ,
      hilbertAugLag scalarQuadEnergy (.id ℝ ℝ) 1 β w μ -
        hilbertAugLag scalarQuadEnergy (.id ℝ ℝ) 1 β vStar μ =
        ((1 + β) / 2) * (w - vStar) ^ 2 := fun w ↦ by
    rw [hilbertAugLag_scalarQuadEnergy, hilbertAugLag_scalarQuadEnergy]
    dsimp only [vStar]; field_simp [h1β.ne']; ring
  refine ⟨fun hmin ↦ ?_, fun hv w _ ↦ ?_⟩
  · have hle := hmin vStar (Set.mem_univ vStar)
    have h0 : ((1 + β) / 2) * (v - vStar) ^ 2 ≤ 0 := by linarith [hsq_id v]
    have hsq0 : (v - vStar) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h0 (by positivity)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
  · subst hv
    have hnn : 0 ≤ ((1 + β) / 2) * (w - vStar) ^ 2 := by positivity
    linarith [hsq_id w]

/-- Exact alternating rollout `(v_k, μ_k)` from `(0, 0)` using `repairedDualLS`
(`μ_{k+1} = μ_k - β * (v_k - 1)`) and exact primal minimization
(`v_{k+1} = (μ_{k+1} + β) / (1 + β)`). -/
def repairedScalarIter (β : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | k + 1 =>
      let μ' := (repairedScalarIter β k).2 - β * ((repairedScalarIter β k).1 - 1)
      ((μ' + β) / (1 + β), μ')

@[simp, grind =]
theorem repairedScalarIter_zero (β : ℝ) : repairedScalarIter β 0 = (0, 0) := by rfl

@[simp, grind =]
theorem repairedScalarIter_succ_snd (β : ℝ) (k : ℕ) :
    (repairedScalarIter β (k + 1)).2 =
      (repairedScalarIter β k).2 - β * ((repairedScalarIter β k).1 - 1) := by rfl

@[simp, grind =]
theorem repairedScalarIter_succ_fst (β : ℝ) (k : ℕ) :
    (repairedScalarIter β (k + 1)).1 = ((repairedScalarIter β (k + 1)).2 + β) / (1 + β) := by rfl

/-- Stepwise optimality of `repairedScalarIter` under `repairedDualLS` and `hilbertAugLag`. -/
theorem repairedScalarIter_step_optimal {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    IsMinOn (fun ν ↦ repairedDualLS (.id ℝ ℝ) 1 β ν
        (repairedScalarIter β k).2 (repairedScalarIter β k).1)
      Set.univ (repairedScalarIter β (k + 1)).2 ∧
    IsMinOn (fun w ↦ hilbertAugLag scalarQuadEnergy (.id ℝ ℝ) 1 β w
        (repairedScalarIter β (k + 1)).2)
      Set.univ (repairedScalarIter β (k + 1)).1 :=
  ⟨(isMinOn_repairedDualLS_univ_iff _ _ _ _ _ _).mpr (by simp [almDualUpdate_apply]),
    (isMinOn_scalarQuadEnergy_augLag_univ_iff hβ _ _).mpr rfl⟩

/-- Closed-form errors for `repairedScalarIter`: `v_{k+1} - 1 = (β - 1) * (1 + β)⁻¹ ^ (k + 1)`
and `μ_{k+1} - 1 = (β - 1) * (1 + β)⁻¹ ^ k`. -/
theorem repairedScalarIter_sub_one_succ {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    (repairedScalarIter β (k + 1)).1 - 1 = (β - 1) * (1 + β)⁻¹ ^ (k + 1) ∧
      (repairedScalarIter β (k + 1)).2 - 1 = (β - 1) * (1 + β)⁻¹ ^ k := by
  have h1β : 1 + β ≠ 0 := by linarith
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [repairedScalarIter_succ_fst, repairedScalarIter_succ_snd, repairedScalarIter_zero]
      rw [pow_one, inv_eq_one_div]; field_simp [h1β]; ring
    · simp only [repairedScalarIter_succ_snd, repairedScalarIter_zero, pow_zero]; ring
  | succ k ih =>
    rcases ih with ⟨ih_v, ih_μ⟩
    have hμ_next : (repairedScalarIter β (k + 2)).2 - 1 = (β - 1) * (1 + β)⁻¹ ^ (k + 1) := by
      have hstep : 1 - β * (1 + β)⁻¹ = (1 + β)⁻¹ := by
        rw [inv_eq_one_div]; field_simp [h1β]; ring
      calc
        (repairedScalarIter β (k + 2)).2 - 1
          = ((repairedScalarIter β (k + 1)).2 - 1) -
              β * ((repairedScalarIter β (k + 1)).1 - 1) := by
              rw [repairedScalarIter_succ_snd]; ring
        _ = (β - 1) * (1 + β)⁻¹ ^ k * (1 - β * (1 + β)⁻¹) := by
              rw [ih_μ, ih_v, pow_succ]; ring
        _ = (β - 1) * (1 + β)⁻¹ ^ (k + 1) := by rw [hstep, pow_succ]; ring
    refine ⟨?_, hμ_next⟩
    calc
      (repairedScalarIter β (k + 2)).1 - 1
        = ((repairedScalarIter β (k + 2)).2 - 1) / (1 + β) := by
            rw [repairedScalarIter_succ_fst]; field_simp [h1β]; ring
      _ = (β - 1) * (1 + β)⁻¹ ^ (k + 2) := by
            rw [hμ_next, div_eq_mul_inv, mul_assoc, ← pow_succ]

/-- Exact absolute primal error formula
`|(repairedScalarIter β (k + 1)).1 - 1| = |β - 1| * (1 + β)⁻¹ ^ (k + 1)`. -/
theorem abs_repairedScalarIter_fst_sub_one_succ {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    |(repairedScalarIter β (k + 1)).1 - 1| = |β - 1| * (1 + β)⁻¹ ^ (k + 1) := by
  rw [(repairedScalarIter_sub_one_succ hβ k).1, abs_mul,
    abs_of_pos (by positivity : 0 < (1 + β)⁻¹ ^ (k + 1))]

/-- **Unconditional convergence of `repairedScalarIter`**: for every `0 < β`,
`repairedScalarIter β k → (1, 1)` as `k → ∞`. -/
theorem tendsto_repairedScalarIter {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (repairedScalarIter β) Filter.atTop (nhds (1, 1)) := by
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (1 + β)⁻¹ ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
  have hpow_succ : Filter.Tendsto (fun k : ℕ ↦ (1 + β)⁻¹ ^ (k + 1)) Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hpow
  have hv_succ : Filter.Tendsto (fun k : ℕ ↦ (repairedScalarIter β (k + 1)).1)
      Filter.atTop (nhds 1) := by
    have hcongr : (fun k : ℕ ↦ (repairedScalarIter β (k + 1)).1) =
        fun k : ℕ ↦ 1 + (β - 1) * (1 + β)⁻¹ ^ (k + 1) := by
      ext k; linarith [(repairedScalarIter_sub_one_succ hβ k).1]
    rw [hcongr]
    simpa using tendsto_const_nhds.add (hpow_succ.const_mul (β - 1))
  have hμ_succ : Filter.Tendsto (fun k : ℕ ↦ (repairedScalarIter β (k + 1)).2)
      Filter.atTop (nhds 1) := by
    have hcongr : (fun k : ℕ ↦ (repairedScalarIter β (k + 1)).2) =
        fun k : ℕ ↦ 1 + (β - 1) * (1 + β)⁻¹ ^ k := by
      ext k; linarith [(repairedScalarIter_sub_one_succ hβ k).2]
    rw [hcongr]
    simpa using tendsto_const_nhds.add (hpow.const_mul (β - 1))
  exact ((Filter.tendsto_add_atTop_iff_nat 1).mp hv_succ).prodMk_nhds
    ((Filter.tendsto_add_atTop_iff_nat 1).mp hμ_succ)

/-- Exact alternating rollout `(v_k, μ_k)` from `(0, 0)` using the literal `paperDualLS`
minimizer (`μ_{k+1} = μ_k + β * (v_k - 1)`) and exact primal minimization
(`v_{k+1} = (μ_{k+1} + β) / (1 + β)`). -/
def paperScalarIter (β : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | k + 1 =>
      let μ' := (paperScalarIter β k).2 + β * ((paperScalarIter β k).1 - 1)
      ((μ' + β) / (1 + β), μ')

@[simp, grind =]
theorem paperScalarIter_zero (β : ℝ) : paperScalarIter β 0 = (0, 0) := by rfl

@[simp, grind =]
theorem paperScalarIter_succ_snd (β : ℝ) (k : ℕ) :
    (paperScalarIter β (k + 1)).2 =
      (paperScalarIter β k).2 + β * ((paperScalarIter β k).1 - 1) := by rfl

@[simp, grind =]
theorem paperScalarIter_succ_fst (β : ℝ) (k : ℕ) :
    (paperScalarIter β (k + 1)).1 = ((paperScalarIter β (k + 1)).2 + β) / (1 + β) := by rfl

/-- Stepwise optimality of `paperScalarIter` under `paperDualLS` and `hilbertAugLag`. -/
theorem paperScalarIter_step_optimal {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    IsMinOn (fun ν ↦ paperDualLS (.id ℝ ℝ) 1 β ν
        (paperScalarIter β k).2 (paperScalarIter β k).1)
      Set.univ (paperScalarIter β (k + 1)).2 ∧
    IsMinOn (fun w ↦ hilbertAugLag scalarQuadEnergy (.id ℝ ℝ) 1 β w
        (paperScalarIter β (k + 1)).2)
      Set.univ (paperScalarIter β (k + 1)).1 :=
  ⟨(isMinOn_paperDualLS_univ_iff _ _ _ _ _ _).mpr (by simp),
    (isMinOn_scalarQuadEnergy_augLag_univ_iff hβ _ _).mpr rfl⟩

/-- Closed-form blow-up formulas for `paperScalarIter`:
`v_{k+1} - 1 = -(((1 + 2 * β) / (1 + β)) ^ k)` and
`μ_{k+1} - 1 = -(1 + β) * (((1 + 2 * β) / (1 + β)) ^ k)`. -/
theorem paperScalarIter_sub_one_succ {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    (paperScalarIter β (k + 1)).1 - 1 = -(((1 + 2 * β) / (1 + β)) ^ k) ∧
      (paperScalarIter β (k + 1)).2 - 1 = -(1 + β) * (((1 + 2 * β) / (1 + β)) ^ k) := by
  have h1β : 1 + β ≠ 0 := by linarith
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [paperScalarIter_succ_fst, paperScalarIter_succ_snd, paperScalarIter_zero, pow_zero]
      field_simp [h1β]; ring
    · simp only [paperScalarIter_succ_snd, paperScalarIter_zero, pow_zero]; ring
  | succ k ih =>
    rcases ih with ⟨ih_v, ih_μ⟩
    let q : ℝ := (1 + 2 * β) / (1 + β)
    have hμ_next : (paperScalarIter β (k + 2)).2 - 1 = -(1 + β) * (q ^ (k + 1)) := by
      calc
        (paperScalarIter β (k + 2)).2 - 1
          = ((paperScalarIter β (k + 1)).2 - 1) +
              β * ((paperScalarIter β (k + 1)).1 - 1) := by
              rw [paperScalarIter_succ_snd]; ring
        _ = -(1 + 2 * β) * q ^ k := by rw [ih_μ, ih_v]; ring
        _ = -(1 + β) * (q * q ^ k) := by dsimp only [q]; field_simp [h1β]
        _ = -(1 + β) * q ^ (k + 1) := by rw [pow_succ']
    refine ⟨?_, hμ_next⟩
    calc
      (paperScalarIter β (k + 2)).1 - 1
        = ((paperScalarIter β (k + 2)).2 - 1) / (1 + β) := by
            rw [paperScalarIter_succ_fst]; field_simp [h1β]; ring
      _ = -q ^ (k + 1) := by rw [hμ_next]; field_simp [h1β]

/-- **Unconditional primal divergence of `paperScalarIter`**: for every `0 < β`,
`|(paperScalarIter β k).1 - 1| → +∞` as `k → ∞`. -/
theorem tendsto_abs_paperScalarIter_fst_sub_one_atTop {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (fun k : ℕ ↦ |(paperScalarIter β k).1 - 1|) Filter.atTop Filter.atTop := by
  let q : ℝ := (1 + 2 * β) / (1 + β)
  have hq_gt_one : 1 < q := (lt_div_iff₀ (by linarith : 0 < 1 + β)).mpr (by linarith)
  refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
  have hcongr : (fun k : ℕ ↦ |(paperScalarIter β (k + 1)).1 - 1|) = fun k : ℕ ↦ q ^ k := by
    ext k
    rw [(paperScalarIter_sub_one_succ hβ k).1, abs_neg, abs_of_pos (by positivity : 0 < q ^ k)]
  rw [hcongr]
  exact tendsto_pow_atTop_atTop_of_one_lt hq_gt_one

/-- **Unconditional dual divergence of `paperScalarIter`**: for every `0 < β`,
`|(paperScalarIter β k).2 - 1| → +∞` as `k → ∞`. -/
theorem tendsto_abs_paperScalarIter_snd_sub_one_atTop {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (fun k : ℕ ↦ |(paperScalarIter β k).2 - 1|) Filter.atTop Filter.atTop := by
  let q : ℝ := (1 + 2 * β) / (1 + β)
  have hq_gt_one : 1 < q := (lt_div_iff₀ (by linarith : 0 < 1 + β)).mpr (by linarith)
  refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
  refine Filter.tendsto_atTop_mono (fun k ↦ ?_) (tendsto_pow_atTop_atTop_of_one_lt hq_gt_one)
  rw [(paperScalarIter_sub_one_succ hβ k).2]
  have hpos_q : 0 ≤ q ^ k := by positivity
  have habs : |-(1 + β) * q ^ k| = (1 + β) * q ^ k := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < 1 + β), abs_of_nonneg hpos_q]
  rw [habs]
  exact le_mul_of_one_le_left hpos_q (by linarith)

end ScalarBenchmark

end Papers.arxiv_2106_14348
end

