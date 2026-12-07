module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Zhang, Yule Zhang, Jia Wu, Xiantao
   Xiao, "Solving Stochastic Optimization with Expectation Constraints Efficiently by a
   Stochastic Augmented Lagrangian-Type Algorithm", arXiv:2106.11577v3,
   https://arxiv.org/abs/2106.11577. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Papers.arxiv_2106_11577.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# SLPMM Subproblem Reformulation, Convex QP Equivalence, and Single-Constraint Closed Form

Normalized `1`-strongly convex subproblem objective, Lipschitz gradient continuity, slack-variable
convex quadratic programming reformulation, and closed-form single-constraint stationary point for
Liwei Zhang, Yule Zhang, Jia Wu, and Xiantao Xiao, *Solving Stochastic Optimization with
Expectation Constraints Efficiently by a Stochastic Augmented Lagrangian-Type Algorithm*
(`arXiv:2106.11577v3`).

## Main declarations

* `Papers.arxiv_2106_11577.subpCoeffA`, `Papers.arxiv_2106_11577.subpCoeffB`,
  `Papers.arxiv_2106_11577.subpCoeffC`, `Papers.arxiv_2106_11577.phiSubp`,
  `Papers.arxiv_2106_11577.slpmmSubObj_eq_alpha_mul_phiSubp_add`,
  `Papers.arxiv_2106_11577.isMinOn_slpmmSubObj_iff_isMinOn_phiSubp`: rescaled subproblem
  coefficients and exact equivalence with `slpmmSubObj`.
* `Papers.arxiv_2106_11577.phiSubpGrad`, `Papers.arxiv_2106_11577.hasFDerivAt_phiSubp`,
  `Papers.arxiv_2106_11577.strongConvexOn_phiSubp`,
  `Papers.arxiv_2106_11577.lipschitzWith_phiSubpGrad`: gradient formula, `1`-strong convexity,
  and `(1 + ∑ i, ‖a i‖ ^ 2)`-Lipschitz gradient continuity.
* `Papers.arxiv_2106_11577.isLeast_phiSubp_qp`, `Papers.arxiv_2106_11577.phiSubp_eq_sInf_qp`,
  `Papers.arxiv_2106_11577.isMinOn_phiSubp_iff_isMinOn_qp`: slack-variable convex quadratic
  programming reformulation.
* `Papers.arxiv_2106_11577.phiSubpStationaryOne`,
  `Papers.arxiv_2106_11577.phiSubpGrad_phiSubpStationaryOne_eq_zero`,
  `Papers.arxiv_2106_11577.isMinOn_phiSubp_one_of_mem`,
  `Papers.arxiv_2106_11577.isMinOn_phiSubp_one_of_mem_interior`,
  `Papers.arxiv_2106_11577.slpmmStep_eq_phiSubpStationaryOne_of_mem`: closed-form stationary
  point and primal SLPMM update for `p = 1`.

## Source correspondence

* Section 5.1 (``, ``): `subpCoeffA`, `subpCoeffB`,
  `subpCoeffC`, `phiSubp`, `slpmmSubObj_eq_alpha_mul_phiSubp_add`, `strongConvexOn_phiSubp`,
  `lipschitzWith_phiSubpGrad`, `phiSubp_eq_sInf_qp`, `isMinOn_phiSubp_iff_isMinOn_qp`,
  `phiSubpStationaryOne`, `phiSubpGrad_phiSubpStationaryOne_eq_zero`,
  `isMinOn_phiSubp_one_of_mem_interior`, `slpmmStep_eq_phiSubpStationaryOne_of_mem`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

public section

open Filter Finset Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2106_11577

/-! ### Normalized subproblem objective `phiSubp` and `slpmmSubObj` equivalence -/

section EquivalentSubproblem

variable {n p : ℕ}

/-- Rescaled constraint gradient vector `a_i = √(σ / α) v_i(y^k, ξ^k)` in the normalized SLPMM
subproblem. -/
noncomputable def subpCoeffA (σ α : ℝ) (vval : Fin p → EuclideanSpace ℝ (Fin n))
    (i : Fin p) : EuclideanSpace ℝ (Fin n) :=
  Real.sqrt (σ / α) • vval i

/-- Unapplied definitional formula for `subpCoeffA`. -/
lemma subpCoeffA_def (σ α : ℝ) (vval : Fin p → EuclideanSpace ℝ (Fin n)) :
    subpCoeffA σ α vval = fun i ↦ Real.sqrt (σ / α) • vval i := by rfl

/-- Evaluation formula for `subpCoeffA`. -/
@[simp] lemma subpCoeffA_apply (σ α : ℝ) (vval : Fin p → EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    subpCoeffA σ α vval i = Real.sqrt (σ / α) • vval i := by rfl

/-- Rescaled scalar offset
`b_i = λ_i / √(σ α) + √(σ / α) G_i(y^k, ξ^k) - ⟪√(σ / α) v_i(y^k, ξ^k), y^k⟫` in the normalized
SLPMM subproblem. -/
noncomputable def subpCoeffB (σ α : ℝ) (lam : EuclideanSpace ℝ (Fin p))
    (gval : EuclideanSpace ℝ (Fin p)) (vval : Fin p → EuclideanSpace ℝ (Fin n))
    (yk : EuclideanSpace ℝ (Fin n)) (i : Fin p) : ℝ :=
  lam.ofLp i / Real.sqrt (σ * α) + Real.sqrt (σ / α) * gval.ofLp i -
    ⟪Real.sqrt (σ / α) • vval i, yk⟫_ℝ

/-- Unapplied definitional formula for `subpCoeffB`. -/
lemma subpCoeffB_def (σ α : ℝ) (lam gval : EuclideanSpace ℝ (Fin p))
    (vval : Fin p → EuclideanSpace ℝ (Fin n)) (yk : EuclideanSpace ℝ (Fin n)) :
    subpCoeffB σ α lam gval vval yk = fun i ↦
      lam.ofLp i / Real.sqrt (σ * α) + Real.sqrt (σ / α) * gval.ofLp i -
        ⟪Real.sqrt (σ / α) • vval i, yk⟫_ℝ := by rfl

/-- Evaluation formula for `subpCoeffB`. -/
@[simp] lemma subpCoeffB_apply (σ α : ℝ) (lam gval : EuclideanSpace ℝ (Fin p))
    (vval : Fin p → EuclideanSpace ℝ (Fin n)) (yk : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    subpCoeffB σ α lam gval vval yk i =
      lam.ofLp i / Real.sqrt (σ * α) + Real.sqrt (σ / α) * gval.ofLp i -
        ⟪Real.sqrt (σ / α) • vval i, yk⟫_ℝ := by rfl

/-- Rescaled linear term `c = (1 / α) v_0(y^k, ξ^k) - y^k` in the normalized SLPMM subproblem. -/
noncomputable def subpCoeffC (α : ℝ) (v0val yk : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 / α) • v0val - yk

/-- Definitional formula for `subpCoeffC`. -/
lemma subpCoeffC_def (α : ℝ) (v0val yk : EuclideanSpace ℝ (Fin n)) :
    subpCoeffC α v0val yk = (1 / α) • v0val - yk := by rfl

/-- Normalized subproblem objective
`φ(x) = (1 / 2) ∑_i [⟪a_i, x⟫ + b_i]_+^2 + (1 / 2) ‖x‖^2 + ⟪c, x⟫`. -/
noncomputable def phiSubp (a : Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin p → ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2) * ∑ i : Fin p, (max (⟪a i, x⟫_ℝ + b i) 0) ^ 2 + (1 / 2) * ‖x‖ ^ 2 + ⟪c, x⟫_ℝ

/-- Definitional formula for `phiSubp`. -/
lemma phiSubp_def (a : Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin p → ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) :
    phiSubp a b c x =
      (1 / 2) * ∑ i : Fin p, (max (⟪a i, x⟫_ℝ + b i) 0) ^ 2 + (1 / 2) * ‖x‖ ^ 2 + ⟪c, x⟫_ℝ := by
  rfl

private lemma subpCoeff_posPart_eq {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (lam gval : EuclideanSpace ℝ (Fin p)) (vval : Fin p → EuclideanSpace ℝ (Fin n))
    (yk x : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    max (⟪subpCoeffA σ α vval i, x⟫_ℝ + subpCoeffB σ α lam gval vval yk i) 0 =
      (1 / Real.sqrt (σ * α)) *
        max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x - yk⟫_ℝ)) 0 := by
  have haff : ⟪subpCoeffA σ α vval i, x⟫_ℝ + subpCoeffB σ α lam gval vval yk i =
      (1 / Real.sqrt (σ * α)) * (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x - yk⟫_ℝ)) := by
    simp only [subpCoeffA_apply, subpCoeffB_apply, inner_smul_left, RCLike.conj_to_real]
    have hα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    have hσ_pos : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
    have hsqσ : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt hσ.le
    rw [Real.sqrt_mul hσ.le α, Real.sqrt_div hσ.le α, inner_sub_right]
    field_simp [hα_pos.ne', hσ_pos.ne']
    linear_combination (gval.ofLp i + (⟪vval i, x⟫_ℝ - ⟪vval i, yk⟫_ℝ)) * hsqσ
  rw [haff]
  have hnn : 0 ≤ 1 / Real.sqrt (σ * α) := by positivity
  simpa only [mul_zero] using
    (mul_max_of_nonneg (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x - yk⟫_ℝ)) 0 hnn).symm

/-- Exact affine rescaling relating `slpmmSubObj` to `phiSubp` for `0 < σ` and `0 < α`. -/
theorem slpmmSubObj_eq_alpha_mul_phiSubp_add {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (yk : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (v0val : EuclideanSpace ℝ (Fin n)) (gval : EuclideanSpace ℝ (Fin p))
    (vval : Fin p → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    slpmmSubObj σ α yk lam v0val gval vval x =
      α * phiSubp (subpCoeffA σ α vval) (subpCoeffB σ α lam gval vval yk)
        (subpCoeffC α v0val yk) x + ((α / 2) * ‖yk‖ ^ 2 - ⟪v0val, yk⟫_ℝ) := by
  rw [slpmmSubObj_def, phiSubp_def, subpCoeffC_def]
  have hsum :
      ∑ i : Fin p,
        (max (⟪subpCoeffA σ α vval i, x⟫_ℝ + subpCoeffB σ α lam gval vval yk i) 0) ^ 2 =
      (1 / (σ * α)) *
        ∑ i : Fin p, (max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x - yk⟫_ℝ)) 0) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [subpCoeff_posPart_eq hσ hα, mul_pow, div_pow, one_pow,
      Real.sq_sqrt (mul_nonneg hσ.le hα.le)]
  rw [hsum, inner_sub_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    norm_sub_sq_real, real_inner_comm yk x]
  field_simp [hσ.ne', hα.ne']
  ring

/-- Minimizing `slpmmSubObj` on `C` is equivalent to minimizing `phiSubp` on `C` when `0 < σ`
and `0 < α`. -/
theorem isMinOn_slpmmSubObj_iff_isMinOn_phiSubp {C : Set (EuclideanSpace ℝ (Fin n))}
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {yk xStar : EuclideanSpace ℝ (Fin n)} {lam gval : EuclideanSpace ℝ (Fin p)}
    {v0val : EuclideanSpace ℝ (Fin n)} {vval : Fin p → EuclideanSpace ℝ (Fin n)} :
    IsMinOn (slpmmSubObj σ α yk lam v0val gval vval) C xStar ↔
      IsMinOn (phiSubp (subpCoeffA σ α vval) (subpCoeffB σ α lam gval vval yk)
        (subpCoeffC α v0val yk)) C xStar := by
  simp only [isMinOn_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have h' := h x hx
    rw [slpmmSubObj_eq_alpha_mul_phiSubp_add hσ hα yk lam v0val gval vval xStar,
      slpmmSubObj_eq_alpha_mul_phiSubp_add hσ hα yk lam v0val gval vval x] at h'
    exact le_of_mul_le_mul_left (by linarith) hα
  · have h' := mul_le_mul_of_nonneg_left (h x hx) hα.le
    rw [slpmmSubObj_eq_alpha_mul_phiSubp_add hσ hα yk lam v0val gval vval xStar,
      slpmmSubObj_eq_alpha_mul_phiSubp_add hσ hα yk lam v0val gval vval x]
    linarith

end EquivalentSubproblem

/-! ### Gradient, `1`-strong convexity, and Lipschitz continuity of `phiSubpGrad` -/

section GradientStrongConvexityLipschitz

variable {n p : ℕ}

/-- Gradient vector `∇φ(x) = ∑_i [⟪a_i, x⟫ + b_i]_+ a_i + x + c` of `phiSubp`. -/
noncomputable def phiSubpGrad (a : Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin p → ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (∑ i : Fin p, max (⟪a i, x⟫_ℝ + b i) 0 • a i) + x + c

/-- Definitional formula for `phiSubpGrad`. -/
lemma phiSubpGrad_def (a : Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin p → ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) :
    phiSubpGrad a b c x = (∑ i : Fin p, max (⟪a i, x⟫_ℝ + b i) 0 • a i) + x + c := by rfl

/-- Rescaling identity `slpmmSubGrad = α • phiSubpGrad` for `0 < σ` and `0 < α`. -/
theorem slpmmSubGrad_eq_alpha_smul_phiSubpGrad {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (yk : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (v0val : EuclideanSpace ℝ (Fin n)) (gval : EuclideanSpace ℝ (Fin p))
    (vval : Fin p → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    slpmmSubGrad σ α yk lam v0val gval vval x =
      α • phiSubpGrad (subpCoeffA σ α vval) (subpCoeffB σ α lam gval vval yk)
        (subpCoeffC α v0val yk) x := by
  rw [slpmmSubGrad_def, phiSubpGrad_def, subpCoeffC_def, smul_add, smul_add, Finset.smul_sum]
  have hsum :
      ∑ i : Fin p,
        α • (max (⟪subpCoeffA σ α vval i, x⟫_ℝ + subpCoeffB σ α lam gval vval yk i) 0 •
          subpCoeffA σ α vval i) =
      ∑ i : Fin p, max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x - yk⟫_ℝ)) 0 • vval i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [subpCoeff_posPart_eq hσ hα, subpCoeffA_apply, smul_smul, smul_smul]
    congr 1
    have hα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    have hσ_pos : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
    rw [Real.sqrt_mul hσ.le α, Real.sqrt_div hσ.le α]
    field_simp [hα_pos.ne', hσ_pos.ne']
    rw [Real.sq_sqrt hα.le]
  rw [hsum, smul_sub, smul_sub, smul_smul, mul_one_div_cancel hα.ne', one_smul]
  abel

/-- Every `x : EuclideanSpace ℝ (Fin n)` has Fréchet derivative `innerSL ℝ (phiSubpGrad a b c x)`
for `phiSubp a b c`. -/
theorem hasFDerivAt_phiSubp (a : Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin p → ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (phiSubp a b c) (innerSL ℝ (phiSubpGrad a b c x)) x := by
  rw [funext (phiSubp_def a b c)]
  have hterm : ∀ i : Fin p,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (max (⟪a i, z⟫_ℝ + b i) 0) ^ 2)
        ((2 * max (⟪a i, x⟫_ℝ + b i) 0) • innerSL ℝ (a i)) x := fun i ↦ by
    simpa [Function.comp_def] using (hasDerivAt_posPartSq (⟪a i, x⟫_ℝ + b i)).comp_hasFDerivAt x
      (((innerSL ℝ (a i)).hasFDerivAt).add_const (b i))
  have hsum := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).const_mul (1 / 2)
  have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (innerSL ℝ x) x := by
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ x) x := by
      convert HasFDerivAt.inner (𝕜 := ℝ) (hasFDerivAt_id x) (hasFDerivAt_id x) using 1
      · ext z; simp
      · ext w
        simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
          ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, id_eq, real_inner_comm w x]
        ring
    convert hsq.const_mul (1 / 2) using 1
    ext w; simp [smul_smul]
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪c, z⟫_ℝ) (innerSL ℝ c) x :=
    (innerSL ℝ c).hasFDerivAt
  convert (hsum.add hnorm).add hlin using 1
  ext w
  simp only [phiSubpGrad_def, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    innerSL_apply_apply, smul_eq_mul, inner_add_left, sum_inner, inner_smul_left,
    RCLike.conj_to_real, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Global differentiability of `phiSubp a b c`. -/
theorem differentiable_phiSubp (a : Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin p → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    Differentiable ℝ (phiSubp a b c) :=
  fun x ↦ (hasFDerivAt_phiSubp a b c x).differentiableAt

/-- `phiSubp a b c` is `1`-strongly convex on the whole space `EuclideanSpace ℝ (Fin n)`. -/
theorem strongConvexOn_phiSubp (a : Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin p → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    StrongConvexOn Set.univ 1 (phiSubp a b c) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [phiSubp_def, smul_eq_mul]
  have hcoord : ∀ i : Fin p,
      (max (⟪a i, u • x + v • y⟫_ℝ + b i) 0) ^ 2 ≤
        u * (max (⟪a i, x⟫_ℝ + b i) 0) ^ 2 + v * (max (⟪a i, y⟫_ℝ + b i) 0) ^ 2 := fun i ↦ by
    have haff : ⟪a i, u • x + v • y⟫_ℝ + b i =
        u * (⟪a i, x⟫_ℝ + b i) + v * (⟪a i, y⟫_ℝ + b i) := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      linear_combination b i * huv.symm
    set r₁ : ℝ := max (⟪a i, x⟫_ℝ + b i) 0
    set r₂ : ℝ := max (⟪a i, y⟫_ℝ + b i) 0
    set r : ℝ := max (⟪a i, u • x + v • y⟫_ℝ + b i) 0
    have hr₁ : 0 ≤ r₁ := le_max_right _ _
    have hr₂ : 0 ≤ r₂ := le_max_right _ _
    have hr0 : 0 ≤ r := le_max_right _ _
    have hr_le : r ≤ u * r₁ + v * r₂ := by
      rw [show r = max (u * (⟪a i, x⟫_ℝ + b i) + v * (⟪a i, y⟫_ℝ + b i)) 0 by
        dsimp only [r]; rw [haff]]
      exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hv)) (by positivity)
    have hsq1 : r ^ 2 ≤ (u * r₁ + v * r₂) ^ 2 := by nlinarith
    have hv_eq : v = 1 - u := by linarith
    have hdiff : u * r₁ ^ 2 + v * r₂ ^ 2 - (u * r₁ + v * r₂) ^ 2 = u * v * (r₁ - r₂) ^ 2 := by
      rw [hv_eq]; ring
    have hnn : 0 ≤ u * v * (r₁ - r₂) ^ 2 := by positivity
    linarith
  have hsum :
      ∑ i : Fin p, (max (⟪a i, u • x + v • y⟫_ℝ + b i) 0) ^ 2 ≤
        u * ∑ i : Fin p, (max (⟪a i, x⟫_ℝ + b i) 0) ^ 2 +
          v * ∑ i : Fin p, (max (⟪a i, y⟫_ℝ + b i) 0) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  linarith

/-- Global convexity of `phiSubp a b c`. -/
theorem convexOn_phiSubp (a : Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin p → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (phiSubp a b c) :=
  strongConvexOn_zero.mp ((strongConvexOn_phiSubp a b c).mono zero_le_one)

/-- Exact first-order `1`-strong convexity quadratic lower bound for `phiSubp`. -/
theorem phiSubp_add_inner_add_half_norm_sq_le (a : Fin p → EuclideanSpace ℝ (Fin n))
    (b : Fin p → ℝ) (c x z : EuclideanSpace ℝ (Fin n)) :
    phiSubp a b c x + ⟪phiSubpGrad a b c x, z - x⟫_ℝ + (1 / 2) * ‖z - x‖ ^ 2 ≤
      phiSubp a b c z := by
  simp only [phiSubp_def, phiSubpGrad_def, inner_add_left, sum_inner, inner_smul_left,
    RCLike.conj_to_real]
  have hcoord : ∀ i : Fin p,
      max (⟪a i, x⟫_ℝ + b i) 0 * ⟪a i, z - x⟫_ℝ ≤
        (1 / 2) * ((max (⟪a i, z⟫_ℝ + b i) 0) ^ 2 - (max (⟪a i, x⟫_ℝ + b i) 0) ^ 2) := fun i ↦ by
    set t₁ : ℝ := ⟪a i, x⟫_ℝ + b i
    set t₂ : ℝ := ⟪a i, z⟫_ℝ + b i
    have ht : ⟪a i, z - x⟫_ℝ = t₂ - t₁ := by dsimp only [t₁, t₂]; rw [inner_sub_right]; ring
    rw [ht]
    rcases le_total t₁ 0 with h1 | h1
    · rw [max_eq_right h1]; nlinarith [sq_nonneg (max t₂ 0)]
    · rw [max_eq_left h1]; nlinarith [le_max_left t₂ 0, sq_nonneg (max t₂ 0 - t₁)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  have hquad :
      (1 / 2) * ‖x‖ ^ 2 + ⟪x, z - x⟫_ℝ + (1 / 2) * ‖z - x‖ ^ 2 = (1 / 2) * ‖z‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm z x]; ring
  have hlin : ⟪c, x⟫_ℝ + ⟪c, z - x⟫_ℝ = ⟪c, z⟫_ℝ := by rw [inner_sub_right]; ring
  linarith

/-- `1`-strong monotonicity of `phiSubpGrad`. -/
theorem norm_sq_le_inner_sub_phiSubpGrad (a : Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin p → ℝ)
    (c x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    ‖x₁ - x₂‖ ^ 2 ≤ ⟪phiSubpGrad a b c x₁ - phiSubpGrad a b c x₂, x₁ - x₂⟫_ℝ := by
  have h1 := phiSubp_add_inner_add_half_norm_sq_le a b c x₁ x₂
  have h2 := phiSubp_add_inner_add_half_norm_sq_le a b c x₂ x₁
  rw [norm_sub_rev x₂ x₁, show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right] at h1
  rw [inner_sub_left]
  linarith

/-- First-order variational inequality characterization of constrained minimizers of `phiSubp`
on a convex set `C`. -/
theorem isMinOn_phiSubp_iff {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    (a : Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin p → ℝ) (c : EuclideanSpace ℝ (Fin n))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ C) :
    IsMinOn (phiSubp a b c) C xStar ↔
      ∀ z ∈ C, 0 ≤ ⟪phiSubpGrad a b c xStar, z - xStar⟫_ℝ := by
  rw [isMinOn_iff]
  refine ⟨fun hmin z hz ↦ ?_, fun hvi z hz ↦ ?_⟩
  · let γ : ℝ → ℝ := fun t ↦ phiSubp a b c (xStar + t • (z - xStar))
    have hc : HasDerivAt (fun t : ℝ ↦ xStar + t • (z - xStar)) (z - xStar) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - xStar)).const_add xStar
    have hline : HasDerivAt γ ⟪phiSubpGrad a b c xStar, z - xStar⟫_ℝ 0 := by
      convert (hasFDerivAt_phiSubp a b c xStar).comp_hasDerivAt_of_eq 0 hc (by simp) using 1
      · rfl
      · simp [innerSL_apply_apply]
    have hgs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hline.hasDerivWithinAt
    refine ge_of_tendsto hgs (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
    have htC : xStar + t • (z - xStar) ∈ C := by
      convert hC hxStar hz (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t) using 1; module
    simp only [slope_def_field, γ, sub_zero, zero_smul, add_zero]
    exact div_nonneg (sub_nonneg.mpr (hmin _ htC)) ht.1.le
  · have hlb := phiSubp_add_inner_add_half_norm_sq_le a b c xStar z
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖z - xStar‖ ^ 2 := by positivity
    linarith [hvi z hz]

private lemma abs_max_zero_sub_le (t₁ t₂ : ℝ) : |max t₁ 0 - max t₂ 0| ≤ |t₁ - t₂| := by
  rcases le_total t₁ 0 with h1 | h1 <;> rcases le_total t₂ 0 with h2 | h2
  · simp [max_eq_right h1, max_eq_right h2]
  · rw [max_eq_right h1, max_eq_left h2, abs_le]
    constructor <;> linarith [le_abs_self (t₁ - t₂), neg_le_abs (t₁ - t₂)]
  · rw [max_eq_left h1, max_eq_right h2, abs_le]
    constructor <;> linarith [le_abs_self (t₁ - t₂), neg_le_abs (t₁ - t₂)]
  · rw [max_eq_left h1, max_eq_left h2]

/-- Norm bound `‖∇φ(x) - ∇φ(y)‖ ≤ (1 + ∑ i, ‖a i‖ ^ 2) * ‖x - y‖`. -/
theorem norm_sub_phiSubpGrad_le (a : Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin p → ℝ)
    (c x y : EuclideanSpace ℝ (Fin n)) :
    ‖phiSubpGrad a b c x - phiSubpGrad a b c y‖ ≤ (1 + ∑ i : Fin p, ‖a i‖ ^ 2) * ‖x - y‖ := by
  have hdiff : phiSubpGrad a b c x - phiSubpGrad a b c y =
      (∑ i : Fin p, (max (⟪a i, x⟫_ℝ + b i) 0 - max (⟪a i, y⟫_ℝ + b i) 0) • a i) + (x - y) := by
    rw [phiSubpGrad_def, phiSubpGrad_def]
    have hsum :
        (∑ i : Fin p, max (⟪a i, x⟫_ℝ + b i) 0 • a i) -
          (∑ i : Fin p, max (⟪a i, y⟫_ℝ + b i) 0 • a i) =
        ∑ i : Fin p, (max (⟪a i, x⟫_ℝ + b i) 0 - max (⟪a i, y⟫_ℝ + b i) 0) • a i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
    rw [show (∑ i : Fin p, max (⟪a i, x⟫_ℝ + b i) 0 • a i) + x + c -
        ((∑ i : Fin p, max (⟪a i, y⟫_ℝ + b i) 0 • a i) + y + c) =
        ((∑ i : Fin p, max (⟪a i, x⟫_ℝ + b i) 0 • a i) -
          (∑ i : Fin p, max (⟪a i, y⟫_ℝ + b i) 0 • a i)) + (x - y) by abel, hsum]
  rw [hdiff]
  calc ‖(∑ i : Fin p, (max (⟪a i, x⟫_ℝ + b i) 0 - max (⟪a i, y⟫_ℝ + b i) 0) • a i) + (x - y)‖
      ≤ (∑ i : Fin p, ‖(max (⟪a i, x⟫_ℝ + b i) 0 - max (⟪a i, y⟫_ℝ + b i) 0) • a i‖) + ‖x - y‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)
    _ ≤ (∑ i : Fin p, ‖a i‖ ^ 2 * ‖x - y‖) + ‖x - y‖ := by
        refine add_le_add_left (Finset.sum_le_sum fun i _ ↦ ?_) _
        rw [norm_smul, Real.norm_eq_abs]
        have h1 : |max (⟪a i, x⟫_ℝ + b i) 0 - max (⟪a i, y⟫_ℝ + b i) 0| ≤ ‖a i‖ * ‖x - y‖ :=
          (abs_max_zero_sub_le _ _).trans <| by
            rw [add_sub_add_right_eq_sub, ← inner_sub_right]; exact abs_real_inner_le_norm _ _
        calc |max (⟪a i, x⟫_ℝ + b i) 0 - max (⟪a i, y⟫_ℝ + b i) 0| * ‖a i‖
            ≤ (‖a i‖ * ‖x - y‖) * ‖a i‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = ‖a i‖ ^ 2 * ‖x - y‖ := by ring
    _ = (1 + ∑ i : Fin p, ‖a i‖ ^ 2) * ‖x - y‖ := by rw [← Finset.sum_mul]; ring

/-- `phiSubpGrad a b c` is Lipschitz continuous with Lipschitz constant
`1 + ∑ i : Fin p, ‖a i‖ ^ 2`. -/
theorem lipschitzWith_phiSubpGrad (a : Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin p → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    LipschitzWith ⟨1 + ∑ i : Fin p, ‖a i‖ ^ 2, by positivity⟩ (phiSubpGrad a b c) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_sub_phiSubpGrad_le a b c x y

end GradientStrongConvexityLipschitz

/-! ### Convex quadratic programming reformulation -/

section ConvexQPEquivalence

variable {n p : ℕ}

/-- Pointwise least-element characterization of `phiSubp a b c x` over slack variables `y ≥ 0`
satisfying `⟪a i, x⟫_ℝ + b i - y i ≤ 0`, attained at `y i = max (⟪a i, x⟫_ℝ + b i) 0`. -/
theorem isLeast_phiSubp_qp (a : Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin p → ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) :
    IsLeast
      {v : ℝ | ∃ y : Fin p → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ i, ⟪a i, x⟫_ℝ + b i - y i ≤ 0) ∧
        v = (1 / 2) * ∑ i : Fin p, y i ^ 2 + (1 / 2) * ‖x‖ ^ 2 + ⟪c, x⟫_ℝ}
      (phiSubp a b c x) := by
  refine ⟨⟨fun i ↦ max (⟪a i, x⟫_ℝ + b i) 0, fun _ ↦ le_max_right _ _,
    fun _ ↦ sub_nonpos.mpr (le_max_left _ _), phiSubp_def a b c x⟩, ?_⟩
  rintro v ⟨y, hy0, hy1, rfl⟩
  rw [phiSubp_def]
  have hsum : ∑ i : Fin p, (max (⟪a i, x⟫_ℝ + b i) 0) ^ 2 ≤ ∑ i : Fin p, y i ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      have hle : max (⟪a i, x⟫_ℝ + b i) 0 ≤ y i := max_le (sub_nonpos.mp (hy1 i)) (hy0 i)
      nlinarith [le_max_right (⟪a i, x⟫_ℝ + b i) 0]
  linarith

/-- Convex QP infimum representation of `phiSubp a b c x`. -/
theorem phiSubp_eq_sInf_qp (a : Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin p → ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) :
    phiSubp a b c x =
      sInf {v : ℝ | ∃ y : Fin p → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ i, ⟪a i, x⟫_ℝ + b i - y i ≤ 0) ∧
        v = (1 / 2) * ∑ i : Fin p, y i ^ 2 + (1 / 2) * ‖x‖ ^ 2 + ⟪c, x⟫_ℝ} :=
  (isLeast_phiSubp_qp a b c x).csInf_eq.symm

/-- Equivalence between minimizing `phiSubp` on `C` and solving the joint convex quadratic
program in `(x, y)` over `x ∈ C`, `y ≥ 0`, and `⟪a i, x⟫_ℝ + b i - y i ≤ 0`. -/
theorem isMinOn_phiSubp_iff_isMinOn_qp {C : Set (EuclideanSpace ℝ (Fin n))}
    (a : Fin p → EuclideanSpace ℝ (Fin n)) (b : Fin p → ℝ) (c xStar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (phiSubp a b c) C xStar ↔
      IsMinOn
        (fun q : EuclideanSpace ℝ (Fin n) × (Fin p → ℝ) ↦
          (1 / 2) * ∑ i : Fin p, q.2 i ^ 2 + (1 / 2) * ‖q.1‖ ^ 2 + ⟪c, q.1⟫_ℝ)
        {q | q.1 ∈ C ∧ (∀ i, 0 ≤ q.2 i) ∧ ∀ i, ⟪a i, q.1⟫_ℝ + b i - q.2 i ≤ 0}
        (xStar, fun i ↦ max (⟪a i, xStar⟫_ℝ + b i) 0) := by
  simp only [isMinOn_iff, mem_ofPred_eq]
  refine ⟨fun hmin q ⟨hqC, hqy0, hqy1⟩ ↦ ?_, fun hmin x hx ↦ ?_⟩
  · simpa only [phiSubp_def] using
      (hmin q.1 hqC).trans ((isLeast_phiSubp_qp a b c q.1).2 ⟨q.2, hqy0, hqy1, rfl⟩)
  · simpa only [phiSubp_def] using
      hmin (x, fun i ↦ max (⟪a i, x⟫_ℝ + b i) 0)
        ⟨hx, fun _ ↦ le_max_right _ _, fun _ ↦ sub_nonpos.mpr (le_max_left _ _)⟩

end ConvexQPEquivalence

/-! ### Closed-form stationary point `phiSubpStationaryOne` for `p = 1` -/

section SingleConstraintClosedForm

variable {n : ℕ}

/-- Closed-form global stationary point `x̃` of `phiSubp` in the single-constraint case `p = 1`. -/
noncomputable def phiSubpStationaryOne (a₁ : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if -⟪a₁, c⟫_ℝ + b₁ ≤ 0 then -c
  else -(b₁ • a₁ + c) + (⟪a₁, b₁ • a₁ + c⟫_ℝ / (1 + ‖a₁‖ ^ 2)) • a₁

/-- Definitional formula for `phiSubpStationaryOne`. -/
lemma phiSubpStationaryOne_def (a₁ : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    phiSubpStationaryOne a₁ b₁ c =
      if -⟪a₁, c⟫_ℝ + b₁ ≤ 0 then -c
      else -(b₁ • a₁ + c) + (⟪a₁, b₁ • a₁ + c⟫_ℝ / (1 + ‖a₁‖ ^ 2)) • a₁ := by rfl

/-- Inactive-branch formula for `phiSubpStationaryOne` when `-⟪a₁, c⟫_ℝ + b₁ ≤ 0`. -/
lemma phiSubpStationaryOne_of_le {a₁ : EuclideanSpace ℝ (Fin n)} {b₁ : ℝ}
    {c : EuclideanSpace ℝ (Fin n)} (h : -⟪a₁, c⟫_ℝ + b₁ ≤ 0) :
    phiSubpStationaryOne a₁ b₁ c = -c := by
  rw [phiSubpStationaryOne_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

/-- Active-branch formula for `phiSubpStationaryOne` when `0 < -⟪a₁, c⟫_ℝ + b₁`. -/
lemma phiSubpStationaryOne_of_gt {a₁ : EuclideanSpace ℝ (Fin n)} {b₁ : ℝ}
    {c : EuclideanSpace ℝ (Fin n)} (h : 0 < -⟪a₁, c⟫_ℝ + b₁) :
    phiSubpStationaryOne a₁ b₁ c =
      -(b₁ • a₁ + c) + (⟪a₁, b₁ • a₁ + c⟫_ℝ / (1 + ‖a₁‖ ^ 2)) • a₁ := by
  rw [phiSubpStationaryOne_def, ite_eq_right_iff.mpr fun hle ↦ absurd h (not_lt.mpr hle)]

private lemma active_branch_eq_neg_sub_smul (a₁ : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    -(b₁ • a₁ + c) + (⟪a₁, b₁ • a₁ + c⟫_ℝ / (1 + ‖a₁‖ ^ 2)) • a₁ =
      -c - ((-⟪a₁, c⟫_ℝ + b₁) / (1 + ‖a₁‖ ^ 2)) • a₁ := by
  have hden : (1 + ‖a₁‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hsc : -b₁ + ⟪a₁, b₁ • a₁ + c⟫_ℝ / (1 + ‖a₁‖ ^ 2) =
      -((-⟪a₁, c⟫_ℝ + b₁) / (1 + ‖a₁‖ ^ 2)) := by
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hden]; ring
  calc -(b₁ • a₁ + c) + (⟪a₁, b₁ • a₁ + c⟫_ℝ / (1 + ‖a₁‖ ^ 2)) • a₁
      = -c + ((-b₁) • a₁ + (⟪a₁, b₁ • a₁ + c⟫_ℝ / (1 + ‖a₁‖ ^ 2)) • a₁) := by
          rw [neg_add_rev, neg_smul]; abel
    _ = -c - ((-⟪a₁, c⟫_ℝ + b₁) / (1 + ‖a₁‖ ^ 2)) • a₁ := by
          rw [← add_smul, hsc, neg_smul, sub_eq_add_neg]

/-- `phiSubpStationaryOne a₁ b₁ c` is the exact unconstrained stationary point satisfying
`∇φ(x̃) = 0` for `p = 1`. -/
theorem phiSubpGrad_phiSubpStationaryOne_eq_zero (a₁ : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    phiSubpGrad (fun _ : Fin 1 ↦ a₁) (fun _ : Fin 1 ↦ b₁) c
      (phiSubpStationaryOne a₁ b₁ c) = 0 := by
  rw [phiSubpGrad_def, Fin.sum_univ_one]
  rcases le_or_gt (-⟪a₁, c⟫_ℝ + b₁) 0 with hle | hgt
  · rw [phiSubpStationaryOne_of_le hle, inner_neg_right, max_eq_right hle, zero_smul,
      zero_add, neg_add_cancel]
  · rw [phiSubpStationaryOne_of_gt hgt, active_branch_eq_neg_sub_smul]
    have hden_pos : (0 : ℝ) < 1 + ‖a₁‖ ^ 2 := by positivity
    have hval : ⟪a₁, -c - ((-⟪a₁, c⟫_ℝ + b₁) / (1 + ‖a₁‖ ^ 2)) • a₁⟫_ℝ + b₁ =
        (-⟪a₁, c⟫_ℝ + b₁) / (1 + ‖a₁‖ ^ 2) := by
      rw [inner_sub_right, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hden_pos.ne']; ring
    rw [hval, max_eq_left (div_nonneg hgt.le hden_pos.le)]
    abel

/-- `phiSubpStationaryOne a₁ b₁ c` minimizes `phiSubp` globally on `Set.univ`. -/
theorem isMinOn_phiSubp_one_univ (a₁ : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (phiSubp (fun _ : Fin 1 ↦ a₁) (fun _ : Fin 1 ↦ b₁) c) Set.univ
      (phiSubpStationaryOne a₁ b₁ c) := by
  rw [isMinOn_iff]
  intro z _
  have hlb := phiSubp_add_inner_add_half_norm_sq_le (fun _ : Fin 1 ↦ a₁) (fun _ : Fin 1 ↦ b₁) c
    (phiSubpStationaryOne a₁ b₁ c) z
  rw [phiSubpGrad_phiSubpStationaryOne_eq_zero, inner_zero_left, add_zero] at hlb
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖z - phiSubpStationaryOne a₁ b₁ c‖ ^ 2 := by positivity
  linarith

/-- Whenever `phiSubpStationaryOne a₁ b₁ c ∈ C` for a convex set `C`, it minimizes `phiSubp`
over `C`. -/
theorem isMinOn_phiSubp_one_of_mem {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    (a₁ : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ) (c : EuclideanSpace ℝ (Fin n))
    (hx : phiSubpStationaryOne a₁ b₁ c ∈ C) :
    IsMinOn (phiSubp (fun _ : Fin 1 ↦ a₁) (fun _ : Fin 1 ↦ b₁) c) C
      (phiSubpStationaryOne a₁ b₁ c) := by
  rw [isMinOn_phiSubp_iff hC _ _ _ hx]
  intro z _
  rw [phiSubpGrad_phiSubpStationaryOne_eq_zero, inner_zero_left]

/-- In particular, if `phiSubpStationaryOne a₁ b₁ c ∈ interior C` for a convex set `C`, then it
minimizes `phiSubp` over `C`. -/
theorem isMinOn_phiSubp_one_of_mem_interior {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    (a₁ : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ) (c : EuclideanSpace ℝ (Fin n))
    (hx : phiSubpStationaryOne a₁ b₁ c ∈ interior C) :
    IsMinOn (phiSubp (fun _ : Fin 1 ↦ a₁) (fun _ : Fin 1 ↦ b₁) c) C
      (phiSubpStationaryOne a₁ b₁ c) :=
  isMinOn_phiSubp_one_of_mem hC a₁ b₁ c (interior_subset hx)

/-- Uniqueness of `phiSubpStationaryOne a₁ b₁ c` as a minimizer of `phiSubp` on any set `C`
containing it. -/
theorem eq_phiSubpStationaryOne_of_isMinOn_one {C : Set (EuclideanSpace ℝ (Fin n))}
    {a₁ : EuclideanSpace ℝ (Fin n)} {b₁ : ℝ} {c xStar : EuclideanSpace ℝ (Fin n)}
    (hx : phiSubpStationaryOne a₁ b₁ c ∈ C)
    (hmin : IsMinOn (phiSubp (fun _ : Fin 1 ↦ a₁) (fun _ : Fin 1 ↦ b₁) c) C xStar) :
    xStar = phiSubpStationaryOne a₁ b₁ c := by
  have hle := isMinOn_iff.mp hmin _ hx
  have hlb := phiSubp_add_inner_add_half_norm_sq_le (fun _ : Fin 1 ↦ a₁) (fun _ : Fin 1 ↦ b₁) c
    (phiSubpStationaryOne a₁ b₁ c) xStar
  rw [phiSubpGrad_phiSubpStationaryOne_eq_zero, inner_zero_left, add_zero] at hlb
  have h0 : ‖xStar - phiSubpStationaryOne a₁ b₁ c‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- When `p = 1`, `0 < σ`, `0 < α`, and the closed-form stationary point lies in `C`, the primal
SLPMM update `slpmmStep` equals `phiSubpStationaryOne` directly. -/
theorem slpmmStep_eq_phiSubpStationaryOne_of_mem {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : Convex ℝ C) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (yk : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin 1))
    (v0val : EuclideanSpace ℝ (Fin n)) (gval : EuclideanSpace ℝ (Fin 1))
    (vval : Fin 1 → EuclideanSpace ℝ (Fin n))
    (hx : phiSubpStationaryOne (subpCoeffA σ α vval 0)
      (subpCoeffB σ α lam gval vval yk 0) (subpCoeffC α v0val yk) ∈ C) :
    slpmmStep C σ α yk lam v0val gval vval =
      phiSubpStationaryOne (subpCoeffA σ α vval 0)
        (subpCoeffB σ α lam gval vval yk 0) (subpCoeffC α v0val yk) := by
  have ha : subpCoeffA σ α vval = fun _ : Fin 1 ↦ subpCoeffA σ α vval 0 :=
    funext fun i ↦ congrArg _ (Subsingleton.elim i 0)
  have hb : subpCoeffB σ α lam gval vval yk = fun _ : Fin 1 ↦ subpCoeffB σ α lam gval vval yk 0 :=
    funext fun i ↦ congrArg _ (Subsingleton.elim i 0)
  have hmin_sub : IsMinOn (slpmmSubObj σ α yk lam v0val gval vval) C
      (phiSubpStationaryOne (subpCoeffA σ α vval 0)
        (subpCoeffB σ α lam gval vval yk 0) (subpCoeffC α v0val yk)) := by
    rw [isMinOn_slpmmSubObj_iff_isMinOn_phiSubp hσ hα, ha, hb]
    exact isMinOn_phiSubp_one_of_mem hC _ _ _ hx
  rw [slpmmStep_def]
  split
  · rename_i hcond
    have hch := (isMinOn_slpmmSubObj_iff_isMinOn_phiSubp hσ hα).mp (Classical.choose_spec hcond).2
    rw [ha, hb] at hch
    exact eq_phiSubpStationaryOne_of_isMinOn_one hx hch
  · rename_i hcond
    exact absurd ⟨_, hx, hmin_sub⟩ hcond

end SingleConstraintClosedForm

end Papers.arxiv_2106_11577
