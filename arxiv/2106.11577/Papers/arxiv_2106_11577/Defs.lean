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

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Statistics.Sequential.WaldIdentity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Problem Formulation, SLPMM Algorithm, and Paper Constants

Core definitions, measurability and convexity properties, unique subproblem minimizer API,
stochastic linearized proximal method of multipliers (SLPMM) primal-dual iterates, and convergence
constants for Liwei Zhang, Yule Zhang, Jia Wu, and Xiantao Xiao, *Solving Stochastic Optimization
with Expectation Constraints Efficiently by a Stochastic Augmented Lagrangian-Type Algorithm*
(`arXiv:2106.11577v3`).

## Main declarations

* `Papers.arxiv_2106_11577.fObj`, `Papers.arxiv_2106_11577.gVec`,
  `Papers.arxiv_2106_11577.feasibleSet`, `Papers.arxiv_2106_11577.IsOptimal`,
  `Papers.arxiv_2106_11577.convexOn_fObj`, `Papers.arxiv_2106_11577.convexOn_gVec_ofLp`:
  stochastic expectation-constrained convex optimization problem and feasibility/optimality API.
* `Papers.arxiv_2106_11577.augLagrangian`, `Papers.arxiv_2106_11577.slpmmSubObj`,
  `Papers.arxiv_2106_11577.slpmmSubGrad`, `Papers.arxiv_2106_11577.isMinOn_slpmmSubObj_iff`,
  `Papers.arxiv_2106_11577.existsUnique_isMinOn_slpmmSubObj`,
  `Papers.arxiv_2106_11577.slpmmStep`, `Papers.arxiv_2106_11577.slpmmDualStep`:
  linearized augmented Lagrangian and unique continuous primal-dual SLPMM step operators.
* `Papers.arxiv_2106_11577.slpmmState`, `Papers.arxiv_2106_11577.slpmmPrimal`,
  `Papers.arxiv_2106_11577.slpmmDual`, `Papers.arxiv_2106_11577.slpmmAvg`,
  `Papers.arxiv_2106_11577.measurable_slpmmState`: coupled primal-dual stochastic process,
  Cesàro average, and prefix-filtration measurability.
* `Papers.arxiv_2106_11577.beta0`, `Papers.arxiv_2106_11577.vartheta`,
  `Papers.arxiv_2106_11577.kappa0`, `Papers.arxiv_2106_11577.kappa1`,
  `Papers.arxiv_2106_11577.kappa2`, `Papers.arxiv_2106_11577.kappa3`,
  `Papers.arxiv_2106_11577.kappaBar`, `Papers.arxiv_2106_11577.psi`,
  `Papers.arxiv_2106_11577.phi`, `Papers.arxiv_2106_11577.theta1`,
  `Papers.arxiv_2106_11577.theta2`, `Papers.arxiv_2106_11577.theta3`,
  `Papers.arxiv_2106_11577.theta4`, `Papers.arxiv_2106_11577.theta5`:
  drift and convergence-rate constants.

## Source correspondence

* Section 1 (``, ``): `fObj`, `gVec`, `feasibleSet`, `IsOptimal`,
  `convexOn_fObj`, `convexOn_gVec_ofLp`.
* Section 2, Algorithm 1 (``, ``, ``, ``,
  ``, ``, ``): `augLagrangian`, `slpmmSubObj`,
  `slpmmStep`, `slpmmDualStep`, `slpmmState`, `slpmmPrimal`, `slpmmDual`, `measurable_slpmmState`,
  `beta0`, `vartheta`, `kappa0`, `kappa1`, `kappa2`, `kappa3`, `psi`, `phi`.
* Section 3 (``, ``): `slpmmAvg`, `kappaBar`.
* Section 4 (``, ``, ``):
  `theta1`, `theta2`, `theta3`, `theta4`, `theta5`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2106_11577

/-! ### Stochastic expectation-constrained problem and optimality -/

section Problem

variable {n p : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- Objective expectation function `f x = ∫ z, F x z ∂Pξ`. -/
noncomputable def fObj (Pξ : Measure Ξ)
    (F : EuclideanSpace ℝ (Fin n) → Ξ → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ z, F x z ∂Pξ

/-- Definitional formula for `fObj`. -/
lemma fObj_def (Pξ : Measure Ξ) (F : EuclideanSpace ℝ (Fin n) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fObj Pξ F x = ∫ z, F x z ∂Pξ := rfl

/-- Vector-valued constraint expectation `g x = ∫ z, G x z ∂Pξ`. -/
noncomputable def gVec (Pξ : Measure Ξ)
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  ∫ z, G x z ∂Pξ

/-- Definitional formula for `gVec`. -/
lemma gVec_def (Pξ : Measure Ξ)
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) :
    gVec Pξ G x = ∫ z, G x z ∂Pξ := rfl

/-- Coordinate `i` of `gVec Pξ G x` equals `∫ z, (G x z).ofLp i ∂Pξ` when `G x` is
`Pξ`-integrable. -/
@[simp] lemma gVec_ofLp_apply {Pξ : Measure Ξ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} (hG : Integrable (G x) Pξ) (i : Fin p) :
    (gVec Pξ G x).ofLp i = ∫ z, (G x z).ofLp i ∂Pξ := by
  let proj : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := EuclideanSpace.proj i
  rw [gVec_def]
  exact (ContinuousLinearMap.integral_comp_comm proj hG).symm

/-- Feasible set `Φ = {x ∈ C | ∀ i, (gVec Pξ G x).ofLp i ≤ 0}`. -/
def feasibleSet (C : Set (EuclideanSpace ℝ (Fin n))) (Pξ : Measure Ξ)
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ C | ∀ i : Fin p, (gVec Pξ G x).ofLp i ≤ 0}

/-- Definitional equality for `feasibleSet`. -/
lemma feasibleSet_def (C : Set (EuclideanSpace ℝ (Fin n))) (Pξ : Measure Ξ)
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)) :
    feasibleSet C Pξ G = {x ∈ C | ∀ i : Fin p, (gVec Pξ G x).ofLp i ≤ 0} := rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp] lemma mem_feasibleSet_iff {C : Set (EuclideanSpace ℝ (Fin n))} {Pξ : Measure Ξ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ feasibleSet C Pξ G ↔ x ∈ C ∧ ∀ i : Fin p, (gVec Pξ G x).ofLp i ≤ 0 := Iff.rfl

/-- `xStar` is an optimal solution minimizing `fObj Pξ F` over `feasibleSet C Pξ G`. -/
def IsOptimal (C : Set (EuclideanSpace ℝ (Fin n))) (Pξ : Measure Ξ)
    (F : EuclideanSpace ℝ (Fin n) → Ξ → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xStar ∈ feasibleSet C Pξ G ∧ IsMinOn (fObj Pξ F) (feasibleSet C Pξ G) xStar

/-- Definitional formula for `IsOptimal`. -/
lemma isOptimal_def (C : Set (EuclideanSpace ℝ (Fin n))) (Pξ : Measure Ξ)
    (F : EuclideanSpace ℝ (Fin n) → Ξ → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsOptimal C Pξ F G xStar =
      (xStar ∈ feasibleSet C Pξ G ∧ IsMinOn (fObj Pξ F) (feasibleSet C Pξ G) xStar) := rfl

/-- Characterization of `IsOptimal`. -/
@[simp] lemma isOptimal_iff {C : Set (EuclideanSpace ℝ (Fin n))} {Pξ : Measure Ξ}
    {F : EuclideanSpace ℝ (Fin n) → Ξ → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsOptimal C Pξ F G xStar ↔
      xStar ∈ feasibleSet C Pξ G ∧ ∀ z ∈ feasibleSet C Pξ G, fObj Pξ F xStar ≤ fObj Pξ F z :=
  Iff.rfl

/-- Convexity of `fObj` on `C` inherited from `Pξ`-integrability and pointwise convexity of
`F (·, z)`. -/
theorem convexOn_fObj {C : Set (EuclideanSpace ℝ (Fin n))} {Pξ : Measure Ξ}
    {F : EuclideanSpace ℝ (Fin n) → Ξ → ℝ} (hC : Convex ℝ C)
    (hF_conv : ∀ z, ConvexOn ℝ C fun x ↦ F x z)
    (hF_int : ∀ x ∈ C, Integrable (F x) Pξ) :
    ConvexOn ℝ C (fObj Pξ F) := by
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [fObj_def, smul_eq_mul]
  have hxy : a • x + b • y ∈ C := hC hx hy ha hb hab
  have hpt : (fun z ↦ F (a • x + b • y) z) ≤ fun z ↦ a * F x z + b * F y z := fun z ↦
    by simpa [smul_eq_mul] using (hF_conv z).2 hx hy ha hb hab
  have hint_rhs : Integrable (fun z ↦ a * F x z + b * F y z) Pξ :=
    ((hF_int x hx).const_mul a).add ((hF_int y hy).const_mul b)
  calc ∫ z, F (a • x + b • y) z ∂Pξ
      ≤ ∫ z, (a * F x z + b * F y z) ∂Pξ := integral_mono (hF_int _ hxy) hint_rhs hpt
    _ = a * ∫ z, F x z ∂Pξ + b * ∫ z, F y z ∂Pξ := by
        rw [integral_add ((hF_int x hx).const_mul a) ((hF_int y hy).const_mul b),
          integral_const_mul, integral_const_mul]

/-- Convexity of each coordinate `(gVec Pξ G ·).ofLp i` on `C`. -/
theorem convexOn_gVec_ofLp {C : Set (EuclideanSpace ℝ (Fin n))} {Pξ : Measure Ξ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)} (hC : Convex ℝ C)
    (hG_conv : ∀ i z, ConvexOn ℝ C fun x ↦ (G x z).ofLp i)
    (hG_int : ∀ x ∈ C, Integrable (G x) Pξ) (i : Fin p) :
    ConvexOn ℝ C fun x ↦ (gVec Pξ G x).ofLp i := by
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only
  simp only [smul_eq_mul]
  have hxy : a • x + b • y ∈ C := hC hx hy ha hb hab
  rw [gVec_ofLp_apply (hG_int _ hxy) i, gVec_ofLp_apply (hG_int x hx) i,
    gVec_ofLp_apply (hG_int y hy) i]
  have hproj : ∀ u ∈ C, Integrable (fun z ↦ (G u z).ofLp i) Pξ := fun u hu ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).integrable_comp (hG_int u hu)
  have hpt : (fun z ↦ (G (a • x + b • y) z).ofLp i) ≤
      fun z ↦ a * (G x z).ofLp i + b * (G y z).ofLp i := fun z ↦ by
    simpa [smul_eq_mul] using (hG_conv i z).2 hx hy ha hb hab
  have hint_rhs : Integrable (fun z ↦ a * (G x z).ofLp i + b * (G y z).ofLp i) Pξ :=
    ((hproj x hx).const_mul a).add ((hproj y hy).const_mul b)
  calc ∫ z, (G (a • x + b • y) z).ofLp i ∂Pξ
      ≤ ∫ z, (a * (G x z).ofLp i + b * (G y z).ofLp i) ∂Pξ :=
        integral_mono (hproj _ hxy) hint_rhs hpt
    _ = a * ∫ z, (G x z).ofLp i ∂Pξ + b * ∫ z, (G y z).ofLp i ∂Pξ := by
        rw [integral_add ((hproj x hx).const_mul a) ((hproj y hy).const_mul b),
          integral_const_mul, integral_const_mul]

omit [MeasurableSpace Ξ] in
/-- If `F (·, z)` admits bounded subgradients on a bounded set `C`, then `|F x z - F x₀ z|`
is uniformly bounded by `κf * R`. -/
theorem abs_sub_le_of_subgrad_bdd {C : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Ξ → ℝ}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {R κf : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R)
    (hv0_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z, F x z + ⟪v0 x z, y - x⟫_ℝ ≤ F y z)
    (hv0_bdd : ∀ x ∈ C, ∀ z, ‖v0 x z‖ ≤ κf)
    {x x₀ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (hx₀ : x₀ ∈ C) (z : Ξ) :
    |F x z - F x₀ z| ≤ κf * R := by
  have hκf : 0 ≤ κf := (norm_nonneg _).trans (hv0_bdd x hx z)
  have h1 : F x₀ z + ⟪v0 x₀ z, x - x₀⟫_ℝ ≤ F x z := hv0_sub x₀ hx₀ x hx z
  have h2 : F x z + ⟪v0 x z, x₀ - x⟫_ℝ ≤ F x₀ z := hv0_sub x hx x₀ hx₀ z
  have hb1 : |⟪v0 x₀ z, x - x₀⟫_ℝ| ≤ κf * R :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hv0_bdd x₀ hx₀ z) (hC_diam x hx x₀ hx₀) (norm_nonneg _) hκf)
  have hb2 : |⟪v0 x z, x₀ - x⟫_ℝ| ≤ κf * R :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hv0_bdd x hx z) (hC_diam x₀ hx₀ x hx) (norm_nonneg _) hκf)
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hb1).1, (abs_le.mp hb2).1]

/-- Strong measurability of `fObj Pξ F` from joint measurability of `F`. -/
theorem stronglyMeasurable_fObj {Pξ : Measure Ξ} [SFinite Pξ]
    {F : EuclideanSpace ℝ (Fin n) → Ξ → ℝ}
    (hF_meas : Measurable (Function.uncurry F)) :
    StronglyMeasurable (fObj Pξ F) :=
  hF_meas.stronglyMeasurable.integral_prod_right' (ν := Pξ)

/-- Strong measurability of `gVec Pξ G` from joint measurability of `G`. -/
theorem stronglyMeasurable_gVec {Pξ : Measure Ξ} [SFinite Pξ]
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    (hG_meas : Measurable (Function.uncurry G)) :
    StronglyMeasurable (gVec Pξ G) :=
  hG_meas.stronglyMeasurable.integral_prod_right' (ν := Pξ)

end Problem

/-! ### SLPMM augmented Lagrangian, subproblem differentiability, and `slpmmStep` -/

section Subproblem

variable {n p : ℕ}

/-- Linearized augmented Lagrangian function `ℒ^k_σ(x, λ)` evaluated at data
`(Fval, v0val, gval, vval)` around expansion point `y`. -/
noncomputable def augLagrangian (Fval : ℝ) (v0val y : EuclideanSpace ℝ (Fin n))
    (gval : EuclideanSpace ℝ (Fin p)) (vval : Fin p → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p)) : ℝ :=
  Fval + ⟪v0val, x - y⟫_ℝ +
    (1 / (2 * σ)) *
      (∑ i : Fin p, (max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x - y⟫_ℝ)) 0) ^ 2 -
        ‖lam‖ ^ 2)

/-- Definitional formula for `augLagrangian`. -/
lemma augLagrangian_def (Fval : ℝ) (v0val y : EuclideanSpace ℝ (Fin n))
    (gval : EuclideanSpace ℝ (Fin p)) (vval : Fin p → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p)) :
    augLagrangian Fval v0val y gval vval σ x lam =
      Fval + ⟪v0val, x - y⟫_ℝ +
        (1 / (2 * σ)) *
          (∑ i : Fin p, (max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x - y⟫_ℝ)) 0) ^ 2 -
            ‖lam‖ ^ 2) := rfl

/-- Reduced SLPMM proximal subproblem objective (omitting terms constant in `x`). -/
noncomputable def slpmmSubObj (σ α : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin p)) (v0val : EuclideanSpace ℝ (Fin n))
    (gval : EuclideanSpace ℝ (Fin p)) (vval : Fin p → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪v0val, x - y⟫_ℝ +
    (1 / (2 * σ)) *
      ∑ i : Fin p, (max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x - y⟫_ℝ)) 0) ^ 2 +
    (α / 2) * ‖x - y‖ ^ 2

/-- Definitional formula for `slpmmSubObj`. -/
lemma slpmmSubObj_def (σ α : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin p)) (v0val : EuclideanSpace ℝ (Fin n))
    (gval : EuclideanSpace ℝ (Fin p)) (vval : Fin p → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    slpmmSubObj σ α y lam v0val gval vval x =
      ⟪v0val, x - y⟫_ℝ +
        (1 / (2 * σ)) *
          ∑ i : Fin p, (max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x - y⟫_ℝ)) 0) ^ 2 +
        (α / 2) * ‖x - y‖ ^ 2 := rfl

/-- Gradient vector `∇_x ℒ^k_σ(x, λ) + α (x - y)` of `slpmmSubObj` at `x`. -/
noncomputable def slpmmSubGrad (σ α : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin p)) (v0val : EuclideanSpace ℝ (Fin n))
    (gval : EuclideanSpace ℝ (Fin p)) (vval : Fin p → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  v0val +
    ∑ i : Fin p, max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x - y⟫_ℝ)) 0 • vval i +
    α • (x - y)

/-- Definitional formula for `slpmmSubGrad`. -/
lemma slpmmSubGrad_def (σ α : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin p)) (v0val : EuclideanSpace ℝ (Fin n))
    (gval : EuclideanSpace ℝ (Fin p)) (vval : Fin p → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    slpmmSubGrad σ α y lam v0val gval vval x =
      v0val +
        ∑ i : Fin p, max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x - y⟫_ℝ)) 0 • vval i +
        α • (x - y) := rfl

/-- Minimizing `augLagrangian ... + (α / 2) * ‖x - y‖ ^ 2` over `C` is equivalent to
minimizing `slpmmSubObj`. -/
@[simp] lemma isMinOn_augLagrangian_add_iff {C : Set (EuclideanSpace ℝ (Fin n))}
    {Fval σ α : ℝ} {v0val y xStar : EuclideanSpace ℝ (Fin n)}
    {gval lam : EuclideanSpace ℝ (Fin p)} {vval : Fin p → EuclideanSpace ℝ (Fin n)} :
    IsMinOn (fun x ↦ augLagrangian Fval v0val y gval vval σ x lam + (α / 2) * ‖x - y‖ ^ 2)
      C xStar ↔ IsMinOn (slpmmSubObj σ α y lam v0val gval vval) C xStar := by
  simp only [isMinOn_iff, augLagrangian_def, slpmmSubObj_def]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩ <;> have h' := h x hx <;> linarith

/-- Explicit derivative of `t ↦ (max t 0) ^ 2` at every `t₀ : ℝ`. -/
theorem hasDerivAt_posPartSq (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max t 0) ^ 2) (2 * max t₀ 0) t₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hbd : ∀ h : ℝ,
      ‖(max (t₀ + h) 0) ^ 2 - (max t₀ 0) ^ 2 - h * (2 * max t₀ 0)‖ ≤ ‖h‖ * ‖h‖ := fun h ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sq]
    rcases le_total (t₀ + h) 0 with h1 | h1 <;> rcases le_total t₀ 0 with h0 | h0
    · rw [max_eq_right h1, max_eq_right h0, sq_abs]
      norm_num
      positivity
    · rw [max_eq_right h1, max_eq_left h0, abs_le]
      constructor <;> nlinarith [sq_nonneg (t₀ + h), sq_abs h]
    · rw [max_eq_left h1, max_eq_right h0, abs_le]
      constructor <;> nlinarith [sq_nonneg t₀, sq_nonneg h, sq_abs h]
    · rw [max_eq_left h1, max_eq_left h0,
        show (t₀ + h) ^ 2 - t₀ ^ 2 - h * (2 * t₀) = h ^ 2 by ring, abs_of_nonneg (sq_nonneg h),
        sq_abs h]
  have hbig : (fun h : ℝ ↦ (max (t₀ + h) 0) ^ 2 - (max t₀ 0) ^ 2 - h * (2 * max t₀ 0))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h * h) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h ↦ by
      simpa [Real.norm_eq_abs, norm_mul] using hbd h)
  have hid : (fun h : ℝ ↦ h * h) =o[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h) := by
    have h1 : (fun h : ℝ ↦ h) =o[𝓝 (0 : ℝ)] (1 : ℝ → ℝ) := Asymptotics.isLittleO_id_one
    simpa [mul_one] using (Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (𝓝 (0 : ℝ))).mul_isLittleO h1
  exact hbig.trans_isLittleO hid

/-- Every `x : EuclideanSpace ℝ (Fin n)` has Fréchet derivative
`innerSL ℝ (slpmmSubGrad σ α y lam v0val gval vval x)` for `slpmmSubObj` when `0 < σ`. -/
theorem hasFDerivAt_slpmmSubObj {σ α : ℝ} (hσ : 0 < σ) (y : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin p)) (v0val : EuclideanSpace ℝ (Fin n))
    (gval : EuclideanSpace ℝ (Fin p)) (vval : Fin p → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (slpmmSubObj σ α y lam v0val gval vval)
      (innerSL ℝ (slpmmSubGrad σ α y lam v0val gval vval x)) x := by
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z - y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const y
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪v0val, z - y⟫_ℝ)
      (innerSL ℝ v0val) x := by
    convert HasFDerivAt.inner (𝕜 := ℝ) (hasFDerivAt_const v0val x) hsub using 1
    ext w; simp
  have hterm : ∀ i : Fin p,
      HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin n) ↦
          (max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, z - y⟫_ℝ)) 0) ^ 2)
        ((2 * max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x - y⟫_ℝ)) 0 * σ) •
          innerSL ℝ (vval i)) x := fun i ↦ by
    have hi : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪vval i, z - y⟫_ℝ)
        (innerSL ℝ (vval i)) x := by
      convert HasFDerivAt.inner (𝕜 := ℝ) (hasFDerivAt_const (vval i) x) hsub using 1
      ext w; simp
    have haff : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin n) ↦
          lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, z - y⟫_ℝ))
        (σ • innerSL ℝ (vval i)) x := by
      simpa using ((hi.const_add (gval.ofLp i)).const_mul σ).const_add (lam.ofLp i)
    simpa [Function.comp_def, smul_smul] using
      (hasDerivAt_posPartSq (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x - y⟫_ℝ))).comp_hasFDerivAt
        x haff
  have hsum : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        (1 / (2 * σ)) *
          ∑ i : Fin p, (max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, z - y⟫_ℝ)) 0) ^ 2)
      ((1 / (2 * σ)) •
        ∑ i : Fin p,
          (2 * max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x - y⟫_ℝ)) 0 * σ) •
            innerSL ℝ (vval i)) x :=
    (HasFDerivAt.fun_sum fun i _ ↦ hterm i).const_mul (1 / (2 * σ))
  have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (α / 2) * ‖z - y‖ ^ 2)
      (α • innerSL ℝ (x - y)) x := by
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - y‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (x - y)) x := by
      have hin := HasFDerivAt.inner (𝕜 := ℝ) hsub hsub
      convert hin using 1
      · ext z; rw [real_inner_self_eq_norm_sq]
      · ext w
        simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
          ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, real_inner_comm w (x - y)]
        ring
    convert hsq.const_mul (α / 2) using 1
    ext w; simp [smul_smul]
  have htot := (hlin.add hsum).add hnorm
  have heq :
      (innerSL ℝ v0val) +
        ((1 / (2 * σ)) •
          ∑ i : Fin p,
            (2 * max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x - y⟫_ℝ)) 0 * σ) •
              innerSL ℝ (vval i)) +
        (α • innerSL ℝ (x - y)) =
      innerSL ℝ (slpmmSubGrad σ α y lam v0val gval vval x) := by
    ext w
    simp only [slpmmSubGrad_def, innerSL_apply_apply, inner_add_left, sum_inner, inner_smul_left,
      RCLike.conj_to_real]
    have hleft :
        ((innerSL ℝ v0val) +
            ((1 / (2 * σ)) •
              ∑ i : Fin p,
                (2 * max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x - y⟫_ℝ)) 0 * σ) •
                  innerSL ℝ (vval i)) +
            (α • innerSL ℝ (x - y))) w =
        ⟪v0val, w⟫_ℝ +
          (1 / (2 * σ)) *
            ∑ i : Fin p,
              (2 * max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x - y⟫_ℝ)) 0 * σ) *
                ⟪vval i, w⟫_ℝ +
          α * ⟪x - y, w⟫_ℝ := by
      simp [innerSL_apply_apply, smul_eq_mul, inner_sub_left]
    rw [hleft, Finset.mul_sum]
    have hcoord :
        ∑ i : Fin p,
          (1 / (2 * σ)) *
            ((2 * max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x - y⟫_ℝ)) 0 * σ) *
              ⟪vval i, w⟫_ℝ) =
        ∑ i : Fin p,
          max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x - y⟫_ℝ)) 0 * ⟪vval i, w⟫_ℝ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hσ.ne']
    rw [hcoord]
  rwa [heq] at htot

/-- Monotonicity of `slpmmSubGrad` along `x`:
`α * ‖x₁ - x₂‖ ^ 2 ≤ ⟪slpmmSubGrad ... x₁ - slpmmSubGrad ... x₂, x₁ - x₂⟫_ℝ` for `0 < σ`. -/
theorem alpha_norm_sq_le_inner_sub_slpmmSubGrad {σ : ℝ} (hσ : 0 < σ) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (v0val : EuclideanSpace ℝ (Fin n)) (gval : EuclideanSpace ℝ (Fin p))
    (vval : Fin p → EuclideanSpace ℝ (Fin n)) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    α * ‖x₁ - x₂‖ ^ 2 ≤
      ⟪slpmmSubGrad σ α y lam v0val gval vval x₁ -
        slpmmSubGrad σ α y lam v0val gval vval x₂, x₁ - x₂⟫_ℝ := by
  have hdiff : slpmmSubGrad σ α y lam v0val gval vval x₁ -
      slpmmSubGrad σ α y lam v0val gval vval x₂ =
      (∑ i : Fin p,
        (max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x₁ - y⟫_ℝ)) 0 -
          max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x₂ - y⟫_ℝ)) 0) • vval i) +
      α • (x₁ - x₂) := by
    simp only [slpmmSubGrad_def]
    have hsum :
        (∑ i : Fin p, max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x₁ - y⟫_ℝ)) 0 • vval i) -
        (∑ i : Fin p, max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x₂ - y⟫_ℝ)) 0 • vval i) =
        ∑ i : Fin p,
          (max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x₁ - y⟫_ℝ)) 0 -
            max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x₂ - y⟫_ℝ)) 0) • vval i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sub_smul]
    have hquad : α • (x₁ - y) - α • (x₂ - y) = α • (x₁ - x₂) := by module
    calc v0val +
          (∑ i : Fin p, max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x₁ - y⟫_ℝ)) 0 • vval i) +
          α • (x₁ - y) -
          (v0val +
            (∑ i : Fin p, max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x₂ - y⟫_ℝ)) 0 • vval i) +
            α • (x₂ - y))
        = ((∑ i : Fin p, max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x₁ - y⟫_ℝ)) 0 • vval i) -
            (∑ i : Fin p, max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x₂ - y⟫_ℝ)) 0 • vval i)) +
          (α • (x₁ - y) - α • (x₂ - y)) := by abel
      _ = _ := by rw [hsum, hquad]
  rw [hdiff, inner_add_left, sum_inner, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]
  have hsum_nn : 0 ≤ ∑ i : Fin p,
      ⟪(max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x₁ - y⟫_ℝ)) 0 -
        max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x₂ - y⟫_ℝ)) 0) • vval i, x₁ - x₂⟫_ℝ := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real]
    set t₁ : ℝ := lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x₁ - y⟫_ℝ)
    set t₂ : ℝ := lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, x₂ - y⟫_ℝ)
    have ht : t₁ - t₂ = σ * ⟪vval i, x₁ - x₂⟫_ℝ := by
      rw [show x₁ - x₂ = (x₁ - y) - (x₂ - y) by abel, inner_sub_right]
      dsimp only [t₁, t₂]
      ring
    have hmon : 0 ≤ (max t₁ 0 - max t₂ 0) * (t₁ - t₂) := by
      rcases le_total t₁ t₂ with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (max_le_max_right 0 hle))
          (sub_nonpos.mpr hle)
      · exact mul_nonneg (sub_nonneg.mpr (max_le_max_right 0 hle)) (sub_nonneg.mpr hle)
    rw [ht] at hmon
    have hmon' : 0 ≤ ((max t₁ 0 - max t₂ 0) * ⟪vval i, x₁ - x₂⟫_ℝ) * σ := by linarith
    exact nonneg_of_mul_nonneg_left hmon' hσ
  linarith

/-- Convexity of `slpmmSubObj` for `0 < σ` and `0 ≤ α`. -/
theorem convexOn_slpmmSubObj {σ α : ℝ} (hσ : 0 < σ) (hα : 0 ≤ α)
    (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (v0val : EuclideanSpace ℝ (Fin n)) (gval : EuclideanSpace ℝ (Fin p))
    (vval : Fin p → EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (slpmmSubObj σ α y lam v0val gval vval) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  let γ : ℝ → ℝ := fun t ↦ slpmmSubObj σ α y lam v0val gval vval (x + t • (z - x))
  let γ' : ℝ → ℝ := fun t ↦
    ⟪slpmmSubGrad σ α y lam v0val gval vval (x + t • (z - x)), z - x⟫_ℝ
  have hderiv : ∀ t : ℝ, HasDerivAt γ (γ' t) t := fun t ↦ by
    have hc : HasDerivAt (fun s : ℝ ↦ x + s • (z - x)) (z - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (z - x)).const_add x
    convert (hasFDerivAt_slpmmSubObj (α := α) hσ y lam v0val gval vval
      (x + t • (z - x))).comp_hasDerivAt t hc using 1
    · rfl
    · simp [γ', innerSL_apply_apply]
  have hmono : MonotoneOn γ' Set.univ := fun t₁ _ t₂ _ hle ↦ by
    dsimp only [γ']
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have htpos : 0 < t₂ - t₁ := sub_pos.mpr hlt
      have hvec : (x + t₂ • (z - x)) - (x + t₁ • (z - x)) = (t₂ - t₁) • (z - x) := by module
      have hbd := (mul_nonneg hα (sq_nonneg _)).trans
        (alpha_norm_sq_le_inner_sub_slpmmSubGrad hσ α y lam v0val gval vval
          (x + t₂ • (z - x)) (x + t₁ • (z - x)))
      simp only [hvec, inner_sub_left, inner_smul_right] at hbd
      have hsub_nn : 0 ≤ ⟪slpmmSubGrad σ α y lam v0val gval vval (x + t₂ • (z - x)), z - x⟫_ℝ -
          ⟪slpmmSubGrad σ α y lam v0val gval vval (x + t₁ • (z - x)), z - x⟫_ℝ :=
        nonneg_of_mul_nonneg_right (by linarith) htpos
      linarith
  have hderiv_eq : deriv γ = γ' := funext fun t ↦ (hderiv t).deriv
  have hγ_conv : ConvexOn ℝ Set.univ γ := by
    rw [← hderiv_eq, ← interior_univ] at hmono
    refine hmono.convexOn_of_deriv convex_univ
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) ?_
    rw [interior_univ]
    exact fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt
  have hb0 : 0 ≤ b := hb
  have ha0 : 0 ≤ 1 - b := by linarith
  have hseg := hγ_conv.2 (x := (0 : ℝ)) (y := (1 : ℝ)) trivial trivial
    ha0 hb0 (sub_add_cancel 1 b)
  have hcomb : a • x + b • z = x + b • (z - x) := by
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    module
  have hy0 : γ 0 = slpmmSubObj σ α y lam v0val gval vval x := by simp [γ]
  have hy1 : γ 1 = slpmmSubObj σ α y lam v0val gval vval z := by simp [γ]
  have hyb : γ b = slpmmSubObj σ α y lam v0val gval vval (a • x + b • z) := by
    dsimp only [γ]; rw [hcomb]
  simp only [smul_eq_mul, hy0, hy1] at hseg ⊢
  rw [show (1 - b) * 0 + b * 1 = b by ring, hyb] at hseg
  have ha_eq : 1 - b = a := by linarith
  rwa [ha_eq] at hseg

/-- First-order variational inequality characterization of constrained minimizers of
`slpmmSubObj` on a convex set `C` (`0 < σ`, `0 ≤ α`). -/
theorem isMinOn_slpmmSubObj_iff {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 ≤ α) (y : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin p)) (v0val : EuclideanSpace ℝ (Fin n))
    (gval : EuclideanSpace ℝ (Fin p)) (vval : Fin p → EuclideanSpace ℝ (Fin n))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ C) :
    IsMinOn (slpmmSubObj σ α y lam v0val gval vval) C xStar ↔
      ∀ z ∈ C, 0 ≤ ⟪slpmmSubGrad σ α y lam v0val gval vval xStar, z - xStar⟫_ℝ := by
  have hconv := convexOn_slpmmSubObj hσ hα y lam v0val gval vval
  have hdiff := hasFDerivAt_slpmmSubObj (α := α) hσ y lam v0val gval vval xStar
  refine ⟨fun hmin z hz ↦ ?_, fun hvi z hz ↦ ?_⟩
  · let γ : ℝ → ℝ := fun t ↦ slpmmSubObj σ α y lam v0val gval vval (xStar + t • (z - xStar))
    have hline : HasDerivAt γ
        ⟪slpmmSubGrad σ α y lam v0val gval vval xStar, z - xStar⟫_ℝ 0 := by
      have hc : HasDerivAt (fun t : ℝ ↦ xStar + t • (z - xStar)) (z - xStar) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - xStar)).const_add xStar
      convert hdiff.comp_hasDerivAt_of_eq 0 hc (by simp) using 1
      · rfl
      · simp [innerSL_apply_apply]
    have hgs : Tendsto (slope γ 0) (𝓝[>] 0)
        (𝓝 ⟪slpmmSubGrad σ α y lam v0val gval vval xStar, z - xStar⟫_ℝ) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hline.hasDerivWithinAt
    have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ slope γ 0 t := by
      refine mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
      have htC : xStar + t • (z - xStar) ∈ C := by
        have hcomb := hC hxStar hz (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
        convert hcomb using 1
        module
      simp only [slope_def_field, γ, sub_zero, zero_smul, add_zero]
      exact div_nonneg (sub_nonneg.mpr (hmin htC)) ht.1.le
    exact ge_of_tendsto hgs hnonneg
  · have htan :=
      (strongConvexOn_zero.mpr (hconv.subset (subset_univ C) hC)).add_add_le_of_hasFDerivWithinAt
        hxStar hz hdiff.hasFDerivWithinAt
    simp only [innerSL_apply_apply, zero_div, zero_mul, add_zero] at htan
    exact le_trans (le_add_of_nonneg_right (hvi z hz)) htan

/-- Two-point variational perturbation bound for constrained minimizers of `slpmmSubObj`. -/
theorem norm_sub_le_of_isMinOn_slpmmSubObj_two {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : Convex ℝ C) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {y₁ y₂ x₁ x₂ : EuclideanSpace ℝ (Fin n)} {lam₁ lam₂ : EuclideanSpace ℝ (Fin p)}
    {v0₁ v0₂ : EuclideanSpace ℝ (Fin n)} {g₁ g₂ : EuclideanSpace ℝ (Fin p)}
    {v₁ v₂ : Fin p → EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C)
    (hmin₁ : IsMinOn (slpmmSubObj σ α y₁ lam₁ v0₁ g₁ v₁) C x₁)
    (hmin₂ : IsMinOn (slpmmSubObj σ α y₂ lam₂ v0₂ g₂ v₂) C x₂) :
    ‖x₁ - x₂‖ ≤ (1 / α) *
      ‖slpmmSubGrad σ α y₁ lam₁ v0₁ g₁ v₁ x₁ - slpmmSubGrad σ α y₂ lam₂ v0₂ g₂ v₂ x₁‖ := by
  have hvi₁ := (isMinOn_slpmmSubObj_iff hC hσ hα.le y₁ lam₁ v0₁ g₁ v₁ hx₁).mp hmin₁ x₂ hx₂
  have hvi₂ := (isMinOn_slpmmSubObj_iff hC hσ hα.le y₂ lam₂ v0₂ g₂ v₂ hx₂).mp hmin₂ x₁ hx₁
  have hmono := alpha_norm_sq_le_inner_sub_slpmmSubGrad hσ α y₂ lam₂ v0₂ g₂ v₂ x₁ x₂
  set G₁ := slpmmSubGrad σ α y₁ lam₁ v0₁ g₁ v₁ x₁
  set G₂₁ := slpmmSubGrad σ α y₂ lam₂ v0₂ g₂ v₂ x₁
  set G₂₂ := slpmmSubGrad σ α y₂ lam₂ v0₂ g₂ v₂ x₂
  rw [show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right] at hvi₁
  have hsum : 0 ≤ ⟪G₁ - G₂₂, x₂ - x₁⟫_ℝ := by
    rw [inner_sub_left, show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right, inner_neg_right]
    linarith
  have hsplit : ⟪G₁ - G₂₂, x₂ - x₁⟫_ℝ =
      ⟪G₁ - G₂₁, x₂ - x₁⟫_ℝ - ⟪G₂₁ - G₂₂, x₁ - x₂⟫_ℝ := by
    rw [show G₁ - G₂₂ = (G₁ - G₂₁) + (G₂₁ - G₂₂) by abel, inner_add_left,
      show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right, inner_neg_right]
    ring
  have hcs : ⟪G₁ - G₂₁, x₂ - x₁⟫_ℝ ≤ ‖G₁ - G₂₁‖ * ‖x₁ - x₂‖ := by
    rw [norm_sub_rev x₁ x₂]
    exact real_inner_le_norm _ _
  have hsq : α * ‖x₁ - x₂‖ * ‖x₁ - x₂‖ ≤ ‖G₁ - G₂₁‖ * ‖x₁ - x₂‖ := by
    have : α * ‖x₁ - x₂‖ ^ 2 ≤ ‖G₁ - G₂₁‖ * ‖x₁ - x₂‖ := by linarith
    simpa [sq, mul_assoc] using this
  rcases eq_or_lt_of_le (norm_nonneg (x₁ - x₂)) with h0 | hpos
  · rw [← h0]; positivity
  · have hmul := le_of_mul_le_mul_right hsq hpos
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hα]
    exact hmul

/-- Compactness of a closed subset of `EuclideanSpace ℝ (Fin n)` with bounded diameter. -/
theorem isCompact_of_isClosed_diam_le {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_closed : IsClosed C) {R : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R) :
    IsCompact C := by
  refine Metric.isCompact_of_isClosed_isBounded hC_closed ?_
  rw [isBounded_iff_forall_norm_le]
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  · refine ⟨‖x₀‖ + max R 0, fun x hx ↦ ?_⟩
    have h1 := norm_sub_norm_le x x₀
    have h2 := (hC_diam x hx x₀ hx₀).trans (le_max_left R 0)
    linarith

/-- Existence and uniqueness of the SLPMM subproblem minimizer on a nonempty compact convex set
`C` for `0 < σ` and `0 < α`. -/
theorem existsUnique_isMinOn_slpmmSubObj {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (y : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin p)) (v0val : EuclideanSpace ℝ (Fin n))
    (gval : EuclideanSpace ℝ (Fin p)) (vval : Fin p → EuclideanSpace ℝ (Fin n)) :
    ∃! xStar, xStar ∈ C ∧ IsMinOn (slpmmSubObj σ α y lam v0val gval vval) C xStar := by
  have hcont : Continuous (slpmmSubObj σ α y lam v0val gval vval) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasFDerivAt_slpmmSubObj hσ y lam v0val gval vval x).continuousAt
  obtain ⟨xStar, hxStar, hmin⟩ :=
    hcont.continuousOn.lowerSemicontinuousOn.exists_isMinOn hC_ne hC_comp
  refine ⟨xStar, ⟨hxStar, hmin⟩, fun x' ⟨hx', hmin'⟩ ↦ ?_⟩
  have hdist := norm_sub_le_of_isMinOn_slpmmSubObj_two hC_conv hσ hα hx' hxStar hmin' hmin
  simp only [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hdist
  exact hdist

/-- Unique primal SLPMM subproblem minimizer on `C`. -/
noncomputable def slpmmStep (C : Set (EuclideanSpace ℝ (Fin n))) (σ α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (v0val : EuclideanSpace ℝ (Fin n)) (gval : EuclideanSpace ℝ (Fin p))
    (vval : Fin p → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (∃ x ∈ C, IsMinOn (slpmmSubObj σ α y lam v0val gval vval) C x)
    (Classical.propDecidable _) Classical.choose (fun _ ↦ y)

/-- Definitional formula for `slpmmStep`. -/
lemma slpmmStep_def (C : Set (EuclideanSpace ℝ (Fin n))) (σ α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (v0val : EuclideanSpace ℝ (Fin n)) (gval : EuclideanSpace ℝ (Fin p))
    (vval : Fin p → EuclideanSpace ℝ (Fin n)) :
    slpmmStep C σ α y lam v0val gval vval =
      @dite _ (∃ x ∈ C, IsMinOn (slpmmSubObj σ α y lam v0val gval vval) C x)
        (Classical.propDecidable _) Classical.choose (fun _ ↦ y) := rfl

/-- `slpmmStep` lies in `C` whenever `C` is nonempty, compact, and convex (`0 < σ`, `0 < α`). -/
theorem slpmmStep_mem {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (y : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin p)) (v0val : EuclideanSpace ℝ (Fin n))
    (gval : EuclideanSpace ℝ (Fin p)) (vval : Fin p → EuclideanSpace ℝ (Fin n)) :
    slpmmStep C σ α y lam v0val gval vval ∈ C := by
  obtain ⟨xStar, ⟨hxStar, hmin⟩, _⟩ :=
    existsUnique_isMinOn_slpmmSubObj hC_ne hC_comp hC_conv hσ hα y lam v0val gval vval
  have hex : ∃ x ∈ C, IsMinOn (slpmmSubObj σ α y lam v0val gval vval) C x := ⟨xStar, hxStar, hmin⟩
  rw [slpmmStep_def]
  split
  · rename_i hcond
    exact (Classical.choose_spec hcond).1
  · rename_i hcond
    exact absurd hex hcond

/-- `slpmmStep` minimizes `slpmmSubObj` on `C`. -/
theorem isMinOn_slpmmStep {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (y : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin p)) (v0val : EuclideanSpace ℝ (Fin n))
    (gval : EuclideanSpace ℝ (Fin p)) (vval : Fin p → EuclideanSpace ℝ (Fin n)) :
    IsMinOn (slpmmSubObj σ α y lam v0val gval vval) C
      (slpmmStep C σ α y lam v0val gval vval) := by
  obtain ⟨xStar, ⟨hxStar, hmin⟩, _⟩ :=
    existsUnique_isMinOn_slpmmSubObj hC_ne hC_comp hC_conv hσ hα y lam v0val gval vval
  have hex : ∃ x ∈ C, IsMinOn (slpmmSubObj σ α y lam v0val gval vval) C x := ⟨xStar, hxStar, hmin⟩
  rw [slpmmStep_def]
  split
  · rename_i hcond
    exact (Classical.choose_spec hcond).2
  · rename_i hcond
    exact absurd hex hcond

private lemma continuous_sum_finset {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Joint continuity of `slpmmStep C σ α` in `(y, lam, v0val, gval, vval)`. -/
theorem continuous_slpmmStep {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ×
        (Fin p → EuclideanSpace ℝ (Fin n)) ↦
      slpmmStep C σ α q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  rw [continuous_iff_continuousAt]
  intro q₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let Q := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ×
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ×
    (Fin p → EuclideanSpace ℝ (Fin n))
  let x₀ := slpmmStep C σ α q₀.1 q₀.2.1 q₀.2.2.1 q₀.2.2.2.1 q₀.2.2.2.2
  let gmap : Q → EuclideanSpace ℝ (Fin n) := fun q ↦
    slpmmSubGrad σ α q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 x₀
  have hgcont : Continuous gmap := by
    dsimp only [gmap, slpmmSubGrad]
    have hsum : Continuous (fun q : Q ↦
        ∑ i : Fin p,
          max (q.2.1.ofLp i + σ * (q.2.2.2.1.ofLp i + ⟪q.2.2.2.2 i, x₀ - q.1⟫_ℝ)) 0 •
            q.2.2.2.2 i) := by
      refine continuous_sum_finset Finset.univ _ fun i _ ↦ ?_
      have hi : Continuous (fun q : Q ↦
          q.2.1.ofLp i + σ * (q.2.2.2.1.ofLp i + ⟪q.2.2.2.2 i, x₀ - q.1⟫_ℝ)) :=
        ((PiLp.continuous_apply 2 _ i).comp continuous_snd.fst).add
          (continuous_const.mul (((PiLp.continuous_apply 2 _ i).comp continuous_snd.snd.snd.fst).add
            (((continuous_apply i).comp continuous_snd.snd.snd.snd).inner
              (continuous_const.sub continuous_fst))))
      exact (hi.max continuous_const).smul ((continuous_apply i).comp continuous_snd.snd.snd.snd)
    have hprox : Continuous (fun q : Q ↦ α • (x₀ - q.1)) :=
      (continuous_const (y := α)).smul ((continuous_const (y := x₀)).sub continuous_fst)
    exact (continuous_snd.snd.fst.add hsum).add hprox
  have hg0 := Metric.continuousAt_iff.mp (hgcont.continuousAt (x := q₀)) (α * ε) (mul_pos hα hε)
  obtain ⟨δ, hδ, hball⟩ := hg0
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  rw [dist_eq_norm, ← dist_eq_norm, dist_comm, dist_eq_norm]
  have h1 := norm_sub_le_of_isMinOn_slpmmSubObj_two hC_conv hσ hα
    (slpmmStep_mem hC_ne hC_comp hC_conv hσ hα q₀.1 q₀.2.1 q₀.2.2.1 q₀.2.2.2.1 q₀.2.2.2.2)
    (slpmmStep_mem hC_ne hC_comp hC_conv hσ hα q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    (isMinOn_slpmmStep hC_ne hC_comp hC_conv hσ hα q₀.1 q₀.2.1 q₀.2.2.1 q₀.2.2.2.1 q₀.2.2.2.2)
    (isMinOn_slpmmStep hC_ne hC_comp hC_conv hσ hα q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
  have h2 : ‖gmap q₀ - gmap q‖ < α * ε := by
    rw [← dist_eq_norm, dist_comm]
    exact hball hq
  calc ‖slpmmStep C σ α q₀.1 q₀.2.1 q₀.2.2.1 q₀.2.2.2.1 q₀.2.2.2.2 -
        slpmmStep C σ α q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2‖
      ≤ (1 / α) * ‖gmap q₀ - gmap q‖ := h1
    _ < (1 / α) * (α * ε) := mul_lt_mul_of_pos_left h2 (one_div_pos.mpr hα)
    _ = ε := by field_simp [hα.ne']

/-- Dual multiplier projection update `λ^{k+1} = [λ^k + σ (gval + V(xNext - y))]_+` onto
`ProperCone.nonnegOrthant (Fin p)`. -/
noncomputable def slpmmDualStep (σ : ℝ) (lam : EuclideanSpace ℝ (Fin p))
    (gval : EuclideanSpace ℝ (Fin p)) (vval : Fin p → EuclideanSpace ℝ (Fin n))
    (y xNext : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  (ProperCone.nonnegOrthant (Fin p)).proj
    (lam + σ • (gval + WithLp.toLp 2 fun i : Fin p ↦ ⟪vval i, xNext - y⟫_ℝ))

/-- Definitional formula for `slpmmDualStep`. -/
lemma slpmmDualStep_def (σ : ℝ) (lam : EuclideanSpace ℝ (Fin p))
    (gval : EuclideanSpace ℝ (Fin p)) (vval : Fin p → EuclideanSpace ℝ (Fin n))
    (y xNext : EuclideanSpace ℝ (Fin n)) :
    slpmmDualStep σ lam gval vval y xNext =
      (ProperCone.nonnegOrthant (Fin p)).proj
        (lam + σ • (gval + WithLp.toLp 2 fun i : Fin p ↦ ⟪vval i, xNext - y⟫_ℝ)) := rfl

/-- Coordinatewise positive-part formula for `slpmmDualStep`. -/
@[simp] lemma slpmmDualStep_ofLp_apply (σ : ℝ) (lam : EuclideanSpace ℝ (Fin p))
    (gval : EuclideanSpace ℝ (Fin p)) (vval : Fin p → EuclideanSpace ℝ (Fin n))
    (y xNext : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    (slpmmDualStep σ lam gval vval y xNext).ofLp i =
      max (lam.ofLp i + σ * (gval.ofLp i + ⟪vval i, xNext - y⟫_ℝ)) 0 := by
  simp only [slpmmDualStep_def, ProperCone.nonnegOrthant_proj_apply, WithLp.ofLp_add,
    WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- `slpmmDualStep` belongs to `ProperCone.nonnegOrthant (Fin p)`. -/
theorem slpmmDualStep_mem_nonnegOrthant (σ : ℝ) (lam : EuclideanSpace ℝ (Fin p))
    (gval : EuclideanSpace ℝ (Fin p)) (vval : Fin p → EuclideanSpace ℝ (Fin n))
    (y xNext : EuclideanSpace ℝ (Fin n)) :
    slpmmDualStep σ lam gval vval y xNext ∈ ProperCone.nonnegOrthant (Fin p) :=
  ProperCone.proj_mem _ _

/-- Joint continuity of `slpmmDualStep σ`. -/
theorem continuous_slpmmDualStep (σ : ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ×
        (Fin p → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) ↦
      slpmmDualStep σ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  dsimp only [slpmmDualStep]
  refine (ProperCone.continuous_proj _).comp ?_
  have hvec : Continuous (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ×
      (Fin p → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 fun i : Fin p ↦ ⟪q.2.2.1 i, q.2.2.2.2 - q.2.2.2.1⟫_ℝ) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      ((continuous_apply i).comp continuous_snd.snd.fst).inner
        (continuous_snd.snd.snd.snd.sub continuous_snd.snd.snd.fst))
  exact continuous_fst.add ((continuous_snd.fst.add hvec).const_smul σ)

private lemma continuous_slpmmTransition {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    Continuous (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ×
        (Fin p → EuclideanSpace ℝ (Fin n)) ↦
      (slpmmStep C σ α q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2,
       slpmmDualStep σ q.1.2 q.2.2.1 q.2.2.2 q.1.1
         (slpmmStep C σ α q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2))) := by
  let p1 := fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ×
      (Fin p → EuclideanSpace ℝ (Fin n)) ↦
    (q.1.1, q.1.2, q.2.1, q.2.2.1, q.2.2.2)
  have hp1 : Continuous p1 :=
    continuous_fst.fst.prodMk (continuous_fst.snd.prodMk
      (continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk continuous_snd.snd.snd)))
  have hx : Continuous (fun q ↦ slpmmStep C σ α (p1 q).1 (p1 q).2.1 (p1 q).2.2.1
      (p1 q).2.2.2.1 (p1 q).2.2.2.2) :=
    (continuous_slpmmStep hC_ne hC_comp hC_conv hσ hα).comp hp1
  let p2 := fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ×
      (Fin p → EuclideanSpace ℝ (Fin n)) ↦
    (q.1.2, q.2.2.1, q.2.2.2, q.1.1, slpmmStep C σ α q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
  have hp2 : Continuous p2 :=
    continuous_fst.snd.prodMk (continuous_snd.snd.fst.prodMk
      (continuous_snd.snd.snd.prodMk (continuous_fst.fst.prodMk hx)))
  have hlam : Continuous (fun q ↦ slpmmDualStep σ (p2 q).1 (p2 q).2.1 (p2 q).2.2.1
      (p2 q).2.2.2.1 (p2 q).2.2.2.2) :=
    (continuous_slpmmDualStep σ).comp hp2
  exact hx.prodMk hlam

end Subproblem

/-! ### SLPMM stochastic process `(x^k, λ^k)`, averaged iterate `x̂^K`, and measurability -/

section Process

variable {n p : ℕ} {Ξ Ω : Type*}

/-- Coupled SLPMM state `(x^k, λ^k)` initialized at `(x0, 0)`. -/
noncomputable def slpmmState (C : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) :
    ℕ → Ω → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)
  | 0, _ => (x0, 0)
  | k + 1, ω =>
    let st := slpmmState C G v0 v σ α x0 ξ k ω
    let xNext := slpmmStep C σ α st.1 st.2 (v0 st.1 (ξ k ω)) (G st.1 (ξ k ω)) (v st.1 (ξ k ω))
    let lamNext := slpmmDualStep σ st.2 (G st.1 (ξ k ω)) (v st.1 (ξ k ω)) st.1 xNext
    (xNext, lamNext)

private lemma slpmmState_succ (C : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    slpmmState C G v0 v σ α x0 ξ (k + 1) ω =
      (slpmmStep C σ α (slpmmState C G v0 v σ α x0 ξ k ω).1
        (slpmmState C G v0 v σ α x0 ξ k ω).2
        (v0 (slpmmState C G v0 v σ α x0 ξ k ω).1 (ξ k ω))
        (G (slpmmState C G v0 v σ α x0 ξ k ω).1 (ξ k ω))
        (v (slpmmState C G v0 v σ α x0 ξ k ω).1 (ξ k ω)),
       slpmmDualStep σ (slpmmState C G v0 v σ α x0 ξ k ω).2
        (G (slpmmState C G v0 v σ α x0 ξ k ω).1 (ξ k ω))
        (v (slpmmState C G v0 v σ α x0 ξ k ω).1 (ξ k ω))
        (slpmmState C G v0 v σ α x0 ξ k ω).1
        (slpmmStep C σ α (slpmmState C G v0 v σ α x0 ξ k ω).1
          (slpmmState C G v0 v σ α x0 ξ k ω).2
          (v0 (slpmmState C G v0 v σ α x0 ξ k ω).1 (ξ k ω))
          (G (slpmmState C G v0 v σ α x0 ξ k ω).1 (ξ k ω))
          (v (slpmmState C G v0 v σ α x0 ξ k ω).1 (ξ k ω)))) := rfl

/-- Primal SLPMM iterate `x^k`. -/
noncomputable def slpmmPrimal (C : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  (slpmmState C G v0 v σ α x0 ξ k ω).1

/-- Dual SLPMM multiplier `λ^k`. -/
noncomputable def slpmmDual (C : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  (slpmmState C G v0 v σ α x0 ξ k ω).2

/-- Cesàro-averaged primal iterate `x̂^K = (1 / K) ∑_{k=0}^{K-1} x^k`. -/
noncomputable def slpmmAvg (C : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ)
    (K : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  ((K : ℝ)⁻¹) • ∑ k ∈ Finset.range K, slpmmPrimal C G v0 v σ α x0 ξ k ω

@[simp] lemma slpmmPrimal_zero (C : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    slpmmPrimal C G v0 v σ α x0 ξ 0 ω = x0 := rfl

@[simp] lemma slpmmDual_zero (C : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    slpmmDual C G v0 v σ α x0 ξ 0 ω = 0 := rfl

lemma slpmmPrimal_succ (C : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    slpmmPrimal C G v0 v σ α x0 ξ (k + 1) ω =
      slpmmStep C σ α (slpmmPrimal C G v0 v σ α x0 ξ k ω)
        (slpmmDual C G v0 v σ α x0 ξ k ω)
        (v0 (slpmmPrimal C G v0 v σ α x0 ξ k ω) (ξ k ω))
        (G (slpmmPrimal C G v0 v σ α x0 ξ k ω) (ξ k ω))
        (v (slpmmPrimal C G v0 v σ α x0 ξ k ω) (ξ k ω)) := rfl

lemma slpmmDual_succ (C : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    slpmmDual C G v0 v σ α x0 ξ (k + 1) ω =
      slpmmDualStep σ (slpmmDual C G v0 v σ α x0 ξ k ω)
        (G (slpmmPrimal C G v0 v σ α x0 ξ k ω) (ξ k ω))
        (v (slpmmPrimal C G v0 v σ α x0 ξ k ω) (ξ k ω))
        (slpmmPrimal C G v0 v σ α x0 ξ k ω)
        (slpmmPrimal C G v0 v σ α x0 ξ (k + 1) ω) := rfl

lemma slpmmAvg_def (C : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ)
    (K : ℕ) (ω : Ω) :
    slpmmAvg C G v0 v σ α x0 ξ K ω =
      ((K : ℝ)⁻¹) • ∑ k ∈ Finset.range K, slpmmPrimal C G v0 v σ α x0 ξ k ω := rfl

/-- Every primal iterate `x^k ω` belongs to `C`. -/
theorem slpmmPrimal_mem {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n))
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    slpmmPrimal C G v0 v σ α x0 ξ k ω ∈ C := by
  cases k with
  | zero => exact hx0
  | succ k => exact slpmmStep_mem hC_ne hC_comp hC_conv hσ hα _ _ _ _ _

/-- Every dual multiplier `λ^k ω` lies in `ProperCone.nonnegOrthant (Fin p)`. -/
theorem slpmmDual_mem_nonnegOrthant (C : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    slpmmDual C G v0 v σ α x0 ξ k ω ∈ ProperCone.nonnegOrthant (Fin p) := by
  cases k with
  | zero => exact (ProperCone.nonnegOrthant (Fin p)).zero_mem
  | succ k => exact slpmmDualStep_mem_nonnegOrthant _ _ _ _ _ _

/-- Coordinatewise nonnegativity `(λ^k ω).ofLp i ≥ 0`. -/
theorem slpmmDual_ofLp_nonneg (C : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ)
    (k : ℕ) (ω : Ω) (i : Fin p) :
    0 ≤ (slpmmDual C G v0 v σ α x0 ξ k ω).ofLp i :=
  ProperCone.mem_nonnegOrthant_iff.mp
    (slpmmDual_mem_nonnegOrthant C G v0 v σ α x0 ξ k ω) i

/-- For `1 ≤ K`, the averaged iterate `x̂^K ω` belongs to the convex set `C`. -/
theorem slpmmAvg_mem {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p))
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n))
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C)
    (ξ : ℕ → Ω → Ξ) {K : ℕ} (hK : 1 ≤ K) (ω : Ω) :
    slpmmAvg C G v0 v σ α x0 ξ K ω ∈ C := by
  rw [slpmmAvg_def, Finset.smul_sum]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  refine hC_conv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hKpos.le) ?_ (fun k _ ↦
    slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hKpos.ne']

/-- Filtration measurability of `slpmmState ... k` with respect to `prefixFiltration ξ hξ k`. -/
theorem measurable_slpmmState [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    (hG_meas : Measurable (Function.uncurry G))
    (hv0_meas : Measurable (Function.uncurry v0))
    (hv_meas : ∀ i : Fin p, Measurable (Function.uncurry fun x z ↦ v x z i))
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (x0 : EuclideanSpace ℝ (Fin n))
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (k : ℕ) :
    Measurable[prefixFiltration ξ hξ k] (slpmmState C G v0 v σ α x0 ξ k) := by
  induction k with
  | zero =>
    change Measurable[prefixFiltration ξ hξ 0] (fun _ : Ω ↦ (x0, (0 : EuclideanSpace ℝ (Fin p))))
    exact measurable_const
  | succ k ih =>
    have hmono : prefixFiltration ξ hξ k ≤ prefixFiltration ξ hξ (k + 1) :=
      (prefixFiltration ξ hξ).mono (Nat.le_succ k)
    have hξk : Measurable[prefixFiltration ξ hξ (k + 1)] (ξ k) :=
      measurable_prefixFiltration_succ ξ hξ k
    generalize hℱs : prefixFiltration ξ hξ (k + 1) = ℱs at hmono hξk ⊢
    have hst : Measurable[ℱs] (slpmmState C G v0 v σ α x0 ξ k) := ih.mono hmono le_rfl
    have hpair : Measurable[ℱs] (fun ω ↦ ((slpmmState C G v0 v σ α x0 ξ k ω).1, ξ k ω)) :=
      hst.fst.prodMk hξk
    have hv0_k : Measurable[ℱs]
        (fun ω ↦ v0 (slpmmState C G v0 v σ α x0 ξ k ω).1 (ξ k ω)) := hv0_meas.comp hpair
    have hG_k : Measurable[ℱs]
        (fun ω ↦ G (slpmmState C G v0 v σ α x0 ξ k ω).1 (ξ k ω)) := hG_meas.comp hpair
    have hv_k : Measurable[ℱs]
        (fun ω (i : Fin p) ↦ v (slpmmState C G v0 v σ α x0 ξ k ω).1 (ξ k ω) i) :=
      measurable_pi_iff.mpr fun i ↦ (hv_meas i).comp hpair
    have hcomp := (continuous_slpmmTransition hC_ne hC_comp hC_conv hσ hα).measurable.comp
      (hst.prodMk (hv0_k.prodMk (hG_k.prodMk hv_k)))
    convert hcomp using 1
    funext ω
    exact slpmmState_succ C G v0 v σ α x0 ξ k ω

end Process

/-! ### Paper constants (`β₀`, `ϑ`, `κ₀..κ₃`, `κ̄`, `ψ`, `φ`, `θ₁..θ₅`) -/

section Constants

/-- Dual multiplier one-step increment scale `β₀ = ν_g + √p κ_g R`. -/
noncomputable def beta0 (p : ℕ) (νg κg R : ℝ) : ℝ :=
  νg + Real.sqrt (p : ℝ) * κg * R

/-- Definitional formula for `beta0`. -/
lemma beta0_def (p : ℕ) (νg κg R : ℝ) :
    beta0 p νg κg R = νg + Real.sqrt (p : ℝ) * κg * R := rfl

/-- Multi-step drift threshold `ϑ(σ, α, s)` for the dual multiplier norm `‖λ^k‖`. -/
noncomputable def vartheta (p : ℕ) (νg κf κg ε0 R σ α : ℝ) (s : ℕ) : ℝ :=
  ε0 * σ * (s : ℝ) / 2 + σ * beta0 p νg κg R * ((s : ℝ) - 1) +
    α * R ^ 2 / (ε0 * (s : ℝ)) + 2 * κf * R / ε0 + σ * νg ^ 2 / ε0

/-- Definitional formula for `vartheta`. -/
lemma vartheta_def (p : ℕ) (νg κf κg ε0 R σ α : ℝ) (s : ℕ) :
    vartheta p νg κf κg ε0 R σ α s =
      ε0 * σ * (s : ℝ) / 2 + σ * beta0 p νg κg R * ((s : ℝ) - 1) +
        α * R ^ 2 / (ε0 * (s : ℝ)) + 2 * κf * R / ε0 + σ * νg ^ 2 / ε0 := rfl

/-- Slater subgradient constant `κ₀ = 2 κ_f R / ε₀`. -/
noncomputable def kappa0 (κf ε0 R : ℝ) : ℝ :=
  2 * κf * R / ε0

/-- Definitional formula for `kappa0`. -/
lemma kappa0_def (κf ε0 R : ℝ) : kappa0 κf ε0 R = 2 * κf * R / ε0 := rfl

/-- Slater diameter constant `κ₁ = R² / ε₀`. -/
noncomputable def kappa1 (ε0 R : ℝ) : ℝ :=
  R ^ 2 / ε0

/-- Definitional formula for `kappa1`. -/
lemma kappa1_def (ε0 R : ℝ) : kappa1 ε0 R = R ^ 2 / ε0 := rfl

/-- Slater constraint-variance offset `κ₂ = ν_g² / ε₀ - β₀`. -/
noncomputable def kappa2 (p : ℕ) (νg κg ε0 R : ℝ) : ℝ :=
  νg ^ 2 / ε0 - beta0 p νg κg R

/-- Definitional formula for `kappa2`. -/
lemma kappa2_def (p : ℕ) (νg κg ε0 R : ℝ) :
    kappa2 p νg κg ε0 R = νg ^ 2 / ε0 - beta0 p νg κg R := rfl

/-- Piecewise-drift logarithmic constant `κ₃ = 2 β₀ + ε₀ / 2 + (8 β₀² / ε₀) log(32 β₀² / ε₀²)`. -/
noncomputable def kappa3 (p : ℕ) (νg κg ε0 R : ℝ) : ℝ :=
  2 * beta0 p νg κg R + ε0 / 2 +
    (8 * (beta0 p νg κg R) ^ 2 / ε0) * Real.log (32 * (beta0 p νg κg R) ^ 2 / ε0 ^ 2)

/-- Definitional formula for `kappa3`. -/
lemma kappa3_def (p : ℕ) (νg κg ε0 R : ℝ) :
    kappa3 p νg κg ε0 R =
      2 * beta0 p νg κg R + ε0 / 2 +
        (8 * (beta0 p νg κg R) ^ 2 / ε0) *
          Real.log (32 * (beta0 p νg κg R) ^ 2 / ε0 ^ 2) := rfl

/-- Combined expected-rate constant `κ̄ = κ₀ + κ₁ + 2 κ₃`. -/
noncomputable def kappaBar (p : ℕ) (νg κf κg ε0 R : ℝ) : ℝ :=
  kappa0 κf ε0 R + kappa1 ε0 R + 2 * kappa3 p νg κg ε0 R

/-- Definitional formula for `kappaBar`. -/
lemma kappaBar_def (p : ℕ) (νg κf κg ε0 R : ℝ) :
    kappaBar p νg κf κg ε0 R =
      kappa0 κf ε0 R + kappa1 ε0 R + 2 * kappa3 p νg κg ε0 R := rfl

/-- Expected dual multiplier norm upper bound `ψ(σ, α, s)`. -/
noncomputable def psi (p : ℕ) (νg κf κg ε0 R σ α : ℝ) (s : ℕ) : ℝ :=
  kappa0 κf ε0 R + kappa1 ε0 R * (α / (s : ℝ)) +
    kappa2 p νg κg ε0 R * σ + kappa3 p νg κg ε0 R * σ * (s : ℝ)

/-- Definitional formula for `psi`. -/
lemma psi_def (p : ℕ) (νg κf κg ε0 R σ α : ℝ) (s : ℕ) :
    psi p νg κf κg ε0 R σ α s =
      kappa0 κf ε0 R + kappa1 ε0 R * (α / (s : ℝ)) +
        kappa2 p νg κg ε0 R * σ + kappa3 p νg κg ε0 R * σ * (s : ℝ) := rfl

/-- High-probability dual multiplier norm threshold `φ(σ, α, s, μ)`. -/
noncomputable def phi (p : ℕ) (νg κf κg ε0 R σ α μ : ℝ) (s : ℕ) : ℝ :=
  psi p νg κf κg ε0 R σ α s +
    (8 * (beta0 p νg κg R) ^ 2 / ε0) * Real.log (1 / μ) * σ * (s : ℝ)

/-- Definitional formula for `phi`. -/
lemma phi_def (p : ℕ) (νg κf κg ε0 R σ α μ : ℝ) (s : ℕ) :
    phi p νg κf κg ε0 R σ α μ s =
      psi p νg κf κg ε0 R σ α s +
        (8 * (beta0 p νg κg R) ^ 2 / ε0) * Real.log (1 / μ) * σ * (s : ℝ) := rfl

/-- High-probability constraint-violation confidence coefficient `θ₁`. -/
noncomputable def theta1 (p : ℕ) (νg κg ε0 R σc : ℝ) : ℝ :=
  σc + (1 + Real.sqrt (p : ℝ) * κg ^ 2) * (16 * beta0 p νg κg R / ε0)

/-- Definitional formula for `theta1`. -/
lemma theta1_def (p : ℕ) (νg κg ε0 R σc : ℝ) :
    theta1 p νg κg ε0 R σc =
      σc + (1 + Real.sqrt (p : ℝ) * κg ^ 2) * (16 * beta0 p νg κg R / ε0) := rfl

/-- High-probability constraint-violation leading constant `θ₂`. -/
noncomputable def theta2 (p : ℕ) (νg κf κg ε0 R : ℝ) : ℝ :=
  κg * κf + (1 + Real.sqrt (p : ℝ) * κg ^ 2) *
    (kappa0 κf ε0 R + kappa1 ε0 R + 2 * kappa3 p νg κg ε0 R)

/-- Definitional formula for `theta2`. -/
lemma theta2_def (p : ℕ) (νg κf κg ε0 R : ℝ) :
    theta2 p νg κf κg ε0 R =
      κg * κf + (1 + Real.sqrt (p : ℝ) * κg ^ 2) *
        (kappa0 κf ε0 R + kappa1 ε0 R + 2 * kappa3 p νg κg ε0 R) := rfl

/-- High-probability constraint-violation logarithmic coefficient `θ₃`. -/
noncomputable def theta3 (p : ℕ) (νg κg ε0 R : ℝ) : ℝ :=
  (1 + Real.sqrt (p : ℝ) * κg ^ 2) * (16 * beta0 p νg κg R / ε0)

/-- Definitional formula for `theta3`. -/
lemma theta3_def (p : ℕ) (νg κg ε0 R : ℝ) :
    theta3 p νg κg ε0 R =
      (1 + Real.sqrt (p : ℝ) * κg ^ 2) * (16 * beta0 p νg κg R / ε0) := rfl

/-- High-probability constraint-violation `O(1 / K)` coefficient `θ₄`. -/
noncomputable def theta4 (p : ℕ) (νg κg ε0 R : ℝ) : ℝ :=
  Real.sqrt (p : ℝ) * νg * κg ^ 2 +
    (1 + Real.sqrt (p : ℝ) * κg ^ 2) * kappa2 p νg κg ε0 R

/-- Definitional formula for `theta4`. -/
lemma theta4_def (p : ℕ) (νg κg ε0 R : ℝ) :
    theta4 p νg κg ε0 R =
      Real.sqrt (p : ℝ) * νg * κg ^ 2 +
        (1 + Real.sqrt (p : ℝ) * κg ^ 2) * kappa2 p νg κg ε0 R := rfl

/-- High-probability objective suboptimality constant `θ₅ = (κ_f² + ν_g² + R²) / 2`. -/
noncomputable def theta5 (νg κf R : ℝ) : ℝ :=
  (κf ^ 2 + νg ^ 2 + R ^ 2) / 2

/-- Definitional formula for `theta5`. -/
lemma theta5_def (νg κf R : ℝ) :
    theta5 νg κf R = (κf ^ 2 + νg ^ 2 + R ^ 2) / 2 := rfl

end Constants

end Papers.arxiv_2106_11577
