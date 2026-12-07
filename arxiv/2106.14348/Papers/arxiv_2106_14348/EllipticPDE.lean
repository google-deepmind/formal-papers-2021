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

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import Papers.arxiv_2106_14348.PrimalDual
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2106_14348.BoxDomain
import Papers.arxiv_2106_14348.SobolevL2

/-!
# Second-Order Elliptic PDEs, Stochastic Expectation Loss, and Poisson Benchmark

Formalizes the second-order elliptic application of Jianguo Huang, Haoqin Wang, and Tao Zhou,
*An Augmented Lagrangian Deep Learning Method for Variational Problems with Essential Boundary
Conditions* (`arXiv:2106.14348`, Section 2.2.1, Section 3 Eqs. (3.2)–(3.3), and Section 4.1),
under standard Lean axioms:

1. **Elliptic Ritz functional and constrained variational solvability** (Section 2.2.1,
   Eqs. (2.6) and (2.7)): constructs `ellipticEnergyBilin`,
   `ellipticForcingLinear`, and `ellipticRitzFunctional` on `TauCeti.W1p volume Ω 2`, proves
   coercivity on the zero-trace subspace `W^{1,2}_0(Ω)` for uniformly elliptic `A` and bounded
   nonnegative `c` on any bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), and deduces existence and
   uniqueness of the constrained variational minimizer for any reachable trace `g`. For `1 ≤ d ≤ 4`,
   also constructs `ellipticEnergyBilinL2` and `ellipticRitzFunctionalL2` and proves coercivity and
   variational solvability under the paper's exact `c ∈ L²(Ω)` hypothesis (`MemLp c 2`) via the
   Sobolev embedding `W^{1,2}(Ω) ↪ L⁴(Ω)`.
2. **Elliptic augmented Lagrangian and saddle-point theory** (Section 2.2.1, Eq. (2.8)):
   defines `ellipticAugLag` (and `ellipticAugLagL2` for `1 ≤ d ≤ 4`, `c ∈ L²(Ω)`) on
   `W^{1,2}(Ω) × L²(∂Ω)`, proves saddle-point uniqueness via trace density
   (`denseRange_frontierTraceEuclidL`), characterizes saddle points via the Green conormal boundary
   flux identity, and proves existence and uniqueness of the saddle point whenever the weak
   solution's conormal boundary flux is $L^2(\partial\Omega)$-bounded.
3. **Uniform probability expectation formulas and boundary sign discrepancy** (Section 3,
   Eqs. (3.2) and (3.3)): defines `uniformProbMeasure`, proves the
   domain/boundary Monte Carlo expectation identities for `ellipticAugLag`, `ellipticAugLagL2`, and
   `repairedDualLS`, and proves that the positive penalty term in Eq. (3.2) reverses
   sign when a leading minus sign is distributed across the boundary expectation bracket.
4. **Exact 2D/3D Poisson benchmark on `(0, 1)^d`** (Section 4.1): defines `poissonBenchSol` and
   `poissonBenchRhs`, proving smoothness, strict positivity `d / 4 ≤ u(x)` (so relative errors
   have strictly positive denominators for `0 < d`), and `-Δ u = f` everywhere on `ℝ^d`.

## Main declarations

* `Papers.arxiv_2106_14348.ellipticEnergyBilin`,
  `Papers.arxiv_2106_14348.ellipticForcingLinear`,
  `Papers.arxiv_2106_14348.ellipticRitzFunctional`,
  `Papers.arxiv_2106_14348.isCoercive_zeroTraceForm_ellipticEnergyBilin`,
  `Papers.arxiv_2106_14348.existsUnique_isVariationalSol_ellipticRitz`.
* `Papers.arxiv_2106_14348.ellipticEnergyBilinL2`,
  `Papers.arxiv_2106_14348.ellipticRitzFunctionalL2`,
  `Papers.arxiv_2106_14348.isCoercive_zeroTraceForm_ellipticEnergyBilinL2`,
  `Papers.arxiv_2106_14348.existsUnique_isVariationalSol_ellipticRitzL2`,
  `Papers.arxiv_2106_14348.ellipticAugLagL2`,
  `Papers.arxiv_2106_14348.unique_isAugSaddlePoint_ellipticAugLagL2`,
  `Papers.arxiv_2106_14348.isAugSaddlePoint_ellipticAugLagL2_iff_conormalFlux`,
  `Papers.arxiv_2106_14348.existsUnique_isAugSaddlePoint_ellipticAugLagL2`,
  `Papers.arxiv_2106_14348.existsUnique_isAugSaddlePoint_ellipticAugLagL2_traceSpace`.
* `Papers.arxiv_2106_14348.ellipticAugLag`,
  `Papers.arxiv_2106_14348.unique_isAugSaddlePoint_ellipticAugLag`,
  `Papers.arxiv_2106_14348.isAugSaddlePoint_ellipticAugLag_iff_conormalFlux`,
  `Papers.arxiv_2106_14348.existsUnique_isAugSaddlePoint_ellipticAugLag`.
* `Papers.arxiv_2106_14348.uniformProbMeasure`,
  `Papers.arxiv_2106_14348.isProbabilityMeasure_uniformProbMeasure`,
  `Papers.arxiv_2106_14348.integral_uniformProbMeasure`,
  `Papers.arxiv_2106_14348.ellipticAugLag_eq_expectation`,
  `Papers.arxiv_2106_14348.ellipticAugLagL2_eq_expectation`,
  `Papers.arxiv_2106_14348.repairedDualLS_frontierTrace_eq_expectation`,
  `Papers.arxiv_2106_14348.paperPDELossBoundary_ne_true_of_trace_ne`.
* `Papers.arxiv_2106_14348.poissonBenchSol`, `Papers.arxiv_2106_14348.poissonBenchRhs`,
  `Papers.arxiv_2106_14348.contDiff_poissonBenchSol`,
  `Papers.arxiv_2106_14348.poissonBenchSol_ge_quarter_mul_dim`,
  `Papers.arxiv_2106_14348.neg_laplacian_poissonBenchSol`.

## Source correspondence

Corresponds to `revision.tex` (`arXiv:2106.14348`):
* Section 2.2.1, Eqs. (2.6)–(2.8) (lines 231–267):
  `ellipticEnergyBilin`, `ellipticForcingLinear`, `ellipticRitzFunctional`,
  `isCoercive_zeroTraceForm_ellipticEnergyBilin`, `existsUnique_isVariationalSol_ellipticRitz`,
  `ellipticAugLag`, `unique_isAugSaddlePoint_ellipticAugLag`,
  `isAugSaddlePoint_ellipticAugLag_iff_conormalFlux`,
  `existsUnique_isAugSaddlePoint_ellipticAugLag`,
  `existsUnique_isAugSaddlePoint_ellipticAugLag_traceSpace`, and their `1 ≤ d ≤ 4`, `c ∈ L²(Ω)`
  counterparts `*L2`.
* Section 3, Eqs. (3.2) and (3.3) (lines 428–460):
  `uniformProbMeasure`, `ellipticAugLag_eq_expectation`, `ellipticAugLagL2_eq_expectation`,
  `repairedDualLS_frontierTrace_eq_expectation`, `paperPDELossBoundary_ne_true_of_trace_ne`.
* Section 4.1, Dirichlet Poisson benchmark on `(0, 1)^d` (lines 532–546):
  `poissonBenchSol`, `poissonBenchRhs`, `contDiff_poissonBenchSol`,
  `poissonBenchSol_ge_quarter_mul_dim`, `neg_laplacian_poissonBenchSol`.

## Formalization Notes

* **Boundary expectation sign in Eq. (3.2) (Section 3, line 443)**: line 434 writes
  `- ∫_Γ μ(v - g) dx + (β / 2) ∫_Γ (v - g)^2 dx`, whereas line 443 distributes a leading minus
  sign over `+ (β / 2)(v - g)^2` inside the bracket `- |Γ| E_η[μ(v - g) + (β / 2)(v - g)^2]`,
  reversing the sign of the positive penalty term (`paperPDELossBoundary_ne_true_of_trace_ne`).
* **Integrability of `c v^2` in Eq. (2.7) (Section 2.2.1, line 252)**: `c ∈ L²(Ω)`
  guarantees `c v^2 ∈ L¹(Ω)` for general `v ∈ H¹(Ω)` in dimensions `1 ≤ d ≤ 4` (by `H¹ ↪ L⁴`,
  formalized in `ellipticEnergyBilinL2`, `isCoercive_zeroTraceForm_ellipticEnergyBilinL2`,
  `existsUnique_isVariationalSol_ellipticRitzL2`, and
  `existsUnique_isAugSaddlePoint_ellipticAugLagL2`),
  whereas in arbitrary dimension `d` boundedness `c ∈ L^∞(Ω)` is used to define the continuous
  bilinear form `ellipticEnergyBilin` on all of `W^{1,2}(Ω)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_14348

open MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Matrix

/-! ### 1. Elliptic Ritz Energy Form, Coercivity, and Saddle-Point Theory -/

section EllipticVariational

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {c : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Continuous bilinear elliptic energy form
`a(u, v) = ∫ x in Ω, (⟪A x (∇u x), ∇v x⟫ + c x * u x * v x)` on `W^{1,2}(Ω)` for bounded
measurable coefficients `A` and `c`. -/
def ellipticEnergyBilin
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
  TauCeti.PDE.energyFormH1L hcoeff

/-- Definitional unfolding of `ellipticEnergyBilin`. -/
theorem ellipticEnergyBilin_def
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ellipticEnergyBilin hcoeff = TauCeti.PDE.energyFormH1L hcoeff := by rfl

@[simp, grind =]
theorem ellipticEnergyBilin_apply
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u v : TauCeti.W1p volume Ω 2) :
    ellipticEnergyBilin hcoeff u v = TauCeti.PDE.energyFormH1 A 0 c u v :=
  TauCeti.PDE.energyFormH1L_apply hcoeff u v

/-- Symmetry of `ellipticEnergyBilin` when `A x` is symmetric almost everywhere on `Ω`. -/
theorem ellipticEnergyBilin_comm_of_isSymm_ae
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hA : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (A x).IsSymm)
    (u v : TauCeti.W1p volume Ω 2) :
    ellipticEnergyBilin hcoeff u v = ellipticEnergyBilin hcoeff v u := by
  rw [ellipticEnergyBilin_apply, ellipticEnergyBilin_apply]
  exact TauCeti.PDE.energyFormH1_comm_of_isSymm_ae hA u v

/-- Nonnegativity of `ellipticEnergyBilin hcoeff v v` when `A x` is positive semidefinite and
`0 ≤ c x` almost everywhere on `Ω`. -/
theorem ellipticEnergyBilin_self_nonneg
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hA : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ ξ : EuclideanSpace ℝ (Fin d), 0 ≤ ξ ⬝ᵥ (A x *ᵥ ξ))
    (hc : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ c x)
    (v : TauCeti.W1p volume Ω 2) :
    0 ≤ ellipticEnergyBilin hcoeff v v := by
  rw [ellipticEnergyBilin_apply, TauCeti.PDE.energyFormH1_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hA, hc] with x hAx hcx
  simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.driftForm_apply,
    TauCeti.PDE.massForm_apply, Pi.zero_apply, inner_zero_left, zero_mul, add_zero, mul_assoc]
  exact add_nonneg (hAx (TauCeti.W1p.gradient v x)) (mul_nonneg hcx (mul_self_nonneg _))

/-- Continuous linear forcing functional `ℓ(v) = ⟪f, v⟫_{L²(Ω)} = ∫ x in Ω, f x * v x` on
`W^{1,2}(Ω)` induced by `f ∈ L²(Ω)`. -/
def ellipticForcingLinear
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ
    (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) f).comp TauCeti.W1p.valueL

/-- Definitional unfolding of `ellipticForcingLinear`. -/
theorem ellipticForcingLinear_def
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ellipticForcingLinear f =
      (InnerProductSpace.toDual ℝ
        (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) f).comp
        TauCeti.W1p.valueL := by rfl

@[simp, grind =]
theorem ellipticForcingLinear_apply
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    ellipticForcingLinear f v = ⟪f, TauCeti.W1p.value v⟫_ℝ := by
  rw [ellipticForcingLinear_def, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, TauCeti.W1p.valueL_apply]

/-- Set-integral representation `ellipticForcingLinear f v = ∫ x in Ω, f x * v x`. -/
theorem ellipticForcingLinear_eq_setIntegral
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    ellipticForcingLinear f v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * TauCeti.W1p.value v x := by
  rw [ellipticForcingLinear_apply, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])

/-- Elliptic Ritz energy functional `J(v) = (1 / 2) * a(v, v) - ℓ(v)` from Eq. (2.7). -/
def ellipticRitzFunctional
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) : ℝ :=
  quadFunctional (ellipticEnergyBilin hcoeff) (ellipticForcingLinear f) v

/-- Definitional unfolding of `ellipticRitzFunctional`. -/
theorem ellipticRitzFunctional_def
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ellipticRitzFunctional hcoeff f =
      quadFunctional (ellipticEnergyBilin hcoeff) (ellipticForcingLinear f) := by rfl

@[simp, grind =]
theorem ellipticRitzFunctional_apply
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    ellipticRitzFunctional hcoeff f v =
      (1 / 2) * ellipticEnergyBilin hcoeff v v - ellipticForcingLinear f v :=
  quadFunctional_apply (ellipticEnergyBilin hcoeff) (ellipticForcingLinear f) v

private lemma isCoercive_energyFormH1L0_aux
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam Lam gamma : ℝ}
    (hA_ell : TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ c x)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsCoercive (TauCeti.PDE.energyFormH1L0 hcoeff) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball 0).mp
    (PaperLib.Analysis.Sobolev.isBounded_of_isBoundedLipschitzDomain hΩ)
  exact hA_ell.isCoercive_energyFormH1L0_of_subset_ball (beta := 0) hA_meas
    aestronglyMeasurable_const hc_meas (fun _ _ ↦ by rw [norm_zero]) hc_bound hc_nonneg hR
    ((zero_mul (2 * R)).trans_lt hA_ell.pos) hcoeff

/-- **Zero-trace coercivity on bounded Lipschitz domains**: for `0 < d`, if `Ω ⊆ ℝ^d` is a
bounded Lipschitz domain, `A` is uniformly elliptic on `Ω` with bounded measurable entries, and
`c` is bounded measurable and nonnegative on `Ω`, then `ContinuousLinearMap.zeroTraceForm
(ellipticEnergyBilin hcoeff) (frontierTraceEuclidL hd hΩ)` is coercive on the kernel of the
boundary trace operator. -/
theorem isCoercive_zeroTraceForm_ellipticEnergyBilin
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam Lam gamma : ℝ}
    (hA_ell : TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ c x)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsCoercive
      (ContinuousLinearMap.zeroTraceForm (ellipticEnergyBilin hcoeff)
        (TauCeti.PDE.frontierTraceEuclidL hd hΩ)) := by
  rcases isCoercive_energyFormH1L0_aux hd hΩ hA_ell hA_meas hc_meas hc_bound hc_nonneg hcoeff with
    ⟨c₀, hc₀, hle⟩
  refine ⟨c₀, hc₀, fun w ↦ ?_⟩
  let w0 : TauCeti.W1p0 volume Ω 2 :=
    ⟨(w : TauCeti.W1p volume Ω 2),
      (TauCeti.PDE.mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ _).mpr w.2⟩
  have hnorm : ‖w0‖ = ‖w‖ := by
    rw [← ClosedSubmodule.norm_coe w0, ← Submodule.norm_coe w]
  have h2 : TauCeti.PDE.energyFormH1L0 hcoeff w0 w0 =
      ContinuousLinearMap.zeroTraceForm (ellipticEnergyBilin hcoeff)
        (TauCeti.PDE.frontierTraceEuclidL hd hΩ) w w := by
    calc
      TauCeti.PDE.energyFormH1L0 hcoeff w0 w0
          = TauCeti.PDE.energyFormH1 A 0 c (w : TauCeti.W1p volume Ω 2)
              (w : TauCeti.W1p volume Ω 2) := TauCeti.PDE.energyFormH1L0_apply hcoeff w0 w0
      _ = ellipticEnergyBilin hcoeff (w : TauCeti.W1p volume Ω 2)
            (w : TauCeti.W1p volume Ω 2) := (ellipticEnergyBilin_apply hcoeff _ _).symm
      _ = ContinuousLinearMap.zeroTraceForm (ellipticEnergyBilin hcoeff)
            (TauCeti.PDE.frontierTraceEuclidL hd hΩ) w w :=
          (ContinuousLinearMap.zeroTraceForm_apply (ellipticEnergyBilin hcoeff)
            (TauCeti.PDE.frontierTraceEuclidL hd hΩ) w w).symm
  calc
    c₀ * ‖w‖ * ‖w‖ = c₀ * ‖w0‖ * ‖w0‖ := congrArg (fun r : ℝ ↦ c₀ * r * r) hnorm.symm
    _ ≤ TauCeti.PDE.energyFormH1L0 hcoeff w0 w0 := hle w0
    _ = ContinuousLinearMap.zeroTraceForm (ellipticEnergyBilin hcoeff)
          (TauCeti.PDE.frontierTraceEuclidL hd hΩ) w w := h2

/-- **Unique variational solvability of the inhomogeneous elliptic Ritz problem**
(Eq. (2.7)): for every boundary datum `g` in the range of `frontierTraceEuclidL hd hΩ`, there
exists a unique `u : W^{1,2}(Ω)` minimizing `ellipticRitzFunctional hcoeff f` subject to
`frontierTraceEuclidL hd hΩ u = g`. -/
theorem existsUnique_isVariationalSol_ellipticRitz
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam Lam gamma : ℝ}
    (hA_ell : TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ c x)
    (hA_sym : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (A x).IsSymm)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {g : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg : g ∈ Set.range (TauCeti.PDE.frontierTraceEuclidL hd hΩ)) :
    ∃! u : TauCeti.W1p volume Ω 2,
      IsVariationalSol (ellipticRitzFunctional hcoeff f)
        (TauCeti.PDE.frontierTraceEuclidL hd hΩ) g u :=
  existsUnique_isVariationalSol_quadFunctional
    (ellipticEnergyBilin_comm_of_isSymm_ae hcoeff hA_sym)
    (isCoercive_zeroTraceForm_ellipticEnergyBilin hd hΩ hA_ell hA_meas hc_meas hc_bound
      hc_nonneg hcoeff)
    ⟨hg.choose, mem_feasibleSet_iff.mpr hg.choose_spec⟩

/-- Elliptic augmented Lagrangian functional
`L_β(v, μ) = J(v) - ⟪μ, trace v - g⟫_{L²(Γ)} + (β / 2) ‖trace v - g‖_{L²(Γ)}^2` from
Eq. (2.8). -/
def ellipticAugLag
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (β : ℝ) (v : TauCeti.W1p volume Ω 2)
    (μ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ℝ :=
  hilbertAugLag (ellipticRitzFunctional hcoeff f) (TauCeti.PDE.frontierTraceEuclidL hd hΩ) g β v μ

/-- Definitional unfolding of `ellipticAugLag`. -/
theorem ellipticAugLag_def
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (β : ℝ) (v : TauCeti.W1p volume Ω 2)
    (μ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ellipticAugLag hd hΩ hcoeff f g β v μ =
      hilbertAugLag (ellipticRitzFunctional hcoeff f)
        (TauCeti.PDE.frontierTraceEuclidL hd hΩ) g β v μ := by rfl

/-- **Uniqueness of the elliptic saddle point**: on any bounded Lipschitz domain `Ω ⊆ ℝ^d`
(`0 < d`), `ellipticAugLag` has at most one saddle point `(u, λ) ∈ W^{1,2}(Ω) × L²(∂Ω)`. -/
theorem unique_isAugSaddlePoint_ellipticAugLag
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam Lam gamma : ℝ}
    (hA_ell : TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ c x)
    (hA_sym : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (A x).IsSymm)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (β : ℝ)
    {p₁ p₂ : TauCeti.W1p volume Ω 2 ×
      Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hp₁ : IsAugSaddlePoint (ellipticRitzFunctional hcoeff f)
      (TauCeti.PDE.frontierTraceEuclidL hd hΩ) g β p₁.1 p₁.2)
    (hp₂ : IsAugSaddlePoint (ellipticRitzFunctional hcoeff f)
      (TauCeti.PDE.frontierTraceEuclidL hd hΩ) g β p₂.1 p₂.2) :
    p₁ = p₂ := by
  have hcoer := isCoercive_zeroTraceForm_ellipticEnergyBilin hd hΩ hA_ell hA_meas hc_meas
    hc_bound hc_nonneg hcoeff
  have hpos_ker : ∀ w ∈ LinearMap.ker (TauCeti.PDE.frontierTraceEuclidL hd hΩ).toLinearMap,
      w ≠ 0 → 0 < ellipticEnergyBilin hcoeff w w := by
    rcases hcoer with ⟨c₀, hc₀, hle⟩
    intro w hw hw_ne
    have hnw :
        0 < ‖(⟨w, hw⟩ : LinearMap.ker (TauCeti.PDE.frontierTraceEuclidL hd hΩ).toLinearMap)‖ := by
      rw [← Submodule.norm_coe]
      exact norm_pos_iff.mpr hw_ne
    exact lt_of_lt_of_le (mul_pos (mul_pos hc₀ hnw) hnw) (hle ⟨w, hw⟩)
  exact hp₁.unique_quadFunctional_of_denseRange
    (ellipticEnergyBilin_comm_of_isSymm_ae hcoeff hA_sym) hpos_ker
    (denseRange_frontierTraceEuclidL hd hΩ) hp₂

/-- **Green conormal-flux characterization of elliptic saddle points**: for `0 ≤ β`, `(u, λ)`
is a saddle point of `ellipticAugLag` iff `trace u = g` and
`a(u, w) - ⟪f, w⟫_{L²(Ω)} = ⟪λ, trace w⟫_{L²(∂Ω)}` for every `w ∈ W^{1,2}(Ω)`. -/
theorem isAugSaddlePoint_ellipticAugLag_iff_conormalFlux
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hA_sym : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (A x).IsSymm)
    (hA_psd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ ξ : EuclideanSpace ℝ (Fin d), 0 ≤ ξ ⬝ᵥ (A x *ᵥ ξ))
    (hc_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ c x)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {β : ℝ} (hβ : 0 ≤ β) (u : TauCeti.W1p volume Ω 2)
    (lam : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsAugSaddlePoint (ellipticRitzFunctional hcoeff f)
        (TauCeti.PDE.frontierTraceEuclidL hd hΩ) g β u lam ↔
      TauCeti.PDE.frontierTraceEuclidL hd hΩ u = g ∧
        ∀ w : TauCeti.W1p volume Ω 2,
          ellipticEnergyBilin hcoeff u w - ellipticForcingLinear f w =
            ⟪lam, TauCeti.PDE.frontierTraceEuclidL hd hΩ w⟫_ℝ :=
  isAugSaddlePoint_quadFunctional_iff_flux
    (ellipticEnergyBilin_comm_of_isSymm_ae hcoeff hA_sym)
    (ellipticEnergyBilin_self_nonneg hcoeff hA_psd hc_nonneg) hβ

private lemma ae_psd_of_uniformlyEllipticOn
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam0 Lam : ℝ}
    (hA_ell : TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam0 Lam) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ ξ : EuclideanSpace ℝ (Fin d), 0 ≤ ξ ⬝ᵥ (A x *ᵥ ξ) := by
  rcases TauCeti.PDE.uniformlyEllipticOn_iff.mp hA_ell with ⟨hlam_pos, _, hquad⟩
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx ξ
  have hle := (hquad hx).1 ξ
  rw [Matrix.toQuadraticForm'_apply] at hle
  exact (mul_nonneg hlam_pos.le (sq_nonneg _)).trans hle

/-- **Ciarlet's saddle-point existence and uniqueness for the elliptic augmented Lagrangian**
(Section 2.2.1, Eq. (2.8), line 266): for `0 ≤ β`, any reachable boundary datum
`g ∈ Set.range (frontierTraceEuclidL hd hΩ)`, and any uniformly elliptic symmetric `A` and
bounded nonnegative `c` on a bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), if the variational
solution `u` admits an $L^2(\partial\Omega)$ conormal boundary flux `lam` satisfying Green's
first identity `a(u, w) - ⟪f, w⟫_{L²(Ω)} = ⟪lam, trace w⟫_{L²(∂Ω)}` for every `w ∈ W^{1,2}(Ω)`
(as holds whenever `u ∈ C²(\bar{\Omega})` or `H²(Ω)`), then `(u, lam)` is the unique saddle point in
`W^{1,2}(Ω) × L²(∂Ω)` of `ellipticAugLag`. -/
theorem existsUnique_isAugSaddlePoint_ellipticAugLag
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam0 Lam gamma : ℝ}
    (hA_ell : TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam0 Lam)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ c x)
    (hA_sym : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (A x).IsSymm)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {g : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : TauCeti.W1p volume Ω 2}
    (hu : IsVariationalSol (ellipticRitzFunctional hcoeff f)
      (TauCeti.PDE.frontierTraceEuclidL hd hΩ) g u)
    (lam : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hflux : ∀ w : TauCeti.W1p volume Ω 2,
      ellipticEnergyBilin hcoeff u w - ellipticForcingLinear f w =
        ⟪lam, TauCeti.PDE.frontierTraceEuclidL hd hΩ w⟫_ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∃! p : TauCeti.W1p volume Ω 2 ×
      Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      IsAugSaddlePoint (ellipticRitzFunctional hcoeff f)
        (TauCeti.PDE.frontierTraceEuclidL hd hΩ) g β p.1 p.2 := by
  have hc_ae_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ c x := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hc_nonneg x hx
  have hsaddle : IsAugSaddlePoint (ellipticRitzFunctional hcoeff f)
      (TauCeti.PDE.frontierTraceEuclidL hd hΩ) g β u lam :=
    (isAugSaddlePoint_ellipticAugLag_iff_conormalFlux hd hΩ hA_sym
      (ae_psd_of_uniformlyEllipticOn hA_ell) hc_ae_nonneg hcoeff f g hβ u lam).mpr
      ⟨mem_feasibleSet_iff.mp (isVariationalSol_iff.mp hu).1, hflux⟩
  exact ⟨(u, lam), hsaddle, fun p hp ↦
    unique_isAugSaddlePoint_ellipticAugLag hd hΩ hA_ell hA_meas hc_meas hc_bound hc_nonneg
      hA_sym hcoeff f g β hp hsaddle⟩

private lemma existsUnique_isAugSaddlePoint_orthProjection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (a : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀ u v : E, a u v = a v u)
    (hpos : ∀ w : E, 0 ≤ a w w)
    (K : Submodule ℝ E) (hK : IsClosed (K : Set E))
    (ha₀ : ∃ c₀ > 0, ∀ w : K, c₀ * ‖w‖ * ‖w‖ ≤ a w w)
    (ℓ : E →L[ℝ] ℝ) (gTrace : (Kᗮ : Submodule ℝ E)) {β : ℝ} (hβ : 0 < β) :
    ∃! p : E × (Kᗮ : Submodule ℝ E),
      IsAugSaddlePoint (quadFunctional a ℓ)
        (Submodule.orthogonalProjectionOnto Kᗮ) gTrace β p.1 p.2 := by
  have : CompleteSpace K := hK.completeSpace_coe
  have : CompleteSpace (Kᗮ : Submodule ℝ E) :=
    (Submodule.isClosed_orthogonal K).completeSpace_coe
  have hsurj : Function.Surjective (Submodule.orthogonalProjectionOnto Kᗮ) := fun y ↦
    ⟨y.1, Subtype.ext (Submodule.starProjection_eq_self_iff.mpr y.2)⟩
  have hker_eq : LinearMap.ker (Submodule.orthogonalProjectionOnto Kᗮ).toLinearMap = K :=
    (Submodule.ker_orthogonalProjectionOnto).trans (Submodule.orthogonal_orthogonal K)
  have ha₀' :
      IsCoercive
        (ContinuousLinearMap.zeroTraceForm a (Submodule.orthogonalProjectionOnto Kᗮ)) := by
    rcases ha₀ with ⟨c₀, hc₀, hle⟩
    refine ⟨c₀, hc₀, fun w ↦ ?_⟩
    have hw_K : (w : E) ∈ K := (SetLike.ext_iff.mp hker_eq (w : E)).mp w.2
    have hnorm : ‖(⟨(w : E), hw_K⟩ : K)‖ = ‖w‖ := by
      rw [← Submodule.norm_coe, ← Submodule.norm_coe]
    rw [ContinuousLinearMap.zeroTraceForm_apply, ← hnorm]
    exact hle ⟨(w : E), hw_K⟩
  exact existsUnique_isAugSaddlePoint_quadFunctional hsurj hsym hpos ha₀' ℓ gTrace hβ

/-- **Unconditional Ciarlet saddle-point existence and uniqueness on the Hilbert trace space**
`H^{1/2}(∂Ω) ≅ (ker trace)ᗮ`: for `0 < β`, any `f ∈ L²(Ω)`, and any trace datum
`gTrace ∈ (ker trace)ᗮ` with no extra boundary-flux regularity, the elliptic augmented
Lagrangian with orthogonal trace projection `Submodule.orthogonalProjectionOnto (ker trace)ᗮ`
admits a unique saddle point `(u, λ) ∈ W^{1,2}(Ω) × (ker trace)ᗮ`. -/
theorem existsUnique_isAugSaddlePoint_ellipticAugLag_traceSpace
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam0 Lam gamma : ℝ}
    (hA_ell : TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam0 Lam)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ c x)
    (hA_sym : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (A x).IsSymm)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (gTrace : (((TauCeti.PDE.frontierTraceEuclidL hd hΩ).ker :
      Submodule ℝ (TauCeti.W1p volume Ω 2))ᗮ))
    {β : ℝ} (hβ : 0 < β) :
    ∃! p : TauCeti.W1p volume Ω 2 ×
      (((TauCeti.PDE.frontierTraceEuclidL hd hΩ).ker :
        Submodule ℝ (TauCeti.W1p volume Ω 2))ᗮ),
      IsAugSaddlePoint (ellipticRitzFunctional hcoeff f)
        (Submodule.orthogonalProjectionOnto
          (((TauCeti.PDE.frontierTraceEuclidL hd hΩ).ker :
            Submodule ℝ (TauCeti.W1p volume Ω 2))ᗮ)) gTrace β p.1 p.2 := by
  have hK_closed :
      IsClosed (((TauCeti.PDE.frontierTraceEuclidL hd hΩ).ker :
        Submodule ℝ (TauCeti.W1p volume Ω 2)) : Set (TauCeti.W1p volume Ω 2)) :=
    isClosed_singleton.preimage (TauCeti.PDE.frontierTraceEuclidL hd hΩ).continuous
  have hcoer := isCoercive_zeroTraceForm_ellipticEnergyBilin hd hΩ hA_ell hA_meas hc_meas
    hc_bound hc_nonneg hcoeff
  have ha₀ :
      ∃ c₀ > 0, ∀ w : ((TauCeti.PDE.frontierTraceEuclidL hd hΩ).ker :
        Submodule ℝ (TauCeti.W1p volume Ω 2)),
        c₀ * ‖w‖ * ‖w‖ ≤ ellipticEnergyBilin hcoeff w w := by
    rcases hcoer with ⟨c₀, hc₀, hle⟩
    exact ⟨c₀, hc₀, fun w ↦ by simpa [ContinuousLinearMap.zeroTraceForm_apply] using hle w⟩
  have hc_ae_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ c x := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hc_nonneg x hx
  exact existsUnique_isAugSaddlePoint_orthProjection (ellipticEnergyBilin hcoeff)
    (ellipticEnergyBilin_comm_of_isSymm_ae hcoeff hA_sym)
    (ellipticEnergyBilin_self_nonneg hcoeff (ae_psd_of_uniformlyEllipticOn hA_ell) hc_ae_nonneg)
    _ hK_closed ha₀ (ellipticForcingLinear f) gTrace hβ

end EllipticVariational

/-! ### 1b. Elliptic Form, Coercivity, and Saddle Points for `c ∈ L²(Ω)` (`1 ≤ d ≤ 4`) -/

section EllipticVariationalL2

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {c : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Continuous bilinear elliptic energy form
`a(u, v) = ∫ x in Ω, (⟪A x (∇u x), ∇v x⟫ + c x * u x * v x)` on `W^{1,2}(Ω)` for `1 ≤ d ≤ 4`,
bounded measurable `A`, and `c ∈ L²(Ω)` (matching Section 2.2.1, line 242 via `H¹(Ω) ↪ L⁴(Ω)`).
-/
def ellipticEnergyBilinL2
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuousOfExistsBound₂
    (LinearMap.mk₂ ℝ (fun u v ↦ TauCeti.PDE.energyFormH1 A 0 c u v)
      (energyFormH1_zero_drift_add_left hd hd4 hΩ hA hc)
      (fun r u v ↦ TauCeti.PDE.energyFormH1_smul_left A 0 c r u v)
      (energyFormH1_zero_drift_add_right hd hd4 hΩ hA hc)
      (fun r u v ↦ TauCeti.PDE.energyFormH1_smul_right A 0 c r u v))
    (exists_energyFormH1_bound_of_memLp_two hd hd4 hΩ hA hc)

@[simp, grind =]
theorem ellipticEnergyBilinL2_apply
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u v : TauCeti.W1p volume Ω 2) :
    ellipticEnergyBilinL2 hd hd4 hΩ hA hc u v = TauCeti.PDE.energyFormH1 A 0 c u v :=
  by rfl

/-- Symmetry of `ellipticEnergyBilinL2` when `A x` is symmetric almost everywhere on `Ω`. -/
theorem ellipticEnergyBilinL2_comm_of_isSymm_ae
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hA_sym : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (A x).IsSymm)
    (u v : TauCeti.W1p volume Ω 2) :
    ellipticEnergyBilinL2 hd hd4 hΩ hA hc u v =
      ellipticEnergyBilinL2 hd hd4 hΩ hA hc v u := by
  rw [ellipticEnergyBilinL2_apply, ellipticEnergyBilinL2_apply]
  exact TauCeti.PDE.energyFormH1_comm_of_isSymm_ae hA_sym u v

/-- Nonnegativity of `ellipticEnergyBilinL2 hd hd4 hΩ hA hc v v` when `A x` is positive
semidefinite and `0 ≤ c x` almost everywhere on `Ω`. -/
theorem ellipticEnergyBilinL2_self_nonneg
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hA_psd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ ξ : EuclideanSpace ℝ (Fin d), 0 ≤ ξ ⬝ᵥ (A x *ᵥ ξ))
    (hc_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ c x)
    (v : TauCeti.W1p volume Ω 2) :
    0 ≤ ellipticEnergyBilinL2 hd hd4 hΩ hA hc v v := by
  rw [ellipticEnergyBilinL2_apply, TauCeti.PDE.energyFormH1_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hA_psd, hc_nonneg] with x hAx hcx
  simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.driftForm_apply,
    TauCeti.PDE.massForm_apply, Pi.zero_apply, inner_zero_left, zero_mul, add_zero, mul_assoc]
  exact add_nonneg (hAx (TauCeti.W1p.gradient v x)) (mul_nonneg hcx (mul_self_nonneg _))

/-- Elliptic Ritz energy functional `J(v) = (1 / 2) * a(v, v) - ℓ(v)` from Eq. (2.7) for
`1 ≤ d ≤ 4` and `c ∈ L²(Ω)`. -/
def ellipticRitzFunctionalL2
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) : ℝ :=
  quadFunctional (ellipticEnergyBilinL2 hd hd4 hΩ hA hc) (ellipticForcingLinear f) v

/-- Definitional unfolding of `ellipticRitzFunctionalL2`. -/
theorem ellipticRitzFunctionalL2_def
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ellipticRitzFunctionalL2 hd hd4 hΩ hA hc f =
      quadFunctional (ellipticEnergyBilinL2 hd hd4 hΩ hA hc) (ellipticForcingLinear f) := by rfl

@[simp, grind =]
theorem ellipticRitzFunctionalL2_apply
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    ellipticRitzFunctionalL2 hd hd4 hΩ hA hc f v =
      (1 / 2) * ellipticEnergyBilinL2 hd hd4 hΩ hA hc v v - ellipticForcingLinear f v :=
  quadFunctional_apply (ellipticEnergyBilinL2 hd hd4 hΩ hA hc) (ellipticForcingLinear f) v

private lemma zero_energyFormH1_coercive
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam Lam : ℝ}
    (hA_ell : TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ c₀ > 0, ∀ w : LinearMap.ker (TauCeti.PDE.frontierTraceEuclidL hd hΩ).toLinearMap,
      c₀ * ‖w‖ * ‖w‖ ≤ TauCeti.PDE.energyFormH1 A 0 0 (w : TauCeti.W1p volume Ω 2)
        (w : TauCeti.W1p volume Ω 2) := by
  have hcoer0 :
      IsCoercive (TauCeti.PDE.energyFormH1L0 (c := (0 : EuclideanSpace ℝ (Fin d) → ℝ)) hA) :=
    isCoercive_energyFormH1L0_aux (c := (0 : EuclideanSpace ℝ (Fin d) → ℝ)) (gamma := 0)
      hd hΩ hA_ell hA_meas aestronglyMeasurable_const (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hA
  rcases hcoer0 with ⟨c₀, hc₀, hle⟩
  refine ⟨c₀, hc₀, fun w ↦ ?_⟩
  let w0 : TauCeti.W1p0 volume Ω 2 :=
    ⟨(w : TauCeti.W1p volume Ω 2),
      (TauCeti.PDE.mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ _).mpr w.2⟩
  have hnorm : ‖w0‖ = ‖w‖ := (ClosedSubmodule.norm_coe w0).trans (Submodule.norm_coe w).symm
  exact (congrArg (fun r : ℝ ↦ c₀ * r * r) hnorm.symm).trans_le
    ((hle w0).trans_eq
      (TauCeti.PDE.energyFormH1L0_apply (c := (0 : EuclideanSpace ℝ (Fin d) → ℝ)) hA w0 w0))

/-- **Zero-trace coercivity on bounded Lipschitz domains for `c ∈ L²(Ω)` (`1 ≤ d ≤ 4`)**: if
`Ω ⊆ ℝ^d` is a bounded Lipschitz domain, `A` is uniformly elliptic on `Ω` with bounded measurable
entries, and `c ∈ L²(Ω)` is nonnegative almost everywhere on `Ω`, then
`ContinuousLinearMap.zeroTraceForm (ellipticEnergyBilinL2 hd hd4 hΩ hA hc)
(frontierTraceEuclidL hd hΩ)` is coercive on the kernel of the boundary trace operator. -/
theorem isCoercive_zeroTraceForm_ellipticEnergyBilinL2
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam Lam : ℝ}
    (hA_ell : TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ c x) :
    IsCoercive
      (ContinuousLinearMap.zeroTraceForm (ellipticEnergyBilinL2 hd hd4 hΩ hA hc)
        (TauCeti.PDE.frontierTraceEuclidL hd hΩ)) := by
  rcases zero_energyFormH1_coercive hd hΩ hA_ell hA_meas hA with ⟨c₀, hc₀, hle⟩
  refine ⟨c₀, hc₀, fun w ↦ ?_⟩
  have h1 :
      ContinuousLinearMap.zeroTraceForm (ellipticEnergyBilinL2 hd hd4 hΩ hA hc)
          (TauCeti.PDE.frontierTraceEuclidL hd hΩ) w w =
        TauCeti.PDE.energyFormH1 A 0 0 (w : TauCeti.W1p volume Ω 2)
            (w : TauCeti.W1p volume Ω 2) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            c x * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x *
              TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x :=
    ((ContinuousLinearMap.zeroTraceForm_apply (ellipticEnergyBilinL2 hd hd4 hΩ hA hc)
      (TauCeti.PDE.frontierTraceEuclidL hd hΩ) w w).trans
      (ellipticEnergyBilinL2_apply hd hd4 hΩ hA hc _ _)).trans
      (energyFormH1_zero_drift_eq_add hd hd4 hΩ hA hc _ _)
  have hmass_nonneg :
      0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        c x * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x *
          TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hc_nonneg] with x hcx
    rw [mul_assoc]
    exact mul_nonneg hcx (mul_self_nonneg _)
  exact ((hle w).trans (le_add_of_nonneg_right hmass_nonneg)).trans_eq h1.symm

/-- **Unique variational solvability of the inhomogeneous elliptic Ritz problem for `c ∈ L²(Ω)`
(`1 ≤ d ≤ 4`)** (Eq. (2.7)): for every `c ∈ L²(Ω)` nonnegative almost everywhere and every
boundary datum `g` in the range of `frontierTraceEuclidL hd hΩ`, there exists a unique
`u : W^{1,2}(Ω)` minimizing `ellipticRitzFunctionalL2 hd hd4 hΩ hA hc f` subject to
`frontierTraceEuclidL hd hΩ u = g`. -/
theorem existsUnique_isVariationalSol_ellipticRitzL2
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam Lam : ℝ}
    (hA_ell : TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hA_sym : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (A x).IsSymm)
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ c x)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {g : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg : g ∈ Set.range (TauCeti.PDE.frontierTraceEuclidL hd hΩ)) :
    ∃! u : TauCeti.W1p volume Ω 2,
      IsVariationalSol (ellipticRitzFunctionalL2 hd hd4 hΩ hA hc f)
        (TauCeti.PDE.frontierTraceEuclidL hd hΩ) g u :=
  existsUnique_isVariationalSol_quadFunctional
    (ellipticEnergyBilinL2_comm_of_isSymm_ae hd hd4 hΩ hA hc hA_sym)
    (isCoercive_zeroTraceForm_ellipticEnergyBilinL2 hd hd4 hΩ hA_ell hA_meas hA hc hc_nonneg)
    ⟨hg.choose, mem_feasibleSet_iff.mpr hg.choose_spec⟩

/-- Elliptic augmented Lagrangian functional for `1 ≤ d ≤ 4` and `c ∈ L²(Ω)`
`L_β(v, μ) = J(v) - ⟪μ, trace v - g⟫_{L²(Γ)} + (β / 2) ‖trace v - g‖_{L²(Γ)}^2` from
Eq. (2.8). -/
def ellipticAugLagL2
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (β : ℝ) (v : TauCeti.W1p volume Ω 2)
    (μ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ℝ :=
  hilbertAugLag (ellipticRitzFunctionalL2 hd hd4 hΩ hA hc f)
    (TauCeti.PDE.frontierTraceEuclidL hd hΩ) g β v μ

/-- Definitional unfolding of `ellipticAugLagL2`. -/
theorem ellipticAugLagL2_def
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (β : ℝ) (v : TauCeti.W1p volume Ω 2)
    (μ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ellipticAugLagL2 hd hd4 hΩ hA hc f g β v μ =
      hilbertAugLag (ellipticRitzFunctionalL2 hd hd4 hΩ hA hc f)
        (TauCeti.PDE.frontierTraceEuclidL hd hΩ) g β v μ := by rfl

/-- **Uniqueness of the elliptic saddle point for `c ∈ L²(Ω)` (`1 ≤ d ≤ 4`)**: on any bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`1 ≤ d ≤ 4`), `ellipticAugLagL2` has at most one saddle point
`(u, λ) ∈ W^{1,2}(Ω) × L²(∂Ω)`. -/
theorem unique_isAugSaddlePoint_ellipticAugLagL2
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam Lam : ℝ}
    (hA_ell : TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hA_sym : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (A x).IsSymm)
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ c x)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (β : ℝ)
    {p₁ p₂ : TauCeti.W1p volume Ω 2 ×
      Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hp₁ : IsAugSaddlePoint (ellipticRitzFunctionalL2 hd hd4 hΩ hA hc f)
      (TauCeti.PDE.frontierTraceEuclidL hd hΩ) g β p₁.1 p₁.2)
    (hp₂ : IsAugSaddlePoint (ellipticRitzFunctionalL2 hd hd4 hΩ hA hc f)
      (TauCeti.PDE.frontierTraceEuclidL hd hΩ) g β p₂.1 p₂.2) :
    p₁ = p₂ := by
  have hcoer := isCoercive_zeroTraceForm_ellipticEnergyBilinL2 hd hd4 hΩ hA_ell hA_meas hA hc
    hc_nonneg
  have hpos_ker : ∀ w ∈ LinearMap.ker (TauCeti.PDE.frontierTraceEuclidL hd hΩ).toLinearMap,
      w ≠ 0 → 0 < ellipticEnergyBilinL2 hd hd4 hΩ hA hc w w := by
    rcases hcoer with ⟨c₀, hc₀, hle⟩
    intro w hw hw_ne
    have hnw :
        0 < ‖(⟨w, hw⟩ : LinearMap.ker (TauCeti.PDE.frontierTraceEuclidL hd hΩ).toLinearMap)‖ := by
      rw [← Submodule.norm_coe]
      exact norm_pos_iff.mpr hw_ne
    exact lt_of_lt_of_le (mul_pos (mul_pos hc₀ hnw) hnw) (hle ⟨w, hw⟩)
  exact hp₁.unique_quadFunctional_of_denseRange
    (ellipticEnergyBilinL2_comm_of_isSymm_ae hd hd4 hΩ hA hc hA_sym) hpos_ker
    (denseRange_frontierTraceEuclidL hd hΩ) hp₂

/-- **Green conormal-flux characterization for `c ∈ L²(Ω)` (`1 ≤ d ≤ 4`)**:
for `0 ≤ β`, `(u, λ)` is a saddle point of `ellipticAugLagL2` iff `trace u = g` and
`a(u, w) - ⟪f, w⟫_{L²(Ω)} = ⟪λ, trace w⟫_{L²(∂Ω)}` for every `w ∈ W^{1,2}(Ω)`. -/
theorem isAugSaddlePoint_ellipticAugLagL2_iff_conormalFlux
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hA_sym : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (A x).IsSymm)
    (hA_psd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ ξ : EuclideanSpace ℝ (Fin d), 0 ≤ ξ ⬝ᵥ (A x *ᵥ ξ))
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ c x)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {β : ℝ} (hβ : 0 ≤ β) (u : TauCeti.W1p volume Ω 2)
    (lam : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsAugSaddlePoint (ellipticRitzFunctionalL2 hd hd4 hΩ hA hc f)
        (TauCeti.PDE.frontierTraceEuclidL hd hΩ) g β u lam ↔
      TauCeti.PDE.frontierTraceEuclidL hd hΩ u = g ∧
        ∀ w : TauCeti.W1p volume Ω 2,
          ellipticEnergyBilinL2 hd hd4 hΩ hA hc u w - ellipticForcingLinear f w =
            ⟪lam, TauCeti.PDE.frontierTraceEuclidL hd hΩ w⟫_ℝ :=
  isAugSaddlePoint_quadFunctional_iff_flux
    (ellipticEnergyBilinL2_comm_of_isSymm_ae hd hd4 hΩ hA hc hA_sym)
    (ellipticEnergyBilinL2_self_nonneg hd hd4 hΩ hA hc hA_psd hc_nonneg) hβ

/-- **Ciarlet's saddle-point existence and uniqueness for the elliptic augmented Lagrangian with
`c ∈ L²(Ω)` (`1 ≤ d ≤ 4`)** (Section 2.2.1, Eq. (2.8), line 266): for `0 ≤ β`, any
uniformly elliptic symmetric `A` and nonnegative `c ∈ L²(Ω)` on a bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`1 ≤ d ≤ 4`), if the variational solution `u` admits an $L^2(\partial\Omega)$ conormal
boundary flux `lam` satisfying Green's first identity, then `(u, lam)` is the unique saddle point
in `W^{1,2}(Ω) × L²(∂Ω)` of `ellipticAugLagL2`. -/
theorem existsUnique_isAugSaddlePoint_ellipticAugLagL2
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam0 Lam : ℝ}
    (hA_ell : TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam0 Lam)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hA_sym : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (A x).IsSymm)
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ c x)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {g : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : TauCeti.W1p volume Ω 2}
    (hu : IsVariationalSol (ellipticRitzFunctionalL2 hd hd4 hΩ hA hc f)
      (TauCeti.PDE.frontierTraceEuclidL hd hΩ) g u)
    (lam : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hflux : ∀ w : TauCeti.W1p volume Ω 2,
      ellipticEnergyBilinL2 hd hd4 hΩ hA hc u w - ellipticForcingLinear f w =
        ⟪lam, TauCeti.PDE.frontierTraceEuclidL hd hΩ w⟫_ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∃! p : TauCeti.W1p volume Ω 2 ×
      Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      IsAugSaddlePoint (ellipticRitzFunctionalL2 hd hd4 hΩ hA hc f)
        (TauCeti.PDE.frontierTraceEuclidL hd hΩ) g β p.1 p.2 := by
  have hsaddle : IsAugSaddlePoint (ellipticRitzFunctionalL2 hd hd4 hΩ hA hc f)
      (TauCeti.PDE.frontierTraceEuclidL hd hΩ) g β u lam :=
    (isAugSaddlePoint_ellipticAugLagL2_iff_conormalFlux hd hd4 hΩ hA_sym
      (ae_psd_of_uniformlyEllipticOn hA_ell) hA hc hc_nonneg f g hβ u lam).mpr
      ⟨mem_feasibleSet_iff.mp (isVariationalSol_iff.mp hu).1, hflux⟩
  exact ⟨(u, lam), hsaddle, fun p hp ↦
    unique_isAugSaddlePoint_ellipticAugLagL2 hd hd4 hΩ hA_ell hA_meas hA_sym hA hc hc_nonneg
      f g β hp hsaddle⟩

/-- **Unconditional Ciarlet saddle-point existence and uniqueness on the Hilbert trace space for
`c ∈ L²(Ω)` (`1 ≤ d ≤ 4`)**: for `0 < β`, any `f ∈ L²(Ω)`, any nonnegative `c ∈ L²(Ω)`, and any
trace datum `gTrace ∈ (ker trace)ᗮ` with no extra boundary-flux regularity, the elliptic augmented
Lagrangian with orthogonal trace projection admits a unique saddle point
`(u, λ) ∈ W^{1,2}(Ω) × (ker trace)ᗮ`. -/
theorem existsUnique_isAugSaddlePoint_ellipticAugLagL2_traceSpace
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam0 Lam : ℝ}
    (hA_ell : TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam0 Lam)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hA_sym : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (A x).IsSymm)
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ c x)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (gTrace : (((TauCeti.PDE.frontierTraceEuclidL hd hΩ).ker :
      Submodule ℝ (TauCeti.W1p volume Ω 2))ᗮ))
    {β : ℝ} (hβ : 0 < β) :
    ∃! p : TauCeti.W1p volume Ω 2 ×
      (((TauCeti.PDE.frontierTraceEuclidL hd hΩ).ker :
        Submodule ℝ (TauCeti.W1p volume Ω 2))ᗮ),
      IsAugSaddlePoint (ellipticRitzFunctionalL2 hd hd4 hΩ hA hc f)
        (Submodule.orthogonalProjectionOnto
          (((TauCeti.PDE.frontierTraceEuclidL hd hΩ).ker :
            Submodule ℝ (TauCeti.W1p volume Ω 2))ᗮ)) gTrace β p.1 p.2 := by
  have hK_closed :
      IsClosed (((TauCeti.PDE.frontierTraceEuclidL hd hΩ).ker :
        Submodule ℝ (TauCeti.W1p volume Ω 2)) : Set (TauCeti.W1p volume Ω 2)) :=
    isClosed_singleton.preimage (TauCeti.PDE.frontierTraceEuclidL hd hΩ).continuous
  have hcoer := isCoercive_zeroTraceForm_ellipticEnergyBilinL2 hd hd4 hΩ hA_ell hA_meas hA hc
    hc_nonneg
  have ha₀ :
      ∃ c₀ > 0, ∀ w : ((TauCeti.PDE.frontierTraceEuclidL hd hΩ).ker :
        Submodule ℝ (TauCeti.W1p volume Ω 2)),
        c₀ * ‖w‖ * ‖w‖ ≤ ellipticEnergyBilinL2 hd hd4 hΩ hA hc w w := by
    rcases hcoer with ⟨c₀, hc₀, hle⟩
    exact ⟨c₀, hc₀, fun w ↦ by simpa [ContinuousLinearMap.zeroTraceForm_apply] using hle w⟩
  exact existsUnique_isAugSaddlePoint_orthProjection (ellipticEnergyBilinL2 hd hd4 hΩ hA hc)
    (ellipticEnergyBilinL2_comm_of_isSymm_ae hd hd4 hΩ hA hc hA_sym)
    (ellipticEnergyBilinL2_self_nonneg hd hd4 hΩ hA hc (ae_psd_of_uniformlyEllipticOn hA_ell)
      hc_nonneg)
    _ hK_closed ha₀ (ellipticForcingLinear f) gTrace hβ

end EllipticVariationalL2

/-! ### 2. Uniform Probability Measures and Stochastic Monte Carlo Reformulations -/

section UniformExpectation

/-- Normalized uniform probability measure `μ(S)⁻¹ • μ.restrict S` on a measurable set `S`. -/
def uniformProbMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α) :
    Measure α :=
  (μ S)⁻¹ • μ.restrict S

/-- Definitional unfolding of `uniformProbMeasure`. -/
theorem uniformProbMeasure_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α) :
    uniformProbMeasure μ S = (μ S)⁻¹ • μ.restrict S := by rfl

/-- When `0 < μ S` and `μ S < ⊤`, `uniformProbMeasure μ S` is a probability measure. -/
theorem isProbabilityMeasure_uniformProbMeasure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hpos : 0 < μ S) (hfin : μ S < ⊤) :
    IsProbabilityMeasure (uniformProbMeasure μ S) := by
  refine ⟨?_⟩
  rw [uniformProbMeasure_def, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hpos.ne' hfin.ne]

/-- Expectation under `uniformProbMeasure μ S` equals `(μ.real S)⁻¹ * ∫ x in S, h x ∂μ`. -/
theorem integral_uniformProbMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (h : α → ℝ) :
    ∫ x, h x ∂(uniformProbMeasure μ S) = (μ.real S)⁻¹ * ∫ x in S, h x ∂μ := by
  rw [uniformProbMeasure_def, integral_smul_measure, Measure.real_def, ENNReal.toReal_inv,
    smul_eq_mul]

/-- Set-integral recovery `μ.real S * ∫ x, h x ∂(uniformProbMeasure μ S) = ∫ x in S, h x ∂μ`
whenever `0 < μ.real S`. -/
theorem measureReal_mul_integral_uniformProbMeasure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : 0 < μ.real S) (h : α → ℝ) :
    μ.real S * ∫ x, h x ∂(uniformProbMeasure μ S) = ∫ x in S, h x ∂μ := by
  rw [integral_uniformProbMeasure, ← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul]

private lemma sub_sub_add_eq_sub_sub {a b c d : ℝ} : a - b - c + d = a - b - (c - d) := by ring

private lemma ellipticAugLag_domain_expectation {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
      ∫ x, ((1 / 2) * TauCeti.PDE.energyIntegrand (A x) 0 (c x)
          (TauCeti.PDE.jetField v x) (TauCeti.PDE.jetField v x) -
        f x * TauCeti.W1p.value v x)
        ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
    (1 / 2) * ellipticEnergyBilin hcoeff v v - ellipticForcingLinear f v := by
  have hS_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne'
      (PaperLib.Analysis.Sobolev.isBounded_of_isBoundedLipschitzDomain hΩ).measure_lt_top.ne
  have hint_en : Integrable (fun x ↦ (1 / 2 : ℝ) * TauCeti.PDE.energyIntegrand (A x) 0 (c x)
      (TauCeti.PDE.jetField v x) (TauCeti.PDE.jetField v x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (TauCeti.PDE.integrable_energyIntegrand_jetField hcoeff v v).const_mul (1 / 2)
  have hint_f : Integrable (fun x ↦ f x * TauCeti.W1p.value v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp f).integrable_mul (Lp.memLp (TauCeti.W1p.value v))
  rw [measureReal_mul_integral_uniformProbMeasure hS_pos, integral_sub hint_en hint_f,
    integral_const_mul, ellipticEnergyBilin_apply, TauCeti.PDE.energyFormH1_def,
    ellipticForcingLinear_eq_setIntegral]
  simp only [Pi.zero_apply]

private lemma ellipticAugLag_boundary_expectation {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (g : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (β : ℝ) (v : TauCeti.W1p volume Ω 2)
    (μ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
      ∫ η, (μ η * (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η - g η) -
        (β / 2) * (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η - g η) ^ 2)
        ∂(uniformProbMeasure
          (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ) =
    ⟪μ, TauCeti.PDE.frontierTraceEuclidL hd hΩ v - g⟫_ℝ -
      (β / 2) * ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ v - g‖ ^ 2 := by
  have hσ_pos :
      0 < (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ := by
    rw [Measure.real_def, TauCeti.PDE.euclideanSurfaceMeasure_univ]
    have hlt := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
    have hpos := TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hne
    rw [TauCeti.PDE.euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet,
      inter_self] at hlt hpos
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  have hint_bd1 : Integrable (fun η ↦ μ η * (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η - g η))
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have hmul := (Lp.memLp μ).integrable_mul
      (Lp.memLp (TauCeti.PDE.frontierTraceEuclidL hd hΩ v - g))
    refine hmul.congr ?_
    filter_upwards [Lp.coeFn_sub (TauCeti.PDE.frontierTraceEuclidL hd hΩ v) g] with η hsub
    simp only [Pi.mul_apply, hsub, Pi.sub_apply]
  have hint_bd2 : Integrable
      (fun η ↦ (β / 2) * (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η - g η) ^ 2)
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have hmul := ((Lp.memLp (TauCeti.PDE.frontierTraceEuclidL hd hΩ v - g)).integrable_mul
      (Lp.memLp (TauCeti.PDE.frontierTraceEuclidL hd hΩ v - g))).const_mul (β / 2)
    refine hmul.congr ?_
    filter_upwards [Lp.coeFn_sub (TauCeti.PDE.frontierTraceEuclidL hd hΩ v) g] with η hsub
    simp only [Pi.mul_apply, hsub, Pi.sub_apply, sq]
  have h1 : (∫ η, μ η * (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η - g η)
      ∂(TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      ⟪μ, TauCeti.PDE.frontierTraceEuclidL hd hΩ v - g⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (TauCeti.PDE.frontierTraceEuclidL hd hΩ v) g] with η hsub
    simp only [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply]
    ring
  have h2 : (∫ η, (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η - g η) ^ 2
      ∂(TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ v - g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (TauCeti.PDE.frontierTraceEuclidL hd hΩ v) g] with η hsub
    simp only [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, sq]
  have hbd_int :
      (∫ η, (μ η * (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η - g η) -
        (β / 2) * (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η - g η) ^ 2)
        ∂(TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      ⟪μ, TauCeti.PDE.frontierTraceEuclidL hd hΩ v - g⟫_ℝ -
        (β / 2) * ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ v - g‖ ^ 2 :=
    ((integral_sub hint_bd1 hint_bd2).trans
      (congrArg (_ - ·) (integral_const_mul (β / 2) _))).trans
      (congrArg₂ (fun a b ↦ a - (β / 2) * b) h1 h2)
  exact ((measureReal_mul_integral_uniformProbMeasure hσ_pos _).trans setIntegral_univ).trans
    hbd_int

/-- **Monte Carlo expectation identity for `ellipticAugLag`** (Eq. (3.2),
lines 430–444): expresses `ellipticAugLag` as `|Ω|` times the uniform expectation of the interior
energy density over `Ω` minus `|Γ|` times the uniform expectation of
`μ(η)(trace v(η) - g(η)) - (β / 2)(trace v(η) - g(η))^2` over `Γ`. -/
theorem ellipticAugLag_eq_expectation {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (β : ℝ) (v : TauCeti.W1p volume Ω 2)
    (μ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ellipticAugLag hd hΩ hcoeff f g β v μ =
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
        ∫ x, ((1 / 2) * TauCeti.PDE.energyIntegrand (A x) 0 (c x)
            (TauCeti.PDE.jetField v x) (TauCeti.PDE.jetField v x) -
          f x * TauCeti.W1p.value v x)
          ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d)))) -
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
        ∫ η, (μ η * (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η - g η) -
          (β / 2) * (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η - g η) ^ 2)
          ∂(uniformProbMeasure
            (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ) := by
  have hdom_eq := ellipticAugLag_domain_expectation hΩ hne hcoeff f v
  have hbd_eq := ellipticAugLag_boundary_expectation hd hΩ hne g β v μ
  have haug :
      ellipticAugLag hd hΩ hcoeff f g β v μ =
        ((1 / 2) * ellipticEnergyBilin hcoeff v v - ellipticForcingLinear f v) -
          (⟪μ, TauCeti.PDE.frontierTraceEuclidL hd hΩ v - g⟫_ℝ -
            (β / 2) * ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ v - g‖ ^ 2) := by
    rw [ellipticAugLag_def, hilbertAugLag_def, ellipticRitzFunctional_apply]
    exact sub_sub_add_eq_sub_sub
  exact haug.trans (congrArg₂ (· - ·) hdom_eq.symm hbd_eq.symm)

private lemma ellipticAugLagL2_domain_expectation {d : ℕ} (hd : 0 < d) (hd4 : d ≤ 4)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
      ∫ x, ((1 / 2) * TauCeti.PDE.energyIntegrand (A x) 0 (c x)
          (TauCeti.PDE.jetField v x) (TauCeti.PDE.jetField v x) -
        f x * TauCeti.W1p.value v x)
        ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
    (1 / 2) * ellipticEnergyBilinL2 hd hd4 hΩ hA hc v v - ellipticForcingLinear f v := by
  have hS_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne'
      (PaperLib.Analysis.Sobolev.isBounded_of_isBoundedLipschitzDomain hΩ).measure_lt_top.ne
  have hint_en : Integrable (fun x ↦ (1 / 2 : ℝ) * TauCeti.PDE.energyIntegrand (A x) 0 (c x)
      (TauCeti.PDE.jetField v x) (TauCeti.PDE.jetField v x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (integrable_energyIntegrand_jetField_of_memLp_two hd hd4 hΩ hA hc v v).const_mul (1 / 2)
  have hint_f : Integrable (fun x ↦ f x * TauCeti.W1p.value v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp f).integrable_mul (Lp.memLp (TauCeti.W1p.value v))
  rw [measureReal_mul_integral_uniformProbMeasure hS_pos, integral_sub hint_en hint_f,
    integral_const_mul, ellipticEnergyBilinL2_apply, TauCeti.PDE.energyFormH1_def,
    ellipticForcingLinear_eq_setIntegral]
  simp only [Pi.zero_apply]

/-- **Monte Carlo expectation identity for `ellipticAugLagL2`** (Eq. (3.2),
lines 430–444, for `1 ≤ d ≤ 4` and `c ∈ L²(Ω)`): expresses `ellipticAugLagL2` as `|Ω|` times
the uniform expectation of the interior energy density over `Ω` minus `|Γ|` times the uniform
expectation of `μ(η)(trace v(η) - g(η)) - (β / 2)(trace v(η) - g(η))^2` over `Γ`. -/
theorem ellipticAugLagL2_eq_expectation {d : ℕ} (hd : 0 < d) (hd4 : d ≤ 4)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (β : ℝ) (v : TauCeti.W1p volume Ω 2)
    (μ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ellipticAugLagL2 hd hd4 hΩ hA hc f g β v μ =
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
        ∫ x, ((1 / 2) * TauCeti.PDE.energyIntegrand (A x) 0 (c x)
            (TauCeti.PDE.jetField v x) (TauCeti.PDE.jetField v x) -
          f x * TauCeti.W1p.value v x)
          ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d)))) -
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
        ∫ η, (μ η * (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η - g η) -
          (β / 2) * (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η - g η) ^ 2)
          ∂(uniformProbMeasure
            (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ) := by
  have hdom_eq := ellipticAugLagL2_domain_expectation hd hd4 hΩ hne hA hc f v
  have hbd_eq := ellipticAugLag_boundary_expectation hd hΩ hne g β v μ
  have haug :
      ellipticAugLagL2 hd hd4 hΩ hA hc f g β v μ =
        ((1 / 2) * ellipticEnergyBilinL2 hd hd4 hΩ hA hc v v - ellipticForcingLinear f v) -
          (⟪μ, TauCeti.PDE.frontierTraceEuclidL hd hΩ v - g⟫_ℝ -
            (β / 2) * ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ v - g‖ ^ 2) := by
    rw [ellipticAugLagL2_def, hilbertAugLag_def, ellipticRitzFunctionalL2_apply]
    exact sub_sub_add_eq_sub_sub
  exact haug.trans (congrArg₂ (· - ·) hdom_eq.symm hbd_eq.symm)

/-- **Boundary expectation identity for `repairedDualLS`** (Eq. (3.3)):
`‖ν - (μ_k - β(B v_k - g))‖_{L²(Γ)}^2 = |Γ| * E_η[(ν(η) - μ_k(η) + β(B v_k(η) - g(η)))^2]`. -/
theorem repairedDualLS_frontierTrace_eq_expectation {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (β : ℝ)
    (ν μ_k g : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v_k : TauCeti.W1p volume Ω 2) :
    repairedDualLS (TauCeti.PDE.frontierTraceEuclidL hd hΩ) g β ν μ_k v_k =
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
        ∫ η, (ν η - μ_k η + β * (TauCeti.PDE.frontierTraceEuclidL hd hΩ v_k η - g η)) ^ 2
          ∂(uniformProbMeasure
            (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ) := by
  have hσ_pos :
      0 < (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ := by
    rw [Measure.real_def, TauCeti.PDE.euclideanSurfaceMeasure_univ]
    have hlt := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
    have hpos := TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hne
    rw [TauCeti.PDE.euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet,
      inter_self] at hlt hpos
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  rw [measureReal_mul_integral_uniformProbMeasure hσ_pos, setIntegral_univ,
    repairedDualLS_eq_norm_add_sq, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (ν - μ_k) (β • (TauCeti.PDE.frontierTraceEuclidL hd hΩ v_k - g)),
    Lp.coeFn_sub ν μ_k,
    Lp.coeFn_smul β (TauCeti.PDE.frontierTraceEuclidL hd hΩ v_k - g),
    Lp.coeFn_sub (TauCeti.PDE.frontierTraceEuclidL hd hΩ v_k) g] with η hadd hsub1 hsmul hsub2
  simp only [RCLike.inner_apply, conj_trivial, hadd, hsub1, hsmul, hsub2, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sq]

/-- **Boundary sign discrepancy in Eq. (3.2) (line 443)**:
when `0 < β` and `B v ≠ g`, the true augmented Lagrangian boundary term
`-⟪μ, B v - g⟫_ℝ + (β / 2) ‖B v - g‖ ^ 2` differs by `β ‖B v - g‖ ^ 2 > 0` from the
sign-reversed expression `-⟪μ, B v - g⟫_ℝ - (β / 2) ‖B v - g‖ ^ 2`. -/
theorem paperPDELossBoundary_ne_true_of_trace_ne
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {β : ℝ} (hβ : 0 < β) {μ Bv g : W} (hBv : Bv ≠ g) :
    -⟪μ, Bv - g⟫_ℝ + (β / 2) * ‖Bv - g‖ ^ 2 ≠
      -⟪μ, Bv - g⟫_ℝ - (β / 2) * ‖Bv - g‖ ^ 2 := by
  have hnorm_pos : 0 < ‖Bv - g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hBv))
  have hdiff : 0 < β * ‖Bv - g‖ ^ 2 := mul_pos hβ hnorm_pos
  linarith

end UniformExpectation

/-! ### 3. Exact 2D/3D Dirichlet Poisson Benchmark on `(0, 1)^d` (Section 4.1) -/

section PoissonBenchmark

/-- Exact manufactured solution `u(x) = ∑_{i=1}^d (sin(2π x_i) + 5/4)` on `(0, 1)^d` from
Section 4.1 (line 544). -/
def poissonBenchSol (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (Real.sin (2 * Real.pi * x i) + 5 / 4)

/-- Definitional unfolding of `poissonBenchSol`. -/
theorem poissonBenchSol_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    poissonBenchSol d x = ∑ i : Fin d, (Real.sin (2 * Real.pi * x i) + 5 / 4) := by rfl

/-- Exact Poisson right-hand side `f(x) = -Δu(x) = 4π² ∑_{i=1}^d sin(2π x_i)` on `(0, 1)^d`
matching `poissonBenchSol` in Section 4.1 (line 542). -/
def poissonBenchRhs (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  4 * Real.pi ^ 2 * ∑ i : Fin d, Real.sin (2 * Real.pi * x i)

/-- Definitional unfolding of `poissonBenchRhs`. -/
theorem poissonBenchRhs_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    poissonBenchRhs d x = 4 * Real.pi ^ 2 * ∑ i : Fin d, Real.sin (2 * Real.pi * x i) := by rfl

/-- `poissonBenchSol d` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_poissonBenchSol (d : ℕ) : ContDiff ℝ ⊤ (poissonBenchSol d) := by
  rw [show poissonBenchSol d = fun x ↦ ∑ i : Fin d, (Real.sin (2 * Real.pi * x i) + 5 / 4) from rfl]
  refine ContDiff.sum fun i _ ↦ ?_
  exact (Real.contDiff_sin.comp
    (contDiff_const.mul (contDiff_piLp_apply (p := (2 : ℝ≥0∞)) (i := i)))).add
    contDiff_const

/-- Uniform positive lower bound `d / 4 ≤ poissonBenchSol d x` for every `x : ℝ^d` (since
`-1 ≤ sin(2π x_i)` gives `1/4 ≤ sin(2π x_i) + 5/4`). -/
theorem poissonBenchSol_ge_quarter_mul_dim (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (d : ℝ) / 4 ≤ poissonBenchSol d x := by
  rw [poissonBenchSol_def]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      (1 / 4 : ℝ) ≤ Real.sin (2 * Real.pi * x i) + 5 / 4 := fun i _ ↦ by
    linarith [Real.neg_one_le_sin (2 * Real.pi * x i)]
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

/-- For every positive dimension `0 < d`, `poissonBenchSol d x ≠ 0` everywhere on `ℝ^d`, so
`relErrorIn` and `relErrorBd` have strictly positive denominators on `(0, 1)^d`. -/
theorem poissonBenchSol_ne_zero {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    poissonBenchSol d x ≠ 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 4 := div_pos (Nat.cast_pos.mpr hd) (by norm_num)
  linarith [poissonBenchSol_ge_quarter_mul_dim d x]

private lemma poissonBenchSol_update (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : ℝ) :
    poissonBenchSol d (WithLp.toLp 2 (Function.update x.ofLp i t)) =
      (Real.sin (2 * Real.pi * t) + 5 / 4) +
        ∑ j ∈ Finset.univ.erase i, (Real.sin (2 * Real.pi * x j) + 5 / 4) := by
  rw [poissonBenchSol_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [Function.update_self]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [Function.update_of_ne hji]

/-- **Exact Poisson PDE verification**: `-Δ(poissonBenchSol d)(x) = poissonBenchRhs d x` for
every `x ∈ EuclideanSpace ℝ (Fin d)`. -/
theorem neg_laplacian_poissonBenchSol (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    -(∑ i : Fin d,
        deriv (fun t ↦ deriv (fun s ↦
          poissonBenchSol d (WithLp.toLp 2 (Function.update x.ofLp i s))) t) (x i)) =
      poissonBenchRhs d x := by
  have hcoord : ∀ i : Fin d,
      deriv (fun t ↦ deriv (fun s ↦
        poissonBenchSol d (WithLp.toLp 2 (Function.update x.ofLp i s))) t) (x i) =
      -(4 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x i)) := fun i ↦ by
    have h1 : (fun s ↦ poissonBenchSol d (WithLp.toLp 2 (Function.update x.ofLp i s))) =
        fun s ↦ (Real.sin (2 * Real.pi * s) + 5 / 4) +
          ∑ j ∈ Finset.univ.erase i, (Real.sin (2 * Real.pi * x j) + 5 / 4) :=
      funext (poissonBenchSol_update d x i)
    have hd1 : (fun t ↦ deriv (fun s ↦
        poissonBenchSol d (WithLp.toLp 2 (Function.update x.ofLp i s))) t) =
        fun t ↦ 2 * Real.pi * Real.cos (2 * Real.pi * t) := by
      ext t; rw [h1]
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s) + 5 / 4)
          (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t :=
        ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hlin).add_const (5 / 4)
      rw [(hsin.add_const _).deriv]; ring
    rw [hd1]
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) (x i) := by
      simpa using (hasDerivAt_id (x i)).const_mul (2 * Real.pi)
    have hcos : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * Real.cos (2 * Real.pi * t))
        (2 * Real.pi * (-Real.sin (2 * Real.pi * x i) * (2 * Real.pi))) (x i) :=
      ((Real.hasDerivAt_cos (2 * Real.pi * x i)).comp (x i) hlin).const_mul (2 * Real.pi)
    rw [hcos.deriv]; ring
  simp only [hcoord, Finset.sum_neg_distrib, neg_neg, ← Finset.mul_sum, poissonBenchRhs_def]

end PoissonBenchmark

end Papers.arxiv_2106_14348

end
