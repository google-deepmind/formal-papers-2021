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

public import Papers.arxiv_2106_14348.BoxDomain
public import Papers.arxiv_2106_14348.EllipticPDE

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2106_14348.SobolevL2

/-!
# Linear and Nonlinear Eigenvalue Problems, Normalization, and Eigenvalue Benchmarks

Formalizes the linear and nonlinear (Gross--Pitaevskii) eigenvalue applications of Jianguo Huang,
Haoqin Wang, and Tao Zhou, *An Augmented Lagrangian Deep Learning Method for Variational Problems
with Essential Boundary Conditions* (`arXiv:2106.14348`, Sections 2.2.2, 2.2.3, Section 3
Eqs. (3.4)–(3.7), and Sections 4.2–4.3), under standard Lean axioms:

1. **Linear eigenvalue problems and $L^2$-normalization** (Section 2.2.2, Eq. (2.9),
   and Section 3 Eqs. (3.4)–(3.5)): defines `l2Normalize` ($\tilde{v} = v / \|v\|_{0,\Omega}$), the
   elliptic Rayleigh quotient `ellipticRayleigh`, the normalized Rayleigh functional
   `modifiedLinEigEnergy`, and the linear-eigenvalue augmented Lagrangian `linEigAugLag`. Proves
   scale invariance of weak eigenpairs $(\rho, c u)$ ($c \ne 0$) and of `ellipticRayleigh`,
   equivalence `modifiedLinEigEnergy hcoeff v = ellipticRayleigh hcoeff v` for
   $\|v\|_{0,\Omega} \ne 0$, zero-trace reduction of `linEigAugLag`, and the uniform Monte Carlo
   expectation identities (lines 466–477).
2. **Nonlinear Gross--Pitaevskii eigenvalue problems** (Section 2.2.3, Eq. (2.13), and Section 3
   Eqs. (3.6)–(3.7)): defines `gpEnergy`, its $L^2$-normalized counterpart `modifiedGpEnergy`, the
   weak nonlinear eigenpair predicate `IsWeakGPEigenpair`, and `nonEigAugLag`. Proves exact
   variational equivalence between the unit-sphere constrained problem Eq. (2.14)
   and the unconstrained-norm normalized problem Eq. (2.15), the eigenvalue identity
   $\rho = a(u, u) + \int_\Omega (V u^2 + u^4)$, and the uniform-expectation rewrite
   (lines 483–497).
3. **Exact 2D/3D Dirichlet Laplacian eigenvalue benchmark and Gross--Pitaevskii ansatz**
   (Sections 4.2–4.3): defines `linEigBenchSol` ($u(\boldsymbol{x}) = \prod_{i=1}^d
   \sin(\pi(x_i - 1))$), `linEigBenchVal` ($\rho = d\pi^2$), `gpBenchPotential`
   ($V(\boldsymbol{x}) = \sum_{i=1}^d x_i^2$), `unitCubeBubble` ($\ell(\boldsymbol{x}) =
   \prod_{i=1}^d x_i(1 - x_i)$), and `gpRefAnsatz`, proving exact Dirichlet boundary vanishing,
   $-\Delta u = d\pi^2 u$, variational ground-state eigenvalue
   `dirichletVariationalEigenvalue (unitCube d) 1 = d * π ^ 2`, and exact boundary vanishing of
   `gpRefAnsatz`.

## Main declarations

* `Papers.arxiv_2106_14348.l2Normalize`,
  `Papers.arxiv_2106_14348.norm_value_l2Normalize_eq_one`,
  `Papers.arxiv_2106_14348.ellipticRayleigh`, `Papers.arxiv_2106_14348.ellipticRayleigh_smul`,
  `Papers.arxiv_2106_14348.modifiedLinEigEnergy`,
  `Papers.arxiv_2106_14348.modifiedLinEigEnergy_eq_ellipticRayleigh`,
  `Papers.arxiv_2106_14348.isWeakLinEig_smul`, `Papers.arxiv_2106_14348.linEigAugLag`,
  `Papers.arxiv_2106_14348.linEigAugLag_eq_expectation`,
  `Papers.arxiv_2106_14348.repairedDualLS_l2Normalize_eq_expectation`.
* `Papers.arxiv_2106_14348.gpEnergy`, `Papers.arxiv_2106_14348.modifiedGpEnergy`,
  `Papers.arxiv_2106_14348.modifiedGpEnergy_smul`,
  `Papers.arxiv_2106_14348.isVariationalSol_modifiedGpEnergy_iff`,
  `Papers.arxiv_2106_14348.IsWeakGPEigenpair`,
  `Papers.arxiv_2106_14348.IsWeakGPEigenpair.eigenvalue_eq`,
  `Papers.arxiv_2106_14348.nonEigAugLag`,
  `Papers.arxiv_2106_14348.nonEigAugLag_eq_expectation`,
  `Papers.arxiv_2106_14348.nonEigAugLag_eq_expectation_of_memLp_two`,
  `Papers.arxiv_2106_14348.paperNonEigAugLag_ne_true_of_modifiedGpEnergy_ne_zero`.
* `Papers.arxiv_2106_14348.linEigBenchSol`, `Papers.arxiv_2106_14348.linEigBenchVal`,
  `Papers.arxiv_2106_14348.linEigBenchSol_eq_zero_on_frontier`,
  `Papers.arxiv_2106_14348.neg_laplacian_linEigBenchSol`,
  `Papers.arxiv_2106_14348.dirichletVariationalEigenvalue_unitCube_one`,
  `Papers.arxiv_2106_14348.gpBenchPotential`, `Papers.arxiv_2106_14348.unitCubeBubble`,
  `Papers.arxiv_2106_14348.gpRefAnsatz`,
  `Papers.arxiv_2106_14348.gpRefAnsatz_eq_zero_on_frontier`.

## Source correspondence

Corresponds to `revision.tex` (`arXiv:2106.14348`):
* Section 2.2.2, Eqs. (2.9) and (2.12) (lines 269–310) and Section 3 Eqs. (3.4)–(3.5)
  (lines 464–480):
  `l2Normalize`, `ellipticRayleigh`, `ellipticRayleigh_smul`, `modifiedLinEigEnergy`,
  `modifiedLinEigEnergy_eq_ellipticRayleigh`, `isWeakLinEig_smul`, `linEigAugLag`,
  `linEigAugLag_eq_expectation`, `repairedDualLS_l2Normalize_eq_expectation`.
* Section 2.2.3, Eqs. (2.13) and (2.16) (lines 312–349) and Section 3 Eqs. (3.6)–(3.7)
  (lines 482–500):
  `gpEnergy`, `modifiedGpEnergy`, `modifiedGpEnergy_smul`,
  `isVariationalSol_modifiedGpEnergy_iff`, `IsWeakGPEigenpair`,
  `IsWeakGPEigenpair.eigenvalue_eq`, `nonEigAugLag`, `nonEigAugLag_eq_expectation`,
  `nonEigAugLag_eq_expectation_of_memLp_two`,
  `paperNonEigAugLag_ne_true_of_modifiedGpEnergy_ne_zero`.
* Section 4.2, Dirichlet Laplacian ground-state benchmark on `(0, 1)^d` (lines 714–727):
  `linEigBenchSol`, `linEigBenchVal`, `linEigBenchSol_eq_zero_on_frontier`,
  `neg_laplacian_linEigBenchSol`, `dirichletVariationalEigenvalue_unitCube_one`.
* Section 4.3, Nonlinear Schrödinger potential and hard-boundary ansatz (lines 913–931):
  `gpBenchPotential`, `unitCubeBubble`, `gpRefAnsatz`, `gpRefAnsatz_eq_zero_on_frontier`.

## Formalization Notes

* **Factor of `1 / 2` in Section 3 Eq. (3.6) (lines 485–487)**: Eq. (2.15)
  (line 338) defines `\tilde{J}(v)` with a leading `1 / 2` factor, whereas lines 485–487 omit
  `1 / 2` from the first two expectation terms of `L_β(v, μ)`. `nonEigAugLag` and
  `nonEigAugLag_eq_expectation` preserve the `1 / 2` factor from Eq. (2.15)
  and Eq. (2.16), and `paperNonEigAugLag_ne_true_of_modifiedGpEnergy_ne_zero` proves
  that omitting `1 / 2` shifts the objective by `modifiedGpEnergy hcoeff V v` whenever
  `modifiedGpEnergy hcoeff V v ≠ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_14348

open MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Matrix

/-! ### 1. L²-Normalization and Linear Eigenvalue Formulation (Section 2.2.2) -/

section LinearEigenvalue

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {p : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {q : EuclideanSpace ℝ (Fin d) → ℝ}

/-- $L^2(\Omega)$-normalization
$\tilde{v} = v / \|v\|_{0,\Omega} = \|v\|_{L^2(\Omega)}^{-1} \cdot v$
on `W^{1,2}(Ω)` (evaluating to `0` when `‖W1p.value v‖ = 0`). -/
def l2Normalize (v : TauCeti.W1p volume Ω 2) : TauCeti.W1p volume Ω 2 :=
  ‖TauCeti.W1p.value v‖⁻¹ • v

/-- Definitional unfolding of `l2Normalize`. -/
theorem l2Normalize_def (v : TauCeti.W1p volume Ω 2) :
    l2Normalize v = ‖TauCeti.W1p.value v‖⁻¹ • v := by rfl

@[simp, grind =]
theorem l2Normalize_zero : l2Normalize (0 : TauCeti.W1p volume Ω 2) = 0 := by
  simp [l2Normalize_def]

/-- Whenever `TauCeti.W1p.value v ≠ 0`, `l2Normalize v` has unit $L^2(\Omega)$-norm. -/
theorem norm_value_l2Normalize_eq_one {v : TauCeti.W1p volume Ω 2}
    (hv : TauCeti.W1p.value v ≠ 0) :
    ‖TauCeti.W1p.value (l2Normalize v)‖ = 1 := by
  have hval : TauCeti.W1p.value (l2Normalize v) =
      ‖TauCeti.W1p.value v‖⁻¹ • TauCeti.W1p.value v := by
    rw [l2Normalize_def, ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
  have hnorm_ne : ‖TauCeti.W1p.value v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [hval, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hnorm_ne]

/-- Positive scalar invariance `l2Normalize (c • v) = l2Normalize v` for `0 < c`. -/
theorem l2Normalize_smul_of_pos {c : ℝ} (hc : 0 < c) (v : TauCeti.W1p volume Ω 2) :
    l2Normalize (c • v) = l2Normalize v := by
  have hval : TauCeti.W1p.value (c • v) = c • TauCeti.W1p.value v := by
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
  rw [l2Normalize_def, l2Normalize_def, hval, norm_smul, Real.norm_of_nonneg hc.le,
    mul_inv, smul_smul, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

/-- Sign flip `l2Normalize ((-1 : ℝ) • v) = -l2Normalize v`. -/
theorem l2Normalize_neg (v : TauCeti.W1p volume Ω 2) :
    l2Normalize (-v) = -l2Normalize v := by
  have hval : TauCeti.W1p.value (-v) = -TauCeti.W1p.value v := by
    rw [← TauCeti.W1p.valueL_apply, map_neg, TauCeti.W1p.valueL_apply]
  rw [l2Normalize_def, l2Normalize_def, hval, norm_neg, smul_neg]

/-- `l2Normalize` preserves `W^{1,2}_0(Ω)` membership. -/
theorem l2Normalize_mem_w1p0Submodule {v : TauCeti.W1p volume Ω 2}
    (hv : v ∈ TauCeti.w1p0Submodule volume Ω 2) :
    l2Normalize v ∈ TauCeti.w1p0Submodule volume Ω 2 :=
  (TauCeti.w1p0Submodule volume Ω 2).smul_mem _ hv

/-- **Scale invariance of weak linear eigenpairs** (Section 2.2.2, line 293): if `(ρ, u)` solves
`a(u, w) = ρ ⟪u, w⟫_{L²(Ω)}` for all `w ∈ W^{1,2}_0(Ω)`, then `(ρ, c • u)` is also a weak
eigenpair for every `c : ℝ`. -/
theorem isWeakLinEig_smul
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (p x) 0 (q x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {ρ : ℝ} {u : TauCeti.W1p volume Ω 2}
    (hu0 : u ∈ TauCeti.w1p0Submodule volume Ω 2)
    (heig : ∀ w ∈ TauCeti.w1p0Submodule volume Ω 2,
      ellipticEnergyBilin hcoeff u w = ρ * ⟪TauCeti.W1p.value u, TauCeti.W1p.value w⟫_ℝ)
    (c : ℝ) :
    c • u ∈ TauCeti.w1p0Submodule volume Ω 2 ∧
      ∀ w ∈ TauCeti.w1p0Submodule volume Ω 2,
        ellipticEnergyBilin hcoeff (c • u) w =
          ρ * ⟪TauCeti.W1p.value (c • u), TauCeti.W1p.value w⟫_ℝ := by
  refine ⟨(TauCeti.w1p0Submodule volume Ω 2).smul_mem c hu0, fun w hw ↦ ?_⟩
  have hval : TauCeti.W1p.value (c • u) = c • TauCeti.W1p.value u := by
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
  rw [map_smul, smul_apply, smul_eq_mul, heig w hw, hval, inner_smul_left,
    RCLike.conj_to_real]
  ring

/-- Elliptic Rayleigh quotient `J(v) = a(v, v) / ‖v‖_{L²(Ω)}^2` from Eq. (2.10)
(line 289). -/
def ellipticRayleigh
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (p x) 0 (q x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) : ℝ :=
  ellipticEnergyBilin hcoeff v v / ‖TauCeti.W1p.value v‖ ^ 2

/-- Definitional unfolding of `ellipticRayleigh`. -/
theorem ellipticRayleigh_def
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (p x) 0 (q x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    ellipticRayleigh hcoeff v =
      ellipticEnergyBilin hcoeff v v / ‖TauCeti.W1p.value v‖ ^ 2 := by rfl

/-- Scale invariance `ellipticRayleigh hcoeff (c • v) = ellipticRayleigh hcoeff v` for every
nonzero scalar `c ≠ 0`. -/
theorem ellipticRayleigh_smul
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (p x) 0 (q x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {c : ℝ} (hc : c ≠ 0) (v : TauCeti.W1p volume Ω 2) :
    ellipticRayleigh hcoeff (c • v) = ellipticRayleigh hcoeff v := by
  have hval : TauCeti.W1p.value (c • v) = c • TauCeti.W1p.value v := by
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
  have hbil : ellipticEnergyBilin hcoeff (c • v) (c • v) =
      c ^ 2 * ellipticEnergyBilin hcoeff v v := by
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  have hnorm : ‖TauCeti.W1p.value (c • v)‖ ^ 2 = c ^ 2 * ‖TauCeti.W1p.value v‖ ^ 2 := by
    rw [hval, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [ellipticRayleigh_def, ellipticRayleigh_def, hbil, hnorm,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Normalized Rayleigh energy `\tilde{J}(v) = a(\tilde{v}, \tilde{v})` with
`\tilde{v} = l2Normalize v` from Eq. (2.11) (line 298). -/
def modifiedLinEigEnergy
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (p x) 0 (q x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) : ℝ :=
  ellipticEnergyBilin hcoeff (l2Normalize v) (l2Normalize v)

/-- Definitional unfolding of `modifiedLinEigEnergy`. -/
theorem modifiedLinEigEnergy_def
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (p x) 0 (q x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    modifiedLinEigEnergy hcoeff v =
      ellipticEnergyBilin hcoeff (l2Normalize v) (l2Normalize v) := by rfl

/-- Exact equivalence `\tilde{J}(v) = ellipticRayleigh hcoeff v` whenever
`TauCeti.W1p.value v ≠ 0`. -/
theorem modifiedLinEigEnergy_eq_ellipticRayleigh
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (p x) 0 (q x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {v : TauCeti.W1p volume Ω 2} (hv : TauCeti.W1p.value v ≠ 0) :
    modifiedLinEigEnergy hcoeff v = ellipticRayleigh hcoeff v := by
  have hnorm_ne : ‖TauCeti.W1p.value v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  simp only [modifiedLinEigEnergy_def, l2Normalize_def, map_smul, smul_apply, smul_eq_mul,
    ellipticRayleigh_def, div_eq_mul_inv]
  ring

/-- Linear-eigenvalue augmented Lagrangian
`L_β(v, μ) = \tilde{J}(v) - ⟪μ, trace \tilde{v}⟫_{L²(Γ)} + (β / 2) ‖trace \tilde{v}‖_{L²(Γ)}^2`
from Eq. (2.12) (line 306). -/
def linEigAugLag
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (p x) 0 (q x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (β : ℝ) (v : TauCeti.W1p volume Ω 2)
    (μ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ℝ :=
  modifiedLinEigEnergy hcoeff v -
    ⟪μ, TauCeti.PDE.frontierTraceEuclidL hd hΩ (l2Normalize v)⟫_ℝ +
    (β / 2) * ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ (l2Normalize v)‖ ^ 2

/-- Definitional unfolding of `linEigAugLag`. -/
theorem linEigAugLag_def
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (p x) 0 (q x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (β : ℝ) (v : TauCeti.W1p volume Ω 2)
    (μ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    linEigAugLag hd hΩ hcoeff β v μ =
      modifiedLinEigEnergy hcoeff v -
        ⟪μ, TauCeti.PDE.frontierTraceEuclidL hd hΩ (l2Normalize v)⟫_ℝ +
        (β / 2) * ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ (l2Normalize v)‖ ^ 2 := by rfl

/-- On `v ∈ W^{1,2}_0(Ω)` with `TauCeti.W1p.value v ≠ 0`, `linEigAugLag` reduces identically to
the Rayleigh quotient `ellipticRayleigh hcoeff v`. -/
theorem linEigAugLag_eq_ellipticRayleigh_of_mem_w1p0
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (p x) 0 (q x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (β : ℝ) {v : TauCeti.W1p volume Ω 2} (hv0 : v ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hv : TauCeti.W1p.value v ≠ 0)
    (μ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    linEigAugLag hd hΩ hcoeff β v μ = ellipticRayleigh hcoeff v := by
  have htr : TauCeti.PDE.frontierTraceEuclidL hd hΩ (l2Normalize v) = 0 :=
    (TauCeti.PDE.mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ _).mp
      (l2Normalize_mem_w1p0Submodule hv0)
  rw [linEigAugLag_def, htr, inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero,
    sub_zero, add_zero, modifiedLinEigEnergy_eq_ellipticRayleigh hcoeff hv]

/-- **Eigenvalue dual least-squares expectation identity** (Eqs. (3.5) and (3.7), lines 472–477
and 492–497):
`J_λ(ν; μ_k, \tilde{v}_k) = |Γ| * E_η[(ν(η) - μ_k(η) + β * trace(\tilde{v}_k)(η))^2]`. -/
theorem repairedDualLS_l2Normalize_eq_expectation
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (β : ℝ)
    (ν μ_k : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v_k : TauCeti.W1p volume Ω 2) :
    repairedDualLS (TauCeti.PDE.frontierTraceEuclidL hd hΩ) 0 β ν μ_k (l2Normalize v_k) =
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
        ∫ η, (ν η - μ_k η +
            β * TauCeti.PDE.frontierTraceEuclidL hd hΩ (l2Normalize v_k) η) ^ 2
          ∂(uniformProbMeasure
            (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ) := by
  rw [repairedDualLS_frontierTrace_eq_expectation hd hΩ hne β ν μ_k 0 (l2Normalize v_k)]
  congr 1
  refine integral_congr_ae ?_
  have h0_ae :
      ((0 : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[uniformProbMeasure
          (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ] 0 := by
    rw [Filter.EventuallyEq, ae_iff, uniformProbMeasure_def, smul_apply,
      Measure.restrict_univ, smul_eq_mul, ae_iff.mp (Lp.coeFn_zero ℝ 2 _), mul_zero]
  filter_upwards [h0_ae] with η h0
  rw [h0, Pi.zero_apply, sub_zero]

private lemma measureReal_domain_pos {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [Measure.real_def]
  exact ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne'
    (PaperLib.Analysis.Sobolev.isBounded_of_isBoundedLipschitzDomain hΩ).measure_lt_top.ne

private lemma measureReal_frontier_pos {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    0 < (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ := by
  rw [Measure.real_def, TauCeti.PDE.euclideanSurfaceMeasure_univ]
  have hlt := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  have hpos := TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hne
  rw [TauCeti.PDE.euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet,
    inter_self] at hlt hpos
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

private lemma linEig_alg {a_vv nV volΩ b1 tNorm β : ℝ} (hvol : volΩ ≠ 0) (hn : nV ≠ 0) :
    a_vv / nV ^ 2 - nV⁻¹ * b1 + (β / 2) * (nV⁻¹ * tNorm) ^ 2 =
      (a_vv / volΩ) / (nV ^ 2 / volΩ) - b1 / nV +
        (β * tNorm ^ 2) / (2 * volΩ * (nV ^ 2 / volΩ)) := by
  field_simp [hvol, hn]

private lemma frontierTrace_l2Normalize_terms {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {v : TauCeti.W1p volume Ω 2} (hv : TauCeti.W1p.value v ≠ 0)
    (μ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪μ, TauCeti.PDE.frontierTraceEuclidL hd hΩ (l2Normalize v)⟫_ℝ =
      ‖TauCeti.W1p.value v‖⁻¹ * ⟪μ, TauCeti.PDE.frontierTraceEuclidL hd hΩ v⟫_ℝ ∧
    ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ (l2Normalize v)‖ ^ 2 =
      (‖TauCeti.W1p.value v‖⁻¹ * ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ v‖) ^ 2 := by
  have hnorm_pos : 0 < ‖TauCeti.W1p.value v‖ := norm_pos_iff.mpr hv
  have htr :
      TauCeti.PDE.frontierTraceEuclidL hd hΩ (l2Normalize v) =
        ‖TauCeti.W1p.value v‖⁻¹ • TauCeti.PDE.frontierTraceEuclidL hd hΩ v := by
    rw [l2Normalize_def, map_smul]
  rw [htr, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm_pos]
  exact ⟨rfl, rfl⟩

/-- **Linear-eigenvalue Monte Carlo expectation identity** (Section 3, Eq. (3.4), lines 466–471):
expresses `linEigAugLag` as a ratio of uniform expectations over `Ω` and `Γ` whenever `Ω` is
nonempty and `TauCeti.W1p.value v ≠ 0`. -/
theorem linEigAugLag_eq_expectation
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (p x) 0 (q x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (β : ℝ) {v : TauCeti.W1p volume Ω 2} (hv : TauCeti.W1p.value v ≠ 0)
    (μ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    linEigAugLag hd hΩ hcoeff β v μ =
      (∫ x, TauCeti.PDE.energyIntegrand (p x) 0 (q x)
          (TauCeti.PDE.jetField v x) (TauCeti.PDE.jetField v x)
          ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) /
        (∫ z, (TauCeti.W1p.value v z) ^ 2
          ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) -
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
        ∫ η, μ η * TauCeti.PDE.frontierTraceEuclidL hd hΩ v η
          ∂(uniformProbMeasure
            (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ)) /
        Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          ∫ z, (TauCeti.W1p.value v z) ^ 2
            ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) +
      (β * (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
        ∫ η, (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η) ^ 2
          ∂(uniformProbMeasure
            (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ)) /
        (2 * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          ∫ z, (TauCeti.W1p.value v z) ^ 2
            ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
  have hvol_pos := measureReal_domain_pos hΩ hne
  have hσ_pos := measureReal_frontier_pos hΩ hne
  have hnorm_pos : 0 < ‖TauCeti.W1p.value v‖ := norm_pos_iff.mpr hv
  have hnum_mul :
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
        ∫ x, TauCeti.PDE.energyIntegrand (p x) 0 (q x)
            (TauCeti.PDE.jetField v x) (TauCeti.PDE.jetField v x)
            ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      ellipticEnergyBilin hcoeff v v := by
    rw [measureReal_mul_integral_uniformProbMeasure hvol_pos, ellipticEnergyBilin_apply,
      TauCeti.PDE.energyFormH1_def]
    simp only [Pi.zero_apply]
  have hden_mul :
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
        ∫ z, (TauCeti.W1p.value v z) ^ 2
          ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      ‖TauCeti.W1p.value v‖ ^ 2 := by
    rw [measureReal_mul_integral_uniformProbMeasure hvol_pos, ← real_inner_self_eq_norm_sq,
      L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, sq]
  have hnum :
      (∫ x, TauCeti.PDE.energyIntegrand (p x) 0 (q x)
          (TauCeti.PDE.jetField v x) (TauCeti.PDE.jetField v x)
          ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      ellipticEnergyBilin hcoeff v v / volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [eq_div_iff hvol_pos.ne', mul_comm]
    exact hnum_mul
  have hden :
      (∫ z, (TauCeti.W1p.value v z) ^ 2
          ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      ‖TauCeti.W1p.value v‖ ^ 2 / volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [eq_div_iff hvol_pos.ne', mul_comm]
    exact hden_mul
  have hsqrt :
      Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
        ∫ z, (TauCeti.W1p.value v z) ^ 2
          ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      ‖TauCeti.W1p.value v‖ := by
    rw [hden_mul, Real.sqrt_sq hnorm_pos.le]
  have hbd1 :
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
        ∫ η, μ η * TauCeti.PDE.frontierTraceEuclidL hd hΩ v η
          ∂(uniformProbMeasure
            (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ) =
      ⟪μ, TauCeti.PDE.frontierTraceEuclidL hd hΩ v⟫_ℝ := by
    rw [measureReal_mul_integral_uniformProbMeasure hσ_pos, setIntegral_univ, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hbd2 :
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
        ∫ η, (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η) ^ 2
          ∂(uniformProbMeasure
            (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ) =
      ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ v‖ ^ 2 := by
    rw [measureReal_mul_integral_uniformProbMeasure hσ_pos, setIntegral_univ,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, sq]
  rcases frontierTrace_l2Normalize_terms hd hΩ hv μ with ⟨htr1, htr2⟩
  have hlhs :
      linEigAugLag hd hΩ hcoeff β v μ =
        ellipticEnergyBilin hcoeff v v / ‖TauCeti.W1p.value v‖ ^ 2 -
          ‖TauCeti.W1p.value v‖⁻¹ * ⟪μ, TauCeti.PDE.frontierTraceEuclidL hd hΩ v⟫_ℝ +
          (β / 2) * (‖TauCeti.W1p.value v‖⁻¹ * ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ v‖) ^ 2 :=
    congrArg₂ (· + ·)
      (congrArg₂ (· - ·)
        ((modifiedLinEigEnergy_eq_ellipticRayleigh hcoeff hv).trans (ellipticRayleigh_def hcoeff v))
        htr1)
      (congrArg ((β / 2) * ·) htr2)
  have hrhs1 :
      (∫ x, TauCeti.PDE.energyIntegrand (p x) 0 (q x)
          (TauCeti.PDE.jetField v x) (TauCeti.PDE.jetField v x)
          ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) /
        (∫ z, (TauCeti.W1p.value v z) ^ 2
          ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) -
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
        ∫ η, μ η * TauCeti.PDE.frontierTraceEuclidL hd hΩ v η
          ∂(uniformProbMeasure
            (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ)) /
        Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          ∫ z, (TauCeti.W1p.value v z) ^ 2
            ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      (ellipticEnergyBilin hcoeff v v / volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
          (‖TauCeti.W1p.value v‖ ^ 2 / volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) -
        ⟪μ, TauCeti.PDE.frontierTraceEuclidL hd hΩ v⟫_ℝ / ‖TauCeti.W1p.value v‖ :=
    congrArg₂ (· - ·) (congrArg₂ (· / ·) hnum hden) (congrArg₂ (· / ·) hbd1 hsqrt)
  have hrhs2 :
      (β * (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
        ∫ η, (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η) ^ 2
          ∂(uniformProbMeasure
            (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ)) /
        (2 * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          ∫ z, (TauCeti.W1p.value v z) ^ 2
            ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      (β * ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ v‖ ^ 2) /
        (2 * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          (‖TauCeti.W1p.value v‖ ^ 2 / volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
    have htop :
        β * (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
          ∫ η, (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η) ^ 2
            ∂(uniformProbMeasure
              (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ) =
        β * ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ v‖ ^ 2 := by
      rw [mul_assoc, hbd2]
    exact congrArg₂ (· / ·) htop
      (congrArg (2 * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * ·) hden)
  exact hlhs.trans
    ((linEig_alg hvol_pos.ne' hnorm_pos.ne').trans (congrArg₂ (· + ·) hrhs1 hrhs2).symm)

end LinearEigenvalue

/-! ### 2. Nonlinear Gross--Pitaevskii Eigenvalue Problem (Section 2.2.3) -/

section NonlinearEigenvalue

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- Gross--Pitaevskii energy functional
`J(v) = (1 / 2) (a(v, v) + ∫ x in Ω, (V x * (v x)^2 + (v x)^4))` from
Eq. (2.14) (line 330), where `a(v, v) = ∫_Ω ⟪A ∇v, ∇v⟫`. -/
def gpEnergy
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (v : TauCeti.W1p volume Ω 2) : ℝ :=
  (1 / 2) * (ellipticEnergyBilin hcoeff v v +
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (V x * (TauCeti.W1p.value v x) ^ 2 + (TauCeti.W1p.value v x) ^ 4))

/-- Definitional unfolding of `gpEnergy`. -/
theorem gpEnergy_def
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (v : TauCeti.W1p volume Ω 2) :
    gpEnergy hcoeff V v =
      (1 / 2) * (ellipticEnergyBilin hcoeff v v +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (V x * (TauCeti.W1p.value v x) ^ 2 + (TauCeti.W1p.value v x) ^ 4)) := by rfl

/-- Normalized Gross--Pitaevskii energy `\tilde{J}(v) = gpEnergy hcoeff V (l2Normalize v)` from
Eq. (2.15) (line 338). -/
def modifiedGpEnergy
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (v : TauCeti.W1p volume Ω 2) : ℝ :=
  gpEnergy hcoeff V (l2Normalize v)

/-- Definitional unfolding of `modifiedGpEnergy`. -/
theorem modifiedGpEnergy_def
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (v : TauCeti.W1p volume Ω 2) :
    modifiedGpEnergy hcoeff V v = gpEnergy hcoeff V (l2Normalize v) := by rfl

/-- Even-sign invariance `gpEnergy hcoeff V (-v) = gpEnergy hcoeff V v`. -/
theorem gpEnergy_neg
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (v : TauCeti.W1p volume Ω 2) :
    gpEnergy hcoeff V (-v) = gpEnergy hcoeff V v := by
  have hval : TauCeti.W1p.value (-v) = -TauCeti.W1p.value v := by
    rw [← TauCeti.W1p.valueL_apply, map_neg, TauCeti.W1p.valueL_apply]
  have hint :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (V x * (TauCeti.W1p.value (-v) x) ^ 2 + (TauCeti.W1p.value (-v) x) ^ 4)) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (V x * (TauCeti.W1p.value v x) ^ 2 + (TauCeti.W1p.value v x) ^ 4) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (TauCeti.W1p.value v)] with x hx
    rw [hval, hx, Pi.neg_apply]
    ring
  simp only [gpEnergy_def, map_neg, neg_apply, neg_neg, hint]

/-- Nonzero scalar invariance `modifiedGpEnergy hcoeff V (c • v) = modifiedGpEnergy hcoeff V v`
for every `c ≠ 0`. -/
theorem modifiedGpEnergy_smul
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) {c : ℝ} (hc : c ≠ 0) (v : TauCeti.W1p volume Ω 2) :
    modifiedGpEnergy hcoeff V (c • v) = modifiedGpEnergy hcoeff V v := by
  rcases lt_trichotomy c 0 with hneg | rfl | hpos
  · have hpos' : 0 < -c := neg_pos.mpr hneg
    have hrew : c • v = -((-c) • v) := by rw [neg_smul, neg_neg]
    rw [modifiedGpEnergy_def, hrew, l2Normalize_neg, gpEnergy_neg, l2Normalize_smul_of_pos hpos',
      ← modifiedGpEnergy_def]
  · exact absurd rfl hc
  · rw [modifiedGpEnergy_def, l2Normalize_smul_of_pos hpos, ← modifiedGpEnergy_def]

/-- When `‖TauCeti.W1p.value v‖ = 1`, `modifiedGpEnergy hcoeff V v = gpEnergy hcoeff V v`. -/
theorem modifiedGpEnergy_eq_gpEnergy_of_norm_eq_one
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) {v : TauCeti.W1p volume Ω 2}
    (hv : ‖TauCeti.W1p.value v‖ = 1) :
    modifiedGpEnergy hcoeff V v = gpEnergy hcoeff V v := by
  rw [modifiedGpEnergy_def, l2Normalize_def, hv, inv_one, one_smul]

/-- **Variational equivalence between Eqs. (2.14) and (2.15)**: a unit-norm function
`u ∈ W^{1,2}(Ω)` minimizes `gpEnergy hcoeff V`
over `{v ∈ W^{1,2}_0(Ω) | ‖v‖_{L²(Ω)} = 1}` iff `u` minimizes `modifiedGpEnergy hcoeff V` over
`{v ∈ W^{1,2}_0(Ω) | v ≠ 0}`. -/
theorem isVariationalSol_modifiedGpEnergy_iff
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) {u : TauCeti.W1p volume Ω 2}
    (hunorm : ‖TauCeti.W1p.value u‖ = 1) :
    IsMinOn (gpEnergy hcoeff V)
        {v : TauCeti.W1p volume Ω 2 |
          v ∈ TauCeti.w1p0Submodule volume Ω 2 ∧ ‖TauCeti.W1p.value v‖ = 1} u ↔
      IsMinOn (modifiedGpEnergy hcoeff V)
        {v : TauCeti.W1p volume Ω 2 |
          v ∈ TauCeti.w1p0Submodule volume Ω 2 ∧ TauCeti.W1p.value v ≠ 0} u := by
  rw [isMinOn_iff, isMinOn_iff]
  refine ⟨fun hmin v ⟨hv0, hvne⟩ ↦ ?_, fun hmin v ⟨hv0, hvnorm⟩ ↦ ?_⟩
  · rw [modifiedGpEnergy_eq_gpEnergy_of_norm_eq_one hcoeff V hunorm, modifiedGpEnergy_def]
    exact hmin (l2Normalize v)
      ⟨l2Normalize_mem_w1p0Submodule hv0, norm_value_l2Normalize_eq_one hvne⟩
  · have hvne : TauCeti.W1p.value v ≠ 0 := by intro h0; simp [h0] at hvnorm
    have hle := hmin v ⟨hv0, hvne⟩
    rwa [modifiedGpEnergy_eq_gpEnergy_of_norm_eq_one hcoeff V hunorm,
      modifiedGpEnergy_eq_gpEnergy_of_norm_eq_one hcoeff V hvnorm] at hle

/-- Weak Gross--Pitaevskii nonlinear eigenpair `(ρ, u)` solving Eq. (2.13) (line 317):
`u ∈ W^{1,2}_0(Ω)`, `‖u‖_{L²(Ω)} = 1`, and for all `w ∈ W^{1,2}_0(Ω)`, `V u w + u^3 w ∈ L¹(Ω)`
and `a(u, w) + ∫_Ω (V u w + u^3 w) = ρ ⟪u, w⟫_{L²(Ω)}`. -/
def IsWeakGPEigenpair
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ) (u : TauCeti.W1p volume Ω 2) : Prop :=
  u ∈ TauCeti.w1p0Submodule volume Ω 2 ∧
    ‖TauCeti.W1p.value u‖ = 1 ∧
    ∀ w ∈ TauCeti.w1p0Submodule volume Ω 2,
      Integrable (fun x ↦
          V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x +
            (TauCeti.W1p.value u x) ^ 3 * TauCeti.W1p.value w x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ellipticEnergyBilin hcoeff u w +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x +
            (TauCeti.W1p.value u x) ^ 3 * TauCeti.W1p.value w x) =
        ρ * ⟪TauCeti.W1p.value u, TauCeti.W1p.value w⟫_ℝ

/-- Definitional unfolding of `IsWeakGPEigenpair`. -/
theorem isWeakGPEigenpair_def
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ) (u : TauCeti.W1p volume Ω 2) :
    IsWeakGPEigenpair hcoeff V ρ u =
      (u ∈ TauCeti.w1p0Submodule volume Ω 2 ∧
        ‖TauCeti.W1p.value u‖ = 1 ∧
        ∀ w ∈ TauCeti.w1p0Submodule volume Ω 2,
          Integrable (fun x ↦
              V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x +
                (TauCeti.W1p.value u x) ^ 3 * TauCeti.W1p.value w x)
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
          ellipticEnergyBilin hcoeff u w +
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              (V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x +
                (TauCeti.W1p.value u x) ^ 3 * TauCeti.W1p.value w x) =
            ρ * ⟪TauCeti.W1p.value u, TauCeti.W1p.value w⟫_ℝ) := by rfl

/-- **Nonlinear Rayleigh eigenvalue formula**: any weak Gross--Pitaevskii eigenpair `(ρ, u)`
satisfies `ρ = a(u, u) + ∫ x in Ω, (V x * (u x)^2 + (u x)^4)`. -/
theorem IsWeakGPEigenpair.eigenvalue_eq
    {hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ} {u : TauCeti.W1p volume Ω 2}
    (h : IsWeakGPEigenpair hcoeff V ρ u) :
    ρ = ellipticEnergyBilin hcoeff u u +
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (V x * (TauCeti.W1p.value u x) ^ 2 + (TauCeti.W1p.value u x) ^ 4) := by
  rcases h with ⟨hu0, hunorm, heq⟩
  have hself := (heq u hu0).2
  rw [real_inner_self_eq_norm_sq, hunorm, one_pow, mul_one] at hself
  have hint :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (V x * TauCeti.W1p.value u x * TauCeti.W1p.value u x +
          (TauCeti.W1p.value u x) ^ 3 * TauCeti.W1p.value u x)) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (V x * (TauCeti.W1p.value u x) ^ 2 + (TauCeti.W1p.value u x) ^ 4) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [hint] at hself
  exact hself.symm

/-- Nonlinear-eigenvalue augmented Lagrangian
`L_β(v, μ) = \tilde{J}(v) - ⟪μ, trace \tilde{v}⟫_{L²(Γ)} + (β / 2) ‖trace \tilde{v}‖_{L²(Γ)}^2`
from Eq. (2.16) (line 345). -/
def nonEigAugLag
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (v : TauCeti.W1p volume Ω 2)
    (μ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ℝ :=
  modifiedGpEnergy hcoeff V v -
    ⟪μ, TauCeti.PDE.frontierTraceEuclidL hd hΩ (l2Normalize v)⟫_ℝ +
    (β / 2) * ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ (l2Normalize v)‖ ^ 2

/-- Definitional unfolding of `nonEigAugLag`. -/
theorem nonEigAugLag_def
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (v : TauCeti.W1p volume Ω 2)
    (μ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    nonEigAugLag hd hΩ hcoeff V β v μ =
      modifiedGpEnergy hcoeff V v -
        ⟪μ, TauCeti.PDE.frontierTraceEuclidL hd hΩ (l2Normalize v)⟫_ℝ +
        (β / 2) * ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ (l2Normalize v)‖ ^ 2 := by rfl

private lemma nonEig_alg {a_vv v2 v4 nV volΩ b1 tNorm β : ℝ}
    (hvol : volΩ ≠ 0) (hn : nV ≠ 0) :
    (1 / 2) * ((a_vv + v2) / nV ^ 2 + v4 / nV ^ 4) -
        nV⁻¹ * b1 + (β / 2) * (nV⁻¹ * tNorm) ^ 2 =
      (1 / 2) * (((a_vv + v2) / volΩ) / (nV ^ 2 / volΩ) +
          (v4 / volΩ) / (volΩ * (nV ^ 2 / volΩ) ^ 2)) -
        b1 / nV + (β * tNorm ^ 2) / (2 * volΩ * (nV ^ 2 / volΩ)) := by
  field_simp [hvol, hn]

private lemma modifiedGpEnergy_eq_div {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {v : TauCeti.W1p volume Ω 2}
    (hV : Integrable (fun x ↦ V x * (TauCeti.W1p.value v x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hv4 : Integrable (fun x ↦ (TauCeti.W1p.value v x) ^ 4)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hv : TauCeti.W1p.value v ≠ 0) :
    modifiedGpEnergy hcoeff V v =
      (1 / 2) *
        ((ellipticEnergyBilin hcoeff v v +
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), V x * (TauCeti.W1p.value v x) ^ 2) /
          ‖TauCeti.W1p.value v‖ ^ 2 +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (TauCeti.W1p.value v x) ^ 4) /
          ‖TauCeti.W1p.value v‖ ^ 4) := by
  have hval_ae :
      (TauCeti.W1p.value (l2Normalize v) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ‖TauCeti.W1p.value v‖⁻¹ * TauCeti.W1p.value v x := by
    have hsmul_val :
        TauCeti.W1p.value (l2Normalize v) =
          ‖TauCeti.W1p.value v‖⁻¹ • TauCeti.W1p.value v := by
      rw [l2Normalize_def, ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
    rw [hsmul_val]
    filter_upwards [Lp.coeFn_smul ‖TauCeti.W1p.value v‖⁻¹ (TauCeti.W1p.value v)] with x hx
    rw [Pi.smul_apply, smul_eq_mul] at hx
    exact hx
  have hint_norm :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (V x * (TauCeti.W1p.value (l2Normalize v) x) ^ 2 +
          (TauCeti.W1p.value (l2Normalize v) x) ^ 4)) =
      (‖TauCeti.W1p.value v‖ ^ 2)⁻¹ *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), V x * (TauCeti.W1p.value v x) ^ 2) +
      (‖TauCeti.W1p.value v‖ ^ 4)⁻¹ *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (TauCeti.W1p.value v x) ^ 4) := by
    have hcongr :
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (V x * (TauCeti.W1p.value (l2Normalize v) x) ^ 2 +
            (TauCeti.W1p.value (l2Normalize v) x) ^ 4)) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((‖TauCeti.W1p.value v‖ ^ 2)⁻¹ * (V x * (TauCeti.W1p.value v x) ^ 2) +
            (‖TauCeti.W1p.value v‖ ^ 4)⁻¹ * (TauCeti.W1p.value v x) ^ 4) := by
      refine integral_congr_ae ?_
      filter_upwards [hval_ae] with x hx
      rw [hx]
      ring
    rw [hcongr, integral_add (hV.const_mul _) (hv4.const_mul _),
      integral_const_mul, integral_const_mul]
  have hquad_norm :
      ellipticEnergyBilin hcoeff (l2Normalize v) (l2Normalize v) =
        ellipticEnergyBilin hcoeff v v / ‖TauCeti.W1p.value v‖ ^ 2 :=
    (modifiedLinEigEnergy_eq_ellipticRayleigh hcoeff hv).trans (ellipticRayleigh_def hcoeff v)
  have hstep :
      modifiedGpEnergy hcoeff V v =
        (1 / 2) *
          (ellipticEnergyBilin hcoeff v v / ‖TauCeti.W1p.value v‖ ^ 2 +
            ((‖TauCeti.W1p.value v‖ ^ 2)⁻¹ *
              (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), V x * (TauCeti.W1p.value v x) ^ 2) +
            (‖TauCeti.W1p.value v‖ ^ 4)⁻¹ *
              (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (TauCeti.W1p.value v x) ^ 4))) :=
    congrArg ((1 / 2 : ℝ) * ·) (congrArg₂ (· + ·) hquad_norm hint_norm)
  refine hstep.trans (congrArg ((1 / 2 : ℝ) * ·) ?_)
  generalize ellipticEnergyBilin hcoeff v v = a
  generalize (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), V x * (TauCeti.W1p.value v x) ^ 2) = b
  generalize (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (TauCeti.W1p.value v x) ^ 4) = c
  generalize ‖TauCeti.W1p.value v‖ = n
  simp only [div_eq_mul_inv]
  ring

private lemma nonEig_domain_ratio_eq
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {v : TauCeti.W1p volume Ω 2}
    (hV : Integrable (fun x ↦ V x * (TauCeti.W1p.value v x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hvol_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ((∫ x, (TauCeti.PDE.energyIntegrand (A x) 0 0
          (TauCeti.PDE.jetField v x) (TauCeti.PDE.jetField v x) +
        V x * (TauCeti.W1p.value v x) ^ 2)
        ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) /
      (∫ z, (TauCeti.W1p.value v z) ^ 2
        ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) +
    (∫ x, (TauCeti.W1p.value v x) ^ 4
        ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) /
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
        (∫ z, (TauCeti.W1p.value v z) ^ 2
          ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) ^ 2)) =
    (((ellipticEnergyBilin hcoeff v v +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), V x * (TauCeti.W1p.value v x) ^ 2) /
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
      (‖TauCeti.W1p.value v‖ ^ 2 / volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) +
    ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (TauCeti.W1p.value v x) ^ 4) /
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
        (‖TauCeti.W1p.value v‖ ^ 2 / volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ 2)) := by
  have hint_en := TauCeti.PDE.integrable_energyIntegrand_jetField hcoeff v v
  have hint_sum :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (TauCeti.PDE.energyIntegrand (A x) 0 0
          (TauCeti.PDE.jetField v x) (TauCeti.PDE.jetField v x) +
        V x * (TauCeti.W1p.value v x) ^ 2)) =
      ellipticEnergyBilin hcoeff v v +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), V x * (TauCeti.W1p.value v x) ^ 2 := by
    have hadd := integral_add hint_en hV
    rw [ellipticEnergyBilin_apply, TauCeti.PDE.energyFormH1_def]
    simpa only [Pi.zero_apply] using hadd
  have hnum1 :
      (∫ x, (TauCeti.PDE.energyIntegrand (A x) 0 0
            (TauCeti.PDE.jetField v x) (TauCeti.PDE.jetField v x) +
          V x * (TauCeti.W1p.value v x) ^ 2)
          ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      (ellipticEnergyBilin hcoeff v v +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), V x * (TauCeti.W1p.value v x) ^ 2) /
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [eq_div_iff hvol_pos.ne', mul_comm,
      measureReal_mul_integral_uniformProbMeasure hvol_pos]
    exact hint_sum
  have hnum2 :
      (∫ x, (TauCeti.W1p.value v x) ^ 4
          ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (TauCeti.W1p.value v x) ^ 4) /
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [eq_div_iff hvol_pos.ne', mul_comm]
    exact measureReal_mul_integral_uniformProbMeasure hvol_pos _
  have hden :
      (∫ z, (TauCeti.W1p.value v z) ^ 2
          ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      ‖TauCeti.W1p.value v‖ ^ 2 / volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [eq_div_iff hvol_pos.ne', mul_comm, measureReal_mul_integral_uniformProbMeasure hvol_pos,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, sq]
  exact congrArg₂ (· + ·) (congrArg₂ (· / ·) hnum1 hden)
    (congrArg₂ (· / ·) hnum2
      (congrArg (fun x ↦ volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * x ^ 2) hden))

/-- **Nonlinear-eigenvalue Monte Carlo expectation identity** (Section 3, Eq. (3.6),
lines 483–491, retaining the `1 / 2` factor from Eq. (2.15)): expresses
`nonEigAugLag` as a ratio of uniform expectations over `Ω` and `Γ` whenever `Ω` is nonempty,
`TauCeti.W1p.value v ≠ 0`, and `V * v^2` and `v^4` are integrable on `Ω`. -/
theorem nonEigAugLag_eq_expectation
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {v : TauCeti.W1p volume Ω 2}
    (hV : Integrable (fun x ↦ V x * (TauCeti.W1p.value v x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hv4 : Integrable (fun x ↦ (TauCeti.W1p.value v x) ^ 4)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hv : TauCeti.W1p.value v ≠ 0) (β : ℝ)
    (μ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    nonEigAugLag hd hΩ hcoeff V β v μ =
      (1 / 2) *
        ((∫ x, (TauCeti.PDE.energyIntegrand (A x) 0 0
              (TauCeti.PDE.jetField v x) (TauCeti.PDE.jetField v x) +
            V x * (TauCeti.W1p.value v x) ^ 2)
            ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) /
          (∫ z, (TauCeti.W1p.value v z) ^ 2
            ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) +
        (∫ x, (TauCeti.W1p.value v x) ^ 4
            ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) /
          (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
            (∫ z, (TauCeti.W1p.value v z) ^ 2
              ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) ^ 2)) -
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
        ∫ η, μ η * TauCeti.PDE.frontierTraceEuclidL hd hΩ v η
          ∂(uniformProbMeasure
            (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ)) /
        Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          ∫ z, (TauCeti.W1p.value v z) ^ 2
            ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) +
      (β * (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
        ∫ η, (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η) ^ 2
          ∂(uniformProbMeasure
            (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ)) /
        (2 * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          ∫ z, (TauCeti.W1p.value v z) ^ 2
            ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
  have hvol_pos := measureReal_domain_pos hΩ hne
  have hσ_pos := measureReal_frontier_pos hΩ hne
  have hnorm_pos : 0 < ‖TauCeti.W1p.value v‖ := norm_pos_iff.mpr hv
  have hden_mul :
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
        ∫ z, (TauCeti.W1p.value v z) ^ 2
          ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      ‖TauCeti.W1p.value v‖ ^ 2 := by
    rw [measureReal_mul_integral_uniformProbMeasure hvol_pos, ← real_inner_self_eq_norm_sq,
      L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, sq]
  have hden :
      (∫ z, (TauCeti.W1p.value v z) ^ 2
          ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      ‖TauCeti.W1p.value v‖ ^ 2 / volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [eq_div_iff hvol_pos.ne', mul_comm]
    exact hden_mul
  have hsqrt :
      Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
        ∫ z, (TauCeti.W1p.value v z) ^ 2
          ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      ‖TauCeti.W1p.value v‖ := by
    rw [hden_mul, Real.sqrt_sq hnorm_pos.le]
  have hbd1 :
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
        ∫ η, μ η * TauCeti.PDE.frontierTraceEuclidL hd hΩ v η
          ∂(uniformProbMeasure
            (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ) =
      ⟪μ, TauCeti.PDE.frontierTraceEuclidL hd hΩ v⟫_ℝ := by
    rw [measureReal_mul_integral_uniformProbMeasure hσ_pos, setIntegral_univ, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hbd2 :
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
        ∫ η, (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η) ^ 2
          ∂(uniformProbMeasure
            (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ) =
      ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ v‖ ^ 2 := by
    rw [measureReal_mul_integral_uniformProbMeasure hσ_pos, setIntegral_univ,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, sq]
  have hmod := modifiedGpEnergy_eq_div hcoeff hV hv4 hv
  rcases frontierTrace_l2Normalize_terms hd hΩ hv μ with ⟨htr1, htr2⟩
  have hlhs :
      nonEigAugLag hd hΩ hcoeff V β v μ =
        (1 / 2) *
          ((ellipticEnergyBilin hcoeff v v +
              ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), V x * (TauCeti.W1p.value v x) ^ 2) /
            ‖TauCeti.W1p.value v‖ ^ 2 +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (TauCeti.W1p.value v x) ^ 4) /
            ‖TauCeti.W1p.value v‖ ^ 4) -
        ‖TauCeti.W1p.value v‖⁻¹ * ⟪μ, TauCeti.PDE.frontierTraceEuclidL hd hΩ v⟫_ℝ +
        (β / 2) * (‖TauCeti.W1p.value v‖⁻¹ * ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ v‖) ^ 2 :=
    congrArg₂ (· + ·) (congrArg₂ (· - ·) hmod htr1) (congrArg ((β / 2) * ·) htr2)
  have hrhs1 :=
    congrArg₂ (· - ·)
      (congrArg ((1 / 2 : ℝ) * ·) (nonEig_domain_ratio_eq hcoeff hV hvol_pos))
      (congrArg₂ (· / ·) hbd1 hsqrt)
  have hrhs2 :
      (β * (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
        ∫ η, (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η) ^ 2
          ∂(uniformProbMeasure
            (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ)) /
        (2 * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          ∫ z, (TauCeti.W1p.value v z) ^ 2
            ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      (β * ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ v‖ ^ 2) /
        (2 * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          (‖TauCeti.W1p.value v‖ ^ 2 / volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
    have htop :
        β * (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
          ∫ η, (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η) ^ 2
            ∂(uniformProbMeasure
              (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ) =
        β * ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ v‖ ^ 2 := by
      rw [mul_assoc, hbd2]
    exact congrArg₂ (· / ·) htop
      (congrArg (2 * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * ·) hden)
  exact hlhs.trans
    ((nonEig_alg hvol_pos.ne' hnorm_pos.ne').trans (congrArg₂ (· + ·) hrhs1 hrhs2).symm)

/-- **Nonlinear-eigenvalue Monte Carlo expectation identity for `V ∈ L²(Ω)` (`1 ≤ d ≤ 4`)**
(Section 2.2.3, line 323 and Section 3, Eq. (3.6), lines 483–491): derives `V v^2, v^4 ∈ L¹(Ω)`
automatically from `1 ≤ d ≤ 4`, `V ∈ L²(Ω)`, and `v ∈ W^{1,2}(Ω)` via `W^{1,2}(Ω) ↪ L⁴(Ω)`. -/
theorem nonEigAugLag_eq_expectation_of_memLp_two
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {v : TauCeti.W1p volume Ω 2} (hv : TauCeti.W1p.value v ≠ 0) (β : ℝ)
    (μ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    nonEigAugLag hd hΩ hcoeff V β v μ =
      (1 / 2) *
        ((∫ x, (TauCeti.PDE.energyIntegrand (A x) 0 0
              (TauCeti.PDE.jetField v x) (TauCeti.PDE.jetField v x) +
            V x * (TauCeti.W1p.value v x) ^ 2)
            ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) /
          (∫ z, (TauCeti.W1p.value v z) ^ 2
            ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) +
        (∫ x, (TauCeti.W1p.value v x) ^ 4
            ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) /
          (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
            (∫ z, (TauCeti.W1p.value v z) ^ 2
              ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) ^ 2)) -
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
        ∫ η, μ η * TauCeti.PDE.frontierTraceEuclidL hd hΩ v η
          ∂(uniformProbMeasure
            (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ)) /
        Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          ∫ z, (TauCeti.W1p.value v z) ^ 2
            ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) +
      (β * (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ *
        ∫ η, (TauCeti.PDE.frontierTraceEuclidL hd hΩ v η) ^ 2
          ∂(uniformProbMeasure
            (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ)) /
        (2 * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) *
          ∫ z, (TauCeti.W1p.value v z) ^ 2
            ∂(uniformProbMeasure volume (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
  have hVv2 : Integrable (fun x ↦ V x * (TauCeti.W1p.value v x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    simpa only [mul_assoc, sq] using integrable_mul_value_sq_of_memLp_two hd hd4 hΩ hV v v
  exact nonEigAugLag_eq_expectation hd hΩ hne hcoeff hVv2
    (integrable_value_pow_four_of_isBoundedLipschitzDomain hd hd4 hΩ v) hv β μ

/-- **Factor-of-`1 / 2` discrepancy in Section 3 Eq. (3.6) (lines 485–487)**: omitting the
factor `1 / 2` in the first two expectation terms of `L_β(v, μ)` changes `modifiedGpEnergy`
to `2 * modifiedGpEnergy`, shifting `nonEigAugLag` by `modifiedGpEnergy hcoeff V v` whenever
`modifiedGpEnergy hcoeff V v ≠ 0`. -/
theorem paperNonEigAugLag_ne_true_of_modifiedGpEnergy_ne_zero
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) {v : TauCeti.W1p volume Ω 2}
    (hE : modifiedGpEnergy hcoeff V v ≠ 0)
    (μ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    2 * modifiedGpEnergy hcoeff V v -
        ⟪μ, TauCeti.PDE.frontierTraceEuclidL hd hΩ (l2Normalize v)⟫_ℝ +
        (β / 2) * ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ (l2Normalize v)‖ ^ 2 ≠
      nonEigAugLag hd hΩ hcoeff V β v μ := by
  rw [nonEigAugLag_def]
  intro h
  apply hE
  linarith

end NonlinearEigenvalue

/-! ### 3. Exact Dirichlet Eigenvalue and Gross--Pitaevskii Benchmarks on `(0, 1)^d` -/

section EigenvalueBenchmarks

/-- Exact smallest Dirichlet Laplacian eigenfunction `u(x) = ∏_{i=1}^d sin(π (x_i - 1))` on
`(0, 1)^d` from Section 4.2 (line 725). -/
def linEigBenchSol (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, Real.sin (Real.pi * (x i - 1))

/-- Definitional unfolding of `linEigBenchSol`. -/
theorem linEigBenchSol_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    linEigBenchSol d x = ∏ i : Fin d, Real.sin (Real.pi * (x i - 1)) := by rfl

/-- Exact smallest Dirichlet Laplacian eigenvalue `ρ = d π²` on `(0, 1)^d` from Section 4.2
(line 723). -/
def linEigBenchVal (d : ℕ) : ℝ := (d : ℝ) * Real.pi ^ 2

/-- Definitional unfolding of `linEigBenchVal`. -/
theorem linEigBenchVal_def (d : ℕ) : linEigBenchVal d = (d : ℝ) * Real.pi ^ 2 := by rfl

/-- `linEigBenchSol d` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_linEigBenchSol (d : ℕ) : ContDiff ℝ ⊤ (linEigBenchSol d) := by
  have hprod : ∀ s : Finset (Fin d),
      ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∏ i ∈ s, Real.sin (Real.pi * (x i - 1))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (Real.contDiff_sin.comp
        (contDiff_const.mul ((contDiff_piLp_apply (p := (2 : ℝ≥0∞)) (i := a)).sub
          contDiff_const))).mul ih
  exact hprod Finset.univ

/-- Exact homogeneous Dirichlet boundary condition `linEigBenchSol d x = 0` on
`Γ = ∂((0, 1)^d)`. -/
theorem linEigBenchSol_eq_zero_on_frontier (d : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (unitCube d : Set (EuclideanSpace ℝ (Fin d)))) :
    linEigBenchSol d x = 0 := by
  rcases mem_frontier_unitCube_iff.mp hx with ⟨_, i₀, hi₀⟩
  rw [linEigBenchSol_def]
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  rcases hi₀ with hx0 | hx1
  · rw [hx0, zero_sub, mul_neg, mul_one, Real.sin_neg, Real.sin_pi, neg_zero]
  · rw [hx1, sub_self, mul_zero, Real.sin_zero]

private lemma linEigBenchSol_update (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : ℝ) :
    linEigBenchSol d (WithLp.toLp 2 (Function.update x.ofLp i t)) =
      Real.sin (Real.pi * (t - 1)) *
        ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (x j - 1)) := by
  rw [linEigBenchSol_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [Function.update_self]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [Function.update_of_ne hji]

/-- **Exact Laplacian eigenvalue PDE verification**:
`-Δ(linEigBenchSol d)(x) = d π² · linEigBenchSol d x` everywhere on `EuclideanSpace ℝ (Fin d)`. -/
theorem neg_laplacian_linEigBenchSol (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    -(∑ i : Fin d,
        deriv (fun t ↦ deriv (fun s ↦
          linEigBenchSol d (WithLp.toLp 2 (Function.update x.ofLp i s))) t) (x i)) =
      linEigBenchVal d * linEigBenchSol d x := by
  have hcoord : ∀ i : Fin d,
      deriv (fun t ↦ deriv (fun s ↦
        linEigBenchSol d (WithLp.toLp 2 (Function.update x.ofLp i s))) t) (x i) =
      -(Real.pi ^ 2 * linEigBenchSol d x) := fun i ↦ by
    let rest : ℝ := ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (x j - 1))
    have h1 : (fun s ↦ linEigBenchSol d (WithLp.toLp 2 (Function.update x.ofLp i s))) =
        fun s ↦ Real.sin (Real.pi * (s - 1)) * rest :=
      funext (linEigBenchSol_update d x i)
    have hd1 : (fun t ↦ deriv (fun s ↦
        linEigBenchSol d (WithLp.toLp 2 (Function.update x.ofLp i s))) t) =
        fun t ↦ (Real.pi * Real.cos (Real.pi * (t - 1))) * rest := by
      ext t; rw [h1]
      have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * (s - 1)) Real.pi t := by
        simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul Real.pi
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * (s - 1)))
          (Real.cos (Real.pi * (t - 1)) * Real.pi) t := by
        change HasDerivAt (Real.sin ∘ fun s : ℝ ↦ Real.pi * (s - 1)) _ t
        exact (Real.hasDerivAt_sin (Real.pi * (t - 1))).comp t hlin
      rw [(hsin.mul_const rest).deriv]; ring
    rw [hd1]
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * (t - 1)) Real.pi (x i) := by
      simpa using ((hasDerivAt_id (x i)).sub_const (1 : ℝ)).const_mul Real.pi
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.pi * Real.cos (Real.pi * (t - 1)) * rest)
        ((Real.pi * (-Real.sin (Real.pi * (x i - 1)) * Real.pi)) * rest) (x i) := by
      have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * (t - 1)))
          (-Real.sin (Real.pi * (x i - 1)) * Real.pi) (x i) := by
        change HasDerivAt (Real.cos ∘ fun t : ℝ ↦ Real.pi * (t - 1)) _ (x i)
        exact (Real.hasDerivAt_cos (Real.pi * (x i - 1))).comp (x i) hlin
      exact (hc.const_mul Real.pi).mul_const rest
    rw [hcos.deriv]
    have hprod : Real.sin (Real.pi * (x i - 1)) * rest = linEigBenchSol d x :=
      (linEigBenchSol_update d x i (x i)).symm.trans (by
        congr 1; ext j; simp)
    calc
      Real.pi * (-Real.sin (Real.pi * (x i - 1)) * Real.pi) * rest
        = -(Real.pi ^ 2 * (Real.sin (Real.pi * (x i - 1)) * rest)) := by ring
      _ = -(Real.pi ^ 2 * linEigBenchSol d x) := by rw [hprod]
  simp only [hcoord, Finset.sum_neg_distrib, neg_neg, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, linEigBenchVal_def]
  ring

/-- **Exact variational ground-state eigenvalue of the unit cube**:
`TauCeti.PDE.dirichletVariationalEigenvalue (unitCube d) 1 = d π²` (`linEigBenchVal d`). -/
theorem dirichletVariationalEigenvalue_unitCube_one (d : ℕ) :
    TauCeti.PDE.dirichletVariationalEigenvalue (unitCube d) 1 = linEigBenchVal d := by
  rw [unitCube_def]
  exact (TauCeti.PDE.dirichletVariationalEigenvalue_box_one (a := 0) (b := 1)
    fun _ ↦ zero_lt_one).trans (by simp [linEigBenchVal_def])

/-- Harmonic trapping potential `V(x) = ∑_{i=1}^d x_i^2` of the nonlinear Schrödinger /
Gross--Pitaevskii benchmark in Section 4.3 (line 925). -/
def gpBenchPotential (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (x i) ^ 2

/-- Definitional unfolding of `gpBenchPotential`. -/
theorem gpBenchPotential_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    gpBenchPotential d x = ∑ i : Fin d, (x i) ^ 2 := by rfl

/-- `gpBenchPotential d` is nonnegative everywhere on `ℝ^d`. -/
theorem gpBenchPotential_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gpBenchPotential d x :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)

/-- Unit-cube bubble boundary multiplier `ℓ(x) = ∏_{i=1}^d x_i (1 - x_i)` from Section 4.3
(line 929). -/
def unitCubeBubble (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, x i * (1 - x i)

/-- Definitional unfolding of `unitCubeBubble`. -/
theorem unitCubeBubble_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    unitCubeBubble d x = ∏ i : Fin d, x i * (1 - x i) := by rfl

/-- `unitCubeBubble d` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_unitCubeBubble (d : ℕ) : ContDiff ℝ ⊤ (unitCubeBubble d) := by
  have hprod : ∀ s : Finset (Fin d),
      ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ s, x i * (1 - x i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact ((contDiff_piLp_apply (p := (2 : ℝ≥0∞)) (i := a)).mul
        (contDiff_const.sub (contDiff_piLp_apply (p := (2 : ℝ≥0∞)) (i := a)))).mul ih
  exact hprod Finset.univ

/-- Strictly positive inside the open unit cube `(0, 1)^d`: `0 < unitCubeBubble d x` for all
`x ∈ unitCube d`. -/
theorem unitCubeBubble_pos_of_mem_unitCube (d : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) :
    0 < unitCubeBubble d x := by
  rw [mem_unitCube_iff] at hx
  rw [unitCubeBubble_def]
  exact Finset.prod_pos fun i _ ↦ mul_pos (hx i).1 (sub_pos.mpr (hx i).2)

/-- Vanishes identically on `Γ = ∂((0, 1)^d)`: `unitCubeBubble d x = 0` for all
`x ∈ frontier (unitCube d)`. -/
theorem unitCubeBubble_eq_zero_on_frontier (d : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (unitCube d : Set (EuclideanSpace ℝ (Fin d)))) :
    unitCubeBubble d x = 0 := by
  rcases mem_frontier_unitCube_iff.mp hx with ⟨_, i₀, hi₀⟩
  rw [unitCubeBubble_def]
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  rcases hi₀ with hx0 | hx1
  · simp [hx0]
  · simp [hx1]

/-- Hard-boundary reference trial function `u_{ref}(x) = ℓ(x) ψ(x)` on `(0, 1)^d` from
Section 4.3 (line 927). -/
def gpRefAnsatz (d : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  hardBoundaryAnsatz (unitCubeBubble d) 0 ψ

/-- Definitional unfolding of `gpRefAnsatz`. -/
theorem gpRefAnsatz_def (d : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    gpRefAnsatz d ψ = hardBoundaryAnsatz (unitCubeBubble d) 0 ψ := by rfl

@[simp, grind =]
theorem gpRefAnsatz_apply (d : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gpRefAnsatz d ψ x = unitCubeBubble d x * ψ x := by
  simp [gpRefAnsatz_def]

/-- Exact homogeneous Dirichlet boundary satisfaction: for every unconstrained neural network
`ψ : ℝ^d → ℝ`, `gpRefAnsatz d ψ` vanishes identically on `∂((0, 1)^d)`. -/
theorem gpRefAnsatz_eq_zero_on_frontier (d : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∀ x ∈ frontier (unitCube d : Set (EuclideanSpace ℝ (Fin d))), gpRefAnsatz d ψ x = 0 :=
  hardBoundaryAnsatz_eq_zero_on_of_eq_zero_on (fun _ hx ↦ unitCubeBubble_eq_zero_on_frontier d hx) ψ

end EigenvalueBenchmarks

end Papers.arxiv_2106_14348

end
