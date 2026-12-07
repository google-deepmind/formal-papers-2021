module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiawei Li and Zhongmin Qian, "The vortex dynamics in incompressible viscous turbulent flows",
arXiv:2101.00375 (v1), https://arxiv.org/abs/2101.00375. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Fluid Dynamical Tensors, Exact Divergence Identities, and Taylor Diffusion Curvature
Pointwise tensorial, vector-calculus, Bakry–Émery curvature, and spectral definitions and
identities for three-dimensional incompressible viscous flows from Section 2 of Jiawei Li and
Zhongmin Qian, *"The vortex dynamics in incompressible viscous turbulent flows"*
(`arXiv:2101.00375v2`).
## Main declarations
* `velGradMatrix`, `strainMatrix`, `vorticitySkewMatrix`, `matVec3`,
  `strainNormSq`, `vortexStretching`, `strainGradNormSq`, `vecFieldGradNormSq`,
  `scalarHessianNormSq`
* `trace_velGradMatrix_sq_eq_strainNormSq_sub`,
  `vecFieldGradNormSq_eq_strainNormSq_add_half_vorticity_sq`,
  `vecFieldGradNormSq_eq_vorticity_sq_add_trace`, `spatialDiv_crossProduct3D_vecCurl_eq`,
  `trace_velGradMatrix_cube_eq_trace_strain_cube_add`
* `trace_velGradMatrix_sq_eq_spatialDiv_convection`,
  `trace_velGradMatrix_cube_eq_spatialDiv_three_halves`,
  `trace_velGradMatrix_cube_eq_spatialDiv_betchov`,
  `harmonicCubicVel`, `harmonicCubicPress`, `isClassicalNavierStokes3D_harmonicCubic`,
  `harmonicCubic_refutes_literal_eq_tr3`
* `covDerivConvectionTrace`, `covDerivConvectionTrace_sub_spatialConvection_laplacian`,
  `strainGradNormSq_sub_half_vorticityGradNormSq_eq_spatialDiv`,
  `sum_strainMatrix_hessian_eq_spatialDiv`, `sum_strainMatrix_hessian_eq_spatialDiv_sub`
* `taylorGenerator`, `taylorAdjoint`, `taylorAdjoint_eq_laplacian_sub_spatialDiv`,
  `taylorCarreDuChamp`, `taylorCarreDuChamp_eq`, `taylorCarreDuChampIter`,
  `taylorAdjointCarreDuChampIter`, `taylorCarreDuChampIter_self_eq`,
  `taylorAdjointCarreDuChampIter_self_eq`
* `strainEigenvalues`, `strainEigenvalueDispersion`,
  `strainEigenvalueDispersion_eq_strainNormSq`, `trace_strainMatrix_pow_four_eq`,
  `hyperbolicStrainVel`, `hyperbolicStrainPress`, `isClassicalNavierStokes3D_hyperbolicStrain`,
  `hyperbolicStrain_refutes_dispersion_one_third`
## Source correspondence
* Section 2, lines 144–164, 187 — `velGradMatrix`, `strainMatrix`, `vorticitySkewMatrix`,
  `matVec3`, `strainNormSq`, `vortexStretching`, `strainGradNormSq`, `vecFieldGradNormSq`,
  `scalarHessianNormSq`.
* Section 2, Eq. (`tr2`) — `trace_velGradMatrix_sq_eq_spatialDiv_convection`.
* Section 2, Eq. (`tr3`) — `trace_velGradMatrix_cube_eq_spatialDiv_three_halves`,
  `trace_velGradMatrix_cube_eq_spatialDiv_betchov`, `harmonicCubic_refutes_literal_eq_tr3`.
* Section 2, Eq. (`tr2-sw`) — `trace_velGradMatrix_sq_eq_strainNormSq_sub`.
* Section 2, Eq. (`tr3-sw`) — `trace_velGradMatrix_cube_eq_trace_strain_cube_add`.
* Section 2, Eq. (`grad-tr sw1`), lines 191–197 — `covDerivConvectionTrace`,
  `covDerivConvectionTrace_sub_spatialConvection_laplacian`,
  `strainGradNormSq_sub_half_vorticityGradNormSq_eq_spatialDiv`.
* Section 2, lines 218–241, Eq. (`bochner1`), line 339 — `taylorGenerator`, `taylorAdjoint`,
  `taylorAdjoint_eq_laplacian_sub_spatialDiv`, `taylorCarreDuChamp`, `taylorCarreDuChamp_eq`,
  `taylorCarreDuChampIter`, `taylorAdjointCarreDuChampIter`, `taylorCarreDuChampIter_self_eq`,
  `taylorAdjointCarreDuChampIter_self_eq`.
* Section 2, line 285 — `sum_strainMatrix_hessian_eq_spatialDiv`,
  `sum_strainMatrix_hessian_eq_spatialDiv_sub`.
* Section 2, lines 295–319 — `strainEigenvalues`, `strainEigenvalueDispersion`,
  `strainEigenvalueDispersion_eq_strainNormSq`, `trace_strainMatrix_pow_four_eq`,
  `hyperbolicStrain_refutes_dispersion_one_third`.
## Formalization Notes
* Section 2, Eq. (`tr3`), line 171 writes
  $\mathrm{tr}\,A^3 = \nabla \cdot [u \cdot \nabla(u \cdot \nabla u) -
  \frac{1}{2}(\nabla \cdot (u \cdot \nabla u)) u]$.
  For a divergence-free $C^3$ vector field $u$ on $\mathbb{R}^3$,
  $\nabla \cdot (u \cdot \nabla(u \cdot \nabla u)) = \mathrm{tr}\,A^3 +
  \frac{3}{2} \langle u, \nabla(\mathrm{tr}\,A^2)\rangle$
  whereas $\nabla \cdot (((u \cdot \nabla u) \cdot \nabla) u) = \mathrm{tr}\,A^3 +
  \frac{1}{2} \langle u, \nabla(\mathrm{tr}\,A^2)\rangle$; hence the coefficient is $\frac{3}{2}$
  with outer advection $u \cdot \nabla(u \cdot \nabla u)$
  (`trace_velGradMatrix_cube_eq_spatialDiv_three_halves`) and $\frac{1}{2}$ in Betchov's ordering
  $((u \cdot \nabla u) \cdot \nabla) u$ (`trace_velGradMatrix_cube_eq_spatialDiv_betchov`). The
  smooth stationary harmonic-potential Navier–Stokes solution (`harmonicCubicVel`,
  `harmonicCubicPress`) witnesses the discrepancy at $(1, 0, 0)$ for every viscosity $\nu > 0$
  (`harmonicCubic_refutes_literal_eq_tr3`).
* Section 2, lines 303–306 define $P = \frac{1}{3}((a - b)^2 + (b - c)^2 + (c - a)^2)$ for the
  ordered eigenvalues $a \ge b \ge c$ of the trace-free strain matrix $S$ and write
  $P = \frac{1}{3}\,\mathrm{tr}\,S^2$. Since $a + b + c = 0$, expanding gives
  $(a - b)^2 + (b - c)^2 + (c - a)^2 = 3(a^2 + b^2 + c^2)$ and hence $P = \mathrm{tr}\,S^2$
  (`strainEigenvalueDispersion_eq_strainNormSq`), as witnessed on the stationary hyperbolic-strain
  Navier–Stokes solution (`hyperbolicStrain_refutes_dispersion_one_third`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2101_00375

open EuclideanSpace IncompressibleNavierStokes InnerProductSpace PaperLib.PDE Set TauCeti.PDE
open scoped ContDiff Gradient Laplacian Matrix RealInnerProductSpace Topology

/-! ### Private vector-calculus helpers -/
private lemma norm_sq_vec3_eq_sum (v : Vec3) : ‖v‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
private lemma grad_apply_eq_fderiv_single (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    ∇ f x i = fderiv ℝ f x (single i 1) := by
  have h : ∇ f x i = ⟪∇ f x, single i 1⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [h, inner_gradient_left]
private lemma spatialConvection_coord_sum (a b : Vec3 → Vec3) (x : Vec3) (i : Fin 3) :
    spatialConvection a b x i = ∑ j : Fin 3, a x j * fderiv ℝ (fun y ↦ b y i) x (single j 1) := by
  rw [spatialConvection_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single, mul_comm]
private lemma coord_diffAt {w : Vec3 → Vec3} {x : Vec3} (hw : DifferentiableAt ℝ w x)
    (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ w y i) x :=
  (proj i : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hw
private lemma hasFDerivAt_coord (i : Fin 3) (x : Vec3) :
    HasFDerivAt (fun y : Vec3 ↦ y i) (proj i : Vec3 →L[ℝ] ℝ) x :=
  (proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt
private lemma snd_fderiv_symm {φ : Vec3 → ℝ} {x : Vec3} (hφ : ContDiffAt ℝ 2 φ x)
    (i j : Fin 3) :
    fderiv ℝ (fun y ↦ fderiv ℝ φ y (single j 1)) x (single i 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (single i 1)) x (single j 1) := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hf' (differentiableAt_const _),
    fderiv_clm_apply hf' (differentiableAt_const _)]
  simpa using hφ.isSymmSndFDerivAt (by simp) (single i 1) (single j 1)
private lemma laplacian_eq_sum_fderiv_single {φ : Vec3 → ℝ} {x : Vec3}
    (hφ : ContDiffAt ℝ 2 φ x) :
    Δ φ x = ∑ j : Fin 3, fderiv ℝ (fun z ↦ fderiv ℝ φ z (single j 1)) x (single j 1) := by
  let b := basisFun (Fin 3) ℝ
  have hb : ∀ j : Fin 3, b j = single j (1 : ℝ) := fun j ↦ by simp [b]
  simpa [hb] using TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
private lemma spatialDiv_sub {a b : Vec3 → Vec3} {x : Vec3}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    spatialDiv (fun y ↦ a y - b y) x = spatialDiv a x - spatialDiv b x := by
  rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply]; rw [fderiv_fun_sub (coord_diffAt ha i) (coord_diffAt hb i)]; rfl
private lemma spatialDiv_const_smul (c : ℝ) (a : Vec3 → Vec3) (x : Vec3) :
    spatialDiv (fun y ↦ c • a y) x = c * spatialDiv a x := by
  rw [spatialDiv_apply, spatialDiv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y ↦ (c • a y) i) = c • fun y ↦ a y i from rfl, fderiv_const_smul_field]; rfl
private lemma spatialDiv_smul {f : Vec3 → ℝ} {u : Vec3 → Vec3} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) :
    spatialDiv (fun y ↦ f y • u y) x = ⟪u x, ∇ f x⟫_ℝ + f x * spatialDiv u x := by
  rw [spatialDiv_apply, spatialDiv_apply, PiLp.inner_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
    grad_apply_eq_fderiv_single]
  have hhd : HasFDerivAt (fun y ↦ f y * u y i)
      (f x • fderiv ℝ (fun y ↦ u y i) x + u x i • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul (coord_diffAt hu i).hasFDerivAt
  rw [hhd.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]; ring
private lemma contDiff_spatialConvection {m n : WithTop ℕ∞} {a b : Vec3 → Vec3}
    (ha : ContDiff ℝ m a) (hb : ContDiff ℝ n b) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (spatialConvection a b) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦
    ha.inner ℝ (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hb).gradient_right hmn))
private lemma contDiff_spatialDiv {m n : WithTop ℕ∞} {u : Vec3 → Vec3}
    (hu : ContDiff ℝ n u) (hmn : m + 1 ≤ n) : ContDiff ℝ m (spatialDiv u) := by
  rw [show spatialDiv u = fun x ↦ ∑ i : Fin 3, fderiv ℝ (fun y ↦ u y i) x (single i 1) from
    funext fun x ↦ spatialDiv_apply u x]
  exact ContDiff.sum fun i _ ↦
    ((((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right hmn).clm_apply contDiff_const)
private lemma fderiv_sum_mul_single {ι : Type*} (s : Finset ι) (f g : ι → Vec3 → ℝ) (x : Vec3)
    (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) x) (hg : ∀ j ∈ s, DifferentiableAt ℝ (g j) x)
    (k : Fin 3) :
    fderiv ℝ (fun y ↦ ∑ j ∈ s, f j y * g j y) x (single k 1) =
      ∑ j ∈ s, (fderiv ℝ (f j) x (single k 1) * g j x + f j x * fderiv ℝ (g j) x (single k 1)) := by
  have hhd : HasFDerivAt (fun y ↦ ∑ j ∈ s, f j y * g j y)
      (∑ j ∈ s, (f j x • fderiv ℝ (g j) x + g j x • fderiv ℝ (f j) x)) x :=
    HasFDerivAt.fun_sum fun j hj ↦ (hf j hj).hasFDerivAt.mul (hg j hj).hasFDerivAt
  rw [hhd.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
private lemma laplacian_vec_coord {F : Vec3 → Vec3} {x : Vec3} (hF : ContDiff ℝ 2 F) (i : Fin 3) :
    Δ F x i = Δ (fun y ↦ F y i) x :=
  ((hF.contDiffAt (x := x)).laplacian_CLM_comp_left (l := (proj i : Vec3 →L[ℝ] ℝ))).symm

/-! ### 1. Fluid dynamical tensors -/

section FluidTensors
/-- Spatial velocity-gradient matrix $A^i_j(x) = \partial_{x_j} u^i(x)$ of a vector field
$u : \mathbb{R}^3 \to \mathbb{R}^3$ at $x \in \mathbb{R}^3$. -/
def velGradMatrix (u : Vec3 → Vec3) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ u y i) x (single j 1)
lemma velGradMatrix_def (u : Vec3 → Vec3) (x : Vec3) :
    velGradMatrix u x = Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ u y i) x (single j 1) := rfl
@[simp, grind =] lemma velGradMatrix_apply (u : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    velGradMatrix u x i j = fderiv ℝ (fun y ↦ u y i) x (single j 1) := rfl
/-- The trace of the velocity-gradient matrix $\mathrm{tr}\,A(x)$ equals the spatial divergence
$\nabla \cdot u(x)$. -/
theorem velGradMatrix_trace_eq_spatialDiv (u : Vec3 → Vec3) (x : Vec3) :
    (velGradMatrix u x).trace = spatialDiv u x := by
  rw [Matrix.trace, spatialDiv_apply]; rfl
/-- Symmetric rate-of-strain matrix $S^i_j(x) = \frac{1}{2}(A^i_j(x) + A^j_i(x))$ of a vector
field $u : \mathbb{R}^3 \to \mathbb{R}^3$ at $x \in \mathbb{R}^3$. -/
def strainMatrix (u : Vec3 → Vec3) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (1 / 2 : ℝ) * (velGradMatrix u x i j + velGradMatrix u x j i)
lemma strainMatrix_def (u : Vec3 → Vec3) (x : Vec3) :
    strainMatrix u x =
      Matrix.of fun i j ↦ (1 / 2 : ℝ) * (velGradMatrix u x i j + velGradMatrix u x j i) := rfl
@[simp, grind =] lemma strainMatrix_apply (u : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    strainMatrix u x i j = (1 / 2 : ℝ) * (velGradMatrix u x i j + velGradMatrix u x j i) := rfl
private lemma strainMatrix_comm (u : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    strainMatrix u x i j = strainMatrix u x j i := by simp only [strainMatrix_apply]; ring
/-- The rate-of-strain matrix $S(x)$ is symmetric ($S^{\mathsf{T}} = S$). -/
theorem strainMatrix_symm (u : Vec3 → Vec3) (x : Vec3) : (strainMatrix u x).IsSymm := by
  ext i j; exact strainMatrix_comm u x j i
/-- Over $\mathbb{R}$, the rate-of-strain matrix $S(x)$ is Hermitian. -/
theorem isHermitian_strainMatrix (u : Vec3 → Vec3) (x : Vec3) : (strainMatrix u x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (strainMatrix_symm u x)
/-- The trace of the rate-of-strain matrix $\mathrm{tr}\,S(x)$ equals the spatial divergence
$\nabla \cdot u(x)$. -/
theorem strainMatrix_trace_eq_spatialDiv (u : Vec3 → Vec3) (x : Vec3) :
    (strainMatrix u x).trace = spatialDiv u x := by
  rw [Matrix.trace, spatialDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, strainMatrix_apply, velGradMatrix_apply]; ring
/-- Skew-symmetric vorticity part $\Omega^i_j(x) = \frac{1}{2}(A^i_j(x) - A^j_i(x))$ of the
velocity-gradient matrix. -/
def vorticitySkewMatrix (u : Vec3 → Vec3) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (1 / 2 : ℝ) * (velGradMatrix u x i j - velGradMatrix u x j i)
lemma vorticitySkewMatrix_def (u : Vec3 → Vec3) (x : Vec3) :
    vorticitySkewMatrix u x =
      Matrix.of fun i j ↦ (1 / 2 : ℝ) * (velGradMatrix u x i j - velGradMatrix u x j i) := rfl
@[simp, grind =] lemma vorticitySkewMatrix_apply (u : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    vorticitySkewMatrix u x i j =
      (1 / 2 : ℝ) * (velGradMatrix u x i j - velGradMatrix u x j i) := rfl
/-- Action of a $3 \times 3$ real matrix $M$ on $v \in \mathbb{R}^3$ (`Vec3`). -/
def matVec3 (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3) : Vec3 :=
  WithLp.toLp 2 (M *ᵥ WithLp.ofLp v)
lemma matVec3_def (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3) :
    matVec3 M v = WithLp.toLp 2 (M *ᵥ WithLp.ofLp v) := rfl
@[simp, grind =] lemma matVec3_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3) (i : Fin 3) :
    matVec3 M v i = ∑ j : Fin 3, M i j * v j := by simp [matVec3, Matrix.mulVec, dotProduct]
@[simp, grind =] lemma matVec3_zero_left (v : Vec3) : matVec3 0 v = 0 := by ext i; simp
@[simp, grind =] lemma matVec3_zero_right (M : Matrix (Fin 3) (Fin 3) ℝ) : matVec3 M 0 = 0 := by
  ext i; simp
@[simp, grind =] lemma matVec3_add_left (M N : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3) :
    matVec3 (M + N) v = matVec3 M v + matVec3 N v := by
  ext i; simp [add_mul, Finset.sum_add_distrib]
@[simp, grind =] lemma matVec3_add_right (M : Matrix (Fin 3) (Fin 3) ℝ) (v w : Vec3) :
    matVec3 M (v + w) = matVec3 M v + matVec3 M w := by
  ext i; simp [mul_add, Finset.sum_add_distrib]
@[simp, grind =] lemma matVec3_smul_left (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3) :
    matVec3 (c • M) v = c • matVec3 M v := by ext i; simp [mul_assoc, Finset.mul_sum]
@[simp, grind =] lemma matVec3_smul_right (M : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (v : Vec3) :
    matVec3 M (c • v) = c • matVec3 M v := by ext i; simp [mul_left_comm, Finset.mul_sum]
/-- Canonical decomposition $A(x) = S(x) + \Omega(x)$ of the velocity gradient into its symmetric
rate-of-strain part and skew-symmetric vorticity part. -/
theorem velGradMatrix_eq_strainMatrix_add_vorticitySkewMatrix (u : Vec3 → Vec3) (x : Vec3) :
    velGradMatrix u x = strainMatrix u x + vorticitySkewMatrix u x := by
  ext i j; simp only [Matrix.add_apply, strainMatrix_apply, vorticitySkewMatrix_apply]; ring
/-- The skew-symmetric part $\Omega(x)$ acts on $v \in \mathbb{R}^3$ as half the cross product
$\frac{1}{2} (\omega(x) \times v)$, where $\omega = \nabla \times u$. -/
theorem matVec3_vorticitySkewMatrix (u : Vec3 → Vec3) (x v : Vec3) :
    matVec3 (vorticitySkewMatrix u x) v = (1 / 2 : ℝ) • crossProduct3D (vecCurl u x) v := by
  ext i; rw [matVec3_apply, Fin.sum_univ_three]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul,
      vorticitySkewMatrix_apply, velGradMatrix_apply, crossProduct3D_apply_zero,
      crossProduct3D_apply_one, crossProduct3D_apply_two, vecCurl_apply, curlIndexPair_zero,
      curlIndexPair_one, curlIndexPair_two] <;> ring
/-- Because $\omega \times \omega = 0$, the full velocity gradient $A(x)$ and its symmetric part
$S(x)$ agree on the vorticity vector $\omega(x) = (\nabla \times u)(x)$. -/
theorem matVec3_velGradMatrix_vecCurl (u : Vec3 → Vec3) (x : Vec3) :
    matVec3 (velGradMatrix u x) (vecCurl u x) = matVec3 (strainMatrix u x) (vecCurl u x) := by
  rw [velGradMatrix_eq_strainMatrix_add_vorticitySkewMatrix, matVec3_add_left,
    matVec3_vorticitySkewMatrix, crossProduct3D_self, smul_zero, add_zero]
/-- Squared Frobenius norm $|S(x)|^2 = \sum_{i,j} S^i_j(x)^2$ of the rate-of-strain tensor. -/
def strainNormSq (u : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (strainMatrix u x i j) ^ 2
lemma strainNormSq_def (u : Vec3 → Vec3) (x : Vec3) :
    strainNormSq u x = ∑ i : Fin 3, ∑ j : Fin 3, (strainMatrix u x i j) ^ 2 := rfl
@[simp, grind =] lemma strainNormSq_apply (u : Vec3 → Vec3) (x : Vec3) :
    strainNormSq u x = ∑ i : Fin 3, ∑ j : Fin 3, (strainMatrix u x i j) ^ 2 := rfl
/-- Nonnegativity $|S(x)|^2 \ge 0$ of the squared Frobenius norm of the strain tensor. -/
theorem strainNormSq_nonneg (u : Vec3 → Vec3) (x : Vec3) : 0 ≤ strainNormSq u x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Because $S(x)$ is symmetric, $|S(x)|^2 = \sum_{i,j} S^i_j(x)^2$ equals $\mathrm{tr}(S(x)^2)$. -/
theorem strainNormSq_eq_trace_sq (u : Vec3 → Vec3) (x : Vec3) :
    strainNormSq u x = (strainMatrix u x ^ 2).trace := by
  rw [strainNormSq_def, sq, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [strainMatrix_comm u x j i, sq]
/-- Vortex-stretching scalar $\omega(x) \cdot S(x)\omega(x)$ at $x \in \mathbb{R}^3$. -/
def vortexStretching (u : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ⟪vecCurl u x, matVec3 (strainMatrix u x) (vecCurl u x)⟫_ℝ
lemma vortexStretching_def (u : Vec3 → Vec3) (x : Vec3) :
    vortexStretching u x = ⟪vecCurl u x, matVec3 (strainMatrix u x) (vecCurl u x)⟫_ℝ := rfl
@[simp, grind =] lemma vortexStretching_apply (u : Vec3 → Vec3) (x : Vec3) :
    vortexStretching u x = ⟪vecCurl u x, matVec3 (strainMatrix u x) (vecCurl u x)⟫_ℝ := rfl
/-- Coordinate quadratic-form expansion
$\omega(x) \cdot S(x)\omega(x) = \sum_{i,j} \omega^i(x) S^i_j(x) \omega^j(x)$. -/
theorem vortexStretching_eq_sum (u : Vec3 → Vec3) (x : Vec3) :
    vortexStretching u x =
      ∑ i : Fin 3, ∑ j : Fin 3, vecCurl u x i * strainMatrix u x i j * vecCurl u x j := by
  rw [vortexStretching_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, matVec3_apply, mul_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
/-- Cauchy–Schwarz and Hilbert–Schmidt bound $|\omega(x) \cdot S(x)\omega(x)| \le
|S(x)| \|\omega(x)\|^2$. -/
theorem abs_vortexStretching_le (u : Vec3 → Vec3) (x : Vec3) :
    |vortexStretching u x| ≤ Real.sqrt (strainNormSq u x) * ‖vecCurl u x‖ ^ 2 := by
  let w := vecCurl u x; let S := strainMatrix u x
  have hnorm_Sw : ‖matVec3 S w‖ ^ 2 ≤ strainNormSq u x * ‖w‖ ^ 2 := by
    rw [norm_sq_vec3_eq_sum, strainNormSq_def, norm_sq_vec3_eq_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [matVec3_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ S i j) (fun j ↦ w j)
  have hle_sqrt : ‖matVec3 S w‖ ≤ Real.sqrt (strainNormSq u x) * ‖w‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
      (norm_nonneg _))]
    exact Real.sqrt_le_sqrt
      (by rw [mul_pow, Real.sq_sqrt (strainNormSq_nonneg u x)]; exact hnorm_Sw)
  calc |vortexStretching u x| = |⟪w, matVec3 S w⟫_ℝ| := rfl
    _ ≤ ‖w‖ * ‖matVec3 S w‖ := abs_real_inner_le_norm w (matVec3 S w)
    _ ≤ ‖w‖ * (Real.sqrt (strainNormSq u x) * ‖w‖) :=
        mul_le_mul_of_nonneg_left hle_sqrt (norm_nonneg _)
    _ = Real.sqrt (strainNormSq u x) * ‖w‖ ^ 2 := by ring
/-- Squared Frobenius norm $|\nabla S(x)|^2 = \sum_{k,i,j} (\partial_{x_k} S^i_j(x))^2$ of the
spatial gradient of the rate-of-strain tensor. -/
def strainGradNormSq (u : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
    (fderiv ℝ (fun y ↦ strainMatrix u y i j) x (single k 1)) ^ 2
lemma strainGradNormSq_def (u : Vec3 → Vec3) (x : Vec3) :
    strainGradNormSq u x = ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
      (fderiv ℝ (fun y ↦ strainMatrix u y i j) x (single k 1)) ^ 2 := rfl
@[simp, grind =] lemma strainGradNormSq_apply (u : Vec3 → Vec3) (x : Vec3) :
    strainGradNormSq u x = ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
      (fderiv ℝ (fun y ↦ strainMatrix u y i j) x (single k 1)) ^ 2 := rfl
/-- Squared Frobenius norm $|\nabla w(x)|^2 = \sum_{k,i} (\partial_{x_k} w^i(x))^2$ of the spatial
gradient of a vector field $w : \mathbb{R}^3 \to \mathbb{R}^3$. -/
def vecFieldGradNormSq (w : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ k : Fin 3, ∑ i : Fin 3, (fderiv ℝ (fun y ↦ w y i) x (single k 1)) ^ 2
lemma vecFieldGradNormSq_def (w : Vec3 → Vec3) (x : Vec3) :
    vecFieldGradNormSq w x =
      ∑ k : Fin 3, ∑ i : Fin 3, (fderiv ℝ (fun y ↦ w y i) x (single k 1)) ^ 2 := rfl
@[simp, grind =] lemma vecFieldGradNormSq_apply (w : Vec3 → Vec3) (x : Vec3) :
    vecFieldGradNormSq w x =
      ∑ k : Fin 3, ∑ i : Fin 3, (fderiv ℝ (fun y ↦ w y i) x (single k 1)) ^ 2 := rfl
/-- Squared Hilbert–Schmidt norm
$|\nabla^2 f(x)|^2 = \sum_{i,j} (\partial_{x_i} \partial_{x_j} f(x))^2$ of the spatial Hessian of a
scalar function $f : \mathbb{R}^3 \to \mathbb{R}$. -/
def scalarHessianNormSq (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (fderiv ℝ (fun y ↦ fderiv ℝ f y (single j 1)) x (single i 1)) ^ 2
lemma scalarHessianNormSq_def (f : Vec3 → ℝ) (x : Vec3) :
    scalarHessianNormSq f x = ∑ i : Fin 3, ∑ j : Fin 3,
      (fderiv ℝ (fun y ↦ fderiv ℝ f y (single j 1)) x (single i 1)) ^ 2 := rfl
@[simp, grind =] lemma scalarHessianNormSq_apply (f : Vec3 → ℝ) (x : Vec3) :
    scalarHessianNormSq f x = ∑ i : Fin 3, ∑ j : Fin 3,
      (fderiv ℝ (fun y ↦ fderiv ℝ f y (single j 1)) x (single i 1)) ^ 2 := rfl

end FluidTensors

/-! ### 2. Algebraic & vector-calculus identities -/

section AlgebraicAndVectorCalculus
private lemma spatialDiv_spatialConvection_general {a b : Vec3 → Vec3} {x : Vec3}
    (ha : DifferentiableAt ℝ a x) (hb : ContDiff ℝ 2 b) :
    spatialDiv (spatialConvection a b) x =
      (velGradMatrix a x * velGradMatrix b x).trace + ⟪a x, ∇ (spatialDiv b) x⟫_ℝ := by
  have hb_c : ∀ k : Fin 3, ContDiff ℝ 2 (fun y ↦ b y k) :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hb
  have hb_D : ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ b z i) y (single j 1)) x := fun i j ↦
    (((hb_c i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero x
  have hconv_d : ∀ i : Fin 3, fderiv ℝ (fun y ↦ spatialConvection a b y i) x (single i 1) =
      ∑ j : Fin 3, (fderiv ℝ (fun y ↦ a y j) x (single i 1) *
          fderiv ℝ (fun z ↦ b z i) x (single j 1) +
        a x j * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ b z i) y (single j 1)) x (single i 1)) := by
    intro i
    rw [show (fun y ↦ spatialConvection a b y i) =
        fun y ↦ ∑ j : Fin 3, a y j * fderiv ℝ (fun z ↦ b z i) y (single j 1) from
      funext fun y ↦ spatialConvection_coord_sum a b y i]
    exact fderiv_sum_mul_single Finset.univ _ _ x (fun j _ ↦ coord_diffAt ha j)
      (fun j _ ↦ hb_D i j) i
  have hdiv_d : ∀ j : Fin 3, ∇ (spatialDiv b) x j =
      ∑ i : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ b z i) y (single i 1)) x (single j 1) := by
    intro j
    rw [grad_apply_eq_fderiv_single, show spatialDiv b =
        fun y ↦ ∑ i : Fin 3, fderiv ℝ (fun z ↦ b z i) y (single i 1) from
      funext fun y ↦ spatialDiv_apply b y, fderiv_fun_sum fun i _ ↦ hb_D i i]
    simp only [FunLike.coe_sum, Finset.sum_apply]
  have hsymm : ∀ k i j : Fin 3,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ b z k) y (single j 1)) x (single i 1) =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ b z k) y (single i 1)) x (single j 1) :=
    fun k i j ↦ snd_fderiv_symm (hb_c k).contDiffAt i j
  rw [spatialDiv_apply, Matrix.trace, PiLp.inner_apply]
  simp_rw [hconv_d, Matrix.diag_apply, Matrix.mul_apply, velGradMatrix_apply,
    RCLike.inner_apply, conj_trivial, hdiv_d]
  simp only [Fin.sum_univ_three]
  rw [hsymm 0 0 1, hsymm 0 0 2, hsymm 1 1 0, hsymm 1 1 2, hsymm 2 2 0, hsymm 2 2 1]; ring
private lemma trace_sq_matrix_decomp (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (M ^ 2).trace = (∑ i : Fin 3, ∑ j : Fin 3, ((1 / 2 : ℝ) * (M i j + M j i)) ^ 2) -
      (1 / 2 : ℝ) * ((M 2 1 - M 1 2) ^ 2 + (M 0 2 - M 2 0) ^ 2 + (M 1 0 - M 0 1) ^ 2) := by
  rw [sq, Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
private lemma frob_sq_matrix_decomp (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ k : Fin 3, ∑ i : Fin 3, (M i k) ^ 2) =
      (∑ i : Fin 3, ∑ j : Fin 3, ((1 / 2 : ℝ) * (M i j + M j i)) ^ 2) +
        (1 / 2 : ℝ) * ((M 2 1 - M 1 2) ^ 2 + (M 0 2 - M 2 0) ^ 2 + (M 1 0 - M 0 1) ^ 2) := by
  simp only [Fin.sum_univ_three]; ring
private lemma trace_cube_matrix_decomp (M : Matrix (Fin 3) (Fin 3) ℝ) (htr : M.trace = 0) :
    (M ^ 3).trace = ((Matrix.of fun i j ↦ (1 / 2 : ℝ) * (M i j + M j i)) ^ 3).trace +
      (3 / 4 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        (M (curlIndexPair i).2 (curlIndexPair i).1 - M (curlIndexPair i).1 (curlIndexPair i).2) *
          ((1 / 2 : ℝ) * (M i j + M j i)) *
          (M (curlIndexPair j).2 (curlIndexPair j).1 -
            M (curlIndexPair j).1 (curlIndexPair j).2) := by
  have h0 : M 0 0 + M 1 1 + M 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three, add_assoc] using htr
  rw [pow_three, pow_three, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue,
    curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two]
  rw [show M 2 2 = -(M 0 0 + M 1 1) by linarith]; ring
/-- **Strain–vorticity decomposition of $\mathrm{tr}\,A^2$.** At any $x \in \mathbb{R}^3$,
$\mathrm{tr}(A(x)^2) = |S(x)|^2 - \frac{1}{2}\|\omega(x)\|^2$. -/
theorem trace_velGradMatrix_sq_eq_strainNormSq_sub (u : Vec3 → Vec3) (x : Vec3) :
    (velGradMatrix u x ^ 2).trace = strainNormSq u x - (1 / 2 : ℝ) * ‖vecCurl u x‖ ^ 2 := by
  rw [trace_sq_matrix_decomp (velGradMatrix u x), strainNormSq_def, norm_sq_vec3_eq_sum]
  rw [show ∑ i : Fin 3, vecCurl u x i ^ 2 = (velGradMatrix u x 2 1 - velGradMatrix u x 1 2) ^ 2 +
      (velGradMatrix u x 0 2 - velGradMatrix u x 2 0) ^ 2 +
      (velGradMatrix u x 1 0 - velGradMatrix u x 0 1) ^ 2 by
    simp [Fin.sum_univ_three, add_assoc]]; rfl
/-- **Strain–vorticity decomposition of $|\nabla u|^2$.** At any $x \in \mathbb{R}^3$,
$|\nabla u(x)|^2 = |S(x)|^2 + \frac{1}{2}\|\omega(x)\|^2$. -/
theorem vecFieldGradNormSq_eq_strainNormSq_add_half_vorticity_sq (u : Vec3 → Vec3) (x : Vec3) :
    vecFieldGradNormSq u x = strainNormSq u x + (1 / 2 : ℝ) * ‖vecCurl u x‖ ^ 2 := by
  rw [show vecFieldGradNormSq u x = ∑ k : Fin 3, ∑ i : Fin 3, (velGradMatrix u x i k) ^ 2 from rfl,
    frob_sq_matrix_decomp (velGradMatrix u x), strainNormSq_def, norm_sq_vec3_eq_sum,
    show ∑ i : Fin 3, vecCurl u x i ^ 2 = (velGradMatrix u x 2 1 - velGradMatrix u x 1 2) ^ 2 +
      (velGradMatrix u x 0 2 - velGradMatrix u x 2 0) ^ 2 +
      (velGradMatrix u x 1 0 - velGradMatrix u x 0 1) ^ 2 by
    simp [Fin.sum_univ_three, add_assoc]]; rfl
/-- **Trace–vorticity decomposition of $|\nabla u|^2$.** At any $x \in \mathbb{R}^3$,
$|\nabla u(x)|^2 = \|\omega(x)\|^2 + \mathrm{tr}(A(x)^2)$. -/
theorem vecFieldGradNormSq_eq_vorticity_sq_add_trace (u : Vec3 → Vec3) (x : Vec3) :
    vecFieldGradNormSq u x = ‖vecCurl u x‖ ^ 2 + (velGradMatrix u x ^ 2).trace := by
  rw [vecFieldGradNormSq_eq_strainNormSq_add_half_vorticity_sq,
    trace_velGradMatrix_sq_eq_strainNormSq_sub]; ring
/-- **Strain–vorticity decomposition of $\mathrm{tr}\,A^3$.** For any
$u : \mathbb{R}^3 \to \mathbb{R}^3$ with $\nabla \cdot u(x) = 0$,
$\mathrm{tr}(A(x)^3) = \mathrm{tr}(S(x)^3) + \frac{3}{4}\,\omega(x) \cdot S(x)\omega(x)$. -/
theorem trace_velGradMatrix_cube_eq_trace_strain_cube_add {u : Vec3 → Vec3} {x : Vec3}
    (hdiv : spatialDiv u x = 0) :
    (velGradMatrix u x ^ 3).trace =
      (strainMatrix u x ^ 3).trace + (3 / 4 : ℝ) * vortexStretching u x := by
  rw [trace_cube_matrix_decomp (velGradMatrix u x)
    ((velGradMatrix_trace_eq_spatialDiv u x).trans hdiv), ← strainMatrix_def,
    vortexStretching_eq_sum]; rfl
/-- **Exact divergence representation of $\mathrm{tr}\,A^2$.** For a $C^2$ divergence-free vector
field $u : \mathbb{R}^3 \to \mathbb{R}^3$,
$\mathrm{tr}(A(x)^2) = \nabla \cdot ((u \cdot \nabla) u)(x)$. -/
theorem trace_velGradMatrix_sq_eq_spatialDiv_convection {u : Vec3 → Vec3}
    (hu : ContDiff ℝ 2 u) (hdiv : ∀ y, spatialDiv u y = 0) (x : Vec3) :
    (velGradMatrix u x ^ 2).trace = spatialDiv (spatialConvection u u) x := by
  rw [spatialDiv_spatialConvection_general (hu.differentiable (by norm_num) x) hu, sq,
    show spatialDiv u = fun _ ↦ 0 from funext hdiv,
    show ∇ (fun _ : Vec3 ↦ (0 : ℝ)) x = 0 by simp [gradient], inner_zero_right, add_zero]
/-- **Divergence of the Lamb cross product $u \times \omega$.** For a $C^2$ divergence-free vector
field $u : \mathbb{R}^3 \to \mathbb{R}^3$,
$\nabla \cdot (u \times (\nabla \times u))(x) =
\|\omega(x)\|^2 + \langle u(x), \Delta u(x)\rangle$. -/
theorem spatialDiv_crossProduct3D_vecCurl_eq {u : Vec3 → Vec3} (hu : ContDiff ℝ 2 u)
    (hdiv : ∀ y, spatialDiv u y = 0) (x : Vec3) :
    spatialDiv (fun y ↦ crossProduct3D (u y) (vecCurl u y)) x =
      ‖vecCurl u x‖ ^ 2 + ⟪u x, Δ u x⟫_ℝ := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hcross_eq : (fun y ↦ crossProduct3D (u y) (vecCurl u y)) =
      fun y ↦ (1 / 2 : ℝ) • ∇ (fun z ↦ ‖u z‖ ^ 2) y - spatialConvection u u y := by
    ext y i
    have hlamb := congr_arg (fun v : Vec3 ↦ v i)
      (spatialConvection_self_eq_half_gradient_norm_sq_sub_cross hu1 y)
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hlamb ⊢; linarith
  have hdiv_grad_norm : spatialDiv (∇ (fun z ↦ ‖u z‖ ^ 2)) x = Δ (fun z ↦ ‖u z‖ ^ 2) x := by
    rw [spatialDiv_apply, laplacian_eq_sum_fderiv_single (hu.norm_sq ℝ).contDiffAt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun y ↦ ∇ (fun z ↦ ‖u z‖ ^ 2) y i) =
      fun y ↦ fderiv ℝ (fun z ↦ ‖u z‖ ^ 2) y (single i 1) from
      funext fun y ↦ grad_apply_eq_fderiv_single _ y i]
  let b := basisFun (Fin 3) ℝ
  have hlap_norm : Δ (fun z ↦ ‖u z‖ ^ 2) x = 2 * vecFieldGradNormSq u x + 2 * ⟪u x, Δ u x⟫_ℝ := by
    rw [(hu.contDiffAt (x := x)).laplacian_norm_sq b]
    congr 1; congr 1; rw [vecFieldGradNormSq_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show b k = single k (1 : ℝ) by simp [b], norm_sq_vec3_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun y ↦ u y i) = (proj i : Vec3 →L[ℝ] ℝ) ∘ u from rfl,
      fderiv_comp x (proj i : Vec3 →L[ℝ] ℝ).differentiableAt (hu.differentiable (by norm_num) x),
      (proj i : Vec3 →L[ℝ] ℝ).fderiv]; rfl
  have hd_half : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) • ∇ (fun z ↦ ‖u z‖ ^ 2) y) x :=
    (((hu.norm_sq ℝ).gradient_right (by norm_num)).differentiable one_ne_zero x).const_smul
      (1 / 2 : ℝ)
  rw [hcross_eq, spatialDiv_sub hd_half
      ((contDiff_spatialConvection hu1 hu (by norm_num)).differentiable one_ne_zero x),
    spatialDiv_const_smul, hdiv_grad_norm, hlap_norm,
    ← trace_velGradMatrix_sq_eq_spatialDiv_convection hu hdiv x,
    vecFieldGradNormSq_eq_vorticity_sq_add_trace]; ring
private lemma trace_velGrad_mul_convection_eq {u : Vec3 → Vec3}
    (hu : ContDiff ℝ 2 u) (hdiv : ∀ y, spatialDiv u y = 0) (x : Vec3) :
    (velGradMatrix u x * velGradMatrix (spatialConvection u u) x).trace =
      (velGradMatrix u x ^ 3).trace +
        (1 / 2 : ℝ) * ⟪u x, ∇ (spatialDiv (spatialConvection u u)) x⟫_ℝ := by
  have hcoord : ∀ m : Fin 3, ContDiff ℝ 2 (fun y ↦ u y m) :=
    fun m ↦ (proj m : Vec3 →L[ℝ] ℝ).contDiff.comp hu
  have hD : ∀ m j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z m) y (single j 1)) x := fun m j ↦
    (((hcoord m).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero x
  have hvg_conv : ∀ i j : Fin 3, velGradMatrix (spatialConvection u u) x i j =
      (velGradMatrix u x ^ 2) i j + ∑ k : Fin 3, u x k *
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z i) y (single j 1)) x (single k 1) := fun i j ↦ by
    rw [velGradMatrix_apply, show (fun y ↦ spatialConvection u u y i) =
        fun y ↦ ∑ k : Fin 3, u y k * fderiv ℝ (fun z ↦ u z i) y (single k 1) from
      funext fun y ↦ spatialConvection_coord_sum u u y i,
      fderiv_sum_mul_single Finset.univ _ _ x
        (fun k _ ↦ (hcoord k).differentiable (by norm_num) x) (fun k _ ↦ hD i k) j,
      sq, Matrix.mul_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [velGradMatrix_apply, velGradMatrix_apply, snd_fderiv_symm (hcoord i).contDiffAt k j]; ring
  have hdiv_conv : spatialDiv (spatialConvection u u) = fun y ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      fderiv ℝ (fun z ↦ u z i) y (single j 1) * fderiv ℝ (fun z ↦ u z j) y (single i 1) := by
    ext y; rw [← trace_velGradMatrix_sq_eq_spatialDiv_convection hu hdiv y, sq, Matrix.trace]; rfl
  have hgrad_k : ∀ k : Fin 3, ∇ (spatialDiv (spatialConvection u u)) x k =
      2 * ∑ i : Fin 3, ∑ j : Fin 3, velGradMatrix u x j i *
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z i) y (single j 1)) x (single k 1) := fun k ↦ by
    have hhd : HasFDerivAt (fun y ↦ ∑ i : Fin 3, ∑ j : Fin 3,
          fderiv ℝ (fun z ↦ u z i) y (single j 1) * fderiv ℝ (fun z ↦ u z j) y (single i 1))
        (∑ i : Fin 3, ∑ j : Fin 3,
          (fderiv ℝ (fun z ↦ u z i) x (single j 1) •
              fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z j) y (single i 1)) x +
            fderiv ℝ (fun z ↦ u z j) x (single i 1) •
              fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z i) y (single j 1)) x)) x :=
      HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
        (hD i j).hasFDerivAt.mul (hD j i).hasFDerivAt
    rw [grad_apply_eq_fderiv_single, hdiv_conv, hhd.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, two_mul, velGradMatrix_apply]
    congr 1; rw [Finset.sum_comm]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, hvg_conv, mul_add, Finset.sum_add_distrib]
  have hfirst : (∑ i : Fin 3, ∑ j : Fin 3, velGradMatrix u x i j * (velGradMatrix u x ^ 2) j i) =
      (velGradMatrix u x ^ 3).trace := by
    rw [pow_three, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.diag_apply, Matrix.mul_apply, sq]
  rw [hfirst, Finset.sum_comm (s := Finset.univ) (t := Finset.univ), PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, hgrad_k, Fin.sum_univ_three]; ring
/-- **Repaired divergence identity for $\mathrm{tr}\,A^3$ (outer-$u$ advection form).** For a $C^3$
divergence-free vector field $u : \mathbb{R}^3 \to \mathbb{R}^3$,
$\mathrm{tr}(A(x)^3) = \nabla \cdot [u \cdot \nabla(u \cdot \nabla u) -
\frac{3}{2}(\nabla \cdot (u \cdot \nabla u)) u](x)$. -/
theorem trace_velGradMatrix_cube_eq_spatialDiv_three_halves {u : Vec3 → Vec3}
    (hu : ContDiff ℝ 3 u) (hdiv : ∀ y, spatialDiv u y = 0) (x : Vec3) :
    (velGradMatrix u x ^ 3).trace =
      spatialDiv (fun y ↦ spatialConvection u (spatialConvection u u) y -
        (3 / 2 : ℝ) • (spatialDiv (spatialConvection u u) y • u y)) x := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hdu : DifferentiableAt ℝ u x := hu.differentiable (by norm_num) x
  have hconv_cd2 : ContDiff ℝ 2 (spatialConvection u u) :=
    contDiff_spatialConvection hu2 hu (by norm_num)
  have hd_div_conv : DifferentiableAt ℝ (spatialDiv (spatialConvection u u)) x :=
    (contDiff_spatialDiv hconv_cd2 (by norm_num)).differentiable one_ne_zero x
  have hd_smul : DifferentiableAt ℝ
      (fun y ↦ (3 / 2 : ℝ) • (spatialDiv (spatialConvection u u) y • u y)) x :=
    (hd_div_conv.smul hdu).const_smul (3 / 2 : ℝ)
  rw [spatialDiv_sub
      ((contDiff_spatialConvection (hu.of_le (by norm_num)) hconv_cd2
        (by norm_num)).differentiable one_ne_zero x) hd_smul,
    spatialDiv_const_smul, spatialDiv_spatialConvection_general hdu hconv_cd2,
    trace_velGrad_mul_convection_eq hu2 hdiv x,
    spatialDiv_smul hd_div_conv hdu, hdiv x, mul_zero, add_zero]; ring
/-- **Repaired divergence identity for $\mathrm{tr}\,A^3$ (Betchov's advection ordering).** For a
$C^3$ divergence-free vector field $u : \mathbb{R}^3 \to \mathbb{R}^3$,
$\mathrm{tr}(A(x)^3) = \nabla \cdot [((u \cdot \nabla u) \cdot \nabla) u -
\frac{1}{2}(\nabla \cdot (u \cdot \nabla u)) u](x)$. -/
theorem trace_velGradMatrix_cube_eq_spatialDiv_betchov {u : Vec3 → Vec3}
    (hu : ContDiff ℝ 3 u) (hdiv : ∀ y, spatialDiv u y = 0) (x : Vec3) :
    (velGradMatrix u x ^ 3).trace =
      spatialDiv (fun y ↦ spatialConvection (spatialConvection u u) u y -
        (1 / 2 : ℝ) • (spatialDiv (spatialConvection u u) y • u y)) x := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hdu : DifferentiableAt ℝ u x := hu.differentiable (by norm_num) x
  have hconv_cd2 : ContDiff ℝ 2 (spatialConvection u u) :=
    contDiff_spatialConvection hu2 hu (by norm_num)
  have hd_div_conv : DifferentiableAt ℝ (spatialDiv (spatialConvection u u)) x :=
    (contDiff_spatialDiv hconv_cd2 (by norm_num)).differentiable one_ne_zero x
  have hd_smul : DifferentiableAt ℝ
      (fun y ↦ (1 / 2 : ℝ) • (spatialDiv (spatialConvection u u) y • u y)) x :=
    (hd_div_conv.smul hdu).const_smul (1 / 2 : ℝ)
  rw [spatialDiv_sub
      ((contDiff_spatialConvection (hconv_cd2.of_le (by norm_num)) hu2
        (by norm_num)).differentiable one_ne_zero x) hd_smul,
    spatialDiv_const_smul,
    spatialDiv_spatialConvection_general (hconv_cd2.differentiable (by norm_num) x) hu2,
    show spatialDiv u = fun _ ↦ 0 from funext hdiv,
    show ∇ (fun _ : Vec3 ↦ (0 : ℝ)) x = 0 by simp [gradient], inner_zero_right, add_zero,
    Matrix.trace_mul_comm, trace_velGrad_mul_convection_eq hu2 hdiv x,
    spatialDiv_smul hd_div_conv hdu, hdiv x, mul_zero, add_zero]; ring
/-- Smooth stationary harmonic-potential velocity field
$u(x, t) = (\frac{1}{2}(x_0^2 - x_1^2), -x_0 x_1, 0)$ on $\mathbb{R}^3 \times \mathbb{R}$. -/
def harmonicCubicVel (x : Vec3) (_t : ℝ) : Vec3 :=
  WithLp.toLp 2 ![(1 / 2 : ℝ) * (x 0 ^ 2 - x 1 ^ 2), -(x 0 * x 1), 0]
lemma harmonicCubicVel_def (x : Vec3) (t : ℝ) :
    harmonicCubicVel x t =
      WithLp.toLp 2 ![(1 / 2 : ℝ) * (x 0 ^ 2 - x 1 ^ 2), -(x 0 * x 1), 0] := rfl
@[simp, grind =] lemma harmonicCubicVel_apply_zero (x : Vec3) (t : ℝ) :
    harmonicCubicVel x t 0 = (1 / 2 : ℝ) * (x 0 ^ 2 - x 1 ^ 2) := rfl
@[simp, grind =] lemma harmonicCubicVel_apply_one (x : Vec3) (t : ℝ) :
    harmonicCubicVel x t 1 = -(x 0 * x 1) := rfl
@[simp, grind =] lemma harmonicCubicVel_apply_two (x : Vec3) (t : ℝ) :
    harmonicCubicVel x t 2 = 0 := rfl
/-- Bernoulli pressure field $p(x, t) = -\frac{1}{8}(x_0^2 + x_1^2)^2$ paired with
`harmonicCubicVel`. -/
def harmonicCubicPress (x : Vec3) (_t : ℝ) : ℝ := -(1 / 8 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ 2
lemma harmonicCubicPress_def (x : Vec3) (t : ℝ) :
    harmonicCubicPress x t = -(1 / 8 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ 2 := rfl
@[simp, grind =] lemma harmonicCubicPress_apply (x : Vec3) (t : ℝ) :
    harmonicCubicPress x t = -(1 / 8 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ 2 := rfl
private lemma contDiff_harmonicCubicVel (n : WithTop ℕ∞) (t : ℝ) :
    ContDiff ℝ n (fun x ↦ harmonicCubicVel x t) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact contDiff_const.mul
      (((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.pow 2).sub ((proj 1 : Vec3 →L[ℝ] ℝ).contDiff.pow 2))
  · exact ((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.mul (proj 1 : Vec3 →L[ℝ] ℝ).contDiff).neg
  · exact contDiff_const
private lemma fderiv_harmonicCubicVel_zero (x : Vec3) (t : ℝ) (j : Fin 3) :
    fderiv ℝ (fun y ↦ harmonicCubicVel y t 0) x (single j 1) =
      if j = 0 then x 0 else if j = 1 then -x 1 else 0 := by
  have hhd := (((hasFDerivAt_coord 0 x).pow 2).fun_sub
    ((hasFDerivAt_coord 1 x).pow 2)).const_mul (1 / 2 : ℝ)
  rw [show (fun y ↦ harmonicCubicVel y t 0) = fun y ↦ (1 / 2 : ℝ) * (y 0 ^ 2 - y 1 ^ 2) from rfl,
    hhd.fderiv]
  fin_cases j <;> simp
private lemma fderiv_harmonicCubicVel_one (x : Vec3) (t : ℝ) (j : Fin 3) :
    fderiv ℝ (fun y ↦ harmonicCubicVel y t 1) x (single j 1) =
      if j = 0 then -x 1 else if j = 1 then -x 0 else 0 := by
  have hhd : HasFDerivAt (fun y : Vec3 ↦ -(y 0 * y 1))
      (-(x 0 • (proj 1 : Vec3 →L[ℝ] ℝ) + x 1 • (proj 0 : Vec3 →L[ℝ] ℝ))) x :=
    ((hasFDerivAt_coord 0 x).mul (hasFDerivAt_coord 1 x)).fun_neg
  rw [show (fun y ↦ harmonicCubicVel y t 1) = fun y ↦ -(y 0 * y 1) from rfl, hhd.fderiv]
  fin_cases j <;> simp
private lemma fderiv_harmonicCubicPress (x : Vec3) (t : ℝ) (j : Fin 3) :
    fderiv ℝ (fun y ↦ harmonicCubicPress y t) x (single j 1) =
      -(1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) * (if j = 0 then x 0 else if j = 1 then x 1 else 0) := by
  have hhd := ((((hasFDerivAt_coord 0 x).pow 2).fun_add
    ((hasFDerivAt_coord 1 x).pow 2)).pow 2).const_mul (-(1 / 8 : ℝ))
  rw [show (fun y ↦ harmonicCubicPress y t) = fun y ↦ -(1 / 8 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) ^ 2 from
    rfl, hhd.fderiv]
  fin_cases j <;> simp <;> ring
/-- For every kinematic viscosity $\nu \in \mathbb{R}$, `(harmonicCubicVel, harmonicCubicPress)`
is a smooth classical solution of the 3D incompressible Navier–Stokes equations with unit density
$\rho = 1$ on $\mathbb{R}^3 \times \mathbb{R}$. -/
theorem isClassicalNavierStokes3D_harmonicCubic (ν : ℝ) :
    IsClassicalNavierStokes3D 1 ν Set.univ harmonicCubicVel harmonicCubicPress := by
  have hp_cd : ∀ t : ℝ, ContDiff ℝ 2 (fun x ↦ harmonicCubicPress x t) := fun _ ↦
    contDiff_const.mul ((((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.pow 2).add
      ((proj 1 : Vec3 →L[ℝ] ℝ).contDiff.pow 2)).pow 2)
  have hdiv : ∀ (t : ℝ) (x : Vec3), spatialDiv (fun y ↦ harmonicCubicVel y t) x = 0 := fun t x ↦ by
    rw [spatialDiv_apply, Fin.sum_univ_three, fderiv_harmonicCubicVel_zero,
      fderiv_harmonicCubicVel_one]; simp
  have hlap : ∀ (t : ℝ) (x : Vec3), Δ (fun y ↦ harmonicCubicVel y t) x = 0 := fun t x ↦ by
    have hcd := contDiff_harmonicCubicVel 2 t
    ext i
    have hcd_i : ContDiffAt ℝ 2 (fun y ↦ harmonicCubicVel y t i) x :=
      ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hcd).contDiffAt
    rw [laplacian_vec_coord hcd i, laplacian_eq_sum_fderiv_single hcd_i, Fin.sum_univ_three]
    fin_cases i
    · dsimp only [Fin.zero_eta, Fin.isValue]
      rw [show (fun z ↦ fderiv ℝ (fun y ↦ harmonicCubicVel y t 0) z (single 0 1)) = fun z ↦ z 0 from
          funext fun z ↦ by rw [fderiv_harmonicCubicVel_zero]; simp,
        show (fun z ↦ fderiv ℝ (fun y ↦ harmonicCubicVel y t 0) z (single 1 1)) = fun z ↦ -z 1 from
          funext fun z ↦ by rw [fderiv_harmonicCubicVel_zero]; simp,
        show (fun z ↦ fderiv ℝ (fun y ↦ harmonicCubicVel y t 0) z (single 2 1)) = fun _ ↦ 0 from
          funext fun z ↦ by rw [fderiv_harmonicCubicVel_zero]; simp,
        (hasFDerivAt_coord 0 x).fderiv, (hasFDerivAt_coord 1 x).fun_neg.fderiv]; simp
    · dsimp only [Fin.mk_one, Fin.isValue]
      rw [show (fun z ↦ fderiv ℝ (fun y ↦ harmonicCubicVel y t 1) z (single 0 1)) = fun z ↦ -z 1
          from funext fun z ↦ by rw [fderiv_harmonicCubicVel_one]; simp,
        show (fun z ↦ fderiv ℝ (fun y ↦ harmonicCubicVel y t 1) z (single 1 1)) = fun z ↦ -z 0
          from funext fun z ↦ by rw [fderiv_harmonicCubicVel_one]; simp,
        show (fun z ↦ fderiv ℝ (fun y ↦ harmonicCubicVel y t 1) z (single 2 1)) = fun _ ↦ 0 from
          funext fun z ↦ by rw [fderiv_harmonicCubicVel_one]; simp,
        (hasFDerivAt_coord 1 x).fun_neg.fderiv, (hasFDerivAt_coord 0 x).fun_neg.fderiv]; simp
    · dsimp only [Fin.reduceFinMk, Fin.isValue]; simp
  refine ⟨by norm_num, fun t _ ↦ ⟨contDiff_harmonicCubicVel 2 t, hdiv t,
    (hp_cd t).differentiable (by norm_num)⟩, fun x t _ ↦ ⟨differentiableAt_const _, ?_⟩⟩
  rw [show deriv (fun s ↦ harmonicCubicVel x s) t = 0 from deriv_const t _, zero_add, hlap t x,
    smul_zero, sub_zero, inv_one, one_smul]
  ext i
  rw [spatialConvection_coord_sum, PiLp.neg_apply, grad_apply_eq_fderiv_single,
    fderiv_harmonicCubicPress, Fin.sum_univ_three]
  fin_cases i
  · rw [Fin.zero_eta, fderiv_harmonicCubicVel_zero x t 0, fderiv_harmonicCubicVel_zero x t 1,
      fderiv_harmonicCubicVel_zero x t 2]
    simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 3) = 0 ↔ False by decide,
      show (2 : Fin 3) = 0 ↔ False by decide, show (2 : Fin 3) = 1 ↔ False by decide,
      harmonicCubicVel_apply_zero, harmonicCubicVel_apply_one, harmonicCubicVel_apply_two]; ring
  · rw [Fin.mk_one, fderiv_harmonicCubicVel_one x t 0, fderiv_harmonicCubicVel_one x t 1,
      fderiv_harmonicCubicVel_one x t 2]
    simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 3) = 0 ↔ False by decide,
      show (2 : Fin 3) = 0 ↔ False by decide, show (2 : Fin 3) = 1 ↔ False by decide,
      harmonicCubicVel_apply_zero, harmonicCubicVel_apply_one, harmonicCubicVel_apply_two]; ring
  · simp
/-- **Refutation of the literal $\frac{1}{2}$ coefficient in Eq. (`tr3`).** On the smooth
Navier–Stokes solution `harmonicCubicVel` evaluated at $x = (1, 0, 0)$,
$\mathrm{tr}(A(x)^3) = 0$ whereas
$\nabla \cdot [u \cdot \nabla(u \cdot \nabla u) - \frac{1}{2}(\nabla \cdot (u \cdot \nabla u)) u](x)
= 2 \ne 0$. -/
theorem harmonicCubic_refutes_literal_eq_tr3 :
    let x : Vec3 := WithLp.toLp 2 ![1, 0, 0]
    let u₀ : Vec3 → Vec3 := fun z ↦ harmonicCubicVel z 0
    (velGradMatrix u₀ x ^ 3).trace ≠
      spatialDiv (fun y ↦ spatialConvection u₀ (spatialConvection u₀ u₀) y -
        (1 / 2 : ℝ) • (spatialDiv (spatialConvection u₀ u₀) y • u₀ y)) x := by
  intro x u₀ heq
  have hu3 : ContDiff ℝ 3 u₀ := contDiff_harmonicCubicVel 3 0
  have hu2 : ContDiff ℝ 2 u₀ := hu3.of_le (by norm_num)
  have hdiv : ∀ y, spatialDiv u₀ y = 0 :=
    (isClassicalNavierStokes3D_harmonicCubic 1).spatialDiv_eq_zero (mem_univ 0)
  have htrue := trace_velGradMatrix_cube_eq_spatialDiv_three_halves hu3 hdiv x
  have hconv_cd2 : ContDiff ℝ 2 (spatialConvection u₀ u₀) :=
    contDiff_spatialConvection hu2 hu3 (by norm_num)
  have hd_outer : DifferentiableAt ℝ (spatialConvection u₀ (spatialConvection u₀ u₀)) x :=
    (contDiff_spatialConvection (hu3.of_le (by norm_num)) hconv_cd2
      (by norm_num)).differentiable one_ne_zero x
  have hd_div_conv : DifferentiableAt ℝ (spatialDiv (spatialConvection u₀ u₀)) x :=
    (contDiff_spatialDiv hconv_cd2 (by norm_num)).differentiable one_ne_zero x
  have hd_u : DifferentiableAt ℝ u₀ x := hu3.differentiable (by norm_num) x
  have hd_smul3 : DifferentiableAt ℝ
      (fun y ↦ (3 / 2 : ℝ) • (spatialDiv (spatialConvection u₀ u₀) y • u₀ y)) x :=
    (hd_div_conv.smul hd_u).const_smul (3 / 2 : ℝ)
  have hd_smul1 : DifferentiableAt ℝ
      (fun y ↦ (1 / 2 : ℝ) • (spatialDiv (spatialConvection u₀ u₀) y • u₀ y)) x :=
    (hd_div_conv.smul hd_u).const_smul (1 / 2 : ℝ)
  rw [spatialDiv_sub hd_outer hd_smul3, spatialDiv_const_smul] at htrue
  rw [spatialDiv_sub hd_outer hd_smul1, spatialDiv_const_smul] at heq
  have hzero_smul : spatialDiv (fun y ↦ spatialDiv (spatialConvection u₀ u₀) y • u₀ y) x = 0 := by
    linarith
  have hdiv_conv_eq : spatialDiv (spatialConvection u₀ u₀) = fun y ↦ 2 * (y 0 ^ 2 + y 1 ^ 2) := by
    ext y; rw [← trace_velGradMatrix_sq_eq_spatialDiv_convection hu2 hdiv y, sq, Matrix.trace]
    simp only [u₀, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
      velGradMatrix_apply, fderiv_harmonicCubicVel_zero, fderiv_harmonicCubicVel_one,
      harmonicCubicVel_apply_two, fderiv_fun_const, Pi.zero_apply, zero_apply, ↓reduceIte,
      show (1 : Fin 3) = 0 ↔ False by decide]; ring
  rw [spatialDiv_smul hd_div_conv hd_u, hdiv x, mul_zero, add_zero, PiLp.inner_apply,
    Fin.sum_univ_three] at hzero_smul
  simp only [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single, hdiv_conv_eq]
    at hzero_smul
  have hd0 : fderiv ℝ (fun y : Vec3 ↦ 2 * (y 0 ^ 2 + y 1 ^ 2)) x (single 0 1) = 4 := by
    have hhd := (((hasFDerivAt_coord 0 x).pow 2).fun_add
      ((hasFDerivAt_coord 1 x).pow 2)).const_mul 2
    rw [hhd.fderiv]; simp [x]; norm_num
  rw [show u₀ x 0 = 1 / 2 by simp [u₀, x], show u₀ x 1 = 0 by simp [u₀, x],
    show u₀ x 2 = 0 by simp [u₀, x], hd0] at hzero_smul
  norm_num at hzero_smul
/-- Covariant-derivative convection trace
$\mathrm{tr}(\nabla((u \cdot \nabla)\nabla u))(x) = \sum_{k=0}^2 \partial_{x_k}((u \cdot \nabla)
\partial_{x_k} u)(x)$. -/
def covDerivConvectionTrace (u : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i ↦ ∑ k : Fin 3,
    fderiv ℝ (fun y ↦ spatialConvection u
      (fun z ↦ WithLp.toLp 2 fun m ↦ fderiv ℝ (fun w ↦ u w m) z (single k 1)) y i) x (single k 1)
lemma covDerivConvectionTrace_def (u : Vec3 → Vec3) (x : Vec3) :
    covDerivConvectionTrace u x = WithLp.toLp 2 fun i ↦ ∑ k : Fin 3,
      fderiv ℝ (fun y ↦ spatialConvection u
        (fun z ↦ WithLp.toLp 2 fun m ↦ fderiv ℝ (fun w ↦ u w m) z (single k 1)) y i)
        x (single k 1) := rfl
@[simp, grind =] lemma covDerivConvectionTrace_apply (u : Vec3 → Vec3) (x : Vec3) (i : Fin 3) :
    covDerivConvectionTrace u x i = ∑ k : Fin 3,
      fderiv ℝ (fun y ↦ spatialConvection u
        (fun z ↦ WithLp.toLp 2 fun m ↦ fderiv ℝ (fun w ↦ u w m) z (single k 1)) y i)
        x (single k 1) := rfl
/-- **First-derivative cancellation in $\mathrm{tr}(\nabla((u \cdot \nabla)\nabla u)) -
(u \cdot \nabla)\Delta u$.** For a $C^3$ vector field $u : \mathbb{R}^3 \to \mathbb{R}^3$, the
third-order derivative terms cancel, leaving $\sum_{j,k} \partial_{x_k} u^j \,
\partial_{x_j}\partial_{x_k} u^i$ in each component $i$. -/
theorem covDerivConvectionTrace_sub_spatialConvection_laplacian {u : Vec3 → Vec3}
    (hu : ContDiff ℝ 3 u) (y : Vec3) :
    covDerivConvectionTrace u y - spatialConvection u (Δ u) y =
      WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, ∑ k : Fin 3,
        fderiv ℝ (fun z ↦ u z j) y (single k 1) *
          fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single k 1)) y (single j 1) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hcoord : ∀ m : Fin 3, ContDiff ℝ 3 (fun z ↦ u z m) :=
    fun m ↦ (proj m : Vec3 →L[ℝ] ℝ).contDiff.comp hu
  have hD_cd : ∀ m k : Fin 3, ContDiff ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦ u w m) z (single k 1)) :=
    fun m k ↦ ((hcoord m).fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hD2 : ∀ m k j : Fin 3, DifferentiableAt ℝ
      (fun z ↦ fderiv ℝ (fun q ↦ fderiv ℝ (fun w ↦ u w m) q (single k 1)) z (single j 1)) y :=
    fun m k j ↦ (((hD_cd m k).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const).differentiable one_ne_zero y
  ext i
  have hterm : ∀ k : Fin 3,
      fderiv ℝ (fun x ↦ spatialConvection u
        (fun z ↦ WithLp.toLp 2 fun m ↦ fderiv ℝ (fun w ↦ u w m) z (single k 1)) x i) y
        (single k 1) =
      ∑ j : Fin 3, (fderiv ℝ (fun z ↦ u z j) y (single k 1) *
          fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single k 1)) y (single j 1) +
        u y j * fderiv ℝ (fun x ↦ fderiv ℝ
          (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single k 1)) x (single j 1)) y (single k 1)) := by
    intro k
    rw [show (fun x ↦ spatialConvection u
        (fun z ↦ WithLp.toLp 2 fun m ↦ fderiv ℝ (fun w ↦ u w m) z (single k 1)) x i) =
        fun x ↦ ∑ j : Fin 3, u x j *
          fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single k 1)) x (single j 1) from
      funext fun x ↦ spatialConvection_coord_sum u _ x i]
    exact fderiv_sum_mul_single Finset.univ _ _ y
      (fun j _ ↦ (hcoord j).differentiable (by norm_num) y) (fun j _ ↦ hD2 i k j) k
  have hlap_conv : spatialConvection u (Δ u) y i =
      ∑ j : Fin 3, u y j * ∑ k : Fin 3, fderiv ℝ (fun x ↦ fderiv ℝ
        (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single k 1)) x (single k 1)) y (single j 1) := by
    rw [spatialConvection_coord_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (fun z ↦ Δ u z i) = fun z ↦ ∑ k : Fin 3,
        fderiv ℝ (fun q ↦ fderiv ℝ (fun w ↦ u w i) q (single k 1)) z (single k 1) from
      funext fun z ↦ (laplacian_vec_coord hu2 i).trans
        (laplacian_eq_sum_fderiv_single ((hcoord i).of_le (by norm_num)).contDiffAt),
      fderiv_fun_sum fun k _ ↦ hD2 i k k]; simp only [FunLike.coe_sum, Finset.sum_apply]
  simp only [PiLp.sub_apply, covDerivConvectionTrace_apply, hterm, hlap_conv,
    Finset.sum_add_distrib]
  have hcancel : (∑ k : Fin 3, ∑ j : Fin 3, u y j * fderiv ℝ (fun x ↦ fderiv ℝ
        (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single k 1)) x (single j 1)) y (single k 1)) =
      ∑ j : Fin 3, u y j * ∑ k : Fin 3, fderiv ℝ (fun x ↦ fderiv ℝ
        (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single k 1)) x (single k 1)) y (single j 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [snd_fderiv_symm (hD_cd i k).contDiffAt k j]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), hcancel, add_sub_cancel_right]
private lemma grad_strain_vorticity_algebra (H : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hsymm : ∀ i j k, H i j k = H i k j) :
    (∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ((1 / 2 : ℝ) * (H i j k + H j i k)) ^ 2) -
      (1 / 2 : ℝ) * (∑ k : Fin 3, ∑ m : Fin 3,
        (H (curlIndexPair m).2 (curlIndexPair m).1 k -
          H (curlIndexPair m).1 (curlIndexPair m).2 k) ^ 2) =
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, H j k i * H i k j := by
  simp only [Fin.sum_univ_three, Fin.isValue, curlIndexPair_zero, curlIndexPair_one,
    curlIndexPair_two]
  rw [hsymm 0 1 0, hsymm 0 2 0, hsymm 0 2 1, hsymm 1 1 0, hsymm 1 2 0, hsymm 1 2 1,
    hsymm 2 1 0, hsymm 2 2 0, hsymm 2 2 1]; ring
/-- **Gradient strain–vorticity exactness identity (Eq. (`grad-tr sw1`)).** For a $C^3$
divergence-free vector field $u : \mathbb{R}^3 \to \mathbb{R}^3$,
$|\nabla S(x)|^2 - \frac{1}{2}|\nabla \omega(x)|^2 =
\nabla \cdot [\mathrm{tr}(\nabla((u \cdot \nabla)\nabla u)) - (u \cdot \nabla)\Delta u](x)$. -/
theorem strainGradNormSq_sub_half_vorticityGradNormSq_eq_spatialDiv {u : Vec3 → Vec3}
    (hu : ContDiff ℝ 3 u) (hdiv : ∀ y, spatialDiv u y = 0) (x : Vec3) :
    strainGradNormSq u x - (1 / 2 : ℝ) * vecFieldGradNormSq (vecCurl u) x =
      spatialDiv (fun y ↦ covDerivConvectionTrace u y - spatialConvection u (Δ u) y) x := by
  have hcoord : ∀ m : Fin 3, ContDiff ℝ 3 (fun z ↦ u z m) :=
    fun m ↦ (proj m : Vec3 →L[ℝ] ℝ).contDiff.comp hu
  have hD_cd : ∀ m k : Fin 3, ContDiff ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦ u w m) z (single k 1)) :=
    fun m k ↦ ((hcoord m).fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hD1 : ∀ m k : Fin 3, DifferentiableAt ℝ
      (fun z ↦ fderiv ℝ (fun w ↦ u w m) z (single k 1)) x :=
    fun m k ↦ (hD_cd m k).differentiable (by norm_num) x
  have hD2 : ∀ m k j : Fin 3, DifferentiableAt ℝ
      (fun z ↦ fderiv ℝ (fun q ↦ fderiv ℝ (fun w ↦ u w m) q (single k 1)) z (single j 1)) x :=
    fun m k j ↦ (((hD_cd m k).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const).differentiable one_ne_zero x
  let H : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k ↦
    fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ u w i) y (single j 1)) x (single k 1)
  have hS_d : ∀ i j k : Fin 3,
      fderiv ℝ (fun y ↦ strainMatrix u y i j) x (single k 1) =
        (1 / 2 : ℝ) * (H i j k + H j i k) := fun i j k ↦ by
    have hhd : HasFDerivAt
        (fun y ↦ (1 / 2 : ℝ) *
          (fderiv ℝ (fun w ↦ u w i) y (single j 1) + fderiv ℝ (fun w ↦ u w j) y (single i 1)))
        ((1 / 2 : ℝ) • (fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ u w i) y (single j 1)) x +
          fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ u w j) y (single i 1)) x)) x :=
      (((hD1 i j).hasFDerivAt.fun_add (hD1 j i).hasFDerivAt).const_mul (1 / 2 : ℝ))
    rw [show (fun y ↦ strainMatrix u y i j) = fun y ↦ (1 / 2 : ℝ) *
        (fderiv ℝ (fun w ↦ u w i) y (single j 1) + fderiv ℝ (fun w ↦ u w j) y (single i 1)) from
      funext fun y ↦ strainMatrix_apply u y i j, hhd.fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul, H]
  have hcurl_d : ∀ m k : Fin 3, fderiv ℝ (fun y ↦ vecCurl u y m) x (single k 1) =
      H (curlIndexPair m).2 (curlIndexPair m).1 k -
        H (curlIndexPair m).1 (curlIndexPair m).2 k := fun m k ↦ by
    rw [show (fun y ↦ vecCurl u y m) = fun y ↦
        fderiv ℝ (fun w ↦ u w (curlIndexPair m).2) y (single (curlIndexPair m).1 1) -
          fderiv ℝ (fun w ↦ u w (curlIndexPair m).1) y (single (curlIndexPair m).2 1) from
      funext fun y ↦ vecCurl_apply u y m, fderiv_fun_sub (hD1 _ _) (hD1 _ _)]; rfl
  have hdiv_d2 : ∀ k j : Fin 3, ∑ i : Fin 3,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single k 1)) y
        (single j 1)) x (single i 1) = 0 := by
    intro k j
    have hswap : ∀ i : Fin 3,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single k 1)) y
          (single j 1)) x (single i 1) =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single i 1)) y
          (single k 1)) x (single j 1) := fun i ↦ by
      have hs1 : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single k 1)) y
          (single j 1)) =
          fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single j 1)) y (single k 1) :=
        funext fun y ↦ snd_fderiv_symm ((hcoord i).of_le (by norm_num)).contDiffAt j k
      have hs3 : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single j 1)) y
          (single i 1)) =
          fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single i 1)) y (single j 1) :=
        funext fun y ↦ snd_fderiv_symm ((hcoord i).of_le (by norm_num)).contDiffAt i j
      exact (congr_arg (fun g ↦ fderiv ℝ g x (single i 1)) hs1).trans
        ((snd_fderiv_symm ((hD_cd i j).contDiffAt (x := x)) i k).trans
          ((congr_arg (fun g ↦ fderiv ℝ g x (single k 1)) hs3).trans
            (snd_fderiv_symm ((hD_cd i i).contDiffAt (x := x)) k j)))
    simp_rw [hswap]
    have hdiv_k : (fun y ↦ ∑ i : Fin 3,
        fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single i 1)) y (single k 1)) =
        fun _ ↦ 0 := by
      ext y
      have h0 : fderiv ℝ (spatialDiv u) y (single k 1) = 0 := by
        rw [show spatialDiv u = fun _ ↦ 0 from funext hdiv]; simp
      rw [show spatialDiv u = fun z ↦ ∑ i : Fin 3, fderiv ℝ (fun w ↦ u w i) z (single i 1) from
        funext fun z ↦ spatialDiv_apply u z,
        fderiv_fun_sum fun i _ ↦ (hD_cd i i).differentiable (by norm_num) y] at h0
      simpa only [FunLike.coe_sum, Finset.sum_apply] using h0
    have h0' : fderiv ℝ (fun y ↦ ∑ i : Fin 3,
        fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single i 1)) y (single k 1)) x
        (single j 1) = 0 := by rw [hdiv_k]; simp
    rw [fderiv_fun_sum fun i _ ↦ hD2 i i k] at h0'
    simpa only [FunLike.coe_sum, Finset.sum_apply] using h0'
  rw [strainGradNormSq_def, vecFieldGradNormSq_def,
    show (fun y ↦ covDerivConvectionTrace u y - spatialConvection u (Δ u) y) =
      fun y ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, ∑ k : Fin 3,
        fderiv ℝ (fun z ↦ u z j) y (single k 1) *
          fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single k 1)) y (single j 1) from
      funext fun y ↦ covDerivConvectionTrace_sub_spatialConvection_laplacian hu y,
    spatialDiv_apply]
  simp_rw [hS_d, hcurl_d, grad_strain_vorticity_algebra H
    (fun i j k ↦ snd_fderiv_symm ((hcoord i).of_le (by norm_num)).contDiffAt k j)]
  symm
  have hterm_i : ∀ i : Fin 3, fderiv ℝ (fun y ↦ ∑ j : Fin 3, ∑ k : Fin 3,
      fderiv ℝ (fun z ↦ u z j) y (single k 1) *
        fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single k 1)) y (single j 1)) x
      (single i 1) = ∑ j : Fin 3, ∑ k : Fin 3, (H j k i * H i k j +
        fderiv ℝ (fun z ↦ u z j) x (single k 1) *
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single k 1)) y
            (single j 1)) x (single i 1)) := fun i ↦ by
    have hsum_j : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ ∑ k : Fin 3,
        fderiv ℝ (fun z ↦ u z j) y (single k 1) *
          fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single k 1)) y (single j 1)) x :=
      fun j ↦ DifferentiableAt.fun_sum fun k _ ↦ (hD1 j k).mul (hD2 i k j)
    rw [fderiv_fun_sum fun j _ ↦ hsum_j j]; simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact fderiv_sum_mul_single Finset.univ _ _ x (fun k _ ↦ hD1 j k) (fun k _ ↦ hD2 i k j) i
  simp_rw [hterm_i, Finset.sum_add_distrib]
  suffices hrem : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      fderiv ℝ (fun z ↦ u z j) x (single k 1) *
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w i) z (single k 1)) y
          (single j 1)) x (single i 1)) = 0 by rw [hrem, add_zero]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [← Finset.mul_sum, hdiv_d2 k j, mul_zero]
/-- **Pressure–strain Hessian exactness (difference of divergences).** For a $C^1$ divergence-free
vector field $u : \mathbb{R}^3 \to \mathbb{R}^3$ and a $C^3$ scalar pressure $p : \mathbb{R}^3 \to
\mathbb{R}$,
$\sum_{i,j} S^j_i(x) \, \partial_{x_i}\partial_{x_j} p(x) =
\nabla \cdot ((u \cdot \nabla)(\nabla p))(x) - \nabla \cdot (\Delta p \cdot u)(x)$. -/
theorem sum_strainMatrix_hessian_eq_spatialDiv {u : Vec3 → Vec3} {p : Vec3 → ℝ}
    (hu : ContDiff ℝ 1 u) (hdiv : ∀ y, spatialDiv u y = 0) (hp : ContDiff ℝ 3 p) (x : Vec3) :
    ∑ i : Fin 3, ∑ j : Fin 3, strainMatrix u x j i *
      fderiv ℝ (fun y ↦ fderiv ℝ p y (single j 1)) x (single i 1) =
    spatialDiv (spatialConvection u (∇ p)) x - spatialDiv (fun y ↦ Δ p y • u y) x := by
  have hp2 : ContDiff ℝ 2 p := hp.of_le (by norm_num)
  have hdu : DifferentiableAt ℝ u x := hu.differentiable one_ne_zero x
  have hdiv_grad_p : spatialDiv (∇ p) = Δ p := by
    ext y; rw [spatialDiv_apply, laplacian_eq_sum_fderiv_single hp2.contDiffAt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun z ↦ ∇ p z i) = fun z ↦ fderiv ℝ p z (single i 1) from
      funext fun z ↦ grad_apply_eq_fderiv_single p z i]
  have hvel_grad_p : ∀ j i : Fin 3, velGradMatrix (∇ p) x j i =
      fderiv ℝ (fun y ↦ fderiv ℝ p y (single j 1)) x (single i 1) := fun j i ↦ by
    rw [velGradMatrix_apply, show (fun y ↦ ∇ p y j) = fun y ↦ fderiv ℝ p y (single j 1) from
      funext fun y ↦ grad_apply_eq_fderiv_single p y j]
  rw [spatialDiv_spatialConvection_general hdu (hp.gradient_right (by norm_num)), hdiv_grad_p,
    spatialDiv_smul ((hp.laplacian (m := 1) (by norm_num)).differentiable one_ne_zero x) hdu,
    hdiv x, mul_zero, add_zero, add_sub_cancel_right, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, hvel_grad_p, strainMatrix_apply,
    velGradMatrix_apply, Fin.sum_univ_three]
  rw [snd_fderiv_symm hp2.contDiffAt 0 1, snd_fderiv_symm hp2.contDiffAt 0 2,
    snd_fderiv_symm hp2.contDiffAt 1 2]; ring
/-- **Pressure–strain Hessian exactness (single divergence form).** For a $C^1$ divergence-free
vector field $u : \mathbb{R}^3 \to \mathbb{R}^3$ and a $C^3$ scalar pressure $p : \mathbb{R}^3 \to
\mathbb{R}$,
$\sum_{i,j} S^j_i(x) \, \partial_{x_i}\partial_{x_j} p(x) =
\nabla \cdot [(u \cdot \nabla)(\nabla p) - (\Delta p) u](x)$. -/
theorem sum_strainMatrix_hessian_eq_spatialDiv_sub {u : Vec3 → Vec3} {p : Vec3 → ℝ}
    (hu : ContDiff ℝ 1 u) (hdiv : ∀ y, spatialDiv u y = 0) (hp : ContDiff ℝ 3 p) (x : Vec3) :
    ∑ i : Fin 3, ∑ j : Fin 3, strainMatrix u x j i *
      fderiv ℝ (fun y ↦ fderiv ℝ p y (single j 1)) x (single i 1) =
    spatialDiv (fun y ↦ spatialConvection u (∇ p) y - Δ p y • u y) x := by
  have hgrad_p : ContDiff ℝ 2 (∇ p) := hp.gradient_right (by norm_num)
  have hd_smul : DifferentiableAt ℝ (fun y ↦ Δ p y • u y) x :=
    ((hp.laplacian (m := 1) (by norm_num)).differentiable one_ne_zero x).smul
      (hu.differentiable one_ne_zero x)
  rw [sum_strainMatrix_hessian_eq_spatialDiv hu hdiv hp x,
    spatialDiv_sub ((contDiff_spatialConvection hu hgrad_p (by norm_num)).differentiable
      one_ne_zero x) hd_smul]

end AlgebraicAndVectorCalculus

/-! ### 3. Taylor diffusion generator $L$, adjoint $L^\star$, and Bakry–Émery $\Gamma, \Gamma_2$ -/

section TaylorDiffusion
/-- Infinitesimal generator $L f(x) = \nu \Delta f(x) + \langle u(x), \nabla f(x)\rangle$ of
Taylor's Brownian fluid-particle diffusion. -/
def taylorGenerator (ν : ℝ) (u : Vec3 → Vec3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  ν * Δ f x + ⟪u x, ∇ f x⟫_ℝ
lemma taylorGenerator_def (ν : ℝ) (u : Vec3 → Vec3) (f : Vec3 → ℝ) (x : Vec3) :
    taylorGenerator ν u f x = ν * Δ f x + ⟪u x, ∇ f x⟫_ℝ := rfl
@[simp, grind =] lemma taylorGenerator_apply (ν : ℝ) (u : Vec3 → Vec3) (f : Vec3 → ℝ) (x : Vec3) :
    taylorGenerator ν u f x = ν * Δ f x + ⟪u x, ∇ f x⟫_ℝ := rfl
/-- Formal $L^2$-adjoint $L^\star f(x) = \nu \Delta f(x) - \langle u(x), \nabla f(x)\rangle$ of
Taylor's diffusion generator for an incompressible velocity field $u$. -/
def taylorAdjoint (ν : ℝ) (u : Vec3 → Vec3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  ν * Δ f x - ⟪u x, ∇ f x⟫_ℝ
lemma taylorAdjoint_def (ν : ℝ) (u : Vec3 → Vec3) (f : Vec3 → ℝ) (x : Vec3) :
    taylorAdjoint ν u f x = ν * Δ f x - ⟪u x, ∇ f x⟫_ℝ := rfl
@[simp, grind =] lemma taylorAdjoint_apply (ν : ℝ) (u : Vec3 → Vec3) (f : Vec3 → ℝ) (x : Vec3) :
    taylorAdjoint ν u f x = ν * Δ f x - ⟪u x, ∇ f x⟫_ℝ := rfl
private lemma taylorAdjoint_eq_taylorGenerator_neg (ν : ℝ) (u : Vec3 → Vec3) (f : Vec3 → ℝ) :
    taylorAdjoint ν u f = taylorGenerator ν (fun y ↦ -u y) f := by ext x; simp [sub_eq_add_neg]
/-- **Divergence-form representation of $L^\star f$.** When $u$ and $f$ are differentiable at $x$
and $\nabla \cdot u(x) = 0$, $L^\star f(x) = \nu \Delta f(x) - \nabla \cdot (f u)(x)$. -/
theorem taylorAdjoint_eq_laplacian_sub_spatialDiv {ν : ℝ} {u : Vec3 → Vec3} {f : Vec3 → ℝ}
    {x : Vec3} (hu : DifferentiableAt ℝ u x) (hf : DifferentiableAt ℝ f x)
    (hdiv : spatialDiv u x = 0) :
    taylorAdjoint ν u f x = ν * Δ f x - spatialDiv (fun y ↦ f y • u y) x := by
  rw [taylorAdjoint_def, spatialDiv_smul hf hu, hdiv, mul_zero, add_zero]
/-- Bakry–Émery *carré du champ* bilinear operator
$\Gamma(f, g)(x) = \frac{1}{2}(L(fg)(x) - f(x) L g(x) - g(x) L f(x))$ associated with $L$. -/
def taylorCarreDuChamp (ν : ℝ) (u : Vec3 → Vec3) (f g : Vec3 → ℝ) (x : Vec3) : ℝ :=
  (1 / 2 : ℝ) * (taylorGenerator ν u (fun y ↦ f y * g y) x -
    f x * taylorGenerator ν u g x - g x * taylorGenerator ν u f x)
lemma taylorCarreDuChamp_def (ν : ℝ) (u : Vec3 → Vec3) (f g : Vec3 → ℝ) (x : Vec3) :
    taylorCarreDuChamp ν u f g x = (1 / 2 : ℝ) * (taylorGenerator ν u (fun y ↦ f y * g y) x -
      f x * taylorGenerator ν u g x - g x * taylorGenerator ν u f x) := rfl
@[simp, grind =] lemma taylorCarreDuChamp_apply (ν : ℝ) (u : Vec3 → Vec3) (f g : Vec3 → ℝ)
    (x : Vec3) :
    taylorCarreDuChamp ν u f g x = (1 / 2 : ℝ) * (taylorGenerator ν u (fun y ↦ f y * g y) x -
      f x * taylorGenerator ν u g x - g x * taylorGenerator ν u f x) := rfl
/-- **First Bakry–Émery iteration: $\Gamma(f, g) = \nu \langle \nabla f, \nabla g\rangle$.** For
$C^2$ scalar functions $f, g : \mathbb{R}^3 \to \mathbb{R}$, the first-order drift $u \cdot \nabla$
cancels by the Leibniz rule and $\Gamma(f, g)(x) = \nu \langle \nabla f(x), \nabla g(x)\rangle$. -/
theorem taylorCarreDuChamp_eq {ν : ℝ} (u : Vec3 → Vec3) {f g : Vec3 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Vec3) :
    taylorCarreDuChamp ν u f g x = ν * ⟪∇ f x, ∇ g x⟫_ℝ := by
  have hlap := (hf.contDiffAt (x := x)).laplacian_fun_mul (hg.contDiffAt (x := x))
  have hgrad_fg : ⟪u x, ∇ (fun y ↦ f y * g y) x⟫_ℝ =
      f x * ⟪u x, ∇ g x⟫_ℝ + g x * ⟪u x, ∇ f x⟫_ℝ := by
    have hhd : HasFDerivAt (fun y ↦ f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
      (hf.differentiable (by norm_num) x).hasFDerivAt.mul
        (hg.differentiable (by norm_num) x).hasFDerivAt
    rw [real_inner_comm, inner_gradient_left, hhd.fderiv, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ← inner_gradient_left, ← inner_gradient_left,
      real_inner_comm (∇ g x), real_inner_comm (∇ f x)]
  rw [taylorCarreDuChamp_def, taylorGenerator_def, taylorGenerator_def, taylorGenerator_def,
    hlap, hgrad_fg]; ring
/-- Iterated Bakry–Émery operator
$\Gamma_2(f, g)(x) = \frac{1}{2}(L \Gamma(f, g)(x) - \Gamma(f, L g)(x) - \Gamma(g, L f)(x))$
associated with Taylor's diffusion generator $L$. -/
def taylorCarreDuChampIter (ν : ℝ) (u : Vec3 → Vec3) (f g : Vec3 → ℝ) (x : Vec3) : ℝ :=
  (1 / 2 : ℝ) * (taylorGenerator ν u (taylorCarreDuChamp ν u f g) x -
    taylorCarreDuChamp ν u f (taylorGenerator ν u g) x -
    taylorCarreDuChamp ν u g (taylorGenerator ν u f) x)
lemma taylorCarreDuChampIter_def (ν : ℝ) (u : Vec3 → Vec3) (f g : Vec3 → ℝ) (x : Vec3) :
    taylorCarreDuChampIter ν u f g x =
      (1 / 2 : ℝ) * (taylorGenerator ν u (taylorCarreDuChamp ν u f g) x -
        taylorCarreDuChamp ν u f (taylorGenerator ν u g) x -
        taylorCarreDuChamp ν u g (taylorGenerator ν u f) x) := rfl
@[simp, grind =] lemma taylorCarreDuChampIter_apply (ν : ℝ) (u : Vec3 → Vec3) (f g : Vec3 → ℝ)
    (x : Vec3) :
    taylorCarreDuChampIter ν u f g x =
      (1 / 2 : ℝ) * (taylorGenerator ν u (taylorCarreDuChamp ν u f g) x -
        taylorCarreDuChamp ν u f (taylorGenerator ν u g) x -
        taylorCarreDuChamp ν u g (taylorGenerator ν u f) x) := rfl
/-- Iterated Bakry–Émery operator $\Gamma_2^\star(f, g)(x)$ associated with the adjoint operator
$L^\star = \nu \Delta - u \cdot \nabla$. -/
def taylorAdjointCarreDuChampIter (ν : ℝ) (u : Vec3 → Vec3) (f g : Vec3 → ℝ) (x : Vec3) : ℝ :=
  let γ := fun a b y ↦ (1 / 2 : ℝ) * (taylorAdjoint ν u (fun z ↦ a z * b z) y -
    a y * taylorAdjoint ν u b y - b y * taylorAdjoint ν u a y)
  (1 / 2 : ℝ) *
    (taylorAdjoint ν u (γ f g) x - γ f (taylorAdjoint ν u g) x - γ g (taylorAdjoint ν u f) x)
lemma taylorAdjointCarreDuChampIter_def (ν : ℝ) (u : Vec3 → Vec3) (f g : Vec3 → ℝ) (x : Vec3) :
    taylorAdjointCarreDuChampIter ν u f g x =
      taylorCarreDuChampIter ν (fun y ↦ -u y) f g x := by
  unfold taylorAdjointCarreDuChampIter
  simp only [taylorAdjoint_eq_taylorGenerator_neg, taylorCarreDuChampIter_def]; rfl
@[simp, grind =] lemma taylorAdjointCarreDuChampIter_apply (ν : ℝ) (u : Vec3 → Vec3)
    (f g : Vec3 → ℝ) (x : Vec3) :
    taylorAdjointCarreDuChampIter ν u f g x = taylorCarreDuChampIter ν (fun y ↦ -u y) f g x :=
  taylorAdjointCarreDuChampIter_def ν u f g x
private lemma fderiv_laplacian_comm {φ : Vec3 → ℝ} (hφ : ContDiff ℝ 3 φ)
    (i : Fin 3) (x : Vec3) :
    fderiv ℝ (Δ φ) x (single i 1) = Δ (fun y ↦ fderiv ℝ φ y (single i 1)) x := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have hd_j : ∀ j : Fin 3, ContDiff ℝ 2 (fun y ↦ fderiv ℝ φ y (single j 1)) := fun j ↦
    (hφ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hd_jj : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ φ z (single j 1)) y (single j 1)) x :=
    fun j ↦ (((hd_j j).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero x
  rw [show Δ φ = fun y ↦ ∑ j : Fin 3, fderiv ℝ (fun z ↦ fderiv ℝ φ z (single j 1)) y (single j 1)
      from funext fun y ↦ laplacian_eq_sum_fderiv_single hφ2.contDiffAt,
    fderiv_fun_sum fun j _ ↦ hd_jj j, laplacian_eq_sum_fderiv_single (hd_j i).contDiffAt]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun y : Vec3 ↦ fderiv ℝ (fun z ↦ fderiv ℝ φ z (single i 1)) y (single j 1)) =
      fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ φ z (single j 1)) y (single i 1) from
    funext fun y ↦ snd_fderiv_symm hφ2.contDiffAt j i]
  exact snd_fderiv_symm (hd_j j).contDiffAt i j
/-- **Bakry–Émery–Bochner identity for Taylor's diffusion generator $L$ (Eq. (`bochner1`)).** For a
$C^2$ velocity field $u : \mathbb{R}^3 \to \mathbb{R}^3$ and a $C^4$ scalar function
$f : \mathbb{R}^3 \to \mathbb{R}$,
$\Gamma_2(f, f)(x) = \nu^2 |\nabla^2 f(x)|^2 - \nu \sum_{i,j} S^i_j(x) \,
\partial_{x_i} f(x) \, \partial_{x_j} f(x)$, identifying the Bakry–Émery Ricci curvature of $L$
with $-S$. -/
theorem taylorCarreDuChampIter_self_eq {ν : ℝ} {u : Vec3 → Vec3} {f : Vec3 → ℝ}
    (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 4 f) (x : Vec3) :
    taylorCarreDuChampIter ν u f f x =
      ν ^ 2 * scalarHessianNormSq f x -
        ν * ∑ i : Fin 3, ∑ j : Fin 3, strainMatrix u x i j * ∇ f x i * ∇ f x j := by
  have hf3 : ContDiff ℝ 3 f := hf.of_le (by norm_num)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hgrad_cd2 : ContDiff ℝ 2 (∇ f) := hf3.gradient_right (by norm_num)
  have hLf_cd2 : ContDiff ℝ 2 (taylorGenerator ν u f) :=
    (contDiff_const.mul (hf.laplacian (by norm_num))).add (hu.inner ℝ hgrad_cd2)
  have hγ_self : taylorCarreDuChamp ν u f f = fun y ↦ ν * ‖∇ f y‖ ^ 2 := by
    ext y; rw [taylorCarreDuChamp_eq u hf2 hf2 y, real_inner_self_eq_norm_sq]
  have hlap_γ : Δ (taylorCarreDuChamp ν u f f) x =
      ν * (2 * scalarHessianNormSq f x + 2 * ⟪∇ f x, Δ (∇ f) x⟫_ℝ) := by
    rw [hγ_self]
    have hmul : Δ (fun y ↦ ν * ‖∇ f y‖ ^ 2) x = ν * Δ (fun y ↦ ‖∇ f y‖ ^ 2) x := by
      rw [contDiffAt_const.laplacian_fun_mul (hgrad_cd2.norm_sq ℝ).contDiffAt,
        show ∇ (fun _ : Vec3 ↦ ν) x = 0 by simp [gradient],
        show Δ (fun _ : Vec3 ↦ ν) x = 0 by rw [TauCeti.laplacian_eq_traceL, fderiv_fun_const]; simp,
        inner_zero_left, mul_zero, add_zero, mul_zero, add_zero]
    let b := basisFun (Fin 3) ℝ
    rw [hmul, (hgrad_cd2.contDiffAt (x := x)).laplacian_norm_sq b]
    congr 1; congr 1; congr 1; rw [scalarHessianNormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show b i = single i (1 : ℝ) by simp [b], norm_sq_vec3_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfj : fderiv ℝ (fun y ↦ ∇ f y j) x (single i 1) = (fderiv ℝ (∇ f) x (single i 1)) j := by
      rw [show (fun y ↦ ∇ f y j) = (proj j : Vec3 →L[ℝ] ℝ) ∘ ∇ f from rfl,
        fderiv_comp x (proj j : Vec3 →L[ℝ] ℝ).differentiableAt
          (hgrad_cd2.differentiable (by norm_num) x), (proj j : Vec3 →L[ℝ] ℝ).fderiv]; rfl
    rw [← hfj, show (fun y ↦ ∇ f y j) = fun y ↦ fderiv ℝ f y (single j 1) from
      funext fun y ↦ grad_apply_eq_fderiv_single f y j]
  have hlap_grad : Δ (∇ f) x = ∇ (Δ f) x := by
    ext i
    rw [laplacian_vec_coord hgrad_cd2 i,
      show (fun y ↦ ∇ f y i) = fun y ↦ fderiv ℝ f y (single i 1) from
        funext fun y ↦ grad_apply_eq_fderiv_single f y i,
      ← fderiv_laplacian_comm hf3 i x, grad_apply_eq_fderiv_single]
  have hdf_id : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (single i 1)) x := fun i ↦
    ((hf.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num) x
  have hdrift_γ : ⟪u x, ∇ (taylorCarreDuChamp ν u f f) x⟫_ℝ =
      2 * ν * ∑ j : Fin 3, ∑ i : Fin 3, u x j * ∇ f x i *
        fderiv ℝ (fun y ↦ fderiv ℝ f y (single i 1)) x (single j 1) := by
    have hnorm_fn : (fun y ↦ ν * ‖∇ f y‖ ^ 2) =
        fun y ↦ ν * ∑ i : Fin 3, (fderiv ℝ f y (single i 1)) ^ 2 := funext fun y ↦ by
      rw [norm_sq_vec3_eq_sum]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [grad_apply_eq_fderiv_single]
    have hhd := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hdf_id i).hasFDerivAt.pow 2).const_mul ν
    rw [hγ_self, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single, hnorm_fn, hhd.fderiv,
      Finset.mul_sum]
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, Nat.add_one_sub_one,
      pow_one, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [grad_apply_eq_fderiv_single]; ring
  have hgrad_Lf : ⟪∇ f x, ∇ (taylorGenerator ν u f) x⟫_ℝ = ν * ⟪∇ f x, ∇ (Δ f) x⟫_ℝ +
      (∑ i : Fin 3, ∑ j : Fin 3, velGradMatrix u x j i * ∇ f x i * ∇ f x j) +
      (∑ i : Fin 3, ∑ j : Fin 3, u x j * ∇ f x i *
        fderiv ℝ (fun y ↦ fderiv ℝ f y (single j 1)) x (single i 1)) := by
    have hLf_fn : taylorGenerator ν u f =
        fun y ↦ ν * Δ f y + ∑ j : Fin 3, u y j * fderiv ℝ f y (single j 1) := funext fun y ↦ by
      rw [taylorGenerator_def, PiLp.inner_apply]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single, mul_comm]
    have hsum_d : DifferentiableAt ℝ (fun y ↦ ∑ j : Fin 3, u y j * fderiv ℝ f y (single j 1)) x :=
      DifferentiableAt.fun_sum fun j _ ↦
        (coord_diffAt (hu.differentiable (by norm_num) x) j).mul (hdf_id j)
    have hlap_d : DifferentiableAt ℝ (Δ f) x :=
      (hf.laplacian (m := 2) (by norm_num)).differentiable (by norm_num) x
    rw [add_assoc, PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    rw [grad_apply_eq_fderiv_single (taylorGenerator ν u f) x i, hLf_fn,
      fderiv_fun_add (hlap_d.const_mul ν) hsum_d, add_apply, fderiv_const_mul hlap_d, smul_apply,
      smul_eq_mul, fderiv_sum_mul_single Finset.univ _ _ x
        (fun j _ ↦ coord_diffAt (hu.differentiable (by norm_num) x) j) (fun j _ ↦ hdf_id j) i,
      grad_apply_eq_fderiv_single (Δ f) x i, add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    congr 1; · ring
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [velGradMatrix_apply, ← grad_apply_eq_fderiv_single f x j]; ring
  have hthird_eq : (∑ j : Fin 3, ∑ i : Fin 3, u x j * ∇ f x i *
        fderiv ℝ (fun y ↦ fderiv ℝ f y (single i 1)) x (single j 1)) =
      ∑ i : Fin 3, ∑ j : Fin 3, u x j * ∇ f x i *
        fderiv ℝ (fun y ↦ fderiv ℝ f y (single j 1)) x (single i 1) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [snd_fderiv_symm hf2.contDiffAt j i]
  have hstrain_quad : (∑ i : Fin 3, ∑ j : Fin 3, strainMatrix u x i j * ∇ f x i * ∇ f x j) =
      ∑ i : Fin 3, ∑ j : Fin 3, velGradMatrix u x j i * ∇ f x i * ∇ f x j := by
    simp only [strainMatrix_apply, Fin.sum_univ_three]; ring
  rw [taylorCarreDuChampIter_def, taylorGenerator_def ν u (taylorCarreDuChamp ν u f f) x,
    taylorCarreDuChamp_eq u hf2 hLf_cd2 x, hlap_γ, hlap_grad, hdrift_γ, hgrad_Lf,
    hthird_eq, hstrain_quad]; ring
/-- **Bakry–Émery–Bochner identity for the adjoint generator $L^\star = \nu \Delta - u \cdot
\nabla$.** For a $C^2$ velocity field $u : \mathbb{R}^3 \to \mathbb{R}^3$ and a $C^4$ scalar
function $f : \mathbb{R}^3 \to \mathbb{R}$,
$\Gamma_2^\star(f, f)(x) = \nu^2 |\nabla^2 f(x)|^2 + \nu \sum_{i,j} S^i_j(x) \,
\partial_{x_i} f(x) \, \partial_{x_j} f(x)$, identifying the Bakry–Émery Ricci curvature of
$L^\star$ with the rate-of-strain tensor $S$. -/
theorem taylorAdjointCarreDuChampIter_self_eq {ν : ℝ} {u : Vec3 → Vec3} {f : Vec3 → ℝ}
    (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 4 f) (x : Vec3) :
    taylorAdjointCarreDuChampIter ν u f f x =
      ν ^ 2 * scalarHessianNormSq f x +
        ν * ∑ i : Fin 3, ∑ j : Fin 3, strainMatrix u x i j * ∇ f x i * ∇ f x j := by
  have hneg_S : ∀ i j : Fin 3, strainMatrix (fun y ↦ -u y) x i j = -strainMatrix u x i j :=
    fun i j ↦ by
      simp only [strainMatrix_apply, velGradMatrix_apply, PiLp.neg_apply, fderiv_fun_neg,
        neg_apply]; ring
  rw [taylorAdjointCarreDuChampIter_def, taylorCarreDuChampIter_self_eq hu.neg hf x]
  simp only [hneg_S, neg_mul, Finset.sum_neg_distrib, mul_neg, sub_neg_eq_add]

end TaylorDiffusion

/-! ### 4. Ordered eigenvalues of $S$, dispersion $P$, and $\mathrm{tr}(S^4)$ -/

section StrainSpectrum
/-- Ordered real eigenvalues $a \ge b \ge c$ (indexed by `Fin 3`) of the symmetric rate-of-strain
matrix $S(x)$. -/
def strainEigenvalues (u : Vec3 → Vec3) (x : Vec3) : Fin 3 → ℝ :=
  (isHermitian_strainMatrix u x).eigenvalues₀
lemma strainEigenvalues_def (u : Vec3 → Vec3) (x : Vec3) :
    strainEigenvalues u x = (isHermitian_strainMatrix u x).eigenvalues₀ := rfl
@[simp, grind =] lemma strainEigenvalues_apply (u : Vec3 → Vec3) (x : Vec3) (i : Fin 3) :
    strainEigenvalues u x i = (isHermitian_strainMatrix u x).eigenvalues₀ i := rfl
/-- The eigenvalues $a = \lambda_0, b = \lambda_1, c = \lambda_2$ of $S(x)$ are arranged in
nonincreasing order $a \ge b \ge c$. -/
theorem strainEigenvalues_antitone (u : Vec3 → Vec3) (x : Vec3) :
    Antitone (strainEigenvalues u x) :=
  (isHermitian_strainMatrix u x).eigenvalues₀_antitone
private lemma sum_pow_strainEigenvalues_eq_sum_pow_eigenvalues (u : Vec3 → Vec3) (x : Vec3)
    (k : ℕ) :
    ∑ i : Fin 3, strainEigenvalues u x i ^ k =
      ∑ i : Fin 3, (isHermitian_strainMatrix u x).eigenvalues i ^ k := by
  let e : Fin 3 ≃ Fin (Fintype.card (Fin 3)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  exact (Equiv.sum_comp e fun j ↦ (isHermitian_strainMatrix u x).eigenvalues₀ j ^ k).symm.trans
    (Finset.sum_congr rfl fun _ _ ↦ rfl)
/-- The sum $a + b + c$ of the strain eigenvalues equals the spatial divergence
$\nabla \cdot u(x)$. -/
theorem sum_strainEigenvalues_eq_spatialDiv (u : Vec3 → Vec3) (x : Vec3) :
    ∑ i : Fin 3, strainEigenvalues u x i = spatialDiv u x := by
  have h1 := sum_pow_strainEigenvalues_eq_sum_pow_eigenvalues u x 1
  simp only [pow_one] at h1
  rw [h1, ← strainMatrix_trace_eq_spatialDiv]
  simpa using ((isHermitian_strainMatrix u x).trace_eq_sum_eigenvalues).symm
/-- When $\nabla \cdot u(x) = 0$, the strain eigenvalues satisfy $a + b + c = 0$. -/
theorem sum_strainEigenvalues_eq_zero {u : Vec3 → Vec3} {x : Vec3} (hdiv : spatialDiv u x = 0) :
    ∑ i : Fin 3, strainEigenvalues u x i = 0 :=
  (sum_strainEigenvalues_eq_spatialDiv u x).trans hdiv
private lemma trace_pow_strainMatrix_eq_sum_eigenvalues (u : Vec3 → Vec3) (x : Vec3) (k : ℕ) :
    (strainMatrix u x ^ k).trace = ∑ i : Fin 3, strainEigenvalues u x i ^ k := by
  let hS := isHermitian_strainMatrix u x
  rw [sum_pow_strainEigenvalues_eq_sum_pow_eigenvalues]
  conv_lhs => rw [hS.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp [Matrix.diagonal_pow, Matrix.trace]
/-- The sum of squares $a^2 + b^2 + c^2$ of the strain eigenvalues equals $|S(x)|^2 =
\mathrm{tr}(S(x)^2)$. -/
theorem sum_sq_strainEigenvalues_eq_strainNormSq (u : Vec3 → Vec3) (x : Vec3) :
    ∑ i : Fin 3, strainEigenvalues u x i ^ 2 = strainNormSq u x := by
  rw [strainNormSq_eq_trace_sq, trace_pow_strainMatrix_eq_sum_eigenvalues]
/-- The sum of cubes $a^3 + b^3 + c^3$ of the strain eigenvalues equals $\mathrm{tr}(S(x)^3)$. -/
theorem sum_cube_strainEigenvalues_eq_trace_cube (u : Vec3 → Vec3) (x : Vec3) :
    ∑ i : Fin 3, strainEigenvalues u x i ^ 3 = (strainMatrix u x ^ 3).trace :=
  (trace_pow_strainMatrix_eq_sum_eigenvalues u x 3).symm
/-- When $\nabla \cdot u(x) = 0$, the strain eigenvalues satisfy $a^3 + b^3 + c^3 = 3abc$. -/
theorem sum_cube_strainEigenvalues_eq_three_mul {u : Vec3 → Vec3} {x : Vec3}
    (hdiv : spatialDiv u x = 0) :
    ∑ i : Fin 3, strainEigenvalues u x i ^ 3 =
      3 * (strainEigenvalues u x 0 * strainEigenvalues u x 1 * strainEigenvalues u x 2) := by
  have hsum := sum_strainEigenvalues_eq_zero hdiv
  rw [Fin.sum_univ_three] at hsum ⊢
  rw [show strainEigenvalues u x 2 = -(strainEigenvalues u x 0 + strainEigenvalues u x 1) by
    linarith]; ring
/-- Eigenvalue dispersion $P(x) = \frac{1}{3}((a - b)^2 + (b - c)^2 + (c - a)^2)$ of the
rate-of-strain eigenvalues $a \ge b \ge c$. -/
def strainEigenvalueDispersion (u : Vec3 → Vec3) (x : Vec3) : ℝ :=
  (1 / 3 : ℝ) * ((strainEigenvalues u x 0 - strainEigenvalues u x 1) ^ 2 +
    (strainEigenvalues u x 1 - strainEigenvalues u x 2) ^ 2 +
    (strainEigenvalues u x 2 - strainEigenvalues u x 0) ^ 2)
lemma strainEigenvalueDispersion_def (u : Vec3 → Vec3) (x : Vec3) :
    strainEigenvalueDispersion u x =
      (1 / 3 : ℝ) * ((strainEigenvalues u x 0 - strainEigenvalues u x 1) ^ 2 +
        (strainEigenvalues u x 1 - strainEigenvalues u x 2) ^ 2 +
        (strainEigenvalues u x 2 - strainEigenvalues u x 0) ^ 2) := rfl
@[simp, grind =] lemma strainEigenvalueDispersion_apply (u : Vec3 → Vec3) (x : Vec3) :
    strainEigenvalueDispersion u x =
      (1 / 3 : ℝ) * ((strainEigenvalues u x 0 - strainEigenvalues u x 1) ^ 2 +
        (strainEigenvalues u x 1 - strainEigenvalues u x 2) ^ 2 +
        (strainEigenvalues u x 2 - strainEigenvalues u x 0) ^ 2) := rfl
/-- **Repaired eigenvalue dispersion identity.** When $\nabla \cdot u(x) = 0$, $a + b + c = 0$
gives $(a - b)^2 + (b - c)^2 + (c - a)^2 = 3(a^2 + b^2 + c^2)$, so
$P(x) = |S(x)|^2 = \mathrm{tr}(S(x)^2)$ (with coefficient $1$, rather than $\frac{1}{3}$). -/
theorem strainEigenvalueDispersion_eq_strainNormSq {u : Vec3 → Vec3} {x : Vec3}
    (hdiv : spatialDiv u x = 0) :
    strainEigenvalueDispersion u x = strainNormSq u x := by
  have hsum := sum_strainEigenvalues_eq_zero hdiv
  have hsq := sum_sq_strainEigenvalues_eq_strainNormSq u x
  rw [Fin.sum_univ_three] at hsum hsq
  rw [strainEigenvalueDispersion_def, ← hsq,
    show strainEigenvalues u x 2 = -(strainEigenvalues u x 0 + strainEigenvalues u x 1) by
      linarith]; ring
/-- **Cayley–Hamilton fourth-moment identity for trace-free $3 \times 3$ symmetric strain.** When
$\nabla \cdot u(x) = 0$, $\mathrm{tr}(S(x)^4) = \frac{1}{2}|S(x)|^4$. -/
theorem trace_strainMatrix_pow_four_eq {u : Vec3 → Vec3} {x : Vec3}
    (hdiv : spatialDiv u x = 0) :
    (strainMatrix u x ^ 4).trace = (1 / 2 : ℝ) * strainNormSq u x ^ 2 := by
  have hsum := sum_strainEigenvalues_eq_zero hdiv
  have hsq := sum_sq_strainEigenvalues_eq_strainNormSq u x
  rw [trace_pow_strainMatrix_eq_sum_eigenvalues u x 4, ← hsq]
  rw [Fin.sum_univ_three] at hsum ⊢; rw [Fin.sum_univ_three]
  rw [show strainEigenvalues u x 2 = -(strainEigenvalues u x 0 + strainEigenvalues u x 1) by
    linarith]; ring
/-- Stationary planar hyperbolic-strain velocity field $u(x, t) = (x_0, -x_1, 0)$ on
$\mathbb{R}^3 \times \mathbb{R}$. -/
def hyperbolicStrainVel (x : Vec3) (_t : ℝ) : Vec3 := WithLp.toLp 2 ![x 0, -x 1, 0]
lemma hyperbolicStrainVel_def (x : Vec3) (t : ℝ) :
    hyperbolicStrainVel x t = WithLp.toLp 2 ![x 0, -x 1, 0] := rfl
@[simp, grind =] lemma hyperbolicStrainVel_apply_zero (x : Vec3) (t : ℝ) :
    hyperbolicStrainVel x t 0 = x 0 := rfl
@[simp, grind =] lemma hyperbolicStrainVel_apply_one (x : Vec3) (t : ℝ) :
    hyperbolicStrainVel x t 1 = -x 1 := rfl
@[simp, grind =] lemma hyperbolicStrainVel_apply_two (x : Vec3) (t : ℝ) :
    hyperbolicStrainVel x t 2 = 0 := rfl
/-- Stationary stagnation-point Bernoulli pressure $p(x, t) = -\frac{1}{2}(x_0^2 + x_1^2)$ paired
with `hyperbolicStrainVel`. -/
def hyperbolicStrainPress (x : Vec3) (_t : ℝ) : ℝ := -(1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)
lemma hyperbolicStrainPress_def (x : Vec3) (t : ℝ) :
    hyperbolicStrainPress x t = -(1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := rfl
@[simp, grind =] lemma hyperbolicStrainPress_apply (x : Vec3) (t : ℝ) :
    hyperbolicStrainPress x t = -(1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := rfl
private lemma fderiv_hyperbolicStrainVel (x : Vec3) (t : ℝ) (i j : Fin 3) :
    fderiv ℝ (fun y ↦ hyperbolicStrainVel y t i) x (single j 1) =
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := by
  fin_cases i
  · change fderiv ℝ (fun y : Vec3 ↦ y 0) x (single j 1) = _
    rw [(hasFDerivAt_coord 0 x).fderiv]; fin_cases j <;> simp
  · change fderiv ℝ (fun y : Vec3 ↦ -y 1) x (single j 1) = _
    rw [(hasFDerivAt_coord 1 x).fun_neg.fderiv]; fin_cases j <;> simp
  · dsimp only [Fin.reduceFinMk, Fin.isValue]; fin_cases j <;> simp
/-- For every kinematic viscosity $\nu \in \mathbb{R}$, `(hyperbolicStrainVel,
hyperbolicStrainPress)` is a smooth classical solution of the 3D incompressible Navier–Stokes
equations with unit density $\rho = 1$ on $\mathbb{R}^3 \times \mathbb{R}$. -/
theorem isClassicalNavierStokes3D_hyperbolicStrain (ν : ℝ) :
    IsClassicalNavierStokes3D 1 ν Set.univ hyperbolicStrainVel hyperbolicStrainPress := by
  have hcd : ∀ t : ℝ, ContDiff ℝ 2 (fun x ↦ hyperbolicStrainVel x t) := fun _ ↦ by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact (proj 0 : Vec3 →L[ℝ] ℝ).contDiff
    · exact (proj 1 : Vec3 →L[ℝ] ℝ).contDiff.neg
    · exact contDiff_const
  have hp_cd : ∀ t : ℝ, ContDiff ℝ 2 (fun x ↦ hyperbolicStrainPress x t) := fun _ ↦
    contDiff_const.mul (((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.pow 2).add
      ((proj 1 : Vec3 →L[ℝ] ℝ).contDiff.pow 2))
  have hdiv : ∀ (t : ℝ) (x : Vec3), spatialDiv (fun y ↦ hyperbolicStrainVel y t) x = 0 :=
    fun t x ↦ by
      rw [spatialDiv_apply, Fin.sum_univ_three, fderiv_hyperbolicStrainVel x t 0 0,
        fderiv_hyperbolicStrainVel x t 1 1, fderiv_hyperbolicStrainVel x t 2 2]; norm_num
  have hlap : ∀ (t : ℝ) (x : Vec3), Δ (fun y ↦ hyperbolicStrainVel y t) x = 0 := fun t x ↦ by
    ext i
    have hcd_i : ContDiffAt ℝ 2 (fun y ↦ hyperbolicStrainVel y t i) x :=
      ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp (hcd t)).contDiffAt
    rw [laplacian_vec_coord (hcd t) i, laplacian_eq_sum_fderiv_single hcd_i, Fin.sum_univ_three]
    have hconst : ∀ j : Fin 3,
        (fun z ↦ fderiv ℝ (fun y ↦ hyperbolicStrainVel y t i) z (single j 1)) =
        fun _ ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 :=
      fun j ↦ funext fun z ↦ fderiv_hyperbolicStrainVel z t i j
    rw [hconst 0, hconst 1, hconst 2]; simp
  refine ⟨by norm_num, fun t _ ↦ ⟨hcd t, hdiv t, (hp_cd t).differentiable (by norm_num)⟩,
    fun x t _ ↦ ⟨differentiableAt_const _, ?_⟩⟩
  rw [show deriv (fun s ↦ hyperbolicStrainVel x s) t = 0 from deriv_const t _, zero_add, hlap t x,
    smul_zero, sub_zero, inv_one, one_smul]
  have hphd := (((hasFDerivAt_coord 0 x).pow 2).fun_add
    ((hasFDerivAt_coord 1 x).pow 2)).const_mul (-(1 / 2 : ℝ))
  ext i
  rw [spatialConvection_coord_sum, PiLp.neg_apply, grad_apply_eq_fderiv_single,
    show (fun y ↦ hyperbolicStrainPress y t) = fun y ↦ -(1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) from rfl,
    hphd.fderiv, Fin.sum_univ_three]
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue]
    rw [fderiv_hyperbolicStrainVel x t 0 0, fderiv_hyperbolicStrainVel x t 0 1,
      fderiv_hyperbolicStrainVel x t 0 2]; simp
  · dsimp only [Fin.mk_one, Fin.isValue]
    rw [fderiv_hyperbolicStrainVel x t 1 0, fderiv_hyperbolicStrainVel x t 1 1,
      fderiv_hyperbolicStrainVel x t 1 2]; simp
  · dsimp only [Fin.reduceFinMk, Fin.isValue]
    rw [fderiv_hyperbolicStrainVel x t 2 0, fderiv_hyperbolicStrainVel x t 2 1,
      fderiv_hyperbolicStrainVel x t 2 2]; simp
/-- **Refutation of $P = \frac{1}{3}\,\mathrm{tr}\,S^2$.** On the stationary hyperbolic-strain
Navier–Stokes solution `hyperbolicStrainVel` at the origin, $S(0) = \mathrm{diag}(1, -1, 0)$ has
$|S(0)|^2 = 2$ and $P(0) = 2 \ne \frac{2}{3} = \frac{1}{3}|S(0)|^2$. -/
theorem hyperbolicStrain_refutes_dispersion_one_third :
    strainEigenvalueDispersion (fun y ↦ hyperbolicStrainVel y 0) 0 ≠
      (1 / 3 : ℝ) * strainNormSq (fun y ↦ hyperbolicStrainVel y 0) 0 := by
  have hdiv : spatialDiv (fun y ↦ hyperbolicStrainVel y 0) 0 = 0 :=
    (isClassicalNavierStokes3D_hyperbolicStrain 1).spatialDiv_eq_zero (mem_univ 0) 0
  rw [strainEigenvalueDispersion_eq_strainNormSq hdiv]
  have hnorm : strainNormSq (fun y ↦ hyperbolicStrainVel y 0) 0 = 2 := by
    rw [strainNormSq_def]
    simp only [Fin.sum_univ_three, Fin.isValue, strainMatrix_apply, velGradMatrix_apply,
      fderiv_hyperbolicStrainVel]; norm_num
  rw [hnorm]; norm_num

end StrainSpectrum

end Papers.arxiv_2101_00375
end
