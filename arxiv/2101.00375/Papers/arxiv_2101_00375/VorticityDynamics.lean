module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiawei Li and Zhongmin Qian, "The vortex dynamics in incompressible viscous turbulent flows",
arXiv:2101.00375 (v1), https://arxiv.org/abs/2101.00375. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2101_00375.FluidVariables

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Dynamical Evolution PDEs for Vorticity, Energy, Enstrophy, and Rate-of-Strain
Dynamical evolution equations under the adjoint Taylor diffusion operator $\partial_t - L^\star$
for three-dimensional incompressible viscous flows from Section 2 (lines 245–321) of Jiawei Li and
Zhongmin Qian, *"The vortex dynamics in incompressible viscous turbulent flows"*
(`arXiv:2101.00375v2`), proved under standard Lean axioms.

## Main declarations
* `vorticity_sub_taylorAdjoint_eq` — vorticity transport $(\partial_t - L^\star)\omega = S\omega$
  (Eq. `eq:ns-f-1`).
* `vel_norm_sq_sub_taylorAdjoint_eq`, `vel_norm_sq_sub_taylorAdjoint_eq_convection`,
  `viscousSinShearVel3D_refutes_literal_eng_balance` — repaired kinetic energy evolution
  $(\partial_t - L^\star)|u|^2 = -2\nu|\omega|^2 + 2\nu\nabla\cdot(u\times\omega) - \nu\Delta|u|^2
  - 2\rho^{-1}\nabla\cdot(pu)$ (Eq. `eng-balance`) and counterexample to the literal formula.
* `half_vorticity_norm_sq_sub_taylorAdjoint_eq` — enstrophy transport
  $(\partial_t - L^\star)\frac{1}{2}|\omega|^2 = \omega \cdot S\omega - \nu|\nabla\omega|^2$
  (Eq. `enstropy 1`).
* `strainMatrix_sub_taylorAdjoint_eq` — Riccati-type evolution of the rate-of-strain tensor
  $(\partial_t - L^\star)S^i_j = -(S^2)^i_j + \frac{1}{4}(\delta_{ij}|\omega|^2 - \omega^i\omega^j)
  - \rho^{-1}\partial_{x_i}\partial_{x_j} p$ (Eq. `ric-evo 1`).
* `strainNormSq_sub_taylorAdjoint_eq`, `strainNormSq_sub_taylorAdjoint_eq_div`,
  `harmonicCubic_refutes_literal_trs2_eq` — evolution of $\mathrm{tr}(S^2) = |S|^2$
  (Eq. `evo-2`) and repaired divergence-collected form (Eq. `trs2-eq`) with counterexample.
* `trace_strain_cube_sub_taylorAdjoint_eq`,
  `hyperbolicStrain_refutes_literal_trace_strain_cube_evol` — repaired cubic strain trace
  evolution with $-\frac{3}{2}|S|^4$ (line 319) and counterexample to $-3|S|^4$.

## Source correspondence
* Section 2, Eq. (`eq:ns-f-1`), line 249 — `vorticity_sub_taylorAdjoint_eq`.
* Section 2, Eq. (`eng-balance`), line 255 — `vel_norm_sq_sub_taylorAdjoint_eq`,
  `vel_norm_sq_sub_taylorAdjoint_eq_convection`, `viscousSinShearVel3D_refutes_literal_eng_balance`.
* Section 2, Eq. (`enstropy 1`), line 263 — `half_vorticity_norm_sq_sub_taylorAdjoint_eq`.
* Section 2, Eq. (`ric-evo 1`), line 275 — `strainMatrix_sub_taylorAdjoint_eq`.
* Section 2, Eq. (`evo-2`), line 279 — `strainNormSq_sub_taylorAdjoint_eq`.
* Section 2, Eq. (`trs2-eq`), lines 290–293 — `strainNormSq_sub_taylorAdjoint_eq_div`,
  `harmonicCubic_refutes_literal_trs2_eq`.
* Section 2, line 319 — `trace_strain_cube_sub_taylorAdjoint_eq`,
  `hyperbolicStrain_refutes_literal_trace_strain_cube_evol`.

## Formalization Notes
* Section 2, Eq. (`eng-balance`), line 255 writes
  $(\partial_t - L^\star)|u|^2 = -\nu|\omega|^2 + \nu\nabla\cdot(u\times\omega) - 2\nabla\cdot(pu)$.
  Expanding $\partial_t |u|^2 - (\nu\Delta|u|^2 - u\cdot\nabla|u|^2)$ via the Lamb identity and
  $\nabla\cdot(u\times\omega) = |\omega|^2 + u\cdot\Delta u$ yields
  $(\partial_t - L^\star)|u|^2 = -2\nu|\omega|^2 + 2\nu\nabla\cdot(u\times\omega) - \nu\Delta|u|^2
  - 2\rho^{-1}\nabla\cdot(pu)$ (`vel_norm_sq_sub_taylorAdjoint_eq`). The viscous sinusoidal shear
  flow `viscousSinShearVel3D 1` at $(0, 0)$ witnesses the discrepancy with LHS $= -2 \ne 0$
  (`viscousSinShearVel3D_refutes_literal_eng_balance`).
* Section 2, Eq. (`trs2-eq`), lines 290–293 carries over the $\frac{1}{2}$ factor from Eq. (`tr3`)
  into $-\nabla\cdot[2u\cdot\nabla(u\cdot\nabla u) - (\nabla\cdot(u\cdot\nabla u))u]$; using the
  repaired $\frac{3}{2}$ coefficient gives coefficient $3$ on
  $(\nabla\cdot(u\cdot\nabla u))u$ (`strainNormSq_sub_taylorAdjoint_eq_div`), as witnessed on
  `(harmonicCubicVel, harmonicCubicPress)` at $((1, 0, 0), 0)$
  (`harmonicCubic_refutes_literal_trs2_eq`).
* Section 2, line 319 writes $-3|S|^4$ in $(\partial_t - L^\star)\mathrm{tr}(S^3)$ by substituting
  $|S|^4$ instead of $\mathrm{tr}(S^4) = \frac{1}{2}|S|^4$ into $-3\,\mathrm{tr}(S^4)$, whereas the
  exact coefficient is $-\frac{3}{2}$ (`trace_strain_cube_sub_taylorAdjoint_eq`), as witnessed on
  `hyperbolicStrainVel` at $(0, 0)$ where LHS $= 0 \ne -6$
  (`hyperbolicStrain_refutes_literal_trace_strain_cube_evol`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2101_00375

open EuclideanSpace IncompressibleNavierStokes InnerProductSpace PaperLib.PDE Set TauCeti.PDE
open scoped ContDiff Gradient Laplacian Matrix RealInnerProductSpace Topology

/-! ### Private calculus, adjoint, and space-time commutation helpers -/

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

private lemma laplacian_vec_coord {F : Vec3 → Vec3} {x : Vec3} (hF : ContDiff ℝ 2 F) (i : Fin 3) :
    Δ F x i = Δ (fun y ↦ F y i) x :=
  ((hF.contDiffAt (x := x)).laplacian_CLM_comp_left (l := (proj i : Vec3 →L[ℝ] ℝ))).symm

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

private lemma taylorAdjoint_const_mul (ν : ℝ) (u : Vec3 → Vec3) {f : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    taylorAdjoint ν u (fun y ↦ c * f y) x = c * taylorAdjoint ν u f x := by
  have hlap : Δ (fun y ↦ c * f y) x = c * Δ f x := by
    rw [contDiffAt_const.laplacian_fun_mul hf,
      show ∇ (fun _ : Vec3 ↦ c) x = 0 by simp [gradient],
      show Δ (fun _ : Vec3 ↦ c) x = 0 by rw [TauCeti.laplacian_eq_traceL, fderiv_fun_const]; simp,
      inner_zero_left, mul_zero, add_zero, mul_zero, add_zero]
  have hgrad : ⟪u x, ∇ (fun y ↦ c * f y) x⟫_ℝ = c * ⟪u x, ∇ f x⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single]
    have hhd : HasFDerivAt (fun y ↦ c * f y) (c • fderiv ℝ f x) x :=
      (hf.differentiableAt (by norm_num)).hasFDerivAt.const_mul c
    rw [hhd.fderiv, smul_apply, smul_eq_mul]; ring
  rw [taylorAdjoint_def, taylorAdjoint_def, hlap, hgrad]; ring

private lemma taylorAdjoint_sum {ι : Type*} (ν : ℝ) (u : Vec3 → Vec3) (s : Finset ι)
    (f : ι → Vec3 → ℝ) {x : Vec3} (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    taylorAdjoint ν u (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, taylorAdjoint ν u (f i) x := by
  have hdiff_ev : ∀ᶠ z in 𝓝 x, ∀ i ∈ s, DifferentiableAt ℝ (f i) z := by
    have hall : ∀ᶠ z in 𝓝 x, ∀ i ∈ s, ContDiffAt ℝ 2 (f i) z :=
      (Filter.eventually_all_finset s).mpr fun i hi ↦ (hf i hi).eventually (by simp)
    exact hall.mono fun z hz i hi ↦ (hz i hi).differentiableAt (by norm_num)
  have hfd_ev : fderiv ℝ (fun y ↦ ∑ i ∈ s, f i y) =ᶠ[𝓝 x] fun y ↦ ∑ i ∈ s, fderiv ℝ (f i) y :=
    hdiff_ev.mono fun z hz ↦ fderiv_fun_sum hz
  have hfd2_diff : ∀ i ∈ s, DifferentiableAt ℝ (fderiv ℝ (f i)) x := fun i hi ↦
    ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlap : Δ (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, Δ (f i) x := by
    rw [TauCeti.laplacian_eq_traceL, hfd_ev.fderiv_eq, fderiv_fun_sum hfd2_diff, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (TauCeti.laplacian_eq_traceL (f i) x).symm
  have hgrad : ⟪u x, ∇ (fun y ↦ ∑ i ∈ s, f i y) x⟫_ℝ = ∑ i ∈ s, ⟪u x, ∇ (f i) x⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single,
      fderiv_fun_sum fun j hj ↦ (hf j hj).differentiableAt (by norm_num),
      FunLike.coe_sum, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single]
  rw [taylorAdjoint_def, hlap, hgrad, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (taylorAdjoint_def ν u (f i) x).symm

private lemma taylorAdjoint_sq (ν : ℝ) (u : Vec3 → Vec3) {f : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) :
    taylorAdjoint ν u (fun y ↦ f y ^ 2) x =
      2 * f x * taylorAdjoint ν u f x +
        2 * ν * ∑ k : Fin 3, (fderiv ℝ f x (single k 1)) ^ 2 := by
  have hlap : Δ (fun y ↦ f y ^ 2) x =
      2 * f x * Δ f x + 2 * ∑ k : Fin 3, (fderiv ℝ f x (single k 1)) ^ 2 := by
    rw [show (fun y ↦ f y ^ 2) = fun y ↦ f y * f y from funext fun y ↦ sq (f y),
      hf.laplacian_fun_mul hf, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single, ← sq]; ring
  have hgrad : ⟪u x, ∇ (fun y ↦ f y ^ 2) x⟫_ℝ = 2 * f x * ⟪u x, ∇ f x⟫_ℝ := by
    have hhd : HasFDerivAt (fun y ↦ f y ^ 2) ((2 * f x) • fderiv ℝ f x) x := by
      simpa [nsmul_eq_mul, mul_comm, mul_assoc] using
        ((hf.differentiableAt (by norm_num)).hasFDerivAt.pow 2)
    rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single]
    rw [hhd.fderiv, smul_apply, smul_eq_mul]; ring
  rw [taylorAdjoint_def, taylorAdjoint_def, hlap, hgrad]; ring

private lemma taylorAdjoint_mul_three (ν : ℝ) (u : Vec3 → Vec3) {f g h : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    taylorAdjoint ν u (fun y ↦ f y * g y * h y) x =
      taylorAdjoint ν u f x * g x * h x +
        f x * taylorAdjoint ν u g x * h x +
        f x * g x * taylorAdjoint ν u h x +
        2 * ν * ∑ l : Fin 3,
          (fderiv ℝ f x (single l 1) * fderiv ℝ g x (single l 1) * h x +
            fderiv ℝ g x (single l 1) * fderiv ℝ h x (single l 1) * f x +
            fderiv ℝ h x (single l 1) * fderiv ℝ f x (single l 1) * g x) := by
  have hdf := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hdg := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hdh := (hh.differentiableAt (by norm_num)).hasFDerivAt
  have hfg_fd : fderiv ℝ (fun y ↦ f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    (hdf.mul hdg).fderiv
  have hinner_fgh : ⟪∇ (fun y ↦ f y * g y) x, ∇ h x⟫_ℝ =
      ∑ l : Fin 3, (f x * fderiv ℝ g x (single l 1) * fderiv ℝ h x (single l 1) +
        g x * fderiv ℝ f x (single l 1) * fderiv ℝ h x (single l 1)) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single, hfg_fd, add_apply,
      smul_apply, smul_eq_mul]; ring
  have hinner_fg : ⟪∇ f x, ∇ g x⟫_ℝ =
      ∑ l : Fin 3, fderiv ℝ f x (single l 1) * fderiv ℝ g x (single l 1) := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single]; ring
  have hlap : Δ (fun y ↦ f y * g y * h y) x =
      Δ f x * g x * h x + f x * Δ g x * h x + f x * g x * Δ h x +
        2 * ∑ l : Fin 3,
          (fderiv ℝ f x (single l 1) * fderiv ℝ g x (single l 1) * h x +
            fderiv ℝ g x (single l 1) * fderiv ℝ h x (single l 1) * f x +
            fderiv ℝ h x (single l 1) * fderiv ℝ f x (single l 1) * g x) := by
    rw [(hf.mul hg).laplacian_fun_mul hh, hf.laplacian_fun_mul hg, hinner_fgh, hinner_fg,
      mul_add, mul_add]
    simp_rw [Finset.mul_sum]
    have hsum : (∑ l : Fin 3, 2 * (f x * fderiv ℝ g x (single l 1) * fderiv ℝ h x (single l 1) +
          g x * fderiv ℝ f x (single l 1) * fderiv ℝ h x (single l 1))) +
        ∑ l : Fin 3, h x * (2 * (fderiv ℝ f x (single l 1) * fderiv ℝ g x (single l 1))) =
        ∑ l : Fin 3, 2 * (fderiv ℝ f x (single l 1) * fderiv ℝ g x (single l 1) * h x +
          fderiv ℝ g x (single l 1) * fderiv ℝ h x (single l 1) * f x +
          fderiv ℝ h x (single l 1) * fderiv ℝ f x (single l 1) * g x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    linarith
  have hgrad : ⟪u x, ∇ (fun y ↦ f y * g y * h y) x⟫_ℝ =
      ⟪u x, ∇ f x⟫_ℝ * g x * h x + f x * ⟪u x, ∇ g x⟫_ℝ * h x + f x * g x * ⟪u x, ∇ h x⟫_ℝ := by
    have hfd3 := ((hdf.fun_mul hdg).fun_mul hdh).fderiv
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
      Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single, hfd3,
      add_apply, smul_apply, smul_eq_mul]; ring
  rw [taylorAdjoint_def, taylorAdjoint_def, taylorAdjoint_def, taylorAdjoint_def, hlap, hgrad]
  ring

private lemma hasDerivAt_vec3_coord {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : Fin 3) : HasDerivAt (fun s ↦ f s i) (f' i) t :=
  (proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_norm_sq_vec3 {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * ⟪f t, f'⟫_ℝ) t := by
  have hfn : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ ∑ i : Fin 3, (f s i) ^ 2 :=
    funext fun s ↦ norm_sq_vec3_eq_sum (f s)
  have hhd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hasDerivAt_vec3_coord hf i).pow 2
  rw [hfn, PiLp.inner_apply, Finset.mul_sum]
  convert hhd using 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, Nat.add_one_sub_one, pow_one]; ring

private lemma hasDerivAt_fderiv_coord_single {u : Vec3 → ℝ → Vec3} {x : Vec3} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) (k i : Fin 3) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun y ↦ u y s k) x (single i 1))
      (fderiv ℝ (fun y ↦ deriv (fun s ↦ u y s) t k) x (single i 1)) t := by
  let g : Vec3 × ℝ → ℝ := fun w ↦ Function.uncurry u w k
  let ei : Vec3 × ℝ := (single i (1 : ℝ), (0 : ℝ))
  let et : Vec3 × ℝ := ((0 : Vec3), (1 : ℝ))
  have hg : ContDiffAt ℝ 2 g (x, t) := (proj k : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp (x, t) hu
  have hg_ev : ∀ᶠ w in 𝓝 (x, t), DifferentiableAt ℝ (Function.uncurry u) w :=
    (hu.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt (by norm_num)
  have hgs_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ g (x, s) :=
    ((continuousAt_const.prodMk continuousAt_id).eventually hg_ev).mono fun s hs ↦
      (proj k : Vec3 →L[ℝ] ℝ).differentiableAt.comp (x, s) hs
  have hgy_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (Function.uncurry u) (y, t) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hg_ev
  have hfg' : DifferentiableAt ℝ (fderiv ℝ g) (x, t) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have htime_eq : (fun s ↦ fderiv ℝ (fun y ↦ u y s k) x (single i 1)) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ g (x, s) ei :=
    hgs_ev.mono fun s hs ↦ by
      have hcomp := hs.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s)
      have hfn : g ∘ (fun y : Vec3 ↦ (y, s)) = fun y : Vec3 ↦ u y s k := rfl
      rw [hfn] at hcomp; dsimp only; rw [hcomp.fderiv]; rfl
  have hhd_rhs : HasDerivAt (fun s ↦ fderiv ℝ g (x, s) ei)
      (fderiv ℝ (fderiv ℝ g) (x, t) et ei) t := by
    have h2 : HasDerivAt (fun s : ℝ ↦ (x, s)) et t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have h3 := (hfg'.hasFDerivAt.clm_apply (hasFDerivAt_const ei (x, t))).comp_hasDerivAt t h2
    have hfn : (fun w ↦ fderiv ℝ g w ei) ∘ (fun s : ℝ ↦ (x, s)) =
        fun s ↦ fderiv ℝ g (x, s) ei := rfl
    rw [hfn] at h3; simpa using h3
  have hspace_eq : (fun y ↦ deriv (fun s ↦ u y s) t k) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ g (y, t) et :=
    hgy_ev.mono fun y hy ↦ by
      dsimp only
      have hcurve : HasDerivAt (fun s : ℝ ↦ (y, s)) et t :=
        (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
      have hu_y : HasDerivAt (fun s ↦ u y s) (fderiv ℝ (Function.uncurry u) (y, t) et) t :=
        hy.hasFDerivAt.comp_hasDerivAt t hcurve
      have hg_y : HasDerivAt (fun s ↦ g (y, s)) (fderiv ℝ g (y, t) et) t :=
        ((proj k : Vec3 →L[ℝ] ℝ).differentiableAt.comp (y, t) hy).hasFDerivAt.comp_hasDerivAt
          t hcurve
      have hproj : HasDerivAt (fun s ↦ u y s k)
          ((proj k : Vec3 →L[ℝ] ℝ) (fderiv ℝ (Function.uncurry u) (y, t) et)) t :=
        (proj k : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hu_y
      rw [hu_y.deriv]; exact hproj.unique hg_y
  have hfderiv_y : fderiv ℝ (fun y ↦ deriv (fun s ↦ u y s) t k) x (single i 1) =
      fderiv ℝ (fderiv ℝ g) (x, t) ei et := by
    rw [hspace_eq.fderiv_eq]
    have hcomp := (hfg'.hasFDerivAt.clm_apply (hasFDerivAt_const et (x, t))).comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
    have hfn : (fun w ↦ fderiv ℝ g w et) ∘ (fun y : Vec3 ↦ (y, t)) =
        fun y : Vec3 ↦ fderiv ℝ g (y, t) et := rfl
    rw [hfn] at hcomp; rw [hcomp.fderiv]; simp [ei, et]
  rw [hfderiv_y, ← hg.isSymmSndFDerivAt (by simp) et ei]
  exact hhd_rhs.congr_of_eventuallyEq htime_eq

private lemma hasDerivAt_vecCurl_coord {u : Vec3 → ℝ → Vec3} {x : Vec3} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) (m : Fin 3) :
    HasDerivAt (fun s ↦ vecCurl (fun y ↦ u y s) x m)
      (vecCurl (fun y ↦ deriv (fun s ↦ u y s) t) x m) t := by
  simpa only [vecCurl_apply] using
    (hasDerivAt_fderiv_coord_single hu (curlIndexPair m).2 (curlIndexPair m).1).fun_sub
      (hasDerivAt_fderiv_coord_single hu (curlIndexPair m).1 (curlIndexPair m).2)

private lemma hasDerivAt_strainMatrix {u : Vec3 → ℝ → Vec3} {x : Vec3} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) (i j : Fin 3) :
    HasDerivAt (fun s ↦ strainMatrix (fun y ↦ u y s) x i j)
      ((1 / 2 : ℝ) * (fderiv ℝ (fun y ↦ deriv (fun s ↦ u y s) t i) x (single j 1) +
        fderiv ℝ (fun y ↦ deriv (fun s ↦ u y s) t j) x (single i 1))) t := by
  simpa only [strainMatrix_apply, velGradMatrix_apply] using
    ((hasDerivAt_fderiv_coord_single hu i j).fun_add
      (hasDerivAt_fderiv_coord_single hu j i)).const_mul (1 / 2 : ℝ)

/-! ### 1. Vorticity transport equation (`eq:ns-f-1`) -/

section VorticityTransport

/-- **Vorticity evolution equation under $\partial_t - L^\star$ (Eq. `eq:ns-f-1`, line 249).** For a
classical 3D incompressible Navier–Stokes solution $(u, p)$ with $C^3$ spatial velocity slice,
$C^2$ pressure slice, and joint $C^2$ regularity at $(x, t)$, each component $i \in \{0, 1, 2\}$ of
the vorticity $\omega = \nabla \times u$ satisfies
$(\partial_t - L^\star)\omega^i(x, t) = (S(x, t)\omega(x, t))^i$. -/
theorem vorticity_sub_taylorAdjoint_eq
    {ρ ν : ℝ} {I : Set ℝ} {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u p) {x : Vec3} {t : ℝ} (ht : t ∈ I)
    (hu_space : ContDiff ℝ 3 (fun y ↦ u y t)) (hp_space : ContDiff ℝ 2 (fun y ↦ p y t))
    (hu_joint : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) (i : Fin 3) :
    deriv (fun s ↦ vecCurl (fun y ↦ u y s) x i) t -
      taylorAdjoint ν (fun y ↦ u y t) (fun y ↦ vecCurl (fun z ↦ u z t) y i) x =
    matVec3 (strainMatrix (fun y ↦ u y t) x) (vecCurl (fun y ↦ u y t) x) i := by
  let u₀ : Vec3 → Vec3 := fun y ↦ u y t
  let ω₀ : Vec3 → Vec3 := vecCurl u₀
  have hvort := congr_arg (fun v : Vec3 ↦ v i)
    (vorticity_equation_three hns ht hu_space hp_space hu_joint)
  have hsum_curl := HasDerivAt.fun_sum (u := Finset.univ) fun m _ ↦
    (hasDerivAt_vecCurl_coord hu_joint m).smul_const (single m (1 : ℝ))
  have hlhs_fn : (fun s ↦ ∑ m : Fin 3, vecCurl (fun y ↦ u y s) x m • single m (1 : ℝ)) =
      fun s ↦ vecCurl (fun y ↦ u y s) x := by ext s m; simp [Pi.single_apply]
  have hrhs_vec : (∑ m : Fin 3, vecCurl (fun y ↦ deriv (fun s ↦ u y s) t) x m •
      single m (1 : ℝ)) = vecCurl (fun y ↦ deriv (fun s ↦ u y s) t) x := by
    ext m; simp [Pi.single_apply]
  rw [hlhs_fn, hrhs_vec] at hsum_curl
  have hdt_i : deriv (fun s ↦ vecCurl (fun y ↦ u y s) x i) t =
      (deriv (fun s ↦ vecCurl (fun y ↦ u y s) x) t) i := by
    rw [(hasDerivAt_vecCurl_coord hu_joint i).deriv, hsum_curl.deriv]
  have hconv_stretch : spatialConvection ω₀ u₀ x i =
      matVec3 (strainMatrix u₀ x) (ω₀ x) i := by
    rw [← matVec3_velGradMatrix_vecCurl u₀ x, matVec3_apply, spatialConvection_coord_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [velGradMatrix_apply]; ring
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hvort
  dsimp only [u₀, ω₀] at hconv_stretch
  rw [hdt_i, taylorAdjoint_def, ← laplacian_vec_coord (hu_space.vecCurl (by norm_num)) i,
    ← spatialConvection_apply (fun y ↦ u y t) (vecCurl (fun y ↦ u y t)) x i, ← hconv_stretch]
  linarith

end VorticityTransport

/-! ### 2. Kinetic energy balance (`eng-balance`) and counterexample -/

section EnergyBalance

/-- **Repaired kinetic energy balance under $\partial_t - L^\star$ (Eq. `eng-balance`, line 255).**
For any classical 3D incompressible Navier–Stokes solution $(u, p)$ on $\mathbb{R}^3 \times I$,
$(\partial_t - L^\star)\|u(x, t)\|^2 = -2\nu\|\omega(x, t)\|^2
+ 2\nu\nabla\cdot(u\times\omega)(x, t) - \nu\Delta(\|u(\cdot, t)\|^2)(x)
- 2\rho^{-1}\nabla\cdot(p u)(x, t)$. -/
theorem vel_norm_sq_sub_taylorAdjoint_eq
    {ρ ν : ℝ} {I : Set ℝ} {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u p) {x : Vec3} {t : ℝ} (ht : t ∈ I) :
    deriv (fun s ↦ ‖u x s‖ ^ 2) t -
      taylorAdjoint ν (fun y ↦ u y t) (fun y ↦ ‖u y t‖ ^ 2) x =
    -2 * ν * ‖vecCurl (fun y ↦ u y t) x‖ ^ 2 +
      2 * ν * spatialDiv (fun y ↦ crossProduct3D (u y t) (vecCurl (fun z ↦ u z t) y)) x -
      ν * Δ (fun y ↦ ‖u y t‖ ^ 2) x -
      2 * ρ⁻¹ * spatialDiv (fun y ↦ p y t • u y t) x := by
  let u₀ : Vec3 → Vec3 := fun y ↦ u y t
  let p₀ : Vec3 → ℝ := fun y ↦ p y t
  have hu2 : ContDiff ℝ 2 u₀ := hns.contDiff_space ht
  have hdiv : ∀ y, spatialDiv u₀ y = 0 := hns.spatialDiv_eq_zero ht
  have hp : Differentiable ℝ p₀ := hns.differentiable_pressure ht
  have hdt_norm : deriv (fun s ↦ ‖u x s‖ ^ 2) t =
      2 * ⟪u₀ x, deriv (fun s ↦ u x s) t⟫_ℝ :=
    (hasDerivAt_norm_sq_vec3 (hns.differentiableAt_time x ht).hasDerivAt).deriv
  have hmom : deriv (fun s ↦ u x s) t =
      -spatialConvection u₀ u₀ x + ν • Δ u₀ x - ρ⁻¹ • ∇ p₀ x := by
    have hm := hns.momentum_eq x ht
    ext i; have hi := congr_arg (fun v : Vec3 ↦ v i) hm
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul] at hi ⊢; linarith
  have hlamb : ⟪u₀ x, spatialConvection u₀ u₀ x⟫_ℝ =
      (1 / 2 : ℝ) * ⟪u₀ x, ∇ (fun y ↦ ‖u₀ y‖ ^ 2) x⟫_ℝ := by
    rw [spatialConvection_self_eq_half_gradient_norm_sq_sub_cross (hu2.of_le (by norm_num)) x,
      inner_sub_right, inner_smul_right, inner_crossProduct3D_left, sub_zero]
  have hcross := spatialDiv_crossProduct3D_vecCurl_eq hu2 hdiv x
  have hdiv_pu : spatialDiv (fun y ↦ p₀ y • u₀ y) x = ⟪u₀ x, ∇ p₀ x⟫_ℝ := by
    rw [spatialDiv_smul (hp x) (hu2.differentiable (by norm_num) x), hdiv x, mul_zero, add_zero]
  rw [hdt_norm, hmom, inner_sub_right, inner_add_right, inner_neg_right, inner_smul_right,
    inner_smul_right, hlamb, taylorAdjoint_def, hdiv_pu]
  dsimp only [u₀, p₀] at hcross ⊢
  rw [hcross]
  ring

/-- **Convective divergence form of the kinetic energy balance.** Equivalently,
$(\partial_t - L^\star)\|u(x, t)\|^2 = -2\nu\|\omega(x, t)\|^2 - 2\nu\nabla\cdot((u\cdot\nabla)u)
(x, t) - 2\rho^{-1}\nabla\cdot(p u)(x, t)$. -/
theorem vel_norm_sq_sub_taylorAdjoint_eq_convection
    {ρ ν : ℝ} {I : Set ℝ} {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u p) {x : Vec3} {t : ℝ} (ht : t ∈ I) :
    deriv (fun s ↦ ‖u x s‖ ^ 2) t -
      taylorAdjoint ν (fun y ↦ u y t) (fun y ↦ ‖u y t‖ ^ 2) x =
    -2 * ν * ‖vecCurl (fun y ↦ u y t) x‖ ^ 2 -
      2 * ν * spatialDiv (spatialConvection (fun y ↦ u y t) (fun y ↦ u y t)) x -
      2 * ρ⁻¹ * spatialDiv (fun y ↦ p y t • u y t) x := by
  let u₀ : Vec3 → Vec3 := fun y ↦ u y t
  have hu2 : ContDiff ℝ 2 u₀ := hns.contDiff_space ht
  have hdiv : ∀ y, spatialDiv u₀ y = 0 := hns.spatialDiv_eq_zero ht
  let b := basisFun (Fin 3) ℝ
  have hlap_norm : Δ (fun y ↦ ‖u₀ y‖ ^ 2) x =
      2 * vecFieldGradNormSq u₀ x + 2 * ⟪u₀ x, Δ u₀ x⟫_ℝ := by
    rw [(hu2.contDiffAt (x := x)).laplacian_norm_sq b]
    congr 1; congr 1; rw [vecFieldGradNormSq_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show b k = single k (1 : ℝ) by simp [b], norm_sq_vec3_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun y ↦ u₀ y i) = (proj i : Vec3 →L[ℝ] ℝ) ∘ u₀ from rfl,
      fderiv_comp x (proj i : Vec3 →L[ℝ] ℝ).differentiableAt (hu2.differentiable (by norm_num) x),
      (proj i : Vec3 →L[ℝ] ℝ).fderiv]; rfl
  have hcross := spatialDiv_crossProduct3D_vecCurl_eq hu2 hdiv x
  have hgrad_sq := vecFieldGradNormSq_eq_vorticity_sq_add_trace u₀ x
  have htr_conv := trace_velGradMatrix_sq_eq_spatialDiv_convection hu2 hdiv x
  dsimp only [u₀] at hlap_norm hcross hgrad_sq htr_conv
  rw [vel_norm_sq_sub_taylorAdjoint_eq hns ht, hlap_norm, hcross, hgrad_sq, htr_conv]
  ring

/-- **Refutation of the literal Eq. (`eng-balance`) on line 255.** On the viscous sinusoidal shear
flow `viscousSinShearVel3D 1` with zero pressure, $\rho = 1$, and $\nu = 1$, at $(x, t) = (0, 0)$
the left-hand side $(\partial_t - L^\star)\|u\|^2$ equals $-2$, whereas the paper's literal
right-hand side $-\nu\|\omega\|^2 + \nu\nabla\cdot(u\times\omega) - 2\nabla\cdot(pu)$ equals $0$. -/
theorem viscousSinShearVel3D_refutes_literal_eng_balance :
    let u := viscousSinShearVel3D 1
    let p : Vec3 → ℝ → ℝ := fun _ _ ↦ 0
    let x : Vec3 := 0
    let t : ℝ := 0
    deriv (fun s ↦ ‖u x s‖ ^ 2) t - taylorAdjoint 1 (fun y ↦ u y t) (fun y ↦ ‖u y t‖ ^ 2) x ≠
      -1 * ‖vecCurl (fun y ↦ u y t) x‖ ^ 2 +
        1 * spatialDiv (fun y ↦ crossProduct3D (u y t) (vecCurl (fun z ↦ u z t) y)) x -
        2 * (1 : ℝ)⁻¹ * spatialDiv (fun y ↦ p y t • u y t) x := by
  intro u p x t heq
  have hns : IsClassicalNavierStokes3D 1 1 Set.univ u p :=
    isClassicalNavierStokes3D_viscousSinShearVel3D zero_lt_one 1 Set.univ
  have htrue := vel_norm_sq_sub_taylorAdjoint_eq hns (x := x) (Set.mem_univ t)
  have hcross := spatialDiv_crossProduct3D_vecCurl_eq (hns.contDiff_space (Set.mem_univ t))
    (hns.spatialDiv_eq_zero (Set.mem_univ t)) x
  have hu0 : u x t = 0 := by
    ext i; fin_cases i <;> simp [u, x, t]
  have hnorm_fn : (fun y : Vec3 ↦ ‖u y t‖ ^ 2) = fun y ↦ Real.sin (y 0) ^ 2 := by
    ext y; rw [norm_sq_vec3_eq_sum, Fin.sum_univ_three]
    simp [u, t]
  have hcd_sin : ContDiff ℝ 2 (fun y : Vec3 ↦ Real.sin (y 0) ^ 2) :=
    (Real.contDiff_sin.comp (proj 0 : Vec3 →L[ℝ] ℝ).contDiff).pow 2
  have hd1 : ∀ j : Fin 3, (fun y : Vec3 ↦ fderiv ℝ (fun z : Vec3 ↦ Real.sin (z 0) ^ 2) y
      (single j 1)) = fun y ↦ if j = 0 then 2 * Real.sin (y 0) * Real.cos (y 0) else 0 := by
    intro j; ext y
    have hs := (Real.hasDerivAt_sin (y 0)).comp_hasFDerivAt y (hasFDerivAt_coord 0 y)
    rw [show (fun z : Vec3 ↦ Real.sin (z 0) ^ 2) =
        fun z : Vec3 ↦ (Real.sin ∘ fun w : Vec3 ↦ w 0) z ^ 2 from rfl,
      (hs.pow 2).fderiv]
    fin_cases j <;> simp [Function.comp_apply]
  have hlap2 : Δ (fun y ↦ ‖u y t‖ ^ 2) x = 2 := by
    rw [hnorm_fn, laplacian_eq_sum_fderiv_single hcd_sin.contDiffAt, Fin.sum_univ_three,
      hd1 0, hd1 1, hd1 2]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, fderiv_fun_const, Pi.zero_apply,
      zero_apply, add_zero, Fin.reduceEq]
    have hs := (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x (hasFDerivAt_coord 0 x)
    have hc := (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x (hasFDerivAt_coord 0 x)
    rw [show (fun y : Vec3 ↦ 2 * Real.sin (y 0) * Real.cos (y 0)) =
        fun y : Vec3 ↦ 2 * (Real.sin ∘ fun w : Vec3 ↦ w 0) y *
          (Real.cos ∘ fun w : Vec3 ↦ w 0) y from rfl,
      ((hs.const_mul 2).fun_mul hc).fderiv]
    simp [x, Function.comp_apply]
  rw [hu0, inner_zero_left] at hcross
  linarith

end EnergyBalance

/-! ### 3. Enstrophy evolution equation (`enstropy 1`) -/

section EnstrophyEvolution

/-- **Enstrophy evolution equation under $\partial_t - L^\star$ (Eq. `enstropy 1`, line 263).** For
a classical 3D incompressible Navier–Stokes solution $(u, p)$ with $C^3$ spatial velocity slice,
$C^2$ pressure slice, and joint $C^2$ regularity at $(x, t)$, the half-enstrophy
$\frac{1}{2}\|\omega\|^2$ satisfies
$(\partial_t - L^\star)\frac{1}{2}\|\omega(x, t)\|^2 =
\omega(x, t) \cdot S(x, t)\omega(x, t) - \nu|\nabla \omega(x, t)|^2$. -/
theorem half_vorticity_norm_sq_sub_taylorAdjoint_eq
    {ρ ν : ℝ} {I : Set ℝ} {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u p) {x : Vec3} {t : ℝ} (ht : t ∈ I)
    (hu_space : ContDiff ℝ 3 (fun y ↦ u y t)) (hp_space : ContDiff ℝ 2 (fun y ↦ p y t))
    (hu_joint : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) :
    deriv (fun s ↦ (1 / 2 : ℝ) * ‖vecCurl (fun y ↦ u y s) x‖ ^ 2) t -
      taylorAdjoint ν (fun y ↦ u y t)
        (fun y ↦ (1 / 2 : ℝ) * ‖vecCurl (fun z ↦ u z t) y‖ ^ 2) x =
    vortexStretching (fun y ↦ u y t) x - ν * vecFieldGradNormSq (vecCurl (fun y ↦ u y t)) x := by
  let u₀ : Vec3 → Vec3 := fun y ↦ u y t
  let ω₀ : Vec3 → Vec3 := vecCurl u₀
  have hω_cd : ContDiff ℝ 2 ω₀ := hu_space.vecCurl (by norm_num)
  have hω_comp : ∀ i : Fin 3, ContDiff ℝ 2 (fun y ↦ ω₀ y i) :=
    fun i ↦ (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hω_cd
  have hdt_half : deriv (fun s ↦ (1 / 2 : ℝ) * ‖vecCurl (fun y ↦ u y s) x‖ ^ 2) t =
      ∑ i : Fin 3, ω₀ x i * deriv (fun s ↦ vecCurl (fun y ↦ u y s) x i) t := by
    have hsum_curl := HasDerivAt.fun_sum (u := Finset.univ) fun m _ ↦
      (hasDerivAt_vecCurl_coord hu_joint m).smul_const (single m (1 : ℝ))
    have hlhs_fn : (fun s ↦ ∑ m : Fin 3, vecCurl (fun y ↦ u y s) x m • single m (1 : ℝ)) =
        fun s ↦ vecCurl (fun y ↦ u y s) x := by ext s m; simp [Pi.single_apply]
    have hrhs_vec : (∑ m : Fin 3, vecCurl (fun y ↦ deriv (fun s ↦ u y s) t) x m •
        single m (1 : ℝ)) = vecCurl (fun y ↦ deriv (fun s ↦ u y s) t) x := by
      ext m; simp [Pi.single_apply]
    rw [hlhs_fn, hrhs_vec] at hsum_curl
    have hd_norm := (hasDerivAt_norm_sq_vec3 hsum_curl).const_mul (1 / 2 : ℝ)
    rw [hd_norm.deriv, PiLp.inner_apply (𝕜 := ℝ), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    rw [(hasDerivAt_vecCurl_coord (u := u) (x := x) (t := t) hu_joint i).deriv]; ring
  have hadj_half : taylorAdjoint ν u₀ (fun y ↦ (1 / 2 : ℝ) * ‖ω₀ y‖ ^ 2) x =
      ∑ i : Fin 3, ω₀ x i * taylorAdjoint ν u₀ (fun y ↦ ω₀ y i) x +
        ν * vecFieldGradNormSq ω₀ x := by
    have hfn : (fun y ↦ (1 / 2 : ℝ) * ‖ω₀ y‖ ^ 2) =
        fun y ↦ (1 / 2 : ℝ) * ∑ i : Fin 3, (ω₀ y i) ^ 2 :=
      funext fun y ↦ by rw [norm_sq_vec3_eq_sum]
    have hcd_sum : ContDiffAt ℝ 2 (fun y ↦ ∑ i : Fin 3, (ω₀ y i) ^ 2) x :=
      (ContDiff.sum fun i _ ↦ (hω_comp i).pow 2).contDiffAt
    rw [hfn, taylorAdjoint_const_mul ν u₀ hcd_sum (1 / 2 : ℝ),
      taylorAdjoint_sum ν u₀ Finset.univ _ fun i _ ↦ ((hω_comp i).pow 2).contDiffAt,
      vecFieldGradNormSq_def]
    simp_rw [taylorAdjoint_sq ν u₀ (hω_comp _).contDiffAt]
    rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hdt_half, hadj_half, vortexStretching_def, PiLp.inner_apply, ← sub_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  rw [← mul_sub, vorticity_sub_taylorAdjoint_eq hns ht hu_space hp_space hu_joint i]
  dsimp only [ω₀]; ring

end EnstrophyEvolution

/-! ### 4. Rate-of-strain Riccati evolution (`ric-evo 1`) and norm-squared PDEs (`evo-2`) -/

section StrainEvolution

private lemma symm_velGradMatrix_sq_eq (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b ↦ (1 / 2 : ℝ) * (M a b + M b a)
    let w : Vec3 := WithLp.toLp 2 fun m ↦
      M (curlIndexPair m).2 (curlIndexPair m).1 - M (curlIndexPair m).1 (curlIndexPair m).2
    (1 / 2 : ℝ) * ((M ^ 2) i j + (M ^ 2) j i) =
      (S ^ 2) i j - (1 / 4 : ℝ) * ((if i = j then ‖w‖ ^ 2 else 0) - w i * w j) := by
  intro S w
  rw [norm_sq_vec3_eq_sum]
  simp only [S, w, sq, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue,
    curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Rate-of-strain Riccati evolution equation under $\partial_t - L^\star$ (Eq. `ric-evo 1`,
line 275).** For a classical 3D incompressible Navier–Stokes solution $(u, p)$ with $C^3$ spatial
velocity slice, $C^2$ pressure slice, and joint $C^2$ regularity at $(x, t)$, each entry
$S^i_j$ satisfies
$(\partial_t - L^\star)S^i_j(x, t) = -(S(x, t)^2)^i_j + \frac{1}{4}(\delta_{ij}\|\omega(x, t)\|^2
- \omega^i(x, t)\omega^j(x, t)) - \rho^{-1}\partial_{x_i}\partial_{x_j} p(x, t)$. -/
theorem strainMatrix_sub_taylorAdjoint_eq
    {ρ ν : ℝ} {I : Set ℝ} {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u p) {x : Vec3} {t : ℝ} (ht : t ∈ I)
    (hu_space : ContDiff ℝ 3 (fun y ↦ u y t)) (hp_space : ContDiff ℝ 2 (fun y ↦ p y t))
    (hu_joint : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) (i j : Fin 3) :
    deriv (fun s ↦ strainMatrix (fun y ↦ u y s) x i j) t -
      taylorAdjoint ν (fun y ↦ u y t) (fun y ↦ strainMatrix (fun z ↦ u z t) y i j) x =
    -((strainMatrix (fun y ↦ u y t) x ^ 2) i j) +
      (1 / 4 : ℝ) * ((if i = j then ‖vecCurl (fun y ↦ u y t) x‖ ^ 2 else 0) -
        vecCurl (fun y ↦ u y t) x i * vecCurl (fun y ↦ u y t) x j) -
      ρ⁻¹ * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ p z t) y (single j 1)) x (single i 1) := by
  let u₀ : Vec3 → Vec3 := fun y ↦ u y t
  let p₀ : Vec3 → ℝ := fun y ↦ p y t
  have hu2 : ContDiff ℝ 2 u₀ := hu_space.of_le (by norm_num)
  have hcoord : ∀ m : Fin 3, ContDiff ℝ 3 (fun y ↦ u₀ y m) :=
    fun m ↦ (proj m : Vec3 →L[ℝ] ℝ).contDiff.comp hu_space
  have hA_cd : ∀ m k : Fin 3, ContDiff ℝ 2 (fun y ↦ velGradMatrix u₀ y m k) :=
    fun m k ↦ ((hcoord m).fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hD1 : ∀ m k : Fin 3,
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₀ z m) y (single k 1)) x :=
    fun m k ↦ (hA_cd m k).differentiable (by norm_num) x
  have hD2 : ∀ m k l : Fin 3, DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u₀ w m) z (single k 1)) y (single l 1)) x :=
    fun m k l ↦ (((hA_cd m k).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const).differentiable one_ne_zero x
  have hdt_u : ∀ a b : Fin 3, fderiv ℝ (fun y ↦ deriv (fun s ↦ u y s) t a) x (single b 1) =
      -(∑ k : Fin 3, (velGradMatrix u₀ x k b * velGradMatrix u₀ x a k +
          u₀ x k * fderiv ℝ (fun y ↦ velGradMatrix u₀ y a b) x (single k 1))) +
        ν * Δ (fun y ↦ velGradMatrix u₀ y a b) x -
        ρ⁻¹ * fderiv ℝ (fun y ↦ fderiv ℝ p₀ y (single a 1)) x (single b 1) := by
    intro a b
    have hfn_dt : (fun y ↦ deriv (fun s ↦ u y s) t a) =
        fun y ↦ -spatialConvection u₀ u₀ y a + ν * Δ u₀ y a - ρ⁻¹ * ∇ p₀ y a := by
      ext y; have hm := congr_arg (fun v : Vec3 ↦ v a) (hns.momentum_eq y ht)
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul] at hm ⊢; linarith
    have hconv_fn : (fun y ↦ spatialConvection u₀ u₀ y a) =
        fun y ↦ ∑ k : Fin 3, u₀ y k * fderiv ℝ (fun z ↦ u₀ z a) y (single k 1) :=
      funext fun y ↦ spatialConvection_coord_sum u₀ u₀ y a
    have hconv_d : DifferentiableAt ℝ (fun y ↦ spatialConvection u₀ u₀ y a) x := by
      rw [hconv_fn]; exact DifferentiableAt.fun_sum fun k _ ↦
        ((hcoord k).differentiable (by norm_num) x).mul (hD1 a k)
    have hlap_fn : (fun y ↦ Δ u₀ y a) = fun y ↦ Δ (fun z ↦ u₀ z a) y :=
      funext fun y ↦ laplacian_vec_coord hu2 a
    have hlap_d : DifferentiableAt ℝ (fun y ↦ Δ u₀ y a) x := by
      rw [hlap_fn]; exact ((hcoord a).laplacian (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hgrad_fn : (fun y ↦ ∇ p₀ y a) = fun y ↦ fderiv ℝ p₀ y (single a 1) :=
      funext fun y ↦ grad_apply_eq_fderiv_single p₀ y a
    have hgrad_d : DifferentiableAt ℝ (fun y ↦ ∇ p₀ y a) x := by
      rw [hgrad_fn]
      exact ((hp_space.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
        one_ne_zero x
    rw [hfn_dt,
      fderiv_fun_sub (hconv_d.fun_neg.fun_add (hlap_d.const_mul ν)) (hgrad_d.const_mul ρ⁻¹),
      sub_apply, fderiv_fun_add hconv_d.fun_neg (hlap_d.const_mul ν), add_apply,
      fderiv_fun_neg, neg_apply, fderiv_const_mul hlap_d, smul_apply, smul_eq_mul,
      fderiv_const_mul hgrad_d, smul_apply, smul_eq_mul, hconv_fn,
      fderiv_sum_mul_single Finset.univ _ _ x
        (fun k _ ↦ (hcoord k).differentiable (by norm_num) x) (fun k _ ↦ hD1 a k) b,
      hlap_fn, fderiv_laplacian_comm (hcoord a) b x, hgrad_fn]
    congr 1; congr 1; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [velGradMatrix_apply, snd_fderiv_symm ((hcoord a).of_le (by norm_num)).contDiffAt k b]
  have hA_evol : ∀ a b : Fin 3,
      fderiv ℝ (fun y ↦ deriv (fun s ↦ u y s) t a) x (single b 1) -
        taylorAdjoint ν u₀ (fun y ↦ velGradMatrix u₀ y a b) x =
      -((velGradMatrix u₀ x ^ 2) a b) -
        ρ⁻¹ * fderiv ℝ (fun y ↦ fderiv ℝ p₀ y (single a 1)) x (single b 1) := by
    intro a b
    rw [hdt_u a b, taylorAdjoint_def, PiLp.inner_apply (𝕜 := ℝ), sq, Matrix.mul_apply,
      Finset.sum_add_distrib,
      show (∑ k : Fin 3, velGradMatrix u₀ x k b * velGradMatrix u₀ x a k) =
        ∑ k : Fin 3, velGradMatrix u₀ x a k * velGradMatrix u₀ x k b from
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _]
    simp only [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single,
      mul_comm (fderiv ℝ (fun y ↦ velGradMatrix u₀ y a b) x (single _ 1)) (u₀ x _)]
    ring
  have hadj_S : taylorAdjoint ν u₀ (fun y ↦ strainMatrix u₀ y i j) x =
      (1 / 2 : ℝ) * (taylorAdjoint ν u₀ (fun y ↦ velGradMatrix u₀ y i j) x +
        taylorAdjoint ν u₀ (fun y ↦ velGradMatrix u₀ y j i) x) := by
    have hfn : (fun y ↦ strainMatrix u₀ y i j) =
        fun y ↦ (1 / 2 : ℝ) * (velGradMatrix u₀ y i j + velGradMatrix u₀ y j i) :=
      funext fun y ↦ strainMatrix_apply u₀ y i j
    have hadd_fn : (fun y ↦ velGradMatrix u₀ y i j + velGradMatrix u₀ y j i) =
        fun y ↦ ∑ m : Fin 2, if m = 0 then velGradMatrix u₀ y i j else velGradMatrix u₀ y j i :=
      funext fun y ↦ by simp [Fin.sum_univ_two]
    have hcd_add : ContDiffAt ℝ 2 (fun y ↦ velGradMatrix u₀ y i j + velGradMatrix u₀ y j i) x :=
      ((hA_cd i j).add (hA_cd j i)).contDiffAt
    rw [hfn, taylorAdjoint_const_mul ν u₀ hcd_add (1 / 2 : ℝ), hadd_fn,
      taylorAdjoint_sum ν u₀ Finset.univ _ fun m _ ↦ by
        fin_cases m <;> exact (hA_cd _ _).contDiffAt,
      Fin.sum_univ_two]
    simp
  rw [(hasDerivAt_strainMatrix hu_joint i j).deriv, hadj_S,
    show (1 / 2 : ℝ) * (fderiv ℝ (fun y ↦ deriv (fun s ↦ u y s) t i) x (single j 1) +
        fderiv ℝ (fun y ↦ deriv (fun s ↦ u y s) t j) x (single i 1)) -
      (1 / 2 : ℝ) * (taylorAdjoint ν u₀ (fun y ↦ velGradMatrix u₀ y i j) x +
        taylorAdjoint ν u₀ (fun y ↦ velGradMatrix u₀ y j i) x) =
      (1 / 2 : ℝ) * ((fderiv ℝ (fun y ↦ deriv (fun s ↦ u y s) t i) x (single j 1) -
          taylorAdjoint ν u₀ (fun y ↦ velGradMatrix u₀ y i j) x) +
        (fderiv ℝ (fun y ↦ deriv (fun s ↦ u y s) t j) x (single i 1) -
          taylorAdjoint ν u₀ (fun y ↦ velGradMatrix u₀ y j i) x)) by ring,
    hA_evol i j, hA_evol j i, snd_fderiv_symm hp_space.contDiffAt j i]
  have hsymm_sq := symm_velGradMatrix_sq_eq (velGradMatrix u₀ x) i j
  dsimp only at hsymm_sq
  have hS_eq : (Matrix.of fun a b ↦ (1 / 2 : ℝ) *
      (velGradMatrix u₀ x a b + velGradMatrix u₀ x b a)) = strainMatrix u₀ x := by
    ext a b; exact (strainMatrix_apply u₀ x a b).symm
  have hw_eq : (WithLp.toLp 2 fun m : Fin 3 ↦
      velGradMatrix u₀ x (curlIndexPair m).2 (curlIndexPair m).1 -
        velGradMatrix u₀ x (curlIndexPair m).1 (curlIndexPair m).2) = vecCurl u₀ x := by
    ext m; simp [vecCurl_apply, velGradMatrix_apply]
  have hw_comp : ∀ m : Fin 3,
      velGradMatrix u₀ x (curlIndexPair m).2 (curlIndexPair m).1 -
        velGradMatrix u₀ x (curlIndexPair m).1 (curlIndexPair m).2 = vecCurl u₀ x m := by
    intro m; simp [vecCurl_apply, velGradMatrix_apply]
  rw [hS_eq, hw_eq, hw_comp i, hw_comp j] at hsymm_sq
  dsimp only [u₀, p₀] at hsymm_sq ⊢
  linarith

/-- **Rate-of-strain Frobenius norm-squared evolution under $\partial_t - L^\star$ (Eq. `evo-2`,
line 279).** For a classical 3D incompressible Navier–Stokes solution $(u, p)$ with $C^3$ spatial
velocity slice, $C^2$ pressure slice, and joint $C^2$ regularity at $(x, t)$,
$(\partial_t - L^\star)|S(x, t)|^2 = -2\,\mathrm{tr}(S(x, t)^3) - \frac{1}{2}\,\omega(x, t) \cdot
S(x, t)\omega(x, t) - 2\nu|\nabla S(x, t)|^2 - 2\rho^{-1}\sum_{i,j} S^j_i(x, t)\,
\partial_{x_i}\partial_{x_j} p(x, t)$. -/
theorem strainNormSq_sub_taylorAdjoint_eq
    {ρ ν : ℝ} {I : Set ℝ} {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u p) {x : Vec3} {t : ℝ} (ht : t ∈ I)
    (hu_space : ContDiff ℝ 3 (fun y ↦ u y t)) (hp_space : ContDiff ℝ 2 (fun y ↦ p y t))
    (hu_joint : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) :
    deriv (fun s ↦ strainNormSq (fun y ↦ u y s) x) t -
      taylorAdjoint ν (fun y ↦ u y t) (fun y ↦ strainNormSq (fun z ↦ u z t) y) x =
    -2 * (strainMatrix (fun y ↦ u y t) x ^ 3).trace -
      (1 / 2 : ℝ) * vortexStretching (fun y ↦ u y t) x -
      2 * ν * strainGradNormSq (fun y ↦ u y t) x -
      2 * ρ⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3,
        strainMatrix (fun y ↦ u y t) x j i *
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ p z t) y (single j 1)) x (single i 1) := by
  let u₀ : Vec3 → Vec3 := fun y ↦ u y t
  let p₀ : Vec3 → ℝ := fun y ↦ p y t
  have hcoord : ∀ m : Fin 3, ContDiff ℝ 3 (fun y ↦ u₀ y m) :=
    fun m ↦ (proj m : Vec3 →L[ℝ] ℝ).contDiff.comp hu_space
  have hS_cd : ∀ i j : Fin 3, ContDiff ℝ 2 (fun y ↦ strainMatrix u₀ y i j) := fun i j ↦ by
    rw [show (fun y ↦ strainMatrix u₀ y i j) = fun y ↦ (1 / 2 : ℝ) *
        (fderiv ℝ (fun z ↦ u₀ z i) y (single j 1) + fderiv ℝ (fun z ↦ u₀ z j) y (single i 1)) from
      funext fun y ↦ strainMatrix_apply u₀ y i j]
    exact contDiff_const.mul
      ((((hcoord i).fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const).add
        (((hcoord j).fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const))
  have hdt_norm : deriv (fun s ↦ strainNormSq (fun y ↦ u y s) x) t =
      2 * ∑ i : Fin 3, ∑ j : Fin 3,
        strainMatrix u₀ x i j * deriv (fun s ↦ strainMatrix (fun y ↦ u y s) x i j) t := by
    have hfn : (fun s ↦ strainNormSq (fun y ↦ u y s) x) =
        fun s ↦ ∑ i : Fin 3, ∑ j : Fin 3, (strainMatrix (fun y ↦ u y s) x i j) ^ 2 :=
      funext fun s ↦ strainNormSq_def (fun y ↦ u y s) x
    have hdiff_ij : ∀ i j : Fin 3,
        DifferentiableAt ℝ (fun s ↦ (strainMatrix (fun y ↦ u y s) x i j) ^ 2) t :=
      fun i j ↦ ((hasDerivAt_strainMatrix hu_joint i j).pow 2).differentiableAt
    have hdt_ij : ∀ i j : Fin 3,
        deriv (fun s ↦ (strainMatrix (fun y ↦ u y s) x i j) ^ 2) t =
          2 * (strainMatrix u₀ x i j * deriv (fun s ↦ strainMatrix (fun y ↦ u y s) x i j) t) :=
      fun i j ↦ by
        convert ((hasDerivAt_strainMatrix hu_joint i j).pow 2).deriv using 1
        simp only [u₀, (hasDerivAt_strainMatrix hu_joint i j).deriv, Nat.add_one_sub_one,
          pow_one, Nat.cast_ofNat]; ring
    rw [hfn, deriv_fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ hdiff_ij i j,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [deriv_fun_sum fun j _ ↦ hdiff_ij i j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hdt_ij i j
  have hadj_norm : taylorAdjoint ν u₀ (fun y ↦ strainNormSq u₀ y) x =
      2 * ∑ i : Fin 3, ∑ j : Fin 3,
        strainMatrix u₀ x i j * taylorAdjoint ν u₀ (fun y ↦ strainMatrix u₀ y i j) x +
        2 * ν * strainGradNormSq u₀ x := by
    have hfn : (fun y ↦ strainNormSq u₀ y) =
        fun y ↦ ∑ i : Fin 3, ∑ j : Fin 3, (strainMatrix u₀ y i j) ^ 2 :=
      funext fun y ↦ strainNormSq_def u₀ y
    have hcd_row : ∀ i : Fin 3, ContDiffAt ℝ 2
        (fun y ↦ ∑ j : Fin 3, (strainMatrix u₀ y i j) ^ 2) x :=
      fun i ↦ (ContDiff.sum fun j _ ↦ (hS_cd i j).pow 2).contDiffAt
    rw [hfn, taylorAdjoint_sum ν u₀ Finset.univ _ fun i _ ↦ hcd_row i, strainGradNormSq_def]
    simp_rw [taylorAdjoint_sum ν u₀ Finset.univ _ fun j _ ↦ ((hS_cd _ j).pow 2).contDiffAt,
      taylorAdjoint_sq ν u₀ (hS_cd _ _).contDiffAt, Finset.sum_add_distrib]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · have hswap1 : (∑ i : Fin 3, ∑ j : Fin 3, 2 * ν * ∑ k : Fin 3,
            (fderiv ℝ (fun y ↦ strainMatrix u₀ y i j) x (single k 1)) ^ 2) =
          ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3, 2 * ν *
            (fderiv ℝ (fun y ↦ strainMatrix u₀ y i j) x (single k 1)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [hswap1, Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
  have htr_cube : (∑ i : Fin 3, ∑ j : Fin 3,
      strainMatrix u₀ x i j * (strainMatrix u₀ x ^ 2) i j) = (strainMatrix u₀ x ^ 3).trace := by
    rw [pow_three, ← sq, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsymm : (strainMatrix u₀ x ^ 2) j i = (strainMatrix u₀ x ^ 2) i j :=
      congr_fun (congr_fun ((strainMatrix_symm u₀ x).pow 2) i) j
    rw [hsymm]
  have hdiag_curl : (∑ i : Fin 3, ∑ j : Fin 3,
      strainMatrix u₀ x i j * (if i = j then ‖vecCurl u₀ x‖ ^ 2 else 0)) = 0 := by
    have htr0 := strainMatrix_trace_eq_spatialDiv u₀ x
    rw [hns.spatialDiv_eq_zero ht x, Matrix.trace] at htr0
    simp only [Matrix.diag_apply] at htr0
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.sum_mul, htr0, zero_mul]
  have hsymm_press : (∑ i : Fin 3, ∑ j : Fin 3, strainMatrix u₀ x i j *
        fderiv ℝ (fun y ↦ fderiv ℝ p₀ y (single j 1)) x (single i 1)) =
      ∑ i : Fin 3, ∑ j : Fin 3, strainMatrix u₀ x j i *
        fderiv ℝ (fun y ↦ fderiv ℝ p₀ y (single j 1)) x (single i 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsymm : strainMatrix u₀ x i j = strainMatrix u₀ x j i :=
      congr_fun (congr_fun (strainMatrix_symm u₀ x) j) i
    rw [hsymm]
  rw [hdt_norm, hadj_norm]
  have hcomb : (2 * ∑ i : Fin 3, ∑ j : Fin 3,
        strainMatrix u₀ x i j * deriv (fun s ↦ strainMatrix (fun y ↦ u y s) x i j) t) -
      (2 * ∑ i : Fin 3, ∑ j : Fin 3,
        strainMatrix u₀ x i j * taylorAdjoint ν u₀ (fun y ↦ strainMatrix u₀ y i j) x +
        2 * ν * strainGradNormSq u₀ x) =
      2 * (∑ i : Fin 3, ∑ j : Fin 3, strainMatrix u₀ x i j *
        (deriv (fun s ↦ strainMatrix (fun y ↦ u y s) x i j) t -
          taylorAdjoint ν u₀ (fun y ↦ strainMatrix u₀ y i j) x)) -
        2 * ν * strainGradNormSq u₀ x := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hcomb]
  dsimp only [u₀, p₀]
  simp_rw [strainMatrix_sub_taylorAdjoint_eq hns ht hu_space hp_space hu_joint]
  simp only [mul_sub, mul_add, mul_neg, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, mul_left_comm _ (1 / 4 : ℝ), mul_left_comm _ ρ⁻¹, ← Finset.mul_sum]
  dsimp only [u₀, p₀] at htr_cube hdiag_curl hsymm_press
  rw [htr_cube, hdiag_curl, hsymm_press,
    show (∑ i : Fin 3, ∑ j : Fin 3,
        strainMatrix (fun y ↦ u y t) x i j *
          (vecCurl (fun y ↦ u y t) x i * vecCurl (fun y ↦ u y t) x j)) =
      vortexStretching (fun y ↦ u y t) x by
        rw [vortexStretching_eq_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
  ring

/-- **Repaired divergence-collected evolution of $\mathrm{tr}(S^2) = |S|^2$ (Eq. `trs2-eq`,
lines 290–293).** Substituting the exact divergence identities for $\mathrm{tr}(A^3)$,
$|\nabla S|^2 - \frac{1}{2}|\nabla\omega|^2$, and $S : \nabla^2 p$ yields
$(\partial_t - L^\star)|S|^2 = \omega\cdot S\omega - \nu|\nabla\omega|^2
- 2\rho^{-1}\nabla\cdot[(u\cdot\nabla)(\nabla p) - (\Delta p)u]
- \nabla\cdot[2\,u\cdot\nabla(u\cdot\nabla u) - 3(\nabla\cdot(u\cdot\nabla u))u]
- 2\nu\nabla\cdot[\mathrm{tr}(\nabla((u\cdot\nabla)\nabla u)) - (u\cdot\nabla)\Delta u]$. -/
theorem strainNormSq_sub_taylorAdjoint_eq_div
    {ρ ν : ℝ} {I : Set ℝ} {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u p) {x : Vec3} {t : ℝ} (ht : t ∈ I)
    (hu_space : ContDiff ℝ 3 (fun y ↦ u y t)) (hp_space : ContDiff ℝ 3 (fun y ↦ p y t))
    (hu_joint : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) :
    deriv (fun s ↦ strainNormSq (fun y ↦ u y s) x) t -
      taylorAdjoint ν (fun y ↦ u y t) (fun y ↦ strainNormSq (fun z ↦ u z t) y) x =
    vortexStretching (fun y ↦ u y t) x -
      ν * vecFieldGradNormSq (vecCurl (fun y ↦ u y t)) x -
      2 * ρ⁻¹ * spatialDiv (fun y ↦
        spatialConvection (fun z ↦ u z t) (∇ (fun z ↦ p z t)) y -
          Δ (fun z ↦ p z t) y • u y t) x -
      spatialDiv (fun y ↦
        (2 : ℝ) • spatialConvection (fun z ↦ u z t)
            (spatialConvection (fun z ↦ u z t) (fun z ↦ u z t)) y -
          (3 : ℝ) • (spatialDiv (spatialConvection (fun z ↦ u z t) (fun z ↦ u z t)) y •
            u y t)) x -
      2 * ν * spatialDiv (fun y ↦
        covDerivConvectionTrace (fun z ↦ u z t) y -
          spatialConvection (fun z ↦ u z t) (Δ (fun z ↦ u z t)) y) x := by
  let u₀ : Vec3 → Vec3 := fun y ↦ u y t
  let p₀ : Vec3 → ℝ := fun y ↦ p y t
  have hdiv : ∀ y, spatialDiv u₀ y = 0 := hns.spatialDiv_eq_zero ht
  have hcube_sw := trace_velGradMatrix_cube_eq_trace_strain_cube_add (hdiv x)
  have hcube_div := trace_velGradMatrix_cube_eq_spatialDiv_three_halves hu_space hdiv x
  have hgrad_div := strainGradNormSq_sub_half_vorticityGradNormSq_eq_spatialDiv hu_space hdiv x
  have hpress_div :=
    sum_strainMatrix_hessian_eq_spatialDiv_sub (hu_space.of_le (by norm_num)) hdiv hp_space x
  have htwo_div : 2 * spatialDiv (fun y ↦ spatialConvection u₀ (spatialConvection u₀ u₀) y -
        (3 / 2 : ℝ) • (spatialDiv (spatialConvection u₀ u₀) y • u₀ y)) x =
      spatialDiv (fun y ↦ (2 : ℝ) • spatialConvection u₀ (spatialConvection u₀ u₀) y -
        (3 : ℝ) • (spatialDiv (spatialConvection u₀ u₀) y • u₀ y)) x := by
    rw [← spatialDiv_const_smul]
    congr 1; ext y i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [strainNormSq_sub_taylorAdjoint_eq hns ht hu_space (hp_space.of_le (by norm_num)) hu_joint]
  dsimp only [u₀, p₀] at hcube_sw hcube_div hgrad_div hpress_div htwo_div
  have hstrain_cube : (strainMatrix (fun y ↦ u y t) x ^ 3).trace =
      spatialDiv (fun y ↦ spatialConvection (fun z ↦ u z t)
          (spatialConvection (fun z ↦ u z t) (fun z ↦ u z t)) y -
        (3 / 2 : ℝ) • (spatialDiv (spatialConvection (fun z ↦ u z t) (fun z ↦ u z t)) y •
          u y t)) x - (3 / 4 : ℝ) * vortexStretching (fun y ↦ u y t) x := by
    linarith [hcube_sw, hcube_div]
  have hgrad_S : strainGradNormSq (fun y ↦ u y t) x =
      (1 / 2 : ℝ) * vecFieldGradNormSq (vecCurl (fun y ↦ u y t)) x +
        spatialDiv (fun y ↦ covDerivConvectionTrace (fun z ↦ u z t) y -
          spatialConvection (fun z ↦ u z t) (Δ (fun z ↦ u z t)) y) x := by
    linarith [hgrad_div]
  rw [hstrain_cube, hgrad_S, hpress_div, ← htwo_div]
  ring

/-- **Refutation of the literal coefficient $1$ on $(\nabla\cdot(u\cdot\nabla u))u$ in Eq.
(`trs2-eq`), lines 290–293.** On the smooth stationary Navier–Stokes solution
`(harmonicCubicVel, harmonicCubicPress)` with $\rho = 1$ and $\nu = 1$ at $(x, t) = ((1, 0, 0), 0)$,
$\nabla\cdot((\nabla\cdot(u\cdot\nabla u))u)(x) = 2 \ne 0$, so replacing the repaired coefficient
$3$ by $1$ violates Eq. (`trs2-eq`) by $4$. -/
theorem harmonicCubic_refutes_literal_trs2_eq :
    let u := harmonicCubicVel
    let p := harmonicCubicPress
    let x : Vec3 := WithLp.toLp 2 ![1, 0, 0]
    let t : ℝ := 0
    deriv (fun s ↦ strainNormSq (fun y ↦ u y s) x) t -
      taylorAdjoint 1 (fun y ↦ u y t) (fun y ↦ strainNormSq (fun z ↦ u z t) y) x ≠
    vortexStretching (fun y ↦ u y t) x -
      1 * vecFieldGradNormSq (vecCurl (fun y ↦ u y t)) x -
      2 * spatialDiv (fun y ↦
        spatialConvection (fun z ↦ u z t) (∇ (fun z ↦ p z t)) y -
          Δ (fun z ↦ p z t) y • u y t) x -
      spatialDiv (fun y ↦
        (2 : ℝ) • spatialConvection (fun z ↦ u z t)
            (spatialConvection (fun z ↦ u z t) (fun z ↦ u z t)) y -
          (1 : ℝ) • (spatialDiv (spatialConvection (fun z ↦ u z t) (fun z ↦ u z t)) y •
            u y t)) x -
      2 * 1 * spatialDiv (fun y ↦
        covDerivConvectionTrace (fun z ↦ u z t) y -
          spatialConvection (fun z ↦ u z t) (Δ (fun z ↦ u z t)) y) x := by
  intro u p x t heq
  let u₀ : Vec3 → Vec3 := fun y ↦ u y t
  have hu_cd : ContDiff ℝ 3 (Function.uncurry u) := by
    have hfun : Function.uncurry u =
        fun w : Vec3 × ℝ ↦ WithLp.toLp 2
          ![(1 / 2 : ℝ) * (w.1 0 ^ 2 - w.1 1 ^ 2), -(w.1 0 * w.1 1), 0] := rfl
    rw [hfun]
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact contDiff_const.mul
        (((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_fst |>.pow 2).sub
          ((proj 1 : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_fst |>.pow 2))
    · exact (((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_fst).mul
        ((proj 1 : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_fst)).neg
    · exact contDiff_const
  have hu_space : ContDiff ℝ 3 u₀ :=
    hu_cd.comp (contDiff_id.prodMk (contDiff_const (c := t)))
  have hp_space : ContDiff ℝ 3 (fun y ↦ p y t) :=
    contDiff_const.mul ((((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.pow 2).add
      ((proj 1 : Vec3 →L[ℝ] ℝ).contDiff.pow 2)).pow 2)
  have htrue := strainNormSq_sub_taylorAdjoint_eq_div
    (isClassicalNavierStokes3D_harmonicCubic 1) (x := x) (Set.mem_univ t) hu_space hp_space
    ((hu_cd.of_le (by norm_num)).contDiffAt (x := (x, t)))
  have hu2 : ContDiff ℝ 2 u₀ := hu_space.of_le (by norm_num)
  have hdiv : ∀ y, spatialDiv u₀ y = 0 :=
    (isClassicalNavierStokes3D_harmonicCubic 1).spatialDiv_eq_zero (Set.mem_univ t)
  have hconv_cd2 : ContDiff ℝ 2 (spatialConvection u₀ u₀) :=
    contDiff_spatialConvection hu2 hu_space (by norm_num)
  have hd_outer : DifferentiableAt ℝ (spatialConvection u₀ (spatialConvection u₀ u₀)) x :=
    (contDiff_spatialConvection (hu_space.of_le (by norm_num)) hconv_cd2
      (by norm_num)).differentiable one_ne_zero x
  have hd_div_conv : DifferentiableAt ℝ (spatialDiv (spatialConvection u₀ u₀)) x :=
    (contDiff_spatialDiv hconv_cd2 (by norm_num)).differentiable one_ne_zero x
  have hd_u : DifferentiableAt ℝ u₀ x := hu_space.differentiable (by norm_num) x
  have hd_two : DifferentiableAt ℝ
      (fun y ↦ (2 : ℝ) • spatialConvection u₀ (spatialConvection u₀ u₀) y) x :=
    hd_outer.const_smul (2 : ℝ)
  have hd_smul3 : DifferentiableAt ℝ
      (fun y ↦ (3 : ℝ) • (spatialDiv (spatialConvection u₀ u₀) y • u₀ y)) x :=
    (hd_div_conv.smul hd_u).const_smul (3 : ℝ)
  have hd_smul1 : DifferentiableAt ℝ
      (fun y ↦ (1 : ℝ) • (spatialDiv (spatialConvection u₀ u₀) y • u₀ y)) x :=
    (hd_div_conv.smul hd_u).const_smul (1 : ℝ)
  have hd_smul_half : DifferentiableAt ℝ
      (fun y ↦ (1 / 2 : ℝ) • (spatialDiv (spatialConvection u₀ u₀) y • u₀ y)) x :=
    (hd_div_conv.smul hd_u).const_smul (1 / 2 : ℝ)
  have hd_smul_three_halves : DifferentiableAt ℝ
      (fun y ↦ (3 / 2 : ℝ) • (spatialDiv (spatialConvection u₀ u₀) y • u₀ y)) x :=
    (hd_div_conv.smul hd_u).const_smul (3 / 2 : ℝ)
  dsimp only [u₀, u, p, t] at hd_two hd_smul3 hd_smul1 hd_smul_half hd_smul_three_halves
  dsimp only [u, p, t] at htrue heq
  change _ = _ at htrue heq
  simp only [inv_one, mul_one] at htrue heq
  have hsc : ∀ c : ℝ, spatialDiv (fun y ↦ c • (spatialDiv (spatialConvection
      (fun z ↦ harmonicCubicVel z 0) (fun z ↦ harmonicCubicVel z 0)) y •
        harmonicCubicVel y 0)) x =
      c * spatialDiv (fun y ↦ spatialDiv (spatialConvection
        (fun z ↦ harmonicCubicVel z 0) (fun z ↦ harmonicCubicVel z 0)) y •
          harmonicCubicVel y 0) x :=
    fun c ↦ spatialDiv_const_smul c _ x
  rw [spatialDiv_sub hd_two hd_smul3, hsc 3] at htrue
  rw [spatialDiv_sub hd_two hd_smul1, hsc 1] at heq
  have hzero_smul : spatialDiv (fun y ↦ spatialDiv (spatialConvection u₀ u₀) y • u₀ y) x = 0 := by
    dsimp only [u₀, u, t]; linarith
  have htr3_true := trace_velGradMatrix_cube_eq_spatialDiv_three_halves hu_space hdiv x
  rw [spatialDiv_sub hd_outer hd_smul_three_halves, hsc (3 / 2 : ℝ), hzero_smul,
    mul_zero, sub_zero] at htr3_true
  apply harmonicCubic_refutes_literal_eq_tr3
  dsimp only
  change (velGradMatrix u₀ x ^ 3).trace =
    spatialDiv (fun y ↦ spatialConvection u₀ (spatialConvection u₀ u₀) y -
      (1 / 2 : ℝ) • (spatialDiv (spatialConvection u₀ u₀) y • u₀ y)) x
  rw [spatialDiv_sub hd_outer hd_smul_half, hsc (1 / 2 : ℝ), hzero_smul, mul_zero,
    sub_zero, htr3_true]

end StrainEvolution

/-! ### 5. Cubic strain trace evolution (line 319) and counterexample -/

section CubicStrainEvolution

/-- **Repaired evolution equation for $\mathrm{tr}(S^3)$ under $\partial_t - L^\star$ (line 319).**
For a classical 3D incompressible Navier–Stokes solution $(u, p)$ with $C^3$ spatial velocity slice,
$C^2$ pressure slice, and joint $C^2$ regularity at $(x, t)$, using $\mathrm{tr}(S^4) =
\frac{1}{2}|S|^4$ gives the leading coefficient $-\frac{3}{2}$ (rather than $-3$):
$(\partial_t - L^\star)\mathrm{tr}(S^3) = -\frac{3}{2}|S|^4 + \frac{3}{4}(|S|^2\|\omega\|^2 -
\|S\omega\|^2) - 6\nu \sum_{l,i,j,k} S^i_k (\partial_{x_l} S^j_i)(\partial_{x_l} S^k_j) -
3\rho^{-1} \sum_{i,j,k} S^i_k S^k_j \partial_{x_i}\partial_{x_j} p$. -/
theorem trace_strain_cube_sub_taylorAdjoint_eq
    {ρ ν : ℝ} {I : Set ℝ} {u : Vec3 → ℝ → Vec3} {p : Vec3 → ℝ → ℝ}
    (hns : IsClassicalNavierStokes3D ρ ν I u p) {x : Vec3} {t : ℝ} (ht : t ∈ I)
    (hu_space : ContDiff ℝ 3 (fun y ↦ u y t)) (hp_space : ContDiff ℝ 2 (fun y ↦ p y t))
    (hu_joint : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) :
    deriv (fun s ↦ (strainMatrix (fun y ↦ u y s) x ^ 3).trace) t -
      taylorAdjoint ν (fun y ↦ u y t)
        (fun y ↦ (strainMatrix (fun z ↦ u z t) y ^ 3).trace) x =
    -(3 / 2 : ℝ) * strainNormSq (fun y ↦ u y t) x ^ 2 +
      (3 / 4 : ℝ) * (strainNormSq (fun y ↦ u y t) x * ‖vecCurl (fun y ↦ u y t) x‖ ^ 2 -
        ‖matVec3 (strainMatrix (fun y ↦ u y t) x) (vecCurl (fun y ↦ u y t) x)‖ ^ 2) -
      6 * ν * ∑ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        strainMatrix (fun y ↦ u y t) x i k *
          fderiv ℝ (fun y ↦ strainMatrix (fun z ↦ u z t) y j i) x (single l 1) *
          fderiv ℝ (fun y ↦ strainMatrix (fun z ↦ u z t) y k j) x (single l 1) -
      3 * ρ⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        strainMatrix (fun y ↦ u y t) x i k * strainMatrix (fun y ↦ u y t) x k j *
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ p z t) y (single j 1)) x (single i 1) := by
  let u₀ : Vec3 → Vec3 := fun y ↦ u y t
  let p₀ : Vec3 → ℝ := fun y ↦ p y t
  let S₀ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ := strainMatrix u₀
  let dS : Fin 3 → Fin 3 → ℝ := fun i j ↦ deriv (fun s ↦ strainMatrix (fun y ↦ u y s) x i j) t
  have hcoord : ∀ m : Fin 3, ContDiff ℝ 3 (fun y ↦ u₀ y m) :=
    fun m ↦ (proj m : Vec3 →L[ℝ] ℝ).contDiff.comp hu_space
  have hS_cd : ∀ i j : Fin 3, ContDiff ℝ 2 (fun y ↦ S₀ y i j) := fun i j ↦ by
    rw [show (fun y ↦ S₀ y i j) = fun y ↦ (1 / 2 : ℝ) *
        (fderiv ℝ (fun z ↦ u₀ z i) y (single j 1) + fderiv ℝ (fun z ↦ u₀ z j) y (single i 1)) from
      funext fun y ↦ strainMatrix_apply u₀ y i j]
    exact contDiff_const.mul
      ((((hcoord i).fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const).add
        (((hcoord j).fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const))
  have hS_symm : ∀ (y : Vec3) (a b : Fin 3), S₀ y a b = S₀ y b a :=
    fun y a b ↦ congr_fun (congr_fun (strainMatrix_symm u₀ y) b) a
  have hdS_symm : ∀ a b : Fin 3, dS a b = dS b a := fun a b ↦ by
    dsimp only [dS]
    rw [show (fun s ↦ strainMatrix (fun y ↦ u y s) x a b) =
        fun s ↦ strainMatrix (fun y ↦ u y s) x b a from
      funext fun s ↦ congr_fun (congr_fun (strainMatrix_symm (fun y ↦ u y s) x) b) a]
  have htr3_expand : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      (M ^ 3).trace = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, M i j * M j k * M k i := fun M ↦ by
    rw [pow_three, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hdt_tr3 : deriv (fun s ↦ (strainMatrix (fun y ↦ u y s) x ^ 3).trace) t =
      3 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, S₀ x i k * S₀ x k j * dS j i := by
    have hfn : (fun s ↦ (strainMatrix (fun y ↦ u y s) x ^ 3).trace) =
        fun s ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          strainMatrix (fun y ↦ u y s) x i j * strainMatrix (fun y ↦ u y s) x j k *
            strainMatrix (fun y ↦ u y s) x k i :=
      funext fun s ↦ htr3_expand (strainMatrix (fun y ↦ u y s) x)
    have hdiff_ijk : ∀ i j k : Fin 3, DifferentiableAt ℝ
        (fun s ↦ strainMatrix (fun y ↦ u y s) x i j * strainMatrix (fun y ↦ u y s) x j k *
          strainMatrix (fun y ↦ u y s) x k i) t := fun i j k ↦
      (((hasDerivAt_strainMatrix hu_joint i j).mul
        (hasDerivAt_strainMatrix hu_joint j k)).mul
        (hasDerivAt_strainMatrix hu_joint k i)).differentiableAt
    have hdt_ijk : ∀ i j k : Fin 3, deriv
        (fun s ↦ strainMatrix (fun y ↦ u y s) x i j * strainMatrix (fun y ↦ u y s) x j k *
          strainMatrix (fun y ↦ u y s) x k i) t =
        (dS i j * S₀ x j k + S₀ x i j * dS j k) * S₀ x k i +
          S₀ x i j * S₀ x j k * dS k i := fun i j k ↦ by
      convert (((hasDerivAt_strainMatrix hu_joint i j).mul
        (hasDerivAt_strainMatrix hu_joint j k)).mul
        (hasDerivAt_strainMatrix hu_joint k i)).deriv using 1
      simp only [dS, S₀, u₀, Pi.mul_apply, (hasDerivAt_strainMatrix hu_joint i j).deriv,
        (hasDerivAt_strainMatrix hu_joint j k).deriv,
        (hasDerivAt_strainMatrix hu_joint k i).deriv]
    rw [hfn, deriv_fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
      DifferentiableAt.fun_sum fun k _ ↦ hdiff_ijk i j k]
    simp_rw [deriv_fun_sum fun j _ ↦ DifferentiableAt.fun_sum fun k _ ↦ hdiff_ijk _ j k,
      deriv_fun_sum fun k _ ↦ hdiff_ijk _ _ k, hdt_ijk]
    have hterm : ∀ i j k : Fin 3,
        (dS i j * S₀ x j k + S₀ x i j * dS j k) * S₀ x k i + S₀ x i j * S₀ x j k * dS k i =
        S₀ x j k * S₀ x k i * dS j i + S₀ x k i * S₀ x i j * dS k j +
          S₀ x i j * S₀ x j k * dS i k := fun i j k ↦ by
      rw [hdS_symm i j, hdS_symm j k, hdS_symm k i]; ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib]
    have h1 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, S₀ x j k * S₀ x k i * dS j i) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, S₀ x i k * S₀ x k j * dS j i := by
      simp only [Fin.sum_univ_three, Fin.isValue, hdS_symm 1 0, hdS_symm 2 0, hdS_symm 2 1,
        hS_symm x 1 0, hS_symm x 2 0, hS_symm x 2 1]; ring
    have h2 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, S₀ x k i * S₀ x i j * dS k j) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, S₀ x i k * S₀ x k j * dS j i := by
      simp only [Fin.sum_univ_three, Fin.isValue, hdS_symm 1 0, hdS_symm 2 0, hdS_symm 2 1,
        hS_symm x 1 0, hS_symm x 2 0, hS_symm x 2 1]; ring
    have h3 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, S₀ x i j * S₀ x j k * dS i k) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, S₀ x i k * S₀ x k j * dS j i := by
      simp only [Fin.sum_univ_three, Fin.isValue, hdS_symm 1 0, hdS_symm 2 0, hdS_symm 2 1,
        hS_symm x 1 0, hS_symm x 2 0, hS_symm x 2 1]; ring
    rw [h1, h2, h3]; ring
  have hadj_tr3 : taylorAdjoint ν u₀ (fun y ↦ (S₀ y ^ 3).trace) x =
      3 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        S₀ x i k * S₀ x k j * taylorAdjoint ν u₀ (fun y ↦ S₀ y j i) x +
      6 * ν * ∑ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        S₀ x i k * fderiv ℝ (fun y ↦ S₀ y j i) x (single l 1) *
          fderiv ℝ (fun y ↦ S₀ y k j) x (single l 1) := by
    have hfn : (fun y ↦ (S₀ y ^ 3).trace) =
        fun y ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, S₀ y i j * S₀ y j k * S₀ y k i :=
      funext fun y ↦ htr3_expand (S₀ y)
    have hcd3 : ∀ i j k : Fin 3, ContDiffAt ℝ 2 (fun y ↦ S₀ y i j * S₀ y j k * S₀ y k i) x :=
      fun i j k ↦ (((hS_cd i j).mul (hS_cd j k)).mul (hS_cd k i)).contDiffAt
    rw [hfn, taylorAdjoint_sum ν u₀ Finset.univ _ fun i _ ↦
      (ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦
        ((hS_cd i j).mul (hS_cd j k)).mul (hS_cd k i)).contDiffAt]
    simp_rw [taylorAdjoint_sum ν u₀ Finset.univ _ fun j _ ↦
        (ContDiff.sum fun k _ ↦ ((hS_cd _ j).mul (hS_cd j k)).mul (hS_cd k _)).contDiffAt,
      taylorAdjoint_sum ν u₀ Finset.univ _ fun k _ ↦ hcd3 _ _ k,
      taylorAdjoint_mul_three ν u₀ (hS_cd _ _).contDiffAt (hS_cd _ _).contDiffAt
        (hS_cd _ _).contDiffAt,
      Finset.sum_add_distrib]
    have hadj_symm : ∀ a b : Fin 3,
        taylorAdjoint ν u₀ (fun y ↦ S₀ y a b) x = taylorAdjoint ν u₀ (fun y ↦ S₀ y b a) x :=
      fun a b ↦ by
        rw [show (fun y ↦ S₀ y a b) = fun y ↦ S₀ y b a from funext fun y ↦ hS_symm y a b]
    have hfderiv_symm : ∀ (a b l : Fin 3),
        fderiv ℝ (fun y ↦ S₀ y a b) x (single l 1) = fderiv ℝ (fun y ↦ S₀ y b a) x (single l 1) :=
      fun a b l ↦ by
        rw [show (fun y ↦ S₀ y a b) = fun y ↦ S₀ y b a from funext fun y ↦ hS_symm y a b]
    have hA1 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          taylorAdjoint ν u₀ (fun y ↦ S₀ y i j) x * S₀ x j k * S₀ x k i) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          S₀ x i k * S₀ x k j * taylorAdjoint ν u₀ (fun y ↦ S₀ y j i) x := by
      simp only [Fin.sum_univ_three, Fin.isValue, hadj_symm 1 0, hadj_symm 2 0,
        hadj_symm 2 1, hS_symm x 1 0, hS_symm x 2 0, hS_symm x 2 1]; ring
    have hA2 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          S₀ x i j * taylorAdjoint ν u₀ (fun y ↦ S₀ y j k) x * S₀ x k i) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          S₀ x i k * S₀ x k j * taylorAdjoint ν u₀ (fun y ↦ S₀ y j i) x := by
      simp only [Fin.sum_univ_three, Fin.isValue, hadj_symm 1 0, hadj_symm 2 0,
        hadj_symm 2 1, hS_symm x 1 0, hS_symm x 2 0, hS_symm x 2 1]; ring
    have hA3 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          S₀ x i j * S₀ x j k * taylorAdjoint ν u₀ (fun y ↦ S₀ y k i) x) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          S₀ x i k * S₀ x k j * taylorAdjoint ν u₀ (fun y ↦ S₀ y j i) x := by
      simp only [Fin.sum_univ_three, Fin.isValue, hadj_symm 1 0, hadj_symm 2 0,
        hadj_symm 2 1, hS_symm x 1 0, hS_symm x 2 0, hS_symm x 2 1]; ring
    have hG1 : ∀ l : Fin 3, (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          fderiv ℝ (fun y ↦ S₀ y i j) x (single l 1) *
            fderiv ℝ (fun y ↦ S₀ y j k) x (single l 1) * S₀ x k i) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          S₀ x i k * fderiv ℝ (fun y ↦ S₀ y j i) x (single l 1) *
            fderiv ℝ (fun y ↦ S₀ y k j) x (single l 1) := fun l ↦ by
      simp only [Fin.sum_univ_three, Fin.isValue, hS_symm x 1 0, hS_symm x 2 0, hS_symm x 2 1,
        hfderiv_symm 1 0 l, hfderiv_symm 2 0 l, hfderiv_symm 2 1 l]; ring
    have hG2 : ∀ l : Fin 3, (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          fderiv ℝ (fun y ↦ S₀ y j k) x (single l 1) *
            fderiv ℝ (fun y ↦ S₀ y k i) x (single l 1) * S₀ x i j) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          S₀ x i k * fderiv ℝ (fun y ↦ S₀ y j i) x (single l 1) *
            fderiv ℝ (fun y ↦ S₀ y k j) x (single l 1) := fun l ↦ by
      simp only [Fin.sum_univ_three, Fin.isValue, hS_symm x 1 0, hS_symm x 2 0, hS_symm x 2 1,
        hfderiv_symm 1 0 l, hfderiv_symm 2 0 l, hfderiv_symm 2 1 l]; ring
    have hG3 : ∀ l : Fin 3, (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          fderiv ℝ (fun y ↦ S₀ y k i) x (single l 1) *
            fderiv ℝ (fun y ↦ S₀ y i j) x (single l 1) * S₀ x j k) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          S₀ x i k * fderiv ℝ (fun y ↦ S₀ y j i) x (single l 1) *
            fderiv ℝ (fun y ↦ S₀ y k j) x (single l 1) := fun l ↦ by
      simp only [Fin.sum_univ_three, Fin.isValue, hS_symm x 1 0, hS_symm x 2 0, hS_symm x 2 1,
        hfderiv_symm 1 0 l, hfderiv_symm 2 0 l, hfderiv_symm 2 1 l]; ring
    have hgrad_all : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          2 * ν * ∑ l : Fin 3,
            (fderiv ℝ (fun y ↦ S₀ y i j) x (single l 1) *
                fderiv ℝ (fun y ↦ S₀ y j k) x (single l 1) * S₀ x k i +
              fderiv ℝ (fun y ↦ S₀ y j k) x (single l 1) *
                fderiv ℝ (fun y ↦ S₀ y k i) x (single l 1) * S₀ x i j +
              fderiv ℝ (fun y ↦ S₀ y k i) x (single l 1) *
                fderiv ℝ (fun y ↦ S₀ y i j) x (single l 1) * S₀ x j k)) =
        6 * ν * ∑ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          S₀ x i k * fderiv ℝ (fun y ↦ S₀ y j i) x (single l 1) *
            fderiv ℝ (fun y ↦ S₀ y k j) x (single l 1) := by
      have hswap_l : ∀ F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, F i j k l) =
          ∑ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, F i j k l := by
        intro F
        have h1 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, F i j k l) =
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 3, F i j k l :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        have h2 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 3, F i j k l) =
            ∑ i : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, F i j k l :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        exact h1.trans (h2.trans Finset.sum_comm)
      simp_rw [← Finset.mul_sum]
      rw [hswap_l]
      simp only [Finset.sum_add_distrib]
      simp_rw [hG1, hG2, hG3]
      ring
    simp_rw [Finset.sum_add_distrib] at *
    rw [hA1, hA2, hA3, hgrad_all]; ring
  have htr4 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      S₀ x i k * S₀ x k j * (S₀ x ^ 2) j i) = (1 / 2 : ℝ) * strainNormSq u₀ x ^ 2 := by
    rw [← trace_strainMatrix_pow_four_eq (hns.spatialDiv_eq_zero ht x),
      show (4 : ℕ) = 2 + 2 by norm_num, pow_add, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    simp only [sq, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hdiag_curl : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      S₀ x i k * S₀ x k j * (if j = i then ‖vecCurl u₀ x‖ ^ 2 else 0)) =
      strainNormSq u₀ x * ‖vecCurl u₀ x‖ ^ 2 := by
    simp only [Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
      show (1 : Fin 3) = 0 ↔ False by decide, show (0 : Fin 3) = 1 ↔ False by decide,
      show (2 : Fin 3) = 0 ↔ False by decide, show (0 : Fin 3) = 2 ↔ False by decide,
      show (2 : Fin 3) = 1 ↔ False by decide, show (1 : Fin 3) = 2 ↔ False by decide,
      hS_symm x 1 0, hS_symm x 2 0, hS_symm x 2 1]
    rw [strainNormSq_def]
    have hs10 : strainMatrix u₀ x 1 0 = strainMatrix u₀ x 0 1 :=
      congr_fun (congr_fun (strainMatrix_symm u₀ x) 0) 1
    have hs20 : strainMatrix u₀ x 2 0 = strainMatrix u₀ x 0 2 :=
      congr_fun (congr_fun (strainMatrix_symm u₀ x) 0) 2
    have hs21 : strainMatrix u₀ x 2 1 = strainMatrix u₀ x 1 2 :=
      congr_fun (congr_fun (strainMatrix_symm u₀ x) 1) 2
    simp only [Fin.sum_univ_three, Fin.isValue, hs10, hs20, hs21]
    dsimp only [S₀]
    ring
  have hS_curl_norm : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      S₀ x i k * S₀ x k j * (vecCurl u₀ x j * vecCurl u₀ x i)) =
      ‖matVec3 (S₀ x) (vecCurl u₀ x)‖ ^ 2 := by
    rw [norm_sq_vec3_eq_sum]
    simp only [Fin.sum_univ_three, Fin.isValue, matVec3_apply, hS_symm x 1 0, hS_symm x 2 0,
      hS_symm x 2 1]; ring
  have hpress_symm : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      S₀ x i k * S₀ x k j * fderiv ℝ (fun y ↦ fderiv ℝ p₀ y (single i 1)) x (single j 1)) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        S₀ x i k * S₀ x k j * fderiv ℝ (fun y ↦ fderiv ℝ p₀ y (single j 1)) x (single i 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [snd_fderiv_symm hp_space.contDiffAt i j]
  rw [hdt_tr3, hadj_tr3]
  have hcomb : (3 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, S₀ x i k * S₀ x k j * dS j i) -
      (3 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        S₀ x i k * S₀ x k j * taylorAdjoint ν u₀ (fun y ↦ S₀ y j i) x +
        6 * ν * ∑ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          S₀ x i k * fderiv ℝ (fun y ↦ S₀ y j i) x (single l 1) *
            fderiv ℝ (fun y ↦ S₀ y k j) x (single l 1)) =
      3 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, S₀ x i k * S₀ x k j *
        (dS j i - taylorAdjoint ν u₀ (fun y ↦ S₀ y j i) x)) -
        6 * ν * ∑ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          S₀ x i k * fderiv ℝ (fun y ↦ S₀ y j i) x (single l 1) *
            fderiv ℝ (fun y ↦ S₀ y k j) x (single l 1) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hcomb]
  dsimp only [u₀, S₀]
  simp_rw [dS, strainMatrix_sub_taylorAdjoint_eq hns ht hu_space hp_space hu_joint]
  simp only [mul_sub, mul_add, mul_neg, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, mul_left_comm _ (1 / 4 : ℝ), mul_left_comm _ ρ⁻¹, ← Finset.mul_sum]
  dsimp only [u₀, p₀, S₀] at htr4 hdiag_curl hS_curl_norm hpress_symm
  rw [htr4, hdiag_curl, hS_curl_norm, hpress_symm]
  ring

/-- **Refutation of the literal $-3|S|^4$ coefficient on line 319.** On the stationary
hyperbolic-strain Navier–Stokes solution `(hyperbolicStrainVel, hyperbolicStrainPress)` with
$\rho = 1$ and $\nu = 1$ at $(x, t) = (0, 0)$, $|S(0, 0)|^2 = 2$ and
$(\partial_t - L^\star)\mathrm{tr}(S^3) = 0$, whereas the literal formula with $-3|S|^4$ yields
$-6 \ne 0$. -/
theorem hyperbolicStrain_refutes_literal_trace_strain_cube_evol :
    let u := hyperbolicStrainVel
    let p := hyperbolicStrainPress
    let x : Vec3 := 0
    let t : ℝ := 0
    deriv (fun s ↦ (strainMatrix (fun y ↦ u y s) x ^ 3).trace) t -
      taylorAdjoint 1 (fun y ↦ u y t)
        (fun y ↦ (strainMatrix (fun z ↦ u z t) y ^ 3).trace) x ≠
    -3 * strainNormSq (fun y ↦ u y t) x ^ 2 +
      (3 / 4 : ℝ) * (strainNormSq (fun y ↦ u y t) x * ‖vecCurl (fun y ↦ u y t) x‖ ^ 2 -
        ‖matVec3 (strainMatrix (fun y ↦ u y t) x) (vecCurl (fun y ↦ u y t) x)‖ ^ 2) -
      6 * 1 * ∑ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        strainMatrix (fun y ↦ u y t) x i k *
          fderiv ℝ (fun y ↦ strainMatrix (fun z ↦ u z t) y j i) x (single l 1) *
          fderiv ℝ (fun y ↦ strainMatrix (fun z ↦ u z t) y k j) x (single l 1) -
      3 * (1 : ℝ)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        strainMatrix (fun y ↦ u y t) x i k * strainMatrix (fun y ↦ u y t) x k j *
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ p z t) y (single j 1)) x (single i 1) := by
  intro u p x t heq
  have hu_cd : ContDiff ℝ 3 (Function.uncurry u) := by
    have hfun : Function.uncurry u =
        fun w : Vec3 × ℝ ↦ WithLp.toLp 2 ![w.1 0, -w.1 1, 0] := rfl
    rw [hfun]
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact (proj 0 : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_fst
    · exact ((proj 1 : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_fst).neg
    · exact contDiff_const
  have hu_space : ContDiff ℝ 3 (fun y ↦ u y t) :=
    hu_cd.comp (contDiff_id.prodMk (contDiff_const (c := t)))
  have hp_space : ContDiff ℝ 2 (fun y ↦ p y t) :=
    contDiff_const.mul (((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.pow 2).add
      ((proj 1 : Vec3 →L[ℝ] ℝ).contDiff.pow 2))
  have htrue := trace_strain_cube_sub_taylorAdjoint_eq
    (isClassicalNavierStokes3D_hyperbolicStrain 1) (x := x) (Set.mem_univ t) hu_space hp_space
    ((hu_cd.of_le (by norm_num)).contDiffAt (x := (x, t)))
  have hnorm : strainNormSq (fun y ↦ u y t) x = 2 := by
    have hd0 : ∀ j : Fin 3, fderiv ℝ (fun y : Vec3 ↦ u y t 0) x (single j 1) =
        if j = 0 then 1 else 0 := fun j ↦ by
      change fderiv ℝ (fun y : Vec3 ↦ y 0) x (single j 1) = _
      rw [(hasFDerivAt_coord 0 x).fderiv]; fin_cases j <;> simp
    have hd1 : ∀ j : Fin 3, fderiv ℝ (fun y : Vec3 ↦ u y t 1) x (single j 1) =
        if j = 1 then -1 else 0 := fun j ↦ by
      change fderiv ℝ (fun y : Vec3 ↦ -y 1) x (single j 1) = _
      rw [(hasFDerivAt_coord 1 x).fun_neg.fderiv]; fin_cases j <;> simp
    have hd2 : ∀ j : Fin 3, fderiv ℝ (fun y : Vec3 ↦ u y t 2) x (single j 1) = 0 := fun j ↦ by
      change fderiv ℝ (fun _ : Vec3 ↦ (0 : ℝ)) x (single j 1) = 0; simp
    rw [strainNormSq_def]
    simp only [Fin.sum_univ_three, Fin.isValue, strainMatrix_apply, velGradMatrix_apply,
      hd0, hd1, hd2, ↓reduceIte]; norm_num
  have hdiff : (3 / 2 : ℝ) * strainNormSq (fun y ↦ u y t) x ^ 2 = 0 := by linarith
  rw [hnorm] at hdiff; norm_num at hdiff

end CubicStrainEvolution

end Papers.arxiv_2101_00375
end
