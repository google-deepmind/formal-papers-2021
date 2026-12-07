module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amrita Ghosh, Barbara Niethammer, Juan J.
   L. Velazquez, "Revisiting Shikhmurzaev's approach to the contact line problem",
   arXiv:2112.12406 (v4), https://arxiv.org/abs/2112.12406. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.TangentialCalculus.Divergence
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Surface Differential Geometry, Moving-Interface Transport, and Rigid Solid Motion

This module formalizes the three-dimensional ambient vector and tensor calculus, tangential and
normal decompositions, mechanical pressure and deviatoric stress splittings, rigid solid kinematics,
moving-interface normal time derivatives, surface integration-by-parts identities, moving-domain
Reynolds transport formulas, and two-dimensional graph differential geometry underlying the moving
contact line theory of Ghosh, Niethammer, and Velázquez (`arXiv:2112.12406v4`).

All declarations build directly on `PaperLib.Geometry.TangentialCalculus` and the Frobenius
matrix inner product `⟪A, B⟫_ℝ` from `TauCeti.Analysis.Matrix.Frobenius` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2112_12406.ambientDivVec`, `Papers.arxiv_2112_12406.ambientDivTensor`,
  `Papers.arxiv_2112_12406.ambientLaplacianVec`, `Papers.arxiv_2112_12406.convectiveDerivVec`,
  `Papers.arxiv_2112_12406.symmGradVec`: ambient three-dimensional divergence, row-wise tensor
  divergence, vector Laplacian, convective derivative, and symmetric velocity gradient, with
  Leibniz, outer-product, contraction, and viscous-divergence (`2 div(Dv) = Δv + ∇(div v)`) laws.
* `Papers.arxiv_2112_12406.normalComp`, `Papers.arxiv_2112_12406.tangentialComp`: normal and
  tangential decomposition of ambient vectors with orthogonality and the Pythagorean identity.
* `Papers.arxiv_2112_12406.bulkMechPressure`, `Papers.arxiv_2112_12406.surfaceMechPressure`,
  `Papers.arxiv_2112_12406.bulkTracelessStress`,
  `Papers.arxiv_2112_12406.surfaceTracelessStress`,
  `Papers.arxiv_2112_12406.surfaceSymmGrad`: bulk and interfacial mechanical pressures, traceless
  deviatoric stress tensors, trace-vanishing theorems, and Frobenius contraction splittings.
* `Papers.arxiv_2112_12406.rigidVelocity`,
  `Papers.arxiv_2112_12406.ambientDivVec_rigidVelocity_eq_zero`,
  `Papers.arxiv_2112_12406.symmGradVec_rigidVelocity_eq_zero`: rigid-body solid velocity field
  `U(t) + ω(t) × x` and vanishing of its divergence and symmetric strain-rate tensor.
* `Papers.arxiv_2112_12406.normalTimeDeriv`, `Papers.arxiv_2112_12406.ambientNormalTimeDeriv`,
  `Papers.arxiv_2112_12406.interfaceVel`, `Papers.arxiv_2112_12406.interfaceNormalVel`,
  `Papers.arxiv_2112_12406.contactLineVel`: normal time derivative along evolving surfaces, chain
  rule equivalence with `∂_t φ + v_n (n · ∇φ)`, reparametrization invariance of normal interface
  velocity, and contact-line velocity.
* `Papers.arxiv_2112_12406.surface_ibp_scalar_tangentialFlux`,
  `Papers.arxiv_2112_12406.surface_ibp_inPlaneStress`,
  `Papers.arxiv_2112_12406.hasDerivAt_intervalIntegral_moving`,
  `Papers.arxiv_2112_12406.reynolds_transport_interval_weak`: curved-surface integration by parts
  with inward contact-line conormal `-nBdry` and moving-interval Reynolds transport theorems.
* `Papers.arxiv_2112_12406.graphOutwardNormal2D`,
  `Papers.arxiv_2112_12406.graphInwardLiquidNormal2D`,
  `Papers.arxiv_2112_12406.graphUnitTangent2D`, `Papers.arxiv_2112_12406.graphCurvature2D`:
  explicit two-dimensional free-surface graph geometry, kinematic free-boundary equivalence, normal
  time derivative formula, arc-length weak surface divergence, and extension-independent tangential
  gradient formula.

## Source correspondence

* `Revision_new.tex`, Section 2.1.1 (`(2.1)`, lines 193–196,
  349, 620): rigid solid velocity `v^S = U(t) + ω(t) ∧ x`, `div v^S = 0`, and `D v^S = 0`.
* `Revision_new.tex`, Section 2.3.1 (lines 618–620): bulk and surface
  mechanical pressures `P^ξ = -(1/3) tr S^ξ`, `P^s_i = -(1/2) tr S^s_i`, traceless stresses
  `S̃^ξ`, `S̃^s_i`, symmetric gradients `D v^ξ`, `D v^s_i`, and stress-power splittings.
* `Revision_new.tex`, Appendix A.1 (lines 1580–1611):
  ambient tensor contractions, spatial differential operators, and tangential-normal decomposition.
* `Revision_new.tex`, Appendix A.2 (lines 1615–1673): normal time
  derivative `∂_t^Σ`, weak surface divergences,
  reparametrization-invariant normal velocity, contact-line velocity, and moving-domain transport.
* `Revision_new.tex`, Section 3.1.1 (`(3.5)`–`(3.6)`, lines 1099–1108) and
  Appendix A.3 (lines 1674–1770): explicit two-dimensional
  graph unit normals, unit tangent, curvature, kinematic boundary condition, normal time derivative,
  surface divergence, and tangential gradient.

## Formalization Notes

None.
-/

public section

open Filter Function Matrix MeasureTheory Set TangentialCalculus
open scoped InnerProductSpace Interval Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

namespace Papers.arxiv_2112_12406

/-! ### 1. Ambient 3D Differential and Tensor Calculus, Decompositions, and Deviatoric Stresses -/

section AmbientCalculus

private noncomputable def matrixEntryCLM3 (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A i j)

private lemma differentiableAt_row3 {S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {x : Fin 3 → ℝ} (hS : DifferentiableAt ℝ S x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y j ↦ S y i j) x :=
  differentiableAt_pi.mpr fun j ↦ (matrixEntryCLM3 i j).differentiableAt.comp x hS

/-- Ambient divergence `div_x v(x) = tr(∇v(x))` of a three-dimensional vector field `v`. -/
def ambientDivVec (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : ℝ :=
  Matrix.trace (ambientJacobian v x)
theorem ambientDivVec_def (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ambientDivVec v x = Matrix.trace (ambientJacobian v x) := by rfl
@[simp, grind =] theorem ambientDivVec_apply (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ambientDivVec v x = ∑ i : Fin 3, fderiv ℝ (fun y ↦ v y i) x (Pi.single i 1) := by rfl

/-- Ambient row-wise divergence `(div_x S)_i = ∑_j ∂_j S_{ij}` of a second-order tensor field. -/
def ambientDivTensor (S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ ∑ j : Fin 3, fderiv ℝ (fun y ↦ S y i j) x (Pi.single j 1)
theorem ambientDivTensor_def (S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    ambientDivTensor S x = fun i ↦ ∑ j : Fin 3, fderiv ℝ (fun y ↦ S y i j) x (Pi.single j 1) := by
  rfl
@[simp, grind =] theorem ambientDivTensor_apply (S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3) :
    ambientDivTensor S x i = ∑ j : Fin 3, fderiv ℝ (fun y ↦ S y i j) x (Pi.single j 1) := by rfl

/-- Each entry of `ambientDivTensor S x` equals the vector divergence of the `i`-th row of `S`. -/
theorem ambientDivTensor_apply_eq_ambientDivVec (S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3) :
    ambientDivTensor S x i = ambientDivVec (fun y j ↦ S y i j) x := by rfl

/-- Componentwise ambient vector Laplacian `(Δv(x))_i = tr(∇² v_i(x))`. -/
def ambientLaplacianVec (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ Matrix.trace (ambientHessian (fun y ↦ v y i) x)
theorem ambientLaplacianVec_def (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ambientLaplacianVec v x = fun i ↦ Matrix.trace (ambientHessian (fun y ↦ v y i) x) := by rfl
@[simp, grind =] theorem ambientLaplacianVec_apply (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) (i : Fin 3) :
    ambientLaplacianVec v x i = Matrix.trace (ambientHessian (fun y ↦ v y i) x) := by rfl

/-- Ambient convective derivative `(v · ∇_x) v(x) = (∇v(x)) v(x)` of a vector field `v`. -/
def convectiveDerivVec (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ambientJacobian v x *ᵥ v x
theorem convectiveDerivVec_def (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    convectiveDerivVec v x = ambientJacobian v x *ᵥ v x := by rfl
@[simp, grind =] theorem convectiveDerivVec_apply (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) (i : Fin 3) :
    convectiveDerivVec v x i = (ambientJacobian v x *ᵥ v x) i := by rfl

/-- Symmetric ambient velocity gradient `Dv(x) = (1/2)(∇v(x) + ∇v(x)ᵀ)`. -/
def symmGradVec (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 : ℝ)⁻¹ • (ambientJacobian v x + (ambientJacobian v x)ᵀ)
theorem symmGradVec_def (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    symmGradVec v x = (2 : ℝ)⁻¹ • (ambientJacobian v x + (ambientJacobian v x)ᵀ) := by rfl
@[simp, grind =] theorem symmGradVec_apply (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ)
    (i j : Fin 3) :
    symmGradVec v x i j =
      (2 : ℝ)⁻¹ * (ambientJacobian v x i j + ambientJacobian v x j i) := by rfl

/-- Symmetry of the rate-of-strain tensor `symmGradVec v x`. -/
@[simp] theorem transpose_symmGradVec (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    (symmGradVec v x)ᵀ = symmGradVec v x := by ext i j; simp [symmGradVec_apply, add_comm]

/-- The trace of `symmGradVec v x` equals `ambientDivVec v x`. -/
theorem trace_symmGradVec (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Matrix.trace (symmGradVec v x) = ambientDivVec v x := by
  rw [symmGradVec_def, trace_smul, trace_add, trace_transpose, smul_eq_mul, ← ambientDivVec_def]
  ring

/-- The ambient divergence of a constant vector field vanishes. -/
theorem ambientDivVec_const (c : Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    ambientDivVec (fun _ ↦ c) x = 0 := by
  rw [ambientDivVec_def, ambientJacobian_const, trace_zero]

/-- Linearity of `ambientDivVec` under addition of differentiable vector fields. -/
theorem ambientDivVec_add {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ambientDivVec (fun y ↦ u y + v y) x = ambientDivVec u x + ambientDivVec v x := by
  rw [ambientDivVec_def, ambientJacobian_add hu hv, trace_add, ← ambientDivVec_def,
    ← ambientDivVec_def]

/-- Linearity of `ambientDivVec` under subtraction of differentiable vector fields. -/
theorem ambientDivVec_sub {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ambientDivVec (fun y ↦ u y - v y) x = ambientDivVec u x - ambientDivVec v x := by
  rw [ambientDivVec_def, ambientJacobian_sub hu hv, trace_sub, ← ambientDivVec_def,
    ← ambientDivVec_def]

/-- Linearity of `ambientDivVec` over finite sums of differentiable vector fields. -/
theorem ambientDivVec_sum {ι : Type*} (s : Finset ι) {g : ι → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} (hg : ∀ a ∈ s, DifferentiableAt ℝ (g a) x) :
    ambientDivVec (fun y ↦ ∑ a ∈ s, g a y) x = ∑ a ∈ s, ambientDivVec (g a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hgs : ∀ b ∈ s, DifferentiableAt ℝ (g b) x := fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    rw [ambientDivVec_add (hg a (Finset.mem_insert_self a s)) (DifferentiableAt.fun_sum hgs),
      ih hgs]

/-- Ambient scalar-vector product rule: `div_x (f • v) = f * div_x v + v ⬝ᵥ ∇_x f`. -/
theorem ambientDivVec_smul {f : (Fin 3 → ℝ) → ℝ} {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hv : DifferentiableAt ℝ v x) :
    ambientDivVec (fun y ↦ f y • v y) x =
      f x * ambientDivVec v x + dotProduct (v x) (ambientGrad f x) := by
  rw [ambientDivVec_def, ambientJacobian_scalar_mul hf hv, trace_add, trace_smul, smul_eq_mul,
    trace_vecMulVec, ← ambientDivVec_def]

/-- Ambient tensor-vector contraction divergence rule:
`div_x (Sᵀ v) = (div_x S) ⬝ᵥ v + ⟪S, ∇_x v⟫_ℝ`. -/
theorem ambientDivVec_transpose_mulVec {S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hS : DifferentiableAt ℝ S x) (hv : DifferentiableAt ℝ v x) :
    ambientDivVec (fun y ↦ (S y)ᵀ *ᵥ v y) x =
      dotProduct (ambientDivTensor S x) (v x) + ⟪S x, ambientJacobian v x⟫_ℝ := by
  have heq : (fun y ↦ (S y)ᵀ *ᵥ v y) = fun y ↦ ∑ i : Fin 3, v y i • fun j ↦ S y i j := by
    funext y; ext j; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [heq, ambientDivVec_sum Finset.univ (fun i _ ↦
    (differentiableAt_pi.mp hv i).fun_smul (differentiableAt_row3 hS i))]
  have hterm (i : Fin 3) : ambientDivVec (fun y ↦ v y i • fun j ↦ S y i j) x =
      ambientDivTensor S x i * v x i + ∑ j : Fin 3, S x i j * ambientJacobian v x i j := by
    rw [ambientDivVec_smul (differentiableAt_pi.mp hv i) (differentiableAt_row3 hS i),
      ← ambientDivTensor_apply_eq_ambientDivVec, mul_comm (v x i)]
    rfl
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Matrix.frobenius_real_inner_eq_sum_mul]; rfl

/-- Symmetric ambient tensor-vector contraction divergence rule: when `(S y)ᵀ = S y`,
`div_x (S v) = (div_x S) ⬝ᵥ v + ⟪S, ∇_x v⟫_ℝ`. -/
theorem ambientDivVec_mulVec_of_isSymm {S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hS : DifferentiableAt ℝ S x) (hv : DifferentiableAt ℝ v x) (hsymm : ∀ y, (S y)ᵀ = S y) :
    ambientDivVec (fun y ↦ S y *ᵥ v y) x =
      dotProduct (ambientDivTensor S x) (v x) + ⟪S x, ambientJacobian v x⟫_ℝ := by
  simpa only [hsymm] using ambientDivVec_transpose_mulVec hS hv

/-- Ambient divergence of an outer-product tensor `a ⊗ b`:
`div_x (a ⊗ b) = (div_x b) • a + (∇_x a) b`. -/
theorem ambientDivTensor_vecMulVec {a b : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    ambientDivTensor (fun y ↦ Matrix.vecMulVec (a y) (b y)) x =
      ambientDivVec b x • a x + ambientJacobian a x *ᵥ b x := by
  ext i; rw [ambientDivTensor_apply_eq_ambientDivVec]
  change ambientDivVec (fun y ↦ a y i • b y) x = _
  rw [ambientDivVec_smul (differentiableAt_pi.mp ha i) hb, mul_comm (a x i), dotProduct_comm]; rfl

/-- Ambient divergence of a scalar multiple of the identity matrix: `div_x (p • 1) = ∇_x p`. -/
theorem ambientDivTensor_smul_one (p : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    ambientDivTensor (fun y ↦ p y • (1 : Matrix (Fin 3) (Fin 3) ℝ)) x = ambientGrad p x := by
  ext i; rw [ambientDivTensor_apply, ambientGrad_apply]
  have hterm (j : Fin 3) : (fun y ↦ (p y • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j) =
      if i = j then p else fun _ ↦ 0 := by
    funext y; by_cases hij : i = j <;> simp [hij]
  simp_rw [hterm]; rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Linearity of `ambientDivTensor` under addition of differentiable tensor fields. -/
theorem ambientDivTensor_add {A B : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    ambientDivTensor (fun y ↦ A y + B y) x = ambientDivTensor A x + ambientDivTensor B x := by
  ext i; exact ambientDivVec_add (differentiableAt_row3 hA i) (differentiableAt_row3 hB i)

/-- Linearity of `ambientDivTensor` under subtraction of differentiable tensor fields. -/
theorem ambientDivTensor_sub {A B : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    ambientDivTensor (fun y ↦ A y - B y) x = ambientDivTensor A x - ambientDivTensor B x := by
  ext i; exact ambientDivVec_sub (differentiableAt_row3 hA i) (differentiableAt_row3 hB i)

/-- Constant-scalar linearity of `ambientDivTensor`. -/
theorem ambientDivTensor_const_smul (c : ℝ) {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {x : Fin 3 → ℝ} (hA : DifferentiableAt ℝ A x) :
    ambientDivTensor (fun y ↦ c • A y) x = c • ambientDivTensor A x := by
  ext i; rw [ambientDivTensor_apply_eq_ambientDivVec, Pi.smul_apply, smul_eq_mul]
  change ambientDivVec (fun y ↦ c • fun j ↦ A y i j) x = _
  rw [ambientDivVec_def, ambientJacobian_smul c (differentiableAt_row3 hA i), trace_smul,
    smul_eq_mul, ← ambientDivVec_def, ← ambientDivTensor_apply_eq_ambientDivVec]

/-- Viscous symmetric-gradient divergence identity for `C²` vector fields:
`div_x (2 Dv) = Δv + ∇_x (div_x v)`. -/
theorem ambientDivTensor_two_smul_symmGradVec {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hv : ContDiffAt ℝ 2 v x) :
    ambientDivTensor (fun y ↦ (2 : ℝ) • symmGradVec v y) x =
      ambientLaplacianVec v x + ambientGrad (ambientDivVec v) x := by
  have hvk (k : Fin 3) : ContDiffAt ℝ 2 (fun y ↦ v y k) x :=
    ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) k).contDiffAt).comp x hv
  have hdiff_grad (k j : Fin 3) :
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z k) y (Pi.single j 1)) x :=
    differentiableAt_pi.mp (differentiableAt_ambientGrad_of_contDiffAt_two (hvk k)) j
  have htwo : (fun y ↦ (2 : ℝ) • symmGradVec v y) =
      fun y ↦ ambientJacobian v y + (ambientJacobian v y)ᵀ := by
    funext y; ext a b; simp [symmGradVec_apply]
  rw [htwo]; ext i
  rw [ambientDivTensor_apply, Pi.add_apply, ambientLaplacianVec_apply, ambientGrad_apply]
  have hentry (j : Fin 3) : (fun y ↦ (ambientJacobian v y + (ambientJacobian v y)ᵀ) i j) =
      fun y ↦ fderiv ℝ (fun z ↦ v z i) y (Pi.single j 1) +
        fderiv ℝ (fun z ↦ v z j) y (Pi.single i 1) := rfl
  simp_rw [hentry]
  have hsum_step (j : Fin 3) :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z i) y (Pi.single j 1) +
          fderiv ℝ (fun z ↦ v z j) y (Pi.single i 1)) x (Pi.single j 1) =
        ambientHessian (fun z ↦ v z i) x j j + ambientHessian (fun z ↦ v z j) x j i := by
    have hadd := fderiv_add (hdiff_grad i j) (hdiff_grad j i)
    have hcomm : ambientHessian (fun z ↦ v z j) x i j = ambientHessian (fun z ↦ v z j) x j i := by
      simpa [Matrix.transpose_apply] using
        congrFun (congrFun (transpose_ambientHessian (hvk j)) j) i
    exact (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) hadd).trans
      (congrArg (ambientHessian (fun z ↦ v z i) x j j + ·) hcomm)
  simp_rw [hsum_step, Finset.sum_add_distrib]; congr 1
  have hdiv_sum : ambientDivVec v =
      fun y ↦ ∑ j : Fin 3, fderiv ℝ (fun z ↦ v z j) y (Pi.single j 1) :=
    funext fun y ↦ ambientDivVec_apply v y
  rw [hdiv_sum, fderiv_fun_sum fun j _ ↦ hdiff_grad j j]; simp [ambientHessian_apply]

/-- For an incompressible `C²` vector field (`div_x v = 0` near `x`), `div_x (2 Dv)(x) = Δv(x)`. -/
theorem ambientDivTensor_two_smul_symmGradVec_of_div_eq_zero {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} (hv : ContDiffAt ℝ 2 v x) (hdiv : ∀ᶠ y in 𝓝 x, ambientDivVec v y = 0) :
    ambientDivTensor (fun y ↦ (2 : ℝ) • symmGradVec v y) x = ambientLaplacianVec v x := by
  rw [ambientDivTensor_two_smul_symmGradVec hv, ambientGrad_eq_of_eventuallyEq hdiv,
    ambientGrad_const, add_zero]

end AmbientCalculus

/-! ### 1b. Tangential/Normal Vector Decomposition and Deviatoric Stress Splittings -/

section DecompositionAndStress

/-- Scalar normal component `w_n = w ⬝ᵥ n` of a vector `w` with respect to `n`. -/
def normalComp (w n : Fin 3 → ℝ) : ℝ := dotProduct w n
theorem normalComp_def (w n : Fin 3 → ℝ) : normalComp w n = dotProduct w n := by rfl
@[simp, grind =] theorem normalComp_apply (w n : Fin 3 → ℝ) :
    normalComp w n = dotProduct w n := by rfl

/-- Tangential vector component `w_τ = (I - n ⊗ n) w` of `w` with respect to `n`. -/
def tangentialComp (w n : Fin 3 → ℝ) : Fin 3 → ℝ := tangentProj n *ᵥ w
theorem tangentialComp_def (w n : Fin 3 → ℝ) : tangentialComp w n = tangentProj n *ᵥ w := by rfl
@[simp, grind =] theorem tangentialComp_apply (w n : Fin 3 → ℝ) (i : Fin 3) :
    tangentialComp w n i = (tangentProj n *ᵥ w) i := by rfl

/-- Decomposition `w = tangentialComp w n + normalComp w n • n`. -/
theorem eq_tangentialComp_add_normalComp (w n : Fin 3 → ℝ) :
    w = tangentialComp w n + normalComp w n • n := by
  rw [tangentialComp_def, normalComp_def, tangentProj_mulVec, dotProduct_comm, sub_add_cancel]

/-- For a unit normal `n`, `tangentialComp w n` is tangential (`n ⬝ᵥ w_τ = 0`). -/
theorem isTangentialVec_tangentialComp {n : Fin 3 → ℝ} (hn : IsUnitNormal n) (w : Fin 3 → ℝ) :
    IsTangentialVec n (tangentialComp w n) := isTangentialVec_tangentProj_mulVec hn w

/-- Orthogonality of `tangentialComp w n` and a unit normal `n`. -/
theorem dotProduct_tangentialComp_normal {n : Fin 3 → ℝ} (hn : IsUnitNormal n) (w : Fin 3 → ℝ) :
    dotProduct (tangentialComp w n) n = 0 := by
  rw [dotProduct_comm]; exact dotProduct_self_tangentProj_mulVec hn w

/-- Orthogonality of `w_τ` and the normal vector piece `w_n • n`. -/
theorem dotProduct_tangentialComp_smul_normal {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (w : Fin 3 → ℝ) : dotProduct (tangentialComp w n) (normalComp w n • n) = 0 := by
  rw [dotProduct_smul, dotProduct_tangentialComp_normal hn, smul_zero]

/-- Pythagorean identity `w ⬝ᵥ w = w_τ ⬝ᵥ w_τ + w_n ^ 2` for a unit normal `n`. -/
theorem dotProduct_self_eq_tangentialComp_add_sq_normalComp {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (w : Fin 3 → ℝ) :
    dotProduct w w =
      dotProduct (tangentialComp w n) (tangentialComp w n) + (normalComp w n) ^ 2 := by
  conv_lhs => rw [eq_tangentialComp_add_normalComp w n]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_tangentialComp_smul_normal hn w,
    dotProduct_comm (normalComp w n • n), dotProduct_tangentialComp_smul_normal hn w,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hn.dotProduct_self]; ring

/-- Bulk mechanical pressure `P = -(1/3) tr(S)` of a three-dimensional stress tensor `S`. -/
def bulkMechPressure (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := -(3 : ℝ)⁻¹ * Matrix.trace S
theorem bulkMechPressure_def (S : Matrix (Fin 3) (Fin 3) ℝ) :
    bulkMechPressure S = -(3 : ℝ)⁻¹ * Matrix.trace S := by rfl
@[simp, grind =] theorem bulkMechPressure_apply (S : Matrix (Fin 3) (Fin 3) ℝ) :
    bulkMechPressure S = -(3 : ℝ)⁻¹ * Matrix.trace S := by rfl

/-- Surface mechanical pressure `P^s = -(1/2) tr(S)` of a two-dimensional interfacial stress `S`. -/
def surfaceMechPressure (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := -(2 : ℝ)⁻¹ * Matrix.trace S
theorem surfaceMechPressure_def (S : Matrix (Fin 3) (Fin 3) ℝ) :
    surfaceMechPressure S = -(2 : ℝ)⁻¹ * Matrix.trace S := by rfl
@[simp, grind =] theorem surfaceMechPressure_apply (S : Matrix (Fin 3) (Fin 3) ℝ) :
    surfaceMechPressure S = -(2 : ℝ)⁻¹ * Matrix.trace S := by rfl

/-- Traceless (deviatoric) part `S̃ = S + P I` of a bulk stress tensor `S`. -/
def bulkTracelessStress (S : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  S + bulkMechPressure S • (1 : Matrix (Fin 3) (Fin 3) ℝ)
theorem bulkTracelessStress_def (S : Matrix (Fin 3) (Fin 3) ℝ) :
    bulkTracelessStress S = S + bulkMechPressure S • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
@[simp, grind =] theorem bulkTracelessStress_apply (S : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    bulkTracelessStress S i j =
      S i j + bulkMechPressure S * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by rfl

/-- Traceless (deviatoric) part `S̃^s = S + P^s (I - n ⊗ n)` of an interfacial stress tensor `S`. -/
def surfaceTracelessStress (n : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  S + surfaceMechPressure S • tangentProj n
theorem surfaceTracelessStress_def (n : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    surfaceTracelessStress n S = S + surfaceMechPressure S • tangentProj n := by rfl
@[simp, grind =] theorem surfaceTracelessStress_apply (n : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) :
    surfaceTracelessStress n S i j = S i j + surfaceMechPressure S * tangentProj n i j := by rfl

/-- Symmetric surface velocity gradient `D_Γ v = (1/2) P (∇_Γ^{dir} v + (∇_Γ^{dir} v)ᵀ) P`. -/
def surfaceSymmGrad (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (2 : ℝ)⁻¹ • (tangentProj n * (dirVecSurfaceGrad n v x + (dirVecSurfaceGrad n v x)ᵀ) *
    tangentProj n)
theorem surfaceSymmGrad_def (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    surfaceSymmGrad n v x = (2 : ℝ)⁻¹ • (tangentProj n *
      (dirVecSurfaceGrad n v x + (dirVecSurfaceGrad n v x)ᵀ) * tangentProj n) := by rfl
@[simp, grind =] theorem surfaceSymmGrad_apply (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) (i j : Fin 3) :
    surfaceSymmGrad n v x i j = (2 : ℝ)⁻¹ * ((tangentProj n *
      (dirVecSurfaceGrad n v x + (dirVecSurfaceGrad n v x)ᵀ) * tangentProj n) i j) := by rfl

/-- The bulk deviatoric stress `bulkTracelessStress S` has zero trace. -/
theorem trace_bulkTracelessStress (S : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.trace (bulkTracelessStress S) = 0 := by
  rw [bulkTracelessStress_def, trace_add, trace_smul, trace_one, Fintype.card_fin,
    bulkMechPressure_def, smul_eq_mul]; ring

/-- Symmetry of `bulkTracelessStress S` when `S` is symmetric. -/
theorem transpose_bulkTracelessStress {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : Sᵀ = S) :
    (bulkTracelessStress S)ᵀ = bulkTracelessStress S := by
  rw [bulkTracelessStress_def, transpose_add, transpose_smul, transpose_one, hS]

/-- For a unit normal `n` and an in-plane stress `S`, `surfaceTracelessStress n S` is in-plane. -/
theorem isInPlaneTensor_surfaceTracelessStress {n : Fin 3 → ℝ} {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hn : IsUnitNormal n) (hS : IsInPlaneTensor n S) :
    IsInPlaneTensor n (surfaceTracelessStress n S) := by
  rw [surfaceTracelessStress_def]
  exact hS.add ((isInPlaneTensor_tangentProj hn).smul (surfaceMechPressure S))

/-- Trace-vanishing of `surfaceTracelessStress n S` for any unit normal `n`. -/
theorem trace_surfaceTracelessStress_eq_zero {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (S : Matrix (Fin 3) (Fin 3) ℝ) : Matrix.trace (surfaceTracelessStress n S) = 0 := by
  rw [surfaceTracelessStress_def, trace_add, trace_smul, trace_tangentProj_eq_two hn,
    surfaceMechPressure_def, smul_eq_mul]; ring

/-- For a unit normal `n` and an in-plane stress `S`, `surfaceTracelessStress n S` has zero trace
and remains in-plane. -/
theorem trace_surfaceTracelessStress {n : Fin 3 → ℝ} {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hn : IsUnitNormal n) (hS : IsInPlaneTensor n S) :
    Matrix.trace (surfaceTracelessStress n S) = 0 ∧
      IsInPlaneTensor n (surfaceTracelessStress n S) :=
  ⟨trace_surfaceTracelessStress_eq_zero hn S, isInPlaneTensor_surfaceTracelessStress hn hS⟩

/-- Symmetry of `surfaceTracelessStress n S` when `S` is symmetric. -/
theorem transpose_surfaceTracelessStress (n : Fin 3 → ℝ) {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : Sᵀ = S) : (surfaceTracelessStress n S)ᵀ = surfaceTracelessStress n S := by
  rw [surfaceTracelessStress_def, transpose_add, transpose_smul, transpose_tangentProj, hS]

/-- Symmetry of `surfaceSymmGrad n v x`. -/
@[simp] theorem transpose_surfaceSymmGrad (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : (surfaceSymmGrad n v x)ᵀ = surfaceSymmGrad n v x := by
  rw [surfaceSymmGrad_def, transpose_smul, transpose_mul, transpose_mul, transpose_tangentProj,
    transpose_add, transpose_transpose, add_comm (dirVecSurfaceGrad n v x)ᵀ, Matrix.mul_assoc]

/-- For a unit normal `n`, `surfaceSymmGrad n v x` is an in-plane tensor. -/
theorem isInPlaneTensor_surfaceSymmGrad {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    IsInPlaneTensor n (surfaceSymmGrad n v x) := by
  rw [surfaceSymmGrad_def]; exact (isInPlaneTensor_sandwich hn _).smul (2 : ℝ)⁻¹

/-- For a unit normal `n`, `tr(surfaceSymmGrad n v x) = vecSurfaceDiv n v x`. -/
theorem trace_surfaceSymmGrad {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Matrix.trace (surfaceSymmGrad n v x) = vecSurfaceDiv n v x := by
  let P := tangentProj n
  let G := dirVecSurfaceGrad n v x
  have hGP : G * P = G := by
    dsimp only [G, P]; rw [dirVecSurfaceGrad_def, Matrix.mul_assoc, tangentProj_mul_tangentProj hn]
  have htr1 : Matrix.trace (P * G * P) = vecSurfaceDiv n v x := by
    rw [trace_mul_comm, ← Matrix.mul_assoc]; dsimp only [P]
    rw [tangentProj_mul_tangentProj hn, trace_mul_comm]
    change Matrix.trace (G * P) = _; rw [hGP, vecSurfaceDiv_def]
  have htr2 : Matrix.trace (P * Gᵀ * P) = vecSurfaceDiv n v x := by
    have htrT : (P * G * P)ᵀ = P * Gᵀ * P := by
      dsimp only [P]; rw [transpose_mul, transpose_mul, transpose_tangentProj, Matrix.mul_assoc]
    rw [← htrT, trace_transpose, htr1]
  rw [surfaceSymmGrad_def, trace_smul, Matrix.mul_add, Matrix.add_mul, trace_add]
  change (2 : ℝ)⁻¹ • (Matrix.trace (P * G * P) + Matrix.trace (P * Gᵀ * P)) = _
  rw [htr1, htr2, smul_eq_mul]; ring

private lemma frobenius_smul_left (c : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by simpa using Matrix.frobenius_inner_smul_left c A B

private lemma frobenius_smul_right (c : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by rw [real_inner_comm, frobenius_smul_left, real_inner_comm]

private lemma frobenius_inner_transpose_right_of_isSymm {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Aᵀ = A) (B : Matrix (Fin 3) (Fin 3) ℝ) : ⟪A, Bᵀ⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [frobenius_inner_eq_trace_transpose_mul, frobenius_inner_eq_trace_transpose_mul, hA,
    ← trace_transpose (A * Bᵀ), transpose_mul, transpose_transpose, hA, trace_mul_comm]

/-- Contracting any symmetric tensor `A` against `symmGradVec v x` agrees with contracting against
`ambientJacobian v x`. -/
theorem frobenius_inner_symmGradVec_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = A)
    (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ⟪A, symmGradVec v x⟫_ℝ = ⟪A, ambientJacobian v x⟫_ℝ := by
  rw [symmGradVec_def, frobenius_smul_right, inner_add_right,
    frobenius_inner_transpose_right_of_isSymm hA]; ring

/-- Bulk stress-power splitting: for a symmetric bulk stress `S`,
`⟪S, ∇_x v(x)⟫_ℝ = ⟪bulkTracelessStress S, Dv(x)⟫_ℝ - bulkMechPressure S * div_x v(x)`. -/
theorem frobenius_inner_ambientJacobian_eq_traceless {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : Sᵀ = S)
    (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ⟪S, ambientJacobian v x⟫_ℝ =
      ⟪bulkTracelessStress S, symmGradVec v x⟫_ℝ - bulkMechPressure S * ambientDivVec v x := by
  have hsplit : S = bulkTracelessStress S - bulkMechPressure S • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    by rw [bulkTracelessStress_def, add_sub_cancel_right]
  have hone : ⟪(1 : Matrix (Fin 3) (Fin 3) ℝ), ambientJacobian v x⟫_ℝ = ambientDivVec v x := by
    rw [frobenius_inner_eq_trace_transpose_mul, transpose_one, Matrix.one_mul, ambientDivVec_def]
  conv_lhs => rw [hsplit]
  rw [inner_sub_left, frobenius_smul_left, hone,
    frobenius_inner_symmGradVec_eq (transpose_bulkTracelessStress hS)]

/-- Contracting any symmetric in-plane tensor `A` against `surfaceSymmGrad n v x` agrees with
contracting against `dirVecSurfaceGrad n v x`. -/
theorem frobenius_inner_surfaceSymmGrad_eq {n : Fin 3 → ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hAsymm : Aᵀ = A) (hAin : IsInPlaneTensor n A) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : ⟪A, surfaceSymmGrad n v x⟫_ℝ = ⟪A, dirVecSurfaceGrad n v x⟫_ℝ := by
  rw [surfaceSymmGrad_def, frobenius_smul_right, real_inner_comm,
    frobenius_inner_sandwich_eq_of_isInPlaneTensor hAin, real_inner_comm, inner_add_right,
    frobenius_inner_transpose_right_of_isSymm hAsymm]; ring

/-- Surface stress-power splitting: for a unit normal `n` and a symmetric in-plane stress `S`,
`⟪S, ∇_Γ^{dir} v(x)⟫_ℝ = ⟪surfaceTracelessStress n S, D_Γ v(x)⟫_ℝ - P^s * div_Γ v(x)`. -/
theorem frobenius_inner_dirVecSurfaceGrad_eq_traceless {n : Fin 3 → ℝ}
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hn : IsUnitNormal n) (hSsymm : Sᵀ = S)
    (hSin : IsInPlaneTensor n S) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ⟪S, dirVecSurfaceGrad n v x⟫_ℝ =
      ⟪surfaceTracelessStress n S, surfaceSymmGrad n v x⟫_ℝ -
        surfaceMechPressure S * vecSurfaceDiv n v x := by
  have hsplit : S = surfaceTracelessStress n S - surfaceMechPressure S • tangentProj n := by
    rw [surfaceTracelessStress_def, add_sub_cancel_right]
  have hproj : ⟪tangentProj n, dirVecSurfaceGrad n v x⟫_ℝ = vecSurfaceDiv n v x := by
    rw [frobenius_inner_eq_trace_transpose_mul, transpose_tangentProj, dirVecSurfaceGrad_def,
      trace_mul_comm, Matrix.mul_assoc, tangentProj_mul_tangentProj hn, ← dirVecSurfaceGrad_def,
      ← vecSurfaceDiv_def]
  conv_lhs => rw [hsplit]
  rw [inner_sub_left, frobenius_smul_left, hproj,
    frobenius_inner_surfaceSymmGrad_eq (transpose_surfaceTracelessStress n hSsymm)
      (isInPlaneTensor_surfaceTracelessStress hn hSin)]

/-- Covariant-gradient surface stress-power splitting for a symmetric in-plane stress `S`. -/
theorem frobenius_inner_covVecSurfaceGrad_eq_traceless {n : Fin 3 → ℝ}
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hn : IsUnitNormal n) (hSsymm : Sᵀ = S)
    (hSin : IsInPlaneTensor n S) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ⟪S, covVecSurfaceGrad n v x⟫_ℝ =
      ⟪surfaceTracelessStress n S, surfaceSymmGrad n v x⟫_ℝ -
        surfaceMechPressure S * vecSurfaceDiv n v x := by
  rw [frobenius_inner_covVecSurfaceGrad_eq hSin,
    frobenius_inner_dirVecSurfaceGrad_eq_traceless hn hSsymm hSin]

end DecompositionAndStress

/-! ### 2. Rigid Solid Motion -/

section RigidSolidMotion

/-- Velocity field `v^S(x, t) = U(t) + ω(t) × x` of a rigid solid with translational velocity `U(t)`
and angular velocity `ω(t)`. -/
def rigidVelocity (U ω : ℝ → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  U t + crossProduct (ω t) x
theorem rigidVelocity_def (U ω : ℝ → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (t : ℝ) :
    rigidVelocity U ω x t = U t + crossProduct (ω t) x := by rfl
@[simp, grind =] theorem rigidVelocity_apply (U ω : ℝ → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (t : ℝ)
    (i : Fin 3) : rigidVelocity U ω x t i = U t i + crossProduct (ω t) x i := by rfl

/-- Smoothness of the spatial rigid velocity field `x ↦ rigidVelocity U ω x t`. -/
theorem contDiff_rigidVelocity (U ω : ℝ → (Fin 3 → ℝ)) (t : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x ↦ rigidVelocity U ω x t) := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (crossProduct (ω t)).toContinuousLinearMap
  change ContDiff ℝ n (fun x ↦ U t + L x)
  exact contDiff_const.add L.contDiff

/-- Ambient Jacobian of `x ↦ rigidVelocity U ω x t` at `x`: entry `(i, j)` is `(ω(t) × e_j)_i`. -/
theorem ambientJacobian_rigidVelocity_apply (U ω : ℝ → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (t : ℝ)
    (i j : Fin 3) :
    ambientJacobian (fun y ↦ rigidVelocity U ω y t) x i j =
      crossProduct (ω t) (Pi.single j 1) i := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (crossProduct (ω t)).toContinuousLinearMap
  let pi_i : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hfd : HasFDerivAt (fun y : Fin 3 → ℝ ↦ U t + L y) L x := by
    simpa [zero_add] using (hasFDerivAt_const (U t) x).add L.hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ rigidVelocity U ω y t i) (pi_i.comp L) x :=
    pi_i.hasFDerivAt.comp x hfd
  rw [ambientJacobian_apply, hcomp.fderiv]; rfl

/-- Skew-symmetry of the ambient Jacobian of a rigid velocity field. -/
theorem transpose_ambientJacobian_rigidVelocity (U ω : ℝ → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (t : ℝ) :
    (ambientJacobian (fun y ↦ rigidVelocity U ω y t) x)ᵀ =
      -ambientJacobian (fun y ↦ rigidVelocity U ω y t) x := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, ambientJacobian_rigidVelocity_apply]
  fin_cases i <;> fin_cases j <;> simp [cross_apply]

/-- A rigid solid velocity field `v^S(x, t) = U(t) + ω(t) × x` is divergence-free (`div_x v^S = 0`).
-/
theorem ambientDivVec_rigidVelocity_eq_zero (U ω : ℝ → (Fin 3 → ℝ)) (x : Fin 3 → ℝ)
    (t : ℝ) : ambientDivVec (fun y ↦ rigidVelocity U ω y t) x = 0 := by
  rw [ambientDivVec_def, Matrix.trace]
  simp only [Matrix.diag_apply, ambientJacobian_rigidVelocity_apply]
  rw [Fin.sum_univ_three]; simp [cross_apply]

/-- A rigid solid velocity field has vanishing symmetric velocity gradient (`D v^S = 0`). -/
@[simp] theorem symmGradVec_rigidVelocity_eq_zero (U ω : ℝ → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (t : ℝ) :
    symmGradVec (fun y ↦ rigidVelocity U ω y t) x = 0 := by
  rw [symmGradVec_def, transpose_ambientJacobian_rigidVelocity, add_neg_cancel, smul_zero]

end RigidSolidMotion

/-! ### 3. Differential Geometry of Evolving Interfaces and Moving-Domain Transport -/

section EvolvingInterfaces

/-- Normal time derivative `∂_t^Σ φ` along a normal trajectory `σ : ℝ → (Fin 3 → ℝ)` at time `t₀`.
-/
def normalTimeDeriv (σ : ℝ → (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → ℝ → ℝ) (t₀ : ℝ) : ℝ :=
  deriv (fun t ↦ φ (σ t) t) t₀
theorem normalTimeDeriv_def (σ : ℝ → (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → ℝ → ℝ) (t₀ : ℝ) :
    normalTimeDeriv σ φ t₀ = deriv (fun t ↦ φ (σ t) t) t₀ := by rfl
@[simp, grind =] theorem normalTimeDeriv_apply (σ : ℝ → (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → ℝ → ℝ)
    (t₀ : ℝ) : normalTimeDeriv σ φ t₀ = deriv (fun t ↦ φ (σ t) t) t₀ := by rfl

/-- Ambient expression `∂_t φ(x, t) + v_n (n ⬝ᵥ ∇_x φ(x, t))` for the normal time derivative of a
spacetime scalar field `φ` on a surface with unit normal `n` and normal speed `vn`. -/
def ambientNormalTimeDeriv (n : Fin 3 → ℝ) (vn : ℝ) (φ : (Fin 3 → ℝ) → ℝ → ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ φ x s) t + vn * dotProduct n (ambientGrad (fun z ↦ φ z t) x)
theorem ambientNormalTimeDeriv_def (n : Fin 3 → ℝ) (vn : ℝ) (φ : (Fin 3 → ℝ) → ℝ → ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    ambientNormalTimeDeriv n vn φ x t =
      deriv (fun s ↦ φ x s) t + vn * dotProduct n (ambientGrad (fun z ↦ φ z t) x) := by rfl
@[simp, grind =] theorem ambientNormalTimeDeriv_apply (n : Fin 3 → ℝ) (vn : ℝ)
    (φ : (Fin 3 → ℝ) → ℝ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    ambientNormalTimeDeriv n vn φ x t =
      deriv (fun s ↦ φ x s) t + vn * dotProduct n (ambientGrad (fun z ↦ φ z t) x) := by rfl

/-- Exact `HasDerivAt` chain rule along a normal trajectory `σ` satisfying `σ'(t₀) = vn • n`. -/
theorem hasDerivAt_normalTrajectory {σ : ℝ → (Fin 3 → ℝ)} {n : Fin 3 → ℝ} {vn : ℝ}
    {φ : (Fin 3 → ℝ) → ℝ → ℝ} {t₀ : ℝ} (hσ : HasDerivAt σ (vn • n) t₀)
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ t₀, t₀)) :
    HasDerivAt (fun t ↦ φ (σ t) t) (ambientNormalTimeDeriv n vn φ (σ t₀) t₀) t₀ := by
  let Φ : (Fin 3 → ℝ) × ℝ → ℝ := Function.uncurry φ
  have hΦ : HasFDerivAt Φ (fderiv ℝ Φ (σ t₀, t₀)) (σ t₀, t₀) := hφ.hasFDerivAt
  have hcomp : HasDerivAt (Φ ∘ fun t ↦ (σ t, t)) (fderiv ℝ Φ (σ t₀, t₀) (vn • n, 1)) t₀ :=
    HasFDerivAt.comp_hasDerivAt t₀ hΦ (hσ.prodMk (hasDerivAt_id' t₀))
  have ht : HasDerivAt (Φ ∘ fun s ↦ (σ t₀, s)) (fderiv ℝ Φ (σ t₀, t₀) (0, 1)) t₀ :=
    HasFDerivAt.comp_hasDerivAt t₀ hΦ ((hasDerivAt_const t₀ (σ t₀)).prodMk (hasDerivAt_id' t₀))
  let inlX : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) × ℝ := ContinuousLinearMap.inl ℝ (Fin 3 → ℝ) ℝ
  have hz : HasFDerivAt (Φ ∘ fun z : Fin 3 → ℝ ↦ (z, t₀))
      ((fderiv ℝ Φ (σ t₀, t₀)).comp inlX) (σ t₀) :=
    hΦ.comp (σ t₀) (hasFDerivAt_prodMk_left (σ t₀) t₀)
  have hval : fderiv ℝ Φ (σ t₀, t₀) (vn • n, 1) = ambientNormalTimeDeriv n vn φ (σ t₀) t₀ := by
    have hsplit : ((vn • n, (1 : ℝ)) : (Fin 3 → ℝ) × ℝ) = (0, 1) + inlX (vn • n) := by
      ext <;> simp [inlX]
    have ht_eq : deriv (fun s ↦ φ (σ t₀) s) t₀ = fderiv ℝ Φ (σ t₀, t₀) (0, 1) := ht.deriv
    have hzn : fderiv ℝ Φ (σ t₀, t₀) (inlX (vn • n)) =
        fderiv ℝ (fun z ↦ φ z t₀) (σ t₀) (vn • n) := by
      change ((fderiv ℝ Φ (σ t₀, t₀)).comp inlX) (vn • n) = _; rw [← hz.fderiv]; rfl
    rw [hsplit, map_add, ← ht_eq, ambientNormalTimeDeriv_def, add_right_inj, hzn, map_smul,
      smul_eq_mul, fderiv_apply_eq_dotProduct_ambientGrad, dotProduct_comm]
  exact hval ▸ hcomp

/-- Chain-rule equivalence between the trajectory normal time derivative and the ambient expression:
`deriv (fun t ↦ φ (σ t) t) t₀ = ambientNormalTimeDeriv n vn φ (σ t₀) t₀`. -/
theorem normalTimeDeriv_eq_ambientNormalTimeDeriv {σ : ℝ → (Fin 3 → ℝ)} {n : Fin 3 → ℝ} {vn : ℝ}
    {φ : (Fin 3 → ℝ) → ℝ → ℝ} {t₀ : ℝ} (hσ : HasDerivAt σ (vn • n) t₀)
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ t₀, t₀)) :
    deriv (fun t ↦ φ (σ t) t) t₀ = ambientNormalTimeDeriv n vn φ (σ t₀) t₀ :=
  (hasDerivAt_normalTrajectory hσ hφ).deriv

/-- Sum rule for `normalTimeDeriv` along a trajectory `σ`. -/
theorem normalTimeDeriv_add {σ : ℝ → (Fin 3 → ℝ)} {φ ψ : (Fin 3 → ℝ) → ℝ → ℝ} {t₀ : ℝ}
    (hφ : DifferentiableAt ℝ (fun t ↦ φ (σ t) t) t₀)
    (hψ : DifferentiableAt ℝ (fun t ↦ ψ (σ t) t) t₀) :
    normalTimeDeriv σ (fun x t ↦ φ x t + ψ x t) t₀ =
      normalTimeDeriv σ φ t₀ + normalTimeDeriv σ ψ t₀ :=
  ((hφ.hasDerivAt.add hψ.hasDerivAt) : HasDerivAt (fun t ↦ φ (σ t) t + ψ (σ t) t) _ t₀).deriv

/-- Leibniz product rule for `normalTimeDeriv` along a trajectory `σ`. -/
theorem normalTimeDeriv_mul {σ : ℝ → (Fin 3 → ℝ)} {φ ψ : (Fin 3 → ℝ) → ℝ → ℝ} {t₀ : ℝ}
    (hφ : DifferentiableAt ℝ (fun t ↦ φ (σ t) t) t₀)
    (hψ : DifferentiableAt ℝ (fun t ↦ ψ (σ t) t) t₀) :
    normalTimeDeriv σ (fun x t ↦ φ x t * ψ x t) t₀ =
      normalTimeDeriv σ φ t₀ * ψ (σ t₀) t₀ + φ (σ t₀) t₀ * normalTimeDeriv σ ψ t₀ :=
  ((hφ.hasDerivAt.mul hψ.hasDerivAt) : HasDerivAt (fun t ↦ φ (σ t) t * ψ (σ t) t) _ t₀).deriv

/-- Sum rule for `ambientNormalTimeDeriv`. -/
theorem ambientNormalTimeDeriv_add (n : Fin 3 → ℝ) (vn : ℝ) {φ ψ : (Fin 3 → ℝ) → ℝ → ℝ}
    {x : Fin 3 → ℝ} {t : ℝ}
    (hφt : DifferentiableAt ℝ (fun s ↦ φ x s) t) (hψt : DifferentiableAt ℝ (fun s ↦ ψ x s) t)
    (hφx : DifferentiableAt ℝ (fun z ↦ φ z t) x) (hψx : DifferentiableAt ℝ (fun z ↦ ψ z t) x) :
    ambientNormalTimeDeriv n vn (fun z s ↦ φ z s + ψ z s) x t =
      ambientNormalTimeDeriv n vn φ x t + ambientNormalTimeDeriv n vn ψ x t := by
  have hd : HasDerivAt (fun s ↦ φ x s + ψ x s)
      (deriv (fun s ↦ φ x s) t + deriv (fun s ↦ ψ x s) t) t := hφt.hasDerivAt.add hψt.hasDerivAt
  rw [ambientNormalTimeDeriv_def, ambientNormalTimeDeriv_def, ambientNormalTimeDeriv_def,
    hd.deriv, ambientGrad_add hφx hψx, dotProduct_add]; ring

/-- Leibniz product rule for `ambientNormalTimeDeriv`. -/
theorem ambientNormalTimeDeriv_mul (n : Fin 3 → ℝ) (vn : ℝ) {φ ψ : (Fin 3 → ℝ) → ℝ → ℝ}
    {x : Fin 3 → ℝ} {t : ℝ}
    (hφt : DifferentiableAt ℝ (fun s ↦ φ x s) t) (hψt : DifferentiableAt ℝ (fun s ↦ ψ x s) t)
    (hφx : DifferentiableAt ℝ (fun z ↦ φ z t) x) (hψx : DifferentiableAt ℝ (fun z ↦ ψ z t) x) :
    ambientNormalTimeDeriv n vn (fun z s ↦ φ z s * ψ z s) x t =
      ambientNormalTimeDeriv n vn φ x t * ψ x t + φ x t * ambientNormalTimeDeriv n vn ψ x t := by
  have hd : HasDerivAt (fun s ↦ φ x s * ψ x s)
      (deriv (fun s ↦ φ x s) t * ψ x t + φ x t * deriv (fun s ↦ ψ x s) t) t :=
    hφt.hasDerivAt.mul hψt.hasDerivAt
  rw [ambientNormalTimeDeriv_def, ambientNormalTimeDeriv_def, ambientNormalTimeDeriv_def,
    hd.deriv, ambientGrad_mul hφx hψx, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

/-- Parametric velocity `v^s(y, t) = ∂_t Γ(y, t)` of a moving interface parametrization `Γ`. -/
def interfaceVel (Γ : (Fin 2 → ℝ) → ℝ → (Fin 3 → ℝ)) (y : Fin 2 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  deriv (Γ y) t
theorem interfaceVel_def (Γ : (Fin 2 → ℝ) → ℝ → (Fin 3 → ℝ)) (y : Fin 2 → ℝ) (t : ℝ) :
    interfaceVel Γ y t = deriv (Γ y) t := by rfl
@[simp, grind =] theorem interfaceVel_apply (Γ : (Fin 2 → ℝ) → ℝ → (Fin 3 → ℝ)) (y : Fin 2 → ℝ)
    (t : ℝ) (i : Fin 3) : interfaceVel Γ y t i = deriv (Γ y) t i := by rfl

/-- Normal velocity `V_n = v^s ⬝ᵥ n` of a parametrized interface `Γ` with respect to `n`. -/
def interfaceNormalVel (Γ : (Fin 2 → ℝ) → ℝ → (Fin 3 → ℝ)) (n : Fin 3 → ℝ) (y : Fin 2 → ℝ)
    (t : ℝ) : ℝ :=
  dotProduct (interfaceVel Γ y t) n
theorem interfaceNormalVel_def (Γ : (Fin 2 → ℝ) → ℝ → (Fin 3 → ℝ)) (n : Fin 3 → ℝ)
    (y : Fin 2 → ℝ) (t : ℝ) : interfaceNormalVel Γ n y t = dotProduct (interfaceVel Γ y t) n := by
  rfl
@[simp, grind =] theorem interfaceNormalVel_apply (Γ : (Fin 2 → ℝ) → ℝ → (Fin 3 → ℝ))
    (n : Fin 3 → ℝ) (y : Fin 2 → ℝ) (t : ℝ) :
    interfaceNormalVel Γ n y t = dotProduct (deriv (Γ y) t) n := by rfl

/-- Reparametrization invariance of the normal velocity `∂_t Γ ⬝ᵥ n`: if `Γ₂ y s = Γ₁ (ψ y s) s`
near `t` and `n` is orthogonal to both tangent columns of `paramJacobian (fun r ↦ Γ₁ r t) (ψ y t)`,
then `dotProduct (deriv (Γ₂ y) t) n = dotProduct (deriv (Γ₁ (ψ y t)) t) n`. -/
theorem dotProduct_deriv_reparam_eq {Γ₁ Γ₂ : (Fin 2 → ℝ) → ℝ → (Fin 3 → ℝ)}
    {ψ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)} {y : Fin 2 → ℝ} {t : ℝ} {n : Fin 3 → ℝ}
    (hΓ₂ : ∀ᶠ s in 𝓝 t, Γ₂ y s = Γ₁ (ψ y s) s)
    (hΓ₁ : DifferentiableAt ℝ (Function.uncurry Γ₁) (ψ y t, t))
    (hψ : DifferentiableAt ℝ (ψ y) t)
    (h0 : dotProduct (fun i ↦ paramJacobian (fun r ↦ Γ₁ r t) (ψ y t) i 0) n = 0)
    (h1 : dotProduct (fun i ↦ paramJacobian (fun r ↦ Γ₁ r t) (ψ y t) i 1) n = 0) :
    dotProduct (deriv (Γ₂ y) t) n = dotProduct (deriv (Γ₁ (ψ y t)) t) n := by
  let G : (Fin 2 → ℝ) × ℝ → (Fin 3 → ℝ) := Function.uncurry Γ₁
  have hG : HasFDerivAt G (fderiv ℝ G (ψ y t, t)) (ψ y t, t) := hΓ₁.hasFDerivAt
  have hcomp : HasDerivAt (G ∘ fun s ↦ (ψ y s, s)) (fderiv ℝ G (ψ y t, t) (deriv (ψ y) t, 1)) t :=
    HasFDerivAt.comp_hasDerivAt t hG (hψ.hasDerivAt.prodMk (hasDerivAt_id' t))
  have hev : Γ₂ y =ᶠ[𝓝 t] (G ∘ fun s ↦ (ψ y s, s)) := hΓ₂
  have hd₂ : deriv (Γ₂ y) t = fderiv ℝ G (ψ y t, t) (deriv (ψ y) t, 1) :=
    hev.deriv_eq.trans hcomp.deriv
  have ht : HasDerivAt (G ∘ fun s ↦ (ψ y t, s)) (fderiv ℝ G (ψ y t, t) (0, 1)) t :=
    HasFDerivAt.comp_hasDerivAt t hG ((hasDerivAt_const t (ψ y t)).prodMk (hasDerivAt_id' t))
  let inlR : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) × ℝ := ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) ℝ
  have hr : HasFDerivAt (G ∘ fun r : Fin 2 → ℝ ↦ (r, t))
      ((fderiv ℝ G (ψ y t, t)).comp inlR) (ψ y t) :=
    hΓ₁.hasFDerivAt.comp (ψ y t) (hasFDerivAt_prodMk_left (ψ y t) t)
  have hsplit : ((deriv (ψ y) t, (1 : ℝ)) : (Fin 2 → ℝ) × ℝ) = inlR (deriv (ψ y) t) + (0, 1) := by
    ext <;> simp [inlR]
  have htan : fderiv ℝ G (ψ y t, t) (inlR (deriv (ψ y) t)) =
      paramJacobian (fun r ↦ Γ₁ r t) (ψ y t) *ᵥ deriv (ψ y) t := by
    change ((fderiv ℝ G (ψ y t, t)).comp inlR) (deriv (ψ y) t) = _; rw [← hr.fderiv]
    exact fderiv_apply_eq_paramJacobian_mulVec hr.differentiableAt (deriv (ψ y) t)
  have horth : dotProduct (paramJacobian (fun r ↦ Γ₁ r t) (ψ y t) *ᵥ deriv (ψ y) t) n = 0 := by
    set J := paramJacobian (fun r ↦ Γ₁ r t) (ψ y t); set w := deriv (ψ y) t
    have hvec : J *ᵥ w = w 0 • (fun i ↦ J i 0) + w 1 • (fun i ↦ J i 1) := by
      ext i; simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    rw [hvec, add_dotProduct, smul_dotProduct, smul_dotProduct, h0, h1, smul_zero, smul_zero,
      add_zero]
  have ht_eq : deriv (Γ₁ (ψ y t)) t = fderiv ℝ G (ψ y t, t) (0, 1) := ht.deriv
  rw [hd₂, hsplit, map_add, htan, ← ht_eq, add_dotProduct, horth, zero_add]

/-- Reparametrization invariance stated directly in terms of `interfaceNormalVel`. -/
theorem interfaceNormalVel_reparam_eq {Γ₁ Γ₂ : (Fin 2 → ℝ) → ℝ → (Fin 3 → ℝ)}
    {ψ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)} {y : Fin 2 → ℝ} {t : ℝ} {n : Fin 3 → ℝ}
    (hΓ₂ : ∀ s, Γ₂ y s = Γ₁ (ψ y s) s)
    (hΓ₁ : DifferentiableAt ℝ (Function.uncurry Γ₁) (ψ y t, t))
    (hψ : DifferentiableAt ℝ (ψ y) t)
    (h0 : dotProduct (fun i ↦ paramJacobian (fun r ↦ Γ₁ r t) (ψ y t) i 0) n = 0)
    (h1 : dotProduct (fun i ↦ paramJacobian (fun r ↦ Γ₁ r t) (ψ y t) i 1) n = 0) :
    interfaceNormalVel Γ₂ n y t = interfaceNormalVel Γ₁ n (ψ y t) t := by
  rw [interfaceNormalVel_apply, interfaceNormalVel_apply]
  exact dotProduct_deriv_reparam_eq (Eventually.of_forall hΓ₂) hΓ₁ hψ h0 h1

/-- Velocity `v^c(s, t) = ∂_t cParam(s, t)` of a moving contact line parametrized by `cParam`. -/
def contactLineVel (cParam : ℝ → ℝ → (Fin 3 → ℝ)) (s t : ℝ) : Fin 3 → ℝ :=
  deriv (cParam s) t
theorem contactLineVel_def (cParam : ℝ → ℝ → (Fin 3 → ℝ)) (s t : ℝ) :
    contactLineVel cParam s t = deriv (cParam s) t := by rfl
@[simp, grind =] theorem contactLineVel_apply (cParam : ℝ → ℝ → (Fin 3 → ℝ)) (s t : ℝ) (i : Fin 3) :
    contactLineVel cParam s t i = deriv (cParam s) t i := by rfl

end EvolvingInterfaces

/-! ### 3b. Surface Integration by Parts and Moving-Interval Reynolds Transport -/

section SurfaceIBPAndTransport

/-- Scalar-times-tangential-flux surface integration by parts on a compact oriented `C²` surface
`(Γ, dΓ, nField, nBdry)` with inward boundary conormal `ν(x) = -nBdry(x)` pointing away from `dΓ`:
`∫_Γ ρ^s (v_τ ⬝ᵥ ∇_Γ φ) dS = -∫_Γ div_Γ(ρ^s v_τ) φ dS - ∫_{dΓ} ρ^s (v_τ ⬝ᵥ (-nBdry)) φ do`. -/
theorem surface_ibp_scalar_tangentialFlux
    {Γ dΓ : Set (Fin 3 → ℝ)} {nField nBdry vτ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ρs φ : (Fin 3 → ℝ) → ℝ} {Ω : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω)
    [hS : IsCompactOrientedC2Surface Γ dΓ nField nBdry] (hΓΩ : Γ ⊆ Ω)
    (hn : ContDiffOn ℝ 1 nField Ω) (hρ : ContDiffOn ℝ 1 ρs Ω)
    (hv : ContDiffOn ℝ 1 vτ Ω) (hφ : ContDiffOn ℝ 1 φ Ω)
    (htan : ∀ x ∈ Γ, IsTangentialVec (nField x) (vτ x)) :
    (∫ x in Γ, ρs x * dotProduct (vτ x) (scalarTangentialGrad (nField x) φ x)
        ∂euclideanSurfaceMeasure) =
      -(∫ x in Γ, vecSurfaceDiv (nField x) (fun y ↦ ρs y • vτ y) x * φ x ∂euclideanSurfaceMeasure) -
        ∫ x in dΓ, ρs x * dotProduct (vτ x) (-nBdry x) * φ x ∂euclideanCurveMeasure := by
  let flux : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ ρs y • vτ y
  let q : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ φ y • flux y
  have hflux_c1 : ContDiffOn ℝ 1 flux Ω := hρ.smul hv
  have hq_c1 : ContDiffOn ℝ 1 q Ω := hφ.smul hflux_c1
  have hΓ_meas := IsCompactOrientedC2Surface.measurableSet_surface
    (Γ := Γ) (dΓ := dΓ) (nField := nField) (nBdry := nBdry)
  have hdΓ_meas := IsCompactOrientedC2Surface.measurableSet_bdry
    (Γ := Γ) (dΓ := dΓ) (nField := nField) (nBdry := nBdry)
  have hdiv_thm := surfaceDivTheorem_vec_of_contDiffOn (dΓ := dΓ) (nBdry := nBdry) hΩ hΓΩ hn hq_c1
  have hdir_φ := (continuousOn_dirVecSurfaceGrad_of_contDiffOn hΩ hn.continuousOn
    (contDiffOn_pi.mpr fun _ : Fin 3 ↦ hφ)).mono hΓΩ
  have htgrad_c (j : Fin 3) : ContinuousOn (fun x ↦ scalarTangentialGrad (nField x) φ x j) Γ := by
    have heq : (fun x ↦ scalarTangentialGrad (nField x) φ x j) =
        fun x ↦ dirVecSurfaceGrad (nField x) (fun y _ ↦ φ y) x 0 j :=
      funext fun x ↦ (dirVecSurfaceGrad_apply (nField x) (fun y _ ↦ φ y) x 0 j).symm
    rw [heq]; exact (matrixEntryCLM3 0 j).continuous.comp_continuousOn hdir_φ
  have hv_c := hv.continuousOn.mono hΓΩ
  have hdot_c : ContinuousOn (fun x ↦ dotProduct (vτ x) (scalarTangentialGrad (nField x) φ x)) Γ :=
    by
      have hfn : (fun x ↦ dotProduct (vτ x) (scalarTangentialGrad (nField x) φ x)) =
          fun x ↦ ∑ j : Fin 3, vτ x j * scalarTangentialGrad (nField x) φ x j := rfl
      rw [hfn]; simp_rw [Fin.sum_univ_three]
      exact (((continuousOn_pi.mp hv_c 0).mul (htgrad_c 0)).add
        ((continuousOn_pi.mp hv_c 1).mul (htgrad_c 1))).add
        ((continuousOn_pi.mp hv_c 2).mul (htgrad_c 2))
  have hint₁ : IntegrableOn
      (fun x ↦ ρs x * dotProduct (vτ x) (scalarTangentialGrad (nField x) φ x))
      Γ euclideanSurfaceMeasure :=
    hS.integrableOn_surface_of_continuousOn ((hρ.continuousOn.mono hΓΩ).mul hdot_c)
  have hint₂ : IntegrableOn (fun x ↦ vecSurfaceDiv (nField x) flux x * φ x)
      Γ euclideanSurfaceMeasure :=
    hS.integrableOn_surface_of_continuousOn <|
      ((continuousOn_vecSurfaceDiv_of_contDiffOn hΩ hn.continuousOn hflux_c1).mono hΓΩ).mul
        (hφ.continuousOn.mono hΓΩ)
  have hleibniz : ∀ x ∈ Γ, vecSurfaceDiv (nField x) q x =
      ρs x * dotProduct (vτ x) (scalarTangentialGrad (nField x) φ x) +
        vecSurfaceDiv (nField x) flux x * φ x := fun x hx ↦ by
    rw [vecSurfaceDiv_scalar_mul (nField x)
      ((hφ.contDiffAt (hΩ.mem_nhds (hΓΩ hx))).differentiableAt one_ne_zero)
      ((hflux_c1.contDiffAt (hΩ.mem_nhds (hΓΩ hx))).differentiableAt one_ne_zero)]
    simp only [flux, dotProduct_smul, smul_eq_mul, dotProduct_comm]; ring
  have hlhs : (∫ x in Γ, vecSurfaceDiv (nField x) q x ∂euclideanSurfaceMeasure) =
      (∫ x in Γ, ρs x * dotProduct (vτ x) (scalarTangentialGrad (nField x) φ x)
          ∂euclideanSurfaceMeasure) +
        ∫ x in Γ, vecSurfaceDiv (nField x) flux x * φ x ∂euclideanSurfaceMeasure := by
    rw [← integral_add hint₁ hint₂]; exact setIntegral_congr_fun hΓ_meas hleibniz
  have hcurv_int : (∫ x in Γ, meanCurvature nField x * dotProduct (q x) (nField x)
      ∂euclideanSurfaceMeasure) = 0 := by
    rw [setIntegral_congr_fun hΓ_meas (fun x hx ↦ by
      simp only [q, flux, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_comm, (htan x hx), mul_zero, mul_zero, mul_zero]), integral_zero]
  have hbdry_eq : (∫ x in dΓ, dotProduct (q x) (nBdry x) ∂euclideanCurveMeasure) =
      -∫ x in dΓ, ρs x * dotProduct (vτ x) (-nBdry x) * φ x ∂euclideanCurveMeasure := by
    rw [← integral_neg]; refine setIntegral_congr_fun hdΓ_meas fun x _ ↦ ?_
    simp only [q, flux, smul_dotProduct, dotProduct_neg, smul_eq_mul]; ring
  rw [hlhs, hcurv_int, zero_add, hbdry_eq] at hdiv_thm; linarith

/-- In-plane stress surface integration by parts on a compact oriented `C²` surface with inward
contact-line conormal `-nBdry`:
`∫_Γ ⟪S, ∇_Γ^{dir} φ⟫_ℝ dS = -∫_Γ (div_Γ S) ⬝ᵥ φ dS - ∫_{dΓ} (S (-nBdry)) ⬝ᵥ φ do`. -/
theorem surface_ibp_inPlaneStress
    {Γ dΓ : Set (Fin 3 → ℝ)} {nField nBdry φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {Ω : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω)
    [IsCompactOrientedC2Surface Γ dΓ nField nBdry] (hΓΩ : Γ ⊆ Ω)
    (hSc1 : ContDiffOn ℝ 1 S Ω) (hφ : ContDiffOn ℝ 1 φ Ω)
    (hinPlane : ∀ x ∈ Γ, IsInPlaneTensor (nField x) (S x)) :
    (∫ x in Γ, ⟪S x, dirVecSurfaceGrad (nField x) φ x⟫_ℝ ∂euclideanSurfaceMeasure) =
      -(∫ x in Γ, dotProduct (tensorSurfaceDiv (nField x) S x) (φ x) ∂euclideanSurfaceMeasure) -
        ∫ x in dΓ, dotProduct (S x *ᵥ (-nBdry x)) (φ x) ∂euclideanCurveMeasure := by
  have hΓ_meas := IsCompactOrientedC2Surface.measurableSet_surface
    (Γ := Γ) (dΓ := dΓ) (nField := nField) (nBdry := nBdry)
  have hdΓ_meas := IsCompactOrientedC2Surface.measurableSet_bdry
    (Γ := Γ) (dΓ := dΓ) (nField := nField) (nBdry := nBdry)
  have hthm := surfaceDivTheorem_inPlaneTensor_of_contDiffOn (dΓ := dΓ) (nBdry := nBdry) hΩ hΓΩ
    hSc1 hφ hinPlane
  have hcov : (∫ x in Γ, ⟪S x, covVecSurfaceGrad (nField x) φ x⟫_ℝ ∂euclideanSurfaceMeasure) =
      ∫ x in Γ, ⟪S x, dirVecSurfaceGrad (nField x) φ x⟫_ℝ ∂euclideanSurfaceMeasure :=
    setIntegral_congr_fun hΓ_meas fun x hx ↦
      frobenius_inner_covVecSurfaceGrad_eq (hinPlane x hx) φ x
  have hbdry : (∫ x in dΓ, dotProduct (S x *ᵥ nBdry x) (φ x) ∂euclideanCurveMeasure) =
      -∫ x in dΓ, dotProduct (S x *ᵥ (-nBdry x)) (φ x) ∂euclideanCurveMeasure := by
    rw [← integral_neg]; refine setIntegral_congr_fun hdΓ_meas fun x _ ↦ ?_
    rw [mulVec_neg, neg_dotProduct, neg_neg]
  rw [hcov, hbdry] at hthm; linarith

/-- Symmetric-gradient version of `surface_ibp_inPlaneStress` when `(S x)ᵀ = S x` on `Γ`. -/
theorem surface_ibp_symmInPlaneStress
    {Γ dΓ : Set (Fin 3 → ℝ)} {nField nBdry φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {Ω : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω)
    [IsCompactOrientedC2Surface Γ dΓ nField nBdry] (hΓΩ : Γ ⊆ Ω)
    (hSc1 : ContDiffOn ℝ 1 S Ω) (hφ : ContDiffOn ℝ 1 φ Ω)
    (hSsymm : ∀ x ∈ Γ, (S x)ᵀ = S x) (hinPlane : ∀ x ∈ Γ, IsInPlaneTensor (nField x) (S x)) :
    (∫ x in Γ, ⟪S x, surfaceSymmGrad (nField x) φ x⟫_ℝ ∂euclideanSurfaceMeasure) =
      -(∫ x in Γ, dotProduct (tensorSurfaceDiv (nField x) S x) (φ x) ∂euclideanSurfaceMeasure) -
        ∫ x in dΓ, dotProduct (S x *ᵥ (-nBdry x)) (φ x) ∂euclideanCurveMeasure := by
  have hΓ_meas := IsCompactOrientedC2Surface.measurableSet_surface
    (Γ := Γ) (dΓ := dΓ) (nField := nField) (nBdry := nBdry)
  have heq : (∫ x in Γ, ⟪S x, surfaceSymmGrad (nField x) φ x⟫_ℝ ∂euclideanSurfaceMeasure) =
      ∫ x in Γ, ⟪S x, dirVecSurfaceGrad (nField x) φ x⟫_ℝ ∂euclideanSurfaceMeasure :=
    setIntegral_congr_fun hΓ_meas fun x hx ↦
      frobenius_inner_surfaceSymmGrad_eq (hSsymm x hx) (hinPlane x hx) φ x
  rw [heq]; exact surface_ibp_inPlaneStress hΩ hΓΩ hSc1 hφ hinPlane

private lemma hasDerivAt_varUpper_diff_zero {F : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t₀ u' : ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (hu : HasDerivAt u u' t₀) :
    HasDerivAt (fun t ↦ ∫ x in u t₀..u t, (F t x - F t₀ x)) 0 t₀ := by
  obtain ⟨K, V, hV, hlip⟩ := (hF.contDiffAt (x := (t₀, u t₀))).exists_lipschitzOnWith
  rw [Metric.mem_nhds_iff] at hV; obtain ⟨δ, hδ_pos, hball⟩ := hV
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [intervalIntegral.integral_same, sub_zero]
  have hu_at : ContinuousAt u (t₀ + 0) := by simpa [add_zero] using hu.continuousAt
  have hcont_shift : ContinuousAt (fun h : ℝ ↦ u (t₀ + h)) 0 :=
    hu_at.comp (continuous_const.add continuous_id).continuousAt
  have hev_u : ∀ᶠ h in 𝓝 (0 : ℝ), |u (t₀ + h) - u t₀| < δ := by
    have hmem : Metric.ball (u t₀) δ ∈ 𝓝 (u (t₀ + 0)) := by
      simpa [add_zero] using Metric.ball_mem_nhds (u t₀) hδ_pos
    exact Filter.eventually_of_mem (hcont_shift hmem) fun h hh ↦ by simpa [Real.dist_eq] using hh
  have hev_h : ∀ᶠ h in 𝓝 (0 : ℝ), |h| < δ :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hδ_pos) fun h hh ↦ by
      simpa [Real.dist_eq] using hh
  have hbound : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ‖h⁻¹ • ∫ x in u t₀..u (t₀ + h), (F (t₀ + h) x - F t₀ x)‖ ≤
        (K : ℝ) * |u (t₀ + h) - u t₀| := by
    filter_upwards [nhdsWithin_le_nhds hev_h, nhdsWithin_le_nhds hev_u, self_mem_nhdsWithin] with
      h hh hu_h hne
    have hne' : h ≠ 0 := hne
    have hpt : ∀ x ∈ Ι (u t₀) (u (t₀ + h)), ‖F (t₀ + h) x - F t₀ x‖ ≤ (K : ℝ) * |h| := by
      intro x hx
      have hx_mem : x ∈ uIcc (u t₀) (u (t₀ + h)) := uIoc_subset_uIcc hx
      have hx_dist : |x - u t₀| ≤ |u (t₀ + h) - u t₀| := by
        rcases le_total (u t₀) (u (t₀ + h)) with hle | hle
        · rw [uIcc_of_le hle] at hx_mem
          rw [abs_of_nonneg (by linarith [hx_mem.1]), abs_of_nonneg (by linarith)]
          linarith [hx_mem.2]
        · rw [uIcc_of_ge hle] at hx_mem
          rw [abs_of_nonpos (by linarith [hx_mem.2]), abs_of_nonpos (by linarith)]
          linarith [hx_mem.1]
      have hp1 : (t₀ + h, x) ∈ V := hball <| by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa [Real.dist_eq] using hh,
          lt_of_le_of_lt (by simpa [Real.dist_eq] using hx_dist) hu_h⟩
      have hp2 : (t₀, x) ∈ V := hball <| by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa using hδ_pos,
          lt_of_le_of_lt (by simpa [Real.dist_eq] using hx_dist) hu_h⟩
      simpa [Function.uncurry, Real.dist_eq, Prod.dist_eq] using
        hlip.dist_le_mul (t₀ + h, x) hp1 (t₀, x) hp2
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    calc
      |h|⁻¹ * ‖∫ x in u t₀..u (t₀ + h), (F (t₀ + h) x - F t₀ x)‖ ≤
          |h|⁻¹ * ((K : ℝ) * |h| * |u (t₀ + h) - u t₀|) := by gcongr
      _ = (K : ℝ) * |u (t₀ + h) - u t₀| := by field_simp [abs_ne_zero.mpr hne']
  have htend : Tendsto (fun h : ℝ ↦ (K : ℝ) * |u (t₀ + h) - u t₀|) (𝓝[≠] 0) (𝓝 0) := by
    have hsub : ContinuousAt (fun h : ℝ ↦ (K : ℝ) * |u (t₀ + h) - u t₀|) 0 :=
      continuousAt_const.mul (continuous_abs.continuousAt.comp (hcont_shift.sub continuousAt_const))
    have h0 : Tendsto (fun h : ℝ ↦ (K : ℝ) * |u (t₀ + h) - u t₀|) (𝓝 0) (𝓝 0) := by
      simpa [add_zero, sub_self, abs_zero, mul_zero] using hsub.tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hbound htend

private lemma hasDerivAt_varUpper {F : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t₀ u' : ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (hu : HasDerivAt u u' t₀) :
    HasDerivAt (fun t ↦ ∫ x in u t₀..u t, F t x) (F t₀ (u t₀) * u') t₀ := by
  have hFt_cont (t : ℝ) : Continuous (F t) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hftc : HasDerivAt (fun y ↦ ∫ x in u t₀..y, F t₀ x) (F t₀ (u t₀)) (u t₀) :=
    intervalIntegral.integral_hasDerivAt_right ((hFt_cont t₀).intervalIntegrable _ _)
      ((hFt_cont t₀).stronglyMeasurableAtFilter _ _) (hFt_cont t₀).continuousAt
  have h1 : HasDerivAt (fun t ↦ ∫ x in u t₀..u t, F t₀ x) (F t₀ (u t₀) * u') t₀ :=
    (hftc.scomp t₀ hu).congr_deriv (by simp [smul_eq_mul, mul_comm])
  have hsum := h1.add (hasDerivAt_varUpper_diff_zero hF hu)
  rw [add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.add_apply]
  have h2_int : IntervalIntegrable (fun x ↦ F t x - F t₀ x) volume (u t₀) (u t) :=
    ((hFt_cont t).sub (hFt_cont t₀)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add ((hFt_cont t₀).intervalIntegrable _ _) h2_int]
  congr 1; ext x; ring

/-- One-dimensional Leibniz / Reynolds differentiation theorem for an interval integral with
moving endpoints `a(t)` and `b(t)`:
`d/dt (∫_{a(t)}^{b(t)} G(x, t) dx) = ∫_{a(t₀)}^{b(t₀)} ∂_t G(x, t₀) dx + G(b(t₀), t₀) b'(t₀) -
G(a(t₀), t₀) a'(t₀)`. -/
theorem hasDerivAt_intervalIntegral_moving {G : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {t₀ a' b' : ℝ}
    (hG : ContDiff ℝ 1 (Function.uncurry G)) (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀) :
    HasDerivAt (fun t ↦ ∫ x in a t..b t, G x t)
      ((∫ x in a t₀..b t₀, deriv (fun t ↦ G x t) t₀) + G (b t₀) t₀ * b' -
        G (a t₀) t₀ * a') t₀ := by
  let F : ℝ → ℝ → ℝ := fun t x ↦ G x t
  have hF : ContDiff ℝ 1 (Function.uncurry F) :=
    hG.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  have hFt_cont (t : ℝ) : Continuous (F t) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  let F' : ℝ → ℝ → ℝ := fun t x ↦ fderiv ℝ (Function.uncurry F) (t, x) (1, 0)
  have hF'_cont : Continuous (Function.uncurry F') :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hhasDeriv_F (t x : ℝ) : HasDerivAt (fun τ ↦ F τ x) (F' t x) t := by
    have hFF : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (t, x)) (t, x) :=
      (hF.differentiable one_ne_zero (t, x)).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt t hFF ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  let s : Set ℝ := Icc (t₀ - 1) (t₀ + 1)
  have hs : s ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_uIcc (a := a t₀) (b := b t₀))).bddAbove_image
    (continuous_norm.comp hF'_cont).continuousOn
  have hmid : HasDerivAt (fun t ↦ ∫ x in a t₀..b t₀, F t x)
      (∫ x in a t₀..b t₀, F' t₀ x) t₀ :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (Eventually.of_forall fun t ↦ (hFt_cont t).aestronglyMeasurable)
      ((hFt_cont t₀).intervalIntegrable _ _)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun x hx t ht ↦ hM ⟨(t, x), ⟨ht, uIoc_subset_uIcc hx⟩, rfl⟩)
      intervalIntegrable_const (ae_of_all _ fun x _ t _ ↦ hhasDeriv_F t x)).2
  have hmid' : HasDerivAt (fun t ↦ ∫ x in a t₀..b t₀, F t x)
      (∫ x in a t₀..b t₀, deriv (fun t ↦ G x t) t₀) t₀ :=
    (funext fun x ↦ (hhasDeriv_F t₀ x).deriv.symm) ▸ hmid
  have hcomb := (hmid'.add (hasDerivAt_varUpper hF hb)).sub (hasDerivAt_varUpper hF ha)
  refine hcomb.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.add_apply, Pi.sub_apply, F]
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals
    ((hFt_cont t).intervalIntegrable (μ := volume) (a t) (a t₀))
    ((hFt_cont t).intervalIntegrable (μ := volume) (a t₀) (b t₀))
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals
    ((hFt_cont t).intervalIntegrable (μ := volume) (a t) (b t₀))
    ((hFt_cont t).intervalIntegrable (μ := volume) (b t₀) (b t))
  have hsym := intervalIntegral.integral_symm (μ := volume) (f := F t) (a t) (a t₀)
  dsimp only [F] at hadj1 hadj2 hsym; rw [← hadj2, ← hadj1, hsym]; ring

/-- Weak spacetime Reynolds transport theorem on an evolving 1D interval `[a(t), b(t)]` over
`[T₁, T₂]` for a test function `φ(x, t)` vanishing at `t = T₁` and `t = T₂`:
`∫_{T₁}^{T₂} ∫_{a(t)}^{b(t)} w ∂_t φ dx dt = -∫_{T₁}^{T₂} ∫_{a(t)}^{b(t)} (∂_t w) φ dx dt -
∫_{T₁}^{T₂} (w(b(t), t) b'(t) φ(b(t), t) - w(a(t), t) a'(t) φ(a(t), t)) dt`. -/
theorem reynolds_transport_interval_weak {w φ : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {T₁ T₂ : ℝ}
    (hw : ContDiff ℝ 1 (Function.uncurry w)) (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (hφT₁ : ∀ x, φ x T₁ = 0) (hφT₂ : ∀ x, φ x T₂ = 0) :
    (∫ t in T₁..T₂, ∫ x in a t..b t, w x t * deriv (fun s ↦ φ x s) t) =
      -(∫ t in T₁..T₂, ∫ x in a t..b t, deriv (fun s ↦ w x s) t * φ x t) -
        ∫ t in T₁..T₂,
          (w (b t) t * deriv b t * φ (b t) t - w (a t) t * deriv a t * φ (a t) t) := by
  let G : ℝ → ℝ → ℝ := fun x t ↦ w x t * φ x t
  let I : ℝ → ℝ := fun t ↦ ∫ x in a t..b t, G x t
  have hpart_cont {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u)) :
      Continuous (Function.uncurry fun t x ↦ deriv (fun s ↦ u x s) t) := by
    have heq : (Function.uncurry fun t x ↦ deriv (fun s ↦ u x s) t) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) (p.2, p.1) (0, 1) := funext fun p ↦ by
      have hU : HasFDerivAt (Function.uncurry u)
          (fderiv ℝ (Function.uncurry u) (p.2, p.1)) (p.2, p.1) :=
        (hu.differentiable one_ne_zero (p.2, p.1)).hasFDerivAt
      exact (HasFDerivAt.comp_hasDerivAt p.1 hU
        ((hasDerivAt_const p.1 p.2).prodMk (hasDerivAt_id' p.1))).deriv
    rw [heq]
    exact ((hu.continuous_fderiv one_ne_zero).comp
      (continuous_snd.prodMk continuous_fst)).clm_apply continuous_const
  have hderiv_w_cont := hpart_cont hw; have hderiv_φ_cont := hpart_cont hφ
  have hcont_int {H : ℝ → ℝ → ℝ} (hH : Continuous (Function.uncurry H)) :
      Continuous (fun t ↦ ∫ x in a t..b t, H t x) := by
    have hsplit : (fun t ↦ ∫ x in a t..b t, H t x) =
        fun t ↦ (∫ x in (0 : ℝ)..b t, H t x) - ∫ x in (0 : ℝ)..a t, H t x := funext fun t ↦ by
      have hHt : Continuous (H t) := hH.comp (continuous_const.prodMk continuous_id)
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hHt.intervalIntegrable (μ := volume) 0 (a t))
        (hHt.intervalIntegrable (μ := volume) (a t) (b t))]
    rw [hsplit]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) hH
      hb.continuous).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) hH
        ha.continuous)
  let term₁ : ℝ → ℝ := fun t ↦ ∫ x in a t..b t, deriv (fun s ↦ w x s) t * φ x t
  let term₂ : ℝ → ℝ := fun t ↦ ∫ x in a t..b t, w x t * deriv (fun s ↦ φ x s) t
  let bdry : ℝ → ℝ := fun t ↦
    w (b t) t * deriv b t * φ (b t) t - w (a t) t * deriv a t * φ (a t) t
  have hterm₁_cont : Continuous term₁ :=
    hcont_int (hderiv_w_cont.mul (hφ.continuous.comp (continuous_snd.prodMk continuous_fst)))
  have hterm₂_cont : Continuous term₂ :=
    hcont_int ((hw.continuous.comp (continuous_snd.prodMk continuous_fst)).mul hderiv_φ_cont)
  have hbdry_cont : Continuous bdry :=
    (((hw.continuous.comp (hb.continuous.prodMk continuous_id)).mul
      (hb.continuous_deriv le_rfl)).mul
      (hφ.continuous.comp (hb.continuous.prodMk continuous_id))).sub
    (((hw.continuous.comp (ha.continuous.prodMk continuous_id)).mul
      (ha.continuous_deriv le_rfl)).mul
      (hφ.continuous.comp (ha.continuous.prodMk continuous_id)))
  have hI_deriv : ∀ t, HasDerivAt I ((term₁ + term₂ + bdry) t) t := fun t ↦ by
    have hmov := hasDerivAt_intervalIntegral_moving (G := G) (hw.mul hφ)
      (ha.differentiable one_ne_zero t).hasDerivAt (hb.differentiable one_ne_zero t).hasDerivAt
    have hG_deriv (x : ℝ) : deriv (fun s ↦ G x s) t =
        deriv (fun s ↦ w x s) t * φ x t + w x t * deriv (fun s ↦ φ x s) t := by
      have hwx : DifferentiableAt ℝ (fun s ↦ w x s) t :=
        DifferentiableAt.comp (g := Function.uncurry w) t (hw.differentiable one_ne_zero (x, t))
          ((differentiableAt_const x).prodMk differentiableAt_id)
      have hφx : DifferentiableAt ℝ (fun s ↦ φ x s) t :=
        DifferentiableAt.comp (g := Function.uncurry φ) t (hφ.differentiable one_ne_zero (x, t))
          ((differentiableAt_const x).prodMk differentiableAt_id)
      exact ((hwx.hasDerivAt.mul hφx.hasDerivAt) : HasDerivAt (fun s ↦ G x s) _ t).deriv
    have hc1 : Continuous (fun x ↦ deriv (fun s ↦ w x s) t * φ x t) :=
      (hderiv_w_cont.comp (continuous_const.prodMk continuous_id)).mul
        (hφ.continuous.comp (continuous_id.prodMk continuous_const))
    have hc2 : Continuous (fun x ↦ w x t * deriv (fun s ↦ φ x s) t) :=
      (hw.continuous.comp (continuous_id.prodMk continuous_const)).mul
        (hderiv_φ_cont.comp (continuous_const.prodMk continuous_id))
    refine hmov.congr_deriv ?_
    simp_rw [hG_deriv]
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    dsimp only [Pi.add_apply, term₁, term₂, G, bdry]; ring
  have hftc : (∫ t in T₁..T₂, (term₁ + term₂ + bdry) t) = I T₂ - I T₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hI_deriv t)
      (((hterm₁_cont.add hterm₂_cont).add hbdry_cont).intervalIntegrable T₁ T₂)
  have hIT₁ : I T₁ = 0 := by simp [I, G, hφT₁]
  have hIT₂ : I T₂ = 0 := by simp [I, G, hφT₂]
  rw [hIT₁, hIT₂, sub_self] at hftc
  have hadd1 := intervalIntegral.integral_add
    ((hterm₁_cont.add hterm₂_cont).intervalIntegrable (μ := volume) T₁ T₂)
    (hbdry_cont.intervalIntegrable (μ := volume) T₁ T₂)
  have hadd2 := intervalIntegral.integral_add
    (hterm₁_cont.intervalIntegrable (μ := volume) T₁ T₂)
    (hterm₂_cont.intervalIntegrable (μ := volume) T₁ T₂)
  dsimp only [Pi.add_apply, term₁, term₂, bdry] at hftc hadd1 hadd2; linarith

end SurfaceIBPAndTransport

/-! ### 4. Explicit 2D Free-Surface Graph Differential Geometry -/

section Explicit2DGraph

private def clmSingle2D (i : Fin 2) : ℝ →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
@[simp] private lemma clmSingle2D_apply (i j : Fin 2) (r : ℝ) :
    clmSingle2D i r j = Pi.single (M := fun _ : Fin 2 ↦ ℝ) i r j := rfl

/-- Unit outward normal vector `n = (1 + h_x²)^{-1/2} (-h_x, 1)` to a 2D graph `y = h(x, t)`. -/
def graphOutwardNormal2D (hx : ℝ) : Fin 2 → ℝ := (Real.sqrt (1 + hx ^ 2))⁻¹ • ![-hx, 1]
theorem graphOutwardNormal2D_def (hx : ℝ) :
    graphOutwardNormal2D hx = (Real.sqrt (1 + hx ^ 2))⁻¹ • ![-hx, 1] := by rfl
@[simp, grind =] theorem graphOutwardNormal2D_apply (hx : ℝ) (i : Fin 2) :
    graphOutwardNormal2D hx i = (Real.sqrt (1 + hx ^ 2))⁻¹ * (![-hx, 1] : Fin 2 → ℝ) i := by rfl

/-- Unit liquid-inward normal vector `n_1 = (1 + h_x²)^{-1/2} (h_x, -1)` to `y = h(x, t)`. -/
def graphInwardLiquidNormal2D (hx : ℝ) : Fin 2 → ℝ := (Real.sqrt (1 + hx ^ 2))⁻¹ • ![hx, -1]
theorem graphInwardLiquidNormal2D_def (hx : ℝ) :
    graphInwardLiquidNormal2D hx = (Real.sqrt (1 + hx ^ 2))⁻¹ • ![hx, -1] := by rfl
@[simp, grind =] theorem graphInwardLiquidNormal2D_apply (hx : ℝ) (i : Fin 2) :
    graphInwardLiquidNormal2D hx i = (Real.sqrt (1 + hx ^ 2))⁻¹ * (![hx, -1] : Fin 2 → ℝ) i := by
  rfl

/-- Unit tangent vector `τ = (1 + h_x²)^{-1/2} (1, h_x)` to a 2D graph `y = h(x, t)`. -/
def graphUnitTangent2D (hx : ℝ) : Fin 2 → ℝ := (Real.sqrt (1 + hx ^ 2))⁻¹ • ![1, hx]
theorem graphUnitTangent2D_def (hx : ℝ) :
    graphUnitTangent2D hx = (Real.sqrt (1 + hx ^ 2))⁻¹ • ![1, hx] := by rfl
@[simp, grind =] theorem graphUnitTangent2D_apply (hx : ℝ) (i : Fin 2) :
    graphUnitTangent2D hx i = (Real.sqrt (1 + hx ^ 2))⁻¹ * (![1, hx] : Fin 2 → ℝ) i := by rfl

/-- Planar curvature `κ = h_{xx} / (√(1 + h_x²))³` of a 2D graph `y = h(x, t)`. -/
def graphCurvature2D (hx hxx : ℝ) : ℝ := hxx / (Real.sqrt (1 + hx ^ 2)) ^ 3
theorem graphCurvature2D_def (hx hxx : ℝ) :
    graphCurvature2D hx hxx = hxx / (Real.sqrt (1 + hx ^ 2)) ^ 3 := by rfl
@[simp, grind =] theorem graphCurvature2D_apply (hx hxx : ℝ) :
    graphCurvature2D hx hxx = hxx / (Real.sqrt (1 + hx ^ 2)) ^ 3 := by rfl

/-- Ambient Fréchet gradient `∇f(p) : Fin 2 → ℝ` of a scalar function `f : (Fin 2 → ℝ) → ℝ`. -/
def ambientGrad2D (f : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ fderiv ℝ f p (Pi.single i 1)
theorem ambientGrad2D_def (f : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) :
    ambientGrad2D f p = fun i ↦ fderiv ℝ f p (Pi.single i 1) := by rfl
@[simp, grind =] theorem ambientGrad2D_apply (f : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) (i : Fin 2) :
    ambientGrad2D f p i = fderiv ℝ f p (Pi.single i 1) := by rfl

/-- Two-dimensional tangential projector `I - n ⊗ n` orthogonal to `n : Fin 2 → ℝ`. -/
def tangentProj2D (n : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := 1 - Matrix.vecMulVec n n
theorem tangentProj2D_def (n : Fin 2 → ℝ) : tangentProj2D n = 1 - Matrix.vecMulVec n n := by rfl
@[simp, grind =] theorem tangentProj2D_apply (n : Fin 2 → ℝ) (i j : Fin 2) :
    tangentProj2D n i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j - n i * n j := by rfl

/-- Two-dimensional scalar tangential gradient `∇_τ f(p) = (I - n ⊗ n) ∇f(p)`. -/
def scalarTangentialGrad2D (n : Fin 2 → ℝ) (f : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  tangentProj2D n *ᵥ ambientGrad2D f p
theorem scalarTangentialGrad2D_def (n : Fin 2 → ℝ) (f : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) :
    scalarTangentialGrad2D n f p = tangentProj2D n *ᵥ ambientGrad2D f p := by rfl
@[simp, grind =] theorem scalarTangentialGrad2D_apply (n : Fin 2 → ℝ) (f : (Fin 2 → ℝ) → ℝ)
    (p : Fin 2 → ℝ) (i : Fin 2) :
    scalarTangentialGrad2D n f p i = (tangentProj2D n *ᵥ ambientGrad2D f p) i := by rfl

/-- Arc-length surface divergence `(1 + h_x²)^{-1/2} (d ã / dx)` along a 2D graph `y = h(x)`. -/
def graphSurfaceDiv2D (hx : ℝ) (aTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.sqrt (1 + hx ^ 2))⁻¹ * deriv aTilde x
theorem graphSurfaceDiv2D_def (hx : ℝ) (aTilde : ℝ → ℝ) (x : ℝ) :
    graphSurfaceDiv2D hx aTilde x = (Real.sqrt (1 + hx ^ 2))⁻¹ * deriv aTilde x := by rfl
@[simp, grind =] theorem graphSurfaceDiv2D_apply (hx : ℝ) (aTilde : ℝ → ℝ) (x : ℝ) :
    graphSurfaceDiv2D hx aTilde x = (Real.sqrt (1 + hx ^ 2))⁻¹ * deriv aTilde x := by rfl

/-- `graphInwardLiquidNormal2D hx` is the negation of `graphOutwardNormal2D hx`. -/
theorem graphInwardLiquidNormal2D_eq_neg (hx : ℝ) :
    graphInwardLiquidNormal2D hx = -graphOutwardNormal2D hx := by
  funext i; fin_cases i <;> simp [graphInwardLiquidNormal2D_apply, graphOutwardNormal2D_apply]

/-- Unit-length identity for `graphOutwardNormal2D hx`. -/
theorem dotProduct_graphOutwardNormal2D_self (hx : ℝ) :
    dotProduct (graphOutwardNormal2D hx) (graphOutwardNormal2D hx) = 1 := by
  have hpos : 0 < 1 + hx ^ 2 := by positivity
  have hne : Real.sqrt (1 + hx ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [dotProduct, Fin.sum_univ_two, graphOutwardNormal2D_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; field_simp [hne]; linarith [Real.mul_self_sqrt hpos.le]

/-- Unit-length identity for `graphInwardLiquidNormal2D hx`. -/
theorem dotProduct_graphInwardLiquidNormal2D_self (hx : ℝ) :
    dotProduct (graphInwardLiquidNormal2D hx) (graphInwardLiquidNormal2D hx) = 1 := by
  rw [graphInwardLiquidNormal2D_eq_neg, neg_dotProduct, dotProduct_neg, neg_neg,
    dotProduct_graphOutwardNormal2D_self]

/-- Unit-length identity for `graphUnitTangent2D hx`. -/
theorem dotProduct_graphUnitTangent2D_self (hx : ℝ) :
    dotProduct (graphUnitTangent2D hx) (graphUnitTangent2D hx) = 1 := by
  have hpos : 0 < 1 + hx ^ 2 := by positivity
  have hne : Real.sqrt (1 + hx ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [dotProduct, Fin.sum_univ_two, graphUnitTangent2D_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; field_simp [hne]; linarith [Real.mul_self_sqrt hpos.le]

/-- Orthogonality of `graphOutwardNormal2D hx` and `graphUnitTangent2D hx`. -/
theorem dotProduct_graphOutwardNormal2D_unitTangent (hx : ℝ) :
    dotProduct (graphOutwardNormal2D hx) (graphUnitTangent2D hx) = 0 := by
  simp only [dotProduct, Fin.sum_univ_two, graphOutwardNormal2D_apply, graphUnitTangent2D_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Orthogonality of `graphInwardLiquidNormal2D hx` and `graphUnitTangent2D hx`. -/
theorem dotProduct_graphInwardLiquidNormal2D_unitTangent (hx : ℝ) :
    dotProduct (graphInwardLiquidNormal2D hx) (graphUnitTangent2D hx) = 0 := by
  rw [graphInwardLiquidNormal2D_eq_neg, neg_dotProduct,
    dotProduct_graphOutwardNormal2D_unitTangent, neg_zero]

/-- Kinematic free-surface equivalence for the outward normal `graphOutwardNormal2D hx`:
`v ⬝ᵥ n = h_t / √(1 + h_x²) ↔ h_t + v_1 h_x - v_2 = 0`. -/
theorem kinematic_graphOutwardNormal2D_iff (v1 v2 hx ht : ℝ) :
    dotProduct ![v1, v2] (graphOutwardNormal2D hx) = ht / Real.sqrt (1 + hx ^ 2) ↔
      ht + v1 * hx - v2 = 0 := by
  have hne : Real.sqrt (1 + hx ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [dotProduct, Fin.sum_univ_two, graphOutwardNormal2D_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one]
  refine ⟨fun h ↦ ?_, fun h ↦ by field_simp [hne]; linarith⟩
  have hmul := congrArg (· * Real.sqrt (1 + hx ^ 2)) h; field_simp [hne] at hmul; linarith

/-- Kinematic free-surface equivalence for `graphInwardLiquidNormal2D hx`:
`v ⬝ᵥ n_1 = -h_t / √(1 + h_x²) ↔ h_t + v_1 h_x - v_2 = 0`. -/
theorem kinematic_graphInwardLiquidNormal2D_iff (v1 v2 hx ht : ℝ) :
    dotProduct ![v1, v2] (graphInwardLiquidNormal2D hx) = -ht / Real.sqrt (1 + hx ^ 2) ↔
      ht + v1 * hx - v2 = 0 := by
  rw [graphInwardLiquidNormal2D_eq_neg, dotProduct_neg, neg_div, neg_inj]
  exact kinematic_graphOutwardNormal2D_iff v1 v2 hx ht

/-- Explicit normal time derivative formula on an evolving 2D graph `y = h(x, t)` along a normal
curve `γ(t) = ![γ₁(t), h(γ₁(t), t)]` with `γ₁(t₀) = x₀` and
`γ'(t₀) = v_n • graphOutwardNormal2D (∂_x h(x₀, t₀))`. -/
theorem deriv_normalParam_graph2D {h : ℝ → ℝ → ℝ} {w : (Fin 2 → ℝ) → ℝ → ℝ}
    {γ : ℝ → (Fin 2 → ℝ)} {γ1 : ℝ → ℝ} {vn x₀ t₀ : ℝ}
    (hγ_eq : ∀ t, γ t = ![γ1 t, h (γ1 t) t]) (hγ1_0 : γ1 t₀ = x₀)
    (hγ_deriv : HasDerivAt γ (vn • graphOutwardNormal2D (deriv (fun x ↦ h x t₀) x₀)) t₀)
    (hw : DifferentiableAt ℝ (Function.uncurry w) (![x₀, h x₀ t₀], t₀))
    (hh : DifferentiableAt ℝ (Function.uncurry h) (x₀, t₀)) :
    let wTilde : ℝ → ℝ → ℝ := fun x t ↦ w ![x, h x t] t
    deriv (fun t ↦ w (γ t) t) t₀ =
      -(deriv (fun x ↦ h x t₀) x₀ * vn / Real.sqrt (1 + (deriv (fun x ↦ h x t₀) x₀) ^ 2)) *
          deriv (fun x ↦ wTilde x t₀) x₀ +
        deriv (fun t ↦ wTilde x₀ t) t₀ := by
  intro wTilde; set hx₀ := deriv (fun x ↦ h x t₀) x₀
  let pi0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  have hγ1_eq : (pi0 ∘ γ) = γ1 := by funext t; simp [pi0, hγ_eq t]
  have hγ1_deriv : HasDerivAt γ1 (-(hx₀ * vn / Real.sqrt (1 + hx₀ ^ 2))) t₀ := by
    have h0 := pi0.hasFDerivAt.comp_hasDerivAt t₀ hγ_deriv
    rw [hγ1_eq] at h0; refine h0.congr_deriv ?_
    simp only [pi0, ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul,
      graphOutwardNormal2D_apply, Matrix.cons_val_zero]; ring
  have hpair_eq : (fun p : ℝ × ℝ ↦ (![p.1, h p.1 p.2] : Fin 2 → ℝ)) =
      fun p ↦ clmSingle2D 0 p.1 + clmSingle2D 1 (Function.uncurry h p) := by
    funext p i; fin_cases i <;> simp [Function.uncurry]
  have hΦ_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ ((![p.1, h p.1 p.2] : Fin 2 → ℝ), p.2))
      (x₀, t₀) := by
    refine DifferentiableAt.prodMk ?_ differentiableAt_snd; rw [hpair_eq]
    exact ((clmSingle2D 0).differentiableAt.comp (x₀, t₀) differentiableAt_fst).add
      ((clmSingle2D 1).differentiableAt.comp (x₀, t₀) hh)
  have hwT_diff : DifferentiableAt ℝ (Function.uncurry wTilde) (x₀, t₀) :=
    DifferentiableAt.comp (g := Function.uncurry w) (x₀, t₀) hw hΦ_diff
  let WT : ℝ × ℝ → ℝ := Function.uncurry wTilde
  have hWT₀ : HasFDerivAt WT (fderiv ℝ WT (x₀, t₀)) (x₀, t₀) := hwT_diff.hasFDerivAt
  have hWTγ : HasFDerivAt WT (fderiv ℝ WT (x₀, t₀)) (γ1 t₀, t₀) := by rw [hγ1_0]; exact hWT₀
  set c := -(hx₀ * vn / Real.sqrt (1 + hx₀ ^ 2))
  have hcomp : HasDerivAt (WT ∘ fun t ↦ (γ1 t, t)) (fderiv ℝ WT (x₀, t₀) (c, 1)) t₀ :=
    HasFDerivAt.comp_hasDerivAt t₀ hWTγ (hγ1_deriv.prodMk (hasDerivAt_id' t₀))
  have hdx : HasDerivAt (WT ∘ fun x ↦ (x, t₀)) (fderiv ℝ WT (x₀, t₀) (1, 0)) x₀ :=
    HasFDerivAt.comp_hasDerivAt x₀ hWT₀ ((hasDerivAt_id' x₀).prodMk (hasDerivAt_const x₀ t₀))
  have hdt : HasDerivAt (WT ∘ fun t ↦ (x₀, t)) (fderiv ℝ WT (x₀, t₀) (0, 1)) t₀ :=
    HasFDerivAt.comp_hasDerivAt t₀ hWT₀ ((hasDerivAt_const t₀ x₀).prodMk (hasDerivAt_id' t₀))
  have hfun_eq : (fun t ↦ w (γ t) t) = WT ∘ fun t ↦ (γ1 t, t) := by
    funext t; simp [WT, wTilde, hγ_eq t]
  have hvec : ((c, (1 : ℝ)) : ℝ × ℝ) = c • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hfun_eq, hcomp.deriv, hvec, map_add, map_smul, smul_eq_mul, ← hdx.deriv, ← hdt.deriv]; rfl

/-- Two-dimensional projector factorization: `tangentProj2D (graphOutwardNormal2D hx) = τ ⊗ τ`. -/
theorem tangentProj2D_graphOutwardNormal2D_eq_vecMulVec (hx : ℝ) :
    tangentProj2D (graphOutwardNormal2D hx) =
      Matrix.vecMulVec (graphUnitTangent2D hx) (graphUnitTangent2D hx) := by
  have hpos : 0 < 1 + hx ^ 2 := by positivity
  have hne : Real.sqrt (1 + hx ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tangentProj2D_apply, Matrix.vecMulVec_apply, graphOutwardNormal2D_apply,
      graphUnitTangent2D_apply] <;>
    field_simp [hne] <;> linarith [Real.mul_self_sqrt hpos.le]

private lemma hasDerivAt_graphPullback2D {h : ℝ → ℝ} {f : (Fin 2 → ℝ) → ℝ} {x : ℝ}
    (hh : DifferentiableAt ℝ h x) (hf : DifferentiableAt ℝ f ![x, h x]) :
    HasDerivAt (fun ξ ↦ f ![ξ, h ξ]) (dotProduct (ambientGrad2D f ![x, h x]) ![1, deriv h x]) x :=
  by
    have hcurve_eq : (fun ξ : ℝ ↦ (![ξ, h ξ] : Fin 2 → ℝ)) =
        fun ξ ↦ clmSingle2D 0 ξ + clmSingle2D 1 (h ξ) := by funext ξ i; fin_cases i <;> simp
    have h0 : HasDerivAt (fun ξ ↦ clmSingle2D 0 ξ) (clmSingle2D 0 1) x :=
      (clmSingle2D 0).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id' x)
    have h1 : HasDerivAt (fun ξ ↦ clmSingle2D 1 (h ξ)) (clmSingle2D 1 (deriv h x)) x :=
      (clmSingle2D 1).hasFDerivAt.comp_hasDerivAt x hh.hasDerivAt
    have hcurve : HasDerivAt (fun ξ : ℝ ↦ (![ξ, h ξ] : Fin 2 → ℝ)) ![1, deriv h x] x := by
      rw [hcurve_eq]; refine (h0.add h1 : HasDerivAt (fun ξ ↦ _ + _) _ x).congr_deriv ?_
      funext i; fin_cases i <;> simp
    have hcomp : HasDerivAt (f ∘ fun ξ : ℝ ↦ (![ξ, h ξ] : Fin 2 → ℝ))
        (fderiv ℝ f ![x, h x] ![1, deriv h x]) x := hf.hasFDerivAt.comp_hasDerivAt x hcurve
    refine hcomp.congr_deriv ?_
    have hvec : (![1, deriv h x] : Fin 2 → ℝ) =
        (1 : ℝ) • Pi.single (0 : Fin 2) 1 + deriv h x • Pi.single (1 : Fin 2) 1 := by
      funext i; fin_cases i <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [dotProduct, Fin.sum_univ_two, ambientGrad2D_apply, mul_comm]

/-- Directional tangential gradient formula along `y = h(x)`:
`(∇_τ f)(x, h(x)) ⬝ᵥ τ = (1 + (h'(x))²)^{-1/2} d/dx (f(x, h(x)))`. -/
theorem dotProduct_scalarTangentialGrad2D_unitTangent {h : ℝ → ℝ} {f : (Fin 2 → ℝ) → ℝ} {x : ℝ}
    (hh : DifferentiableAt ℝ h x) (hf : DifferentiableAt ℝ f ![x, h x]) :
    dotProduct (scalarTangentialGrad2D (graphOutwardNormal2D (deriv h x)) f ![x, h x])
        (graphUnitTangent2D (deriv h x)) =
      (Real.sqrt (1 + (deriv h x) ^ 2))⁻¹ * deriv (fun ξ ↦ f ![ξ, h ξ]) x := by
  rw [scalarTangentialGrad2D_def, tangentProj2D_graphOutwardNormal2D_eq_vecMulVec,
    vecMulVec_mulVec_real, smul_dotProduct, dotProduct_graphUnitTangent2D_self, smul_eq_mul,
    mul_one, (hasDerivAt_graphPullback2D hh hf).deriv]
  simp only [dotProduct, Fin.sum_univ_two, graphUnitTangent2D_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

/-- Ambient gradient directional projection along `τ = graphUnitTangent2D (deriv h x)`. -/
theorem dotProduct_ambientGrad2D_unitTangent {h : ℝ → ℝ} {f : (Fin 2 → ℝ) → ℝ} {x : ℝ}
    (hh : DifferentiableAt ℝ h x) (hf : DifferentiableAt ℝ f ![x, h x]) :
    dotProduct (ambientGrad2D f ![x, h x]) (graphUnitTangent2D (deriv h x)) =
      (Real.sqrt (1 + (deriv h x) ^ 2))⁻¹ * deriv (fun ξ ↦ f ![ξ, h ξ]) x := by
  rw [(hasDerivAt_graphPullback2D hh hf).deriv]
  simp only [dotProduct, Fin.sum_univ_two, graphUnitTangent2D_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

/-- Ambient-extension independence of the tangential gradient along a 2D graph `y = h(x)`. -/
theorem scalarTangentialGrad2D_eq_of_eq_on_graph {h : ℝ → ℝ} {f₁ f₂ : (Fin 2 → ℝ) → ℝ} {x : ℝ}
    (hh : DifferentiableAt ℝ h x) (hf₁ : DifferentiableAt ℝ f₁ ![x, h x])
    (hf₂ : DifferentiableAt ℝ f₂ ![x, h x]) (heq : ∀ᶠ ξ in 𝓝 x, f₁ ![ξ, h ξ] = f₂ ![ξ, h ξ]) :
    scalarTangentialGrad2D (graphOutwardNormal2D (deriv h x)) f₁ ![x, h x] =
      scalarTangentialGrad2D (graphOutwardNormal2D (deriv h x)) f₂ ![x, h x] ∧
      dotProduct (ambientGrad2D f₁ ![x, h x]) (graphUnitTangent2D (deriv h x)) =
        dotProduct (ambientGrad2D f₂ ![x, h x]) (graphUnitTangent2D (deriv h x)) := by
  have hev : (fun ξ ↦ f₁ ![ξ, h ξ]) =ᶠ[𝓝 x] fun ξ ↦ f₂ ![ξ, h ξ] := heq
  have hdot : dotProduct (ambientGrad2D f₁ ![x, h x]) (graphUnitTangent2D (deriv h x)) =
      dotProduct (ambientGrad2D f₂ ![x, h x]) (graphUnitTangent2D (deriv h x)) := by
    rw [dotProduct_ambientGrad2D_unitTangent hh hf₁, dotProduct_ambientGrad2D_unitTangent hh hf₂,
      hev.deriv_eq]
  refine ⟨?_, hdot⟩
  rw [scalarTangentialGrad2D_def, scalarTangentialGrad2D_def,
    tangentProj2D_graphOutwardNormal2D_eq_vecMulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real,
    dotProduct_comm (graphUnitTangent2D (deriv h x)),
    dotProduct_comm (graphUnitTangent2D (deriv h x)), hdot]

/-- Weak 1D arc-length surface divergence identity along `y = h(x)` over `[x₁, x₂]` with
endpoint-vanishing test function `φ`. -/
theorem graphSurfaceDiv2D_weak_eq {h aTilde : ℝ → ℝ} {φ : (Fin 2 → ℝ) → ℝ} {x₁ x₂ : ℝ}
    (hh : ContDiff ℝ 1 h) (ha : ContDiff ℝ 1 aTilde) (hφ : ContDiff ℝ 1 φ)
    (hφ₁ : φ ![x₁, h x₁] = 0) (hφ₂ : φ ![x₂, h x₂] = 0) :
    (∫ x in x₁..x₂, graphSurfaceDiv2D (deriv h x) aTilde x * φ ![x, h x] *
        Real.sqrt (1 + (deriv h x) ^ 2)) =
      -∫ x in x₁..x₂,
        dotProduct (aTilde x • graphUnitTangent2D (deriv h x))
          (scalarTangentialGrad2D (graphOutwardNormal2D (deriv h x)) φ ![x, h x]) *
          Real.sqrt (1 + (deriv h x) ^ 2) := by
  let φTilde : ℝ → ℝ := fun x ↦ φ ![x, h x]
  have hcurve_c1 : ContDiff ℝ 1 (fun x : ℝ ↦ (![x, h x] : Fin 2 → ℝ)) := by
    have heq : (fun x : ℝ ↦ (![x, h x] : Fin 2 → ℝ)) =
        fun x ↦ clmSingle2D 0 x + clmSingle2D 1 (h x) := by funext x i; fin_cases i <;> simp
    rw [heq]; exact ((clmSingle2D 0).contDiff.comp contDiff_id).add
      ((clmSingle2D 1).contDiff.comp hh)
  have hφT_c1 : ContDiff ℝ 1 φTilde := hφ.comp hcurve_c1
  have hlhs_pt (x : ℝ) :
      graphSurfaceDiv2D (deriv h x) aTilde x * φ ![x, h x] * Real.sqrt (1 + (deriv h x) ^ 2) =
        deriv aTilde x * φTilde x := by
    have hne : Real.sqrt (1 + (deriv h x) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [graphSurfaceDiv2D_def]; dsimp only [φTilde]; field_simp [hne]
  have hrhs_pt (x : ℝ) :
      dotProduct (aTilde x • graphUnitTangent2D (deriv h x))
          (scalarTangentialGrad2D (graphOutwardNormal2D (deriv h x)) φ ![x, h x]) *
        Real.sqrt (1 + (deriv h x) ^ 2) = aTilde x * deriv φTilde x := by
    have hne : Real.sqrt (1 + (deriv h x) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm,
      dotProduct_scalarTangentialGrad2D_unitTangent (hh.differentiable one_ne_zero x)
        (hφ.differentiable one_ne_zero ![x, h x])]
    dsimp only [φTilde]; field_simp [hne]
  simp_rw [hlhs_pt, hrhs_pt]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := aTilde) (u' := deriv aTilde) (v := φTilde) (v' := deriv φTilde)
    (fun x _ ↦ (ha.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ (hφT_c1.differentiable one_ne_zero x).hasDerivAt)
    ((ha.continuous_deriv le_rfl).intervalIntegrable x₁ x₂)
    ((hφT_c1.continuous_deriv le_rfl).intervalIntegrable x₁ x₂)
  have hend1 : φTilde x₁ = 0 := hφ₁; have hend2 : φTilde x₂ = 0 := hφ₂
  rw [hend1, hend2, mul_zero, mul_zero, sub_self, zero_sub] at hibp; linarith

/-- Frenet curvature characterization along a `C²` graph `y = h(x)`. -/
theorem dotProduct_deriv_graphUnitTangent2D_outwardNormal {h : ℝ → ℝ} {x : ℝ}
    (hh : ContDiffAt ℝ 2 h x) :
    (Real.sqrt (1 + (deriv h x) ^ 2))⁻¹ *
        dotProduct (deriv (fun ξ ↦ graphUnitTangent2D (deriv h ξ)) x)
          (graphOutwardNormal2D (deriv h x)) =
      graphCurvature2D (deriv h x) (deriv (deriv h) x) := by
  have hdh_diff : DifferentiableAt ℝ (deriv h) x := by
    let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
    have heq : deriv h = fun ξ ↦ ev1 (fderiv ℝ h ξ) := by funext ξ; rfl
    rw [heq]; exact ev1.differentiableAt.comp x
      ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  set hx := deriv h x; set hxx := deriv (deriv h) x
  have hpos : 0 < 1 + hx ^ 2 := by positivity
  have hsq_ne : Real.sqrt (1 + hx ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hpow : HasDerivAt (fun ξ ↦ (deriv h ξ) ^ 2) (2 * hx * hxx) x := by
    convert hdh_diff.hasDerivAt.pow 2 using 1; simp [hx, hxx, pow_one]
  have h1_raw : HasDerivAt (fun ξ ↦ 1 + (deriv h ξ) ^ 2) (0 + 2 * hx * hxx) x :=
    (hasDerivAt_const x (1 : ℝ)).add hpow
  have h1 : HasDerivAt (fun ξ ↦ 1 + (deriv h ξ) ^ 2) (2 * hx * hxx) x := by
    simpa only [zero_add] using h1_raw
  let cFn : ℝ → ℝ := fun ξ ↦ (Real.sqrt (1 + (deriv h ξ) ^ 2))⁻¹
  let c' : ℝ := -(((Real.sqrt (1 + hx ^ 2)) ^ 2)⁻¹) *
    ((1 / (2 * Real.sqrt (1 + hx ^ 2))) * (2 * hx * hxx))
  have hc : HasDerivAt cFn c' x :=
    (hasDerivAt_inv hsq_ne).comp x ((Real.hasDerivAt_sqrt hpos.ne').comp x h1)
  have hv : HasDerivAt (fun ξ : ℝ ↦ (![1, deriv h ξ] : Fin 2 → ℝ)) ![0, hxx] x := by
    have heq : (fun ξ : ℝ ↦ (![1, deriv h ξ] : Fin 2 → ℝ)) =
        fun ξ ↦ clmSingle2D 0 1 + clmSingle2D 1 (deriv h ξ) := by funext ξ i; fin_cases i <;> simp
    have h0 := hasDerivAt_const x (clmSingle2D 0 1)
    have h2 : HasDerivAt (fun ξ ↦ clmSingle2D 1 (deriv h ξ)) (clmSingle2D 1 hxx) x :=
      (clmSingle2D 1).hasFDerivAt.comp_hasDerivAt x hdh_diff.hasDerivAt
    rw [heq]; refine (h0.add h2 : HasDerivAt (fun ξ ↦ _ + _) _ x).congr_deriv ?_
    funext i; fin_cases i <;> simp
  have hτ : HasDerivAt (fun ξ ↦ graphUnitTangent2D (deriv h ξ))
      (c' • ![1, hx] + cFn x • ![0, hxx]) x := by
    have hraw : HasDerivAt (fun ξ ↦ cFn ξ • (![1, deriv h ξ] : Fin 2 → ℝ))
        (cFn x • ![0, hxx] + c' • ![1, hx]) x := hc.smul hv
    simpa only [graphUnitTangent2D_def, cFn, hx, add_comm] using hraw
  have horth : dotProduct (![1, hx] : Fin 2 → ℝ) (graphOutwardNormal2D hx) = 0 := by
    simp only [dotProduct, Fin.sum_univ_two, graphOutwardNormal2D_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  rw [hτ.deriv, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, horth,
    mul_zero, zero_add]
  simp only [cFn, hx, dotProduct, Fin.sum_univ_two, graphOutwardNormal2D_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, mul_one, graphCurvature2D_def]
  field_simp [hsq_ne]

end Explicit2DGraph

end Papers.arxiv_2112_12406

end
