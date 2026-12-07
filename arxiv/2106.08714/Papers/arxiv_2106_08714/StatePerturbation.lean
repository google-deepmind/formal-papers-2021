module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Naumann, "Numerical Stability of
   Tangents and Adjoints of Implicit Functions", arXiv:2106.08714,
   https://arxiv.org/abs/2106.08714. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08714.ImplicitCalculus

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# First-Order State-Perturbation Calculus for Symbolic Tangents and Adjoints

This module formalizes the first-order Fréchet derivatives of symbolic tangents and two-stage
symbolic adjoints with respect to perturbations in the primal state `x ∈ ℝⁿ`
(`arXiv:2106.08714`, v1, Section 3.2), including directional action and index-sum identities
for the second-derivative contraction matrices and a concrete counterexample verifying the
corrected signs in the nonlinear state-perturbation formulas.

## Main declarations

- `Papers.arxiv_2106_08714.toEuclideanLin_deltaTanJacX`,
  `Papers.arxiv_2106_08714.toEuclideanLin_deltaTanJacP`,
  `Papers.arxiv_2106_08714.toEuclideanLin_deltaAdjJacX`,
  `Papers.arxiv_2106_08714.toEuclideanLin_deltaAdjJacP`.
- `Papers.arxiv_2106_08714.deltaTanJacX_apply_eq_sum`,
  `Papers.arxiv_2106_08714.deltaTanJacP_apply_eq_sum`,
  `Papers.arxiv_2106_08714.deltaAdjJacX_apply_eq_sum`,
  `Papers.arxiv_2106_08714.deltaAdjJacP_apply_eq_sum`.
- `Papers.arxiv_2106_08714.hasFDerivAt_symTangent_state`,
  `Papers.arxiv_2106_08714.hasFDerivAt_symAdjointAux_state`,
  `Papers.arxiv_2106_08714.hasFDerivAt_symAdjoint_state`.
- `Papers.arxiv_2106_08714.erratum2_nonlinear_sign_counterexample`.

## Source correspondence

- `paper.tex` (`arXiv:2106.08714`, v1):
  - Section 3.2 (state-perturbation linearization of nonlinear tangents and adjoints):
    `toEuclideanLin_deltaTanJacX`, `toEuclideanLin_deltaTanJacP`, `toEuclideanLin_deltaAdjJacX`,
    `toEuclideanLin_deltaAdjJacP`, `deltaTanJacX_apply_eq_sum`, `deltaTanJacP_apply_eq_sum`,
    `deltaAdjJacX_apply_eq_sum`, `deltaAdjJacP_apply_eq_sum`, `hasFDerivAt_symTangent_state`,
    `hasFDerivAt_symAdjointAux_state`, `hasFDerivAt_symAdjoint_state`.

## Implementation notes

- Section 3.2, lines 387, 398, 419, and 435–436 of `paper.tex`
  (`arXiv:2106.08714`, v1): differentiating `R_x ẋ + R_p ṗ = 0` (`Δṗ = 0`) and `R_xᵀ z = -x̄`
  (`Δx̄ = 0`) yields `Δẋ = -R_x⁻¹ (ΔR_x ẋ + ΔR_p ṗ)` and `Δz = -R_x⁻ᵀ ΔR_xᵀ z`, whereas the
  preprint omits the leading minus signs (and consequently writes `+` instead of `-` before
  `R_pᵀ R_x⁻ᵀ ΔR̄_x` in `Δp̄`); verified in `erratum2_nonlinear_sign_counterexample` and
  proved in `hasFDerivAt_symTangent_state`, `hasFDerivAt_symAdjointAux_state`, and
  `hasFDerivAt_symAdjoint_state`.
-/

public section

open Filter Set
open scoped Topology ContDiff RealInnerProductSpace Matrix

namespace Papers.arxiv_2106_08714

/-! ### Private Euclidean Calculus Helpers -/

private lemma sum_ofLp_smul_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, v.ofLp j • (EuclideanSpace.single j (1 : ℝ)) = v := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [EuclideanSpace.single, Pi.single_apply]

private lemma toEuclideanLin_apply_ofLp {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (A.toEuclideanLin v).ofLp i = ∑ j : Fin m, A i j * v.ofLp j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_single_ofLp {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) :
    (A.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))).ofLp i = A i j := by
  rw [toEuclideanLin_apply_ofLp]
  simp [EuclideanSpace.single]

private lemma toEuclideanLin_mul_apply {n m k : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  simp only [toEuclideanLin_apply_ofLp, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private lemma toEuclideanLin_add_apply {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v := by
  ext i
  simp [toEuclideanLin_apply_ofLp]

private lemma toEuclideanLin_sub_apply {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (A - B).toEuclideanLin v = A.toEuclideanLin v - B.toEuclideanLin v := by
  ext i
  simp [toEuclideanLin_apply_ofLp]

private lemma toEuclideanLin_one_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
  ext i
  simp

private lemma differentiableAt_coord_iff {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    DifferentiableAt ℝ g x ↔ ∀ i : Fin m, DifferentiableAt ℝ (fun x' ↦ (g x').ofLp i) x := by
  constructor
  · intro hg i
    exact ((PiLp.proj 2 (fun _ : Fin m ↦ ℝ) i).differentiableAt).comp x hg
  · intro hcoord
    have heq : g = fun x' ↦ WithLp.toLp 2 fun i ↦ (g x').ofLp i := by
      ext x' i
      rfl
    rw [heq]
    exact ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearEquiv.differentiableAt).comp
      x (differentiableAt_pi.mpr hcoord)

private lemma fderiv_coord_apply {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g x)
    (i : Fin m) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun x' ↦ (g x').ofLp i) x v = (fderiv ℝ g x v).ofLp i := by
  have hd : HasFDerivAt (fun x' ↦ (PiLp.proj 2 (fun _ : Fin m ↦ ℝ) i) (g x'))
      ((PiLp.proj 2 (fun _ : Fin m ↦ ℝ) i) ∘L fderiv ℝ g x) x :=
    ((PiLp.proj 2 (fun _ : Fin m ↦ ℝ) i).hasFDerivAt).comp x hg.hasFDerivAt
  have hd' : HasFDerivAt (fun x' ↦ (g x').ofLp i)
      ((PiLp.proj 2 (fun _ : Fin m ↦ ℝ) i) ∘L fderiv ℝ g x) x := hd
  rw [hd'.fderiv]
  rfl

private lemma differentiableAt_rect_toEuclideanCLM {n r c : ℕ}
    {B : EuclideanSpace ℝ (Fin n) → Matrix (Fin r) (Fin c) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hB : ∀ i j, DifferentiableAt ℝ (fun x' ↦ B x' i j) x) :
    DifferentiableAt ℝ
      (fun x' ↦ ((B x').toEuclideanLin).toContinuousLinearMap) x := by
  let eR := (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let post : (EuclideanSpace ℝ (Fin c) →L[ℝ] (Fin r → ℝ)) →L[ℝ]
      (EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
    ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin c)) (Fin r → ℝ) (EuclideanSpace ℝ (Fin r))
      eR
  let piLM : ((i : Fin r) → (EuclideanSpace ℝ (Fin c) →L[ℝ] ℝ)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin c) →L[ℝ] (Fin r → ℝ)) :=
    { toFun := ContinuousLinearMap.pi
      map_add' := fun f g ↦ by ext v i; simp
      map_smul' := fun c f ↦ by ext v i; simp }
  let piCLM : ((i : Fin r) → (EuclideanSpace ℝ (Fin c) →L[ℝ] ℝ)) →L[ℝ]
      (EuclideanSpace ℝ (Fin c) →L[ℝ] (Fin r → ℝ)) :=
    { piLM with cont := piLM.continuous_of_finiteDimensional }
  let rowFn : EuclideanSpace ℝ (Fin n) → (i : Fin r) → (EuclideanSpace ℝ (Fin c) →L[ℝ] ℝ) :=
    fun x' i ↦ ∑ j : Fin c, (B x' i j) • (PiLp.proj 2 (fun _ : Fin c ↦ ℝ) j)
  have hrowFn : DifferentiableAt ℝ rowFn x :=
    differentiableAt_pi.mpr fun i : Fin r ↦
      DifferentiableAt.fun_sum fun j _ ↦ (hB i j).smul_const _
  have heq : (fun x' ↦ ((B x').toEuclideanLin).toContinuousLinearMap) =
      (post ∘L piCLM) ∘ rowFn := by
    ext x' v i
    simp [post, piCLM, piLM, rowFn, eR, toEuclideanLin_apply_ofLp]
  rw [heq]
  exact (post ∘L piCLM).differentiableAt.comp x hrowFn

private lemma differentiableAt_matrix_toEuclideanCLM {n r : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin r) (Fin r) ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hA : ∀ i j, DifferentiableAt ℝ (fun x' ↦ A x' i j) x) :
    DifferentiableAt ℝ (fun x' ↦ Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) (A x')) x :=
  differentiableAt_rect_toEuclideanCLM hA

private lemma differentiableAt_jacX_entry {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hR : ContDiffAt ℝ 2 R (x, p)) (i j : Fin n) :
    DifferentiableAt ℝ (fun x' ↦ jacX R x' p i j) x := by
  have hslice : ContDiffAt ℝ 2 (fun x' ↦ R (x', p)) x :=
    hR.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ (fun x' ↦ R (x', p))) x :=
    (hslice.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
  have hvec : DifferentiableAt ℝ (fun x' ↦ fderiv ℝ (fun y ↦ R (y, p)) x' ej) x :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ej).differentiableAt).comp x hfderiv
  have hcoord := (differentiableAt_coord_iff.mp hvec) i
  simpa only [jacX_apply] using hcoord

private lemma differentiableAt_jacP_entry {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hR : ContDiffAt ℝ 2 R (x, p)) (i : Fin n) (j : Fin m) :
    DifferentiableAt ℝ (fun x' ↦ jacP R x' p i j) x := by
  obtain ⟨u, hu, hRu⟩ := hR.contDiffOn (le_refl 2) (by simp)
  rcases mem_nhds_iff.mp hu with ⟨v, hv_sub, hv_open, hxp_v⟩
  have hslice_v : IsOpen {x' | (x', p) ∈ v} :=
    hv_open.preimage (continuous_id.prodMk continuous_const)
  have hev_eq : (fun x' ↦ jacP R x' p i j) =ᶠ[𝓝 x]
      (fun x' ↦ (fderiv ℝ R (x', p) (0, EuclideanSpace.single j 1)).ofLp i) := by
    filter_upwards [hslice_v.mem_nhds hxp_v] with x' hx'
    have hRx' : DifferentiableAt ℝ R (x', p) :=
      ((hRu.mono hv_sub).contDiffAt (hv_open.mem_nhds hx')).differentiableAt two_ne_zero
    have hdp := fderiv_prod_eq_jacX_add_jacP hRx' 0 (EuclideanSpace.single j 1)
    rw [map_zero, zero_add] at hdp
    have hdp_i := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hdp
    rw [toEuclideanLin_single_ofLp] at hdp_i
    exact hdp_i.symm
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ R) (x, p) :=
    (hR.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  let v₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
    (0, EuclideanSpace.single j (1 : ℝ))
  have hvec : DifferentiableAt ℝ (fun x' ↦ fderiv ℝ R (x', p) v₀) x :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v₀).differentiableAt).comp x
      (hfderiv.comp x (differentiableAt_id.prodMk (differentiableAt_const p)))
  exact ((differentiableAt_coord_iff.mp hvec) i).congr_of_eventuallyEq hev_eq

/-! ### Directional Actions and Index-Sum Expansions -/

/-- Directional action `(deltaTanJacX R x p xdot) dx = D_{x}(R_x ẋ)[dx]`. -/
theorem toEuclideanLin_deltaTanJacX {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hR : ContDiffAt ℝ 2 R (x, p))
    (xdot dx : EuclideanSpace ℝ (Fin n)) :
    (deltaTanJacX R x p xdot).toEuclideanLin dx =
      fderiv ℝ (fun x' ↦ (jacX R x' p).toEuclideanLin xdot) x dx := by
  have hd : DifferentiableAt ℝ (fun x' ↦ (jacX R x' p).toEuclideanLin xdot) x := by
    refine differentiableAt_coord_iff.mpr fun i ↦ ?_
    simp only [toEuclideanLin_apply_ofLp]
    exact DifferentiableAt.fun_sum fun j _ ↦
      (differentiableAt_jacX_entry hR i j).mul_const (xdot.ofLp j)
  ext i
  rw [toEuclideanLin_apply_ofLp, ← fderiv_coord_apply hd i dx]
  conv_rhs => rw [← sum_ofLp_smul_single dx, map_sum]
  simp only [deltaTanJacX_apply, map_smul, smul_eq_mul, mul_comm]

/-- Directional action `(deltaTanJacP R x p pdot) dx = D_{x}(R_p ṗ)[dx]`. -/
theorem toEuclideanLin_deltaTanJacP {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hR : ContDiffAt ℝ 2 R (x, p))
    (pdot : EuclideanSpace ℝ (Fin m)) (dx : EuclideanSpace ℝ (Fin n)) :
    (deltaTanJacP R x p pdot).toEuclideanLin dx =
      fderiv ℝ (fun x' ↦ (jacP R x' p).toEuclideanLin pdot) x dx := by
  have hd : DifferentiableAt ℝ (fun x' ↦ (jacP R x' p).toEuclideanLin pdot) x := by
    refine differentiableAt_coord_iff.mpr fun i ↦ ?_
    simp only [toEuclideanLin_apply_ofLp]
    exact DifferentiableAt.fun_sum fun j _ ↦
      (differentiableAt_jacP_entry hR i j).mul_const (pdot.ofLp j)
  ext i
  rw [toEuclideanLin_apply_ofLp, ← fderiv_coord_apply hd i dx]
  conv_rhs => rw [← sum_ofLp_smul_single dx, map_sum]
  simp only [deltaTanJacP_apply, map_smul, smul_eq_mul, mul_comm]

/-- Directional action `(deltaAdjJacX R x p z) dx = D_{x}(R_xᵀ z)[dx]`. -/
theorem toEuclideanLin_deltaAdjJacX {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hR : ContDiffAt ℝ 2 R (x, p))
    (z dx : EuclideanSpace ℝ (Fin n)) :
    (deltaAdjJacX R x p z).toEuclideanLin dx =
      fderiv ℝ (fun x' ↦ (jacX R x' p)ᵀ.toEuclideanLin z) x dx := by
  have hd : DifferentiableAt ℝ (fun x' ↦ (jacX R x' p)ᵀ.toEuclideanLin z) x := by
    refine differentiableAt_coord_iff.mpr fun j ↦ ?_
    simp only [toEuclideanLin_apply_ofLp, Matrix.transpose_apply]
    exact DifferentiableAt.fun_sum fun i _ ↦
      (differentiableAt_jacX_entry hR i j).mul_const (z.ofLp i)
  ext j
  rw [toEuclideanLin_apply_ofLp, ← fderiv_coord_apply hd j dx]
  conv_rhs => rw [← sum_ofLp_smul_single dx, map_sum]
  simp only [deltaAdjJacX_apply, map_smul, smul_eq_mul, mul_comm]

/-- Directional action `(deltaAdjJacP R x p z) dx = D_{x}(R_pᵀ z)[dx]`. -/
theorem toEuclideanLin_deltaAdjJacP {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hR : ContDiffAt ℝ 2 R (x, p))
    (z : EuclideanSpace ℝ (Fin n)) (dx : EuclideanSpace ℝ (Fin n)) :
    (deltaAdjJacP R x p z).toEuclideanLin dx =
      fderiv ℝ (fun x' ↦ (jacP R x' p)ᵀ.toEuclideanLin z) x dx := by
  have hd : DifferentiableAt ℝ (fun x' ↦ (jacP R x' p)ᵀ.toEuclideanLin z) x := by
    refine differentiableAt_coord_iff.mpr fun j ↦ ?_
    simp only [toEuclideanLin_apply_ofLp, Matrix.transpose_apply]
    exact DifferentiableAt.fun_sum fun i _ ↦
      (differentiableAt_jacP_entry hR i j).mul_const (z.ofLp i)
  ext j
  rw [toEuclideanLin_apply_ofLp, ← fderiv_coord_apply hd j dx]
  conv_rhs => rw [← sum_ofLp_smul_single dx, map_sum]
  simp only [deltaAdjJacP_apply, map_smul, smul_eq_mul, mul_comm]

/-- Index-sum expansion `[ΔṘ_x]_{i,k} = ∑_j (∂(R_x)_{i,j}/∂x_k) ẋ_j`. -/
theorem deltaTanJacX_apply_eq_sum {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hR : ContDiffAt ℝ 2 R (x, p))
    (xdot : EuclideanSpace ℝ (Fin n)) (i k : Fin n) :
    deltaTanJacX R x p xdot i k =
      ∑ j : Fin n,
        (fderiv ℝ (fun x' ↦ jacX R x' p i j) x (EuclideanSpace.single k 1)) * xdot.ofLp j := by
  have hfun : (fun x' ↦ ((jacX R x' p).toEuclideanLin xdot).ofLp i) =
      fun x' ↦ ∑ j : Fin n, jacX R x' p i j * xdot.ofLp j := by
    ext x'
    exact toEuclideanLin_apply_ofLp _ _ _
  rw [deltaTanJacX_apply, hfun, fderiv_fun_sum]
  · simp only [sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_mul_const (differentiableAt_jacX_entry hR i j)]
    simp only [smul_apply, smul_eq_mul, mul_comm]
  · intro j _
    exact (differentiableAt_jacX_entry hR i j).mul_const _

/-- Index-sum expansion `[ΔṘ_p]_{i,k} = ∑_j (∂(R_p)_{i,j}/∂x_k) ṗ_j`. -/
theorem deltaTanJacP_apply_eq_sum {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hR : ContDiffAt ℝ 2 R (x, p))
    (pdot : EuclideanSpace ℝ (Fin m)) (i k : Fin n) :
    deltaTanJacP R x p pdot i k =
      ∑ j : Fin m,
        (fderiv ℝ (fun x' ↦ jacP R x' p i j) x (EuclideanSpace.single k 1)) * pdot.ofLp j := by
  have hfun : (fun x' ↦ ((jacP R x' p).toEuclideanLin pdot).ofLp i) =
      fun x' ↦ ∑ j : Fin m, jacP R x' p i j * pdot.ofLp j := by
    ext x'
    exact toEuclideanLin_apply_ofLp _ _ _
  rw [deltaTanJacP_apply, hfun, fderiv_fun_sum]
  · simp only [sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_mul_const (differentiableAt_jacP_entry hR i j)]
    simp only [smul_apply, smul_eq_mul, mul_comm]
  · intro j _
    exact (differentiableAt_jacP_entry hR i j).mul_const _

/-- Index-sum expansion `[ΔR̄_x]_{j,k} = ∑_i (∂(R_x)_{i,j}/∂x_k) z_i`. -/
theorem deltaAdjJacX_apply_eq_sum {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hR : ContDiffAt ℝ 2 R (x, p))
    (z : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    deltaAdjJacX R x p z j k =
      ∑ i : Fin n,
        (fderiv ℝ (fun x' ↦ jacX R x' p i j) x (EuclideanSpace.single k 1)) * z.ofLp i := by
  have hfun : (fun x' ↦ ((jacX R x' p)ᵀ.toEuclideanLin z).ofLp j) =
      fun x' ↦ ∑ i : Fin n, jacX R x' p i j * z.ofLp i := by
    ext x'
    simp [toEuclideanLin_apply_ofLp]
  rw [deltaAdjJacX_apply, hfun, fderiv_fun_sum]
  · simp only [sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_mul_const (differentiableAt_jacX_entry hR i j)]
    simp only [smul_apply, smul_eq_mul, mul_comm]
  · intro i _
    exact (differentiableAt_jacX_entry hR i j).mul_const _

/-- Index-sum expansion `[ΔR̄_p]_{j,k} = ∑_i (∂(R_p)_{i,j}/∂x_k) z_i`. -/
theorem deltaAdjJacP_apply_eq_sum {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hR : ContDiffAt ℝ 2 R (x, p))
    (z : EuclideanSpace ℝ (Fin n)) (j : Fin m) (k : Fin n) :
    deltaAdjJacP R x p z j k =
      ∑ i : Fin n,
        (fderiv ℝ (fun x' ↦ jacP R x' p i j) x (EuclideanSpace.single k 1)) * z.ofLp i := by
  have hfun : (fun x' ↦ ((jacP R x' p)ᵀ.toEuclideanLin z).ofLp j) =
      fun x' ↦ ∑ i : Fin n, jacP R x' p i j * z.ofLp i := by
    ext x'
    simp [toEuclideanLin_apply_ofLp]
  rw [deltaAdjJacP_apply, hfun, fderiv_fun_sum]
  · simp only [sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_mul_const (differentiableAt_jacP_entry hR i j)]
    simp only [smul_apply, smul_eq_mul, mul_comm]
  · intro i _
    exact (differentiableAt_jacP_entry hR i j).mul_const _

/-! ### State-Perturbation Fréchet Derivatives -/

private lemma hasFDerivAt_nonsing_inv_toEuclideanCLM_apply {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hA : ∀ i j, DifferentiableAt ℝ (fun x' ↦ A x' i j) x)
    (hdet : (A x).det ≠ 0)
    (hb : DifferentiableAt ℝ b x) :
    HasFDerivAt (fun x' ↦ (A x')⁻¹.toEuclideanLin (b x'))
      (LinearMap.toContinuousLinearMap
        { toFun := fun dx ↦ (A x)⁻¹.toEuclideanLin
            (fderiv ℝ b x dx -
              fderiv ℝ (fun x' ↦ (A x').toEuclideanLin ((A x)⁻¹.toEuclideanLin (b x))) x dx)
          map_add' := fun dx₁ dx₂ ↦ by
            simp only [map_add, map_sub]
            abel
          map_smul' := fun (c : ℝ) dx ↦ by
            simp only [map_smul, RingHom.id_apply]
            rw [← smul_sub, map_smul] }) x := by
  let M : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun x' ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A x')
  have hM : DifferentiableAt ℝ M x := differentiableAt_matrix_toEuclideanCLM hA
  have hA_cont : ContinuousAt A x :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ (hA i j).continuousAt
  have hdet_cont : ContinuousAt (fun x' ↦ (A x').det) x := by
    have hdet_poly : Continuous (fun N : Matrix (Fin n) (Fin n) ℝ ↦ N.det) := by fun_prop
    exact hdet_poly.continuousAt.comp hA_cont
  let u : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ :=
    { val := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A x)
      inv := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A x)⁻¹
      val_inv := by
        ext v
        simp [Matrix.toEuclideanCLM_apply, ← toEuclideanLin_mul_apply,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
      inv_val := by
        ext v
        simp [Matrix.toEuclideanCLM_apply, ← toEuclideanLin_mul_apply,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)] }
  have hinv_at :
      HasFDerivAt (Ring.inverse :
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →
            (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
        ((-ContinuousLinearMap.mulLeftRight ℝ _ (↑u⁻¹) (↑u⁻¹))) (M x) :=
    hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hinv_ring : HasFDerivAt (fun x' ↦ Ring.inverse (M x'))
      ((-ContinuousLinearMap.mulLeftRight ℝ _ (↑u⁻¹) (↑u⁻¹)) ∘L fderiv ℝ M x) x :=
    HasFDerivAt.comp (g := Ring.inverse) (f := M) x hinv_at hM.hasFDerivAt
  have hev_inv : (fun x' ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A x')⁻¹) =ᶠ[𝓝 x]
      (fun x' ↦ Ring.inverse (M x')) := by
    filter_upwards [hdet_cont.eventually_ne hdet] with x' hdet'
    let ux' : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ :=
      { val := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A x')
        inv := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A x')⁻¹
        val_inv := by
          ext v
          simp [Matrix.toEuclideanCLM_apply, ← toEuclideanLin_mul_apply,
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet')]
        inv_val := by
          ext v
          simp [Matrix.toEuclideanCLM_apply, ← toEuclideanLin_mul_apply,
            Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet')] }
    have hux'_val : (ux' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = M x' := rfl
    rw [← hux'_val, Ring.inverse_unit]
    rfl
  have hinv_clm : HasFDerivAt (fun x' ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A x')⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ _ (↑u⁻¹) (↑u⁻¹)) ∘L fderiv ℝ M x) x :=
    hinv_ring.congr_of_eventuallyEq hev_inv
  have hclm_app : HasFDerivAt (fun x' ↦ (A x')⁻¹.toEuclideanLin (b x'))
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A x)⁻¹) ∘L fderiv ℝ b x +
        ((-ContinuousLinearMap.mulLeftRight ℝ _ (↑u⁻¹) (↑u⁻¹)) ∘L fderiv ℝ M x).flip (b x)) x := by
    simpa [Matrix.toEuclideanCLM_apply] using hinv_clm.clm_apply hb.hasFDerivAt
  convert hclm_app using 1
  ext dx
  have hv_const : fderiv ℝ (fun x' ↦ (A x').toEuclideanLin ((A x)⁻¹.toEuclideanLin (b x))) x dx =
      fderiv ℝ M x dx ((A x)⁻¹.toEuclideanLin (b x)) := by
    let v₀ := (A x)⁻¹.toEuclideanLin (b x)
    have h1 : HasFDerivAt (fun x' ↦ (A x').toEuclideanLin v₀)
        ((fderiv ℝ M x).flip v₀) x := by
      simpa [M, Matrix.toEuclideanCLM_apply] using hM.hasFDerivAt.clm_apply (hasFDerivAt_const v₀ x)
    rw [h1.fderiv]
    rfl
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, Matrix.toEuclideanCLM_apply,
    hv_const, map_sub]
  abel

/-- First-order state-perturbation derivative of the symbolic tangent:
`D_x(symTangent R · p ṗ)[dx] = -R_x⁻¹ (ΔṘ_x + ΔṘ_p) dx`. -/
theorem hasFDerivAt_symTangent_state {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hR : ContDiffAt ℝ 2 R (x, p)) (hdet : (jacX R x p).det ≠ 0)
    (pdot : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun x' ↦ symTangent R x' p pdot)
      (-(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        ((jacX R x p)⁻¹ *
          (deltaTanJacX R x p (symTangent R x p pdot) + deltaTanJacP R x p pdot)))) x := by
  let b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x' ↦ -(jacP R x' p).toEuclideanLin pdot
  have hb : DifferentiableAt ℝ b x := by
    refine DifferentiableAt.neg (differentiableAt_coord_iff.mpr fun i ↦ ?_)
    simp only [toEuclideanLin_apply_ofLp]
    exact DifferentiableAt.fun_sum fun j _ ↦
      (differentiableAt_jacP_entry hR i j).mul_const (pdot.ofLp j)
  have hfun : (fun x' ↦ symTangent R x' p pdot) =
      fun x' ↦ (jacX R x' p)⁻¹.toEuclideanLin (b x') := by
    ext x'
    simp [b]
  rw [hfun]
  convert hasFDerivAt_nonsing_inv_toEuclideanCLM_apply
    (fun i j ↦ differentiableAt_jacX_entry hR i j) hdet hb using 1
  refine ContinuousLinearMap.ext fun dx ↦ ?_
  have hb_deriv : fderiv ℝ b x dx = -(deltaTanJacP R x p pdot).toEuclideanLin dx := by
    have h1 : fderiv ℝ b x = -fderiv ℝ (fun x' ↦ (jacP R x' p).toEuclideanLin pdot) x :=
      fderiv_neg
    rw [h1, neg_apply, toEuclideanLin_deltaTanJacP hR pdot dx]
  have hbx : (jacX R x p)⁻¹.toEuclideanLin (b x) = symTangent R x p pdot := by
    simp [b]
  have hdx : fderiv ℝ (fun x' ↦ (jacX R x' p).toEuclideanLin (symTangent R x p pdot)) x dx =
      (deltaTanJacX R x p (symTangent R x p pdot)).toEuclideanLin dx :=
    (toEuclideanLin_deltaTanJacX hR _ dx).symm
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    neg_apply, Matrix.toEuclideanCLM_apply, hb_deriv, hbx, hdx,
    toEuclideanLin_mul_apply, sub_eq_add_neg]
  rw [toEuclideanLin_add_apply, map_add, neg_add, add_comm, map_add, map_neg, map_neg]

/-- First-order state-perturbation derivative of the auxiliary adjoint state:
`D_x(symAdjointAux R · p x̄)[dx] = -(R_xᵀ)⁻¹ ΔR̄_x dx`. -/
theorem hasFDerivAt_symAdjointAux_state {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hR : ContDiffAt ℝ 2 R (x, p)) (hdet : (jacX R x p).det ≠ 0)
    (xbar : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x' ↦ symAdjointAux R x' p xbar)
      (-(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p (symAdjointAux R x p xbar)))) x := by
  have hdetT : (jacX R x p)ᵀ.det ≠ 0 := by simpa [Matrix.det_transpose] using hdet
  have hfun : (fun x' ↦ symAdjointAux R x' p xbar) =
      fun x' ↦ ((jacX R x' p)ᵀ)⁻¹.toEuclideanLin (-xbar) := by
    ext x'
    simp
  rw [hfun]
  convert hasFDerivAt_nonsing_inv_toEuclideanCLM_apply (A := fun x' ↦ (jacX R x' p)ᵀ)
    (fun i j ↦ differentiableAt_jacX_entry hR j i) hdetT
    (differentiableAt_const (-xbar)) using 1
  ext dx
  have hbx : ((jacX R x p)ᵀ)⁻¹.toEuclideanLin (-xbar) = symAdjointAux R x p xbar := by
    simp
  have hdx : fderiv ℝ (fun x' ↦ (jacX R x' p)ᵀ.toEuclideanLin
      (symAdjointAux R x p xbar)) x dx =
      (deltaAdjJacX R x p (symAdjointAux R x p xbar)).toEuclideanLin dx :=
    (toEuclideanLin_deltaAdjJacX hR _ dx).symm
  have hconst : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ -xbar) x dx = 0 := by simp
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    neg_apply, Matrix.toEuclideanCLM_apply, hconst, zero_sub, map_neg, hbx, hdx,
    toEuclideanLin_mul_apply]

/-- First-order state-perturbation derivative of the symbolic adjoint:
`D_x(symAdjoint R · p x̄)[dx] = (ΔR̄_p - R_pᵀ (R_xᵀ)⁻¹ ΔR̄_x) dx`. -/
theorem hasFDerivAt_symAdjoint_state {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hR : ContDiffAt ℝ 2 R (x, p)) (hdet : (jacX R x p).det ≠ 0)
    (xbar : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x' ↦ symAdjoint R x' p xbar)
      ((deltaAdjJacP R x p (symAdjointAux R x p xbar) -
        (jacP R x p)ᵀ * ((jacX R x p)ᵀ)⁻¹ *
          deltaAdjJacX R x p (symAdjointAux R x p xbar)).toEuclideanLin.toContinuousLinearMap)
      x := by
  let P_clm : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    fun x' ↦ ((jacP R x' p)ᵀ.toEuclideanLin).toContinuousLinearMap
  have hPT : DifferentiableAt ℝ P_clm x :=
    differentiableAt_rect_toEuclideanCLM fun j i ↦ differentiableAt_jacP_entry hR i j
  have hz := hasFDerivAt_symAdjointAux_state hR hdet xbar
  have hclm := hPT.hasFDerivAt.clm_apply hz
  have heq : (fun x' ↦ P_clm x' (symAdjointAux R x' p xbar)) =
      fun x' ↦ symAdjoint R x' p xbar := by
    funext x'
    ext i
    simp [P_clm, symAdjoint_apply]
  rw [heq] at hclm
  convert hclm using 1
  ext dx i
  let z₀ := symAdjointAux R x p xbar
  have hPT_eval : fderiv ℝ P_clm x dx z₀ = (deltaAdjJacP R x p z₀).toEuclideanLin dx := by
    have h1 : HasFDerivAt (fun x' ↦ P_clm x' z₀) ((fderiv ℝ P_clm x).flip z₀) x := by
      convert hPT.hasFDerivAt.clm_apply (hasFDerivAt_const z₀ x) using 1
      ext v j
      simp [ContinuousLinearMap.flip_apply]
    have h1_eq : fderiv ℝ (fun x' ↦ P_clm x' z₀) x dx = (fderiv ℝ P_clm x dx) z₀ := by
      rw [h1.fderiv]
      rfl
    rw [← h1_eq, toEuclideanLin_deltaAdjJacP hR z₀ dx]
    rfl
  change ((deltaAdjJacP R x p z₀ -
      (jacP R x p)ᵀ * ((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p z₀).toEuclideanLin dx).ofLp i =
    (P_clm x (-(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p z₀)) dx) +
      fderiv ℝ P_clm x dx z₀).ofLp i
  rw [hPT_eval, toEuclideanLin_sub_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  simp only [P_clm, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanCLM_apply,
    map_neg, sub_eq_add_neg]
  rw [add_comm, toEuclideanLin_mul_apply ((jacX R x p)ᵀ)⁻¹]

/-! ### Nonlinear Sign Counterexample (Section 3.2 Erratum Verification) -/

/-- Concrete `Fin 2` nonlinear residual at a primal root `R (x, p) = 0` with nonsingular `R_x`
exhibiting the exact signs of `D_x(symTangent)[dx]`, `D_x(symAdjointAux)[dx]`, and
`D_x(symAdjoint)[dx]` and refuting the omitted minus signs in `paper.tex` lines 387/398, 419, and
435–436. -/
theorem erratum2_nonlinear_sign_counterexample :
    let R : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun qp ↦ WithLp.toLp 2
        ![1 / 2 * (qp.1.ofLp 0) ^ 2 + (qp.1.ofLp 0) * (qp.2.ofLp 0) - 3 / 2, qp.1.ofLp 1]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let pdot : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let xbar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
    let dx : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let xdot := symTangent R x p pdot
    let z := symAdjointAux R x p xbar
    R (x, p) = 0 ∧
    (jacX R x p).det ≠ 0 ∧
    ((fderiv ℝ (fun x' ↦ symTangent R x' p pdot) x dx).ofLp 0 = -(1 / 4 : ℝ) ∧
      (((jacX R x p)⁻¹ * (deltaTanJacX R x p xdot + deltaTanJacP R x p pdot)).toEuclideanLin
        dx).ofLp 0 = (1 / 4 : ℝ) ∧
      fderiv ℝ (fun x' ↦ symTangent R x' p pdot) x dx ≠
        ((jacX R x p)⁻¹ *
          (deltaTanJacX R x p xdot + deltaTanJacP R x p pdot)).toEuclideanLin dx) ∧
    ((fderiv ℝ (fun x' ↦ symAdjointAux R x' p xbar) x dx).ofLp 0 = -(1 / 2 : ℝ) ∧
      ((((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p z).toEuclideanLin dx).ofLp 0 = (1 / 2 : ℝ) ∧
      fderiv ℝ (fun x' ↦ symAdjointAux R x' p xbar) x dx ≠
        (((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p z).toEuclideanLin dx) ∧
    ((fderiv ℝ (fun x' ↦ symAdjoint R x' p xbar) x dx).ofLp 0 = (1 / 2 : ℝ) ∧
      ((deltaAdjJacP R x p z +
        (jacP R x p)ᵀ * ((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p z).toEuclideanLin dx).ofLp 0 =
          (3 / 2 : ℝ) ∧
      fderiv ℝ (fun x' ↦ symAdjoint R x' p xbar) x dx ≠
        (deltaAdjJacP R x p z +
          (jacP R x p)ᵀ * ((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p z).toEuclideanLin dx ∧
      ‖fderiv ℝ (fun x' ↦ symAdjoint R x' p xbar) x dx‖ ≠
        ‖(deltaAdjJacP R x p z +
          (jacP R x p)ᵀ * ((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p z).toEuclideanLin dx‖) := by
  intro R x p pdot xbar dx xdot z
  let coord0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 ∘L
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  let coord1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 ∘L
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hroot : R (x, p) = 0 := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> norm_num [R, x, p]
  have hR_cd : ContDiffAt ℝ 2 R (x, p) := by
    let c10 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      coord0 ∘L ContinuousLinearMap.fst ℝ _ _
    let c20 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      coord0 ∘L ContinuousLinearMap.snd ℝ _ _
    let c11 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      coord1 ∘L ContinuousLinearMap.fst ℝ _ _
    let e2 := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
    have hpi : ContDiff ℝ 2 (fun qp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ![1 / 2 * (c10 qp) ^ 2 + (c10 qp) * (c20 qp) - 3 / 2, c11 qp]) := by
      refine contDiff_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact (((contDiff_const.mul (c10.contDiff.pow 2)).add
          (c10.contDiff.mul c20.contDiff)).sub contDiff_const)
      · exact c11.contDiff
    have hcomp : R = e2 ∘ (fun qp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ![1 / 2 * (c10 qp) ^ 2 + (c10 qp) * (c20 qp) - 3 / 2, c11 qp]) := by
      ext qp i
      fin_cases i <;> rfl
    rw [hcomp]
    exact (e2.contDiff.comp hpi).contDiffAt
  have hjacX : ∀ x' : EuclideanSpace ℝ (Fin 2),
      jacX R x' p = !![x'.ofLp 0 + 1, 0; 0, 1] := by
    intro x'
    have h0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (R (y, p)).ofLp 0) =
        fun y ↦ 1 / 2 * (coord0 y) ^ 2 + (coord0 y) * 1 - 3 / 2 := by
      ext y; simp [R, p, coord0]
    have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (R (y, p)).ofLp 0)
        (((x'.ofLp 0 + 1) • coord0)) x' := by
      rw [h0]
      convert (((coord0.hasFDerivAt (x := x')).pow 2 |>.const_mul (1 / 2)).add
        ((coord0.hasFDerivAt (x := x')).mul_const 1)).sub_const (3 / 2 : ℝ) using 1
      ext v
      simp [coord0]
      ring
    have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (R (y, p)).ofLp 1) = coord1 := by
      ext y; simp [R, coord1]
    have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (R (y, p)).ofLp 1) coord1 x' := by
      rw [h1]; exact coord1.hasFDerivAt
    ext i j
    rw [jacX_apply]
    have hdiff_slice : DifferentiableAt ℝ (fun y ↦ R (y, p)) x' :=
      differentiableAt_coord_iff.mpr fun r ↦ by
        fin_cases r <;> [exact hd0.differentiableAt; exact hd1.differentiableAt]
    rw [← fderiv_coord_apply hdiff_slice i]
    fin_cases i <;> fin_cases j
    · change (fderiv ℝ (fun y ↦ (R (y, p)).ofLp 0) x') (EuclideanSpace.single 0 1) =
        !![x'.ofLp 0 + 1, 0; 0, 1] 0 0
      rw [hd0.fderiv]; simp [coord0, EuclideanSpace.single]
    · change (fderiv ℝ (fun y ↦ (R (y, p)).ofLp 0) x') (EuclideanSpace.single 1 1) =
        !![x'.ofLp 0 + 1, 0; 0, 1] 0 1
      rw [hd0.fderiv]; simp [coord0, EuclideanSpace.single]
    · change (fderiv ℝ (fun y ↦ (R (y, p)).ofLp 1) x') (EuclideanSpace.single 0 1) =
        !![x'.ofLp 0 + 1, 0; 0, 1] 1 0
      rw [hd1.fderiv]; simp [coord1, EuclideanSpace.single]
    · change (fderiv ℝ (fun y ↦ (R (y, p)).ofLp 1) x') (EuclideanSpace.single 1 1) =
        !![x'.ofLp 0 + 1, 0; 0, 1] 1 1
      rw [hd1.fderiv]; simp [coord1, EuclideanSpace.single]
  have hdet : (jacX R x p).det ≠ 0 := by
    rw [hjacX x]
    norm_num [Matrix.det_fin_two, x]
  have hjacP : ∀ x' : EuclideanSpace ℝ (Fin 2),
      jacP R x' p = !![x'.ofLp 0, 0; 0, 0] := by
    intro x'
    have h0 : (fun q : EuclideanSpace ℝ (Fin 2) ↦ (R (x', q)).ofLp 0) =
        fun q ↦ 1 / 2 * (x'.ofLp 0) ^ 2 + (x'.ofLp 0) * (coord0 q) - 3 / 2 := by
      ext q; simp [R, coord0]
    have hd0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (R (x', q)).ofLp 0)
        ((x'.ofLp 0) • coord0) p := by
      rw [h0]
      convert ((hasFDerivAt_const _ p).add
        ((coord0.hasFDerivAt (x := p)).const_mul (x'.ofLp 0))).sub_const (3 / 2 : ℝ) using 1
      ext v
      simp [coord0]
    have h1 : (fun q : EuclideanSpace ℝ (Fin 2) ↦ (R (x', q)).ofLp 1) =
        fun _ ↦ x'.ofLp 1 := by
      ext q; simp [R]
    have hd1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (R (x', q)).ofLp 1)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p := by
      rw [h1]; exact hasFDerivAt_const _ p
    ext i j
    rw [jacP_apply]
    have hdiff_slice : DifferentiableAt ℝ (fun q ↦ R (x', q)) p :=
      differentiableAt_coord_iff.mpr fun r ↦ by
        fin_cases r <;> [exact hd0.differentiableAt; exact hd1.differentiableAt]
    rw [← fderiv_coord_apply hdiff_slice i]
    fin_cases i <;> fin_cases j
    · change (fderiv ℝ (fun q ↦ (R (x', q)).ofLp 0) p) (EuclideanSpace.single 0 1) =
        !![x'.ofLp 0, 0; 0, 0] 0 0
      rw [hd0.fderiv]; simp [coord0, EuclideanSpace.single]
    · change (fderiv ℝ (fun q ↦ (R (x', q)).ofLp 0) p) (EuclideanSpace.single 1 1) =
        !![x'.ofLp 0, 0; 0, 0] 0 1
      rw [hd0.fderiv]; simp [coord0, EuclideanSpace.single]
    · change (fderiv ℝ (fun q ↦ (R (x', q)).ofLp 1) p) (EuclideanSpace.single 0 1) =
        !![x'.ofLp 0, 0; 0, 0] 1 0
      rw [hd1.fderiv]; simp [EuclideanSpace.single]
    · change (fderiv ℝ (fun q ↦ (R (x', q)).ofLp 1) p) (EuclideanSpace.single 1 1) =
        !![x'.ofLp 0, 0; 0, 0] 1 1
      rw [hd1.fderiv]; simp [EuclideanSpace.single]
  have hinv_mat : ∀ x' : EuclideanSpace ℝ (Fin 2), x'.ofLp 0 + 1 ≠ 0 →
      (jacX R x' p)⁻¹ = !![(x'.ofLp 0 + 1)⁻¹, 0; 0, 1] := by
    intro x' hne
    rw [hjacX x']
    have hmul : !![x'.ofLp 0 + 1, 0; 0, 1] * !![(x'.ofLp 0 + 1)⁻¹, 0; 0, 1] =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hne]
    exact Matrix.inv_eq_right_inv hmul
  have hev_ne : ∀ᶠ x' in 𝓝 x, x'.ofLp 0 + 1 ≠ 0 := by
    have hcont : ContinuousAt (fun x' : EuclideanSpace ℝ (Fin 2) ↦ coord0 x' + 1) x :=
      (coord0.continuous.add continuous_const).continuousAt
    exact hcont.eventually_ne (by norm_num [coord0, x])
  have hev_tan : (fun x' ↦ (symTangent R x' p pdot).ofLp 0) =ᶠ[𝓝 x]
      fun x' ↦ -1 + (x'.ofLp 0 + 1)⁻¹ := by
    filter_upwards [hev_ne] with x' hne
    rw [symTangent_def, hinv_mat x' hne, hjacP x']
    simp [Matrix.toLpLin_apply, pdot]
    field_simp [hne]
    ring
  have hev_adjAux : (fun x' ↦ (symAdjointAux R x' p xbar).ofLp 0) =ᶠ[𝓝 x]
      fun x' ↦ 2 * (x'.ofLp 0 + 1)⁻¹ := by
    filter_upwards [hev_ne] with x' hne
    rw [symAdjointAux_def, ← Matrix.transpose_nonsing_inv, hinv_mat x' hne]
    simp [Matrix.toLpLin_apply, xbar]
  have hev_adj : (fun x' ↦ (symAdjoint R x' p xbar).ofLp 0) =ᶠ[𝓝 x]
      fun x' ↦ 2 - 2 * (x'.ofLp 0 + 1)⁻¹ := by
    filter_upwards [hev_ne] with x' hne
    rw [symAdjoint_eq_neg_transpose_inv_mul, ← Matrix.transpose_nonsing_inv, hinv_mat x' hne,
      hjacP x']
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, xbar]
    field_simp [hne]
    ring
  have hderiv_inv : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 2) ↦ (x'.ofLp 0 + 1)⁻¹)
      ((-(1 / 4 : ℝ)) • coord0) x := by
    have hsum : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 2) ↦ coord0 x' + 1) coord0 x :=
      (coord0.hasFDerivAt (x := x)).add_const (1 : ℝ)
    have hinv : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 2) ↦ (x'.ofLp 0 + 1)⁻¹)
        ((-ContinuousLinearMap.mulLeftRight ℝ ℝ (coord0 x + 1)⁻¹ (coord0 x + 1)⁻¹) ∘L coord0) x :=
      (hasFDerivAt_inv' (𝕜 := ℝ) (x := coord0 x + 1) (by norm_num [coord0, x])).comp x hsum
    convert hinv using 1
    ext v
    simp only [smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mulLeftRight_apply, coord0,
      ContinuousLinearMap.proj_apply, smul_eq_mul, x]
    change -(1 / 4) * v.ofLp 0 = -((1 + 1)⁻¹ * v.ofLp 0 * (1 + 1)⁻¹)
    ring
  have htan_fderiv : HasFDerivAt (fun x' ↦ (symTangent R x' p pdot).ofLp 0)
      ((-(1 / 4 : ℝ)) • coord0) x := by
    refine (HasFDerivAt.congr_of_eventuallyEq ?_ hev_tan)
    convert (hasFDerivAt_const (-1 : ℝ) x).add hderiv_inv using 1
    ext v
    simp
  have hadjAux_fderiv : HasFDerivAt (fun x' ↦ (symAdjointAux R x' p xbar).ofLp 0)
      ((-(1 / 2 : ℝ)) • coord0) x := by
    refine (HasFDerivAt.congr_of_eventuallyEq ?_ hev_adjAux)
    convert hderiv_inv.const_mul (2 : ℝ) using 1
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hadj_fderiv : HasFDerivAt (fun x' ↦ (symAdjoint R x' p xbar).ofLp 0)
      ((1 / 2 : ℝ) • coord0) x := by
    refine (HasFDerivAt.congr_of_eventuallyEq ?_ hev_adj)
    convert (hasFDerivAt_const (2 : ℝ) x).sub (hderiv_inv.const_mul (2 : ℝ)) using 1
    ext v
    simp only [sub_apply, smul_apply, zero_apply, smul_eq_mul]
    ring
  have htan_diff : DifferentiableAt ℝ (fun x' ↦ symTangent R x' p pdot) x := by
    refine differentiableAt_coord_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact htan_fderiv.differentiableAt
    · have hev0 : (fun x' ↦ (symTangent R x' p pdot).ofLp 1) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hev_ne] with x' hne
        rw [symTangent_def, hinv_mat x' hne, hjacP x']
        simp [toEuclideanLin_apply_ofLp, Fin.sum_univ_two]
      exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev0
  have hadjAux_diff : DifferentiableAt ℝ (fun x' ↦ symAdjointAux R x' p xbar) x := by
    refine differentiableAt_coord_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact hadjAux_fderiv.differentiableAt
    · have hev0 : (fun x' ↦ (symAdjointAux R x' p xbar).ofLp 1) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hev_ne] with x' hne
        rw [symAdjointAux_def, ← Matrix.transpose_nonsing_inv, hinv_mat x' hne]
        simp [xbar]
      exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev0
  have hadj_diff1 : (fun x' ↦ (symAdjoint R x' p xbar).ofLp 1) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hev_ne] with x' hne
    rw [symAdjoint_eq_neg_transpose_inv_mul, ← Matrix.transpose_nonsing_inv, hinv_mat x' hne,
      hjacP x']
    simp [toEuclideanLin_apply_ofLp, Fin.sum_univ_two]
  have hadj_diff : DifferentiableAt ℝ (fun x' ↦ symAdjoint R x' p xbar) x := by
    refine differentiableAt_coord_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact hadj_fderiv.differentiableAt
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hadj_diff1
  have htan0 : (fderiv ℝ (fun x' ↦ symTangent R x' p pdot) x dx).ofLp 0 = -(1 / 4 : ℝ) := by
    rw [← fderiv_coord_apply htan_diff 0 dx, htan_fderiv.fderiv]
    simp [coord0, dx]
  have hadjAux0 : (fderiv ℝ (fun x' ↦ symAdjointAux R x' p xbar) x dx).ofLp 0 = -(1 / 2 : ℝ) := by
    rw [← fderiv_coord_apply hadjAux_diff 0 dx, hadjAux_fderiv.fderiv]
    simp [coord0, dx]
  have hadj_vec : fderiv ℝ (fun x' ↦ symAdjoint R x' p xbar) x dx = WithLp.toLp 2 ![1 / 2, 0] := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i
    · change (fderiv ℝ (fun x' ↦ symAdjoint R x' p xbar) x dx).ofLp 0 = 1 / 2
      rw [← fderiv_coord_apply hadj_diff 0 dx, hadj_fderiv.fderiv]
      simp [coord0, dx]
    · change (fderiv ℝ (fun x' ↦ symAdjoint R x' p xbar) x dx).ofLp 1 = 0
      rw [← fderiv_coord_apply hadj_diff 1 dx, hadj_diff1.fderiv_eq]
      simp
  have htan_err_eq :
      ((jacX R x p)⁻¹ * (deltaTanJacX R x p xdot + deltaTanJacP R x p pdot)).toEuclideanLin dx =
        -(fderiv ℝ (fun x' ↦ symTangent R x' p pdot) x dx) := by
    have hf := (hasFDerivAt_symTangent_state hR_cd hdet pdot).fderiv
    have hdx := congrArg (fun L ↦ L dx) hf
    simp only [neg_apply, Matrix.toEuclideanCLM_apply] at hdx
    rw [hdx, neg_neg]
  have htan_err0 :
      (((jacX R x p)⁻¹ * (deltaTanJacX R x p xdot + deltaTanJacP R x p pdot)).toEuclideanLin
        dx).ofLp 0 = (1 / 4 : ℝ) := by
    rw [htan_err_eq, PiLp.neg_apply, htan0]
    norm_num
  have htan_ne : fderiv ℝ (fun x' ↦ symTangent R x' p pdot) x dx ≠
      ((jacX R x p)⁻¹ * (deltaTanJacX R x p xdot + deltaTanJacP R x p pdot)).toEuclideanLin dx := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
    rw [htan0, htan_err0] at h0
    norm_num at h0
  have hadjAux_err_eq :
      (((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p z).toEuclideanLin dx =
        -(fderiv ℝ (fun x' ↦ symAdjointAux R x' p xbar) x dx) := by
    have hf := (hasFDerivAt_symAdjointAux_state hR_cd hdet xbar).fderiv
    have hdx := congrArg (fun L ↦ L dx) hf
    simp only [neg_apply, Matrix.toEuclideanCLM_apply] at hdx
    rw [hdx, neg_neg]
  have hadjAux_err0 :
      ((((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p z).toEuclideanLin dx).ofLp 0 = (1 / 2 : ℝ) := by
    rw [hadjAux_err_eq, PiLp.neg_apply, hadjAux0]
    norm_num
  have hadjAux_ne : fderiv ℝ (fun x' ↦ symAdjointAux R x' p xbar) x dx ≠
      (((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p z).toEuclideanLin dx := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
    rw [hadjAux0, hadjAux_err0] at h0
    norm_num at h0
  have hadj_tail_vec :
      ((jacP R x p)ᵀ * ((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p z).toEuclideanLin dx =
        WithLp.toLp 2 ![1 / 2, 0] := by
    rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, hadjAux_err_eq, hjacP x]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> dsimp only
    · simp [-symAdjointAux_apply, toEuclideanLin_apply_ofLp, Fin.sum_univ_two, x, hadjAux0]
    · simp [toEuclideanLin_apply_ofLp, Fin.sum_univ_two]
  have hadj_err_vec :
      (deltaAdjJacP R x p z +
        (jacP R x p)ᵀ * ((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p z).toEuclideanLin dx =
        WithLp.toLp 2 ![3 / 2, 0] := by
    have hf := (hasFDerivAt_symAdjoint_state hR_cd hdet xbar).fderiv
    have hdx := congrArg (fun L ↦ L dx) hf
    change fderiv ℝ (fun x' ↦ symAdjoint R x' p xbar) x dx =
      (deltaAdjJacP R x p z -
        (jacP R x p)ᵀ * ((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p z).toEuclideanLin dx at hdx
    rw [toEuclideanLin_sub_apply, hadj_vec, hadj_tail_vec] at hdx
    have hdeltaP : (deltaAdjJacP R x p z).toEuclideanLin dx = WithLp.toLp 2 ![1, 0] := by
      have hsum := congrArg (· + WithLp.toLp 2 ![1 / 2, 0]) hdx.symm
      simpa [sub_add_cancel] using hsum.trans (by
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num)
    rw [toEuclideanLin_add_apply, hdeltaP, hadj_tail_vec]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> norm_num
  have hadj0 : (fderiv ℝ (fun x' ↦ symAdjoint R x' p xbar) x dx).ofLp 0 = (1 / 2 : ℝ) := by
    rw [hadj_vec]; rfl
  have hadj_err0 :
      ((deltaAdjJacP R x p z +
        (jacP R x p)ᵀ * ((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p z).toEuclideanLin dx).ofLp 0 =
        (3 / 2 : ℝ) := by
    rw [hadj_err_vec]; rfl
  have hadj_ne : fderiv ℝ (fun x' ↦ symAdjoint R x' p xbar) x dx ≠
      (deltaAdjJacP R x p z +
        (jacP R x p)ᵀ * ((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p z).toEuclideanLin dx := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
    rw [hadj0, hadj_err0] at h0
    norm_num at h0
  have hadj_norm_ne : ‖fderiv ℝ (fun x' ↦ symAdjoint R x' p xbar) x dx‖ ≠
      ‖(deltaAdjJacP R x p z +
        (jacP R x p)ᵀ * ((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p z).toEuclideanLin dx‖ := by
    rw [hadj_vec, hadj_err_vec, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs, ne_eq, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    rw [Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨hroot, hdet, ⟨htan0, htan_err0, htan_ne⟩, ⟨hadjAux0, hadjAux_err0, hadjAux_ne⟩,
    ⟨hadj0, hadj_err0, hadj_ne, hadj_norm_ne⟩⟩

end Papers.arxiv_2106_08714
