module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Blanes, F. Casas, A. Escorihuela-Tomàs,
   "Applying splitting methods with complex coefficients to the numerical integration of unitary
   problems", arXiv:2104.02412 (v2), https://arxiv.org/abs/2104.02412. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Time-Dependent Schrödinger Equation, Split-Step Fourier Method, and RKN Identity

This module formalizes Section 3 of Blanes–Casas–Escorihuela-Tomàs (`Schro-RC-R1tex.tex:525-619`)
under standard Lean axioms:
1. The canonical position, momentum, kinetic, and potential operators in 1D and in arbitrary
   dimension `d`, the canonical commutation relations (`[X, P] ψ = i ψ`), and the
   Runge–Kutta–Nyström (RKN) commutator vanishing identity `[V, [V, [V, T]]] ψ = 0`.
2. Spatial discretization on a uniform grid, diagonal potential and conjugated kinetic matrix
   exponentials (split-step Fourier method), unitarity and `ℓ²`-norm preservation of the Hermitian
   Strang splitting step, the exact matrix Schrödinger ODE `i dU/dt = H U`, and the global error
   bound `‖S^n - E^n‖ ≤ n C Δt^3` via unitarity and telescoping.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_02412

open Matrix

/-! ### 1. Canonical Operators, CCR, and RKN Property in 1D and `d` Dimensions -/

/-- One-dimensional position operator `(X ψ)(x) = x ψ(x)`. -/
@[expose, nolint defsWithUnderscore]
def posOp1D (ψ : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) * ψ x

@[simp]
theorem posOp1D_apply (ψ : ℝ → ℂ) (x : ℝ) : posOp1D ψ x = (x : ℂ) * ψ x := rfl

/-- One-dimensional momentum operator `(P ψ)(x) = -i ψ'(x)`. -/
@[expose, nolint defsWithUnderscore]
def momOp1D (ψ : ℝ → ℂ) (x : ℝ) : ℂ := -Complex.I * deriv ψ x

@[simp]
theorem momOp1D_apply (ψ : ℝ → ℂ) (x : ℝ) : momOp1D ψ x = -Complex.I * deriv ψ x := rfl

/-- One-dimensional kinetic energy operator `(T ψ)(x) = -(1 / (2μ)) ψ''(x)`. -/
@[expose, nolint defsWithUnderscore]
def kineticOp1D (μ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(1 / (2 * (μ : ℂ))) * deriv (deriv ψ) x

@[simp]
theorem kineticOp1D_apply (μ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    kineticOp1D μ ψ x = -(1 / (2 * (μ : ℂ))) * deriv (deriv ψ) x := rfl

/-- One-dimensional potential multiplication operator `(V ψ)(x) = V(x) ψ(x)`. -/
@[expose, nolint defsWithUnderscore]
def potOp1D (V : ℝ → ℂ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ := V x * ψ x

@[simp]
theorem potOp1D_apply (V ψ : ℝ → ℂ) (x : ℝ) : potOp1D V ψ x = V x * ψ x := rfl

/-- Commutator `[A, B] ψ = A (B ψ) - B (A ψ)` of linear operators on wavefunctions. -/
@[expose, nolint defsWithUnderscore]
def comm {α : Type*} (A B : (α → ℂ) → (α → ℂ)) (ψ : α → ℂ) : α → ℂ :=
  A (B ψ) - B (A ψ)

@[simp]
theorem comm_apply {α : Type*} (A B : (α → ℂ) → (α → ℂ)) (ψ : α → ℂ) (x : α) :
    comm A B ψ x = A (B ψ) x - B (A ψ) x := rfl

/-- In 1D, the kinetic operator equals `P² / (2μ)`. -/
theorem kineticOp1D_eq_momOp1D_sq (μ : ℝ) (ψ : ℝ → ℂ) :
    kineticOp1D μ ψ = (1 / (2 * (μ : ℂ))) • momOp1D (momOp1D ψ) := by
  ext x
  simp only [kineticOp1D_apply, Pi.smul_apply, smul_eq_mul, momOp1D_apply]
  have h : deriv (fun y : ℝ ↦ -Complex.I * deriv ψ y) x = -Complex.I * deriv (deriv ψ) x :=
    deriv_const_mul_field (-Complex.I)
  change -(1 / (2 * (μ : ℂ))) * deriv (deriv ψ) x =
    (1 / (2 * (μ : ℂ))) * (-Complex.I * deriv (fun y : ℝ ↦ -Complex.I * deriv ψ y) x)
  rw [h]
  have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
    calc
      (-Complex.I) * (-Complex.I) = Complex.I * Complex.I := by ring
      _ = -1 := Complex.I_mul_I
  calc
    -(1 / (2 * (μ : ℂ))) * deriv (deriv ψ) x
      = (1 / (2 * (μ : ℂ))) * ((-1 : ℂ) * deriv (deriv ψ) x) := by ring
    _ = (1 / (2 * (μ : ℂ))) * (((-Complex.I) * (-Complex.I)) * deriv (deriv ψ) x) := by rw [hI]
    _ = (1 / (2 * (μ : ℂ))) * (-Complex.I * (-Complex.I * deriv (deriv ψ) x)) := by ring

/-- Canonical commutation relation in 1D: `[X, P] ψ(x) = i ψ(x)`. -/
theorem posOp1D_momOp1D_commutator (ψ : ℝ → ℂ) (x : ℝ) (hψ : DifferentiableAt ℝ ψ x) :
    posOp1D (momOp1D ψ) x - momOp1D (posOp1D ψ) x = Complex.I * ψ x := by
  have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hmul : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * ψ y) (1 * ψ x + (x : ℂ) * deriv ψ x) x :=
    hx.mul hψ.hasDerivAt
  have hderiv : deriv (posOp1D ψ) x = ψ x + (x : ℂ) * deriv ψ x := by
    change deriv (fun y : ℝ ↦ (y : ℂ) * ψ y) x = ψ x + (x : ℂ) * deriv ψ x
    simpa only [one_mul] using hmul.deriv
  simp only [posOp1D_apply, momOp1D_apply, hderiv]
  calc
    (x : ℂ) * (-Complex.I * deriv ψ x) - -Complex.I * (ψ x + (x : ℂ) * deriv ψ x)
      = Complex.I * ψ x := by ring

private lemma deriv_mul_1D {f g : ℝ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (fun y ↦ f y * g y) x = deriv f x * g x + f x * deriv g x :=
  (hf.hasDerivAt.mul hg.hasDerivAt).deriv

private lemma deriv_deriv_mul_1D {V ψ : ℝ → ℂ}
    (hV : ContDiff ℝ 2 V) (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    deriv (deriv (fun y ↦ V y * ψ y)) x =
      deriv (deriv V) x * ψ x + 2 * deriv V x * deriv ψ x + V x * deriv (deriv ψ) x := by
  have hV1 : Differentiable ℝ V := hV.differentiable (by decide)
  have hψ1 : Differentiable ℝ ψ := hψ.differentiable (by decide)
  have hV2 : Differentiable ℝ (deriv V) := hV.differentiable_deriv_two
  have hψ2 : Differentiable ℝ (deriv ψ) := hψ.differentiable_deriv_two
  have h1 : deriv (fun y ↦ V y * ψ y) = fun y ↦ deriv V y * ψ y + V y * deriv ψ y := by
    ext y
    exact deriv_mul_1D (hV1 y) (hψ1 y)
  rw [h1]
  have ha : DifferentiableAt ℝ (fun y ↦ deriv V y * ψ y) x := (hV2 x).mul (hψ1 x)
  have hb : DifferentiableAt ℝ (fun y ↦ V y * deriv ψ y) x := (hV1 x).mul (hψ2 x)
  have hadd : deriv (fun y ↦ deriv V y * ψ y + V y * deriv ψ y) x =
      deriv (fun y ↦ deriv V y * ψ y) x + deriv (fun y ↦ V y * deriv ψ y) x :=
    deriv_add ha hb
  rw [hadd, deriv_mul_1D (hV2 x) (hψ1 x), deriv_mul_1D (hV1 x) (hψ2 x)]
  ring

private lemma comm_potOp1D_kineticOp1D (μ : ℝ) {V ψ : ℝ → ℂ}
    (hV : ContDiff ℝ 2 V) (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    comm (potOp1D V) (kineticOp1D μ) ψ x =
      (1 / (2 * (μ : ℂ))) * (deriv (deriv V) x * ψ x + 2 * deriv V x * deriv ψ x) := by
  simp only [comm_apply, potOp1D_apply, kineticOp1D_apply]
  have hdd := deriv_deriv_mul_1D hV hψ x
  change V x * (-(1 / (2 * (μ : ℂ))) * deriv (deriv ψ) x) -
      -(1 / (2 * (μ : ℂ))) * deriv (deriv (fun y ↦ V y * ψ y)) x =
    (1 / (2 * (μ : ℂ))) * (deriv (deriv V) x * ψ x + 2 * deriv V x * deriv ψ x)
  rw [hdd]
  ring

private lemma comm_potOp1D_twice_kineticOp1D (μ : ℝ) {V ψ : ℝ → ℂ}
    (hV : ContDiff ℝ 2 V) (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    comm (potOp1D V) (comm (potOp1D V) (kineticOp1D μ)) ψ x =
      -(1 / (μ : ℂ)) * (deriv V x ^ 2) * ψ x := by
  have hVψ : ContDiff ℝ 2 (potOp1D V ψ) := hV.mul hψ
  have h1 := comm_potOp1D_kineticOp1D μ hV hψ x
  have h2 := comm_potOp1D_kineticOp1D μ hV hVψ x
  have hV1 : DifferentiableAt ℝ V x := hV.differentiable (by decide) x
  have hψ1 : DifferentiableAt ℝ ψ x := hψ.differentiable (by decide) x
  have hd : deriv (potOp1D V ψ) x = deriv V x * ψ x + V x * deriv ψ x :=
    deriv_mul_1D hV1 hψ1
  simp only [comm_apply, potOp1D_apply] at h1 h2 ⊢
  rw [h1, h2, hd]
  ring

/-- 1D RKN identity (`Schro-RC-R1tex.tex:615`, Eq. `(3.7)`): `[V, [V, [V, T]]] ψ = 0`. -/
theorem rkn_commutator_zero_1D (μ : ℝ) {V ψ : ℝ → ℂ}
    (hV : ContDiff ℝ 2 V) (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    comm (potOp1D V) (comm (potOp1D V) (comm (potOp1D V) (kineticOp1D μ))) ψ x = 0 := by
  have hVψ : ContDiff ℝ 2 (potOp1D V ψ) := hV.mul hψ
  have h1 := comm_potOp1D_twice_kineticOp1D μ hV hψ x
  have h2 := comm_potOp1D_twice_kineticOp1D μ hV hVψ x
  simp only [comm_apply, potOp1D_apply] at h1 h2 ⊢
  rw [h1, h2]
  ring

/-- `d`-dimensional position operator `(X_j ψ)(x) = x_j ψ(x)`. -/
@[expose, nolint defsWithUnderscore]
def posOp {d : ℕ} (j : Fin d) (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  (x j : ℂ) * ψ x

@[simp]
theorem posOp_apply {d : ℕ} (j : Fin d) (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    posOp j ψ x = (x j : ℂ) * ψ x := rfl

/-- `d`-dimensional momentum operator `(P_j ψ)(x) = -i ∂_j ψ(x)`. -/
@[expose, nolint defsWithUnderscore]
def momOp {d : ℕ} (j : Fin d) (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  -Complex.I * fderiv ℝ ψ x (Pi.single j 1)

@[simp]
theorem momOp_apply {d : ℕ} (j : Fin d) (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    momOp j ψ x = -Complex.I * fderiv ℝ ψ x (Pi.single j 1) := rfl

/-- `d`-dimensional kinetic energy operator `(T ψ)(x) = -(1 / (2μ)) ∑_j ∂_j² ψ(x)`. -/
@[expose, nolint defsWithUnderscore]
def kineticOp {d : ℕ} (μ : ℝ) (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  -(1 / (2 * (μ : ℂ))) *
    ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single j 1)

@[simp]
theorem kineticOp_apply {d : ℕ} (μ : ℝ) (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    kineticOp μ ψ x = -(1 / (2 * (μ : ℂ))) *
      ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single j 1) := rfl

/-- `d`-dimensional potential multiplication operator `(V ψ)(x) = V(x) ψ(x)`. -/
@[expose, nolint defsWithUnderscore]
def potOp {d : ℕ} (V : (Fin d → ℝ) → ℂ) (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  V x * ψ x

@[simp]
theorem potOp_apply {d : ℕ} (V ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    potOp V ψ x = V x * ψ x := rfl

/-- In `d` dimensions, the kinetic operator equals `(1 / (2μ)) ∑_j P_j²`. -/
theorem kineticOp_eq_sum_momOp_sq {d : ℕ} (μ : ℝ) (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    kineticOp μ ψ x = (1 / (2 * (μ : ℂ))) * ∑ j : Fin d, momOp j (momOp j ψ) x := by
  simp only [kineticOp_apply, momOp_apply]
  have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
    calc
      (-Complex.I) * (-Complex.I) = Complex.I * Complex.I := by ring
      _ = -1 := Complex.I_mul_I
  have hterm : ∀ j : Fin d,
      -Complex.I * fderiv ℝ (fun y ↦ -Complex.I * fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single j 1) =
        -(fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single j 1)) := by
    intro j
    have hs : fderiv ℝ ((-Complex.I) • fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x =
        (-Complex.I) • fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x :=
      congrFun (fderiv_const_smul_field (-Complex.I)) x
    have hmul : (fun y ↦ -Complex.I * fderiv ℝ ψ y (Pi.single j 1)) =
        (-Complex.I) • fun y ↦ fderiv ℝ ψ y (Pi.single j 1) := rfl
    rw [hmul, hs]
    change -Complex.I * ((-Complex.I) • fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x)
        (Pi.single j 1) =
      -(fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single j 1))
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hI, neg_one_mul]
  have hm : (fun j : Fin d ↦
      -Complex.I * fderiv ℝ (momOp j ψ) x (Pi.single j 1)) =
      fun j : Fin d ↦ -(fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single j 1)) := by
    funext j
    exact hterm j
  rw [hm, Finset.sum_neg_distrib]
  ring

/-- Canonical commutation relation in `d` dimensions: `[X_j, P_k] ψ(x) = i δ_{jk} ψ(x)`. -/
theorem posOp_momOp_commutator {d : ℕ} (j k : Fin d) (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ)
    (hψ : DifferentiableAt ℝ ψ x) :
    posOp j (momOp k ψ) x - momOp k (posOp j ψ) x =
      Complex.I * (if j = k then (1 : ℂ) else 0) * ψ x := by
  let L : (Fin d → ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j)
  have hL : HasFDerivAt (fun y : Fin d → ℝ ↦ (y j : ℂ)) L x := L.hasFDerivAt
  have hmul : HasFDerivAt (fun y : Fin d → ℝ ↦ (y j : ℂ) * ψ y)
      ((x j : ℂ) • fderiv ℝ ψ x + ψ x • L) x := hL.mul hψ.hasFDerivAt
  have hfderiv : fderiv ℝ (posOp j ψ) x = (x j : ℂ) • fderiv ℝ ψ x + ψ x • L := by
    change fderiv ℝ (fun y : Fin d → ℝ ↦ (y j : ℂ) * ψ y) x = (x j : ℂ) • fderiv ℝ ψ x + ψ x • L
    exact hmul.fderiv
  have hLval : L (Pi.single k 1) = if j = k then (1 : ℂ) else 0 := by
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Complex.ofRealCLM_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  simp only [posOp_apply, momOp_apply, hfderiv, FunLike.coe_add,
    FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hLval]
  ring

private lemma dirDeriv_differentiable {d : ℕ} {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ 2 f)
    (j : Fin d) : Differentiable ℝ (fun y ↦ fderiv ℝ f y (Pi.single j 1)) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by decide)
  have h2 : Differentiable ℝ (fderiv ℝ f) := h1.differentiable (by decide)
  exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1)).differentiable.comp h2

private lemma dirDeriv_mul {d : ℕ} {f g : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ} (j : Fin d)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y ↦ f y * g y) x (Pi.single j 1) =
      fderiv ℝ f x (Pi.single j 1) * g x + f x * fderiv ℝ g x (Pi.single j 1) := by
  have hmul := hf.hasFDerivAt.mul hg.hasFDerivAt
  change fderiv ℝ (f * g) x (Pi.single j 1) = _
  rw [hmul.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

private lemma dirDeriv_second_mul {d : ℕ} {V ψ : (Fin d → ℝ) → ℂ}
    (hV : ContDiff ℝ 2 V) (hψ : ContDiff ℝ 2 ψ) (j : Fin d) (x : Fin d → ℝ) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ V z * ψ z) y (Pi.single j 1)) x (Pi.single j 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1)) x (Pi.single j 1) * ψ x +
        2 * fderiv ℝ V x (Pi.single j 1) * fderiv ℝ ψ x (Pi.single j 1) +
        V x * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single j 1) := by
  have hV1 : Differentiable ℝ V := hV.differentiable (by decide)
  have hψ1 : Differentiable ℝ ψ := hψ.differentiable (by decide)
  have hV2 : Differentiable ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1)) :=
    dirDeriv_differentiable hV j
  have hψ2 : Differentiable ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) :=
    dirDeriv_differentiable hψ j
  have h1 : (fun y ↦ fderiv ℝ (fun z ↦ V z * ψ z) y (Pi.single j 1)) =
      fun y ↦ fderiv ℝ V y (Pi.single j 1) * ψ y + V y * fderiv ℝ ψ y (Pi.single j 1) := by
    ext y
    exact dirDeriv_mul j (hV1 y) (hψ1 y)
  rw [h1]
  have ha : DifferentiableAt ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1) * ψ y) x :=
    (hV2 x).mul (hψ1 x)
  have hb : DifferentiableAt ℝ (fun y ↦ V y * fderiv ℝ ψ y (Pi.single j 1)) x :=
    (hV1 x).mul (hψ2 x)
  have hadd :
      fderiv ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1) * ψ y + V y * fderiv ℝ ψ y (Pi.single j 1))
          x =
        fderiv ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1) * ψ y) x +
          fderiv ℝ (fun y ↦ V y * fderiv ℝ ψ y (Pi.single j 1)) x :=
    (ha.hasFDerivAt.add hb.hasFDerivAt).fderiv
  rw [hadd, FunLike.coe_add, Pi.add_apply, dirDeriv_mul j (hV2 x) (hψ1 x),
    dirDeriv_mul j (hV1 x) (hψ2 x)]
  ring

private lemma comm_potOp_kineticOp {d : ℕ} (μ : ℝ) {V ψ : (Fin d → ℝ) → ℂ}
    (hV : ContDiff ℝ 2 V) (hψ : ContDiff ℝ 2 ψ) (x : Fin d → ℝ) :
    comm (potOp V) (kineticOp μ) ψ x =
      (1 / (2 * (μ : ℂ))) * ∑ j : Fin d,
        (fderiv ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1)) x (Pi.single j 1) * ψ x +
          2 * fderiv ℝ V x (Pi.single j 1) * fderiv ℝ ψ x (Pi.single j 1)) := by
  simp only [comm_apply, potOp_apply, kineticOp_apply]
  have hsum :
      ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ V z * ψ z) y (Pi.single j 1)) x
          (Pi.single j 1) =
        ∑ j : Fin d,
          (fderiv ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1)) x (Pi.single j 1) * ψ x +
            2 * fderiv ℝ V x (Pi.single j 1) * fderiv ℝ ψ x (Pi.single j 1) +
            V x * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single j 1)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact dirDeriv_second_mul hV hψ j x
  change V x * (-(1 / (2 * (μ : ℂ))) *
      ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single j 1)) -
      -(1 / (2 * (μ : ℂ))) * ∑ j : Fin d,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ V z * ψ z) y (Pi.single j 1)) x (Pi.single j 1) =
    (1 / (2 * (μ : ℂ))) * ∑ j : Fin d,
      (fderiv ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1)) x (Pi.single j 1) * ψ x +
        2 * fderiv ℝ V x (Pi.single j 1) * fderiv ℝ ψ x (Pi.single j 1))
  rw [hsum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma comm_potOp_twice_kineticOp {d : ℕ} (μ : ℝ) {V ψ : (Fin d → ℝ) → ℂ}
    (hV : ContDiff ℝ 2 V) (hψ : ContDiff ℝ 2 ψ) (x : Fin d → ℝ) :
    comm (potOp V) (comm (potOp V) (kineticOp μ)) ψ x =
      -(1 / (μ : ℂ)) * (∑ j : Fin d, fderiv ℝ V x (Pi.single j 1) ^ 2) * ψ x := by
  have hVψ : ContDiff ℝ 2 (potOp V ψ) := hV.mul hψ
  have h1 := comm_potOp_kineticOp μ hV hψ x
  have h2 := comm_potOp_kineticOp μ hV hVψ x
  have hV1 : DifferentiableAt ℝ V x := hV.differentiable (by decide) x
  have hψ1 : DifferentiableAt ℝ ψ x := hψ.differentiable (by decide) x
  have hsum :
      ∑ j : Fin d,
        (fderiv ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1)) x (Pi.single j 1) * (V x * ψ x) +
          2 * fderiv ℝ V x (Pi.single j 1) * fderiv ℝ (potOp V ψ) x (Pi.single j 1)) =
      ∑ j : Fin d,
        (V x * (fderiv ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1)) x (Pi.single j 1) * ψ x +
          2 * fderiv ℝ V x (Pi.single j 1) * fderiv ℝ ψ x (Pi.single j 1)) +
          2 * fderiv ℝ V x (Pi.single j 1) ^ 2 * ψ x) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd : fderiv ℝ (potOp V ψ) x (Pi.single j 1) =
        fderiv ℝ V x (Pi.single j 1) * ψ x + V x * fderiv ℝ ψ x (Pi.single j 1) :=
      dirDeriv_mul j hV1 hψ1
    rw [hd]
    ring
  simp only [comm_apply, potOp_apply] at h1 h2 ⊢
  rw [h1, h2]
  rw [hsum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- `d`-dimensional RKN identity (`Schro-RC-R1tex.tex:615`, Eq. `(3.7)`):
`[V, [V, [V, T]]] ψ = 0`. -/
theorem rkn_commutator_zero {d : ℕ} (μ : ℝ) {V ψ : (Fin d → ℝ) → ℂ}
    (hV : ContDiff ℝ 2 V) (hψ : ContDiff ℝ 2 ψ) (x : Fin d → ℝ) :
    comm (potOp V) (comm (potOp V) (comm (potOp V) (kineticOp μ))) ψ x = 0 := by
  have hVψ : ContDiff ℝ 2 (potOp V ψ) := hV.mul hψ
  have h1 := comm_potOp_twice_kineticOp μ hV hψ x
  have h2 := comm_potOp_twice_kineticOp μ hV hVψ x
  simp only [comm_apply, potOp_apply] at h1 h2 ⊢
  rw [h1, h2]
  ring

/-! ### 2. Spatial Discretization, Split-Step Fourier Method, Unitarity, and Error Bound -/

/-- Uniform spatial grid point `x_n = x_0 + n (x_N - x_0) / N`. -/
@[expose, nolint defsWithUnderscore]
def gridPoint (x₀ xN : ℝ) (N : ℕ) (n : ℕ) : ℝ :=
  x₀ + (n : ℝ) * ((xN - x₀) / (N : ℝ))

@[simp]
theorem gridPoint_apply (x₀ xN : ℝ) (N n : ℕ) :
    gridPoint x₀ xN N n = x₀ + (n : ℝ) * ((xN - x₀) / (N : ℝ)) := rfl

/-- Diagonal potential matrix associated to discrete real potential values `v`. -/
@[expose, nolint defsWithUnderscore]
def potentialDiag {N : ℕ} (v : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun i ↦ (v i : ℂ))

@[simp]
theorem potentialDiag_apply {N : ℕ} (v : Fin N → ℝ) (i j : Fin N) :
    potentialDiag v i j = if i = j then (v i : ℂ) else 0 := by
  simp [potentialDiag, Matrix.diagonal_apply]

/-- The real-valued diagonal potential matrix is Hermitian. -/
theorem potentialDiag_isHermitian {N : ℕ} (v : Fin N → ℝ) : (potentialDiag v).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, potentialDiag_apply]
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := fun hji' ↦ h hji'.symm
    simp [h, hji]

/-- Exponential of a scaled diagonal matrix acting on a vector (`Schro-RC-R1tex.tex:585,587`). -/
theorem exp_diagonal_mulVec {N : ℕ} (τ : ℂ) (d w : Fin N → ℂ) (i : Fin N) :
    (NormedSpace.exp (τ • Matrix.diagonal d) *ᵥ w) i = Complex.exp (τ * d i) * w i := by
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Matrix.mulVec_diagonal]
  simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- Exponential of the diagonal potential matrix acting on a vector (`Schro-RC-R1tex.tex:585`). -/
theorem exp_potentialDiag_mulVec {N : ℕ} (τ : ℂ) (v : Fin N → ℝ) (u : Fin N → ℂ) (i : Fin N) :
    (NormedSpace.exp (τ • potentialDiag v) *ᵥ u) i = Complex.exp (τ * (v i : ℂ)) * u i :=
  exp_diagonal_mulVec τ (fun j ↦ (v j : ℂ)) u i

/-- Spectral conjugation of the matrix exponential (`Schro-RC-R1tex.tex:587`). -/
theorem exp_spectral_conj {N : ℕ} (τ : ℂ) {F T D : Matrix (Fin N) (Fin N) ℂ}
    (hF : IsUnit F) (hT : T = F⁻¹ * D * F) :
    NormedSpace.exp (τ • T) = F⁻¹ * NormedSpace.exp (τ • D) * F := by
  rw [hT, ← smul_mul_assoc, ← mul_smul_comm]
  exact Matrix.exp_conj' F (τ • D) hF

/-- For any Hermitian matrix `H` and `t : ℝ`, `exp (-i t H)` is unitary. -/
theorem exp_negI_hermitian_mem_unitary {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  set A : Matrix (Fin N) (Fin N) ℂ := (-Complex.I * (t : ℂ)) • H
  have hstar : star (-Complex.I * (t : ℂ)) = -(-Complex.I * (t : ℂ)) := by
    simp [star_mul]
    ring
  have hA : Aᴴ = -A := by
    dsimp [A]
    rw [Matrix.conjTranspose_smul, hH.eq, hstar, neg_smul]
  have hstar_exp : star (NormedSpace.exp A) = NormedSpace.exp (-A) := by
    change (NormedSpace.exp A)ᴴ = NormedSpace.exp (-A)
    rw [← Matrix.exp_conjTranspose, hA]
  rw [hstar_exp, ← Matrix.exp_add_of_commute A (-A) (Commute.neg_right rfl), add_neg_cancel,
    NormedSpace.exp_zero]

/-- One step of the 2nd-order Strang splitting for Hermitian `T` and `V`. -/
@[expose, nolint defsWithUnderscore]
def strangStep {N : ℕ} (T V : Matrix (Fin N) (Fin N) ℂ) (dt : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp ((-Complex.I * ((dt / 2 : ℝ) : ℂ)) • V) *
    NormedSpace.exp ((-Complex.I * (dt : ℂ)) • T) *
    NormedSpace.exp ((-Complex.I * ((dt / 2 : ℝ) : ℂ)) • V)

@[simp]
theorem strangStep_apply {N : ℕ} (T V : Matrix (Fin N) (Fin N) ℂ) (dt : ℝ) :
    strangStep T V dt =
      NormedSpace.exp ((-Complex.I * ((dt / 2 : ℝ) : ℂ)) • V) *
        NormedSpace.exp ((-Complex.I * (dt : ℂ)) • T) *
        NormedSpace.exp ((-Complex.I * ((dt / 2 : ℝ) : ℂ)) • V) := rfl

/-- The Strang splitting step is unitary for Hermitian `T` and `V`. -/
theorem strang_hermitian_mem_unitary {N : ℕ} {T V : Matrix (Fin N) (Fin N) ℂ}
    (hT : T.IsHermitian) (hV : V.IsHermitian) (dt : ℝ) :
    NormedSpace.exp ((-Complex.I * ((dt / 2 : ℝ) : ℂ)) • V) *
      NormedSpace.exp ((-Complex.I * (dt : ℂ)) • T) *
      NormedSpace.exp ((-Complex.I * ((dt / 2 : ℝ) : ℂ)) • V) ∈
        Matrix.unitaryGroup (Fin N) ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (exp_negI_hermitian_mem_unitary hV (dt / 2))
      (exp_negI_hermitian_mem_unitary hT dt))
    (exp_negI_hermitian_mem_unitary hV (dt / 2))

/-- Any matrix in `Matrix.unitaryGroup (Fin N) ℂ` preserves the Euclidean `ℓ²` norm. -/
theorem unitary_mulVec_norm_eq {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (u : EuclideanSpace ℂ (Fin N)) :
    ‖WithLp.toLp 2 (U *ᵥ u)‖ = ‖u‖ := by
  have hsq : ‖WithLp.toLp 2 (U *ᵥ u)‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hdot : (∑ i : Fin N, ‖(U *ᵥ u) i‖ ^ 2 : ℝ) =
        RCLike.re (star (U *ᵥ u) ⬝ᵥ (U *ᵥ u)) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, RCLike.re_to_complex, Complex.re_sum,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hdot_u : (∑ i : Fin N, ‖u i‖ ^ 2 : ℝ) = RCLike.re (star (⇑u) ⬝ᵥ (⇑u)) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, RCLike.re_to_complex, Complex.re_sum,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hvec : star (U *ᵥ (⇑u)) ⬝ᵥ (U *ᵥ (⇑u)) = star (⇑u) ⬝ᵥ (⇑u) := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU',
        Matrix.vecMul_one]
    change ∑ i : Fin N, ‖(U *ᵥ u) i‖ ^ 2 = ∑ i : Fin N, ‖u i‖ ^ 2
    rw [hdot, hvec, hdot_u]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The Hermitian Strang step preserves the Euclidean `ℓ²` norm (`Schro-RC-R1tex.tex:598`). -/
theorem strang_hermitian_norm_preserving {N : ℕ} {T V : Matrix (Fin N) (Fin N) ℂ}
    (hT : T.IsHermitian) (hV : V.IsHermitian) (dt : ℝ) (u : EuclideanSpace ℂ (Fin N)) :
    ‖WithLp.toLp 2 ((NormedSpace.exp ((-Complex.I * ((dt / 2 : ℝ) : ℂ)) • V) *
      NormedSpace.exp ((-Complex.I * (dt : ℂ)) • T) *
      NormedSpace.exp ((-Complex.I * ((dt / 2 : ℝ) : ℂ)) • V)) *ᵥ u)‖ = ‖u‖ :=
  unitary_mulVec_norm_eq (strang_hermitian_mem_unitary hT hV dt) u

section L2OperatorNorm

open scoped Topology Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Exact matrix ODE satisfied by the unitary propagator (`Schro-RC-R1tex.tex:558`):
`d/dt exp(-i t H) = (-i H) exp(-i t H)`. -/
theorem schrodinger_ode_exact {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-Complex.I * (s : ℂ)) • H))
      ((-Complex.I • H) * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-Complex.I • H)))
      ((-Complex.I • H) * NormedSpace.exp (t • (-Complex.I • H))) t :=
    hasDerivAt_exp_smul_const' (-Complex.I • H) t
  have hsmul : ∀ s : ℝ, s • (-Complex.I • H) = (-Complex.I * (s : ℂ)) • H := by
    intro s
    ext i j
    simp
    ring
  have hfun : (fun s : ℝ ↦ NormedSpace.exp (s • (-Complex.I • H))) =
      fun s : ℝ ↦ NormedSpace.exp ((-Complex.I * (s : ℂ)) • H) := by
    funext s
    rw [hsmul s]
  rw [hfun] at hd
  simpa only [hsmul t] using hd

/-- Every unitary matrix has Euclidean `ℓ²` operator norm at most `1`. -/
theorem unitary_l2_opNorm_le_one {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) : ‖U‖ ≤ 1 := by
  have hmul : ‖U‖ * ‖U‖ = ‖Uᴴ * U‖ := (Matrix.l2_opNorm_conjTranspose_mul_self U).symm
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hone : ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  rw [hU'] at hmul
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := hmul.le.trans hone
  nlinarith [norm_nonneg U]

/-- Unitary stability and telescoping lemma: for any unitary one-step operators `S` and `E`,
if `‖S - E‖ ≤ C dt^3`, then `‖S^n - E^n‖ ≤ n C dt^3` for all `n : ℕ`. -/
theorem strang_global_error_bound {N : ℕ} {S E : Matrix (Fin N) (Fin N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Fin N) ℂ) (hE : E ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {C dt : ℝ} (hbound : ‖S - E‖ ≤ C * dt ^ 3) (n : ℕ) :
    ‖S ^ n - E ^ n‖ ≤ (n : ℝ) * C * dt ^ 3 := by
  have hS_norm : ‖S‖ ≤ 1 := unitary_l2_opNorm_le_one hS
  induction n with
  | zero =>
      simp
  | succ k ih =>
      have hEk : E ^ k ∈ Matrix.unitaryGroup (Fin N) ℂ := pow_mem hE k
      have hEk_norm : ‖E ^ k‖ ≤ 1 := unitary_l2_opNorm_le_one hEk
      have hsplit : S ^ (k + 1) - E ^ (k + 1) = S * (S ^ k - E ^ k) + (S - E) * E ^ k := by
        rw [pow_succ', pow_succ']
        noncomm_ring
      calc
        ‖S ^ (k + 1) - E ^ (k + 1)‖
          = ‖S * (S ^ k - E ^ k) + (S - E) * E ^ k‖ := by rw [hsplit]
        _ ≤ ‖S * (S ^ k - E ^ k)‖ + ‖(S - E) * E ^ k‖ := norm_add_le _ _
        _ ≤ ‖S‖ * ‖S ^ k - E ^ k‖ + ‖S - E‖ * ‖E ^ k‖ :=
            add_le_add (Matrix.l2_opNorm_mul S _) (Matrix.l2_opNorm_mul _ (E ^ k))
        _ ≤ 1 * ((k : ℝ) * C * dt ^ 3) + (C * dt ^ 3) * 1 := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul hS_norm ih (norm_nonneg _) zero_le_one
            · exact mul_le_mul hbound hEk_norm (norm_nonneg _)
                ((norm_nonneg (S - E)).trans hbound)
        _ = ((k + 1 : ℕ) : ℝ) * C * dt ^ 3 := by
            push_cast
            ring

private lemma norm_sub_le_of_norm_hasDerivAt_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' : ℝ → E} {g g' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Set.Icc 0 t, HasDerivAt f (f' s) s)
    (hg : ∀ s ∈ Set.Icc 0 t, HasDerivAt g (g' s) s)
    (hle : ∀ s ∈ Set.Icc 0 t, ‖f' s‖ ≤ g' s) :
    ‖f t - f 0‖ ≤ g t - g 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε : ℝ := δ / t
  have hε : 0 < ε := div_pos hδ ht_pos
  set S : Set ℝ := {s ∈ Set.Icc 0 t | ‖f s - f 0‖ ≤ g s - g 0 + ε * s}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht⟩, by simp⟩
  have hS_bdd : BddAbove S := ⟨t, fun s hs ↦ hs.1.2⟩
  set c : ℝ := sSup S
  have hc_nonneg : 0 ≤ c := le_csSup hS_bdd h0S
  have hc_le : c ≤ t := csSup_le ⟨0, h0S⟩ fun s hs ↦ hs.1.2
  have hc_mem : c ∈ Set.Icc 0 t := ⟨hc_nonneg, hc_le⟩
  have hcS : c ∈ S := by
    refine ⟨hc_mem, ?_⟩
    rcases eq_or_lt_of_le hc_nonneg with hc0 | hc_pos
    · rw [← hc0]; simp
    refine le_of_forall_pos_lt_add fun γ hγ ↦ ?_
    obtain ⟨η₁, hη₁, hf_cont⟩ := Metric.continuousAt_iff.mp (hf c hc_mem).continuousAt
      (γ / 3) (by positivity)
    obtain ⟨η₂, hη₂, hg_cont⟩ := Metric.continuousAt_iff.mp (hg c hc_mem).continuousAt
      (γ / 3) (by positivity)
    set η : ℝ := min η₁ (min η₂ (γ / (3 * ε)))
    have hη : 0 < η := lt_min hη₁ (lt_min hη₂ (by positivity))
    have hlt : max 0 (c - η) < c := max_lt hc_pos (sub_lt_self c hη)
    obtain ⟨s, hsS, hcs_lt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hlt
    have hsc : s ≤ c := le_csSup hS_bdd hsS
    have hdist : dist s c < η := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [le_max_right 0 (c - η)]
    have hfs : ‖f s - f c‖ < γ / 3 := by
      simpa [dist_eq_norm] using hf_cont (lt_of_lt_of_le hdist (min_le_left _ _))
    have hgs : |g s - g c| < γ / 3 := by
      simpa [Real.dist_eq] using
        hg_cont (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _)))
    have hεs : |ε * c - ε * s| < γ / 3 := by
      have hdist_le : |s - c| < γ / (3 * ε) := by
        simpa [Real.dist_eq] using
          lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
      have h1 : |ε * c - ε * s| = ε * |s - c| := by
        rw [show ε * c - ε * s = (-ε) * (s - c) by ring, abs_mul, abs_neg, abs_of_pos hε]
      rw [h1]
      calc ε * |s - c| < ε * (γ / (3 * ε)) := mul_lt_mul_of_pos_left hdist_le hε
        _ = γ / 3 := by field_simp
    have hfc_le : ‖f c - f 0‖ ≤ ‖f c - f s‖ + ‖f s - f 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hcs_norm : ‖f c - f s‖ = ‖f s - f c‖ := norm_sub_rev _ _
    have hgs_le : g s ≤ g c + γ / 3 := by linarith [(abs_lt.mp hgs).2]
    have hεs_le : ε * s ≤ ε * c + γ / 3 := by linarith [(abs_lt.mp hεs).1]
    linarith [hsS.2]
  have hct : c = t := by
    by_contra hne
    have hct_lt : c < t := lt_of_le_of_ne hc_le hne
    have hfo : ∀ᶠ x in 𝓝 c, ‖f x - f c - (x - c) • f' c‖ ≤ (ε / 2) * ‖x - c‖ :=
      (hf c hc_mem).isLittleO.bound (by positivity)
    have hgo : ∀ᶠ x in 𝓝 c, ‖g x - g c - (x - c) * g' c‖ ≤ (ε / 2) * ‖x - c‖ := by
      simpa [smul_eq_mul] using (hg c hc_mem).isLittleO.bound (by positivity)
    have hIoc : ∀ᶠ x in 𝓝[>] c, x ∈ Set.Ioc c t := Ioc_mem_nhdsGT hct_lt
    have hfo' : ∀ᶠ x in 𝓝[>] c, ‖f x - f c - (x - c) • f' c‖ ≤ (ε / 2) * ‖x - c‖ :=
      nhdsWithin_le_nhds hfo
    have hgo' : ∀ᶠ x in 𝓝[>] c, ‖g x - g c - (x - c) * g' c‖ ≤ (ε / 2) * ‖x - c‖ :=
      nhdsWithin_le_nhds hgo
    have hev : ∀ᶠ x in 𝓝[>] c,
        x ∈ Set.Ioc c t ∧
        ‖f x - f c - (x - c) • f' c‖ ≤ (ε / 2) * ‖x - c‖ ∧
        ‖g x - g c - (x - c) * g' c‖ ≤ (ε / 2) * ‖x - c‖ :=
      hIoc.and (hfo'.and hgo')
    obtain ⟨x, ⟨hcx, hxt⟩, hfx, hgx⟩ := hev.exists
    set h : ℝ := x - c
    have hh_pos : 0 < h := sub_pos.mpr hcx
    have hh_norm : ‖h‖ = h := by rw [Real.norm_eq_abs, abs_of_pos hh_pos]
    have hxc : x = c + h := by dsimp [h]; ring
    rw [hh_norm] at hfx hgx
    have hch_mem : x ∈ Set.Icc 0 t := ⟨by linarith, hxt⟩
    have hf_step : ‖f x - f c‖ ≤ h * ‖f' c‖ + (ε / 2) * h := by
      calc ‖f x - f c‖
          = ‖(f x - f c - h • f' c) + h • f' c‖ := by congr 1; abel
        _ ≤ ‖f x - f c - h • f' c‖ + ‖h • f' c‖ := norm_add_le _ _
        _ ≤ (ε / 2) * h + ‖h • f' c‖ := by gcongr
        _ = (ε / 2) * h + h * ‖f' c‖ := by rw [norm_smul, hh_norm]
        _ = h * ‖f' c‖ + (ε / 2) * h := by ring
    have hg_step : h * g' c - (ε / 2) * h ≤ g x - g c := by
      have h1 : |g x - g c - h * g' c| ≤ (ε / 2) * h := by simpa [Real.norm_eq_abs] using hgx
      linarith [(abs_le.mp h1).1]
    have hle_c : ‖f' c‖ ≤ g' c := hle c hc_mem
    have hchS : x ∈ S := by
      refine ⟨hch_mem, ?_⟩
      calc ‖f x - f 0‖
          = ‖(f x - f c) + (f c - f 0)‖ := by congr 1; abel
        _ ≤ ‖f x - f c‖ + ‖f c - f 0‖ := norm_add_le _ _
        _ ≤ (h * ‖f' c‖ + (ε / 2) * h) + (g c - g 0 + ε * c) := add_le_add hf_step hcS.2
        _ ≤ (h * g' c + (ε / 2) * h) + (g c - g 0 + ε * c) := by gcongr
        _ ≤ (g x - g c + (ε / 2) * h + (ε / 2) * h) + (g c - g 0 + ε * c) := by
            linarith [hg_step]
        _ = g x - g 0 + ε * x := by rw [hxc]; ring
    have hle_sup : x ≤ c := le_csSup hS_bdd hchS
    linarith
  have h1 : ‖f t - f 0‖ ≤ g t - g 0 + ε * t := hct ▸ hcS.2
  have hεt : ε * t = δ := by dsimp [ε]; field_simp
  rw [hεt] at h1
  exact h1

private lemma exp_negI_smul_real_eq {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (s : ℝ) :
    NormedSpace.exp (s • ((-Complex.I) • H)) = NormedSpace.exp ((-Complex.I * (s : ℂ)) • H) := by
  congr 1
  ext i j
  simp
  ring

private lemma exp_negI_smul_real_norm_le_one {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (s : ℝ) :
    ‖NormedSpace.exp (s • ((-Complex.I) • H))‖ ≤ 1 := by
  rw [exp_negI_smul_real_eq]
  exact unitary_l2_opNorm_le_one (exp_negI_hermitian_mem_unitary hH s)

private lemma mul_exp_smul_eq_exp_smul_mul {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (s : ℝ) :
    X * NormedSpace.exp (s • X) = NormedSpace.exp (s • X) * X :=
  (hasDerivAt_exp_smul_const' X s).unique (hasDerivAt_exp_smul_const X s)

private lemma exp_smul_mul_exp_neg_smul {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (s : ℝ) :
    NormedSpace.exp (s • X) * NormedSpace.exp ((-s) • X) = 1 := by
  rw [← Matrix.exp_add_of_commute (s • X) ((-s) • X)
    ((Commute.refl X).smul_left _ |>.smul_right _), neg_smul, add_neg_cancel,
    NormedSpace.exp_zero]

private lemma exp_neg_smul_mul_exp_smul {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (s : ℝ) :
    NormedSpace.exp ((-s) • X) * NormedSpace.exp (s • X) = 1 := by
  rw [← Matrix.exp_add_of_commute ((-s) • X) (s • X)
    ((Commute.refl X).smul_left _ |>.smul_right _), neg_smul, neg_add_cancel,
    NormedSpace.exp_zero]

private def adMat {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (s : ℝ)
    (Y : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp (s • X) * Y * NormedSpace.exp ((-s) • X)

private lemma norm_adMat_le {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (s : ℝ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    ‖adMat ((-Complex.I) • H) s Y‖ ≤ ‖Y‖ := by
  dsimp [adMat]
  have h1 : ‖NormedSpace.exp (s • ((-Complex.I) • H))‖ ≤ 1 :=
    exp_negI_smul_real_norm_le_one hH s
  have h2 : ‖NormedSpace.exp ((-s) • ((-Complex.I) • H))‖ ≤ 1 :=
    exp_negI_smul_real_norm_le_one hH (-s)
  calc ‖NormedSpace.exp (s • ((-Complex.I) • H)) * Y *
        NormedSpace.exp ((-s) • ((-Complex.I) • H))‖
      ≤ ‖NormedSpace.exp (s • ((-Complex.I) • H)) * Y‖ *
          ‖NormedSpace.exp ((-s) • ((-Complex.I) • H))‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖NormedSpace.exp (s • ((-Complex.I) • H))‖ * ‖Y‖) *
          ‖NormedSpace.exp ((-s) • ((-Complex.I) • H))‖ := by
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * ‖Y‖) * 1 := by gcongr
    _ = ‖Y‖ := by ring

private lemma hasDerivAt_adMat {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ adMat X r Y) (adMat X s (X * Y - Y * X)) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • X)) (NormedSpace.exp (s • X) * X) s :=
    hasDerivAt_exp_smul_const X s
  have h2 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • X))
      ((-1 : ℝ) • (X * NormedSpace.exp ((-s) • X))) s :=
    (hasDerivAt_exp_smul_const' X (-s)).scomp s (hasDerivAt_neg s)
  have hm : HasDerivAt (fun r : ℝ ↦ (NormedSpace.exp (r • X) * Y) *
      NormedSpace.exp ((-r) • X))
      ((NormedSpace.exp (s • X) * X * Y) * NormedSpace.exp ((-s) • X) +
        (NormedSpace.exp (s • X) * Y) * ((-1 : ℝ) • (X * NormedSpace.exp ((-s) • X)))) s :=
    (h1.mul_const Y).mul h2
  refine hm.congr_deriv ?_
  dsimp [adMat]
  simp only [neg_one_smul, mul_neg, mul_assoc, mul_sub, sub_mul]
  abel

private lemma norm_adMat_sub_self_le {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (Y : Matrix (Fin N) (Fin N) ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖adMat ((-Complex.I) • H) u Y - Y‖ ≤
      u * ‖((-Complex.I) • H) * Y - Y * ((-Complex.I) • H)‖ := by
  let X := (-Complex.I) • H
  have had0 : adMat X 0 Y = Y := by
    dsimp [adMat]
    rw [zero_smul, neg_zero, zero_smul, NormedSpace.exp_zero, one_mul, mul_one]
  have hg : ∀ r ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt (fun r : ℝ ↦ r * ‖X * Y - Y * X‖) ‖X * Y - Y * X‖ r := fun r _ ↦
    ((hasDerivAt_id r).mul_const ‖X * Y - Y * X‖).congr_deriv (one_mul _)
  have hle := @norm_sub_le_of_norm_hasDerivAt_le (Matrix (Fin N) (Fin N) ℂ) _ _
    (fun r ↦ adMat X r Y) (fun r ↦ adMat X r (X * Y - Y * X))
    (fun r ↦ r * ‖X * Y - Y * X‖) (fun _ ↦ ‖X * Y - Y * X‖) u hu
    (fun r _ ↦ hasDerivAt_adMat X Y r) hg
    (fun r _ ↦ norm_adMat_le hH r (X * Y - Y * X))
  rw [had0, zero_mul, sub_zero] at hle
  exact hle

private lemma norm_adMat_sub_self_sub_smul_le {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (Y : Matrix (Fin N) (Fin N) ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖adMat ((-Complex.I) • H) u Y - Y - u • (((-Complex.I) • H) * Y - Y * ((-Complex.I) • H))‖ ≤
      (1 / 2 : ℝ) * u ^ 2 *
        ‖((-Complex.I) • H) * (((-Complex.I) • H) * Y - Y * ((-Complex.I) • H)) -
          (((-Complex.I) • H) * Y - Y * ((-Complex.I) • H)) * ((-Complex.I) • H)‖ := by
  let X := (-Complex.I) • H
  let Z := X * Y - Y * X
  have hf0 : adMat X 0 Y - (0 : ℝ) • Z = Y := by
    dsimp [adMat]
    rw [zero_smul, neg_zero, zero_smul, NormedSpace.exp_zero, one_mul, mul_one, zero_smul,
      sub_zero]
  have hderiv : ∀ r ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt (fun r : ℝ ↦ adMat X r Y - r • Z) (adMat X r Z - Z) r := by
    intro r _
    have hs : HasDerivAt (fun r : ℝ ↦ r • Z) Z r := by
      have hs1 := (hasDerivAt_id r).smul_const Z
      rwa [one_smul] at hs1
    exact (hasDerivAt_adMat X Y r).sub hs
  have hg : ∀ r ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2 * ‖X * Z - Z * X‖) (r * ‖X * Z - Z * X‖) r := by
    intro r _
    have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * r) r := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x * x) (2 * r) r :=
        ((hasDerivAt_id r).mul (hasDerivAt_id r)).congr_deriv (by dsimp; ring)
      have hfun : (fun x : ℝ ↦ x * x) = fun x : ℝ ↦ x ^ 2 := funext fun x ↦ (sq x).symm
      rwa [hfun] at h1
    have hmul := ((hsq.const_mul (1 / 2 : ℝ)).mul_const ‖X * Z - Z * X‖)
    refine hmul.congr_deriv ?_
    ring
  have hle : ∀ r ∈ Set.Icc (0 : ℝ) u, ‖adMat X r Z - Z‖ ≤ r * ‖X * Z - Z * X‖ :=
    fun r hr ↦ norm_adMat_sub_self_le hH Z hr.1
  have hres := @norm_sub_le_of_norm_hasDerivAt_le (Matrix (Fin N) (Fin N) ℂ) _ _
    (fun r ↦ adMat X r Y - r • Z) (fun r ↦ adMat X r Z - Z)
    (fun r ↦ (1 / 2 : ℝ) * r ^ 2 * ‖X * Z - Z * X‖) (fun r ↦ r * ‖X * Z - Z * X‖) u hu
    hderiv hg hle
  rw [hf0, show (1 / 2 : ℝ) * (0 : ℝ) ^ 2 * ‖X * Z - Z * X‖ = 0 by ring, sub_zero,
    sub_right_comm] at hres
  exact hres

private lemma norm_negI_comm3 {N : ℕ} (P Q : Matrix (Fin N) (Fin N) ℂ) :
    ‖((-Complex.I) • P) * (((-Complex.I) • P) * ((-Complex.I) • Q) -
        ((-Complex.I) • Q) * ((-Complex.I) • P)) -
      (((-Complex.I) • P) * ((-Complex.I) • Q) -
        ((-Complex.I) • Q) * ((-Complex.I) • P)) * ((-Complex.I) • P)‖ =
      ‖P * (P * Q - Q * P) - (P * Q - Q * P) * P‖ := by
  have hid : ((-Complex.I) • P) * (((-Complex.I) • P) * ((-Complex.I) • Q) -
        ((-Complex.I) • Q) * ((-Complex.I) • P)) -
      (((-Complex.I) • P) * ((-Complex.I) • Q) -
        ((-Complex.I) • Q) * ((-Complex.I) • P)) * ((-Complex.I) • P) =
      ((-Complex.I) ^ 3) • (P * (P * Q - Q * P) - (P * Q - Q * P) * P) := by
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_assoc]
    rw [show (-Complex.I) * ((-Complex.I) * (-Complex.I)) = (-Complex.I) ^ 3 by ring]
  rw [hid, norm_smul]
  have hnorm : ‖(-Complex.I) ^ 3‖ = 1 := by simp
  rw [hnorm, one_mul]

private lemma strang_local_error_commutator_bound_nonneg {N : ℕ}
    {T V : Matrix (Fin N) (Fin N) ℂ} (hT : T.IsHermitian) (hV : V.IsHermitian)
    {dt : ℝ} (hdt : 0 ≤ dt) :
    ‖strangStep T V dt - NormedSpace.exp ((-Complex.I * (dt : ℂ)) • (T + V))‖ ≤
      ((1 / 8 : ℝ) * ‖V * (V * T - T * V) - (V * T - T * V) * V‖ +
        (1 / 12 : ℝ) * ‖T * (T * V - V * T) - (T * V - V * T) * T‖) * dt ^ 3 := by
  let A := (-Complex.I) • T
  let B := (-Complex.I) • V
  let S : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s ↦
    NormedSpace.exp ((s / 2) • B) * NormedSpace.exp (s • A) * NormedSpace.exp ((s / 2) • B)
  let E : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s ↦ NormedSpace.exp (s • (A + B))
  let G : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s ↦ E (dt - s) * S s
  have hS_eq : ∀ s : ℝ, S s = strangStep T V s := fun s ↦ by
    dsimp [S, strangStep, A, B]
    rw [exp_negI_smul_real_eq V (s / 2), exp_negI_smul_real_eq T s]
  have hE_eq : ∀ s : ℝ, E s = NormedSpace.exp ((-Complex.I * (s : ℂ)) • (T + V)) := fun s ↦ by
    dsimp [E, A, B]
    rw [← smul_add, exp_negI_smul_real_eq (T + V) s]
  have hGt : G dt = strangStep T V dt := by
    dsimp [G, E]
    rw [sub_self, zero_smul, NormedSpace.exp_zero, one_mul]
    exact hS_eq dt
  have hG0 : G 0 = NormedSpace.exp ((-Complex.I * (dt : ℂ)) • (T + V)) := by
    dsimp [G]
    rw [sub_zero, hE_eq, hS_eq, strangStep_apply]
    simp only [zero_div, Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero, mul_one]
  have hS_norm : ∀ s : ℝ, ‖S s‖ ≤ 1 := fun s ↦ by
    rw [hS_eq s]
    exact unitary_l2_opNorm_le_one (strang_hermitian_mem_unitary hT hV s)
  have hE_norm : ∀ s : ℝ, ‖E s‖ ≤ 1 := fun s ↦ by
    rw [hE_eq s]
    exact unitary_l2_opNorm_le_one (exp_negI_hermitian_mem_unitary (hT.add hV) s)
  let K_V : ℝ := ‖V * (V * T - T * V) - (V * T - T * V) * V‖
  let K_T : ℝ := ‖T * (T * V - V * T) - (T * V - V * T) * T‖
  let Q : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s ↦
    (adMat B (s / 2) A - A) + (1 / 2 : ℝ) • adMat B (s / 2) (adMat A s B - B)
  have hG_deriv : ∀ s ∈ Set.Icc (0 : ℝ) dt,
      HasDerivAt G (E (dt - s) * (Q s * S s)) s := by
    intro s _
    have hE_comp : HasDerivAt (fun r : ℝ ↦ E (dt - r))
        (-(E (dt - s) * (A + B))) s := by
      have hsub : HasDerivAt (fun r : ℝ ↦ dt - r) (-1 : ℝ) s :=
        ((hasDerivAt_const s dt).sub (hasDerivAt_id s)).congr_deriv (zero_sub 1)
      have hcomp := (hasDerivAt_exp_smul_const (A + B) (dt - s)).scomp s hsub
      refine hcomp.congr_deriv ?_
      dsimp [E]; rw [neg_one_smul]
    have hhalf : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2 : ℝ) s := by
      have h := (hasDerivAt_id s).div_const (2 : ℝ)
      exact h.congr_deriv (by simp)
    have hB_half : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((r / 2) • B))
        ((1 / 2 : ℝ) • (B * NormedSpace.exp ((s / 2) • B))) s := by
      have h1 := (hasDerivAt_exp_smul_const' B (s / 2)).scomp s hhalf
      exact h1
    have hB_half' : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((r / 2) • B))
        ((1 / 2 : ℝ) • (NormedSpace.exp ((s / 2) • B) * B)) s := by
      have h1 := (hasDerivAt_exp_smul_const B (s / 2)).scomp s hhalf
      exact h1
    have hA_d : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A))
        (A * NormedSpace.exp (s • A)) s :=
      hasDerivAt_exp_smul_const' A s
    have hS_d : HasDerivAt S
        (((1 / 2 : ℝ) • (B * NormedSpace.exp ((s / 2) • B)) * NormedSpace.exp (s • A) +
            NormedSpace.exp ((s / 2) • B) * (A * NormedSpace.exp (s • A))) *
          NormedSpace.exp ((s / 2) • B) +
          NormedSpace.exp ((s / 2) • B) * NormedSpace.exp (s • A) *
            ((1 / 2 : ℝ) • (NormedSpace.exp ((s / 2) • B) * B))) s :=
      (hB_half.mul hA_d).mul hB_half'
    refine (hE_comp.mul hS_d).congr_deriv ?_
    let EB := NormedSpace.exp ((s / 2) • B)
    let EBinv := NormedSpace.exp ((-(s / 2)) • B)
    let EA := NormedSpace.exp (s • A)
    let EAinv := NormedSpace.exp ((-s) • A)
    have hEB_inv : EBinv * EB = 1 := exp_neg_smul_mul_exp_smul B (s / 2)
    have hEA_inv : EAinv * EA = 1 := exp_neg_smul_mul_exp_smul A s
    have hEB_comm : EB * B = B * EB := (mul_exp_smul_eq_exp_smul_mul B (s / 2)).symm
    have hQ_eq : Q s * S s =
        ((1 / 2 : ℝ) • (B * EB) * EA + EB * (A * EA)) * EB +
          EB * EA * ((1 / 2 : ℝ) • (EB * B)) - (A + B) * S s := by
      dsimp only [Q, S, adMat]
      change ((EB * A * EBinv - A) +
          (1 / 2 : ℝ) • (EB * (EA * B * EAinv - B) * EBinv)) * (EB * EA * EB) = _
      have t1 : (EB * A * EBinv) * (EB * EA * EB) = EB * (A * EA) * EB := by
        calc (EB * A * EBinv) * (EB * EA * EB)
            = EB * A * (EBinv * EB) * EA * EB := by simp only [mul_assoc]
          _ = EB * A * 1 * EA * EB := by rw [hEB_inv]
          _ = EB * (A * EA) * EB := by simp only [mul_one, mul_assoc]
      have t2 : (EB * (EA * B * EAinv - B) * EBinv) * (EB * EA * EB) =
          EB * EA * (EB * B) - B * (EB * EA * EB) := by
        calc (EB * (EA * B * EAinv - B) * EBinv) * (EB * EA * EB)
            = EB * (EA * B * EAinv - B) * (EBinv * EB) * EA * EB := by simp only [mul_assoc]
          _ = EB * (EA * B * EAinv - B) * 1 * EA * EB := by rw [hEB_inv]
          _ = EB * (EA * B * (EAinv * EA) - B * EA) * EB := by
              simp only [mul_one, sub_mul, mul_assoc]
          _ = EB * (EA * B * 1 - B * EA) * EB := by rw [hEA_inv]
          _ = EB * EA * (B * EB) - (EB * B) * EA * EB := by
              simp only [mul_one, mul_sub, sub_mul, mul_assoc]
          _ = EB * EA * (EB * B) - B * (EB * EA * EB) := by
              rw [← hEB_comm, hEB_comm]; simp only [mul_assoc]
      rw [add_mul, sub_mul, t1, smul_mul_assoc (1 / 2 : ℝ), t2]
      dsimp only [EB, EA]
      simp only [add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
      module
    rw [hQ_eq]
    dsimp only [S, EB, EA]
    simp only [add_mul, mul_add, mul_sub, neg_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module
  have hQ_le : ∀ s ∈ Set.Icc (0 : ℝ) dt,
      ‖E (dt - s) * (Q s * S s)‖ ≤ ((3 / 8 : ℝ) * K_V + (1 / 4 : ℝ) * K_T) * s ^ 2 := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hnorm_prod : ‖E (dt - s) * (Q s * S s)‖ ≤ ‖Q s‖ := by
      calc ‖E (dt - s) * (Q s * S s)‖
          ≤ ‖E (dt - s)‖ * ‖Q s * S s‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * (‖Q s‖ * ‖S s‖) := by
            gcongr
            · exact hE_norm (dt - s)
            · exact Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * (‖Q s‖ * 1) := by gcongr; exact hS_norm s
        _ = ‖Q s‖ := by ring
    let C_BA := B * A - A * B
    let C_AB := A * B - B * A
    have hCAB : C_AB = -C_BA := by dsimp [C_AB, C_BA]; abel
    have hQ_split : Q s =
        (adMat B (s / 2) A - A - (s / 2) • C_BA) +
        (1 / 2 : ℝ) • adMat B (s / 2) (adMat A s B - B - s • C_AB) +
        (s / 2) • (adMat B (s / 2) C_AB - C_AB) := by
      dsimp only [Q, adMat, C_AB, C_BA]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
      module
    have hcomm_BA : ‖B * (B * A - A * B) - (B * A - A * B) * B‖ = K_V := norm_negI_comm3 V T
    have hcomm_AB : ‖A * (A * B - B * A) - (A * B - B * A) * A‖ = K_T := norm_negI_comm3 T V
    have ht1 : ‖adMat B (s / 2) A - A - (s / 2) • C_BA‖ ≤ (1 / 8 : ℝ) * K_V * s ^ 2 := by
      have h1 := norm_adMat_sub_self_sub_smul_le hV A (u := s / 2) (by linarith)
      change ‖adMat B (s / 2) A - A - (s / 2) • C_BA‖ ≤
        (1 / 2 : ℝ) * (s / 2) ^ 2 * ‖B * (B * A - A * B) - (B * A - A * B) * B‖ at h1
      rw [hcomm_BA] at h1
      calc ‖adMat B (s / 2) A - A - (s / 2) • C_BA‖
          ≤ (1 / 2 : ℝ) * (s / 2) ^ 2 * K_V := h1
        _ = (1 / 8 : ℝ) * K_V * s ^ 2 := by ring
    have ht2 : ‖(1 / 2 : ℝ) • adMat B (s / 2) (adMat A s B - B - s • C_AB)‖ ≤
        (1 / 4 : ℝ) * K_T * s ^ 2 := by
      have h1 := norm_adMat_sub_self_sub_smul_le hT B (u := s) hs0
      change ‖adMat A s B - B - s • C_AB‖ ≤
        (1 / 2 : ℝ) * s ^ 2 * ‖A * (A * B - B * A) - (A * B - B * A) * A‖ at h1
      rw [hcomm_AB] at h1
      have h2 := norm_adMat_le hV (s / 2) (adMat A s B - B - s • C_AB)
      change ‖adMat B (s / 2) (adMat A s B - B - s • C_AB)‖ ≤
        ‖adMat A s B - B - s • C_AB‖ at h2
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      calc (1 / 2 : ℝ) * ‖adMat B (s / 2) (adMat A s B - B - s • C_AB)‖
          ≤ (1 / 2 : ℝ) * ‖adMat A s B - B - s • C_AB‖ := by gcongr
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * s ^ 2 * K_T) := by gcongr
        _ = (1 / 4 : ℝ) * K_T * s ^ 2 := by ring
    have ht3 : ‖(s / 2) • (adMat B (s / 2) C_AB - C_AB)‖ ≤ (1 / 4 : ℝ) * K_V * s ^ 2 := by
      have h1 := norm_adMat_sub_self_le hV C_AB (u := s / 2) (by linarith)
      change ‖adMat B (s / 2) C_AB - C_AB‖ ≤ (s / 2) * ‖B * C_AB - C_AB * B‖ at h1
      have hnorm_CAB : ‖B * C_AB - C_AB * B‖ = K_V := by
        rw [hCAB, mul_neg, neg_mul, sub_neg_eq_add,
          show -(B * C_BA) + C_BA * B = -(B * C_BA - C_BA * B) by abel, norm_neg]
        exact hcomm_BA
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      calc (s / 2) * ‖adMat B (s / 2) C_AB - C_AB‖
          ≤ (s / 2) * ((s / 2) * ‖B * C_AB - C_AB * B‖) := by gcongr
        _ = (1 / 4 : ℝ) * K_V * s ^ 2 := by rw [hnorm_CAB]; ring
    have hQ_bound : ‖Q s‖ ≤ ((3 / 8 : ℝ) * K_V + (1 / 4 : ℝ) * K_T) * s ^ 2 := by
      rw [hQ_split]
      calc ‖(adMat B (s / 2) A - A - (s / 2) • C_BA) +
              (1 / 2 : ℝ) • adMat B (s / 2) (adMat A s B - B - s • C_AB) +
              (s / 2) • (adMat B (s / 2) C_AB - C_AB)‖
          ≤ ‖(adMat B (s / 2) A - A - (s / 2) • C_BA) +
              (1 / 2 : ℝ) • adMat B (s / 2) (adMat A s B - B - s • C_AB)‖ +
              ‖(s / 2) • (adMat B (s / 2) C_AB - C_AB)‖ := norm_add_le _ _
        _ ≤ (‖adMat B (s / 2) A - A - (s / 2) • C_BA‖ +
              ‖(1 / 2 : ℝ) • adMat B (s / 2) (adMat A s B - B - s • C_AB)‖) +
              ‖(s / 2) • (adMat B (s / 2) C_AB - C_AB)‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ((1 / 8 : ℝ) * K_V * s ^ 2 + (1 / 4 : ℝ) * K_T * s ^ 2) +
              (1 / 4 : ℝ) * K_V * s ^ 2 := add_le_add (add_le_add ht1 ht2) ht3
        _ = ((3 / 8 : ℝ) * K_V + (1 / 4 : ℝ) * K_T) * s ^ 2 := by ring
    exact hnorm_prod.trans hQ_bound
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) dt,
      HasDerivAt (fun r : ℝ ↦ ((1 / 8 : ℝ) * K_V + (1 / 12 : ℝ) * K_T) * r ^ 3)
        (((3 / 8 : ℝ) * K_V + (1 / 4 : ℝ) * K_T) * s ^ 2) s := by
    intro s _
    have hcube : HasDerivAt (fun r : ℝ ↦ r ^ 3) (3 * s ^ 2) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r * (r * r)) (3 * s ^ 2) s :=
        ((hasDerivAt_id s).mul ((hasDerivAt_id s).mul (hasDerivAt_id s))).congr_deriv
          (by dsimp; ring)
      have hfun : (fun r : ℝ ↦ r * (r * r)) = fun r : ℝ ↦ r ^ 3 := by ext r; ring
      rwa [hfun] at h1
    refine (hcube.const_mul ((1 / 8 : ℝ) * K_V + (1 / 12 : ℝ) * K_T)).congr_deriv ?_
    ring
  have hres := @norm_sub_le_of_norm_hasDerivAt_le (Matrix (Fin N) (Fin N) ℂ) _ _
    G (fun s ↦ E (dt - s) * (Q s * S s))
    (fun r ↦ ((1 / 8 : ℝ) * K_V + (1 / 12 : ℝ) * K_T) * r ^ 3)
    (fun s ↦ ((3 / 8 : ℝ) * K_V + (1 / 4 : ℝ) * K_T) * s ^ 2) dt hdt
    hG_deriv hg_deriv hQ_le
  rw [hGt, hG0,
    show ((1 / 8 : ℝ) * K_V + (1 / 12 : ℝ) * K_T) * (0 : ℝ) ^ 3 = 0 by ring, sub_zero] at hres
  exact hres

/-- Local truncation error of the 2nd-order Strang splitting (`Schro-RC-R1tex.tex:596-603`)
for Hermitian `T` and `V` with explicit nested-commutator constant:
`‖S(Δt) - exp(-i Δt (T + V))‖ ≤ ((1/8) ‖[V, [V, T]]‖ + (1/12) ‖[T, [T, V]]‖) |Δt|^3`. -/
theorem strang_local_error_commutator_bound {N : ℕ} {T V : Matrix (Fin N) (Fin N) ℂ}
    (hT : T.IsHermitian) (hV : V.IsHermitian) (dt : ℝ) :
    ‖strangStep T V dt - NormedSpace.exp ((-Complex.I * (dt : ℂ)) • (T + V))‖ ≤
      ((1 / 8 : ℝ) * ‖V * (V * T - T * V) - (V * T - T * V) * V‖ +
        (1 / 12 : ℝ) * ‖T * (T * V - V * T) - (T * V - V * T) * T‖) * |dt| ^ 3 := by
  rcases le_or_gt 0 dt with hdt | hdt
  · rw [abs_of_nonneg hdt]
    exact strang_local_error_commutator_bound_nonneg hT hV hdt
  · have hneg : 0 ≤ -dt := by linarith
    have hVhalf : (-Complex.I * ((dt / 2 : ℝ) : ℂ)) • V =
        (-Complex.I * (((-dt / 2 : ℝ) : ℂ))) • (-V) := by
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]; push_cast; ring
    have hTfull : (-Complex.I * (dt : ℂ)) • T =
        (-Complex.I * ((-dt : ℝ) : ℂ)) • (-T) := by
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]; push_cast; ring
    have hst : strangStep T V dt = strangStep (-T) (-V) (-dt) := by
      simp only [strangStep_apply]
      rw [hVhalf, hTfull]
    have hexp : NormedSpace.exp ((-Complex.I * (dt : ℂ)) • (T + V)) =
        NormedSpace.exp ((-Complex.I * ((-dt : ℝ) : ℂ)) • (-T + -V)) := by
      congr 1; ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.neg_apply]
      push_cast; ring
    have hKV : ‖(-V) * ((-V) * (-T) - (-T) * (-V)) -
        ((-V) * (-T) - (-T) * (-V)) * (-V)‖ =
        ‖V * (V * T - T * V) - (V * T - T * V) * V‖ := by
      rw [show (-V) * ((-V) * (-T) - (-T) * (-V)) -
          ((-V) * (-T) - (-T) * (-V)) * (-V) =
          -(V * (V * T - T * V) - (V * T - T * V) * V) by
        simp only [neg_mul, mul_neg, neg_neg, sub_neg_eq_add]; abel, norm_neg]
    have hKT : ‖(-T) * ((-T) * (-V) - (-V) * (-T)) -
        ((-T) * (-V) - (-V) * (-T)) * (-T)‖ =
        ‖T * (T * V - V * T) - (T * V - V * T) * T‖ := by
      rw [show (-T) * ((-T) * (-V) - (-V) * (-T)) -
          ((-T) * (-V) - (-V) * (-T)) * (-T) =
          -(T * (T * V - V * T) - (T * V - V * T) * T) by
        simp only [neg_mul, mul_neg, neg_neg, sub_neg_eq_add]; abel, norm_neg]
    rw [hst, hexp, abs_of_neg hdt]
    have h := strang_local_error_commutator_bound_nonneg hT.neg hV.neg hneg
    rw [hKV, hKT] at h
    exact h

private lemma exp_negI_smul_pow {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (dt : ℝ) (n : ℕ) :
    NormedSpace.exp ((-Complex.I * (dt : ℂ)) • H) ^ n =
      NormedSpace.exp ((-Complex.I * (((n : ℝ) * dt : ℝ) : ℂ)) • H) := by
  induction n with
  | zero => simp [NormedSpace.exp_zero]
  | succ k ih =>
      rw [pow_succ, ih, ← Matrix.exp_add_of_commute _ _
        (((Commute.refl H).smul_left _).smul_right _), ← add_smul]
      congr 1
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring

/-- Global operator-norm error bound (`Schro-RC-R1tex.tex:603`) for the Hermitian Strang splitting:
for `dt ≥ 0`, `‖S(dt)^n - exp(-i (n dt) (T + V))‖ ≤ C dt^2 (n dt)` with explicit
nested-commutator constant `C`. -/
theorem strang_global_error_matrix_bound {N : ℕ} {T V : Matrix (Fin N) (Fin N) ℂ}
    (hT : T.IsHermitian) (hV : V.IsHermitian) {dt : ℝ} (hdt : 0 ≤ dt) (n : ℕ) :
    ‖strangStep T V dt ^ n -
        NormedSpace.exp ((-Complex.I * (((n : ℝ) * dt : ℝ) : ℂ)) • (T + V))‖ ≤
      ((1 / 8 : ℝ) * ‖V * (V * T - T * V) - (V * T - T * V) * V‖ +
        (1 / 12 : ℝ) * ‖T * (T * V - V * T) - (T * V - V * T) * T‖) *
          dt ^ 2 * ((n : ℝ) * dt) := by
  have hS : strangStep T V dt ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    strang_hermitian_mem_unitary hT hV dt
  have hE : NormedSpace.exp ((-Complex.I * (dt : ℂ)) • (T + V)) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    exp_negI_hermitian_mem_unitary (hT.add hV) dt
  have hloc := strang_local_error_commutator_bound_nonneg hT hV hdt
  have hglob := strang_global_error_bound hS hE hloc n
  rw [exp_negI_smul_pow (T + V) dt n] at hglob
  linarith [show (n : ℝ) * (((1 / 8 : ℝ) * ‖V * (V * T - T * V) - (V * T - T * V) * V‖ +
        (1 / 12 : ℝ) * ‖T * (T * V - V * T) - (T * V - V * T) * T‖) * dt ^ 3) =
      ((1 / 8 : ℝ) * ‖V * (V * T - T * V) - (V * T - T * V) * V‖ +
        (1 / 12 : ℝ) * ‖T * (T * V - V * T) - (T * V - V * T) * T‖) *
        dt ^ 2 * ((n : ℝ) * dt) by ring]

private lemma norm_toLp_mulVec_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (u : EuclideanSpace ℂ (Fin N)) :
    ‖WithLp.toLp 2 (M *ᵥ u)‖ ≤ ‖M‖ * ‖u‖ := by
  have h := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin M).toContinuousLinearMap u
  have heq : (Matrix.toEuclideanLin M) u = WithLp.toLp 2 (M *ᵥ u) := by
    ext i
    simp [Matrix.toEuclideanLin]
  rw [Matrix.l2_opNorm_def, ← heq]
  exact h

/-- Global `ℓ²` vector error bound (`Schro-RC-R1tex.tex:603`) for the spatially discretized
Schrödinger ODE (`Eq. (3.4)`–`Eq. (3.5)`): for Hermitian `T, V`, `dt ≥ 0`, `t = n dt`, and
exact solution `u(s) = exp(-i s (T + V)) u₀`,
`‖u_n - u(t)‖ ≤ C dt^2 t sup_{0 ≤ s ≤ t} ‖u(s)‖_2` with explicit nested-commutator
constant `C = (1/8) ‖[V, [V, T]]‖ + (1/12) ‖[T, [T, V]]‖`. -/
theorem strang_global_error_vec_bound {N : ℕ} {T V : Matrix (Fin N) (Fin N) ℂ}
    (hT : T.IsHermitian) (hV : V.IsHermitian) {dt : ℝ} (hdt : 0 ≤ dt) (n : ℕ)
    (u₀ : EuclideanSpace ℂ (Fin N)) :
    let t : ℝ := (n : ℝ) * dt
    let u : ℝ → EuclideanSpace ℂ (Fin N) :=
      fun s ↦ WithLp.toLp 2 (NormedSpace.exp ((-Complex.I * (s : ℂ)) • (T + V)) *ᵥ u₀)
    let uₙ : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (strangStep T V dt ^ n *ᵥ u₀)
    let C : ℝ := (1 / 8 : ℝ) * ‖V * (V * T - T * V) - (V * T - T * V) * V‖ +
      (1 / 12 : ℝ) * ‖T * (T * V - V * T) - (T * V - V * T) * T‖
    ‖uₙ - u t‖ ≤ C * dt ^ 2 * t * sSup ((fun s ↦ ‖u s‖) '' Set.Icc 0 t) := by
  intro t u uₙ C
  have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg n) hdt
  have hnorm_eq : ∀ s : ℝ, ‖u s‖ = ‖u₀‖ := fun s ↦
    unitary_mulVec_norm_eq (exp_negI_hermitian_mem_unitary (hT.add hV) s) u₀
  have hsup : sSup ((fun s ↦ ‖u s‖) '' Set.Icc 0 t) = ‖u₀‖ := by
    have himg : ((fun s ↦ ‖u s‖) '' Set.Icc 0 t) = {‖u₀‖} := by
      ext r
      simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · rintro ⟨s, _, rfl⟩; exact hnorm_eq s
      · rintro rfl; exact ⟨0, ⟨le_rfl, ht⟩, hnorm_eq 0⟩
    rw [himg, csSup_singleton]
  have hdiff : uₙ - u t = WithLp.toLp 2
      ((strangStep T V dt ^ n -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • (T + V))) *ᵥ u₀) := by
    ext i
    simp [uₙ, u, Matrix.sub_mulVec]
  rw [hsup, hdiff]
  calc ‖WithLp.toLp 2 ((strangStep T V dt ^ n -
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • (T + V))) *ᵥ u₀)‖
      ≤ ‖strangStep T V dt ^ n -
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • (T + V))‖ * ‖u₀‖ :=
        norm_toLp_mulVec_le _ u₀
    _ ≤ (C * dt ^ 2 * t) * ‖u₀‖ := by
        gcongr
        exact strang_global_error_matrix_bound hT hV hdt n

end L2OperatorNorm

end Papers.arxiv_2104_02412
