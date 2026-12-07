/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Dubois-Taine, Sharan Vaswani, Reza
   Babanezhad, Mark Schmidt, Simon Lacoste-Julien, "SVRG Meets AdaGrad: Painless Variance
   Reduction", arXiv:2102.09645 (v2), https://arxiv.org/abs/2102.09645. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import PaperLib.Optimization.FirstOrder.WeightedProjection.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Problem Setup, Algorithms, and Finite-Measure Expectation Helpers

Core definitions and finite-horizon uniform tape probability helpers for *SVRG Meets AdaGrad:
Painless Variance Reduction* (`arXiv:2102.09645v2`).

## Main declarations

* `Papers.arxiv_2102_09645.AdaVariant`: scalar, diagonal, and full-matrix AdaGrad modes.
* `Papers.arxiv_2102_09645.svrgGrad`: SVRG variance-reduced gradient estimator (wrapping
  `TauCeti.katyushaGradEst`).
* `Papers.arxiv_2102_09645.adaSVRGInnerScalar`, `adaSVRGInnerMatrix`, `adaSVRGOuter`,
  `adaSVRGOuterSeq`, `adaSVRGAvg`: fixed-inner-loop AdaSVRG (`alg:adasvrg`,
  `alg:adasvrg-general`).
* `Papers.arxiv_2102_09645.multiStageAdaSVRG`: multi-stage doubling AdaSVRG (`alg:ms-adasvrg`).
* `Papers.arxiv_2102_09645.adaSVRGAdaptiveExpectation`: adaptive-inner-loop Markov expectation.
* `Papers.arxiv_2102_09645.adaSVRGAdaptiveTerm`, `hybridAdaGradAdaSVRG`: heuristic adaptive
  termination test (`alg:adasvrg-at-test`) and hybrid AdaGrad-AdaSVRG (`alg:hybrid`).
* `Papers.arxiv_2102_09645.adaGradInnerScalar`, `adaGradInnerMatrix`: pure AdaGrad iterates.
* `Papers.arxiv_2102_09645.unifMeasure`: uniform probability measure on finite index tapes.
-/

public section

noncomputable section

open MeasureTheory Set PaperLib
open scoped ENNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2102_09645

/-! ### Constants and Rate Parameters -/

/-- Convergence rate constant `ρ = (D^2 / η + 2 * η) * √L_max` for scalar AdaSVRG. -/
def adaRho (D η Lmax : ℝ) : ℝ := (D ^ 2 / η + 2 * η) * Real.sqrt Lmax

/-- Defining formula for `adaRho`. -/
theorem adaRho_def (D η Lmax : ℝ) :
    adaRho D η Lmax = (D ^ 2 / η + 2 * η) * Real.sqrt Lmax := by rfl

/-- Convergence rate constant `ρ' = (D^2 / η + 2 * η) * √(d * L_max)` for matrix/diagonal
variants. -/
def adaRhoPrime (D η : ℝ) (d : ℕ) (Lmax : ℝ) : ℝ :=
  (D ^ 2 / η + 2 * η) * Real.sqrt ((d : ℝ) * Lmax)

/-- Defining formula for `adaRhoPrime`. -/
theorem adaRhoPrime_def (D η : ℝ) (d : ℕ) (Lmax : ℝ) :
    adaRhoPrime D η d Lmax = (D ^ 2 / η + 2 * η) * Real.sqrt ((d : ℝ) * Lmax) := by rfl

/-- Adaptive inner-loop numerator `ν = 4 * ρ^2` for scalar AdaSVRG. -/
def adaNuScalar (ρ : ℝ) : ℝ := 4 * ρ ^ 2

/-- Defining formula for `adaNuScalar`. -/
theorem adaNuScalar_def (ρ : ℝ) : adaNuScalar ρ = 4 * ρ ^ 2 := by rfl

/-- Adaptive inner-loop numerator `ν` for full-matrix and diagonal AdaSVRG. -/
def adaNuMat (ρ' : ℝ) (d : ℕ) (δ Lmax : ℝ) : ℝ :=
  ((2 * ρ' + Real.sqrt (16 * ρ' ^ 2 +
    12 * ρ' * Real.sqrt ((d : ℝ) * δ / (4 * Lmax)))) / 3) ^ 2

/-- Defining formula for `adaNuMat`. -/
theorem adaNuMat_def (ρ' : ℝ) (d : ℕ) (δ Lmax : ℝ) :
    adaNuMat ρ' d δ Lmax = ((2 * ρ' + Real.sqrt (16 * ρ' ^ 2 +
      12 * ρ' * Real.sqrt ((d : ℝ) * δ / (4 * Lmax)))) / 3) ^ 2 := by rfl

/-- AdaGrad scalar phase-transition threshold `T_0 = ρ^2 * L_max / σ^2`. -/
def adaPhaseT0Scalar (ρ Lmax σSq : ℝ) : ℝ := ρ ^ 2 * Lmax / σSq

/-- Defining formula for `adaPhaseT0Scalar`. -/
theorem adaPhaseT0Scalar_def (ρ Lmax σSq : ℝ) :
    adaPhaseT0Scalar ρ Lmax σSq = ρ ^ 2 * Lmax / σSq := by rfl

/-- AdaGrad matrix/diagonal phase-transition threshold stated in Theorem
`thm:phase_trns-general`. -/
def adaPhaseT0Mat (ρ' : ℝ) (d : ℕ) (δ Lmax σSq : ℝ) : ℝ :=
  (ρ' * Real.sqrt Lmax +
    Real.sqrt (2 * ρ' * Real.sqrt ((d : ℝ) * δ * Lmax) + (d : ℝ) * δ)) ^ 2 / σSq

/-- Defining formula for `adaPhaseT0Mat`. -/
theorem adaPhaseT0Mat_def (ρ' : ℝ) (d : ℕ) (δ Lmax σSq : ℝ) :
    adaPhaseT0Mat ρ' d δ Lmax σSq = (ρ' * Real.sqrt Lmax +
      Real.sqrt (2 * ρ' * Real.sqrt ((d : ℝ) * δ * Lmax) + (d : ℝ) * δ)) ^ 2 / σSq := by rfl

/-- Exact phase-transition threshold `(2 * α * L_max + √(2 * L_max * α * √b + b))^2 / σ^2`. -/
def adaPhaseT0Exact (α Lmax b σSq : ℝ) : ℝ :=
  (2 * α * Lmax + Real.sqrt (2 * Lmax * α * Real.sqrt b + b)) ^ 2 / σSq

/-- Defining formula for `adaPhaseT0Exact`. -/
theorem adaPhaseT0Exact_def (α Lmax b σSq : ℝ) :
    adaPhaseT0Exact α Lmax b σSq =
      (2 * α * Lmax + Real.sqrt (2 * Lmax * α * Real.sqrt b + b)) ^ 2 / σSq := by rfl

/-- Nonnegativity of `adaRho`. -/
theorem adaRho_nonneg {D η Lmax : ℝ} (hη : 0 < η) : 0 ≤ adaRho D η Lmax := by
  rw [adaRho_def]; positivity

/-- Nonnegativity of `adaRhoPrime`. -/
theorem adaRhoPrime_nonneg {D η : ℝ} (hη : 0 < η) (d : ℕ) (Lmax : ℝ) :
    0 ≤ adaRhoPrime D η d Lmax := by
  rw [adaRhoPrime_def]; positivity

/-- Positivity of `adaRho` when `0 < Lmax` and `0 < η`. -/
theorem adaRho_pos {D η Lmax : ℝ} (hη : 0 < η) (hL : 0 < Lmax) :
    0 < adaRho D η Lmax := by
  rw [adaRho_def]
  have h1 : 0 < D ^ 2 / η + 2 * η := by
    have : 0 ≤ D ^ 2 / η := div_nonneg (sq_nonneg D) hη.le
    linarith
  exact mul_pos h1 (Real.sqrt_pos.2 hL)

/-- Positivity of `adaRhoPrime` when `0 < d`, `0 < Lmax`, and `0 < η`. -/
theorem adaRhoPrime_pos {D η : ℝ} {d : ℕ} (hd : 0 < d) (hη : 0 < η) {Lmax : ℝ}
    (hL : 0 < Lmax) : 0 < adaRhoPrime D η d Lmax := by
  rw [adaRhoPrime_def]
  have h1 : 0 < D ^ 2 / η + 2 * η := by
    have : 0 ≤ D ^ 2 / η := div_nonneg (sq_nonneg D) hη.le
    linarith
  have h2 : 0 < (d : ℝ) * Lmax := mul_pos (Nat.cast_pos.2 hd) hL
  exact mul_pos h1 (Real.sqrt_pos.2 h2)

/-! ### AdaGrad Preconditioner Variants and SVRG Estimator -/

/-- Three preconditioner variants of AdaGrad / AdaSVRG. -/
inductive AdaVariant
  | scalar
  | diag
  | full
  deriving DecidableEq, Repr

/-- Outer-product update matrix: `g g^T` when `full = true`, `diag(g g^T)` when
`full = false`. -/
def adaOuterProd {d : ℕ} (full : Bool) (g : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  if full then Matrix.vecMulVec (fun i ↦ g i) (fun i ↦ g i)
  else Matrix.diagonal (fun i ↦ g i ^ 2)

/-- Defining formula for `adaOuterProd`. -/
theorem adaOuterProd_def {d : ℕ} (full : Bool) (g : EuclideanSpace ℝ (Fin d)) :
    adaOuterProd full g =
      if full then Matrix.vecMulVec (fun i ↦ g i) (fun i ↦ g i)
      else Matrix.diagonal (fun i ↦ g i ^ 2) := by rfl

@[simp]
theorem adaOuterProd_true {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) :
    adaOuterProd true g = Matrix.vecMulVec (fun i ↦ g i) (fun i ↦ g i) := by
  simp [adaOuterProd_def]

@[simp]
theorem adaOuterProd_false {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) :
    adaOuterProd false g = Matrix.diagonal (fun i ↦ g i ^ 2) := by
  simp [adaOuterProd_def]

/-- SVRG variance-reduced gradient estimator `g_t = ∇f_i(x) - ∇f_i(w) + ∇f(w)`. -/
def svrgGrad {d n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w x : EuclideanSpace ℝ (Fin d)) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  TauCeti.katyushaGradEst g w x i

/-- Defining formula for `svrgGrad`. -/
theorem svrgGrad_def {d n : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    svrgGrad g w x i = TauCeti.katyushaGradEst g w x i := by rfl

@[simp]
theorem svrgGrad_eq {d n : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    svrgGrad g w x i = g i x - g i w + TauCeti.finiteSumGrad g w := by
  rw [svrgGrad_def, TauCeti.katyushaGradEst_def]; abel

/-! ### AdaGrad / AdaSVRG Single Updates and Loops (`alg:adasvrg`, `alg:adasvrg-general`) -/

/-- One scalar AdaGrad step `(x, G) ↦ (Π_X(x - (η / √G') • gVec), G')` with
`G' = G + ‖gVec‖^2`. -/
def scalarAdaStep {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (η : ℝ)
    (st : EuclideanSpace ℝ (Fin d) × ℝ) (gVec : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × ℝ :=
  let GNext := st.2 + ‖gVec‖ ^ 2
  let aNext := Real.sqrt GNext
  (Optimization.convexProj X (st.1 - (η / aNext) • gVec), GNext)

/-- Defining formula for `scalarAdaStep`. -/
theorem scalarAdaStep_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (η : ℝ)
    (st : EuclideanSpace ℝ (Fin d) × ℝ) (gVec : EuclideanSpace ℝ (Fin d)) :
    scalarAdaStep X η st gVec =
      let GNext := st.2 + ‖gVec‖ ^ 2
      (Optimization.convexProj X (st.1 - (η / Real.sqrt GNext) • gVec), GNext) := by rfl

/-- One matrix or diagonal AdaGrad step `(x, G) ↦ (Π_{X, A'}(x - η • (A')⁻¹ gVec), G')`
where `G' = G + adaOuterProd full gVec` and `A' = (G')^{1/2}`. -/
def matrixAdaStep {d : ℕ} (full : Bool) (X : Set (EuclideanSpace ℝ (Fin d))) (η : ℝ)
    (st : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)
    (gVec : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ :=
  let GNext := st.2 + adaOuterProd full gVec
  let ANext := CFC.sqrt GNext
  (Optimization.weightedProj X ANext (st.1 - η • ANext⁻¹.toEuclideanLin gVec), GNext)

/-- Defining formula for `matrixAdaStep`. -/
theorem matrixAdaStep_def {d : ℕ} (full : Bool) (X : Set (EuclideanSpace ℝ (Fin d))) (η : ℝ)
    (st : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)
    (gVec : EuclideanSpace ℝ (Fin d)) :
    matrixAdaStep full X η st gVec =
      let GNext := st.2 + adaOuterProd full gVec
      let ANext := CFC.sqrt GNext
      (Optimization.weightedProj X ANext (st.1 - η • ANext⁻¹.toEuclideanLin gVec),
        GNext) := by rfl

/-- Scalar AdaSVRG inner-loop trajectory initialized at `(w, 0)`. -/
def adaSVRGInnerScalar {d n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin m → Fin n) :
    ℕ → EuclideanSpace ℝ (Fin d) × ℝ
  | 0 => (w, 0)
  | t + 1 =>
    let st := adaSVRGInnerScalar X g η w ω t
    if h : t < m then scalarAdaStep X η st (svrgGrad g w st.1 (ω ⟨t, h⟩)) else st

@[simp]
theorem adaSVRGInnerScalar_zero {d n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin m → Fin n) :
    adaSVRGInnerScalar X g η w ω 0 = (w, 0) := by rfl

theorem adaSVRGInnerScalar_succ_of_lt {d n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin m → Fin n) {t : ℕ} (ht : t < m) :
    adaSVRGInnerScalar X g η w ω (t + 1) =
      scalarAdaStep X η (adaSVRGInnerScalar X g η w ω t)
        (svrgGrad g w (adaSVRGInnerScalar X g η w ω t).1 (ω ⟨t, ht⟩)) := by
  rw [adaSVRGInnerScalar]; exact dite_eq_left ht

/-- Matrix/diagonal AdaSVRG inner-loop trajectory initialized at `(w, δ • 1)`. -/
def adaSVRGInnerMatrix {d n m : ℕ} (full : Bool) (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η δ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin m → Fin n) :
    ℕ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ
  | 0 => (w, δ • 1)
  | t + 1 =>
    let st := adaSVRGInnerMatrix full X g η δ w ω t
    if h : t < m then matrixAdaStep full X η st (svrgGrad g w st.1 (ω ⟨t, h⟩)) else st

@[simp]
theorem adaSVRGInnerMatrix_zero {d n m : ℕ} (full : Bool) (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η δ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin m → Fin n) :
    adaSVRGInnerMatrix full X g η δ w ω 0 = (w, δ • 1) := by rfl

theorem adaSVRGInnerMatrix_succ_of_lt {d n m : ℕ} (full : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η δ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin m → Fin n) {t : ℕ} (ht : t < m) :
    adaSVRGInnerMatrix full X g η δ w ω (t + 1) =
      matrixAdaStep full X η (adaSVRGInnerMatrix full X g η δ w ω t)
        (svrgGrad g w (adaSVRGInnerMatrix full X g η δ w ω t).1 (ω ⟨t, ht⟩)) := by
  rw [adaSVRGInnerMatrix]; exact dite_eq_left ht

/-- Unified single outer-loop map `w_k ↦ w_{k+1} = (1 / m) ∑_{t=0}^{m-1} x_t` (`w` if `m = 0`). -/
def adaSVRGOuter {d n m : ℕ} (v : AdaVariant) (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η δ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin m → Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  if m = 0 then w else
    match v with
    | .scalar => (m : ℝ)⁻¹ • ∑ t : Fin m, (adaSVRGInnerScalar X g η w ω t.1).1
    | .diag => (m : ℝ)⁻¹ • ∑ t : Fin m, (adaSVRGInnerMatrix false X g η δ w ω t.1).1
    | .full => (m : ℝ)⁻¹ • ∑ t : Fin m, (adaSVRGInnerMatrix true X g η δ w ω t.1).1

/-- Defining formula for `adaSVRGOuter`. -/
theorem adaSVRGOuter_def {d n m : ℕ} (v : AdaVariant) (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η δ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin m → Fin n) :
    adaSVRGOuter v X g η δ w ω =
      if m = 0 then w else
        match v with
        | .scalar => (m : ℝ)⁻¹ • ∑ t : Fin m, (adaSVRGInnerScalar X g η w ω t.1).1
        | .diag => (m : ℝ)⁻¹ • ∑ t : Fin m, (adaSVRGInnerMatrix false X g η δ w ω t.1).1
        | .full => (m : ℝ)⁻¹ • ∑ t : Fin m, (adaSVRGInnerMatrix true X g η δ w ω t.1).1 := by
  rfl

@[simp]
theorem adaSVRGOuter_zero_inner {d n : ℕ} (v : AdaVariant) (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η δ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin 0 → Fin n) :
    adaSVRGOuter v X g η δ w ω = w := by
  simp [adaSVRGOuter_def]

/-- Outer-loop snapshot sequence `w_0, w_1, ..., w_K` of AdaSVRG (`alg:adasvrg`,
`alg:adasvrg-general`). -/
def adaSVRGOuterSeq {d n K m : ℕ} (v : AdaVariant) (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (δ : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin K → Fin m → Fin n) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | k + 1 =>
    let wk := adaSVRGOuterSeq v X g η δ w₀ ω k
    if h : k < K then adaSVRGOuter v X g (η k) δ wk (ω ⟨k, h⟩) else wk

@[simp]
theorem adaSVRGOuterSeq_zero {d n K m : ℕ} (v : AdaVariant) (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (δ : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin K → Fin m → Fin n) :
    adaSVRGOuterSeq v X g η δ w₀ ω 0 = w₀ := by rfl

theorem adaSVRGOuterSeq_succ_of_lt {d n K m : ℕ} (v : AdaVariant)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (δ : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin K → Fin m → Fin n)
    {k : ℕ} (hk : k < K) :
    adaSVRGOuterSeq v X g η δ w₀ ω (k + 1) =
      adaSVRGOuter v X g (η k) δ (adaSVRGOuterSeq v X g η δ w₀ ω k) (ω ⟨k, hk⟩) := by
  rw [adaSVRGOuterSeq]; exact dite_eq_left hk

/-- Final averaged output `w̄_K = (1 / K) ∑_{k=1}^K w_k` of AdaSVRG. -/
def adaSVRGAvg {d n K m : ℕ} (v : AdaVariant) (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (δ : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin K → Fin m → Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  (K : ℝ)⁻¹ • ∑ k : Fin K, adaSVRGOuterSeq v X g η δ w₀ ω (k.1 + 1)

/-- Defining formula for `adaSVRGAvg`. -/
theorem adaSVRGAvg_def {d n K m : ℕ} (v : AdaVariant) (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (δ : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin K → Fin m → Fin n) :
    adaSVRGAvg v X g η δ w₀ ω =
      (K : ℝ)⁻¹ • ∑ k : Fin K, adaSVRGOuterSeq v X g η δ w₀ ω (k.1 + 1) := by rfl

/-! ### Multi-Stage AdaSVRG (`alg:ms-adasvrg`) -/

/-- Stage-`i` (0-indexed for paper stage `i + 1 ≥ 1`) inner-loop length `m^{i+1} = 2^{i+2}`. -/
def multiStageInnerLen (i : ℕ) : ℕ := 2 ^ (i + 2)

/-- Defining formula for `multiStageInnerLen`. -/
theorem multiStageInnerLen_def (i : ℕ) : multiStageInnerLen i = 2 ^ (i + 2) := by rfl

/-- Stage count `I = ⌈log_2(1 / ε)⌉₊` for multi-stage AdaSVRG. -/
def multiStageHorizon (ε : ℝ) : ℕ := Nat.ceil (Real.log (1 / ε) / Real.log 2)

/-- Defining formula for `multiStageHorizon`. -/
theorem multiStageHorizon_def (ε : ℝ) :
    multiStageHorizon ε = Nat.ceil (Real.log (1 / ε) / Real.log 2) := by rfl

/-- Multi-stage AdaSVRG stage sequence `w̄^0, w̄^1, ..., w̄^I` (`alg:ms-adasvrg`). -/
def multiStageSeq {d n K I : ℕ} (v : AdaVariant) (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℕ → ℝ) (δ : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ω : (i : Fin I) → Fin K → Fin (multiStageInnerLen i.1) → Fin n) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | i + 1 =>
    let prev := multiStageSeq v X g η δ w₀ ω i
    if h : i < I then adaSVRGAvg v X g (η i) δ prev (ω ⟨i, h⟩) else prev

@[simp]
theorem multiStageSeq_zero {d n K I : ℕ} (v : AdaVariant) (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℕ → ℝ) (δ : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ω : (i : Fin I) → Fin K → Fin (multiStageInnerLen i.1) → Fin n) :
    multiStageSeq v X g η δ w₀ ω 0 = w₀ := by rfl

theorem multiStageSeq_succ_of_lt {d n K I : ℕ} (v : AdaVariant)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℕ → ℝ) (δ : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ω : (i : Fin I) → Fin K → Fin (multiStageInnerLen i.1) → Fin n) {i : ℕ} (hi : i < I) :
    multiStageSeq v X g η δ w₀ ω (i + 1) =
      adaSVRGAvg v X g (η i) δ (multiStageSeq v X g η δ w₀ ω i) (ω ⟨i, hi⟩) := by
  rw [multiStageSeq]; exact dite_eq_left hi

/-- Final output `w̄^I` of multi-stage AdaSVRG (`alg:ms-adasvrg`). -/
def multiStageAdaSVRG {d n K I : ℕ} (v : AdaVariant) (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℕ → ℝ) (δ : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ω : (i : Fin I) → Fin K → Fin (multiStageInnerLen i.1) → Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  multiStageSeq v X g η δ w₀ ω I

/-- Defining formula for `multiStageAdaSVRG`. -/
theorem multiStageAdaSVRG_def {d n K I : ℕ} (v : AdaVariant)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℕ → ℝ) (δ : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ω : (i : Fin I) → Fin K → Fin (multiStageInnerLen i.1) → Fin n) :
    multiStageAdaSVRG v X g η δ w₀ ω = multiStageSeq v X g η δ w₀ ω I := by rfl

/-- Total gradient oracle evaluations across `I` stages with `K` outer loops and
`m^i = multiStageInnerLen i` inner iterations (`∑_{i=0}^{I-1} K * (n + 2 * m^i)`). -/
def multiStageGradCalls (n K I : ℕ) : ℕ :=
  ∑ i : Fin I, K * (n + 2 * multiStageInnerLen i.1)

/-- Defining formula for `multiStageGradCalls`. -/
theorem multiStageGradCalls_def (n K I : ℕ) :
    multiStageGradCalls n K I = ∑ i : Fin I, K * (n + 2 * multiStageInnerLen i.1) := by rfl

/-! ### Uniform Probability Measure and Adaptive-Size Markov Expectation -/

/-- Uniform probability measure on a finite sample tape `α`. -/
def unifMeasure (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  ((Fintype.card α : ℝ≥0∞))⁻¹ • Measure.count

/-- Defining formula for `unifMeasure`. -/
theorem unifMeasure_def (α : Type*) [Fintype α] [MeasurableSpace α] :
    unifMeasure α = ((Fintype.card α : ℝ≥0∞))⁻¹ • Measure.count := by rfl

theorem isProbabilityMeasure_unifMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] :
    IsProbabilityMeasure (unifMeasure α) := by
  refine ⟨?_⟩
  rw [unifMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

theorem integral_unifMeasure_eq_avg {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (φ : α → ℝ) :
    ∫ ω, φ ω ∂(unifMeasure α) = (Fintype.card α : ℝ)⁻¹ * ∑ ω : α, φ ω := by
  rw [unifMeasure_def, integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- State-dependent inner-loop length `⌈ν / (f w - f*)⌉₊` (or `0` if `f w ≤ f*`). -/
def adaSVRGAdaptiveInnerLen {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar ν : ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℕ :=
  if fStar < f w then Nat.ceil (ν / (f w - fStar)) else 0

/-- Defining formula for `adaSVRGAdaptiveInnerLen`. -/
theorem adaSVRGAdaptiveInnerLen_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar ν : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    adaSVRGAdaptiveInnerLen f fStar ν w =
      if fStar < f w then Nat.ceil (ν / (f w - fStar)) else 0 := by rfl

/-- Iterated conditional expectation `E[φ(w_K) | w_0 = w]` for AdaSVRG with adaptive-sized
inner loops (`thm:adasvrg-at` case b2). -/
def adaSVRGAdaptiveExpectation {d n : ℕ} (v : AdaVariant)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (δ : ℝ) (mOf : EuclideanSpace ℝ (Fin d) → ℕ)
    (k₀ : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℕ → EuclideanSpace ℝ (Fin d) → ℝ
  | 0, w => φ w
  | K + 1, w =>
    ∫ ω : Fin (mOf w) → Fin n,
      adaSVRGAdaptiveExpectation v X g η δ mOf (k₀ + 1) φ K
        (adaSVRGOuter v X g (η k₀) δ w ω) ∂(unifMeasure (Fin (mOf w) → Fin n))

@[simp]
theorem adaSVRGAdaptiveExpectation_zero {d n : ℕ} (v : AdaVariant)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (δ : ℝ) (mOf : EuclideanSpace ℝ (Fin d) → ℕ)
    (k₀ : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    adaSVRGAdaptiveExpectation v X g η δ mOf k₀ φ 0 w = φ w := by rfl

theorem adaSVRGAdaptiveExpectation_succ {d n : ℕ} (v : AdaVariant)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (δ : ℝ) (mOf : EuclideanSpace ℝ (Fin d) → ℕ)
    (k₀ : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    adaSVRGAdaptiveExpectation v X g η δ mOf k₀ φ (K + 1) w =
      ∫ ω : Fin (mOf w) → Fin n,
        adaSVRGAdaptiveExpectation v X g η δ mOf (k₀ + 1) φ K
          (adaSVRGOuter v X g (η k₀) δ w ω)
          ∂(unifMeasure (Fin (mOf w) → Fin n)) := by rfl

/-! ### Pure AdaGrad, Adaptive Termination Heuristic (`alg:adasvrg-at-test`),
and Hybrid (`alg:hybrid`) -/

/-- Pure scalar AdaGrad trajectory initialized at `(x₀, 0)` (`thm:phase_trns`). -/
def adaGradInnerScalar {d n T : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin T → Fin n) :
    ℕ → EuclideanSpace ℝ (Fin d) × ℝ
  | 0 => (x₀, 0)
  | t + 1 =>
    let st := adaGradInnerScalar X g η x₀ ω t
    if h : t < T then scalarAdaStep X η st (g (ω ⟨t, h⟩) st.1) else st

@[simp]
theorem adaGradInnerScalar_zero {d n T : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin T → Fin n) :
    adaGradInnerScalar X g η x₀ ω 0 = (x₀, 0) := by rfl

theorem adaGradInnerScalar_succ_of_lt {d n T : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin T → Fin n) {t : ℕ} (ht : t < T) :
    adaGradInnerScalar X g η x₀ ω (t + 1) =
      scalarAdaStep X η (adaGradInnerScalar X g η x₀ ω t)
        (g (ω ⟨t, ht⟩) (adaGradInnerScalar X g η x₀ ω t).1) := by
  rw [adaGradInnerScalar]; exact dite_eq_left ht

/-- Pure scalar AdaGrad trajectory with per-step schedule `η : ℕ → ℝ`, initialized at `(x₀, 0)`
(`alg:hybrid`). -/
def adaGradInnerScalarSeq {d n T : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin T → Fin n) :
    ℕ → EuclideanSpace ℝ (Fin d) × ℝ
  | 0 => (x₀, 0)
  | t + 1 =>
    let st := adaGradInnerScalarSeq X g η x₀ ω t
    if h : t < T then scalarAdaStep X (η t) st (g (ω ⟨t, h⟩) st.1) else st

@[simp]
theorem adaGradInnerScalarSeq_zero {d n T : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin T → Fin n) :
    adaGradInnerScalarSeq X g η x₀ ω 0 = (x₀, 0) := by rfl

theorem adaGradInnerScalarSeq_succ_of_lt {d n T : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin T → Fin n) {t : ℕ} (ht : t < T) :
    adaGradInnerScalarSeq X g η x₀ ω (t + 1) =
      scalarAdaStep X (η t) (adaGradInnerScalarSeq X g η x₀ ω t)
        (g (ω ⟨t, ht⟩) (adaGradInnerScalarSeq X g η x₀ ω t).1) := by
  rw [adaGradInnerScalarSeq]; exact dite_eq_left ht

/-- Pure matrix/diagonal AdaGrad trajectory initialized at `(x₀, δ • 1)`
(`thm:phase_trns-general`). -/
def adaGradInnerMatrix {d n T : ℕ} (full : Bool) (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin T → Fin n) :
    ℕ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ
  | 0 => (x₀, δ • 1)
  | t + 1 =>
    let st := adaGradInnerMatrix full X g η δ x₀ ω t
    if h : t < T then matrixAdaStep full X η st (g (ω ⟨t, h⟩) st.1) else st

@[simp]
theorem adaGradInnerMatrix_zero {d n T : ℕ} (full : Bool) (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin T → Fin n) :
    adaGradInnerMatrix full X g η δ x₀ ω 0 = (x₀, δ • 1) := by rfl

theorem adaGradInnerMatrix_succ_of_lt {d n T : ℕ} (full : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin T → Fin n) {t : ℕ} (ht : t < T) :
    adaGradInnerMatrix full X g η δ x₀ ω (t + 1) =
      matrixAdaStep full X η (adaGradInnerMatrix full X g η δ x₀ ω t)
        (g (ω ⟨t, ht⟩) (adaGradInnerMatrix full X g η δ x₀ ω t).1) := by
  rw [adaGradInnerMatrix]; exact dite_eq_left ht

/-- Adaptive-termination diagnostic ratio `R = (‖G_t‖_*^2 - ‖G_{t/2}‖_*^2) / ‖G_{t/2}‖_*^2`. -/
def adaTermRatio (normSqHalf normSqCurr : ℝ) : ℝ :=
  (normSqCurr - normSqHalf) / normSqHalf

/-- Defining formula for `adaTermRatio`. -/
theorem adaTermRatio_def (normSqHalf normSqCurr : ℝ) :
    adaTermRatio normSqHalf normSqCurr = (normSqCurr - normSqHalf) / normSqHalf := by rfl

/-- First inner step `t ∈ [1, M]` (after burn-in `t ≥ n`, `t % 2 = 0`) triggering the adaptive
termination test `R ≥ θ` in `alg:adasvrg-at-test`, defaulting to `M` if never triggered. -/
def adaSVRGStopTime {d n M : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η θ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin M → Fin n) : ℕ :=
  let traj := adaSVRGInnerScalar X g η w ω
  let _inst := Classical.propDecidable
  let candidates := (Finset.Icc 1 M).filter fun t ↦
    1 ≤ t ∧ t % 2 = 0 ∧ n ≤ t ∧ θ ≤ adaTermRatio (traj (t / 2)).2 (traj t).2
  if h : candidates.Nonempty then candidates.min' h else M

/-- Defining formula for `adaSVRGStopTime`. -/
theorem adaSVRGStopTime_def {d n M : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η θ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin M → Fin n) :
    adaSVRGStopTime X g η θ w ω =
      let traj := adaSVRGInnerScalar X g η w ω
      let _inst := Classical.propDecidable
      let candidates := (Finset.Icc 1 M).filter fun t ↦
        1 ≤ t ∧ t % 2 = 0 ∧ n ≤ t ∧ θ ≤ adaTermRatio (traj (t / 2)).2 (traj t).2
      if h : candidates.Nonempty then candidates.min' h else M := by rfl

/-- Outer-loop step of AdaSVRG with adaptive termination test (`alg:adasvrg-at-test`). -/
def adaSVRGAdaptiveTermOuter {d n M : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η θ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin M → Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  let mStop := adaSVRGStopTime X g η θ w ω
  if mStop = 0 then w else
    (mStop : ℝ)⁻¹ • ∑ t : Fin mStop, (adaSVRGInnerScalar X g η w ω t.1).1

/-- Defining formula for `adaSVRGAdaptiveTermOuter`. -/
theorem adaSVRGAdaptiveTermOuter_def {d n M : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η θ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin M → Fin n) :
    adaSVRGAdaptiveTermOuter X g η θ w ω =
      let mStop := adaSVRGStopTime X g η θ w ω
      if mStop = 0 then w else
        (mStop : ℝ)⁻¹ • ∑ t : Fin mStop, (adaSVRGInnerScalar X g η w ω t.1).1 := by rfl

/-- AdaSVRG with adaptive termination test (`alg:adasvrg-at-test`), returning `w_K`. -/
def adaSVRGAdaptiveTerm {d n K M : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (θ : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin K → Fin M → Fin n) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | k + 1 =>
    let wk := adaSVRGAdaptiveTerm X g η θ w₀ ω k
    if h : k < K then adaSVRGAdaptiveTermOuter X g (η k) θ wk (ω ⟨k, h⟩) else wk

@[simp]
theorem adaSVRGAdaptiveTerm_zero {d n K M : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (θ : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin K → Fin M → Fin n) :
    adaSVRGAdaptiveTerm X g η θ w₀ ω 0 = w₀ := by rfl

theorem adaSVRGAdaptiveTerm_succ_of_lt {d n K M : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (θ : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin K → Fin M → Fin n)
    {k : ℕ} (hk : k < K) :
    adaSVRGAdaptiveTerm X g η θ w₀ ω (k + 1) =
      adaSVRGAdaptiveTermOuter X g (η k) θ (adaSVRGAdaptiveTerm X g η θ w₀ ω k)
        (ω ⟨k, hk⟩) := by
  rw [adaSVRGAdaptiveTerm]; exact dite_eq_left hk

/-- First Phase-1 AdaGrad step `t ∈ [1, T]` triggering the switching test (`t % 2 = 0`, `2n ≤ t`,
`R ≥ θ`) in `alg:hybrid`, defaulting to `T` if never triggered. -/
def hybridSwitchTime {d n T : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η₁ : ℕ → ℝ) (θ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (ω₁ : Fin T → Fin n) : ℕ :=
  let traj := adaGradInnerScalarSeq X g η₁ x₁ ω₁
  let _inst := Classical.propDecidable
  let candidates := (Finset.Icc 1 T).filter fun t ↦
    1 ≤ t ∧ t % 2 = 0 ∧ 2 * n ≤ t ∧ θ ≤ adaTermRatio (traj (t / 2)).2 (traj t).2
  if h : candidates.Nonempty then candidates.min' h else T

/-- Defining formula for `hybridSwitchTime`. -/
theorem hybridSwitchTime_def {d n T : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η₁ : ℕ → ℝ) (θ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (ω₁ : Fin T → Fin n) :
    hybridSwitchTime X g η₁ θ x₁ ω₁ =
      let traj := adaGradInnerScalarSeq X g η₁ x₁ ω₁
      let _inst := Classical.propDecidable
      let candidates := (Finset.Icc 1 T).filter fun t ↦
        1 ≤ t ∧ t % 2 = 0 ∧ 2 * n ≤ t ∧ θ ≤ adaTermRatio (traj (t / 2)).2 (traj t).2
      if h : candidates.Nonempty then candidates.min' h else T := by rfl

/-- Hybrid AdaGrad-AdaSVRG (`alg:hybrid`): runs Phase 1 AdaGrad with per-step schedule `η₁`
until `tStop := hybridSwitchTime`, passing the pre-update iterate `x_t` (`(traj (tStop - 1)).1`)
upon early termination (or `(traj T).1` if never triggered) to `adaSVRGAdaptiveTerm` for
`⌊(T - tStop) / n⌋` outer loops. -/
def hybridAdaGradAdaSVRG {d n T M : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η₁ η₂ : ℕ → ℝ) (θ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (ω₁ : Fin T → Fin n)
    (ω₂ : Fin ((T - hybridSwitchTime X g η₁ θ x₁ ω₁) / n) → Fin M → Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  let traj := adaGradInnerScalarSeq X g η₁ x₁ ω₁
  let _inst := Classical.propDecidable
  let candidates := (Finset.Icc 1 T).filter fun t ↦
    1 ≤ t ∧ t % 2 = 0 ∧ 2 * n ≤ t ∧ θ ≤ adaTermRatio (traj (t / 2)).2 (traj t).2
  let tStop := hybridSwitchTime X g η₁ θ x₁ ω₁
  let xSwitch := if candidates.Nonempty then (traj (tStop - 1)).1 else (traj T).1
  let K := (T - tStop) / n
  adaSVRGAdaptiveTerm X g η₂ θ xSwitch ω₂ K

/-- Defining formula for `hybridAdaGradAdaSVRG`. -/
theorem hybridAdaGradAdaSVRG_def {d n T M : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η₁ η₂ : ℕ → ℝ) (θ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (ω₁ : Fin T → Fin n)
    (ω₂ : Fin ((T - hybridSwitchTime X g η₁ θ x₁ ω₁) / n) → Fin M → Fin n) :
    hybridAdaGradAdaSVRG X g η₁ η₂ θ x₁ ω₁ ω₂ =
      let traj := adaGradInnerScalarSeq X g η₁ x₁ ω₁
      let _inst := Classical.propDecidable
      let candidates := (Finset.Icc 1 T).filter fun t ↦
        1 ≤ t ∧ t % 2 = 0 ∧ 2 * n ≤ t ∧ θ ≤ adaTermRatio (traj (t / 2)).2 (traj t).2
      let tStop := hybridSwitchTime X g η₁ θ x₁ ω₁
      let xSwitch := if candidates.Nonempty then (traj (tStop - 1)).1 else (traj T).1
      let K := (T - tStop) / n
      adaSVRGAdaptiveTerm X g η₂ θ xSwitch ω₂ K := by rfl

/-! ### Prefix Conditioning and Finite Jensen Helpers -/

/-- Uniform expectation of `F (S σ) (σ j)` when `S σ` does not depend on coordinate `j`. -/
theorem integral_unifMeasure_step_eq {β : Type*} [Fintype β] [Nonempty β]
    {m : ℕ} {α : Type*} [MeasurableSpace (Fin m → β)] [MeasurableSingletonClass (Fin m → β)]
    (S : (Fin m → β) → α) (j : Fin m)
    (hS : ∀ σ i, S (Function.update σ j i) = S σ) (F : α → β → ℝ) :
    ∫ σ, F (S σ) (σ j) ∂(unifMeasure (Fin m → β)) =
      ∫ σ, ((Fintype.card β : ℝ)⁻¹ * ∑ i : β, F (S σ) i) ∂(unifMeasure (Fin m → β)) := by
  have hb_pos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.2 Fintype.card_pos
  rw [integral_unifMeasure_eq_avg, integral_unifMeasure_eq_avg]
  congr 1
  have hinv : ∀ p : (Fin m → β) × β,
      (Function.update (Function.update p.1 j p.2) j (p.1 j),
        Function.update p.1 j p.2 j) = p :=
    fun ⟨σ, i⟩ ↦ Prod.ext (by ext k; by_cases hk : k = j <;> simp [hk]) (by simp)
  let e : (Fin m → β) × β ≃ (Fin m → β) × β :=
    ⟨fun p ↦ (Function.update p.1 j p.2, p.1 j),
      fun p ↦ (Function.update p.1 j p.2, p.1 j), hinv, hinv⟩
  have hsum : ∑ σ : Fin m → β, ∑ i : β, F (S σ) i =
      (Fintype.card β : ℝ) * ∑ σ : Fin m → β, F (S σ) (σ j) := calc
    ∑ σ, ∑ i, F (S σ) i
      = ∑ p : (Fin m → β) × β, F (S p.1) p.2 :=
          (Fintype.sum_prod_type (fun p : (Fin m → β) × β ↦ F (S p.1) p.2)).symm
    _ = ∑ p : (Fin m → β) × β, F (S (e p).1) ((e p).1 j) := by
          refine Finset.sum_congr rfl fun ⟨σ, i⟩ _ ↦ ?_
          change F (S σ) i = F (S (Function.update σ j i)) (Function.update σ j i j)
          rw [Function.update_self, hS σ i]
    _ = ∑ p : (Fin m → β) × β, F (S p.1) (p.1 j) :=
          Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = ∑ σ : Fin m → β, ∑ _i : β, F (S σ) (σ j) := Fintype.sum_prod_type _
    _ = (Fintype.card β : ℝ) * ∑ σ : Fin m → β, F (S σ) (σ j) := by
          simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← Finset.mul_sum, hsum]; field_simp [hb_pos.ne']

/-- Coordinate-update invariance of `adaSVRGInnerScalar` up to step `j.1`. -/
theorem adaSVRGInnerScalar_update_of_le {d n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin m → Fin n) (j : Fin m) (i : Fin n) :
    ∀ r : ℕ, r ≤ j.1 →
      adaSVRGInnerScalar X g η w (Function.update ω j i) r =
        adaSVRGInnerScalar X g η w ω r := by
  intro r; induction r with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have htm : t < m := lt_of_lt_of_le (by omega) j.2.le
    have htj : (⟨t, htm⟩ : Fin m) ≠ j := fun h ↦ by
      have : t = j.1 := congrArg Fin.val h; omega
    rw [adaSVRGInnerScalar_succ_of_lt _ _ _ _ _ htm,
      adaSVRGInnerScalar_succ_of_lt _ _ _ _ _ htm,
      ih (by omega), Function.update_of_ne htj]

/-- Coordinate-update invariance of `adaSVRGInnerMatrix` up to step `j.1`. -/
theorem adaSVRGInnerMatrix_update_of_le {d n m : ℕ} (full : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η δ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin m → Fin n) (j : Fin m) (i : Fin n) :
    ∀ r : ℕ, r ≤ j.1 →
      adaSVRGInnerMatrix full X g η δ w (Function.update ω j i) r =
        adaSVRGInnerMatrix full X g η δ w ω r := by
  intro r; induction r with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have htm : t < m := lt_of_lt_of_le (by omega) j.2.le
    have htj : (⟨t, htm⟩ : Fin m) ≠ j := fun h ↦ by
      have : t = j.1 := congrArg Fin.val h; omega
    rw [adaSVRGInnerMatrix_succ_of_lt _ _ _ _ _ _ _ htm,
      adaSVRGInnerMatrix_succ_of_lt _ _ _ _ _ _ _ htm,
      ih (by omega), Function.update_of_ne htj]

/-- Coordinate-update invariance of `adaGradInnerScalar` up to step `j.1`. -/
theorem adaGradInnerScalar_update_of_le {d n T : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin T → Fin n) (j : Fin T) (i : Fin n) :
    ∀ r : ℕ, r ≤ j.1 →
      adaGradInnerScalar X g η x₀ (Function.update ω j i) r =
        adaGradInnerScalar X g η x₀ ω r := by
  intro r; induction r with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have htT : t < T := lt_of_lt_of_le (by omega) j.2.le
    have htj : (⟨t, htT⟩ : Fin T) ≠ j := fun h ↦ by
      have : t = j.1 := congrArg Fin.val h; omega
    rw [adaGradInnerScalar_succ_of_lt _ _ _ _ _ htT,
      adaGradInnerScalar_succ_of_lt _ _ _ _ _ htT,
      ih (by omega), Function.update_of_ne htj]

/-- Coordinate-update invariance of `adaGradInnerMatrix` up to step `j.1`. -/
theorem adaGradInnerMatrix_update_of_le {d n T : ℕ} (full : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin T → Fin n) (j : Fin T) (i : Fin n) :
    ∀ r : ℕ, r ≤ j.1 →
      adaGradInnerMatrix full X g η δ x₀ (Function.update ω j i) r =
        adaGradInnerMatrix full X g η δ x₀ ω r := by
  intro r; induction r with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have htT : t < T := lt_of_lt_of_le (by omega) j.2.le
    have htj : (⟨t, htT⟩ : Fin T) ≠ j := fun h ↦ by
      have : t = j.1 := congrArg Fin.val h; omega
    rw [adaGradInnerMatrix_succ_of_lt _ _ _ _ _ _ _ htT,
      adaGradInnerMatrix_succ_of_lt _ _ _ _ _ _ _ htT,
      ih (by omega), Function.update_of_ne htj]

/-- Coordinate-update invariance of `adaSVRGOuterSeq` up to outer step `j.1`. -/
theorem adaSVRGOuterSeq_update_of_le {d n K m : ℕ} (v : AdaVariant)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (δ : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (ω : Fin K → Fin m → Fin n)
    (j : Fin K) (ω' : Fin m → Fin n) :
    ∀ r : ℕ, r ≤ j.1 →
      adaSVRGOuterSeq v X g η δ w₀ (Function.update ω j ω') r =
        adaSVRGOuterSeq v X g η δ w₀ ω r := by
  intro r; induction r with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hkK : k < K := lt_of_lt_of_le (by omega) j.2.le
    have hkj : (⟨k, hkK⟩ : Fin K) ≠ j := fun h ↦ by
      have : k = j.1 := congrArg Fin.val h; omega
    rw [adaSVRGOuterSeq_succ_of_lt _ _ _ _ _ _ _ hkK,
      adaSVRGOuterSeq_succ_of_lt _ _ _ _ _ _ _ hkK,
      ih (by omega), Function.update_of_ne hkj]

/-- Jensen's inequality for `Real.sqrt` on a nonempty finite uniform probability space. -/
theorem integral_sqrt_le_sqrt_integral {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {Z : α → ℝ} (hZ : ∀ ω, 0 ≤ Z ω) :
    ∫ ω, Real.sqrt (Z ω) ∂(unifMeasure α) ≤
      Real.sqrt (∫ ω, Z ω ∂(unifMeasure α)) := by
  rw [integral_unifMeasure_eq_avg, integral_unifMeasure_eq_avg]
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun _ ↦ (1 : ℝ)) (fun ω ↦ Real.sqrt (Z ω))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hsq : ∑ ω : α, Real.sqrt (Z ω) ^ 2 = ∑ ω : α, Z ω :=
    Finset.sum_congr rfl fun ω _ ↦ Real.sq_sqrt (hZ ω)
  rw [hsq] at hcs
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos hcard)]
  refine hcs.trans_eq ?_
  field_simp [hcard.ne']

/-- Jensen's inequality for a convex function on a nonempty finite uniform average. -/
theorem convexOn_avg_le {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ} (hm : 0 < m)
    {f : E → ℝ} (hf : ConvexOn ℝ univ f) (x : Fin m → E) :
    f ((m : ℝ)⁻¹ • ∑ t : Fin m, x t) ≤ (m : ℝ)⁻¹ * ∑ t : Fin m, f (x t) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hw₀ : ∀ t ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ (m : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.2 hm_pos.le
  have hw₁ : ∑ _t ∈ (Finset.univ : Finset (Fin m)), (m : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hm_pos.ne']
  have hmem : ∀ t ∈ (Finset.univ : Finset (Fin m)), x t ∈ (univ : Set E) := fun _ _ ↦ trivial
  have hle := hf.map_sum_le hw₀ hw₁ hmem
  simpa [Finset.centerMass, smul_eq_mul, Finset.smul_sum, Finset.mul_sum, hw₁] using hle

end Papers.arxiv_2102_09645
