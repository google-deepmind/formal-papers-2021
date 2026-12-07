module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Black, Philipp Schulze, Benjamin
   Unger, "Decomposition of flow data via gradient-based transport optimization",
   arXiv:2107.03481 (v1), https://arxiv.org/abs/2107.03481. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_03481.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Space-Time Discretization, Clustered Ansatz, and Burgers' Equation

Formalization of Section 4 (time discretization, spatial discretization, and space-time discrete
gradients) and Section 5 (clustered approximation ansatz and the Cole–Hopf analytical solution to
viscous Burgers' equation) of Black–Schulze–Unger (`arXiv:2107.03481v2`).

## Main declarations

- `innerProdCoeff`, `innerProdPath`, `innerProdMode`: pointwise inner product quantities `v_i`,
  `ξ_i`, `μ_i` and time-evaluated variants (`innerProdCoeffAt`, `innerProdPathAt`,
  `innerProdModeAt`), with integral formulas for `dirDerivCoeff`, `dirDerivPath`, `dirDerivMode`.
- `timeWeightMatrix`, `timeDiscreteCoeffVec`, `timeDiscretePathVec`, `timeDiscreteModeVec`:
  Kronecker time discretization `(I_r ⊗ W)` and exact sum representations
  (`timeDiscreteCoeffDeriv_eq`, `timeDiscretePathDeriv_eq`, `timeDiscreteModeDeriv_eq`).
- `spatialMassMatrix`, `spatialDerivCouplingMatrix`, `spatialDataMassMatrix`,
  `spatialDataDerivMatrix`: path-dependent spatial inner-product matrices `M_{i,j}`, `N_{i,j}`,
  `F_i`, `G_i`.
- `spatialApproxCoeff`, `spatialApproxPath`, `spatialApproxPathPaper`, `spatialApproxMode`:
  spatially discretized inner products with exact representation theorems
  (`spatialApproxCoeff_eq_innerProdCoeff`, `spatialApproxPath_eq_innerProdPath`,
  `spatialApproxMode_eq_innerProdMode`) and block-diagonal space-time gradient `ℳ`.
- `clusteredApprox`, `clusteredApproxAt`: clustered transformation ansatz and equivalence with
  `betaMap` when each frame carries one mode.
- `burgersSolution`, `burgersSolution_solves_pde`: analytical viscous Burgers' solution verified
  via the Cole–Hopf heat-equation reduction.

## Source correspondence

- Compiled source `BlaSU21c.tex` (`arXiv:2107.03481v2`): Section 4 (`sec:discretization`,
  L578–695), equations `eqn:innerProductQuantities`, `eqn:variationCoefficientTimeDiscrete`,
  `eqn:variationPathTimeDiscrete`, `eqn:variationModeTimeDiscrete`,
  `eqn:pathDependentInnerProducts` (`M_{i,j}, N_{i,j}, F_i, G_i ∈ ℝ^{n × n}` indexed over `Fin n`);
  Section 5 (`sec:examples`, L732–756), equations `eqn:clusteredApproximation`, `eqn:Burgers`.

## Formalization notes

- In `BlaSU21c.tex` L681, the spatially discretized path inner product `ξ̂_i(α, p, φ)` omits the
  coefficient factor `α_j` inside the `j`-sum `∑ j, φ̂_jᵀ N_{i,j}(p_i, p_j)`. Including `α_j`
  (`spatialApproxPath`) restores exact equality with `ξ_i` (`spatialApproxPath_eq_innerProdPath`).
  The literal L681 formula omitting `α_j` is retained as `spatialApproxPathPaper` for explicit
  counterexample construction (`ErrataWitnesses.lean`).
-/

public section

namespace Papers.arxiv_2107_03481

open Filter MeasureTheory Set
open scoped Matrix Kronecker Topology

universe u v

private lemma coeFn_finset_sum_lp {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    {ι : Type*} (s : Finset ι) (g : ι → Lp E 2 μ) :
    ((∑ i ∈ s, g i : Lp E 2 μ) : ℝ → E) =ᵐ[μ] fun t ↦ ∑ i ∈ s, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero E 2 μ
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (g i) (∑ j ∈ s, g j), ih] with t ht hsum
    have ht' : (↑(g i + ∑ j ∈ s, g j) : ℝ → E) t = g i t + (↑(∑ j ∈ s, g j) : ℝ → E) t := ht
    have hsum' : (↑(∑ j ∈ s, g j) : ℝ → E) t = ∑ j ∈ s, g j t := hsum
    exact ht'.trans (congrArg (g i t + ·) hsum')

section InnerProductQuantities

variable {X : Type u} {Y : Type v}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {r : ℕ} (ι : Y →L[ℝ] X) (T_op : Fin r → ℝ → (X →L[ℝ] X))

/-- Pointwise coefficient inner-product quantity `v_i(a, q, φ)`. -/
noncomputable def innerProdCoeff (z_t : X) (a q : Fin r → ℝ) (φ : Fin r → Y) (i : Fin r) : ℝ :=
  @inner ℝ X _ ((∑ j : Fin r, a j • T_op j (q j) (ι (φ j))) - z_t) (T_op i (q i) (ι (φ i)))

/-- Unfolded definition of `innerProdCoeff`. -/
theorem innerProdCoeff_def (z_t : X) (a q : Fin r → ℝ) (φ : Fin r → Y) (i : Fin r) :
    innerProdCoeff ι T_op z_t a q φ i = @inner ℝ X _
      ((∑ j : Fin r, a j • T_op j (q j) (ι (φ j))) - z_t) (T_op i (q i) (ι (φ i))) := by rfl

/-- Pointwise path inner-product quantity `ξ_i(a, q, φ)`. -/
noncomputable def innerProdPath (z_t : X) (a q : Fin r → ℝ) (φ : Fin r → Y) (i : Fin r) : ℝ :=
  @inner ℝ X _ ((∑ j : Fin r, a j • T_op j (q j) (ι (φ j))) - z_t)
    (a i • pathDerivOp T_op ι i (φ i) (q i))

/-- Unfolded definition of `innerProdPath`. -/
theorem innerProdPath_def (z_t : X) (a q : Fin r → ℝ) (φ : Fin r → Y) (i : Fin r) :
    innerProdPath ι T_op z_t a q φ i = @inner ℝ X _
      ((∑ j : Fin r, a j • T_op j (q j) (ι (φ j))) - z_t)
      (a i • pathDerivOp T_op ι i (φ i) (q i)) := by rfl

/-- Pointwise mode inner-product quantity `μ_i(a, q, φ, h)`. -/
noncomputable def innerProdMode (z_t : X) (a q : Fin r → ℝ) (φ h : Fin r → Y) (i : Fin r) : ℝ :=
  @inner ℝ X _
    ((∑ j : Fin r, a j • T_op j (q j) (ι (φ j))) - z_t) (a i • T_op i (q i) (ι (h i)))

/-- Unfolded definition of `innerProdMode`. -/
theorem innerProdMode_def (z_t : X) (a q : Fin r → ℝ) (φ h : Fin r → Y) (i : Fin r) :
    innerProdMode ι T_op z_t a q φ h i = @inner ℝ X _
      ((∑ j : Fin r, a j • T_op j (q j) (ι (φ j))) - z_t)
      (a i • T_op i (q i) (ι (h i))) := by rfl

section

variable {T : ℝ} (hT : 0 < T) (z : DataSpace X T) (w : CombinedSpace Y r T)

/-- Time-evaluated coefficient inner-product `v_i(α(t), p(t), φ)`. -/
noncomputable def innerProdCoeffAt (i : Fin r) (t : ℝ) : ℝ :=
  innerProdCoeff ι T_op (z t) (fun j ↦ w.1 t j) (fun j ↦ pathRep hT (w.2.1 j) t)
    (fun j ↦ w.2.2 j) i

/-- Unfolded definition of `innerProdCoeffAt`. -/
theorem innerProdCoeffAt_def (i : Fin r) (t : ℝ) :
    innerProdCoeffAt ι T_op hT z w i t = innerProdCoeff ι T_op (z t) (fun j ↦ w.1 t j)
      (fun j ↦ pathRep hT (w.2.1 j) t) (fun j ↦ w.2.2 j) i := by rfl

/-- Time-evaluated path inner-product `ξ_i(α(t), p(t), φ)`. -/
noncomputable def innerProdPathAt (i : Fin r) (t : ℝ) : ℝ :=
  innerProdPath ι T_op (z t) (fun j ↦ w.1 t j) (fun j ↦ pathRep hT (w.2.1 j) t)
    (fun j ↦ w.2.2 j) i

/-- Unfolded definition of `innerProdPathAt`. -/
theorem innerProdPathAt_def (i : Fin r) (t : ℝ) :
    innerProdPathAt ι T_op hT z w i t = innerProdPath ι T_op (z t) (fun j ↦ w.1 t j)
      (fun j ↦ pathRep hT (w.2.1 j) t) (fun j ↦ w.2.2 j) i := by rfl

/-- Time-evaluated mode inner-product `μ_i(α(t), p(t), φ, h)`. -/
noncomputable def innerProdModeAt (h : ModeSpace Y r) (i : Fin r) (t : ℝ) : ℝ :=
  innerProdMode ι T_op (z t) (fun j ↦ w.1 t j) (fun j ↦ pathRep hT (w.2.1 j) t)
    (fun j ↦ w.2.2 j) (fun j ↦ h j) i

/-- Unfolded definition of `innerProdModeAt`. -/
theorem innerProdModeAt_def (h : ModeSpace Y r) (i : Fin r) (t : ℝ) :
    innerProdModeAt ι T_op hT z w h i t = innerProdMode ι T_op (z t) (fun j ↦ w.1 t j)
      (fun j ↦ pathRep hT (w.2.1 j) t) (fun j ↦ w.2.2 j) (fun j ↦ h j) i := by rfl

private lemma betaResidual_apply_ae (hL2 : TransformedModesInL2 hT ι T_op) :
    ((betaMap hT ι T_op hL2 w - z : DataSpace X T) : ℝ → X) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ (∑ j : Fin r, w.1 t j • T_op j (pathRep hT (w.2.1 j) t) (ι (w.2.2 j))) - z t := by
  have hw_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ j : Fin r, coeffComp w.1 j t = w.1 t j :=
    ae_all_iff.mpr (fun j ↦ coeffComp_apply_ae w.1 j)
  filter_upwards [Lp.coeFn_sub (betaMap hT ι T_op hL2 w) z,
    betaMap_apply_ae hT ι T_op hL2 w, hw_ae] with t hsub hbeta hw
  have hsub' : ((betaMap hT ι T_op hL2 w - z : DataSpace X T) : ℝ → X) t =
      (betaMap hT ι T_op hL2 w : ℝ → X) t - z t := hsub
  have hbeta' : (betaMap hT ι T_op hL2 w : ℝ → X) t =
      ∑ j : Fin r, coeffComp w.1 j t • T_op j (pathRep hT (w.2.1 j) t) (ι (w.2.2 j)) := hbeta
  rw [hsub', hbeta']
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hw j]

/-- Integral representation of `dirDerivCoeff` in terms of `innerProdCoeffAt`. -/
theorem dirDerivCoeff_eq_integral (hL2 : TransformedModesInL2 hT ι T_op) (d : CoeffSpace r T) :
    dirDerivCoeff hT ι T_op hL2 z w d =
      ∑ i : Fin r, ∫ t in Ioo 0 T, innerProdCoeffAt ι T_op hT z w i t * d t i := by
  rw [dirDerivCoeff_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [betaResidual_apply_ae ι T_op hT z w hL2,
    betaTerm_apply_ae hT ι T_op hL2 i (coeffComp d i) (w.2.1 i) (w.2.2 i),
    coeffComp_apply_ae d i] with t hres hterm hd
  have hterm' : (betaTerm hT ι T_op hL2 i (coeffComp d i) (w.2.1 i) (w.2.2 i) : ℝ → X) t =
      coeffComp d i t • T_op i (pathRep hT (w.2.1 i) t) (ι (w.2.2 i)) := hterm
  rw [hres, hterm', hd, real_inner_smul_right, innerProdCoeffAt_def, innerProdCoeff_def, mul_comm]

/-- Integral representation of `dirDerivMode` in terms of `innerProdModeAt`. -/
theorem dirDerivMode_eq_integral (hL2 : TransformedModesInL2 hT ι T_op) (h : ModeSpace Y r) :
    dirDerivMode hT ι T_op hL2 z w h =
      ∑ i : Fin r, ∫ t in Ioo 0 T, innerProdModeAt ι T_op hT z w h i t := by
  rw [dirDerivMode_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [betaResidual_apply_ae ι T_op hT z w hL2,
    betaTerm_apply_ae hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (h i),
    coeffComp_apply_ae w.1 i] with t hres hterm hw
  have hterm' : (betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (h i) : ℝ → X) t =
      coeffComp w.1 i t • T_op i (pathRep hT (w.2.1 i) t) (ι (h i)) := hterm
  rw [hres, hterm', hw, innerProdModeAt_def, innerProdMode_def]

end

/-- Integral representation of `dirDerivPath` in terms of `innerProdPathAt`. -/
theorem dirDerivPath_eq_integral {T : ℝ} (hT : 0 < T) (hL2 : TransformedModesInL2 hT ι T_op)
    (hD : TransformationDerivAssumption hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T) (g : PathSpace r T) :
    dirDerivPath hT ι T_op hL2 hD z w g =
      ∑ i : Fin r, ∫ t in Ioo 0 T, innerProdPathAt ι T_op hT z w i t * pathRep hT (g i) t := by
  rw [dirDerivPath_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [betaResidual_apply_ae ι T_op hT z w hL2,
    pathDerivTerm_apply_ae hT ι T_op hD i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i) (g i),
    coeffComp_apply_ae w.1 i] with t hres hterm hw
  have hterm' :
      (pathDerivTerm hT ι T_op hD i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i) (g i) : ℝ → X) t =
        (coeffComp w.1 i t * pathRep hT (g i) t) •
          pathDerivOp T_op ι i (w.2.2 i) (pathRep hT (w.2.1 i) t) := hterm
  rw [hres, hterm', hw, mul_comm (w.1 t i) (pathRep hT (g i) t), ← smul_smul,
    real_inner_smul_right, innerProdPathAt_def, innerProdPath_def, mul_comm]

end InnerProductQuantities

section TimeDiscretization

/-- Diagonal quadrature weight matrix `W = diag(w_0, ..., w_m)`. -/
def timeWeightMatrix {m : ℕ} (w : Fin (m + 1) → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.diagonal w

/-- Unfolded definition of `timeWeightMatrix`. -/
theorem timeWeightMatrix_def {m : ℕ} (w : Fin (m + 1) → ℝ) :
    timeWeightMatrix w = Matrix.diagonal w := by rfl

/-- Stack `r` vectors of length `m + 1` into a single vector indexed by `Fin r × Fin (m + 1)`. -/
def timeBlockVec {r m : ℕ} (f : Fin r → Fin (m + 1) → ℝ) : Fin r × Fin (m + 1) → ℝ :=
  fun ik ↦ f ik.1 ik.2

/-- Unfolded definition of `timeBlockVec`. -/
theorem timeBlockVec_def {r m : ℕ} (f : Fin r → Fin (m + 1) → ℝ) :
    timeBlockVec f = fun ik ↦ f ik.1 ik.2 := by rfl

@[simp]
theorem timeBlockVec_apply {r m : ℕ} (f : Fin r → Fin (m + 1) → ℝ)
    (i : Fin r) (k : Fin (m + 1)) : timeBlockVec f (i, k) = f i k := by rfl

/-- Fundamental Kronecker quadrature identity `u ⬝ᵥ ((I_r ⊗ W) *ᵥ v) = ∑ i, ∑ k, w_k u_{i,k}
v_{i,k}`. -/
theorem dotProduct_kronecker_timeWeightMatrix {r m : ℕ} (w : Fin (m + 1) → ℝ)
    (u v : Fin r × Fin (m + 1) → ℝ) :
    u ⬝ᵥ (((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ timeWeightMatrix w) *ᵥ v) =
      ∑ i : Fin r, ∑ k : Fin (m + 1), w k * u (i, k) * v (i, k) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum : (∑ j : Fin r, ∑ l : Fin (m + 1),
      ((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ timeWeightMatrix w) (i, k) (j, l) * v (j, l)) =
      w k * v (i, k) := by
    rw [Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ i) h)]
    · rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [timeWeightMatrix_def, hlk.symm])
        (fun h ↦ absurd (Finset.mem_univ k) h)]
      simp [timeWeightMatrix_def]
    · intro j _ hji; exact Finset.sum_eq_zero fun l _ ↦ by simp [hji.symm]
  rw [hsum]; ring

variable {X : Type u} {Y : Type v}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {r m : ℕ} (ι : Y →L[ℝ] X) (T_op : Fin r → ℝ → (X →L[ℝ] X))
  (z_s : Fin (m + 1) → X) (a_s q_s : Fin (m + 1) → Fin r → ℝ) (φ : Fin r → Y)

/-- Time-stacked coefficient inner-product vector `v^m`. -/
noncomputable def timeDiscreteCoeffVec : Fin r × Fin (m + 1) → ℝ :=
  timeBlockVec fun i k ↦ innerProdCoeff ι T_op (z_s k) (a_s k) (q_s k) φ i

@[simp]
theorem timeDiscreteCoeffVec_apply (i : Fin r) (k : Fin (m + 1)) :
    timeDiscreteCoeffVec ι T_op z_s a_s q_s φ (i, k) =
      innerProdCoeff ι T_op (z_s k) (a_s k) (q_s k) φ i := by rfl

/-- Time-stacked path inner-product vector `ξ^m`. -/
noncomputable def timeDiscretePathVec : Fin r × Fin (m + 1) → ℝ :=
  timeBlockVec fun i k ↦ innerProdPath ι T_op (z_s k) (a_s k) (q_s k) φ i

@[simp]
theorem timeDiscretePathVec_apply (i : Fin r) (k : Fin (m + 1)) :
    timeDiscretePathVec ι T_op z_s a_s q_s φ (i, k) =
      innerProdPath ι T_op (z_s k) (a_s k) (q_s k) φ i := by rfl

/-- Time-stacked mode inner-product vector `μ^m`. -/
noncomputable def timeDiscreteModeVec (h : Fin r → Y) : Fin r × Fin (m + 1) → ℝ :=
  timeBlockVec fun i k ↦ innerProdMode ι T_op (z_s k) (a_s k) (q_s k) φ h i

@[simp]
theorem timeDiscreteModeVec_apply (h : Fin r → Y) (i : Fin r) (k : Fin (m + 1)) :
    timeDiscreteModeVec ι T_op z_s a_s q_s φ h (i, k) =
      innerProdMode ι T_op (z_s k) (a_s k) (q_s k) φ h i := by rfl

/-- Time-discrete coefficient partial derivative `(v^m)ᵀ (I_r ⊗ W)`. -/
noncomputable def timeDiscreteCoeffPartial (w : Fin (m + 1) → ℝ) : Fin r × Fin (m + 1) → ℝ :=
  timeDiscreteCoeffVec ι T_op z_s a_s q_s φ ᵥ*
    ((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ timeWeightMatrix w)

/-- Unfolded definition of `timeDiscreteCoeffPartial`. -/
theorem timeDiscreteCoeffPartial_def (w : Fin (m + 1) → ℝ) :
    timeDiscreteCoeffPartial ι T_op z_s a_s q_s φ w =
      timeDiscreteCoeffVec ι T_op z_s a_s q_s φ ᵥ*
        ((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ timeWeightMatrix w) := by rfl

/-- Time-discrete path partial derivative `(ξ^m)ᵀ (I_r ⊗ W)`. -/
noncomputable def timeDiscretePathPartial (w : Fin (m + 1) → ℝ) : Fin r × Fin (m + 1) → ℝ :=
  timeDiscretePathVec ι T_op z_s a_s q_s φ ᵥ*
    ((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ timeWeightMatrix w)

/-- Unfolded definition of `timeDiscretePathPartial`. -/
theorem timeDiscretePathPartial_def (w : Fin (m + 1) → ℝ) :
    timeDiscretePathPartial ι T_op z_s a_s q_s φ w =
      timeDiscretePathVec ι T_op z_s a_s q_s φ ᵥ*
        ((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ timeWeightMatrix w) := by rfl

/-- Exact agreement of `(v^m)ᵀ (I_r ⊗ W) d^m` with the double quadrature sum. -/
theorem timeDiscreteCoeffDeriv_eq (w : Fin (m + 1) → ℝ) (d_s : Fin (m + 1) → Fin r → ℝ) :
    timeDiscreteCoeffVec ι T_op z_s a_s q_s φ ⬝ᵥ
        (((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ timeWeightMatrix w) *ᵥ
          timeBlockVec fun i k ↦ d_s k i) =
      ∑ i : Fin r, ∑ k : Fin (m + 1),
        w k * innerProdCoeff ι T_op (z_s k) (a_s k) (q_s k) φ i * d_s k i := by
  rw [dotProduct_kronecker_timeWeightMatrix]; rfl

/-- Exact agreement of `(ξ^m)ᵀ (I_r ⊗ W) g^m` with the double quadrature sum. -/
theorem timeDiscretePathDeriv_eq (w : Fin (m + 1) → ℝ) (g_s : Fin (m + 1) → Fin r → ℝ) :
    timeDiscretePathVec ι T_op z_s a_s q_s φ ⬝ᵥ
        (((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ timeWeightMatrix w) *ᵥ
          timeBlockVec fun i k ↦ g_s k i) =
      ∑ i : Fin r, ∑ k : Fin (m + 1),
        w k * innerProdPath ι T_op (z_s k) (a_s k) (q_s k) φ i * g_s k i := by
  rw [dotProduct_kronecker_timeWeightMatrix]; rfl

/-- Exact agreement of `(μ^m)ᵀ (I_r ⊗ W) 1_{r(m+1)}` with the double quadrature sum. -/
theorem timeDiscreteModeDeriv_eq (w : Fin (m + 1) → ℝ) (h : Fin r → Y) :
    timeDiscreteModeVec ι T_op z_s a_s q_s φ h ⬝ᵥ
        (((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ timeWeightMatrix w) *ᵥ
          (1 : Fin r × Fin (m + 1) → ℝ)) =
      ∑ i : Fin r, ∑ k : Fin (m + 1),
        w k * innerProdMode ι T_op (z_s k) (a_s k) (q_s k) φ h i := by
  rw [dotProduct_kronecker_timeWeightMatrix]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [timeDiscreteModeVec_apply, Pi.one_apply, mul_one]

end TimeDiscretization

section SpatialDiscretization

variable {X : Type u} {Y : Type v}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {r m n : ℕ} (ι : Y →L[ℝ] X) (T_op : Fin r → ℝ → (X →L[ℝ] X)) (ψ : Fin n → Y)

/-- Path-dependent mass matrix `[M_{i,j}(p_i, p_j)]_{k,l} = ⟪T_j(p_j) ψ_k, T_i(p_i) ψ_l⟫`. -/
noncomputable def spatialMassMatrix (i j : Fin r) (q_i q_j : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦ @inner ℝ X _ (T_op j q_j (ι (ψ k))) (T_op i q_i (ι (ψ l)))

/-- Entry formula for `spatialMassMatrix`. -/
@[simp]
theorem spatialMassMatrix_apply (i j : Fin r) (q_i q_j : ℝ) (k l : Fin n) :
    spatialMassMatrix ι T_op ψ i j q_i q_j k l =
      @inner ℝ X _ (T_op j q_j (ι (ψ k))) (T_op i q_i (ι (ψ l))) := by rfl

/-- Path-dependent derivative coupling matrix
`[N_{i,j}(p_i, p_j)]_{k,l} = ⟪T_j(p_j) ψ_k, ∂_{p_i} T_i(p_i) ψ_l⟫`. -/
noncomputable def spatialDerivCouplingMatrix (i j : Fin r) (q_i q_j : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦ @inner ℝ X _ (T_op j q_j (ι (ψ k))) (pathDerivOp T_op ι i (ψ l) q_i)

/-- Entry formula for `spatialDerivCouplingMatrix`. -/
@[simp]
theorem spatialDerivCouplingMatrix_apply (i j : Fin r) (q_i q_j : ℝ) (k l : Fin n) :
    spatialDerivCouplingMatrix ι T_op ψ i j q_i q_j k l =
      @inner ℝ X _ (T_op j q_j (ι (ψ k))) (pathDerivOp T_op ι i (ψ l) q_i) := by rfl

/-- Path-dependent data mass matrix `[F_i(p_i)]_{k,l} = ⟪ψ_k, T_i(p_i) ψ_l⟫`. -/
noncomputable def spatialDataMassMatrix (i : Fin r) (q_i : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦ @inner ℝ X _ (ι (ψ k)) (T_op i q_i (ι (ψ l)))

/-- Entry formula for `spatialDataMassMatrix`. -/
@[simp]
theorem spatialDataMassMatrix_apply (i : Fin r) (q_i : ℝ) (k l : Fin n) :
    spatialDataMassMatrix ι T_op ψ i q_i k l =
      @inner ℝ X _ (ι (ψ k)) (T_op i q_i (ι (ψ l))) := by rfl

/-- Path-dependent data derivative matrix `[G_i(p_i)]_{k,l} = ⟪ψ_k, ∂_{p_i} T_i(p_i) ψ_l⟫`. -/
noncomputable def spatialDataDerivMatrix (i : Fin r) (q_i : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦ @inner ℝ X _ (ι (ψ k)) (pathDerivOp T_op ι i (ψ l) q_i)

/-- Entry formula for `spatialDataDerivMatrix`. -/
@[simp]
theorem spatialDataDerivMatrix_apply (i : Fin r) (q_i : ℝ) (k l : Fin n) :
    spatialDataDerivMatrix ι T_op ψ i q_i k l =
      @inner ℝ X _ (ι (ψ k)) (pathDerivOp T_op ι i (ψ l) q_i) := by rfl

section SpatialPointwise

variable (z_hat : Fin n → ℝ) (a q : Fin r → ℝ) (phi_hat : Fin r → Fin n → ℝ)

/-- Spatial approximation `v̂_i` of the coefficient inner product. -/
noncomputable def spatialApproxCoeff (i : Fin r) : ℝ :=
  ((∑ j : Fin r, a j • (phi_hat j ᵥ* spatialMassMatrix ι T_op ψ i j (q i) (q j))) -
      z_hat ᵥ* spatialDataMassMatrix ι T_op ψ i (q i)) ⬝ᵥ phi_hat i

/-- Unfolded definition of `spatialApproxCoeff`. -/
theorem spatialApproxCoeff_def (i : Fin r) :
    spatialApproxCoeff ι T_op ψ z_hat a q phi_hat i =
      ((∑ j : Fin r, a j • (phi_hat j ᵥ* spatialMassMatrix ι T_op ψ i j (q i) (q j))) -
          z_hat ᵥ* spatialDataMassMatrix ι T_op ψ i (q i)) ⬝ᵥ phi_hat i := by rfl

/-- Spatial approximation `ξ̂_i` of the path inner product including the coefficient factor `a_j`
inside the `j`-sum. -/
noncomputable def spatialApproxPath (i : Fin r) : ℝ :=
  a i * (((∑ j : Fin r,
      a j • (phi_hat j ᵥ* spatialDerivCouplingMatrix ι T_op ψ i j (q i) (q j))) -
      z_hat ᵥ* spatialDataDerivMatrix ι T_op ψ i (q i)) ⬝ᵥ phi_hat i)

/-- Unfolded definition of `spatialApproxPath`. -/
theorem spatialApproxPath_def (i : Fin r) :
    spatialApproxPath ι T_op ψ z_hat a q phi_hat i = a i * (((∑ j : Fin r,
      a j • (phi_hat j ᵥ* spatialDerivCouplingMatrix ι T_op ψ i j (q i) (q j))) -
      z_hat ᵥ* spatialDataDerivMatrix ι T_op ψ i (q i)) ⬝ᵥ phi_hat i) := by rfl

/-- Variant of the spatial path inner-product approximation omitting the coefficient factor `a_j`
inside the `j`-sum. -/
noncomputable def spatialApproxPathPaper (i : Fin r) : ℝ :=
  a i * (((∑ j : Fin r,
      phi_hat j ᵥ* spatialDerivCouplingMatrix ι T_op ψ i j (q i) (q j)) -
      z_hat ᵥ* spatialDataDerivMatrix ι T_op ψ i (q i)) ⬝ᵥ phi_hat i)

/-- Unfolded definition of `spatialApproxPathPaper`. -/
theorem spatialApproxPathPaper_def (i : Fin r) :
    spatialApproxPathPaper ι T_op ψ z_hat a q phi_hat i = a i * (((∑ j : Fin r,
      phi_hat j ᵥ* spatialDerivCouplingMatrix ι T_op ψ i j (q i) (q j)) -
      z_hat ᵥ* spatialDataDerivMatrix ι T_op ψ i (q i)) ⬝ᵥ phi_hat i) := by rfl

/-- Spatial approximation `μ̂_i ∈ ℝⁿ` of the mode inner product. -/
noncomputable def spatialApproxMode (i : Fin r) : Fin n → ℝ :=
  a i • ((∑ j : Fin r, a j • (phi_hat j ᵥ* spatialMassMatrix ι T_op ψ i j (q i) (q j))) -
    z_hat ᵥ* spatialDataMassMatrix ι T_op ψ i (q i))

/-- Unfolded definition of `spatialApproxMode`. -/
theorem spatialApproxMode_def (i : Fin r) :
    spatialApproxMode ι T_op ψ z_hat a q phi_hat i =
      a i • ((∑ j : Fin r, a j • (phi_hat j ᵥ* spatialMassMatrix ι T_op ψ i j (q i) (q j))) -
        z_hat ᵥ* spatialDataMassMatrix ι T_op ψ i (q i)) := by rfl

private lemma inner_sum_smul_right_matrix {z_t : X} {z_hat : Fin n → ℝ}
    (hz : z_t = ∑ k : Fin n, z_hat k • ι (ψ k)) (a q : Fin r → ℝ) {φ : Fin r → Y}
    {phi_hat : Fin r → Fin n → ℝ} (hφ : ∀ j : Fin r, φ j = ∑ k : Fin n, phi_hat j k • ψ k)
    (y : Fin n → X) (w_hat : Fin n → ℝ) :
    (∑ l : Fin n,
        ((∑ j : Fin r, a j • (phi_hat j ᵥ* Matrix.of fun k l ↦
            @inner ℝ X _ (T_op j (q j) (ι (ψ k))) (y l))) -
          z_hat ᵥ* Matrix.of fun k l ↦ @inner ℝ X _ (ι (ψ k)) (y l)) l * w_hat l) =
      @inner ℝ X _ ((∑ j : Fin r, a j • T_op j (q j) (ι (φ j))) - z_t)
        (∑ l : Fin n, w_hat l • y l) := by
  have hz_inner : ∀ l : Fin n, @inner ℝ X _ z_t (w_hat l • y l) =
      (z_hat ᵥ* Matrix.of fun k l ↦ @inner ℝ X _ (ι (ψ k)) (y l)) l * w_hat l := by
    intro l; rw [real_inner_smul_right, hz, sum_inner]
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, real_inner_smul_left, mul_comm]
  have hφ_inner : ∀ l : Fin n,
      @inner ℝ X _ (∑ j : Fin r, a j • T_op j (q j) (ι (φ j))) (w_hat l • y l) =
        (∑ j : Fin r, a j • (phi_hat j ᵥ* Matrix.of fun k l ↦
          @inner ℝ X _ (T_op j (q j) (ι (ψ k))) (y l))) l * w_hat l := by
    intro l; rw [real_inner_smul_right, sum_inner]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_comm (w_hat l)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, hφ j, map_sum, map_sum, sum_inner]
    simp only [map_smul, Matrix.vecMul, dotProduct, Matrix.of_apply, real_inner_smul_left]
  rw [inner_sub_left, inner_sum, inner_sum]
  simp_rw [hφ_inner, hz_inner, ← Finset.sum_sub_distrib, Pi.sub_apply, sub_mul]

/-- Exact agreement `v̂_i = v_i` when `z_t` and `φ_j` lie in `span(ψ_1, ..., ψ_n)`. -/
theorem spatialApproxCoeff_eq_innerProdCoeff {z_t : X}
    (hz : z_t = ∑ k : Fin n, z_hat k • ι (ψ k)) {φ : Fin r → Y}
    (hφ : ∀ j : Fin r, φ j = ∑ k : Fin n, phi_hat j k • ψ k) (i : Fin r) :
    spatialApproxCoeff ι T_op ψ z_hat a q phi_hat i = innerProdCoeff ι T_op z_t a q φ i := by
  rw [spatialApproxCoeff_def, innerProdCoeff_def, dotProduct, hφ i]
  simp only [map_sum, map_smul]
  exact inner_sum_smul_right_matrix ι T_op ψ hz a q hφ _ (phi_hat i)

/-- Exact agreement `ξ̂_i = ξ_i` (with repaired `α_j` factor) when `z_t` and `φ_j` lie in
`span(ψ_1, ..., ψ_n)`. -/
theorem spatialApproxPath_eq_innerProdPath {T : ℝ} {hT : 0 < T}
    (hD : TransformationDerivAssumption hT ι T_op) {z_t : X}
    (hz : z_t = ∑ k : Fin n, z_hat k • ι (ψ k)) {φ : Fin r → Y}
    (hφ : ∀ j : Fin r, φ j = ∑ k : Fin n, phi_hat j k • ψ k) (i : Fin r) :
    spatialApproxPath ι T_op ψ z_hat a q phi_hat i = innerProdPath ι T_op z_t a q φ i := by
  rw [spatialApproxPath_def, innerProdPath_def, real_inner_smul_right]
  congr 1; rw [dotProduct, hφ i, pathDerivOp_sum hD]
  simp_rw [pathDerivOp_smul hD]
  exact inner_sum_smul_right_matrix ι T_op ψ hz a q hφ _ (phi_hat i)

/-- Exact agreement `μ̂_i ⬝ᵥ ĥ_i = μ_i` when `z_t`, `φ_j`, and `h_i` lie in
`span(ψ_1, ..., ψ_n)`. -/
theorem spatialApproxMode_eq_innerProdMode {z_t : X}
    (hz : z_t = ∑ k : Fin n, z_hat k • ι (ψ k)) {φ h : Fin r → Y}
    {h_hat : Fin r → Fin n → ℝ} (hφ : ∀ j : Fin r, φ j = ∑ k : Fin n, phi_hat j k • ψ k)
    (i : Fin r) (hh : h i = ∑ l : Fin n, h_hat i l • ψ l) :
    spatialApproxMode ι T_op ψ z_hat a q phi_hat i ⬝ᵥ h_hat i =
      innerProdMode ι T_op z_t a q φ h i := by
  rw [spatialApproxMode_def, innerProdMode_def, smul_dotProduct, smul_eq_mul,
    real_inner_smul_right]
  congr 1; rw [dotProduct, hh]; simp only [map_sum, map_smul]
  exact inner_sum_smul_right_matrix ι T_op ψ hz a q hφ _ (h_hat i)

end SpatialPointwise

section SpaceTime

variable (z_hat : Fin (m + 1) → Fin n → ℝ) (a_s q_s : Fin (m + 1) → Fin r → ℝ)
  (phi_hat : Fin r → Fin n → ℝ)

/-- Space-time stacked vector `v̂^m`. -/
noncomputable def spaceTimeCoeffVec : Fin r × Fin (m + 1) → ℝ :=
  timeBlockVec fun i k ↦ spatialApproxCoeff ι T_op ψ (z_hat k) (a_s k) (q_s k) phi_hat i

@[simp]
theorem spaceTimeCoeffVec_apply (i : Fin r) (k : Fin (m + 1)) :
    spaceTimeCoeffVec ι T_op ψ z_hat a_s q_s phi_hat (i, k) =
      spatialApproxCoeff ι T_op ψ (z_hat k) (a_s k) (q_s k) phi_hat i := by rfl

/-- Space-time stacked vector `ξ̂^m`. -/
noncomputable def spaceTimePathVec : Fin r × Fin (m + 1) → ℝ :=
  timeBlockVec fun i k ↦ spatialApproxPath ι T_op ψ (z_hat k) (a_s k) (q_s k) phi_hat i

@[simp]
theorem spaceTimePathVec_apply (i : Fin r) (k : Fin (m + 1)) :
    spaceTimePathVec ι T_op ψ z_hat a_s q_s phi_hat (i, k) =
      spatialApproxPath ι T_op ψ (z_hat k) (a_s k) (q_s k) phi_hat i := by rfl

/-- Space-time discrete coefficient partial derivative `∂_α Ĵ^m = (v̂^m)ᵀ (I_r ⊗ W)`. -/
noncomputable def spaceTimeCoeffGrad (w : Fin (m + 1) → ℝ) : Fin r × Fin (m + 1) → ℝ :=
  spaceTimeCoeffVec ι T_op ψ z_hat a_s q_s phi_hat ᵥ*
    ((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ timeWeightMatrix w)

/-- Unfolded definition of `spaceTimeCoeffGrad`. -/
theorem spaceTimeCoeffGrad_def (w : Fin (m + 1) → ℝ) :
    spaceTimeCoeffGrad ι T_op ψ z_hat a_s q_s phi_hat w =
      spaceTimeCoeffVec ι T_op ψ z_hat a_s q_s phi_hat ᵥ*
        ((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ timeWeightMatrix w) := by rfl

/-- Space-time discrete path partial derivative `∂_p Ĵ^m = (ξ̂^m)ᵀ (I_r ⊗ W)`. -/
noncomputable def spaceTimePathGrad (w : Fin (m + 1) → ℝ) : Fin r × Fin (m + 1) → ℝ :=
  spaceTimePathVec ι T_op ψ z_hat a_s q_s phi_hat ᵥ*
    ((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ timeWeightMatrix w)

/-- Unfolded definition of `spaceTimePathGrad`. -/
theorem spaceTimePathGrad_def (w : Fin (m + 1) → ℝ) :
    spaceTimePathGrad ι T_op ψ z_hat a_s q_s phi_hat w =
      spaceTimePathVec ι T_op ψ z_hat a_s q_s phi_hat ᵥ*
        ((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ timeWeightMatrix w) := by rfl

/-- Block-diagonal mode matrix `ℳ = blkdiag(μ̂_1^m, ..., μ̂_r^m)` reindexed to
`Matrix (Fin r × Fin (m + 1)) (Fin r × Fin n) ℝ`. -/
noncomputable def spaceTimeModeBlockMatrix :
    Matrix (Fin r × Fin (m + 1)) (Fin r × Fin n) ℝ :=
  Matrix.reindex (Equiv.prodComm (Fin (m + 1)) (Fin r)) (Equiv.prodComm (Fin n) (Fin r))
    (Matrix.blockDiagonal fun i ↦
      Matrix.of fun k ↦ spatialApproxMode ι T_op ψ (z_hat k) (a_s k) (q_s k) phi_hat i)

/-- Entry formula for `spaceTimeModeBlockMatrix`. -/
@[simp]
theorem spaceTimeModeBlockMatrix_apply (i j : Fin r) (k : Fin (m + 1)) (l : Fin n) :
    spaceTimeModeBlockMatrix ι T_op ψ z_hat a_s q_s phi_hat (i, k) (j, l) =
      if i = j then spatialApproxMode ι T_op ψ (z_hat k) (a_s k) (q_s k) phi_hat i l else 0 := by
  simp [spaceTimeModeBlockMatrix, Matrix.blockDiagonal_apply]

/-- Space-time discrete mode partial derivative `∂_φ Ĵ^m = 1ᵀ (I_r ⊗ W) ℳ`. -/
noncomputable def spaceTimeModeGrad (w : Fin (m + 1) → ℝ) : Fin r × Fin n → ℝ :=
  ((1 : Fin r × Fin (m + 1) → ℝ) ᵥ*
      ((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ timeWeightMatrix w)) ᵥ*
    spaceTimeModeBlockMatrix ι T_op ψ z_hat a_s q_s phi_hat

/-- Unfolded definition of `spaceTimeModeGrad`. -/
theorem spaceTimeModeGrad_def (w : Fin (m + 1) → ℝ) :
    spaceTimeModeGrad ι T_op ψ z_hat a_s q_s phi_hat w =
      ((1 : Fin r × Fin (m + 1) → ℝ) ᵥ*
          ((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ timeWeightMatrix w)) ᵥ*
        spaceTimeModeBlockMatrix ι T_op ψ z_hat a_s q_s phi_hat := by rfl

/-- Quadrature expansion of `v̂^m ⬝ᵥ ((I_r ⊗ W) *ᵥ d^m)`. -/
theorem spaceTimeCoeffDeriv_eq (w : Fin (m + 1) → ℝ) (d_m : Fin r × Fin (m + 1) → ℝ) :
    spaceTimeCoeffVec ι T_op ψ z_hat a_s q_s phi_hat ⬝ᵥ
        (((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ timeWeightMatrix w) *ᵥ d_m) =
      ∑ i : Fin r, ∑ k : Fin (m + 1),
        w k * spatialApproxCoeff ι T_op ψ (z_hat k) (a_s k) (q_s k) phi_hat i * d_m (i, k) := by
  rw [dotProduct_kronecker_timeWeightMatrix]; rfl

/-- Quadrature expansion of `ξ̂^m ⬝ᵥ ((I_r ⊗ W) *ᵥ g^m)`. -/
theorem spaceTimePathDeriv_eq (w : Fin (m + 1) → ℝ) (g_m : Fin r × Fin (m + 1) → ℝ) :
    spaceTimePathVec ι T_op ψ z_hat a_s q_s phi_hat ⬝ᵥ
        (((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ timeWeightMatrix w) *ᵥ g_m) =
      ∑ i : Fin r, ∑ k : Fin (m + 1),
        w k * spatialApproxPath ι T_op ψ (z_hat k) (a_s k) (q_s k) phi_hat i * g_m (i, k) := by
  rw [dotProduct_kronecker_timeWeightMatrix]; rfl

/-- Quadrature expansion `1 ⬝ᵥ ((I_r ⊗ W) *ᵥ (ℳ *ᵥ ĥ)) = ∑ i, ∑ k, w_k (μ̂_i(t_k) ⬝ᵥ ĥ_i)`. -/
theorem spaceTimeModeDeriv_eq (w : Fin (m + 1) → ℝ) (h_hat : Fin r × Fin n → ℝ) :
    (1 : Fin r × Fin (m + 1) → ℝ) ⬝ᵥ
        (((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ timeWeightMatrix w) *ᵥ
          (spaceTimeModeBlockMatrix ι T_op ψ z_hat a_s q_s phi_hat *ᵥ h_hat)) =
      ∑ i : Fin r, ∑ k : Fin (m + 1),
        w k * (spatialApproxMode ι T_op ψ (z_hat k) (a_s k) (q_s k) phi_hat i ⬝ᵥ
          fun l ↦ h_hat (i, l)) := by
  rw [dotProduct_kronecker_timeWeightMatrix]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.one_apply, mul_one]; congr 1
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ Finset.sum_eq_zero fun l _ ↦ by
      simp [spaceTimeModeBlockMatrix_apply, hji.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [spaceTimeModeBlockMatrix_apply]

/-- Pairing the mode gradient row `∂_φ Ĵ^m` with `ĥ` equals `1 ⬝ᵥ ((I_r ⊗ W) *ᵥ (ℳ *ᵥ ĥ))`. -/
theorem spaceTimeModeGrad_dotProduct (w : Fin (m + 1) → ℝ) (h_hat : Fin r × Fin n → ℝ) :
    spaceTimeModeGrad ι T_op ψ z_hat a_s q_s phi_hat w ⬝ᵥ h_hat =
      ∑ i : Fin r, ∑ k : Fin (m + 1),
        w k * (spatialApproxMode ι T_op ψ (z_hat k) (a_s k) (q_s k) phi_hat i ⬝ᵥ
          fun l ↦ h_hat (i, l)) := by
  rw [← spaceTimeModeDeriv_eq ι T_op ψ z_hat a_s q_s phi_hat w h_hat, spaceTimeModeGrad_def,
    Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]

end SpaceTime

end SpatialDiscretization

section ClusteredAnsatz

variable {X : Type u} {Y : Type v}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Pointwise clustered approximation ansatz `∑ ρ, ∑ i, a_{ρ,i} T_ρ(p_ρ)(ι φ_{ρ,i})`. -/
noncomputable def clusteredApproxAt {q : ℕ} (ι : Y →L[ℝ] X) (T_op : Fin q → ℝ → (X →L[ℝ] X))
    (r_frame : Fin q → ℕ) (a : ∀ ρ : Fin q, Fin (r_frame ρ) → ℝ) (p : Fin q → ℝ)
    (φ : ∀ ρ : Fin q, Fin (r_frame ρ) → Y) : X :=
  ∑ ρ : Fin q, ∑ i : Fin (r_frame ρ), a ρ i • T_op ρ (p ρ) (ι (φ ρ i))

/-- Unfolded definition of `clusteredApproxAt`. -/
theorem clusteredApproxAt_def {q : ℕ} (ι : Y →L[ℝ] X) (T_op : Fin q → ℝ → (X →L[ℝ] X))
    (r_frame : Fin q → ℕ) (a : ∀ ρ : Fin q, Fin (r_frame ρ) → ℝ) (p : Fin q → ℝ)
    (φ : ∀ ρ : Fin q, Fin (r_frame ρ) → Y) :
    clusteredApproxAt ι T_op r_frame a p φ =
      ∑ ρ : Fin q, ∑ i : Fin (r_frame ρ), a ρ i • T_op ρ (p ρ) (ι (φ ρ i)) := by rfl

section

variable {q : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
  (T_op : Fin q → ℝ → (X →L[ℝ] X)) (hL2 : TransformedModesInL2 hT ι T_op)
  (r_frame : Fin q → ℕ) (coeff : ∀ ρ : Fin q, Fin (r_frame ρ) → CoeffScalarSpace T)
  (p : Fin q → PathScalarSpace T) (φ : ∀ ρ : Fin q, Fin (r_frame ρ) → Y)

/-- Clustered approximation ansatz in `L²(0, T; X)`. -/
noncomputable def clusteredApprox : DataSpace X T :=
  ∑ ρ : Fin q, ∑ i : Fin (r_frame ρ),
    betaTerm hT ι T_op hL2 ρ (coeff ρ i) (p ρ) (φ ρ i)

/-- Unfolded definition of `clusteredApprox`. -/
theorem clusteredApprox_def :
    clusteredApprox hT ι T_op hL2 r_frame coeff p φ =
      ∑ ρ : Fin q, ∑ i : Fin (r_frame ρ),
        betaTerm hT ι T_op hL2 ρ (coeff ρ i) (p ρ) (φ ρ i) := by rfl

/-- Almost-everywhere pointwise evaluation of `clusteredApprox` on `(0, T)`. -/
theorem clusteredApprox_apply_ae :
    (clusteredApprox hT ι T_op hL2 r_frame coeff p φ : ℝ → X) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ clusteredApproxAt ι T_op r_frame (fun ρ i ↦ coeff ρ i t)
        (fun ρ ↦ pathRep hT (p ρ) t) φ := by
  let frameTerm : Fin q → DataSpace X T := fun ρ ↦
    ∑ i : Fin (r_frame ρ), betaTerm hT ι T_op hL2 ρ (coeff ρ i) (p ρ) (φ ρ i)
  have hinner : ∀ ρ : Fin q, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      frameTerm ρ t = ∑ i : Fin (r_frame ρ),
        coeff ρ i t • T_op ρ (pathRep hT (p ρ) t) (ι (φ ρ i)) := fun ρ ↦ by
    filter_upwards
      [coeFn_finset_sum_lp Finset.univ
        (fun i : Fin (r_frame ρ) ↦ betaTerm hT ι T_op hL2 ρ (coeff ρ i) (p ρ) (φ ρ i)),
       ae_all_iff.mpr fun i ↦ betaTerm_apply_ae hT ι T_op hL2 ρ (coeff ρ i) (p ρ) (φ ρ i)] with
        t ht_sum ht_term
    exact (ht_sum : frameTerm ρ t = _).trans (Finset.sum_congr rfl fun i _ ↦ ht_term i)
  filter_upwards [coeFn_finset_sum_lp Finset.univ frameTerm, ae_all_iff.mpr hinner] with
    t ht_out ht_in
  rw [clusteredApprox_def, clusteredApproxAt_def]
  exact (ht_out : ((∑ ρ : Fin q, frameTerm ρ : DataSpace X T) : ℝ → X) t = _).trans
    (Finset.sum_congr rfl fun ρ _ ↦ ht_in ρ)

end

/-- When each reference frame carries one mode (`r_ρ = 1`), `clusteredApprox` matches
`betaMap`. -/
theorem clusteredApprox_eq_betaMap {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X)) (hL2 : TransformedModesInL2 hT ι T_op)
    (w : CombinedSpace Y r T) :
    clusteredApprox hT ι T_op hL2 (fun _ ↦ 1) (fun ρ _ ↦ coeffComp w.1 ρ) w.2.1
        (fun ρ _ ↦ w.2.2 ρ) = betaMap hT ι T_op hL2 w := by
  rw [clusteredApprox_def, betaMap_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]

end ClusteredAnsatz

section BurgersEquation

/-- Analytical Cole–Hopf solution to the one-dimensional viscous Burgers' equation. -/
noncomputable def burgersSolution (Re t x : ℝ) : ℝ :=
  x / (t + 1) *
    (1 + Real.sqrt ((t + 1) / Real.exp (Re / 8)) * Real.exp (Re * x ^ 2 / (4 * t + 4)))⁻¹

/-- Unfolded definition of `burgersSolution`. -/
theorem burgersSolution_def (Re t x : ℝ) :
    burgersSolution Re t x = x / (t + 1) *
      (1 + Real.sqrt ((t + 1) / Real.exp (Re / 8)) *
        Real.exp (Re * x ^ 2 / (4 * t + 4)))⁻¹ := by rfl

private noncomputable def chKernel (Re t x : ℝ) : ℝ :=
  Real.exp (Re / 16) / Real.sqrt (t + 1) * Real.exp (-(Re * x ^ 2 / (4 * t + 4)))

private noncomputable def chPsi (Re t x : ℝ) : ℝ := 1 + chKernel Re t x

private noncomputable def chPsiT (Re t x : ℝ) : ℝ :=
  (-(1 / (2 * (t + 1))) + Re * x ^ 2 / (4 * (t + 1) ^ 2)) * chKernel Re t x

private noncomputable def chPsiX (Re t x : ℝ) : ℝ :=
  -(Re * x / (2 * (t + 1))) * chKernel Re t x

private noncomputable def chPsiXT (Re t x : ℝ) : ℝ :=
  (3 * Re * x / (4 * (t + 1) ^ 2) - Re ^ 2 * x ^ 3 / (8 * (t + 1) ^ 3)) * chKernel Re t x

private noncomputable def chPsiXX (Re t x : ℝ) : ℝ := Re * chPsiT Re t x

private noncomputable def chPsiXXX (Re t x : ℝ) : ℝ := Re * chPsiXT Re t x

private lemma chKernel_pos {Re t x : ℝ} (ht : -1 < t) : 0 < chKernel Re t x :=
  mul_pos (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by linarith))) (Real.exp_pos _)

private lemma chPsi_pos {Re t x : ℝ} (ht : -1 < t) : 0 < chPsi Re t x := by
  rw [chPsi]; linarith [chKernel_pos (Re := Re) (x := x) ht]

private lemma burgersSolution_eq_coleHopf {Re t x : ℝ} (hRe : 0 < Re) (ht : -1 < t) :
    burgersSolution Re t x = -(2 / Re) * (chPsiX Re t x / chPsi Re t x) := by
  have ht1 : 0 < t + 1 := by linarith
  have hK_ne : chKernel Re t x ≠ 0 := (chKernel_pos ht).ne'
  have hpsi_ne : chPsi Re t x ≠ 0 := (chPsi_pos ht).ne'
  have hexp8 : Real.exp (Re / 8) = Real.exp (Re / 16) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsqrt_div :
      Real.sqrt ((t + 1) / Real.exp (Re / 8)) = Real.sqrt (t + 1) / Real.exp (Re / 16) := by
    rw [Real.sqrt_div ht1.le, hexp8, Real.sqrt_sq (Real.exp_pos _).le]
  have hinv : Real.sqrt ((t + 1) / Real.exp (Re / 8)) * Real.exp (Re * x ^ 2 / (4 * t + 4)) =
      (chKernel Re t x)⁻¹ := by
    rw [hsqrt_div, chKernel, Real.exp_neg, mul_inv, inv_div, inv_inv]
  have hsum : 1 + (chKernel Re t x)⁻¹ = chPsi Re t x / chKernel Re t x := by
    rw [chPsi]; field_simp [hK_ne]; ring
  rw [burgersSolution_def, hinv, hsum, inv_div, chPsiX]
  field_simp [hRe.ne', ht1.ne', hpsi_ne]

private lemma hasDerivAt_chKernel_time (Re t x : ℝ) (ht : -1 < t) :
    HasDerivAt (fun s ↦ chKernel Re s x) (chPsiT Re t x) t := by
  have ht1 : 0 < t + 1 := by linarith
  have hsqrt_ne : Real.sqrt (t + 1) ≠ 0 := (Real.sqrt_pos.mpr ht1).ne'
  have h4t_ne : 4 * t + 4 ≠ 0 := by linarith
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (s + 1)) (1 / (2 * Real.sqrt (t + 1))) t := by
    simpa using ((hasDerivAt_id t).add_const 1).sqrt ht1.ne'
  have h1 := ((hsqrt.inv hsqrt_ne).const_mul (Real.exp (Re / 16))).congr_of_eventuallyEq
    (f₁ := fun s ↦ Real.exp (Re / 16) / Real.sqrt (s + 1))
    (Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)
  have h4lin : HasDerivAt (fun s ↦ 4 * s + 4) 4 t := by
    simpa using ((hasDerivAt_id t).const_mul 4).add_const 4
  have harg := ((h4lin.inv h4t_ne).const_mul (Re * x ^ 2)).neg.congr_of_eventuallyEq
    (f₁ := fun s ↦ -(Re * x ^ 2 / (4 * s + 4)))
    (Eventually.of_forall fun _ ↦ by simp only [Pi.neg_apply, Pi.inv_apply, div_eq_mul_inv])
  convert h1.mul harg.exp using 1
  · ext s; rfl
  · rw [chPsiT, chKernel]
    have h4 : 4 * t + 4 = 4 * (t + 1) := by ring
    rw [h4]; field_simp [hsqrt_ne, ht1.ne']; rw [Real.sq_sqrt ht1.le]; ring

private lemma hasDerivAt_chKernel_space (Re t x : ℝ) (ht : -1 < t) :
    HasDerivAt (fun y ↦ chKernel Re t y) (chPsiX Re t x) x := by
  have ht1_ne : (t + 1) ≠ 0 := by linarith
  have hsq : HasDerivAt (fun y ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have harg := ((hsq.const_mul Re).div_const (4 * t + 4)).neg.congr_of_eventuallyEq
    (f₁ := fun y ↦ -(Re * y ^ 2 / (4 * t + 4))) (Eventually.of_forall fun _ ↦ rfl)
  convert (harg.exp).const_mul (Real.exp (Re / 16) / Real.sqrt (t + 1)) using 1
  · ext y; rfl
  · rw [chPsiX, chKernel]
    have h4 : 4 * t + 4 = 4 * (t + 1) := by ring
    rw [h4]; field_simp [ht1_ne]; ring

private lemma hasDerivAt_chPsiX_time (Re t x : ℝ) (ht : -1 < t) :
    HasDerivAt (fun s ↦ chPsiX Re s x) (chPsiXT Re t x) t := by
  have ht1_ne : (t + 1) ≠ 0 := by linarith
  have hinv : HasDerivAt (fun s ↦ (s + 1)⁻¹) (-1 / (t + 1) ^ 2) t :=
    ((hasDerivAt_id t).add_const 1).inv ht1_ne
  have hA := (hinv.const_mul (Re * x / 2)).neg.congr_of_eventuallyEq
    (f₁ := fun s ↦ -(Re * x / (2 * (s + 1)))) (Eventually.of_forall fun s ↦ by
      simp only [Pi.neg_apply]; rw [← div_eq_mul_inv, div_div, mul_comm (2 : ℝ) (s + 1)])
  convert hA.mul (hasDerivAt_chKernel_time Re t x ht) using 1
  · ext s; rfl
  · rw [chPsiXT, chPsiT]; field_simp [ht1_ne]; ring

private lemma hasDerivAt_chPsiX_space (Re t x : ℝ) (ht : -1 < t) :
    HasDerivAt (fun y ↦ chPsiX Re t y) (chPsiXX Re t x) x := by
  have ht1_ne : (t + 1) ≠ 0 := by linarith
  have hA : HasDerivAt (fun y ↦ -(Re * y / (2 * (t + 1)))) (-(Re / (2 * (t + 1)))) x := by
    convert (hasDerivAt_id x).const_mul (-(Re / (2 * (t + 1)))) using 1
    · ext y; simp only [id_eq]; ring
    · ring
  convert hA.mul (hasDerivAt_chKernel_space Re t x ht) using 1
  · ext y; rfl
  · rw [chPsiXX, chPsiT, chPsiX]; field_simp [ht1_ne]; ring

private lemma hasDerivAt_chPsiXX_space (Re t x : ℝ) (ht : -1 < t) :
    HasDerivAt (fun y ↦ chPsiXX Re t y) (chPsiXXX Re t x) x := by
  have ht1_ne : (t + 1) ≠ 0 := by linarith
  have hsq : HasDerivAt (fun y ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hB := (((hsq.const_mul Re).div_const (4 * (t + 1) ^ 2)).const_add
    (-(1 / (2 * (t + 1))))).const_mul Re
  convert hB.mul (hasDerivAt_chKernel_space Re t x ht) using 1
  · ext y; rw [chPsiXX, chPsiT]; simp only [Pi.mul_apply]; ring
  · rw [chPsiXXX, chPsiXT, chPsiX]; field_simp [ht1_ne]; ring

/-- The analytical solution `burgersSolution` satisfies the viscous Burgers' PDE
`z_t = Re⁻¹ z_{xx} - z z_x` for all `0 < Re`, `-1 < t`, and `x : ℝ`. -/
theorem burgersSolution_solves_pde {Re t x : ℝ} (hRe : 0 < Re) (ht : -1 < t) :
    ∃ z_t z_x z_xx : ℝ,
      HasDerivAt (fun s ↦ burgersSolution Re s x) z_t t ∧
      HasDerivAt (fun y ↦ burgersSolution Re t y) z_x x ∧
      HasDerivAt (deriv (fun y ↦ burgersSolution Re t y)) z_xx x ∧
      z_t = Re⁻¹ * z_xx - burgersSolution Re t x * z_x := by
  have hpsi_ne : chPsi Re t x ≠ 0 := (chPsi_pos ht).ne'
  have hz_t_eq : ∀ᶠ s in 𝓝 t,
      burgersSolution Re s x = -(2 / Re) * (chPsiX Re s x / chPsi Re s x) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact burgersSolution_eq_coleHopf hRe hs
  have hpsi_dt : HasDerivAt (fun s ↦ chPsi Re s x) (chPsiT Re t x) t :=
    (hasDerivAt_chKernel_time Re t x ht).const_add 1
  have hz_dt := (((hasDerivAt_chPsiX_time Re t x ht).div hpsi_dt hpsi_ne).const_mul
    (-(2 / Re))).congr_of_eventuallyEq hz_t_eq
  have hpsi_d (y : ℝ) : HasDerivAt (fun u ↦ chPsi Re t u) (chPsiX Re t y) y :=
    (hasDerivAt_chKernel_space Re t y ht).const_add 1
  have hzx_all : ∀ y : ℝ, HasDerivAt (fun u ↦ burgersSolution Re t u)
      (-(2 / Re) * ((chPsiXX Re t y * chPsi Re t y - chPsiX Re t y ^ 2) /
        chPsi Re t y ^ 2)) y := fun y ↦ by
    have hdiv := (((hasDerivAt_chPsiX_space Re t y ht).div (hpsi_d y)
      (chPsi_pos ht).ne').const_mul (-(2 / Re))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ burgersSolution_eq_coleHopf hRe ht)
    simpa only [sq] using hdiv
  have hderiv_eq : deriv (fun u ↦ burgersSolution Re t u) = fun y ↦
      -(2 / Re) * ((chPsiXX Re t y * chPsi Re t y - chPsiX Re t y ^ 2) /
        chPsi Re t y ^ 2) :=
    funext fun y ↦ (hzx_all y).deriv
  have hnum_dx := ((hasDerivAt_chPsiXX_space Re t x ht).mul (hpsi_d x)).sub
    ((hasDerivAt_chPsiX_space Re t x ht).pow 2)
  have hz_xx := ((hnum_dx.div ((hpsi_d x).pow 2) (pow_ne_zero 2 hpsi_ne)).const_mul
    (-(2 / Re))).congr_of_eventuallyEq (f₁ := deriv (fun u ↦ burgersSolution Re t u))
    (Eventually.of_forall fun y ↦ congrFun hderiv_eq y)
  refine ⟨_, _, _, hz_dt, hzx_all x, hz_xx, ?_⟩
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, Nat.cast_ofNat]
  rw [burgersSolution_eq_coleHopf hRe ht, chPsiXX, chPsiXXX]
  field_simp [hRe.ne', hpsi_ne]; ring

/-- Classical `deriv` form of `burgersSolution_solves_pde`. -/
theorem burgersSolution_deriv_pde {Re t x : ℝ} (hRe : 0 < Re) (ht : -1 < t) :
    deriv (fun s ↦ burgersSolution Re s x) t =
      Re⁻¹ * deriv (deriv (fun y ↦ burgersSolution Re t y)) x -
        burgersSolution Re t x * deriv (fun y ↦ burgersSolution Re t y) x := by
  obtain ⟨z_t, z_x, z_xx, ht', hx', hxx', hpde⟩ := burgersSolution_solves_pde hRe ht
  rw [ht'.deriv, hx'.deriv, hxx'.deriv, hpde]

end BurgersEquation

end Papers.arxiv_2107_03481
