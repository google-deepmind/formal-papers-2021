module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitambar Khanra, Subrata Ghosh, Karin
   Alfaro-Bittner, Prosenjit Kundu, Stefano Boccaletti, Chittaranjan Hens, Pinaki Pal,
   "Identifying symmetries and predicting cluster synchronization in complex networks",
   arXiv:2102.06957 (v2), https://arxiv.org/abs/2102.06957, DOI:
   https://doi.org/10.1016/j.chaos.2021.111703. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2102_06957.ClusterManifold

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases

/-!
# Dynamical Models and Synchronization Error Order Parameters

Formalizes the concrete dynamical systems and synchronization error order parameters studied in the
paper:

1. **Hindmarsh–Rose (HR) neuron network**: parameter record `HRParams`, the paper benchmark
   `hrPaperParams`, the `3`-dimensional nodal vector field `hrVectorField`, diagonal coupling
   operator `hrCouplingOp`, exact Fréchet Jacobian `hrJacobian` (`hrVectorField_hasFDerivAt`),
   coordinate characterization `hrNetworkSol_iff_coords`, and instantiation of CCS manifold
   invariance (`hr_ccs_manifold_invariant`), GS manifold invariance (`hr_gs_manifold_invariant`),
   and Master Stability Function spectral decoupling (`hr_gsVariationalSol_iff_msf`).
2. **Mackey–Glass delay-coupled network**: positivity of the denominator `1 + u ^ 10`, the nonlinear
   delayed feedback term `mackeyGlassDelayTerm`, nodal RHS `mackeyGlassPaperRHS`, the delay
   differential network system `MackeyGlassNetworkSol`, and CCS/GS manifold invariance theorems
   (`mackeyGlass_ccs_invariant`, `mackeyGlass_gs_invariant`, `mackeyGlass_gs_is_ccs`).
3. **Synchronization error order parameters**: cluster mean `clusterMean`, instantaneous RMS
   deviation `clusterInstantDev`, time-averaged cluster error `clusterSyncError` (`S_k`), average
   cluster synchronization error `avgClusterSyncError` (`\bar{S}`), global synchronization error
   `globalSyncError` (`S_C`), nonnegativity, exact zero characterizations under continuity and
   nonemptiness, the implication from GS vanishing error to CCS vanishing error, and vanishing
   errors along CCS/GS trajectories.

## Main declarations

* `HRParams`, `hrPaperParams`, `hrVectorField`, `hrCouplingOp`, `hrJacobian`,
  `hrVectorField_hasFDerivAt`, `HRNetworkSol`, `hrNetworkSol_iff_coords`,
  `hr_networkRHS_hasFDerivAt`, `hr_ccs_manifold_invariant`, `hr_gs_manifold_invariant`,
  `hr_gsVariationalSol_iff_msf`.
* `one_add_pow_ten_pos`, `mackeyGlassDelayTerm`, `mackeyGlassNodeRHS`, `mackeyGlassPaperRHS`,
  `MackeyGlassNetworkSol`, `MackeyGlassQuotientSol`, `MackeyGlassUncoupledSol`,
  `mackeyGlass_ccs_invariant`, `mackeyGlass_gs_invariant`, `mackeyGlass_gs_is_ccs`.
* `clusterMean`, `clusterInstantDev`, `clusterSyncError`, `avgClusterSyncError`,
  `globalSyncError`, `clusterInstantDev_nonneg`, `clusterSyncError_nonneg`,
  `avgClusterSyncError_nonneg`, `globalSyncError_nonneg`, `clusterInstantDev_eq_zero_iff`,
  `clusterSyncError_eq_zero_iff_of_continuous`, `globalSyncError_eq_zero_iff_of_continuous`,
  `avgClusterSyncError_eq_zero_iff`, `globalSyncError_eq_zero_imp_avgClusterSyncError_eq_zero`,
  `orbitCluster`, `clusterSyncError_orbitCluster_eq_zero`,
  `avgClusterSyncError_orbitCluster_eq_zero`, `globalSyncError_gs_eq_zero`.

## Source correspondence

* `Paper_Cluster.tex`, lines 163–165: `HRParams`, `hrPaperParams`, `hrVectorField`, `hrCouplingOp`,
  `hrJacobian`, `HRNetworkSol`, `hrNetworkSol_iff_coords`, `hr_ccs_manifold_invariant`,
  `hr_gsVariationalSol_iff_msf`.
* `Paper_Cluster.tex`, lines 166–168 and line 178: `clusterMean`, `clusterInstantDev`,
  `clusterSyncError`, `avgClusterSyncError`, `globalSyncError`, and vanishing characterizations.
* `Paper_Cluster.tex`, line 185: `one_add_pow_ten_pos`, `mackeyGlassDelayTerm`,
  `mackeyGlassPaperRHS`, `MackeyGlassNetworkSol`, `mackeyGlass_ccs_invariant`,
  `mackeyGlass_gs_invariant`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06957

open Finset MeasureTheory

/-! ### 1. Hindmarsh–Rose Coupled Neuron Network -/

section HindmarshRose

/-- Parameters `(e, c, b, d, s, r, xR, I)` of the Hindmarsh–Rose neuron model. -/
@[ext]
structure HRParams where
  /-- Cubic coefficient in the fast membrane equation. -/
  e : ℝ
  /-- Constant baseline in the fast recovery equation. -/
  c : ℝ
  /-- Quadratic coefficient in the fast membrane equation. -/
  b : ℝ
  /-- Quadratic coefficient in the fast recovery equation. -/
  d : ℝ
  /-- Sensitivity slope in the slow adaptation equation. -/
  s : ℝ
  /-- Slow timescale parameter in the adaptation equation. -/
  r : ℝ
  /-- Resting potential offset in the slow adaptation equation. -/
  xR : ℝ
  /-- External bias current in the fast membrane equation. -/
  I : ℝ

/-- Paper parameter choice `e = c = 1`, `b = 2.6`, `d = 5`, `s = 4`, `r = 0.01`, `xR = -1.6`,
and `I = 4` placing every isolated Hindmarsh–Rose neuron in its oscillatory regime. -/
noncomputable def hrPaperParams : HRParams :=
  ⟨1, 1, 2.6, 5, 4, 0.01, -1.6, 4⟩

/-- Definitional unfolding of `hrPaperParams`. -/
theorem hrPaperParams_def :
    hrPaperParams = ⟨1, 1, 2.6, 5, 4, 0.01, -1.6, 4⟩ := rfl

/-- Uncoupled `3`-dimensional Hindmarsh–Rose vector field on `(Fin 3 → ℝ)` representing
`(x, y, z)`. -/
noncomputable def hrVectorField (p : HRParams) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 + p.b * x 0 ^ 2 - p.e * x 0 ^ 3 - x 2 + p.I,
    p.c - p.d * x 0 ^ 2 - x 1,
    p.r * p.s * (x 0 - p.xR) - p.r * x 2]

/-- Definitional unfolding of `hrVectorField`. -/
theorem hrVectorField_def (p : HRParams) (x : Fin 3 → ℝ) :
    hrVectorField p x =
      ![x 1 + p.b * x 0 ^ 2 - p.e * x 0 ^ 3 - x 2 + p.I,
        p.c - p.d * x 0 ^ 2 - x 1,
        p.r * p.s * (x 0 - p.xR) - p.r * x 2] := rfl

/-- Zeroth coordinate (`x`) of `hrVectorField`. -/
@[simp, grind =]
theorem hrVectorField_apply_zero (p : HRParams) (x : Fin 3 → ℝ) :
    hrVectorField p x 0 = x 1 + p.b * x 0 ^ 2 - p.e * x 0 ^ 3 - x 2 + p.I := rfl

/-- First coordinate (`y`) of `hrVectorField`. -/
@[simp, grind =]
theorem hrVectorField_apply_one (p : HRParams) (x : Fin 3 → ℝ) :
    hrVectorField p x 1 = p.c - p.d * x 0 ^ 2 - x 1 := rfl

/-- Second coordinate (`z`) of `hrVectorField`. -/
@[simp, grind =]
theorem hrVectorField_apply_two (p : HRParams) (x : Fin 3 → ℝ) :
    hrVectorField p x 2 = p.r * p.s * (x 0 - p.xR) - p.r * x 2 := rfl

/-- Electrical diffusive coupling matrix `diag(ε, 0, 0)` acting on the membrane potential
coordinate of `Fin 3 → ℝ`. -/
noncomputable def hrCouplingOp (ε : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi
    ![ε • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0, 0, 0]

/-- Definitional unfolding of `hrCouplingOp`. -/
theorem hrCouplingOp_def (ε : ℝ) :
    hrCouplingOp ε =
      ContinuousLinearMap.pi
        ![ε • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0, 0, 0] := rfl

/-- Pointwise action of `hrCouplingOp`. -/
theorem hrCouplingOp_apply (ε : ℝ) (x : Fin 3 → ℝ) :
    hrCouplingOp ε x = ![ε * x 0, 0, 0] := by
  ext i; fin_cases i <;> simp [hrCouplingOp]

/-- Zeroth coordinate of `hrCouplingOp ε x`. -/
@[simp, grind =]
theorem hrCouplingOp_apply_zero (ε : ℝ) (x : Fin 3 → ℝ) :
    hrCouplingOp ε x 0 = ε * x 0 := by
  simp [hrCouplingOp_apply]

/-- First coordinate of `hrCouplingOp ε x`. -/
@[simp, grind =]
theorem hrCouplingOp_apply_one (ε : ℝ) (x : Fin 3 → ℝ) :
    hrCouplingOp ε x 1 = 0 := by
  simp [hrCouplingOp_apply]

/-- Second coordinate of `hrCouplingOp ε x`. -/
@[simp, grind =]
theorem hrCouplingOp_apply_two (ε : ℝ) (x : Fin 3 → ℝ) :
    hrCouplingOp ε x 2 = 0 := by
  simp [hrCouplingOp_apply]

/-- Exact Fréchet derivative (Jacobian) of `hrVectorField p` at state `x : Fin 3 → ℝ`. -/
noncomputable def hrJacobian (p : HRParams) (x : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
  ContinuousLinearMap.pi
    ![(2 * p.b * x 0 - 3 * p.e * x 0 ^ 2) • π 0 + π 1 - π 2,
      (-2 * p.d * x 0) • π 0 - π 1,
      (p.r * p.s) • π 0 - p.r • π 2]

/-- Definitional unfolding of `hrJacobian`. -/
theorem hrJacobian_def (p : HRParams) (x : Fin 3 → ℝ) :
    hrJacobian p x =
      let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
      ContinuousLinearMap.pi
        ![(2 * p.b * x 0 - 3 * p.e * x 0 ^ 2) • π 0 + π 1 - π 2,
          (-2 * p.d * x 0) • π 0 - π 1,
          (p.r * p.s) • π 0 - p.r • π 2] := rfl

/-- Pointwise action of `hrJacobian p x` on a tangent vector `v : Fin 3 → ℝ`. -/
theorem hrJacobian_apply (p : HRParams) (x v : Fin 3 → ℝ) :
    hrJacobian p x v =
      ![(2 * p.b * x 0 - 3 * p.e * x 0 ^ 2) * v 0 + v 1 - v 2,
        (-2 * p.d * x 0) * v 0 - v 1,
        p.r * p.s * v 0 - p.r * v 2] := by
  ext i; fin_cases i <;> simp [hrJacobian, smul_eq_mul, mul_assoc]

/-- Zeroth coordinate of `hrJacobian p x v`. -/
@[simp, grind =]
theorem hrJacobian_apply_zero (p : HRParams) (x v : Fin 3 → ℝ) :
    hrJacobian p x v 0 = (2 * p.b * x 0 - 3 * p.e * x 0 ^ 2) * v 0 + v 1 - v 2 := by
  simp [hrJacobian_apply]

/-- First coordinate of `hrJacobian p x v`. -/
@[simp, grind =]
theorem hrJacobian_apply_one (p : HRParams) (x v : Fin 3 → ℝ) :
    hrJacobian p x v 1 = (-2 * p.d * x 0) * v 0 - v 1 := by
  simp [hrJacobian_apply]

/-- Second coordinate of `hrJacobian p x v`. -/
@[simp, grind =]
theorem hrJacobian_apply_two (p : HRParams) (x v : Fin 3 → ℝ) :
    hrJacobian p x v 2 = p.r * p.s * v 0 - p.r * v 2 := by
  simp [hrJacobian_apply]

/-- `hrJacobian p x` is the exact Fréchet derivative of `hrVectorField p` at `x`. -/
theorem hrVectorField_hasFDerivAt (p : HRParams) (x : Fin 3 → ℝ) :
    HasFDerivAt (hrVectorField p) (hrJacobian p x) x := by
  rw [hasFDerivAt_pi']
  intro i
  let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0) (π 0) x := hasFDerivAt_apply (0 : Fin 3) x
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1) (π 1) x := hasFDerivAt_apply (1 : Fin 3) x
  have h2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2) (π 2) x := hasFDerivAt_apply (2 : Fin 3) x
  fin_cases i
  · change HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1 + p.b * y 0 ^ 2 - p.e * y 0 ^ 3 - y 2 + p.I)
      ((π 0).comp (hrJacobian p x)) x
    have hderiv :=
      ((((h1.add ((h0.pow 2).const_mul p.b)).sub ((h0.pow 3).const_mul p.e)).sub h2).add
        (hasFDerivAt_const p.I x))
    refine hderiv.congr_fderiv ?_
    ext v; simp [π, smul_eq_mul]; ring
  · change HasFDerivAt (fun y : Fin 3 → ℝ ↦ p.c - p.d * y 0 ^ 2 - y 1)
      ((π 1).comp (hrJacobian p x)) x
    have hderiv := ((hasFDerivAt_const p.c x).sub ((h0.pow 2).const_mul p.d)).sub h1
    refine hderiv.congr_fderiv ?_
    ext v; simp [π, smul_eq_mul]; ring
  · change HasFDerivAt (fun y : Fin 3 → ℝ ↦ p.r * p.s * (y 0 - p.xR) - p.r * y 2)
      ((π 2).comp (hrJacobian p x)) x
    have hderiv :=
      ((h0.sub (hasFDerivAt_const p.xR x)).const_mul (p.r * p.s)).sub (h2.const_mul p.r)
    refine hderiv.congr_fderiv ?_
    ext v; simp [π, smul_eq_mul]

/-- Coupled Hindmarsh–Rose network ODE solution on graph `G` with parameters `p` and coupling
strength `ε`. -/
def HRNetworkSol {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : HRParams) (ε : ℝ) (x : ℝ → V → (Fin 3 → ℝ)) : Prop :=
  CoupledNetworkSol G (hrVectorField p) (hrCouplingOp ε) id x

/-- Characterization of `HRNetworkSol`. -/
theorem hrNetworkSol_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : HRParams) (ε : ℝ) (x : ℝ → V → (Fin 3 → ℝ)) :
    HRNetworkSol G p ε x ↔ CoupledNetworkSol G (hrVectorField p) (hrCouplingOp ε) id x :=
  Iff.rfl

/-- Coordinatewise characterization of `HRNetworkSol` matching the three-component Hindmarsh–Rose
network differential equations. -/
theorem hrNetworkSol_iff_coords {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : HRParams) (ε : ℝ) (x : ℝ → V → (Fin 3 → ℝ)) :
    HRNetworkSol G p ε x ↔
      ∀ t i,
        HasDerivAt (fun τ ↦ x τ i 0)
          (x t i 1 + p.b * x t i 0 ^ 2 - p.e * x t i 0 ^ 3 - x t i 2 + p.I +
            ε * ∑ j : V, G.adjMatrix ℝ i j * (x t j 0 - x t i 0)) t ∧
        HasDerivAt (fun τ ↦ x τ i 1) (p.c - p.d * x t i 0 ^ 2 - x t i 1) t ∧
        HasDerivAt (fun τ ↦ x τ i 2) (p.r * p.s * (x t i 0 - p.xR) - p.r * x t i 2) t := by
  rw [hrNetworkSol_iff, coupledNetworkSol_iff]
  refine ⟨fun h t i ↦ ?_, fun h t i ↦ ?_⟩
  · have hpi := (hasDerivAt_pi.mp (h t i))
    have h0 := hpi 0
    have h1 := hpi 1
    have h2 := hpi 2
    simp only [networkRHS_def, id_eq, Pi.add_apply, hrVectorField_apply_zero,
      hrVectorField_apply_one, hrVectorField_apply_two, hrCouplingOp_apply_zero,
      hrCouplingOp_apply_one, hrCouplingOp_apply_two, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.sub_apply, add_zero] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rw [hasDerivAt_pi]
    intro k
    obtain ⟨h0, h1, h2⟩ := h t i
    fin_cases k
    · have hsum0 :
          (∑ j : V, G.adjMatrix ℝ i j • (x t j - x t i)) 0 =
            ∑ j : V, G.adjMatrix ℝ i j * (x t j 0 - x t i 0) := by
        rw [Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ ↦ rfl
      change HasDerivAt (fun τ ↦ x τ i 0)
        (hrVectorField p (x t i) 0 +
          hrCouplingOp ε (∑ j : V, G.adjMatrix ℝ i j • (x t j - x t i)) 0) t
      rw [hrVectorField_apply_zero, hrCouplingOp_apply_zero, hsum0]
      exact h0
    · simpa [networkRHS_def, id_eq] using h1
    · simpa [networkRHS_def, id_eq] using h2

/-- Fréchet differentiability of the full coupled Hindmarsh–Rose network vector field. -/
theorem hr_networkRHS_hasFDerivAt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : HRParams) (ε : ℝ) (x : V → (Fin 3 → ℝ)) :
    HasFDerivAt (fun y : V → (Fin 3 → ℝ) ↦ networkRHS G (hrVectorField p) (hrCouplingOp ε) id y)
      (networkRHSFDeriv G (hrJacobian p) (hrCouplingOp ε)
        (fun _ ↦ ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) x) x :=
  networkRHS_hasFDerivAt G (hrCouplingOp ε) (fun i ↦ hrVectorField_hasFDerivAt p (x i))
    (fun i ↦ hasFDerivAt_id (x i))

/-- Complete Cluster Synchronization (CCS) manifold invariance for the Hindmarsh–Rose network. -/
theorem hr_ccs_manifold_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Subgroup (G ≃g G)) (p : HRParams) (ε : ℝ)
    (S : ℝ → OrbitType G K → (Fin 3 → ℝ)) :
    QuotientClusterSol G K (hrVectorField p) (hrCouplingOp ε) id S ↔
      HRNetworkSol G p ε (fun t i ↦ S t (orbitProj G K i)) :=
  (ccs_manifold_invariant G K (hrVectorField p) (hrCouplingOp ε) id S).trans
    (hrNetworkSol_iff G p ε _).symm

/-- Global Synchronization (GS) manifold invariance for the Hindmarsh–Rose network. -/
theorem hr_gs_manifold_invariant {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : HRParams) (ε : ℝ) (s : ℝ → (Fin 3 → ℝ)) :
    (∀ t, HasDerivAt s (hrVectorField p (s t)) t) ↔ HRNetworkSol G p ε (fun t _ ↦ s t) :=
  (gs_manifold_invariant G (hrVectorField p) (hrCouplingOp ε) id s).trans
    (hrNetworkSol_iff G p ε _).symm

/-- Master Stability Function (MSF) modal decoupling equivalence for the linearized variational
system along a Hindmarsh–Rose GS trajectory `s`. -/
theorem hr_gsVariationalSol_iff_msf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : HRParams) (ε : ℝ)
    (s : ℝ → (Fin 3 → ℝ)) (δx : ℝ → V → (Fin 3 → ℝ)) :
    GSVariationalSol G (hrJacobian p) (hrCouplingOp ε)
        (fun _ ↦ ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) s δx ↔
      ∀ k : V, MSFVariationalSol (hrJacobian p) (hrCouplingOp ε)
        (fun _ ↦ ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
        ((G.isHermitian_lapMatrix ℝ).eigenvalues k) s (fun τ ↦ modalCoord G (δx τ) k) :=
  gsVariationalSol_iff_msf G (hrJacobian p) (hrCouplingOp ε)
    (fun _ ↦ ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) s δx

end HindmarshRose

/-! ### 2. Mackey–Glass Coupled Delay Network -/

section MackeyGlass

/-- Strict positivity of the Mackey–Glass nonlinearity denominator `1 + u ^ 10` for all `u : ℝ`. -/
theorem one_add_pow_ten_pos (u : ℝ) : 0 < 1 + u ^ 10 := by
  have h : u ^ 10 = (u ^ 5) ^ 2 := by ring
  linarith [sq_nonneg (u ^ 5)]

/-- Non-vanishing of the Mackey–Glass denominator `1 + u ^ 10` for all `u : ℝ`. -/
theorem one_add_pow_ten_ne_zero (u : ℝ) : 1 + u ^ 10 ≠ 0 :=
  (one_add_pow_ten_pos u).ne'

/-- Nonlinear delayed feedback term `b * u / (1 + u ^ 10)` in the Mackey–Glass model. -/
noncomputable def mackeyGlassDelayTerm (b u : ℝ) : ℝ :=
  b * u / (1 + u ^ 10)

/-- Definitional unfolding of `mackeyGlassDelayTerm`. -/
theorem mackeyGlassDelayTerm_def (b u : ℝ) :
    mackeyGlassDelayTerm b u = b * u / (1 + u ^ 10) := rfl

/-- General uncoupled Mackey–Glass delay differential right-hand side
`-a * cur + b * del / (1 + del ^ 10)`. -/
noncomputable def mackeyGlassNodeRHS (a b cur del : ℝ) : ℝ :=
  -a * cur + mackeyGlassDelayTerm b del

/-- Definitional unfolding of `mackeyGlassNodeRHS`. -/
theorem mackeyGlassNodeRHS_def (a b cur del : ℝ) :
    mackeyGlassNodeRHS a b cur del = -a * cur + mackeyGlassDelayTerm b del := rfl

/-- Paper specialization of the uncoupled Mackey–Glass right-hand side with `a = 0.1` and
`b = 0.2`. -/
noncomputable def mackeyGlassPaperRHS (cur del : ℝ) : ℝ :=
  mackeyGlassNodeRHS 0.1 0.2 cur del

/-- Definitional unfolding of `mackeyGlassPaperRHS`. -/
theorem mackeyGlassPaperRHS_def (cur del : ℝ) :
    mackeyGlassPaperRHS cur del = mackeyGlassNodeRHS 0.1 0.2 cur del := rfl

/-- Explicit algebraic form of `mackeyGlassPaperRHS`. -/
theorem mackeyGlassPaperRHS_eq (cur del : ℝ) :
    mackeyGlassPaperRHS cur del = -0.1 * cur + 0.2 * (del / (1 + del ^ 10)) := by
  rw [mackeyGlassPaperRHS_def, mackeyGlassNodeRHS_def, mackeyGlassDelayTerm_def, mul_div_assoc]

/-- Solution predicate for the diffusively coupled Mackey–Glass delay differential network on `G`
with delay `τ` and coupling strength `ε`. -/
def MackeyGlassNetworkSol {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ ε : ℝ) (x : ℝ → V → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ i : V,
    HasDerivAt (fun s ↦ x s i)
      (-0.1 * x t i + 0.2 * (x (t - τ) i / (1 + (x (t - τ) i) ^ 10)) +
        ε * ∑ j : V, G.adjMatrix ℝ i j * (x t j - x t i)) t

/-- Characterization of `MackeyGlassNetworkSol`. -/
theorem mackeyGlassNetworkSol_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ ε : ℝ) (x : ℝ → V → ℝ) :
    MackeyGlassNetworkSol G τ ε x ↔
      ∀ t : ℝ, 0 ≤ t → ∀ i : V,
        HasDerivAt (fun s ↦ x s i)
          (-0.1 * x t i + 0.2 * (x (t - τ) i / (1 + (x (t - τ) i) ^ 10)) +
            ε * ∑ j : V, G.adjMatrix ℝ i j * (x t j - x t i)) t :=
  Iff.rfl

/-- Laplacian reformulation of the coupled Mackey–Glass network delay system. -/
theorem mackeyGlassNetworkSol_eq_laplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (τ ε : ℝ) (x : ℝ → V → ℝ) :
    MackeyGlassNetworkSol G τ ε x ↔
      ∀ t : ℝ, 0 ≤ t → ∀ i : V,
        HasDerivAt (fun s ↦ x s i)
          (-0.1 * x t i + 0.2 * (x (t - τ) i / (1 + (x (t - τ) i) ^ 10)) -
            ε * ∑ j : V, G.lapMatrix ℝ i j * x t j) t := by
  refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hcpl := diffusiveCoupling_eq_neg_lapMatrix G id (x t) i
  simp only [id_eq, smul_eq_mul] at hcpl
  rw [hcpl, mul_neg, ← sub_eq_add_neg]

/-- Reduced quotient Mackey–Glass delay differential equation on `OrbitType G K`. -/
def MackeyGlassQuotientSol {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : Subgroup (G ≃g G)) (τ ε : ℝ) (S : ℝ → OrbitType G K → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ u : OrbitType G K,
    HasDerivAt (fun s ↦ S s u)
      (-0.1 * S t u + 0.2 * (S (t - τ) u / (1 + (S (t - τ) u) ^ 10)) -
        ε * ∑ v : OrbitType G K, quotientLaplacian G K u v * S t v) t

/-- Characterization of `MackeyGlassQuotientSol`. -/
theorem mackeyGlassQuotientSol_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : Subgroup (G ≃g G)) (τ ε : ℝ) (S : ℝ → OrbitType G K → ℝ) :
    MackeyGlassQuotientSol G K τ ε S ↔
      ∀ t : ℝ, 0 ≤ t → ∀ u : OrbitType G K,
        HasDerivAt (fun s ↦ S s u)
          (-0.1 * S t u + 0.2 * (S (t - τ) u / (1 + (S (t - τ) u) ^ 10)) -
            ε * ∑ v : OrbitType G K, quotientLaplacian G K u v * S t v) t :=
  Iff.rfl

/-- Uncoupled single-unit Mackey–Glass delay differential equation. -/
def MackeyGlassUncoupledSol (τ : ℝ) (s : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivAt s (-0.1 * s t + 0.2 * (s (t - τ) / (1 + (s (t - τ)) ^ 10))) t

/-- Characterization of `MackeyGlassUncoupledSol`. -/
theorem mackeyGlassUncoupledSol_iff (τ : ℝ) (s : ℝ → ℝ) :
    MackeyGlassUncoupledSol τ s ↔
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt s (-0.1 * s t + 0.2 * (s (t - τ) / (1 + (s (t - τ)) ^ 10))) t :=
  Iff.rfl

/-- Complete Cluster Synchronization (CCS) manifold invariance for the delayed Mackey–Glass
network: a quotient delay trajectory `S` solves `MackeyGlassQuotientSol` if and only if its lift
`fun t i ↦ S t (orbitProj G K i)` solves `MackeyGlassNetworkSol`. -/
theorem mackeyGlass_ccs_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Subgroup (G ≃g G)) (τ ε : ℝ)
    (S : ℝ → OrbitType G K → ℝ) :
    MackeyGlassQuotientSol G K τ ε S ↔
      MackeyGlassNetworkSol G τ ε (fun t i ↦ S t (orbitProj G K i)) := by
  rw [mackeyGlassQuotientSol_iff, mackeyGlassNetworkSol_eq_laplacian]
  have hred : ∀ (t : ℝ) (i : V),
      (∑ j : V, G.lapMatrix ℝ i j * S t (orbitProj G K j)) =
        ∑ v : OrbitType G K, quotientLaplacian G K (orbitProj G K i) v * S t v := by
    intro t i
    simpa [smul_eq_mul] using lapMatrix_smul_comp_orbit G K (S t) i
  refine ⟨fun hS t ht i ↦ ?_, fun hx t ht u ↦ ?_⟩
  · rw [hred t i]
    exact hS t ht (orbitProj G K i)
  · obtain ⟨i, hi⟩ := Quotient.exists_rep u
    have hproj : orbitProj G K i = u := by rw [orbitProj_def, hi]
    have hxi := hx t ht i
    rwa [hred t i, hproj] at hxi

/-- Global Synchronization (GS) manifold invariance for the delayed Mackey–Glass network on a
nonempty vertex set: `s` solves the uncoupled Mackey–Glass DDE if and only if `fun t _ ↦ s t`
solves the coupled network DDE. -/
theorem mackeyGlass_gs_invariant {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (τ ε : ℝ) (s : ℝ → ℝ) :
    MackeyGlassUncoupledSol τ s ↔ MackeyGlassNetworkSol G τ ε (fun t _ ↦ s t) := by
  rw [mackeyGlassUncoupledSol_iff, mackeyGlassNetworkSol_iff]
  refine ⟨fun hs t ht i ↦ ?_, fun hx t ht ↦ ?_⟩
  · simpa using hs t ht
  · obtain ⟨i⟩ := ‹Nonempty V›
    simpa using hx t ht i

/-- Every uncoupled Mackey–Glass trajectory defines a globally synchronized solution of the
CCS quotient delay equation. -/
theorem mackeyGlass_gs_is_ccs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Subgroup (G ≃g G)) (τ ε : ℝ) (s : ℝ → ℝ) :
    MackeyGlassUncoupledSol τ s → MackeyGlassQuotientSol G K τ ε (fun t _ ↦ s t) := by
  intro hs t ht u
  have hsum : (∑ v : OrbitType G K, quotientLaplacian G K u v * s t) = 0 := by
    rw [← Finset.sum_mul, sum_quotientLaplacian_row, zero_mul]
  simpa [hsum] using hs t ht

end MackeyGlass

/-! ### 3. Synchronization Error Order Parameters -/

section SyncOrderParameters

/-- Instantaneous mean value of a trajectory `x` across the cluster vertex set `C` at time `t`. -/
noncomputable def clusterMean {V : Type*} (C : Finset V) (x : ℝ → V → ℝ) (t : ℝ) : ℝ :=
  (∑ i ∈ C, x t i) / C.card

/-- Definitional unfolding of `clusterMean`. -/
theorem clusterMean_def {V : Type*} (C : Finset V) (x : ℝ → V → ℝ) (t : ℝ) :
    clusterMean C x t = (∑ i ∈ C, x t i) / C.card := rfl

/-- If `x t` takes a constant value `c` on a nonempty cluster `C`, then `clusterMean C x t = c`. -/
theorem clusterMean_const {V : Type*} {C : Finset V} (hC : C.Nonempty) (x : ℝ → V → ℝ) (t c : ℝ)
    (hx : ∀ i ∈ C, x t i = c) : clusterMean C x t = c := by
  rw [clusterMean_def, Finset.sum_congr rfl hx, Finset.sum_const, nsmul_eq_mul]
  have hcard : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  field_simp

/-- Instantaneous root-mean-square deviation of `x` across cluster `C` at time `t`. -/
noncomputable def clusterInstantDev {V : Type*} (C : Finset V) (x : ℝ → V → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt ((∑ i ∈ C, (x t i - clusterMean C x t) ^ 2) / C.card)

/-- Definitional unfolding of `clusterInstantDev`. -/
theorem clusterInstantDev_def {V : Type*} (C : Finset V) (x : ℝ → V → ℝ) (t : ℝ) :
    clusterInstantDev C x t =
      Real.sqrt ((∑ i ∈ C, (x t i - clusterMean C x t) ^ 2) / C.card) := rfl

/-- Time-averaged cluster synchronization error `S_k` over `[0, T]` (`T > 0`). -/
noncomputable def clusterSyncError {V : Type*} (C : Finset V) (x : ℝ → V → ℝ) (T : ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, clusterInstantDev C x t

/-- Definitional unfolding of `clusterSyncError`. -/
theorem clusterSyncError_def {V : Type*} (C : Finset V) (x : ℝ → V → ℝ) (T : ℝ) :
    clusterSyncError C x T = (1 / T) * ∫ t in (0 : ℝ)..T, clusterInstantDev C x t := rfl

/-- Mean synchronization error `\bar{S}` averaged over an indexed family `cs` of clusters. -/
noncomputable def avgClusterSyncError {V ι : Type*} (cs : Finset ι) (C : ι → Finset V)
    (x : ℝ → V → ℝ) (T : ℝ) : ℝ :=
  (∑ k ∈ cs, clusterSyncError (C k) x T) / cs.card

/-- Definitional unfolding of `avgClusterSyncError`. -/
theorem avgClusterSyncError_def {V ι : Type*} (cs : Finset ι) (C : ι → Finset V)
    (x : ℝ → V → ℝ) (T : ℝ) :
    avgClusterSyncError cs C x T = (∑ k ∈ cs, clusterSyncError (C k) x T) / cs.card := rfl

/-- Global synchronization error `S_C` taken over the entire vertex set `Finset.univ`. -/
noncomputable def globalSyncError {V : Type*} [Fintype V] (x : ℝ → V → ℝ) (T : ℝ) : ℝ :=
  clusterSyncError Finset.univ x T

/-- Definitional unfolding of `globalSyncError`. -/
theorem globalSyncError_def {V : Type*} [Fintype V] (x : ℝ → V → ℝ) (T : ℝ) :
    globalSyncError x T = clusterSyncError Finset.univ x T := rfl

/-- Instantaneous cluster deviation is always nonnegative. -/
theorem clusterInstantDev_nonneg {V : Type*} (C : Finset V) (x : ℝ → V → ℝ) (t : ℝ) :
    0 ≤ clusterInstantDev C x t :=
  Real.sqrt_nonneg _

/-- Time-averaged cluster synchronization error is nonnegative for `0 < T`. -/
theorem clusterSyncError_nonneg {V : Type*} {C : Finset V} {x : ℝ → V → ℝ} {T : ℝ}
    (hT : 0 < T) : 0 ≤ clusterSyncError C x T := by
  rw [clusterSyncError_def]
  exact mul_nonneg (div_nonneg zero_le_one hT.le)
    (intervalIntegral.integral_nonneg_of_forall hT.le fun t ↦ clusterInstantDev_nonneg C x t)

/-- Average cluster synchronization error `\bar{S}` is nonnegative for `0 < T`. -/
theorem avgClusterSyncError_nonneg {V ι : Type*} {cs : Finset ι} {C : ι → Finset V}
    {x : ℝ → V → ℝ} {T : ℝ} (hT : 0 < T) : 0 ≤ avgClusterSyncError cs C x T := by
  rw [avgClusterSyncError_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ clusterSyncError_nonneg hT) (Nat.cast_nonneg _)

/-- Global synchronization error `S_C` is nonnegative for `0 < T`. -/
theorem globalSyncError_nonneg {V : Type*} [Fintype V] {x : ℝ → V → ℝ} {T : ℝ}
    (hT : 0 < T) : 0 ≤ globalSyncError x T :=
  clusterSyncError_nonneg hT

private lemma continuous_finset_sum_real {V : Type*} (C : Finset V) {f : V → ℝ → ℝ}
    (hf : ∀ i ∈ C, Continuous (f i)) : Continuous fun t ↦ ∑ i ∈ C, f i t := by
  classical
  induction C using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have ha_cont : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hs_cont : Continuous fun t ↦ ∑ i ∈ s, f i t :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact ha_cont.add hs_cont

/-- Continuity of `clusterMean C x` for continuous trajectories `x`. -/
theorem continuous_clusterMean {V : Type*} (C : Finset V) {x : ℝ → V → ℝ} (hx : Continuous x) :
    Continuous (clusterMean C x) := by
  have hsum : Continuous fun t ↦ ∑ i ∈ C, x t i :=
    continuous_finset_sum_real C fun i _ ↦ (continuous_apply i).comp hx
  change Continuous fun t ↦ (∑ i ∈ C, x t i) / C.card
  exact hsum.div_const (C.card : ℝ)

/-- Continuity of `clusterInstantDev C x` for continuous trajectories `x`. -/
theorem continuous_clusterInstantDev {V : Type*} (C : Finset V) {x : ℝ → V → ℝ}
    (hx : Continuous x) : Continuous (clusterInstantDev C x) := by
  have hmean := continuous_clusterMean C hx
  have hsq : Continuous fun t ↦ ∑ i ∈ C, (x t i - clusterMean C x t) ^ 2 :=
    continuous_finset_sum_real C fun i _ ↦ (((continuous_apply i).comp hx).sub hmean).pow 2
  change Continuous fun t ↦ Real.sqrt ((∑ i ∈ C, (x t i - clusterMean C x t) ^ 2) / C.card)
  exact (hsq.div_const (C.card : ℝ)).sqrt

/-- On a nonempty cluster `C`, the instantaneous deviation vanishes at time `t` if and only if
all nodes in `C` take the same state value at time `t`. -/
theorem clusterInstantDev_eq_zero_iff {V : Type*} {C : Finset V} (hC : C.Nonempty)
    (x : ℝ → V → ℝ) (t : ℝ) :
    clusterInstantDev C x t = 0 ↔ ∀ i ∈ C, ∀ j ∈ C, x t i = x t j := by
  have hcard : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  have hnonneg : 0 ≤ (∑ i ∈ C, (x t i - clusterMean C x t) ^ 2) / C.card :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  rw [clusterInstantDev_def, Real.sqrt_eq_zero hnonneg, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h i hi j hj ↦ ?_, fun h i hi ↦ ?_⟩
  · have hi0 := sub_eq_zero.mp (sq_eq_zero_iff.mp (h i hi))
    have hj0 := sub_eq_zero.mp (sq_eq_zero_iff.mp (h j hj))
    exact hi0.trans hj0.symm
  · have hmean : clusterMean C x t = x t i :=
      clusterMean_const hC x t (x t i) fun j hj ↦ h j hj i hi
    simp [hmean]

/-- For a continuous trajectory `x` on `[0, T]` (`T > 0`) and nonempty cluster `C`, the cluster
synchronization error `S_k` vanishes if and only if every pair of nodes in `C` evolves in unison
across the entire interval `[0, T]`. -/
theorem clusterSyncError_eq_zero_iff_of_continuous {V : Type*} {C : Finset V} (hC : C.Nonempty)
    {x : ℝ → V → ℝ} (hx : Continuous x) {T : ℝ} (hT : 0 < T) :
    clusterSyncError C x T = 0 ↔ ∀ t ∈ Set.Icc 0 T, ∀ i ∈ C, ∀ j ∈ C, x t i = x t j := by
  have hinv : (1 / T) ≠ 0 := one_div_ne_zero hT.ne'
  rw [clusterSyncError_def, mul_eq_zero, or_iff_right hinv]
  have hf_cont : Continuous (clusterInstantDev C x) := continuous_clusterInstantDev C hx
  have hzero_iff :
      (∫ t in (0 : ℝ)..T, clusterInstantDev C x t) = 0 ↔
        ∀ t ∈ Set.Icc 0 T, clusterInstantDev C x t = 0 := by
    refine ⟨fun hint t ht ↦ ?_, fun ht ↦ ?_⟩
    · refine le_antisymm ?_ (clusterInstantDev_nonneg C x t)
      by_contra! hpos
      have hint_pos := intervalIntegral.integral_pos hT hf_cont.continuousOn
        (fun u _ ↦ clusterInstantDev_nonneg C x u) ⟨t, ht, hpos⟩
      linarith
    · have hcongr : Set.EqOn (clusterInstantDev C x) (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 T) := by
        intro s hs
        rw [Set.uIcc_of_le hT.le] at hs
        exact ht s hs
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  rw [hzero_iff]
  refine ⟨fun h t ht ↦ (clusterInstantDev_eq_zero_iff hC x t).mp (h t ht), fun h t ht ↦
    (clusterInstantDev_eq_zero_iff hC x t).mpr (h t ht)⟩

/-- For a continuous trajectory `x` on `[0, T]` (`T > 0`) and nonempty vertex set `V`, the
global synchronization error `S_C` vanishes if and only if all nodes coincide on `[0, T]`. -/
theorem globalSyncError_eq_zero_iff_of_continuous {V : Type*} [Fintype V] [Nonempty V]
    {x : ℝ → V → ℝ} (hx : Continuous x) {T : ℝ} (hT : 0 < T) :
    globalSyncError x T = 0 ↔ ∀ t ∈ Set.Icc 0 T, ∀ i j : V, x t i = x t j := by
  rw [globalSyncError_def,
    clusterSyncError_eq_zero_iff_of_continuous Finset.univ_nonempty hx hT]
  simp

/-- For `0 < T` and a nonempty cluster index set `cs`, the average cluster synchronization error
`\bar{S}` vanishes if and only if every cluster synchronization error `S_k` (`k ∈ cs`) vanishes. -/
theorem avgClusterSyncError_eq_zero_iff {V ι : Type*} {cs : Finset ι} (hcs : cs.Nonempty)
    (C : ι → Finset V) (x : ℝ → V → ℝ) {T : ℝ} (hT : 0 < T) :
    avgClusterSyncError cs C x T = 0 ↔ ∀ k ∈ cs, clusterSyncError (C k) x T = 0 := by
  have hcard : (cs.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcs.card_pos.ne'
  rw [avgClusterSyncError_def, div_eq_zero_iff, or_iff_left hcard]
  exact Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ clusterSyncError_nonneg hT

/-- Global synchronization implies complete cluster synchronization: if `globalSyncError x T = 0`
for a continuous trajectory `x` on `[0, T]` (`T > 0`), then `avgClusterSyncError cs C x T = 0` for
any nonempty collection of nonempty clusters. -/
theorem globalSyncError_eq_zero_imp_avgClusterSyncError_eq_zero {V ι : Type*} [Fintype V]
    {cs : Finset ι} (hcs : cs.Nonempty) (C : ι → Finset V) (hC : ∀ k ∈ cs, (C k).Nonempty)
    {x : ℝ → V → ℝ} (hx : Continuous x) {T : ℝ} (hT : 0 < T) :
    globalSyncError x T = 0 → avgClusterSyncError cs C x T = 0 := by
  intro hgs
  obtain ⟨k₀, hk₀⟩ := id hcs
  obtain ⟨i₀, _⟩ := hC k₀ hk₀
  have huniv : (Finset.univ : Finset V).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  have h_all : ∀ t ∈ Set.Icc 0 T, ∀ i ∈ (Finset.univ : Finset V),
      ∀ j ∈ (Finset.univ : Finset V), x t i = x t j :=
    (clusterSyncError_eq_zero_iff_of_continuous huniv hx hT).mp
      (by simpa [globalSyncError_def] using hgs)
  rw [avgClusterSyncError_eq_zero_iff hcs C x hT]
  intro k hk
  rw [clusterSyncError_eq_zero_iff_of_continuous (hC k hk) hx hT]
  intro t ht i _ j _
  exact h_all t ht i (Finset.mem_univ i) j (Finset.mem_univ j)

/-- Vertex finset forming the `K`-orbit cluster `u : OrbitType G K`. -/
noncomputable def orbitCluster {V : Type*} [Fintype V] (G : SimpleGraph V)
    (K : Subgroup (G ≃g G)) (u : OrbitType G K) : Finset V :=
  Finset.univ.filter fun i ↦ orbitProj G K i = u

/-- Definitional unfolding of `orbitCluster`. -/
theorem orbitCluster_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (K : Subgroup (G ≃g G)) (u : OrbitType G K) :
    orbitCluster G K u = Finset.univ.filter fun i ↦ orbitProj G K i = u := rfl

/-- Every orbit cluster `orbitCluster G K u` is nonempty. -/
theorem orbitCluster_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V)
    (K : Subgroup (G ≃g G)) (u : OrbitType G K) : (orbitCluster G K u).Nonempty := by
  obtain ⟨i, hi⟩ := Quotient.exists_rep u
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Along any lifted CCS trajectory `fun t i ↦ S t (orbitProj G K i)`, the cluster synchronization
error `clusterSyncError` vanishes identically on each `K`-orbit cluster. -/
theorem clusterSyncError_orbitCluster_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    (K : Subgroup (G ≃g G)) (u : OrbitType G K) (S : ℝ → OrbitType G K → ℝ) (T : ℝ) :
    clusterSyncError (orbitCluster G K u) (fun t i ↦ S t (orbitProj G K i)) T = 0 := by
  have hdev : ∀ t : ℝ, clusterInstantDev (orbitCluster G K u)
      (fun s i ↦ S s (orbitProj G K i)) t = 0 := by
    intro t
    refine (clusterInstantDev_eq_zero_iff (orbitCluster_nonempty G K u) _ t).mpr ?_
    intro i hi j hj
    simp only [orbitCluster_def, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    rw [hi, hj]
  simp [clusterSyncError_def, hdev]

/-- Along any lifted CCS trajectory `fun t i ↦ S t (orbitProj G K i)`, the average cluster
synchronization error `avgClusterSyncError` vanishes for any collection of orbit clusters. -/
theorem avgClusterSyncError_orbitCluster_eq_zero {V ι : Type*} [Fintype V] (G : SimpleGraph V)
    (K : Subgroup (G ≃g G)) (cs : Finset ι) (u : ι → OrbitType G K)
    (S : ℝ → OrbitType G K → ℝ) (T : ℝ) :
    avgClusterSyncError cs (fun k ↦ orbitCluster G K (u k))
      (fun t i ↦ S t (orbitProj G K i)) T = 0 := by
  simp [avgClusterSyncError_def, clusterSyncError_orbitCluster_eq_zero]

/-- Along any globally synchronized trajectory `fun (t : ℝ) (_ : V) ↦ s t`, `globalSyncError`
vanishes identically. -/
theorem globalSyncError_gs_eq_zero {V : Type*} [Fintype V] (s : ℝ → ℝ) (T : ℝ) :
    globalSyncError (fun (t : ℝ) (_ : V) ↦ s t) T = 0 := by
  by_cases hV : Nonempty V
  · have hdev : ∀ t : ℝ, clusterInstantDev (Finset.univ : Finset V)
        (fun (τ : ℝ) (_ : V) ↦ s τ) t = 0 :=
      fun t ↦ (clusterInstantDev_eq_zero_iff Finset.univ_nonempty _ t).mpr fun _ _ _ _ ↦ rfl
    simp [globalSyncError_def, clusterSyncError_def, hdev]
  · simp [globalSyncError_def, clusterSyncError_def, clusterInstantDev_def,
      Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hV)]

end SyncOrderParameters

end Papers.arxiv_2102_06957
