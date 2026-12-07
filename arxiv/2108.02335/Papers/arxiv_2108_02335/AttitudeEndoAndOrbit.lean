module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Danylo Malyuta, Yue Yu, Purnanand Elango, and Behçet Açıkmeşe, "Advances in Trajectory Optimization
for Space Vehicle Control", arXiv:2108.02335v2, https://arxiv.org/abs/2108.02335v2.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import PaperLib.Optimization.Control.DirectTranscription
import Mathlib.Analysis.Calculus.Deriv.Prod
import Papers.arxiv_2108_02335.ConvexificationAndSwitching

/-!
# Attitude Reorientation, Endo-Atmospheric Flight, and Orbit Transfer (`arXiv:2108.02335`)

Lean 4 formalization of Sections 3.4, 3.5 (`3.5.1`–`3.5.2`), and 3.6 of Malyuta, Yu, Elango, and
Açıkmeşe, *Advances in Trajectory Optimization for Space Vehicle Control* (`arXiv:2108.02335v2`):
constrained attitude reorientation (`3.4`), ascent flight and reduced transversality (`3.5.1`),
atmospheric entry and bank-angle convexification (`3.5.2`), and orbit transfer with Keplerian
conservation laws (`3.6`).

## Main declarations

- **Sec. 3.4**: `Quaternion.dotProduct_self_eq_one_of_kinematics`,
  `Quaternion.rotMatrix_mem_specialOrthogonalGroup_of_kinematics`,
  `Dynamics.hasDerivAt_kineticEnergy_of_euler`, `Dynamics.kineticEnergy_const_of_torqueFree_euler`,
  `Dynamics.hasDerivAt_inertialAngularMomentum_of_torqueFree_euler`,
  `Dynamics.inertialAngularMomentum_const_of_torqueFree_kinematics`, `Dynamics.boresightKeepOutMat`,
  `Dynamics.boresightKeepOutMat_isSymm`, `Dynamics.dotProduct_boresightKeepOutMat_mulVec`,
  `Dynamics.boresightKeepOut_iff`, `Dynamics.boresightKeepOut_convexification_iff`,
  `Dynamics.boresightKeepOut_witness`, `Dynamics.reorientationCost`,
  `Dynamics.IsReorientationFeasible`, `Dynamics.reorientation_feasible_witness`.
- **Sec. 3.5.1**: `Dynamics.IsGoddardFeasible`, `Dynamics.span_range_eq_ker_mulVecLin`,
  `Dynamics.reduced_transversality_iff`, `Dynamics.circularOrbit_transversality_witness`,
  `Dynamics.IsAscentFeasible`, `Dynamics.aoaLiftSet`, `Dynamics.aoaEqSet`,
  `Dynamics.convex_aoaLiftSet`, `Dynamics.not_convex_aoaEqSet`, `Dynamics.aoaLift_witness`.
- **Sec. 3.5.2**: `Dynamics.atmosphericDensity`, `Dynamics.atmosphericDensity_pos`,
  `Dynamics.atmosphericDensity_antitone_of_norm_le`, `Dynamics.atmosphericDensity_eq_of_norm_eq`,
  `Dynamics.rot2D`, `Dynamics.rot2D_mem_specialOrthogonalGroup`,
  `Dynamics.rot2D_pi_div_two_dotProduct_rot2D_pi`, `Dynamics.planarLift`, `Dynamics.planarDrag`,
  `Dynamics.norm_planarLift_add_planarDrag`, `Dynamics.norm_planarLift_add_planarDrag_le_iff`,
  `Dynamics.detraKempRiddellHeatRate`, `Dynamics.detraKempRiddellHeatRate_sSup_iff_epigraph`,
  `Dynamics.entry_peakHeat_epigraph_iff_of_continuousOn`, `Dynamics.IsEntryFeasible`,
  `Dynamics.bankAngleEqSet`, `Dynamics.bankAngleLiftSet`,
  `Dynamics.bankAngle_constraint_iff_rewrite`, `Dynamics.mem_bankAngleEqSet_iff_exists_bankAngle`,
  `Dynamics.convex_bankAngleLiftSet`, `Dynamics.not_convex_bankAngleEqSet`,
  `Dynamics.bankAngle_lcvx_witness`.
- **Sec. 3.6**: `Dynamics.IsOrbitTransferFeasible`, `Dynamics.orbitTransferCost`,
  `Dynamics.keplerAngularMomentum`, `Dynamics.keplerEnergy`, `Dynamics.keplerEccentricityVec`,
  `Dynamics.hasDerivAt_keplerAngularMomentum`, `Dynamics.keplerAngularMomentum_const`,
  `Dynamics.hasDerivAt_keplerEnergy`, `Dynamics.keplerEnergy_const`,
  `Dynamics.hasDerivAt_keplerEccentricityVec`, `Dynamics.keplerEccentricityVec_const`,
  `Dynamics.orbitTransfer_unforced_kepler_conserved`, `Dynamics.circularKeplerOrbit_witness`.

All declarations are placed inside `namespace Papers.arxiv_2108_02335`.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2108_02335

/-! ## Section 3.4: Constrained Attitude Reorientation -/

namespace Quaternion
open _root_.Quaternion

private lemma const_on_Icc_of_hasDerivAt_zero_off_finset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {a b : ℝ} (_hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (F : Finset ℝ)
    (hderiv : ∀ t ∈ Set.Ioo a b \ (F : Set ℝ), HasDerivAt f 0 t) :
    ∀ t ∈ Set.Icc a b, f t = f a := fun t ht ↦ by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
    (hcont.mono ((Set.uIcc_of_le ht.1).symm ▸ Set.Icc_subset_Icc_right ht.2)) (fun s hs ↦ by
      rw [min_eq_left ht.1, max_eq_right ht.1] at hs
      exact hderiv s ⟨⟨hs.1.1, hs.1.2.trans_le ht.2⟩, hs.2⟩)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : E)) volume a t)
  rw [intervalIntegral.integral_zero] at hint; exact sub_eq_zero.mp hint.symm

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a u hau ih =>
    refine ContinuousOn.congr ((hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))) fun x _ ↦ ?_
    change _ = f a x + ∑ i ∈ u, f i x; rw [Finset.sum_insert hau]

private lemma continuousOn_dotProduct {n : Type*} [Fintype n] {f g : ℝ → n → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun t ↦ f t ⬝ᵥ g t) s := by
  simp_rw [dotProduct]
  exact continuousOn_sum_finset Finset.univ fun i _ ↦
    (continuousOn_pi.mp hf i).mul (continuousOn_pi.mp hg i)

/-- Unit-norm invariance along piecewise-differentiable quaternion kinematics on `[0, tf]`. -/
theorem dotProduct_self_eq_one_of_kinematics_off_finset {tf : ℝ} (htf : 0 ≤ tf)
    {q : ℝ → Fin 4 → ℝ} {ω : ℝ → Fin 3 → ℝ} (hq_cont : ContinuousOn q (Set.Icc 0 tf))
    {F : Finset ℝ} (hq_kin : ∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt q
      ((1 / 2 : ℝ) • (kinematicMatrix (finFourLinearEquiv (q t)) *ᵥ ω t)) t)
    (hq0 : q 0 ⬝ᵥ q 0 = 1) : ∀ t ∈ Set.Icc 0 tf, q t ⬝ᵥ q t = 1 := fun t ht ↦ by
  rw [const_on_Icc_of_hasDerivAt_zero_off_finset htf (continuousOn_dotProduct hq_cont hq_cont) F
    (fun s hs ↦ hasDerivAt_dotProduct_self_of_kinematics (hq_kin s hs)) t ht, hq0]

/-- Unit-norm invariance along everywhere-differentiable quaternion kinematics on `(0, tf)`. -/
theorem dotProduct_self_eq_one_of_kinematics {tf : ℝ} (htf : 0 ≤ tf) {q : ℝ → Fin 4 → ℝ}
    {ω : ℝ → Fin 3 → ℝ} (hq_cont : ContinuousOn q (Set.Icc 0 tf))
    (hq_kin : ∀ t ∈ Set.Ioo 0 tf, HasDerivAt q
      ((1 / 2 : ℝ) • (kinematicMatrix (finFourLinearEquiv (q t)) *ᵥ ω t)) t)
    (hq0 : q 0 ⬝ᵥ q 0 = 1) : ∀ t ∈ Set.Icc 0 tf, q t ⬝ᵥ q t = 1 :=
  dotProduct_self_eq_one_of_kinematics_off_finset htf hq_cont (F := ∅)
    (fun t ht ↦ hq_kin t ht.1) hq0

/-- `SO(3)` rotation invariance and kinematics along quaternion kinematics on `[0, tf]`. -/
theorem rotMatrix_mem_specialOrthogonalGroup_of_kinematics {tf : ℝ} (htf : 0 ≤ tf)
    {q : ℝ → Fin 4 → ℝ} {ω : ℝ → Fin 3 → ℝ} (hq_cont : ContinuousOn q (Set.Icc 0 tf))
    {F : Finset ℝ} (hq_kin : ∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt q
      ((1 / 2 : ℝ) • (kinematicMatrix (finFourLinearEquiv (q t)) *ᵥ ω t)) t)
    (hq0 : q 0 ⬝ᵥ q 0 = 1) :
    (∀ t ∈ Set.Icc 0 tf,
      rotMatrix (finFourLinearEquiv (q t)) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
    (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt (fun s ↦ rotMatrix (finFourLinearEquiv (q s)))
      (rotMatrix (finFourLinearEquiv (q t)) * TauCeti.crossProductMatrix ℝ (ω t)) t) :=
  ⟨fun t ht ↦ rotMatrix_mem_specialOrthogonalGroup ((dotProduct_self_eq_normSq _).symm ▸
      dotProduct_self_eq_one_of_kinematics_off_finset htf hq_cont hq_kin hq0 t ht),
    fun t ht ↦ hasDerivAt_rotMatrix_of_kinematics (hq_kin t ht)⟩

end Quaternion

namespace Dynamics
open _root_.Dynamics

section EulerAndKeepOut

private lemma hasDerivAt_dotProduct_fun {n : Type*} [Fintype n] {f g : ℝ → n → ℝ}
    {f' g' : n → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s ⬝ᵥ g s) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t :=
  (HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hf i).fun_mul
    (hasDerivAt_pi.mp hg i)).congr_deriv (by simp [dotProduct, Finset.sum_add_distrib])

private lemma hasDerivAt_mulVec_const {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    {x : ℝ → n → ℝ} {x' : n → ℝ} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ A *ᵥ x s) (A *ᵥ x') t :=
  hasDerivAt_pi.mpr fun i ↦ HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pi.mp hx j).const_mul (A i j)

private lemma hasDerivAt_matrix_mulVec {m n : Type*} [Fintype n] {A : ℝ → Matrix m n ℝ}
    {A' : Matrix m n ℝ} {x : ℝ → n → ℝ} {x' : n → ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ A s *ᵥ x s) (A' *ᵥ x t + A t *ᵥ x') t :=
  hasDerivAt_pi.mpr fun i ↦ (HasDerivAt.fun_sum fun j _ ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j).fun_mul (hasDerivAt_pi.mp hx j)).congr_deriv
    (by simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib])

private lemma hasDerivAt_cos_mul (a t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (a * s)) (-a * Real.sin (a * t)) t :=
  ((Real.hasDerivAt_cos (a * t)).comp t ((hasDerivAt_id' t).const_mul a)).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (a t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (a * s)) (a * Real.cos (a * t)) t :=
  ((Real.hasDerivAt_sin (a * t)).comp t ((hasDerivAt_id' t).const_mul a)).congr_deriv (by ring)

/-- **Kinetic-energy power identity for Euler's rigid-body equation**: if `J` is symmetric and
`J *ᵥ ω' = u t - ω t ⨯₃ (J *ᵥ ω t)`, then `(d/dt)(1/2 * ω · (J ω)) = ω · u`. -/
theorem hasDerivAt_kineticEnergy_of_euler {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsSymm)
    {ω : ℝ → Fin 3 → ℝ} {ω' : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hω : HasDerivAt ω ω' t) (heuler : J *ᵥ ω' = u t - ω t ⨯₃ (J *ᵥ ω t)) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (ω s ⬝ᵥ (J *ᵥ ω s))) (ω t ⬝ᵥ u t) t := by
  refine ((hasDerivAt_dotProduct_fun hω (hasDerivAt_mulVec_const J hω)).const_mul
    (1 / 2 : ℝ)).congr_deriv ?_
  rw [show ω' ⬝ᵥ (J *ᵥ ω t) = ω t ⬝ᵥ (J *ᵥ ω') by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ.eq, dotProduct_comm],
    heuler, dotProduct_sub, dot_self_cross, sub_zero]; ring

/-- Along a torque-free (`u = 0`) piecewise-differentiable Euler trajectory on `[0, tf]`, the
rotational kinetic energy `(1 / 2) * (ω t ⬝ᵥ (J *ᵥ ω t))` is constant. -/
theorem kineticEnergy_const_of_torqueFree_euler {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsSymm)
    {tf : ℝ} (htf : 0 ≤ tf) {ω : ℝ → Fin 3 → ℝ} (hω_cont : ContinuousOn ω (Set.Icc 0 tf))
    {F : Finset ℝ} (hω_ode : ∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ),
      ∃ ω' : Fin 3 → ℝ, HasDerivAt ω ω' t ∧ J *ᵥ ω' = -(ω t ⨯₃ (J *ᵥ ω t))) :
    ∀ t ∈ Set.Icc 0 tf, (1 / 2 : ℝ) * (ω t ⬝ᵥ (J *ᵥ ω t)) = (1 / 2 : ℝ) * (ω 0 ⬝ᵥ (J *ᵥ ω 0)) := by
  have hJω : ContinuousOn (fun t ↦ J *ᵥ ω t) (Set.Icc 0 tf) :=
    continuousOn_pi.mpr fun i ↦ Quaternion.continuousOn_sum_finset Finset.univ fun j _ ↦
      continuousOn_const.mul (continuousOn_pi.mp hω_cont j)
  refine Quaternion.const_on_Icc_of_hasDerivAt_zero_off_finset htf
    (continuousOn_const.mul (Quaternion.continuousOn_dotProduct hω_cont hJω)) F fun t ht ↦ ?_
  obtain ⟨ω', hω', he⟩ := hω_ode t ht
  simpa using hasDerivAt_kineticEnergy_of_euler hJ (u := fun _ ↦ 0) hω' (by simpa using he)

/-- **Inertial angular momentum conservation for torque-free rigid-body motion**: if
`R'(t) = R(t) * crossProductMatrix ℝ (ω t)` and `J *ᵥ ω' = -(ω t ⨯₃ (J *ᵥ ω t))`, then
`(d/dt)(R(t) *ᵥ (J *ᵥ ω t)) = 0`. -/
theorem hasDerivAt_inertialAngularMomentum_of_torqueFree_euler
    (J : Matrix (Fin 3) (Fin 3) ℝ) {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {ω : ℝ → Fin 3 → ℝ} {ω' : Fin 3 → ℝ} {t : ℝ}
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (ω t)) t)
    (hω : HasDerivAt ω ω' t) (heuler : J *ᵥ ω' = -(ω t ⨯₃ (J *ᵥ ω t))) :
    HasDerivAt (fun s ↦ R s *ᵥ (J *ᵥ ω s)) 0 t := by
  refine (hasDerivAt_matrix_mulVec hR (hasDerivAt_mulVec_const J hω)).congr_deriv ?_
  rw [← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec, heuler, Matrix.mulVec_neg,
    add_neg_cancel]

private lemma continuousOn_rotMatrix {tf : ℝ} {q : ℝ → Fin 4 → ℝ}
    (hq : ContinuousOn q (Set.Icc 0 tf)) :
    ContinuousOn (fun s ↦ Quaternion.rotMatrix (Quaternion.finFourLinearEquiv (q s)))
      (Set.Icc 0 tf) := by
  have hq_i := fun k : Fin 4 ↦ continuousOn_pi.mp hq k
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  simp_rw [Quaternion.rotMatrix_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Quaternion.finFourLinearEquiv_apply] <;>
    fun_prop (disch := exact hq_i _)

/-- Along torque-free rigid-body motion coupled with quaternion kinematics on `[0, tf]`, the
inertial angular momentum `R(q t) *ᵥ (J *ᵥ ω t)` is conserved. -/
theorem inertialAngularMomentum_const_of_torqueFree_kinematics (J : Matrix (Fin 3) (Fin 3) ℝ)
    {tf : ℝ} (htf : 0 ≤ tf) {q : ℝ → Fin 4 → ℝ} {ω : ℝ → Fin 3 → ℝ}
    (hq_cont : ContinuousOn q (Set.Icc 0 tf)) (hω_cont : ContinuousOn ω (Set.Icc 0 tf))
    {F : Finset ℝ} (hq_kin : ∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt q
      ((1 / 2 : ℝ) • (Quaternion.kinematicMatrix (Quaternion.finFourLinearEquiv (q t)) *ᵥ ω t)) t)
    (hω_ode : ∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ),
      ∃ ω' : Fin 3 → ℝ, HasDerivAt ω ω' t ∧ J *ᵥ ω' = -(ω t ⨯₃ (J *ᵥ ω t))) :
    ∀ t ∈ Set.Icc 0 tf,
      Quaternion.rotMatrix (Quaternion.finFourLinearEquiv (q t)) *ᵥ (J *ᵥ ω t) =
        Quaternion.rotMatrix (Quaternion.finFourLinearEquiv (q 0)) *ᵥ (J *ᵥ ω 0) := by
  let R := fun s ↦ Quaternion.rotMatrix (Quaternion.finFourLinearEquiv (q s))
  have hL_cont : ContinuousOn (fun s ↦ R s *ᵥ (J *ᵥ ω s)) (Set.Icc 0 tf) :=
    continuousOn_pi.mpr fun i ↦ Quaternion.continuousOn_sum_finset Finset.univ fun j _ ↦
      (continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_rotMatrix hq_cont) i) j).mul
        (Quaternion.continuousOn_sum_finset Finset.univ fun k _ ↦
          continuousOn_const.mul (continuousOn_pi.mp hω_cont k))
  refine Quaternion.const_on_Icc_of_hasDerivAt_zero_off_finset htf hL_cont F fun t ht ↦ ?_
  obtain ⟨ω', hω', he⟩ := hω_ode t ht
  exact hasDerivAt_inertialAngularMomentum_of_torqueFree_euler J
    (Quaternion.hasDerivAt_rotMatrix_of_kinematics (hq_kin t ht)) hω' he

/-- Symmetric `4 × 4` quaternion keep-out matrix `M` associated with inertial target vector `sI`,
body boresight vector `bB`, and half-cone cosine `cosθ`. -/
def boresightKeepOutMat (sI bB : Fin 3 → ℝ) (cosθ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ (Quaternion.finFourLinearEquiv (Pi.single i 1) * Quaternion.pureOfVec bB *
    star (Quaternion.finFourLinearEquiv (Pi.single j 1)) * star (Quaternion.pureOfVec sI)).re -
    if i = j then cosθ else 0
theorem boresightKeepOutMat_def (sI bB : Fin 3 → ℝ) (cosθ : ℝ) :
    boresightKeepOutMat sI bB cosθ = Matrix.of fun i j ↦
      (Quaternion.finFourLinearEquiv (Pi.single i 1) * Quaternion.pureOfVec bB *
        star (Quaternion.finFourLinearEquiv (Pi.single j 1)) * star (Quaternion.pureOfVec sI)).re -
        if i = j then cosθ else 0 := by rfl
@[simp, grind =] lemma boresightKeepOutMat_apply (sI bB : Fin 3 → ℝ) (cosθ : ℝ) (i j : Fin 4) :
    boresightKeepOutMat sI bB cosθ i j =
      (Quaternion.finFourLinearEquiv (Pi.single i 1) * Quaternion.pureOfVec bB *
        star (Quaternion.finFourLinearEquiv (Pi.single j 1)) * star (Quaternion.pureOfVec sI)).re -
        if i = j then cosθ else 0 := by rfl

private noncomputable def boresightBilinear (sI bB : Fin 3 → ℝ) (p q : Fin 4 → ℝ) : ℝ :=
  (Quaternion.finFourLinearEquiv p * Quaternion.pureOfVec bB *
    star (Quaternion.finFourLinearEquiv q) * star (Quaternion.pureOfVec sI)).re

private lemma boresightBilinear_symm (sI bB : Fin 3 → ℝ) (p q : Fin 4 → ℝ) :
    boresightBilinear sI bB p q = boresightBilinear sI bB q p := by
  have hcomm : ∀ x y : Quaternion ℝ, (x * y).re = (y * x).re := fun x y ↦ by
    simp only [Quaternion.re_mul]; ring
  dsimp only [boresightBilinear]
  calc (Quaternion.finFourLinearEquiv p * Quaternion.pureOfVec bB *
          star (Quaternion.finFourLinearEquiv q) * star (Quaternion.pureOfVec sI)).re
      = (star (Quaternion.finFourLinearEquiv p * Quaternion.pureOfVec bB *
          star (Quaternion.finFourLinearEquiv q) * star (Quaternion.pureOfVec sI))).re :=
        (Quaternion.re_star _).symm
    _ = (-(Quaternion.pureOfVec sI * (Quaternion.finFourLinearEquiv q * Quaternion.pureOfVec bB *
          star (Quaternion.finFourLinearEquiv p)))).re := by
        rw [star_mul, star_mul, star_mul, star_star, star_star, Quaternion.star_pureOfVec,
          neg_mul, mul_neg, mul_neg, mul_assoc]
    _ = -((Quaternion.finFourLinearEquiv q * Quaternion.pureOfVec bB *
          star (Quaternion.finFourLinearEquiv p)) * Quaternion.pureOfVec sI).re := by
        rw [Quaternion.re_neg, hcomm]
    _ = (Quaternion.finFourLinearEquiv q * Quaternion.pureOfVec bB *
          star (Quaternion.finFourLinearEquiv p) * star (Quaternion.pureOfVec sI)).re := by
        symm; rw [Quaternion.star_pureOfVec, mul_neg, Quaternion.re_neg]

private lemma boresightBilinear_expand (sI bB : Fin 3 → ℝ) (p q : Fin 4 → ℝ) :
    boresightBilinear sI bB p q = ∑ i : Fin 4, ∑ j : Fin 4,
      p i * q j * boresightBilinear sI bB (Pi.single i 1) (Pi.single j 1) := by
  have hadd_l : ∀ a b c : Fin 4 → ℝ, boresightBilinear sI bB (a + b) c =
      boresightBilinear sI bB a c + boresightBilinear sI bB b c := fun a b c ↦ by
    dsimp only [boresightBilinear]; rw [map_add, add_mul, add_mul, add_mul, Quaternion.re_add]
  have hsmul_l : ∀ r : ℝ, ∀ a c : Fin 4 → ℝ,
      boresightBilinear sI bB (r • a) c = r * boresightBilinear sI bB a c := fun r a c ↦ by
    dsimp only [boresightBilinear]
    rw [map_smul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, Quaternion.re_smul, smul_eq_mul]
  have hsum_l : ∀ s : Finset (Fin 4), ∀ f : Fin 4 → Fin 4 → ℝ, ∀ c : Fin 4 → ℝ,
      boresightBilinear sI bB (∑ i ∈ s, f i) c = ∑ i ∈ s, boresightBilinear sI bB (f i) c := by
    intro s f c; classical induction s using Finset.induction_on with
    | empty => simp [boresightBilinear]
    | insert a u hau ih => rw [Finset.sum_insert hau, hadd_l, ih, Finset.sum_insert hau]
  conv_lhs => rw [show p = ∑ i : Fin 4, p i • Pi.single i (1 : ℝ) from by
      ext k; simp [Finset.sum_apply, Pi.single_apply],
    show q = ∑ j : Fin 4, q j • Pi.single j (1 : ℝ) from by
      ext k; simp [Finset.sum_apply, Pi.single_apply]]
  rw [hsum_l]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [boresightBilinear_symm, hsum_l]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsmul_l, boresightBilinear_symm, hsmul_l, boresightBilinear_symm]; ring

/-- The celestial boresight keep-out matrix `Dynamics.boresightKeepOutMat` is symmetric. -/
theorem boresightKeepOutMat_isSymm (sI bB : Fin 3 → ℝ) (cosθ : ℝ) :
    (boresightKeepOutMat sI bB cosθ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, boresightKeepOutMat_apply, eq_comm]
  change boresightBilinear sI bB (Pi.single j 1) (Pi.single i 1) - (if i = j then cosθ else 0) =
    boresightBilinear sI bB (Pi.single i 1) (Pi.single j 1) - (if i = j then cosθ else 0)
  rw [boresightBilinear_symm]

/-- Exact quadratic-form identity for `Dynamics.boresightKeepOutMat`. -/
theorem dotProduct_boresightKeepOutMat_mulVec (sI bB : Fin 3 → ℝ) (cosθ : ℝ) (q : Fin 4 → ℝ) :
    q ⬝ᵥ (boresightKeepOutMat sI bB cosθ *ᵥ q) =
      bB ⬝ᵥ ((Quaternion.rotMatrix (Quaternion.finFourLinearEquiv q))ᵀ *ᵥ sI) -
        cosθ * (q ⬝ᵥ q) := by
  have hdiag : boresightBilinear sI bB q q =
      bB ⬝ᵥ ((Quaternion.rotMatrix (Quaternion.finFourLinearEquiv q))ᵀ *ᵥ sI) := by
    dsimp only [boresightBilinear]
    rw [← Quaternion.pureOfVec_rotMatrix_mulVec, Quaternion.star_pureOfVec,
      ← Quaternion.pureOfVec_neg, Quaternion.pureOfVec_mul_pureOfVec, dotProduct_neg, neg_neg]
    change (Quaternion.rotMatrix (Quaternion.finFourLinearEquiv q) *ᵥ bB) ⬝ᵥ sI = _
    rw [dotProduct_comm _ sI, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [← hdiag, boresightBilinear_expand]
  simp only [dotProduct, Matrix.mulVec, boresightKeepOutMat_apply, Finset.mul_sum]
  change ∑ i : Fin 4, ∑ j : Fin 4, q i * ((boresightBilinear sI bB (Pi.single i 1)
      (Pi.single j 1) - if i = j then cosθ else 0) * q j) = _
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · exact Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]; ring

/-- On the unit sphere `q ⬝ᵥ q = 1`, `bB ⬝ᵥ (R(q)ᵀ *ᵥ sI) ≤ cosθ` is equivalent to
`q ⬝ᵥ (boresightKeepOutMat sI bB cosθ *ᵥ q) ≤ 0`. -/
theorem boresightKeepOut_iff (sI bB : Fin 3 → ℝ) (cosθ : ℝ) {q : Fin 4 → ℝ} (hq : q ⬝ᵥ q = 1) :
    bB ⬝ᵥ ((Quaternion.rotMatrix (Quaternion.finFourLinearEquiv q))ᵀ *ᵥ sI) ≤ cosθ ↔
      q ⬝ᵥ (boresightKeepOutMat sI bB cosθ *ᵥ q) ≤ 0 := by
  rw [dotProduct_boresightKeepOutMat_mulVec, hq, mul_one, sub_nonpos]

/-- Lossless convexification of the celestial boresight keep-out cone via
`Dynamics.quaternion_keepOut_convexification_iff`. -/
theorem boresightKeepOut_convexification_iff (sI bB : Fin 3 → ℝ) (cosθ μ : ℝ)
    {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ = 1) :
    bB ⬝ᵥ ((Quaternion.rotMatrix (Quaternion.finFourLinearEquiv q.ofLp))ᵀ *ᵥ sI) ≤ cosθ ↔
      q.ofLp ⬝ᵥ ((boresightKeepOutMat sI bB cosθ +
        μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ q.ofLp) ≤ μ := by
  have hdot : q.ofLp ⬝ᵥ q.ofLp = 1 := by
    rw [← (by rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq] :
      ‖q‖ ^ 2 = q.ofLp ⬝ᵥ q.ofLp), hq, one_pow]
  exact (boresightKeepOut_iff sI bB cosθ hdot).trans
    (quaternion_keepOut_convexification_iff (boresightKeepOutMat sI bB cosθ) μ hq)

/-- Nontrivial witness for `boresightKeepOutMat` with `sI = e₃`, `bB = e₃`, and `cosθ = 1 / 2`. -/
theorem boresightKeepOut_witness :
    let sI : Fin 3 → ℝ := ![0, 0, 1]; let bB : Fin 3 → ℝ := ![0, 0, 1]
    let M := boresightKeepOutMat sI bB (1 / 2)
    let q_in : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / √2, 1 / √2, 0, 0]
    let q_out : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]
    M = Matrix.diagonal ![1 / 2, -3 / 2, -3 / 2, 1 / 2] ∧ M.IsSymm ∧ ¬ M.PosSemidef ∧
      ¬ Convex ℝ {q : Fin 4 → ℝ | q ⬝ᵥ q = 1 ∧ q ⬝ᵥ (M *ᵥ q) ≤ 0} ∧
      (M + (3 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).PosSemidef ∧
      Convex ℝ {q : Fin 4 → ℝ |
        q ⬝ᵥ ((M + (3 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ q) ≤ 3 / 2} ∧
      (‖q_in‖ = 1 ∧ bB ⬝ᵥ ((Quaternion.rotMatrix
        (Quaternion.finFourLinearEquiv q_in.ofLp))ᵀ *ᵥ sI) ≤ 1 / 2) ∧
      (‖q_out‖ = 1 ∧ ¬ bB ⬝ᵥ ((Quaternion.rotMatrix
        (Quaternion.finFourLinearEquiv q_out.ofLp))ᵀ *ᵥ sI) ≤ 1 / 2) := by
  intro sI bB M q_in q_out
  have hM_eq : M = Matrix.diagonal ![1 / 2, -3 / 2, -3 / 2, 1 / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, boresightKeepOutMat_apply, sI, bB] <;> norm_num
  have hinv2 : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two]; norm_num
  let v₁ : Fin 4 → ℝ := ![1 / √2, 1 / √2, 0, 0]; let v₂ : Fin 4 → ℝ := ![1 / √2, -(1 / √2), 0, 0]
  have hv₁_norm : v₁ ⬝ᵥ v₁ = 1 := by simp [v₁, dotProduct, Fin.sum_univ_four, hinv2]; norm_num
  have hv₁_le : v₁ ⬝ᵥ (M *ᵥ v₁) ≤ 0 := by
    rw [hM_eq]; simp [v₁, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four]; linarith [hinv2]
  have hnc : ¬ Convex ℝ {q : Fin 4 → ℝ | q ⬝ᵥ q = 1 ∧ q ⬝ᵥ (M *ᵥ q) ≤ 0} := fun hconv ↦ by
    have hv₂_norm : v₂ ⬝ᵥ v₂ = 1 := by simp [v₂, dotProduct, Fin.sum_univ_four, hinv2]; norm_num
    have hv₂_le : v₂ ⬝ᵥ (M *ᵥ v₂) ≤ 0 := by
      rw [hM_eq]; simp [v₂, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four]; linarith [hinv2]
    have hmem := hconv (a := 1 / 2) (b := 1 / 2) ⟨hv₁_norm, hv₁_le⟩ ⟨hv₂_norm, hv₂_le⟩
      (by norm_num) (by norm_num) (by norm_num)
    have hmid : (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂ = ![1 / √2, 0, 0, 0] := by
      ext i; fin_cases i; · simp [v₁, v₂]; ring
      all_goals simp [v₁, v₂]
    rw [Set.mem_ofPred_eq, hmid, hM_eq] at hmem
    simp [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four, one_div] at hmem; linarith [hinv2]
  have hpsd : (M + (3 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).PosSemidef := by
    have heq : M + (3 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) =
        Matrix.diagonal ![2, 0, 0, 2] := by
      rw [hM_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [heq, Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  refine ⟨hM_eq, boresightKeepOutMat_isSymm sI bB (1 / 2), fun hpsd ↦ by
      rw [hM_eq, Matrix.posSemidef_diagonal_iff] at hpsd; exact absurd (hpsd 1) (by norm_num),
    hnc, hpsd, convex_setOf_dotProduct_mulVec_le hpsd (3 / 2),
    ⟨by rw [PiLp.norm_eq_of_L2]; simp [q_in, Fin.sum_univ_four, sq, hinv2]; norm_num,
     (boresightKeepOut_iff sI bB (1 / 2) hv₁_norm).mpr hv₁_le⟩,
    ⟨by rw [PiLp.norm_eq_of_L2]; simp [q_out, Fin.sum_univ_four], ?_⟩⟩
  rw [boresightKeepOut_iff sI bB (1 / 2) (by simp [q_out, dotProduct, Fin.sum_univ_four])]
  change ¬ q_out.ofLp ⬝ᵥ M *ᵥ q_out.ofLp ≤ 0
  rw [hM_eq]; simp [q_out, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four]

end EulerAndKeepOut

section ReorientationOCP

/-- Control effort cost `∫ t in 0..tf, ‖u(t)‖₂` for the constrained reorientation OCP. -/
noncomputable def reorientationCost (tf : ℝ) (u : ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..tf, ‖WithLp.toLp 2 (u t)‖
theorem reorientationCost_def (tf : ℝ) (u : ℝ → Fin 3 → ℝ) :
    reorientationCost tf u = ∫ t in (0 : ℝ)..tf, ‖WithLp.toLp 2 (u t)‖ := by rfl
@[simp, grind =] lemma reorientationCost_apply (tf : ℝ) (u : ℝ → Fin 3 → ℝ) :
    reorientationCost tf u = ∫ t in (0 : ℝ)..tf, ‖WithLp.toLp 2 (u t)‖ := by rfl

section
variable {n : ℕ} (J : Matrix (Fin 3) (Fin 3) ℝ) (M : Fin n → Matrix (Fin 4) (Fin 4) ℝ)
  (ωMax uMax : ℝ) (q₀ qf : Fin 4 → ℝ) (ω₀ ωf : Fin 3 → ℝ)
  (tf : ℝ) (q : ℝ → Fin 4 → ℝ) (ω u : ℝ → Fin 3 → ℝ)

/-- Feasibility predicate for the constrained attitude reorientation OCP (`problem:reorientation`).
-/
def IsReorientationFeasible : Prop :=
  0 ≤ tf ∧ ContinuousOn q (Set.Icc 0 tf) ∧ ContinuousOn ω (Set.Icc 0 tf) ∧
    IntervalIntegrable (fun t ↦ ‖WithLp.toLp 2 (u t)‖) volume 0 tf ∧
    (∃ F : Finset ℝ, (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt q ((1 / 2 : ℝ) •
        (Quaternion.kinematicMatrix (Quaternion.finFourLinearEquiv (q t)) *ᵥ ω t)) t) ∧
      (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), ∃ ω' : Fin 3 → ℝ,
        HasDerivAt ω ω' t ∧ J *ᵥ ω' = u t - ω t ⨯₃ (J *ᵥ ω t))) ∧
    (∀ t ∈ Set.Icc 0 tf, ∀ i : Fin n, q t ⬝ᵥ (M i *ᵥ q t) ≤ 0) ∧
    (∀ t ∈ Set.Icc 0 tf, ‖ω t‖ ≤ ωMax ∧ ‖u t‖ ≤ uMax) ∧
    q 0 = q₀ ∧ ω 0 = ω₀ ∧ q tf = qf ∧ ω tf = ωf
theorem isReorientationFeasible_def : IsReorientationFeasible J M ωMax uMax q₀ qf ω₀ ωf tf q ω u =
    (0 ≤ tf ∧ ContinuousOn q (Set.Icc 0 tf) ∧ ContinuousOn ω (Set.Icc 0 tf) ∧
      IntervalIntegrable (fun t ↦ ‖WithLp.toLp 2 (u t)‖) volume 0 tf ∧
      (∃ F : Finset ℝ, (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt q ((1 / 2 : ℝ) •
          (Quaternion.kinematicMatrix (Quaternion.finFourLinearEquiv (q t)) *ᵥ ω t)) t) ∧
        (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), ∃ ω' : Fin 3 → ℝ,
          HasDerivAt ω ω' t ∧ J *ᵥ ω' = u t - ω t ⨯₃ (J *ᵥ ω t))) ∧
      (∀ t ∈ Set.Icc 0 tf, ∀ i : Fin n, q t ⬝ᵥ (M i *ᵥ q t) ≤ 0) ∧
      (∀ t ∈ Set.Icc 0 tf, ‖ω t‖ ≤ ωMax ∧ ‖u t‖ ≤ uMax) ∧
      q 0 = q₀ ∧ ω 0 = ω₀ ∧ q tf = qf ∧ ω tf = ωf) := by rfl
end
@[simp, grind =] lemma isReorientationFeasible_iff {n : ℕ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {M : Fin n → Matrix (Fin 4) (Fin 4) ℝ} {ωMax uMax : ℝ} {q₀ qf : Fin 4 → ℝ}
    {ω₀ ωf : Fin 3 → ℝ} {tf : ℝ} {q : ℝ → Fin 4 → ℝ} {ω u : ℝ → Fin 3 → ℝ} :
    IsReorientationFeasible J M ωMax uMax q₀ qf ω₀ ωf tf q ω u ↔
      0 ≤ tf ∧ ContinuousOn q (Set.Icc 0 tf) ∧ ContinuousOn ω (Set.Icc 0 tf) ∧
        IntervalIntegrable (fun t ↦ ‖WithLp.toLp 2 (u t)‖) volume 0 tf ∧
        (∃ F : Finset ℝ, (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt q ((1 / 2 : ℝ) •
            (Quaternion.kinematicMatrix (Quaternion.finFourLinearEquiv (q t)) *ᵥ ω t)) t) ∧
          (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), ∃ ω' : Fin 3 → ℝ,
            HasDerivAt ω ω' t ∧ J *ᵥ ω' = u t - ω t ⨯₃ (J *ᵥ ω t))) ∧
        (∀ t ∈ Set.Icc 0 tf, ∀ i : Fin n, q t ⬝ᵥ (M i *ᵥ q t) ≤ 0) ∧
        (∀ t ∈ Set.Icc 0 tf, ‖ω t‖ ≤ ωMax ∧ ‖u t‖ ≤ uMax) ∧
        q 0 = q₀ ∧ ω 0 = ω₀ ∧ q tf = qf ∧ ω tf = ωf := Iff.rfl

/-- Concrete constrained attitude reorientation witness: torque-free `180°` eigenaxis rotation
about `e₃` (`q(t) = ![cos (t / 2), 0, 0, sin (t / 2)]` on `[0, π]`) with `J = 1` and boresight
keep-out avoidance of `sI = e₁` (`bB = e₃`). -/
theorem reorientation_feasible_witness :
    let J : Matrix (Fin 3) (Fin 3) ℝ := 1
    let M : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ boresightKeepOutMat ![1, 0, 0] ![0, 0, 1] 0
    let q : ℝ → Fin 4 → ℝ :=
      fun t ↦ ![Real.cos ((1 / 2 : ℝ) * t), 0, 0, Real.sin ((1 / 2 : ℝ) * t)]
    let ω : ℝ → Fin 3 → ℝ := fun _ ↦ ![0, 0, 1]; let u : ℝ → Fin 3 → ℝ := fun _ ↦ 0
    IsReorientationFeasible J M 1 0 ![1, 0, 0, 0] ![0, 0, 0, 1] ![0, 0, 1] ![0, 0, 1]
        Real.pi q ω u ∧
      (∀ t ∈ Set.Icc (0 : ℝ) Real.pi, q t ⬝ᵥ q t = 1) ∧ reorientationCost Real.pi u = 0 := by
  intro J M q ω u
  have hq0 : q 0 = ![1, 0, 0, 0] := by ext i; fin_cases i <;> simp [q]
  have hqpi : q Real.pi = ![0, 0, 0, 1] := by
    have h2 : (2 : ℝ)⁻¹ * Real.pi = Real.pi / 2 := by ring
    ext i; fin_cases i <;> simp [q, h2]
  have hq_cont : ContinuousOn q (Set.Icc 0 Real.pi) :=
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp [q] <;> fun_prop).continuousOn
  have hq_kin : ∀ t ∈ Set.Ioo (0 : ℝ) Real.pi \ (∅ : Finset ℝ),
      HasDerivAt q ((1 / 2 : ℝ) • (Quaternion.kinematicMatrix
        (Quaternion.finFourLinearEquiv (q t)) *ᵥ ω t)) t := fun t _ ↦ by
    have hrhs : ((1 / 2 : ℝ) • (Quaternion.kinematicMatrix
        (Quaternion.finFourLinearEquiv (q t)) *ᵥ ω t)) =
        ![-(1 / 2 : ℝ) * Real.sin ((1 / 2 : ℝ) * t), 0, 0,
          (1 / 2 : ℝ) * Real.cos ((1 / 2 : ℝ) * t)] := by
      ext k; fin_cases k <;> simp [q, ω, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hrhs]; refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · simpa [q] using hasDerivAt_cos_mul (1 / 2) t
    · simpa [q] using hasDerivAt_const t (0 : ℝ)
    · simpa [q] using hasDerivAt_const t (0 : ℝ)
    · simpa [q] using hasDerivAt_sin_mul (1 / 2) t
  have hnorm := Quaternion.dotProduct_self_eq_one_of_kinematics_off_finset Real.pi_pos.le
    hq_cont hq_kin (by rw [hq0]; simp [dotProduct, Fin.sum_univ_four])
  have hkeep : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, ∀ i : Fin 1, q t ⬝ᵥ (M i *ᵥ q t) ≤ 0 := by
    intro t ht i; fin_cases i
    rw [← boresightKeepOut_iff ![1, 0, 0] ![0, 0, 1] 0 (hnorm t ht)]
    simp [q, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨isReorientationFeasible_iff.mpr ⟨Real.pi_pos.le, hq_cont, continuousOn_const, by simp [u],
      ⟨∅, hq_kin, fun t _ ↦ ⟨0, hasDerivAt_const t _, by simp [J, ω, u, cross_self]⟩⟩,
      hkeep, fun t _ ↦ ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
        fin_cases i <;> simp [ω], by simp [u]⟩, hq0, rfl, hqpi, rfl⟩,
    hnorm, by simp [reorientationCost_apply, u]⟩

end ReorientationOCP

/-! ## Section 3.5.1: Ascent Flight, Goddard Problem, and Reduced Transversality -/

section GoddardAndTransversality

section
variable {k : ℕ} (μ α m₀ : ℝ) (r₀ v₀ : EuclideanSpace ℝ (Fin 3))
  (ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → Fin k → ℝ)
  (tf : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) (m : ℝ → ℝ) (T : ℝ → EuclideanSpace ℝ (Fin 3))

/-- Feasibility predicate for the 3D variable-gravity Goddard rocket problem (`problem:goddard`). -/
def IsGoddardFeasible : Prop :=
  0 ≤ tf ∧ k ≤ 6 ∧ ContinuousOn r (Set.Icc 0 tf) ∧ ContinuousOn v (Set.Icc 0 tf) ∧
    ContinuousOn m (Set.Icc 0 tf) ∧ (∀ t ∈ Set.Icc 0 tf, r t ≠ 0 ∧ 0 < m t) ∧
    IntervalIntegrable (fun t ↦ ‖T t‖) volume 0 tf ∧
    (∃ F : Finset ℝ, (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt r (v t) t) ∧
      (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ),
        HasDerivAt v ((-(μ / ‖r t‖ ^ 3)) • r t + (m t)⁻¹ • T t) t) ∧
      (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt m (-(α * ‖T t‖)) t)) ∧
    m 0 = m₀ ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ ψ (r tf, v tf) = 0
theorem isGoddardFeasible_def : IsGoddardFeasible μ α m₀ r₀ v₀ ψ tf r v m T =
    (0 ≤ tf ∧ k ≤ 6 ∧ ContinuousOn r (Set.Icc 0 tf) ∧ ContinuousOn v (Set.Icc 0 tf) ∧
      ContinuousOn m (Set.Icc 0 tf) ∧ (∀ t ∈ Set.Icc 0 tf, r t ≠ 0 ∧ 0 < m t) ∧
      IntervalIntegrable (fun t ↦ ‖T t‖) volume 0 tf ∧
      (∃ F : Finset ℝ, (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt r (v t) t) ∧
        (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ),
          HasDerivAt v ((-(μ / ‖r t‖ ^ 3)) • r t + (m t)⁻¹ • T t) t) ∧
        (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt m (-(α * ‖T t‖)) t)) ∧
      m 0 = m₀ ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ ψ (r tf, v tf) = 0) := by rfl
end
@[simp, grind =] lemma isGoddardFeasible_iff {k : ℕ} {μ α m₀ : ℝ}
    {r₀ v₀ : EuclideanSpace ℝ (Fin 3)}
    {ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → Fin k → ℝ}
    {tf : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {m : ℝ → ℝ}
    {T : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsGoddardFeasible μ α m₀ r₀ v₀ ψ tf r v m T ↔
      0 ≤ tf ∧ k ≤ 6 ∧ ContinuousOn r (Set.Icc 0 tf) ∧ ContinuousOn v (Set.Icc 0 tf) ∧
        ContinuousOn m (Set.Icc 0 tf) ∧ (∀ t ∈ Set.Icc 0 tf, r t ≠ 0 ∧ 0 < m t) ∧
        IntervalIntegrable (fun t ↦ ‖T t‖) volume 0 tf ∧
        (∃ F : Finset ℝ, (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt r (v t) t) ∧
          (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ),
            HasDerivAt v ((-(μ / ‖r t‖ ^ 3)) • r t + (m t)⁻¹ • T t) t) ∧
          (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt m (-(α * ‖T t‖)) t)) ∧
        m 0 = m₀ ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ ψ (r tf, v tf) = 0 := Iff.rfl

/-- If `J : Matrix (Fin k) (Fin 6) ℝ` (`k ≤ 6`) has full row rank `k` and
`y : Fin (6 - k) → (Fin 6 → ℝ)` is linearly independent in `ker J.mulVecLin`, then `y` spans
`ker J.mulVecLin`. -/
theorem span_range_eq_ker_mulVecLin {k : ℕ} (hk : k ≤ 6) (J : Matrix (Fin k) (Fin 6) ℝ)
    (hrank : J.rank = k) {y : Fin (6 - k) → (Fin 6 → ℝ)} (hy_ind : LinearIndependent ℝ y)
    (hy_ker : ∀ i : Fin (6 - k), J *ᵥ y i = 0) :
    Submodule.span ℝ (Set.range y) = LinearMap.ker J.mulVecLin := by
  have hle : Submodule.span ℝ (Set.range y) ≤ LinearMap.ker J.mulVecLin :=
    Submodule.span_le.mpr fun v hv ↦ by obtain ⟨i, rfl⟩ := hv; exact hy_ker i
  have hdim_ker : Module.finrank ℝ (LinearMap.ker J.mulVecLin) = 6 - k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker J.mulVecLin
    rw [← Matrix.rank, hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn; omega
  exact Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card hy_ind, Fintype.card_fin, hdim_ker])

/-- **Reduced transversality (`eq:transversality_tpbvp` ↔ `eq:reduced_transversality`)**:
under `k ≤ 6`, `J.rank = k`, `LinearIndependent ℝ y`, and `∀ i, J *ᵥ y i = 0`,
`∃ νp : Fin k → ℝ, p = Jᵀ *ᵥ νp` holds iff `∀ i : Fin (6 - k), y i ⬝ᵥ p = 0`. -/
theorem reduced_transversality_iff {k : ℕ} (hk : k ≤ 6) (J : Matrix (Fin k) (Fin 6) ℝ)
    (hrank : J.rank = k) {y : Fin (6 - k) → (Fin 6 → ℝ)} (hy_ind : LinearIndependent ℝ y)
    (hy_ker : ∀ i : Fin (6 - k), J *ᵥ y i = 0) (p : Fin 6 → ℝ) :
    (∃ νp : Fin k → ℝ, p = Jᵀ *ᵥ νp) ↔ ∀ i : Fin (6 - k), y i ⬝ᵥ p = 0 := by
  let e2 : (Fin 6 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 6) :=
    (EuclideanSpace.equiv (Fin 6) ℝ).symm.toLinearEquiv
  let K := Submodule.map e2.toLinearMap (LinearMap.ker J.mulVecLin)
  let U := Submodule.map e2.toLinearMap (LinearMap.range Jᵀ.mulVecLin)
  have hdim_ker : Module.finrank ℝ (LinearMap.ker J.mulVecLin) = 6 - k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker J.mulVecLin
    rw [← Matrix.rank, hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn; omega
  have hdim_Kort : Module.finrank ℝ Kᗮ = k := by
    have horth := Submodule.finrank_add_finrank_orthogonal K
    have hK : Module.finrank ℝ K = 6 - k :=
      (e2.finrank_map_eq (LinearMap.ker J.mulVecLin)).trans hdim_ker
    rw [hK, finrank_euclideanSpace_fin] at horth; omega
  have hU_eq : U = Kᗮ := Submodule.eq_of_le_of_finrank_eq (by
    rintro _ ⟨_, ⟨ν, rfl⟩, rfl⟩; rw [Submodule.mem_orthogonal]; rintro _ ⟨v, hv, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    change inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 (Jᵀ *ᵥ ν)) = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
      WithLp.ofLp_toLp, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, hv, zero_dotProduct])
    (((e2.finrank_map_eq (LinearMap.range Jᵀ.mulVecLin)).trans
      (by rw [← Matrix.rank, Matrix.rank_transpose, hrank])).trans hdim_Kort.symm)
  have hspan := span_range_eq_ker_mulVecLin hk J hrank hy_ind hy_ker
  constructor
  · rintro ⟨νp, rfl⟩ i
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      hy_ker i, zero_dotProduct]
  · intro hp
    have he2p : e2 p ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]; rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, ← hspan, Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨c, rfl⟩ := hv
      change inner ℝ (WithLp.toLp 2 (∑ i, c i • y i)) (WithLp.toLp 2 p) = 0
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
        WithLp.ofLp_toLp, dotProduct_comm]
      simp [sum_dotProduct, smul_dotProduct, hp]
    rw [← hU_eq] at he2p; obtain ⟨w, ⟨νp, rfl⟩, hw⟩ := he2p; exact ⟨νp, e2.injective hw.symm⟩

/-- Full-rank `k = 2`, `6 - k = 4` circular-orbit transversality witness: for
`ψ(r, v) = ![(r ⬝ᵥ r - 1) / 2, r ⬝ᵥ v]` at `xf = ![1, 0, 0, 0, 1, 0]`, `J` has rank `2`, `y` spans
`ker J`, `p_in` lies in `range Jᵀ`, and `p_out` violates `eq:reduced_transversality`. -/
theorem circularOrbit_transversality_witness :
    let ψ : (Fin 6 → ℝ) → (Fin 2 → ℝ) :=
      fun x ↦ ![(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1) / 2, x 0 * x 3 + x 1 * x 4 + x 2 * x 5]
    let xf : Fin 6 → ℝ := ![1, 0, 0, 0, 1, 0]
    let J : Matrix (Fin 2) (Fin 6) ℝ := Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0]]
    let y : Fin 4 → (Fin 6 → ℝ) :=
      ![ ![0, 1, 0, -1, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1] ]
    let p_in : Fin 6 → ℝ := ![3, 2, 0, 2, 0, 0]; let p_out : Fin 6 → ℝ := ![0, 0, 1, 0, 0, 0]
    ψ xf = 0 ∧ HasFDerivAt ψ J.mulVecLin.toContinuousLinearMap xf ∧ J.rank = 2 ∧
      LinearIndependent ℝ y ∧ (∀ i : Fin 4, J *ᵥ y i = 0) ∧
      (∀ p : Fin 6 → ℝ, (∃ νp : Fin 2 → ℝ, p = Jᵀ *ᵥ νp) ↔ ∀ i : Fin 4, y i ⬝ᵥ p = 0) ∧
      (∃ νp : Fin 2 → ℝ, p_in = Jᵀ *ᵥ νp) ∧ ¬ (∃ νp : Fin 2 → ℝ, p_out = Jᵀ *ᵥ νp) := by
  intro ψ xf J y p_in p_out
  have hfderiv : HasFDerivAt ψ J.mulVecLin.toContinuousLinearMap xf := by
    let pr : Fin 6 → (Fin 6 → ℝ) →L[ℝ] ℝ :=
      fun j ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) j
    have hp : ∀ j : Fin 6, HasFDerivAt (fun x : Fin 6 → ℝ ↦ x j) (pr j) xf :=
      fun j ↦ hasFDerivAt_apply j xf
    have h0 : HasFDerivAt (fun x : Fin 6 → ℝ ↦ (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1) / 2)
        (pr 0) xf := by
      convert (((((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)).sub_const 1).const_smul
        (1 / 2 : ℝ) using 1
      · ext x; simp [div_eq_mul_inv]; ring
      · ext x; simp [xf, pr]
    have h1 : HasFDerivAt (fun x : Fin 6 → ℝ ↦ x 0 * x 3 + x 1 * x 4 + x 2 * x 5)
        (pr 1 + pr 3) xf := by
      convert (((hp 0).mul (hp 3)).add ((hp 1).mul (hp 4))).add ((hp 2).mul (hp 5)) using 1
      ext x; simp [xf, pr]; ring
    refine hasFDerivAt_pi'.mpr fun i ↦ ?_; fin_cases i
    · refine h0.congr_fderiv ?_; ext x; simp [J, dotProduct, Fin.sum_univ_six, pr]
    · refine h1.congr_fderiv ?_; ext x; simp [J, dotProduct, Fin.sum_univ_six, pr]
  have hrank : J.rank = 2 := by
    have hsurj : LinearMap.range J.mulVecLin = ⊤ := eq_top_iff.mpr fun v _ ↦
      ⟨![v 0, 0, 0, v 1, 0, 0], by
        ext i; fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_six]⟩
    rw [Matrix.rank, hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hy_ind : LinearIndependent ℝ y := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hrow : ∀ k : Fin 6, (∑ j : Fin 4, c j • y j) k = 0 := fun k ↦ congrFun hc k
    fin_cases i
    · simpa [y, Fin.sum_univ_four] using hrow 3
    · simpa [y, Fin.sum_univ_four] using hrow 2
    · simpa [y, Fin.sum_univ_four] using hrow 4
    · simpa [y, Fin.sum_univ_four] using hrow 5
  have hy_ker : ∀ i : Fin 4, J *ᵥ y i = 0 := fun i ↦ by
    ext j; fin_cases i <;> fin_cases j <;> simp [J, y, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  have hequiv := reduced_transversality_iff (k := 2) (by norm_num) J hrank hy_ind hy_ker
  refine ⟨by ext i; fin_cases i <;> simp [ψ, xf], hfderiv, hrank, hy_ind, hy_ker, hequiv,
    ⟨![3, 2], by ext i; fin_cases i <;> simp [p_in, J, Matrix.mulVec, dotProduct]⟩,
    fun ⟨νp, h⟩ ↦ ?_⟩
  have h1 := (hequiv p_out).mp ⟨νp, h⟩ 1; simp [y, p_out, dotProduct, Fin.sum_univ_six] at h1

end GoddardAndTransversality

section AscentFlight

section
variable {k : ℕ} (μ α θ₁ θ₂ qMax nMax m₀ m₁ t₁ : ℝ) (r₀ v₀ : EuclideanSpace ℝ (Fin 2))
  (ψ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Fin k → ℝ)
  (T L D : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
  (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) (tf : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 2)) (m θ : ℝ → ℝ)

/-- Feasibility predicate for the planar two-stage endo-atmospheric ascent OCP
(`problem:ascent`). -/
def IsAscentFeasible : Prop :=
  0 < t₁ ∧ t₁ < tf ∧ ContinuousOn r (Set.Icc 0 tf) ∧ ContinuousOn v (Set.Icc 0 tf) ∧
    ContinuousOn m (Set.Ico 0 t₁) ∧ ContinuousOn m (Set.Ioc t₁ tf) ∧
    (∃ mMinus mPlus : ℝ, Filter.Tendsto m (𝓝[<] t₁) (𝓝 mMinus) ∧
      Filter.Tendsto m (𝓝[>] t₁) (𝓝 mPlus) ∧ mPlus = mMinus - m₁) ∧
    (∀ t ∈ Set.Icc 0 tf, r t ≠ 0 ∧ 0 < m t) ∧
    (∃ F : Finset ℝ, (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt r (v t) t) ∧
      (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt v ((-(μ / ‖r t‖ ^ 3)) • r t + (m t)⁻¹ •
        (T t (r t) (v t) (θ t) + L t (r t) (v t) (θ t) + D t (r t) (v t) (θ t))) t) ∧
      (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ),
        HasDerivAt m (-(α * ‖T t (r t) (v t) (θ t)‖)) t)) ∧
    (∀ t ∈ Set.Icc 0 tf, θ₁ ≤ θ t ∧ θ t ≤ θ₂) ∧
    (∀ t ∈ Set.Icc 0 tf, ρ (r t) * ‖v t‖ ^ 2 ≤ qMax) ∧
    (∀ t ∈ Set.Icc 0 tf, ρ (r t) * ‖v t‖ ^ 2 * |θ t| ≤ nMax) ∧
    m 0 = m₀ ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ ψ (r tf, v tf) = 0
theorem isAscentFeasible_def :
    IsAscentFeasible μ α θ₁ θ₂ qMax nMax m₀ m₁ t₁ r₀ v₀ ψ T L D ρ tf r v m θ =
      (0 < t₁ ∧ t₁ < tf ∧ ContinuousOn r (Set.Icc 0 tf) ∧ ContinuousOn v (Set.Icc 0 tf) ∧
        ContinuousOn m (Set.Ico 0 t₁) ∧ ContinuousOn m (Set.Ioc t₁ tf) ∧
        (∃ mMinus mPlus : ℝ, Filter.Tendsto m (𝓝[<] t₁) (𝓝 mMinus) ∧
          Filter.Tendsto m (𝓝[>] t₁) (𝓝 mPlus) ∧ mPlus = mMinus - m₁) ∧
        (∀ t ∈ Set.Icc 0 tf, r t ≠ 0 ∧ 0 < m t) ∧
        (∃ F : Finset ℝ, (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt r (v t) t) ∧
          (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt v ((-(μ / ‖r t‖ ^ 3)) • r t + (m t)⁻¹ •
            (T t (r t) (v t) (θ t) + L t (r t) (v t) (θ t) + D t (r t) (v t) (θ t))) t) ∧
          (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ),
            HasDerivAt m (-(α * ‖T t (r t) (v t) (θ t)‖)) t)) ∧
        (∀ t ∈ Set.Icc 0 tf, θ₁ ≤ θ t ∧ θ t ≤ θ₂) ∧
        (∀ t ∈ Set.Icc 0 tf, ρ (r t) * ‖v t‖ ^ 2 ≤ qMax) ∧
        (∀ t ∈ Set.Icc 0 tf, ρ (r t) * ‖v t‖ ^ 2 * |θ t| ≤ nMax) ∧
        m 0 = m₀ ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ ψ (r tf, v tf) = 0) := by rfl
end
@[simp, grind =] lemma isAscentFeasible_iff {k : ℕ} {μ α θ₁ θ₂ qMax nMax m₀ m₁ t₁ : ℝ}
    {r₀ v₀ : EuclideanSpace ℝ (Fin 2)}
    {ψ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Fin k → ℝ}
    {T L D : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ →
      EuclideanSpace ℝ (Fin 2)} {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {tf : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 2)} {m θ : ℝ → ℝ} :
    IsAscentFeasible μ α θ₁ θ₂ qMax nMax m₀ m₁ t₁ r₀ v₀ ψ T L D ρ tf r v m θ ↔
      0 < t₁ ∧ t₁ < tf ∧ ContinuousOn r (Set.Icc 0 tf) ∧ ContinuousOn v (Set.Icc 0 tf) ∧
        ContinuousOn m (Set.Ico 0 t₁) ∧ ContinuousOn m (Set.Ioc t₁ tf) ∧
        (∃ mMinus mPlus : ℝ, Filter.Tendsto m (𝓝[<] t₁) (𝓝 mMinus) ∧
          Filter.Tendsto m (𝓝[>] t₁) (𝓝 mPlus) ∧ mPlus = mMinus - m₁) ∧
        (∀ t ∈ Set.Icc 0 tf, r t ≠ 0 ∧ 0 < m t) ∧
        (∃ F : Finset ℝ, (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt r (v t) t) ∧
          (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt v ((-(μ / ‖r t‖ ^ 3)) • r t + (m t)⁻¹ •
            (T t (r t) (v t) (θ t) + L t (r t) (v t) (θ t) + D t (r t) (v t) (θ t))) t) ∧
          (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ),
            HasDerivAt m (-(α * ‖T t (r t) (v t) (θ t)‖)) t)) ∧
        (∀ t ∈ Set.Icc 0 tf, θ₁ ≤ θ t ∧ θ t ≤ θ₂) ∧
        (∀ t ∈ Set.Icc 0 tf, ρ (r t) * ‖v t‖ ^ 2 ≤ qMax) ∧
        (∀ t ∈ Set.Icc 0 tf, ρ (r t) * ‖v t‖ ^ 2 * |θ t| ≤ nMax) ∧
        m 0 = m₀ ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ ψ (r tf, v tf) = 0 := Iff.rfl

/-- Relaxed small-angle AoA control set `{(u₁, u₂) | θ₁ ≤ u₁ ≤ θ₂ ∧ u₁ ^ 2 ≤ u₂}`. -/
def aoaLiftSet (θ₁ θ₂ : ℝ) : Set (ℝ × ℝ) := {u | θ₁ ≤ u.1 ∧ u.1 ≤ θ₂ ∧ u.1 ^ 2 ≤ u.2}
theorem aoaLiftSet_def (θ₁ θ₂ : ℝ) :
    aoaLiftSet θ₁ θ₂ = {u | θ₁ ≤ u.1 ∧ u.1 ≤ θ₂ ∧ u.1 ^ 2 ≤ u.2} := by rfl
@[simp, grind =] lemma mem_aoaLiftSet_iff (θ₁ θ₂ : ℝ) (u : ℝ × ℝ) :
    u ∈ aoaLiftSet θ₁ θ₂ ↔ θ₁ ≤ u.1 ∧ u.1 ≤ θ₂ ∧ u.1 ^ 2 ≤ u.2 := Iff.rfl

/-- Unrelaxed small-angle AoA control set `{(u₁, u₂) | θ₁ ≤ u₁ ≤ θ₂ ∧ u₁ ^ 2 = u₂}`. -/
def aoaEqSet (θ₁ θ₂ : ℝ) : Set (ℝ × ℝ) := {u | θ₁ ≤ u.1 ∧ u.1 ≤ θ₂ ∧ u.1 ^ 2 = u.2}
theorem aoaEqSet_def (θ₁ θ₂ : ℝ) :
    aoaEqSet θ₁ θ₂ = {u | θ₁ ≤ u.1 ∧ u.1 ≤ θ₂ ∧ u.1 ^ 2 = u.2} := by rfl
@[simp, grind =] lemma mem_aoaEqSet_iff (θ₁ θ₂ : ℝ) (u : ℝ × ℝ) :
    u ∈ aoaEqSet θ₁ θ₂ ↔ θ₁ ≤ u.1 ∧ u.1 ≤ θ₂ ∧ u.1 ^ 2 = u.2 := Iff.rfl

/-- Convexity of the relaxed small-angle AoA lifting `Dynamics.aoaLiftSet`. -/
theorem convex_aoaLiftSet (θ₁ θ₂ : ℝ) : Convex ℝ (aoaLiftSet θ₁ θ₂) := by
  intro u hu v hv a b ha hb hab; rw [mem_aoaLiftSet_iff] at hu hv ⊢
  have hsq := (even_two.convexOn_pow (𝕜 := ℝ)).2 (Set.mem_univ u.1) (Set.mem_univ v.1) ha hb hab
  simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hsq ⊢
  refine ⟨?_, ?_, hsq.trans (by nlinarith [hu.2.2, hv.2.2])⟩
  · calc θ₁ = (a + b) * θ₁ := by rw [hab, one_mul]
      _ ≤ a * u.1 + b * v.1 := by nlinarith [hu.1, hv.1]
  · calc a * u.1 + b * v.1 ≤ (a + b) * θ₂ := by nlinarith [hu.2.1, hv.2.1]
      _ = θ₂ := by rw [hab, one_mul]

/-- Nonconvexity of the equality AoA set `Dynamics.aoaEqSet θ₁ θ₂` whenever `θ₁ < θ₂`. -/
theorem not_convex_aoaEqSet {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) : ¬ Convex ℝ (aoaEqSet θ₁ θ₂) := by
  intro hconv
  have hmid := hconv (⟨le_rfl, hθ.le, rfl⟩ : (θ₁, θ₁ ^ 2) ∈ aoaEqSet θ₁ θ₂)
    (⟨hθ.le, le_rfl, rfl⟩ : (θ₂, θ₂ ^ 2) ∈ aoaEqSet θ₁ θ₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [mem_aoaEqSet_iff] at hmid
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hmid
  nlinarith [sq_pos_of_pos (sub_pos.mpr hθ)]

/-- Small-angle AoA witness (`θ₁ = -1 / 10`, `θ₂ = 1 / 10`). -/
theorem aoaLift_witness :
    Convex ℝ (aoaLiftSet (-1 / 10) (1 / 10)) ∧ ¬ Convex ℝ (aoaEqSet (-1 / 10) (1 / 10)) ∧
      ((1 / 10 : ℝ), (1 / 10 : ℝ) ^ 2) ∈ aoaEqSet (-1 / 10) (1 / 10) :=
  ⟨convex_aoaLiftSet _ _, not_convex_aoaEqSet (by norm_num), by simp; norm_num⟩

end AscentFlight

/-! ## Section 3.5.2: Atmospheric Entry, Heating Rate, and Bank-Angle Convexification -/

section AtmosphericEntry

/-- Exponential atmospheric density profile `ρ₀ * exp (-(‖r‖₂ - r₀) / h₀)` (`eq:density`). -/
noncomputable def atmosphericDensity {E : Type*} [NormedAddCommGroup E] (ρ0 r0 h0 : ℝ)
    (r : E) : ℝ := ρ0 * Real.exp (-(‖r‖ - r0) / h0)
theorem atmosphericDensity_def {E : Type*} [NormedAddCommGroup E] (ρ0 r0 h0 : ℝ) (r : E) :
    atmosphericDensity ρ0 r0 h0 r = ρ0 * Real.exp (-(‖r‖ - r0) / h0) := by rfl
@[simp, grind =] lemma atmosphericDensity_apply {E : Type*} [NormedAddCommGroup E]
    (ρ0 r0 h0 : ℝ) (r : E) :
    atmosphericDensity ρ0 r0 h0 r = ρ0 * Real.exp (-(‖r‖ - r0) / h0) := by rfl

/-- Strict positivity of `Dynamics.atmosphericDensity` when `0 < ρ0`. -/
theorem atmosphericDensity_pos {E : Type*} [NormedAddCommGroup E] {ρ0 : ℝ} (hρ0 : 0 < ρ0)
    (r0 h0 : ℝ) (r : E) : 0 < atmosphericDensity ρ0 r0 h0 r := mul_pos hρ0 (Real.exp_pos _)

/-- Antitonicity of `Dynamics.atmosphericDensity` in radius `‖r‖` when `0 ≤ ρ0` and `0 < h0`. -/
theorem atmosphericDensity_antitone_of_norm_le {E : Type*} [NormedAddCommGroup E] {ρ0 r0 h0 : ℝ}
    (hρ0 : 0 ≤ ρ0) (hh0 : 0 < h0) {r₁ r₂ : E} (hr : ‖r₁‖ ≤ ‖r₂‖) :
    atmosphericDensity ρ0 r0 h0 r₂ ≤ atmosphericDensity ρ0 r0 h0 r₁ := by
  rw [atmosphericDensity_apply, atmosphericDensity_apply]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hh0.le)) hρ0

/-- Surface value `atmosphericDensity ρ0 r0 h0 r = ρ0` when `‖r‖ = r0`. -/
theorem atmosphericDensity_eq_of_norm_eq {E : Type*} [NormedAddCommGroup E] (ρ0 r0 h0 : ℝ)
    {r : E} (hr : ‖r‖ = r0) : atmosphericDensity ρ0 r0 h0 r = ρ0 := by
  simp [atmosphericDensity_apply, hr]

/-- Counter-clockwise 2D planar rotation matrix `R_θ` (`problem:entry`). -/
noncomputable def rot2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]
theorem rot2D_def (θ : ℝ) :
    rot2D θ = Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by rfl
@[simp, grind =] lemma rot2D_apply (θ : ℝ) (i j : Fin 2) :
    rot2D θ i j = ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] i j := by rfl

/-- For every angle `θ`, `Dynamics.rot2D θ` belongs to `SO(2)`. -/
theorem rot2D_mem_specialOrthogonalGroup (θ : ℝ) :
    rot2D θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]; refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff']; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, rot2D_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.sum_univ_two, Matrix.one_apply, Fin.zero_eta, Fin.isValue,
        Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero, mul_neg, neg_mul, neg_sq, ← sq]
    · exact Real.cos_sq_add_sin_sq θ
    · ring
    · ring
    · rw [add_comm]; exact Real.cos_sq_add_sin_sq θ
  · rw [Matrix.det_fin_two]; simp only [rot2D_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination Real.cos_sq_add_sin_sq θ

/-- Orthogonality of planar lift and drag directions:
`(rot2D (π / 2) *ᵥ v) ⬝ᵥ (rot2D π *ᵥ v) = 0`. -/
theorem rot2D_pi_div_two_dotProduct_rot2D_pi (v : Fin 2 → ℝ) :
    (rot2D (Real.pi / 2) *ᵥ v) ⬝ᵥ (rot2D Real.pi *ᵥ v) = 0 := by
  simp [rot2D_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.cos_pi_div_two,
    Real.sin_pi_div_two]; ring

/-- Planar atmospheric lift force `R_{π/2} c_L ρ ‖v‖ v u` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarLift (cL ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (rot2D (Real.pi / 2) *ᵥ ((cL * ρ * ‖v‖ * u) • v.ofLp))
theorem planarLift_def (cL ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    planarLift cL ρ v u =
      WithLp.toLp 2 (rot2D (Real.pi / 2) *ᵥ ((cL * ρ * ‖v‖ * u) • v.ofLp)) := by rfl
@[simp, grind =] lemma planarLift_apply (cL ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    planarLift cL ρ v u =
      WithLp.toLp 2 (rot2D (Real.pi / 2) *ᵥ ((cL * ρ * ‖v‖ * u) • v.ofLp)) := by rfl

/-- Planar atmospheric drag force `R_π c_D ρ ‖v‖ v` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarDrag (cD ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (rot2D Real.pi *ᵥ ((cD * ρ * ‖v‖) • v.ofLp))
theorem planarDrag_def (cD ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarDrag cD ρ v = WithLp.toLp 2 (rot2D Real.pi *ᵥ ((cD * ρ * ‖v‖) • v.ofLp)) := by rfl
@[simp, grind =] lemma planarDrag_apply (cD ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarDrag cD ρ v = WithLp.toLp 2 (rot2D Real.pi *ᵥ ((cD * ρ * ‖v‖) • v.ofLp)) := by rfl

private lemma norm_sq_rot2D_smul (θ s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖WithLp.toLp 2 (rot2D θ *ᵥ (s • v.ofLp))‖ ^ 2 = (s * ‖v‖) ^ 2 := by
  have hv_sq : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hmem := (Matrix.mem_specialOrthogonalGroup_iff.mp (rot2D_mem_specialOrthogonalGroup θ)).1
  rw [Matrix.mem_orthogonalGroup_iff'] at hmem
  rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  have hdot : (rot2D θ *ᵥ (s • v.ofLp)) ⬝ᵥ (rot2D θ *ᵥ (s • v.ofLp)) = (s * ‖v‖) ^ 2 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hmem,
      Matrix.one_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hv_sq]; ring
  simpa [dotProduct, sq] using hdot

private lemma norm_sq_planarLift_add_planarDrag (cL cD ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (u : ℝ) :
    ‖planarLift cL ρ v u + planarDrag cD ρ v‖ ^ 2 =
      (cL * ρ * ‖v‖ ^ 2 * u) ^ 2 + (cD * ρ * ‖v‖ ^ 2) ^ 2 := by
  have hinner : inner ℝ (planarLift cL ρ v u) (planarDrag cD ρ v) = 0 := by
    rw [planarLift_apply, planarDrag_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, dotProduct_comm (rot2D Real.pi *ᵥ v.ofLp),
      rot2D_pi_div_two_dotProduct_rot2D_pi]; simp
  rw [norm_add_sq_real, hinner, mul_zero, add_zero, planarLift_apply, planarDrag_apply,
    norm_sq_rot2D_smul, norm_sq_rot2D_smul]; ring

/-- Exact aerodynamic load norm `‖L + D‖₂ = ρ * ‖v‖² * √((c_L * u)^2 + c_D^2)` when `0 ≤ ρ`. -/
theorem norm_planarLift_add_planarDrag {cL cD ρ : ℝ} (hρ : 0 ≤ ρ)
    (v : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    ‖planarLift cL ρ v u + planarDrag cD ρ v‖ =
      ρ * ‖v‖ ^ 2 * Real.sqrt ((cL * u) ^ 2 + cD ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_planarLift_add_planarDrag,
    show (cL * ρ * ‖v‖ ^ 2 * u) ^ 2 + (cD * ρ * ‖v‖ ^ 2) ^ 2 =
      (ρ * ‖v‖ ^ 2) ^ 2 * ((cL * u) ^ 2 + cD ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hρ (sq_nonneg _))]

/-- Equivalence between `‖L + D‖₂ ≤ nMax` (`0 ≤ nMax`) and the convex quadratic inequality
`(c_L * ρ * ‖v‖² * u)^2 + (c_D * ρ * ‖v‖²)^2 ≤ nMax^2`. -/
theorem norm_planarLift_add_planarDrag_le_iff (cL cD ρ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (u : ℝ) {nMax : ℝ} (hn : 0 ≤ nMax) :
    ‖planarLift cL ρ v u + planarDrag cD ρ v‖ ≤ nMax ↔
      (cL * ρ * ‖v‖ ^ 2 * u) ^ 2 + (cD * ρ * ‖v‖ ^ 2) ^ 2 ≤ nMax ^ 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), Real.sqrt_le_iff, norm_sq_planarLift_add_planarDrag]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hn, h⟩⟩

/-- Detra–Kemp–Riddell stagnation point heating rate `k * √ρ * ‖v‖ ^ (3.15 : ℝ)`
(`eq:heating_rate`). -/
noncomputable def detraKempRiddellHeatRate {E : Type*} [NormedAddCommGroup E] (k ρ : ℝ)
    (v : E) : ℝ := k * Real.sqrt ρ * ‖v‖ ^ (3.15 : ℝ)
theorem detraKempRiddellHeatRate_def {E : Type*} [NormedAddCommGroup E] (k ρ : ℝ) (v : E) :
    detraKempRiddellHeatRate k ρ v = k * Real.sqrt ρ * ‖v‖ ^ (3.15 : ℝ) := by rfl
@[simp, grind =] lemma detraKempRiddellHeatRate_apply {E : Type*} [NormedAddCommGroup E]
    (k ρ : ℝ) (v : E) :
    detraKempRiddellHeatRate k ρ v = k * Real.sqrt ρ * ‖v‖ ^ (3.15 : ℝ) := by rfl

/-- Epigraph minimax equivalence (`isMinOn_sSup_image_iff_epigraph`) for peak stagnation heating
along entry trajectories on `[0, tf]` (`0 ≤ k`, `0 ≤ ρ`, `BddAbove`). -/
theorem detraKempRiddellHeatRate_sSup_iff_epigraph {α E : Type*} [NormedAddCommGroup E]
    {tf k : ℝ} (htf : 0 ≤ tf) (hk : 0 ≤ k) {ρ : α → ℝ → ℝ} {v : α → ℝ → E} {s : Set α}
    (hρ : ∀ x ∈ s, ∀ t ∈ Set.Icc 0 tf, 0 ≤ ρ x t)
    (hbdd : ∀ x ∈ s,
      BddAbove ((fun t ↦ detraKempRiddellHeatRate k (ρ x t) (v x t)) '' Set.Icc 0 tf))
    {x₀ : α} (hx₀ : x₀ ∈ s) :
    (IsMinOn (fun x ↦ sSup ((fun t ↦ detraKempRiddellHeatRate k (ρ x t) (v x t)) ''
        Set.Icc 0 tf)) s x₀ ↔
      IsMinOn Prod.snd {p : α × ℝ | p.1 ∈ s ∧
        ∀ t ∈ Set.Icc 0 tf, detraKempRiddellHeatRate k (ρ p.1 t) (v p.1 t) ≤ p.2}
        (x₀, sSup ((fun t ↦ detraKempRiddellHeatRate k (ρ x₀ t) (v x₀ t)) '' Set.Icc 0 tf))) ∧
    0 ≤ sSup ((fun t ↦ detraKempRiddellHeatRate k (ρ x₀ t) (v x₀ t)) '' Set.Icc 0 tf) ∧
    (∀ x ∈ s, ∀ t ∈ Set.Icc 0 tf, detraKempRiddellHeatRate k (ρ x t) (v x t) ^ 2 =
      k ^ 2 * ρ x t * (‖v x t‖ ^ (3.15 : ℝ)) ^ 2) := by
  refine ⟨isMinOn_sSup_image_iff_epigraph ⟨0, Set.left_mem_Icc.mpr htf⟩ hbdd, ?_,
    fun x hx t ht ↦ ?_⟩
  · have hq0 : 0 ≤ detraKempRiddellHeatRate k (ρ x₀ 0) (v x₀ 0) :=
      mul_nonneg (mul_nonneg hk (Real.sqrt_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) _)
    exact hq0.trans (le_csSup (hbdd x₀ hx₀) ⟨0, Set.left_mem_Icc.mpr htf, rfl⟩)
  · rw [detraKempRiddellHeatRate_apply, mul_pow, mul_pow, Real.sq_sqrt (hρ x hx t ht)]

/-- Continuous-trajectory peak-heating epigraph minimax reduction with `atmosphericDensity`,
discharging `BddAbove` automatically from `ContinuousOn`. -/
theorem entry_peakHeat_epigraph_iff_of_continuousOn {α E : Type*} [NormedAddCommGroup E]
    {tf k ρ0 r0 h0 : ℝ} (htf : 0 ≤ tf) (hk : 0 ≤ k) (hρ0 : 0 ≤ ρ0)
    {r v : α → ℝ → E} {s : Set α}
    (hr_cont : ∀ x ∈ s, ContinuousOn (r x) (Set.Icc 0 tf))
    (hv_cont : ∀ x ∈ s, ContinuousOn (v x) (Set.Icc 0 tf)) {x₀ : α} (hx₀ : x₀ ∈ s) :
    IsMinOn (fun x ↦ sSup ((fun t ↦ detraKempRiddellHeatRate k
        (atmosphericDensity ρ0 r0 h0 (r x t)) (v x t)) '' Set.Icc 0 tf)) s x₀ ↔
      IsMinOn Prod.snd {p : α × ℝ | p.1 ∈ s ∧
        ∀ t ∈ Set.Icc 0 tf,
          detraKempRiddellHeatRate k (atmosphericDensity ρ0 r0 h0 (r p.1 t)) (v p.1 t) ≤ p.2}
        (x₀, sSup ((fun t ↦ detraKempRiddellHeatRate k
          (atmosphericDensity ρ0 r0 h0 (r x₀ t)) (v x₀ t)) '' Set.Icc 0 tf)) := by
  refine (detraKempRiddellHeatRate_sSup_iff_epigraph htf hk
    (fun _ _ _ _ ↦ mul_nonneg hρ0 (Real.exp_nonneg _)) (fun x hx ↦ ?_) hx₀).1
  refine (isCompact_Icc.image_of_continuousOn ?_).bddAbove
  have hdens : ContinuousOn (fun t ↦ atmosphericDensity ρ0 r0 h0 (r x t)) (Set.Icc 0 tf) := by
    simp_rw [atmosphericDensity_apply]
    exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      ((((hr_cont x hx).norm.sub continuousOn_const).neg).div_const _))
  have hpow : ContinuousOn (fun t ↦ ‖v x t‖ ^ (3.15 : ℝ)) (Set.Icc 0 tf) :=
    ((hv_cont x hx).norm).rpow continuousOn_const (fun _ _ ↦ Or.inr (by norm_num))
  simp_rw [detraKempRiddellHeatRate_apply]; exact (continuousOn_const.mul hdens.sqrt).mul hpow

section
variable (μ m cL cD ρ0 r0 h0 qMax nMax : ℝ) (r₀ v₀ : EuclideanSpace ℝ (Fin 2))
  (tf : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → ℝ)

/-- Feasibility predicate for the planar atmospheric entry OCP (`problem:entry`). -/
def IsEntryFeasible : Prop :=
  0 ≤ tf ∧ 0 < m ∧ ContinuousOn r (Set.Icc 0 tf) ∧ ContinuousOn v (Set.Icc 0 tf) ∧
    (∀ t ∈ Set.Icc 0 tf, r t ≠ 0) ∧
    (∃ F : Finset ℝ, (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt r (v t) t) ∧
      (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), let ρt := atmosphericDensity ρ0 r0 h0 (r t)
        HasDerivAt v ((-(μ / ‖r t‖ ^ 3)) • r t +
          m⁻¹ • (planarLift cL ρt (v t) (u t) + planarDrag cD ρt (v t))) t)) ∧
    (∀ t ∈ Set.Icc 0 tf, |u t| ≤ 1) ∧
    (∀ t ∈ Set.Icc 0 tf, atmosphericDensity ρ0 r0 h0 (r t) * ‖v t‖ ^ 2 ≤ qMax) ∧
    (∀ t ∈ Set.Icc 0 tf, let ρt := atmosphericDensity ρ0 r0 h0 (r t)
      ‖planarLift cL ρt (v t) (u t) + planarDrag cD ρt (v t)‖ ≤ nMax) ∧ r 0 = r₀ ∧ v 0 = v₀
theorem isEntryFeasible_def : IsEntryFeasible μ m cL cD ρ0 r0 h0 qMax nMax r₀ v₀ tf r v u =
    (0 ≤ tf ∧ 0 < m ∧ ContinuousOn r (Set.Icc 0 tf) ∧ ContinuousOn v (Set.Icc 0 tf) ∧
      (∀ t ∈ Set.Icc 0 tf, r t ≠ 0) ∧
      (∃ F : Finset ℝ, (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt r (v t) t) ∧
        (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), let ρt := atmosphericDensity ρ0 r0 h0 (r t)
          HasDerivAt v ((-(μ / ‖r t‖ ^ 3)) • r t +
            m⁻¹ • (planarLift cL ρt (v t) (u t) + planarDrag cD ρt (v t))) t)) ∧
      (∀ t ∈ Set.Icc 0 tf, |u t| ≤ 1) ∧
      (∀ t ∈ Set.Icc 0 tf, atmosphericDensity ρ0 r0 h0 (r t) * ‖v t‖ ^ 2 ≤ qMax) ∧
      (∀ t ∈ Set.Icc 0 tf, let ρt := atmosphericDensity ρ0 r0 h0 (r t)
        ‖planarLift cL ρt (v t) (u t) + planarDrag cD ρt (v t)‖ ≤ nMax) ∧
      r 0 = r₀ ∧ v 0 = v₀) := by rfl
end
@[simp, grind =] lemma isEntryFeasible_iff {μ m cL cD ρ0 r0 h0 qMax nMax : ℝ}
    {r₀ v₀ : EuclideanSpace ℝ (Fin 2)} {tf : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ} :
    IsEntryFeasible μ m cL cD ρ0 r0 h0 qMax nMax r₀ v₀ tf r v u ↔
      0 ≤ tf ∧ 0 < m ∧ ContinuousOn r (Set.Icc 0 tf) ∧ ContinuousOn v (Set.Icc 0 tf) ∧
        (∀ t ∈ Set.Icc 0 tf, r t ≠ 0) ∧
        (∃ F : Finset ℝ, (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt r (v t) t) ∧
          (∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), let ρt := atmosphericDensity ρ0 r0 h0 (r t)
            HasDerivAt v ((-(μ / ‖r t‖ ^ 3)) • r t +
              m⁻¹ • (planarLift cL ρt (v t) (u t) + planarDrag cD ρt (v t))) t)) ∧
        (∀ t ∈ Set.Icc 0 tf, |u t| ≤ 1) ∧
        (∀ t ∈ Set.Icc 0 tf, atmosphericDensity ρ0 r0 h0 (r t) * ‖v t‖ ^ 2 ≤ qMax) ∧
        (∀ t ∈ Set.Icc 0 tf, let ρt := atmosphericDensity ρ0 r0 h0 (r t)
          ‖planarLift cL ρt (v t) (u t) + planarDrag cD ρt (v t)‖ ≤ nMax) ∧
        r 0 = r₀ ∧ v 0 = v₀ := Iff.rfl

/-- Unrelaxed bank-angle constraint set `{(u₁, u₂) | cos σMax ≤ u₁ ≤ cos σMin ∧ u₁² + u₂² = 1}`
(`eq:bank_angle_rewrite`). -/
def bankAngleEqSet (σMin σMax : ℝ) : Set (ℝ × ℝ) :=
  {u | Real.cos σMax ≤ u.1 ∧ u.1 ≤ Real.cos σMin ∧ u.1 ^ 2 + u.2 ^ 2 = 1}
theorem bankAngleEqSet_def (σMin σMax : ℝ) :
    bankAngleEqSet σMin σMax =
      {u | Real.cos σMax ≤ u.1 ∧ u.1 ≤ Real.cos σMin ∧ u.1 ^ 2 + u.2 ^ 2 = 1} := by rfl
@[simp, grind =] lemma mem_bankAngleEqSet_iff (σMin σMax : ℝ) (u : ℝ × ℝ) :
    u ∈ bankAngleEqSet σMin σMax ↔
      Real.cos σMax ≤ u.1 ∧ u.1 ≤ Real.cos σMin ∧ u.1 ^ 2 + u.2 ^ 2 = 1 := Iff.rfl

/-- Losslessly convexified bank-angle control set
`{(u₁, u₂) | cos σMax ≤ u₁ ≤ cos σMin ∧ u₁² + u₂² ≤ 1}`. -/
def bankAngleLiftSet (σMin σMax : ℝ) : Set (ℝ × ℝ) :=
  {u | Real.cos σMax ≤ u.1 ∧ u.1 ≤ Real.cos σMin ∧ u.1 ^ 2 + u.2 ^ 2 ≤ 1}
theorem bankAngleLiftSet_def (σMin σMax : ℝ) :
    bankAngleLiftSet σMin σMax =
      {u | Real.cos σMax ≤ u.1 ∧ u.1 ≤ Real.cos σMin ∧ u.1 ^ 2 + u.2 ^ 2 ≤ 1} := by rfl
@[simp, grind =] lemma mem_bankAngleLiftSet_iff (σMin σMax : ℝ) (u : ℝ × ℝ) :
    u ∈ bankAngleLiftSet σMin σMax ↔
      Real.cos σMax ≤ u.1 ∧ u.1 ≤ Real.cos σMin ∧ u.1 ^ 2 + u.2 ^ 2 ≤ 1 := Iff.rfl

/-- Exact equivalence between `σMin ≤ |σ| ≤ σMax` and `eq:bank_angle_rewrite` for
`0 < σMin ≤ σMax ≤ π` and `σ ∈ [-π, π]`. -/
theorem bankAngle_constraint_iff_rewrite {σMin σMax σ : ℝ} (h0 : 0 < σMin) (h1 : σMin ≤ σMax)
    (h2 : σMax ≤ Real.pi) (hσ : σ ∈ Set.Icc (-Real.pi) Real.pi) :
    (σMin ≤ |σ| ∧ |σ| ≤ σMax) ↔
      Real.cos σMax ≤ Real.cos σ ∧ Real.cos σ ≤ Real.cos σMin ∧
        Real.cos σ ^ 2 + Real.sin σ ^ 2 = 1 := by
  have hmin : σMin ∈ Set.Icc 0 Real.pi := ⟨h0.le, h1.trans h2⟩
  have hmax : σMax ∈ Set.Icc 0 Real.pi := ⟨h0.le.trans h1, h2⟩
  have habs : |σ| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg σ, abs_le.mpr ⟨hσ.1, hσ.2⟩⟩
  rw [show (σMin ≤ |σ|) ↔ Real.cos σ ≤ Real.cos σMin from by
      rw [← Real.cos_abs σ]; exact (Real.strictAntiOn_cos.le_iff_ge habs hmin).symm,
    show (|σ| ≤ σMax) ↔ Real.cos σMax ≤ Real.cos σ from by
      rw [← Real.cos_abs σ]; exact (Real.strictAntiOn_cos.le_iff_ge hmax habs).symm]
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨hb, ha, Real.cos_sq_add_sin_sq σ⟩, fun ⟨hb, ha, _⟩ ↦ ⟨ha, hb⟩⟩

/-- Exact parametrization of `Dynamics.bankAngleEqSet σMin σMax` by `σ ∈ [-π, π]` satisfying
`σMin ≤ |σ| ≤ σMax`. -/
theorem mem_bankAngleEqSet_iff_exists_bankAngle {σMin σMax : ℝ} (h0 : 0 < σMin)
    (h1 : σMin ≤ σMax) (h2 : σMax ≤ Real.pi) (u : ℝ × ℝ) :
    u ∈ bankAngleEqSet σMin σMax ↔
      ∃ σ ∈ Set.Icc (-Real.pi) Real.pi,
        σMin ≤ |σ| ∧ |σ| ≤ σMax ∧ u.1 = Real.cos σ ∧ u.2 = Real.sin σ := by
  constructor
  · rintro ⟨hlo, hhi, hcirc⟩
    obtain ⟨hu1_ge, hu1_le'⟩ := abs_le.mp (show |u.1| ≤ 1 by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg u.2]))
    let σ₀ := Real.arccos u.1
    have hσ₀ : σ₀ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    let σ := if 0 ≤ u.2 then σ₀ else -σ₀
    have hσ_mem : σ ∈ Set.Icc (-Real.pi) Real.pi := by
      by_cases hu2 : 0 ≤ u.2
      · simp only [σ, hu2, ↓reduceIte]; exact ⟨by linarith [hσ₀.1, Real.pi_pos], hσ₀.2⟩
      · simp only [σ, hu2, ↓reduceIte]
        exact ⟨by linarith [hσ₀.2], by linarith [hσ₀.1, Real.pi_pos]⟩
    have hcosσ : Real.cos σ = u.1 := by
      by_cases hu2 : 0 ≤ u.2 <;>
        simp only [σ, hu2, ↓reduceIte, Real.cos_neg, σ₀, Real.cos_arccos hu1_ge hu1_le']
    have hsinσ : Real.sin σ = u.2 := by
      have hsq : u.2 ^ 2 = 1 - u.1 ^ 2 := by linarith
      by_cases hu2 : 0 ≤ u.2
      · simp only [σ, hu2, ↓reduceIte, σ₀, Real.sin_arccos, ← hsq, Real.sqrt_sq hu2]
      · push Not at hu2; simp only [σ, not_le.mpr hu2, ↓reduceIte, Real.sin_neg, σ₀,
          Real.sin_arccos, ← hsq, Real.sqrt_sq_eq_abs, abs_of_neg hu2, neg_neg]
    have hcond := (bankAngle_constraint_iff_rewrite h0 h1 h2 hσ_mem).mpr
      ⟨by rwa [hcosσ], by rwa [hcosσ], Real.cos_sq_add_sin_sq σ⟩
    exact ⟨σ, hσ_mem, hcond.1, hcond.2, hcosσ.symm, hsinσ.symm⟩
  · rintro ⟨σ, hσ, hmin, hmax, hu1, hu2⟩
    have hrw := (bankAngle_constraint_iff_rewrite h0 h1 h2 hσ).mp ⟨hmin, hmax⟩
    rw [mem_bankAngleEqSet_iff, hu1, hu2]; exact ⟨hrw.1, hrw.2.1, hrw.2.2⟩

/-- Convexity of the relaxed bank-angle control set `Dynamics.bankAngleLiftSet`. -/
theorem convex_bankAngleLiftSet (σMin σMax : ℝ) : Convex ℝ (bankAngleLiftSet σMin σMax) := by
  intro u hu v hv a b ha hb hab; rw [mem_bankAngleLiftSet_iff] at hu hv ⊢
  have h1 := (even_two.convexOn_pow (𝕜 := ℝ)).2 (Set.mem_univ u.1) (Set.mem_univ v.1) ha hb hab
  have h2 := (even_two.convexOn_pow (𝕜 := ℝ)).2 (Set.mem_univ u.2) (Set.mem_univ v.2) ha hb hab
  simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at h1 h2 ⊢
  refine ⟨?_, ?_, ?_⟩
  · calc Real.cos σMax = (a + b) * Real.cos σMax := by rw [hab, one_mul]
      _ ≤ a * u.1 + b * v.1 := by nlinarith [hu.1, hv.1]
  · calc a * u.1 + b * v.1 ≤ (a + b) * Real.cos σMin := by nlinarith [hu.2.1, hv.2.1]
      _ = Real.cos σMin := by rw [hab, one_mul]
  · calc (a * u.1 + b * v.1) ^ 2 + (a * u.2 + b * v.2) ^ 2
        ≤ a * (u.1 ^ 2 + u.2 ^ 2) + b * (v.1 ^ 2 + v.2 ^ 2) := by linarith
      _ ≤ a * 1 + b * 1 := by nlinarith [hu.2.2, hv.2.2]
      _ = 1 := by linarith

/-- Nonconvexity of the equality bank-angle set `Dynamics.bankAngleEqSet σMin σMax` whenever
`0 ≤ σMin < σMax ≤ π`. -/
theorem not_convex_bankAngleEqSet {σMin σMax : ℝ} (h0 : 0 ≤ σMin) (hlt : σMin < σMax)
    (h2 : σMax ≤ Real.pi) : ¬ Convex ℝ (bankAngleEqSet σMin σMax) := by
  intro hconv
  have hcos_lt : Real.cos σMax < Real.cos σMin :=
    Real.strictAntiOn_cos ⟨h0, hlt.le.trans h2⟩ ⟨h0.trans hlt.le, h2⟩ hlt
  have hmid := hconv (⟨hcos_lt.le, le_rfl, Real.cos_sq_add_sin_sq σMin⟩ :
      (Real.cos σMin, Real.sin σMin) ∈ bankAngleEqSet σMin σMax)
    (⟨le_rfl, hcos_lt.le, Real.cos_sq_add_sin_sq σMax⟩ :
      (Real.cos σMax, Real.sin σMax) ∈ bankAngleEqSet σMin σMax)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [mem_bankAngleEqSet_iff] at hmid
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hmid
  have hpar : ((1 / 2 : ℝ) * Real.cos σMin + (1 / 2 : ℝ) * Real.cos σMax) ^ 2 +
      ((1 / 2 : ℝ) * Real.sin σMin + (1 / 2 : ℝ) * Real.sin σMax) ^ 2 +
      ((Real.cos σMin - Real.cos σMax) ^ 2 + (Real.sin σMin - Real.sin σMax) ^ 2) / 4 = 1 := by
    linear_combination (1 / 2 : ℝ) * Real.cos_sq_add_sin_sq σMin +
      (1 / 2 : ℝ) * Real.cos_sq_add_sin_sq σMax
  nlinarith [sq_pos_of_pos (sub_pos.mpr hcos_lt), sq_nonneg (Real.sin σMin - Real.sin σMax),
    hmid.2.2]

/-- Bank-angle reversal witness (`σMin = π / 6`, `σMax = π / 2`, feasible `σ = -π / 3`). -/
theorem bankAngle_lcvx_witness :
    let σMin := Real.pi / 6; let σMax := Real.pi / 2
    Convex ℝ (bankAngleLiftSet σMin σMax) ∧ ¬ Convex ℝ (bankAngleEqSet σMin σMax) ∧
      ((Real.cos (-Real.pi / 3), Real.sin (-Real.pi / 3)) ∈ bankAngleEqSet σMin σMax) ∧
      ¬ (Real.cos 0, Real.sin 0) ∈ bankAngleEqSet σMin σMax := by
  intro σMin σMax
  have h0 : 0 < σMin := by dsimp [σMin]; positivity
  have h1 : σMin < σMax := by dsimp [σMin, σMax]; linarith [Real.pi_pos]
  have h2 : σMax ≤ Real.pi := by dsimp [σMax]; linarith [Real.pi_pos]
  refine ⟨convex_bankAngleLiftSet σMin σMax, not_convex_bankAngleEqSet h0.le h1 h2,
    (mem_bankAngleEqSet_iff_exists_bankAngle h0 h1.le h2 _).mpr ⟨-Real.pi / 3,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      by dsimp [σMin]; rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith [Real.pi_pos],
      by dsimp [σMax]; rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith [Real.pi_pos],
      rfl, rfl⟩, fun hmem ↦ ?_⟩
  obtain ⟨σ, hσ, hmin, _, hcos, _⟩ :=
    (mem_bankAngleEqSet_iff_exists_bankAngle h0 h1.le h2 _).mp hmem
  have hzero : |σ| = 0 := (Real.strictAntiOn_cos.injOn ⟨le_rfl, Real.pi_pos.le⟩
    ⟨abs_nonneg σ, abs_le.mpr ⟨hσ.1, hσ.2⟩⟩ (by simpa [Real.cos_abs] using hcos)).symm
  linarith

end AtmosphericEntry

/-! ## Section 3.6: Orbit Transfer, Injection, and Keplerian Conservation Laws -/

section OrbitTransferAndKepler

/-- Feasibility predicate for the 3D orbit transfer and injection OCP (`problem:orbit`). -/
def IsOrbitTransferFeasible {k : ℕ} (μ α ρ m₀ : ℝ) (r₀ v₀ : EuclideanSpace ℝ (Fin 3))
    (ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → Fin k → ℝ)
    (tf : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) (m : ℝ → ℝ)
    (T : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsGoddardFeasible μ α m₀ r₀ v₀ ψ tf r v m T ∧ ∀ t ∈ Set.Icc 0 tf, ‖T t‖ ≤ ρ
theorem isOrbitTransferFeasible_def {k : ℕ} (μ α ρ m₀ : ℝ) (r₀ v₀ : EuclideanSpace ℝ (Fin 3))
    (ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → Fin k → ℝ)
    (tf : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) (m : ℝ → ℝ)
    (T : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsOrbitTransferFeasible μ α ρ m₀ r₀ v₀ ψ tf r v m T =
      (IsGoddardFeasible μ α m₀ r₀ v₀ ψ tf r v m T ∧ ∀ t ∈ Set.Icc 0 tf, ‖T t‖ ≤ ρ) := by rfl
@[simp, grind =] lemma isOrbitTransferFeasible_iff {k : ℕ} {μ α ρ m₀ : ℝ}
    {r₀ v₀ : EuclideanSpace ℝ (Fin 3)}
    {ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → Fin k → ℝ}
    {tf : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {m : ℝ → ℝ}
    {T : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsOrbitTransferFeasible μ α ρ m₀ r₀ v₀ ψ tf r v m T ↔
      IsGoddardFeasible μ α m₀ r₀ v₀ ψ tf r v m T ∧ ∀ t ∈ Set.Icc 0 tf, ‖T t‖ ≤ ρ := Iff.rfl

/-- Fuel cost functional `∫ t in 0..tf, ‖T(t)‖₂` for `problem:orbit`. -/
noncomputable def orbitTransferCost (tf : ℝ) (T : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ t in (0 : ℝ)..tf, ‖T t‖
theorem orbitTransferCost_def (tf : ℝ) (T : ℝ → EuclideanSpace ℝ (Fin 3)) :
    orbitTransferCost tf T = ∫ t in (0 : ℝ)..tf, ‖T t‖ := by rfl
@[simp, grind =] lemma orbitTransferCost_apply (tf : ℝ) (T : ℝ → EuclideanSpace ℝ (Fin 3)) :
    orbitTransferCost tf T = ∫ t in (0 : ℝ)..tf, ‖T t‖ := by rfl

/-- Specific angular momentum `h(t) = r(t) ⨯₃ v(t)` along a 3D orbital trajectory. -/
def keplerAngularMomentum (r v : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ := r t ⨯₃ v t
theorem keplerAngularMomentum_def (r v : ℝ → Fin 3 → ℝ) (t : ℝ) :
    keplerAngularMomentum r v t = r t ⨯₃ v t := by rfl
@[simp, grind =] lemma keplerAngularMomentum_apply (r v : ℝ → Fin 3 → ℝ) (t : ℝ) :
    keplerAngularMomentum r v t = r t ⨯₃ v t := by rfl

/-- Specific mechanical energy `ε(t) = (1 / 2) * ‖v(t)‖₂² - μ / ‖r(t)‖₂` in a central field. -/
noncomputable def keplerEnergy (μ : ℝ) (r v : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (v t ⬝ᵥ v t) - μ / Real.sqrt (r t ⬝ᵥ r t)
theorem keplerEnergy_def (μ : ℝ) (r v : ℝ → Fin 3 → ℝ) (t : ℝ) :
    keplerEnergy μ r v t = (1 / 2 : ℝ) * (v t ⬝ᵥ v t) - μ / Real.sqrt (r t ⬝ᵥ r t) := by rfl
@[simp, grind =] lemma keplerEnergy_apply (μ : ℝ) (r v : ℝ → Fin 3 → ℝ) (t : ℝ) :
    keplerEnergy μ r v t = (1 / 2 : ℝ) * (v t ⬝ᵥ v t) - μ / Real.sqrt (r t ⬝ᵥ r t) := by rfl

/-- Laplace–Runge–Lenz / eccentricity vector
`e(t) = μ⁻¹ (v(t) ⨯₃ (r(t) ⨯₃ v(t))) - ‖r(t)‖₂⁻¹ r(t)`. -/
noncomputable def keplerEccentricityVec (μ : ℝ) (r v : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  μ⁻¹ • (v t ⨯₃ (r t ⨯₃ v t)) - (Real.sqrt (r t ⬝ᵥ r t))⁻¹ • r t
theorem keplerEccentricityVec_def (μ : ℝ) (r v : ℝ → Fin 3 → ℝ) (t : ℝ) :
    keplerEccentricityVec μ r v t =
      μ⁻¹ • (v t ⨯₃ (r t ⨯₃ v t)) - (Real.sqrt (r t ⬝ᵥ r t))⁻¹ • r t := by rfl
@[simp, grind =] lemma keplerEccentricityVec_apply (μ : ℝ) (r v : ℝ → Fin 3 → ℝ) (t : ℝ) :
    keplerEccentricityVec μ r v t =
      μ⁻¹ • (v t ⨯₃ (r t ⨯₃ v t)) - (Real.sqrt (r t ⬝ᵥ r t))⁻¹ • r t := by rfl

private lemma dotProduct_self_pos_of_ne_zero {n : Type*} [Fintype n] {x : n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)) fun heq ↦
  hx (funext fun i ↦ mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_self_nonneg (x j)).mp heq.symm i (Finset.mem_univ i)))

private lemma hasDerivAt_cross {f g : ℝ → Fin 3 → ℝ} {f' g' : Fin 3 → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s ⨯₃ g s) (f' ⨯₃ g t + f t ⨯₃ g') t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have hf0 := hasDerivAt_pi.mp hf 0; have hf1 := hasDerivAt_pi.mp hf 1
  have hf2 := hasDerivAt_pi.mp hf 2; have hg0 := hasDerivAt_pi.mp hg 0
  have hg1 := hasDerivAt_pi.mp hg 1; have hg2 := hasDerivAt_pi.mp hg 2
  fin_cases i
  · exact ((hf1.fun_mul hg2).fun_sub (hf2.fun_mul hg1)).congr_deriv (by simp [cross_apply]; ring)
  · exact ((hf2.fun_mul hg0).fun_sub (hf0.fun_mul hg2)).congr_deriv (by simp [cross_apply]; ring)
  · exact ((hf0.fun_mul hg1).fun_sub (hf1.fun_mul hg0)).congr_deriv (by simp [cross_apply]; ring)

private lemma continuousOn_cross {a b : ℝ} {f g : ℝ → Fin 3 → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    ContinuousOn (fun t ↦ f t ⨯₃ g t) (Set.Icc a b) := by
  have hfi := fun j : Fin 3 ↦ continuousOn_pi.mp hf j
  have hgi := fun j : Fin 3 ↦ continuousOn_pi.mp hg j
  refine continuousOn_pi.mpr fun i ↦ ?_; match i with
  | 0 =>
    simp only [cross_apply, Matrix.cons_val_zero]
    exact (hfi 1 |>.mul (hgi 2)).sub (hfi 2 |>.mul (hgi 1))
  | 1 =>
    simp only [cross_apply, Matrix.cons_val_one]
    exact (hfi 2 |>.mul (hgi 0)).sub (hfi 0 |>.mul (hgi 2))
  | 2 =>
    simp only [cross_apply, Matrix.cons_val_two]
    exact (hfi 0 |>.mul (hgi 1)).sub (hfi 1 |>.mul (hgi 0))

private lemma hasDerivAt_inv_sqrt_dot {r : ℝ → Fin 3 → ℝ} {v : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hr_ne : r t ≠ 0) (hr : HasDerivAt r (v t) t) :
    HasDerivAt (fun s ↦ (Real.sqrt (r s ⬝ᵥ r s))⁻¹)
      (-(r t ⬝ᵥ v t) / (Real.sqrt (r t ⬝ᵥ r t)) ^ 3) t := by
  have hpos : 0 < r t ⬝ᵥ r t := dotProduct_self_pos_of_ne_zero hr_ne
  have hsq : HasDerivAt (fun s ↦ r s ⬝ᵥ r s) (2 * (r t ⬝ᵥ v t)) t :=
    (hasDerivAt_dotProduct_fun hr hr).congr_deriv (by rw [dotProduct_comm (v t) (r t)]; ring)
  have hrt_ne : Real.sqrt (r t ⬝ᵥ r t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hrt : HasDerivAt (fun s ↦ Real.sqrt (r s ⬝ᵥ r s))
      ((r t ⬝ᵥ v t) / Real.sqrt (r t ⬝ᵥ r t)) t :=
    ((Real.hasDerivAt_sqrt hpos.ne').comp t hsq).congr_deriv (by field_simp [hrt_ne])
  exact (hrt.inv hrt_ne).congr_deriv (by field_simp [hrt_ne])

/-- **Keplerian specific angular momentum conservation**: for unforced Keplerian motion,
`(d/dt)(r(t) ⨯₃ v(t)) = 0`. -/
theorem hasDerivAt_keplerAngularMomentum {μ : ℝ} {r v : ℝ → Fin 3 → ℝ} {t : ℝ}
    (_hr_ne : r t ≠ 0) (hr : HasDerivAt r (v t) t)
    (hv : HasDerivAt v (-(μ / (Real.sqrt (r t ⬝ᵥ r t)) ^ 3) • r t) t) :
    HasDerivAt (keplerAngularMomentum r v) 0 t := by
  refine (hasDerivAt_cross hr hv).congr_deriv ?_
  rw [cross_self, zero_add, LinearMap.map_smul, cross_self, smul_zero]

/-- **Orbital plane invariance and constancy of specific angular momentum** on `[a, b]` (`a ≤ b`).
-/
theorem keplerAngularMomentum_const {μ a b : ℝ} (hab : a ≤ b) {r v : ℝ → Fin 3 → ℝ}
    (hr_cont : ContinuousOn r (Set.Icc a b)) (hv_cont : ContinuousOn v (Set.Icc a b))
    {F : Finset ℝ}
    (hode : ∀ t ∈ Set.Ioo a b \ (F : Set ℝ), r t ≠ 0 ∧ HasDerivAt r (v t) t ∧
      HasDerivAt v (-(μ / (Real.sqrt (r t ⬝ᵥ r t)) ^ 3) • r t) t) :
    ∀ t ∈ Set.Icc a b, keplerAngularMomentum r v t = keplerAngularMomentum r v a ∧
        r t ⬝ᵥ keplerAngularMomentum r v t = 0 := fun t ht ↦
  ⟨Quaternion.const_on_Icc_of_hasDerivAt_zero_off_finset hab (continuousOn_cross hr_cont hv_cont) F
      (fun s hs ↦ let ⟨hr_ne, hr, hv⟩ := hode s hs; hasDerivAt_keplerAngularMomentum hr_ne hr hv)
      t ht, dot_self_cross (r t) (v t)⟩

/-- **Keplerian specific mechanical energy conservation**: for unforced Keplerian motion,
`(d/dt)((1 / 2) * (v(t) ⬝ᵥ v(t)) - μ / ‖r(t)‖₂) = 0`. -/
theorem hasDerivAt_keplerEnergy {μ : ℝ} {r v : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hr_ne : r t ≠ 0) (hr : HasDerivAt r (v t) t)
    (hv : HasDerivAt v (-(μ / (Real.sqrt (r t ⬝ᵥ r t)) ^ 3) • r t) t) :
    HasDerivAt (keplerEnergy μ r v) 0 t := by
  have hv_sq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (v s ⬝ᵥ v s))
      (-(μ * (r t ⬝ᵥ v t) / (Real.sqrt (r t ⬝ᵥ r t)) ^ 3)) t := by
    refine ((hasDerivAt_dotProduct_fun hv hv).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [dotProduct_comm _ (v t), dotProduct_smul, smul_eq_mul, dotProduct_comm (v t) (r t)]; ring
  have hpot : HasDerivAt (fun s ↦ μ * (Real.sqrt (r s ⬝ᵥ r s))⁻¹)
      (-(μ * (r t ⬝ᵥ v t) / (Real.sqrt (r t ⬝ᵥ r t)) ^ 3)) t :=
    ((hasDerivAt_inv_sqrt_dot hr_ne hr).const_mul μ).congr_deriv (by ring)
  rw [show keplerEnergy μ r v = fun s ↦ (1 / 2 : ℝ) * (v s ⬝ᵥ v s) -
      μ * (Real.sqrt (r s ⬝ᵥ r s))⁻¹ from
    funext fun s ↦ by simp [keplerEnergy_apply, div_eq_mul_inv]]
  exact (hv_sq.sub hpot).congr_deriv (sub_self _)

/-- Constancy of Keplerian specific mechanical energy along an unforced trajectory on `[a, b]`. -/
theorem keplerEnergy_const {μ a b : ℝ} (hab : a ≤ b) {r v : ℝ → Fin 3 → ℝ}
    (hr_cont : ContinuousOn r (Set.Icc a b)) (hv_cont : ContinuousOn v (Set.Icc a b))
    (hr_ne : ∀ t ∈ Set.Icc a b, r t ≠ 0) {F : Finset ℝ}
    (hode : ∀ t ∈ Set.Ioo a b \ (F : Set ℝ),
      HasDerivAt r (v t) t ∧ HasDerivAt v (-(μ / (Real.sqrt (r t ⬝ᵥ r t)) ^ 3) • r t) t) :
    ∀ t ∈ Set.Icc a b, keplerEnergy μ r v t = keplerEnergy μ r v a := by
  have hr_norm_ne : ∀ t ∈ Set.Icc a b, Real.sqrt (r t ⬝ᵥ r t) ≠ 0 := fun t ht ↦
    (Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero (hr_ne t ht))).ne'
  have he_cont : ContinuousOn (keplerEnergy μ r v) (Set.Icc a b) :=
    (continuousOn_const.mul (Quaternion.continuousOn_dotProduct hv_cont hv_cont)).sub
      (continuousOn_const.div (Quaternion.continuousOn_dotProduct hr_cont hr_cont).sqrt hr_norm_ne)
  exact Quaternion.const_on_Icc_of_hasDerivAt_zero_off_finset hab he_cont F
    (fun t ht ↦ hasDerivAt_keplerEnergy (hr_ne t (Set.Ioo_subset_Icc_self ht.1))
      (hode t ht).1 (hode t ht).2)

/-- **Keplerian Laplace–Runge–Lenz / eccentricity vector conservation**: for unforced Keplerian
motion with `μ ≠ 0`, `(d/dt)(μ⁻¹ • (v(t) ⨯₃ (r(t) ⨯₃ v(t))) - ‖r(t)‖₂⁻¹ • r(t)) = 0`. -/
theorem hasDerivAt_keplerEccentricityVec {μ : ℝ} (hμ : μ ≠ 0) {r v : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hr_ne : r t ≠ 0) (hr : HasDerivAt r (v t) t)
    (hv : HasDerivAt v (-(μ / (Real.sqrt (r t ⬝ᵥ r t)) ^ 3) • r t) t) :
    HasDerivAt (keplerEccentricityVec μ r v) 0 t := by
  have hpos : 0 < r t ⬝ᵥ r t := dotProduct_self_pos_of_ne_zero hr_ne
  set ρ : ℝ := Real.sqrt (r t ⬝ᵥ r t)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hpos
  have hvh := (hasDerivAt_cross hv (hasDerivAt_keplerAngularMomentum hr_ne hr hv)).const_smul μ⁻¹
  have hradial := ((hasDerivAt_inv_sqrt_dot hr_ne hr).smul hr).congr_deriv (by abel :
    ρ⁻¹ • v t + (-(r t ⬝ᵥ v t) / ρ ^ 3) • r t = (-(r t ⬝ᵥ v t) / ρ ^ 3) • r t + ρ⁻¹ • v t)
  refine (hvh.sub hradial).congr_deriv ?_
  rw [map_zero, add_zero, LinearMap.map_smul, LinearMap.smul_apply, keplerAngularMomentum_apply,
    cross_cross_eq_smul_sub_smul', ← Real.sq_sqrt hpos.le]
  simp only [smul_sub, smul_smul]
  rw [show μ⁻¹ * (-(μ / ρ ^ 3) * (r t ⬝ᵥ v t)) = -(r t ⬝ᵥ v t) / ρ ^ 3 by
      field_simp [hμ, hρ_pos.ne'],
    show μ⁻¹ * (-(μ / ρ ^ 3) * ρ ^ 2) = -ρ⁻¹ by field_simp [hμ, hρ_pos.ne'],
    neg_smul, sub_neg_eq_add, sub_self]

/-- Constancy of the Keplerian eccentricity vector along an unforced trajectory on `[a, b]`. -/
theorem keplerEccentricityVec_const {μ a b : ℝ} (hμ : μ ≠ 0) (hab : a ≤ b) {r v : ℝ → Fin 3 → ℝ}
    (hr_cont : ContinuousOn r (Set.Icc a b)) (hv_cont : ContinuousOn v (Set.Icc a b))
    (hr_ne : ∀ t ∈ Set.Icc a b, r t ≠ 0) {F : Finset ℝ}
    (hode : ∀ t ∈ Set.Ioo a b \ (F : Set ℝ),
      HasDerivAt r (v t) t ∧ HasDerivAt v (-(μ / (Real.sqrt (r t ⬝ᵥ r t)) ^ 3) • r t) t) :
    ∀ t ∈ Set.Icc a b, keplerEccentricityVec μ r v t = keplerEccentricityVec μ r v a := by
  have hr_norm_ne : ∀ t ∈ Set.Icc a b, Real.sqrt (r t ⬝ᵥ r t) ≠ 0 := fun t ht ↦
    (Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero (hr_ne t ht))).ne'
  have he_cont : ContinuousOn (keplerEccentricityVec μ r v) (Set.Icc a b) :=
    continuousOn_pi.mpr fun i ↦ (continuousOn_const.mul (continuousOn_pi.mp
      (continuousOn_cross hv_cont (continuousOn_cross hr_cont hv_cont)) i)).sub
      (((Quaternion.continuousOn_dotProduct hr_cont hr_cont).sqrt.inv₀ hr_norm_ne).mul
        (continuousOn_pi.mp hr_cont i))
  exact Quaternion.const_on_Icc_of_hasDerivAt_zero_off_finset hab he_cont F
    (fun t ht ↦ hasDerivAt_keplerEccentricityVec hμ (hr_ne t (Set.Ioo_subset_Icc_self ht.1))
      (hode t ht).1 (hode t ht).2)

/-- Bridge from an unforced (`T = 0`) `Dynamics.IsOrbitTransferFeasible` trajectory to
conservation of specific angular momentum, mechanical energy, and eccentricity vector on `[0, tf]`.
-/
theorem orbitTransfer_unforced_kepler_conserved {k : ℕ} {μ α ρ m₀ : ℝ} (hμ : μ ≠ 0)
    {r₀ v₀ : EuclideanSpace ℝ (Fin 3)}
    {ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → Fin k → ℝ}
    {tf : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {m : ℝ → ℝ}
    (hfeas : IsOrbitTransferFeasible μ α ρ m₀ r₀ v₀ ψ tf r v m (fun _ ↦ 0)) :
    let r3 : ℝ → Fin 3 → ℝ := fun t ↦ (r t).ofLp
    let v3 : ℝ → Fin 3 → ℝ := fun t ↦ (v t).ofLp
    ∀ t ∈ Set.Icc 0 tf, keplerAngularMomentum r3 v3 t = keplerAngularMomentum r3 v3 0 ∧
      r3 t ⬝ᵥ keplerAngularMomentum r3 v3 t = 0 ∧
      keplerEnergy μ r3 v3 t = keplerEnergy μ r3 v3 0 ∧
      keplerEccentricityVec μ r3 v3 t = keplerEccentricityVec μ r3 v3 0 := by
  intro r3 v3 t ht
  obtain ⟨⟨htf, _, hr_cont, hv_cont, _, hpos, _, ⟨F, hdr, hdv, _⟩, _⟩, _⟩ := hfeas
  have hr3_cont : ContinuousOn r3 (Set.Icc 0 tf) := continuousOn_pi.mpr fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp_continuousOn hr_cont
  have hv3_cont : ContinuousOn v3 (Set.Icc 0 tf) := continuousOn_pi.mpr fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp_continuousOn hv_cont
  have hr3_ne : ∀ s ∈ Set.Icc 0 tf, r3 s ≠ 0 := fun s hs h0 ↦
    (hpos s hs).1 ((EuclideanSpace.equiv (Fin 3) ℝ).injective (by simpa [r3] using h0))
  have hode : ∀ s ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt r3 (v3 s) s ∧
      HasDerivAt v3 (-(μ / (Real.sqrt (r3 s ⬝ᵥ r3 s)) ^ 3) • r3 s) s := fun s hs ↦ by
    have hnorm : ‖r s‖ = Real.sqrt (r3 s ⬝ᵥ r3 s) := by
      rw [PiLp.norm_eq_of_L2]; simp [r3, dotProduct, Fin.sum_univ_three, sq]
    refine ⟨hasDerivAt_pi.mpr fun i ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt.comp_hasDerivAt s
          (hdr s hs)).congr_deriv rfl,
      hasDerivAt_pi.mpr fun i ↦ ?_⟩
    refine ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt.comp_hasDerivAt s
      (hdv s hs)).congr_deriv ?_
    simp [hnorm, r3]
  have hang := keplerAngularMomentum_const htf hr3_cont hv3_cont
    (fun s hs ↦ ⟨hr3_ne s (Set.Ioo_subset_Icc_self hs.1), (hode s hs).1, (hode s hs).2⟩) t ht
  exact ⟨hang.1, hang.2, keplerEnergy_const htf hr3_cont hv3_cont hr3_ne hode t ht,
    keplerEccentricityVec_const hμ htf hr3_cont hv3_cont hr3_ne hode t ht⟩

/-- Concrete circular Keplerian orbit witness (`r(t) = R • ![cos(ω t), sin(ω t), 0]` with
`ω ^ 2 = μ / R ^ 3`, `R > 0`, `μ > 0`): verifies exact conservation of `h = ![0, 0, R ^ 2 * ω]`,
`ε = -(μ / (2 * R))`, zero eccentricity `eVec = 0`, and `IsOrbitTransferFeasible`. -/
theorem circularKeplerOrbit_witness {R μ ω : ℝ} (hR : 0 < R) (hμ : 0 < μ)
    (hω : ω ^ 2 = μ / R ^ 3) :
    let r : ℝ → Fin 3 → ℝ := fun t ↦ R • ![Real.cos (ω * t), Real.sin (ω * t), 0]
    let v : ℝ → Fin 3 → ℝ := fun t ↦ (R * ω) • ![-Real.sin (ω * t), Real.cos (ω * t), 0]
    (∀ t : ℝ, r t ≠ 0 ∧ Real.sqrt (r t ⬝ᵥ r t) = R ∧
      HasDerivAt r (v t) t ∧ HasDerivAt v (-(μ / (Real.sqrt (r t ⬝ᵥ r t)) ^ 3) • r t) t ∧
      keplerAngularMomentum r v t = ![0, 0, R ^ 2 * ω] ∧
      keplerEnergy μ r v t = -(μ / (2 * R)) ∧ keplerEccentricityVec μ r v t = 0) ∧
    (∀ tf : ℝ, 0 ≤ tf →
      IsOrbitTransferFeasible μ 1 0 1 (WithLp.toLp 2 (r 0)) (WithLp.toLp 2 (v 0))
        (fun p ↦ ![(p.1.ofLp ⬝ᵥ p.1.ofLp - R ^ 2) / 2, p.1.ofLp ⬝ᵥ p.2.ofLp])
        tf (fun t ↦ WithLp.toLp 2 (r t)) (fun t ↦ WithLp.toLp 2 (v t))
        (fun _ ↦ 1) (fun _ ↦ 0)) := by
  intro r v
  have hr_dot : ∀ t : ℝ, r t ⬝ᵥ r t = R ^ 2 := fun t ↦ by
    simp [r, dotProduct, Fin.sum_univ_three]
    linear_combination R ^ 2 * Real.cos_sq_add_sin_sq (ω * t)
  have hr_norm : ∀ t : ℝ, Real.sqrt (r t ⬝ᵥ r t) = R := fun t ↦ by
    rw [hr_dot t, Real.sqrt_sq hR.le]
  have hr_ne : ∀ t : ℝ, r t ≠ 0 := fun t h0 ↦ by
    have hd := hr_dot t; rw [h0, zero_dotProduct] at hd; nlinarith [sq_pos_of_pos hR]
  have hv_dot : ∀ t : ℝ, v t ⬝ᵥ v t = R ^ 2 * ω ^ 2 := fun t ↦ by
    simp [v, dotProduct, Fin.sum_univ_three]
    linear_combination (R * ω) ^ 2 * Real.cos_sq_add_sin_sq (ω * t)
  have hdrv : ∀ t : ℝ, HasDerivAt r (v t) t ∧
      HasDerivAt v (-(μ / (Real.sqrt (r t ⬝ᵥ r t)) ^ 3) • r t) t := fun t ↦ by
    refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_⟩
    · fin_cases i
      · exact ((hasDerivAt_cos_mul ω t).const_mul R).congr_deriv (by simp [v]; ring)
      · exact ((hasDerivAt_sin_mul ω t).const_mul R).congr_deriv (by simp [v]; ring)
      · simpa [r, v] using hasDerivAt_const t (0 : ℝ)
    · fin_cases i
      · refine (((hasDerivAt_sin_mul ω t).neg).const_mul (R * ω)).congr_deriv ?_
        rw [hr_norm t]
        simp only [r, mul_neg, Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, neg_mul,
          Matrix.cons_val_zero, neg_inj]
        calc R * ω * (ω * Real.cos (ω * t)) = ω ^ 2 * (R * Real.cos (ω * t)) := by ring
          _ = μ / R ^ 3 * (R * Real.cos (ω * t)) := by rw [hω]
      · refine ((hasDerivAt_cos_mul ω t).const_mul (R * ω)).congr_deriv ?_
        rw [hr_norm t]
        simp only [r, neg_mul, mul_neg, Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_zero, neg_inj]
        calc R * ω * (ω * Real.sin (ω * t)) = ω ^ 2 * (R * Real.sin (ω * t)) := by ring
          _ = μ / R ^ 3 * (R * Real.sin (ω * t)) := by rw [hω]
      · simpa [v, r] using hasDerivAt_const t (0 : ℝ)
  have hh_eq : ∀ t : ℝ, keplerAngularMomentum r v t = ![0, 0, R ^ 2 * ω] := fun t ↦ by
    ext i; fin_cases i <;> simp [keplerAngularMomentum_apply, r, v, cross_apply]
    linear_combination R ^ 2 * ω * Real.cos_sq_add_sin_sq (ω * t)
  have he_eq : ∀ t : ℝ, keplerEnergy μ r v t = -(μ / (2 * R)) := fun t ↦ by
    rw [keplerEnergy_apply, hv_dot t, hr_norm t, hω]; field_simp [hR.ne']; ring
  have heVec_eq : ∀ t : ℝ, keplerEccentricityVec μ r v t = 0 := fun t ↦ by
    rw [keplerEccentricityVec_apply, ← keplerAngularMomentum_apply r v t, hh_eq t, hr_norm t]
    have hvh : v t ⨯₃ ![0, 0, R ^ 2 * ω] = (R ^ 3 * ω ^ 2) • ![Real.cos (ω * t),
        Real.sin (ω * t), 0] := by
      ext i; fin_cases i <;> simp [v, cross_apply] <;> ring
    rw [hvh]; ext i; fin_cases i
    · simp only [r, Matrix.cons_val_zero, Fin.zero_eta, Fin.isValue, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply]
      rw [hω]; field_simp [hμ.ne', hR.ne']; ring
    · simp only [r, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.mk_one, Fin.isValue,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [hω]; field_simp [hμ.ne', hR.ne']; ring
    · simp [r]
  refine ⟨fun t ↦ ⟨hr_ne t, hr_norm t, (hdrv t).1, (hdrv t).2, hh_eq t, he_eq t, heVec_eq t⟩,
    fun tf htf ↦ ?_⟩
  let toLpCLM : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  have hr_cont : Continuous fun t ↦ WithLp.toLp 2 (r t) :=
    toLpCLM.continuous.comp (continuous_pi fun i ↦ by fin_cases i <;> dsimp [r] <;> fun_prop)
  have hv_cont : Continuous fun t ↦ WithLp.toLp 2 (v t) :=
    toLpCLM.continuous.comp (continuous_pi fun i ↦ by fin_cases i <;> dsimp [v] <;> fun_prop)
  refine isOrbitTransferFeasible_iff.mpr ⟨isGoddardFeasible_iff.mpr ⟨htf, by norm_num,
    hr_cont.continuousOn, hv_cont.continuousOn, continuousOn_const,
    fun t _ ↦ ⟨fun h0 ↦ hr_ne t (congrArg WithLp.ofLp h0), zero_lt_one⟩,
    by simp, ⟨∅, fun t _ ↦ toLpCLM.hasFDerivAt.comp_hasDerivAt t (hdrv t).1,
      fun t _ ↦ ?_, fun t _ ↦ by simpa using hasDerivAt_const t (1 : ℝ)⟩, rfl, rfl, rfl, ?_⟩,
    fun _ _ ↦ by simp⟩
  · have hnorm3 : ‖WithLp.toLp 2 (r t)‖ = R := by
      rw [PiLp.norm_eq_of_L2]; simpa [dotProduct, Fin.sum_univ_three, sq] using hr_norm t
    refine (toLpCLM.hasFDerivAt.comp_hasDerivAt t (hdrv t).2).congr_deriv ?_
    ext i; simp [toLpCLM, hnorm3, hr_norm t]
  · ext i; fin_cases i
    · simp [hr_dot tf]
    · simp [r, v, dotProduct, Fin.sum_univ_three]; ring

end OrbitTransferAndKepler

end Dynamics

end Papers.arxiv_2108_02335
