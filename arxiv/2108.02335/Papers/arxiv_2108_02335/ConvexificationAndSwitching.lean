module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Danylo Malyuta, Yue Yu, Purnanand Elango, and Behçet Açıkmeşe, "Advances in Trajectory Optimization
for Space Vehicle Control", arXiv:2108.02335v2, https://arxiv.org/abs/2108.02335v2.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Conic.YakubovichSLemma
public import PaperLib.Optimization.Control.LosslessConvexification
public import PaperLib.Optimization.StateTriggered

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Lossless Convexification, State-Triggered Constraints, and Homotopy Switching

Formalization of Sections 2.3 and 2.5 (`2.5`, `2.5.1`, `2.5.2`) of *Advances in Trajectory
Optimization for Space Vehicle Control* (`arXiv:2108.02335v2`, Malyuta, Yu, Elango, and Açıkmeşe):
thrust annulus vs. lifted SOC lossless convexification in `ℝ³` with a 3-DoF double-integrator
witness, unit-quaternion keep-out convexification on `Fin 4`, Big-$M$ if-then switching, scalar and
compound Boolean STCs vs. bidirectional LCPs, $\mathcal{S}$-procedure / Yakubovich
$\mathcal{S}$-lemma / SOS nonnegativity certificates, and RASHS/CSC sigmoid homotopy convergence.

## Main declarations

- **Sec. 2.3**: `Dynamics.thrust3D_annulus_not_convex`,
  `Dynamics.liftedThrustCone3D_convex_isCompact`, `Dynamics.thrust3D_trajectory_lifting_iff`,
  `Dynamics.thrust3D_annulus_subset_fst_liftedThrustCone`,
  `Dynamics.thrust3D_losslessConvexification_lti`,
  `Dynamics.thrust3D_losslessConvexification_bolza`,
  `Dynamics.thrust3D_losslessConvexification_pontryagin_optimal`,
  `Dynamics.doubleInt3D_lossless_witness`, `Dynamics.quaternion_keepOut_convexification_iff`,
  `Dynamics.quaternion_keepOut_trajectory_convexification`,
  `Dynamics.quaternion_keepOut_spectral_shift_iff`, `Dynamics.quaternion_keepOut_witness_fin4`.
- **Sec. 2.5**: `Optimization.ifthen_iff_forall_isAndAndSTC`, `Optimization.mip_ifthen_sound`,
  `Optimization.mip_ifthen_equiv_of_boxBounds`,
  `Optimization.mip_boundary_ambiguity_and_fin2_witness`.
- **Sec. 2.5.1**: `Optimization.scalar_stc_equivalences`,
  `Optimization.scalar_stc_forall_equivalences`, `Optimization.slackSTC_nonunique_witness`,
  `Optimization.bidirectionalLCP_strict_inclusion`,
  `Optimization.compound_stc_continuous_equivalences`,
  `Optimization.compound_stc_extremal_equivalences`,
  `Optimization.compound_stc_implication_diamond`, `Optimization.compound_stc_mutual_separation`,
  `Optimization.sProcedure_homog_nonneg_of_lmi`, `Optimization.sProcedure_inhomog_nonneg_of_lmi`,
  `Optimization.sLemma_inhomog_nonneg_iff`, `Optimization.sProcedure_sLemma_fin2_witness`,
  `Optimization.sos_nonneg_of_certificate`, `Optimization.sos_fin2_witness`.
- **Sec. 2.5.2**: `Optimization.mip_implies_prod_smul_eq_zero`,
  `Optimization.isAndAndSTC_iff_threshold_prod_smul_eq_zero`,
  `Optimization.isAndAndSTC_iff_mip_prod_smul_eq_zero_of_ne_zero`,
  `Optimization.sigmoid_homotopy_properties`, `Optimization.rashsSmoothedDynamics`,
  `Optimization.rashsSmoothedDynamics_def`, `Optimization.rashsSmoothedDynamics_apply`,
  `Optimization.cscSmoothedControl`, `Optimization.cscSmoothedControl_def`,
  `Optimization.cscSmoothedControl_apply`, `Optimization.rashsSmoothedDynamics_denom_pos`,
  `Optimization.cscSmoothedControl_denom_pos`, `Optimization.rashsSmoothedDynamics_mem_convexHull`,
  `Optimization.cscSmoothedControl_mem_convexHull`,
  `Optimization.tendsto_rashsSmoothedDynamics_atTop`,
  `Optimization.tendsto_rashsSmoothedDynamics_atTop_of_automaton`,
  `Optimization.tendsto_cscSmoothedControl_atTop`,
  `Optimization.tendsto_cscSmoothedControl_atTop_of_switching`,
  `Optimization.twoPhase_switching_rashs_and_csc_witness`.

All declarations are placed inside `namespace Papers.arxiv_2108_02335`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Matrix MatrixOrder Topology

namespace Papers.arxiv_2108_02335

/-! ## Section 2.3: Lossless Convexification -/

namespace Dynamics
open _root_.Dynamics

section ThrustConvexification3D

/-- For `0 < ρMin ≤ ρMax`, the three-dimensional thrust annulus `{T : ℝ³ | ρMin ≤ ‖T‖ ≤ ρMax}`
is nonconvex. -/
theorem thrust3D_annulus_not_convex {ρMin ρMax : ℝ} (hρMin : 0 < ρMin) (hρ : ρMin ≤ ρMax) :
    ¬ Convex ℝ (thrustAnnulus (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) :=
  not_convex_thrustAnnulus hρMin hρ

/-- The lifted three-dimensional thrust second-order cone
`{(T, σ) : ℝ³ × ℝ | ‖T‖ ≤ σ ∧ ρMin ≤ σ ∧ σ ≤ ρMax}` is convex, closed, and compact. -/
theorem liftedThrustCone3D_convex_isCompact (ρMin ρMax : ℝ) :
    Convex ℝ (liftedThrustCone (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) ∧
      IsClosed (liftedThrustCone (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) ∧
      IsCompact (liftedThrustCone (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) :=
  ⟨convex_liftedThrustCone _ _ _, isClosed_liftedThrustCone _ _ _,
    isCompact_liftedThrustCone _ _ _⟩

/-- Along `[0, t_f]`, `T : ℝ → ℝ³` satisfies `ρMin ≤ ‖T t‖ ≤ ρMax` iff `(T t, ‖T t‖)` lies in
`liftedThrustCone (EuclideanSpace ℝ (Fin 3)) ρMin ρMax`; conversely, any lifted trajectory `(T, σ)`
saturating `‖T t‖ = σ t` recovers thrust-annulus feasibility. -/
theorem thrust3D_trajectory_lifting_iff (ρMin ρMax t_f : ℝ)
    (T : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ((∀ t ∈ Set.Icc 0 t_f, T t ∈ thrustAnnulus (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) ↔
      ∀ t ∈ Set.Icc 0 t_f,
        (T t, ‖T t‖) ∈ liftedThrustCone (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) ∧
    (∀ σ : ℝ → ℝ,
      (∀ t ∈ Set.Icc 0 t_f,
        (T t, σ t) ∈ liftedThrustCone (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) →
      (∀ t ∈ Set.Icc 0 t_f, ‖T t‖ = σ t) →
      ∀ t ∈ Set.Icc 0 t_f, T t ∈ thrustAnnulus (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) :=
  ⟨forall₂_congr fun _ _ ↦ mem_thrustAnnulus_iff_mem_liftedThrustCone,
    fun _ hc heq t ht ↦ mem_thrustAnnulus_of_norm_eq (hc t ht) (heq t ht)⟩

/-- The projection of the lifted second-order cone onto `ℝ³` contains the thrust annulus, whereas
for `0 < ρMin ≤ ρMax` the projection strictly contains `0 ∉ thrustAnnulus`. -/
theorem thrust3D_annulus_subset_fst_liftedThrustCone {ρMin ρMax : ℝ}
    (hρMin : 0 < ρMin) (hρ : ρMin ≤ ρMax) :
    thrustAnnulus (EuclideanSpace ℝ (Fin 3)) ρMin ρMax ⊆
        Prod.fst '' liftedThrustCone (EuclideanSpace ℝ (Fin 3)) ρMin ρMax ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈
        Prod.fst '' liftedThrustCone (EuclideanSpace ℝ (Fin 3)) ρMin ρMax ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∉ thrustAnnulus (EuclideanSpace ℝ (Fin 3)) ρMin ρMax := by
  refine ⟨fun T hT ↦ ⟨(T, ‖T‖), mem_thrustAnnulus_iff_mem_liftedThrustCone.mp hT, rfl⟩,
    ⟨(0, ρMin), ?_, rfl⟩, ?_⟩
  · rw [mem_liftedThrustCone_iff, norm_zero]; exact ⟨hρMin.le, le_rfl, hρ⟩
  · rw [mem_thrustAnnulus_iff, norm_zero]; intro h; linarith

/-- Specialization of continuous-time LTI lossless convexification recovery to three-dimensional
thrust vectors `T : ℝ → EuclideanSpace ℝ (Fin 3)` on `[0, t_f]`. -/
theorem thrust3D_losslessConvexification_lti {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n (Fin 3) ℝ} (hctrl : Matrix.IsControllable A B)
    (g : ℝ → EuclideanSpace ℝ n) {ρMin ρMax t_f : ℝ} (ht_f : 0 ≤ t_f)
    {x₀ : EuclideanSpace ℝ n} {x_star : ℝ → EuclideanSpace ℝ n}
    {T_star : ℝ → EuclideanSpace ℝ (Fin 3)} {σ_star : ℝ → ℝ}
    (hadm_star : IsPiecewiseAdmissibleProcess
      (fun t x (q : EuclideanSpace ℝ (Fin 3) × ℝ) ↦
        WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ q.1.ofLp) + g t)
      (fun _ _ q ↦ q.2) (liftedThrustCone (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) 0 t_f x₀ x_star
      (fun t ↦ (T_star t, σ_star t)))
    (p₀ : ℝ) {η : n → ℝ} (hη : η ≠ 0)
    (hmin : ∀ t ∈ Set.Ioo 0 t_f, IsMinOn (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        inner ℝ (WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((t_f - t) • Aᵀ) *ᵥ η))) q.1 +
          p₀ * q.2)
      (liftedThrustCone (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) (T_star t, σ_star t)) :
    ({t ∈ Set.Icc 0 t_f | Bᵀ *ᵥ (NormedSpace.exp ((t_f - t) • Aᵀ) *ᵥ η) = 0}).Finite ∧
      (∀ t ∈ Set.Ioo 0 t_f, Bᵀ *ᵥ (NormedSpace.exp ((t_f - t) • Aᵀ) *ᵥ η) ≠ 0 →
        ‖T_star t‖ = σ_star t ∧
        T_star t ∈ thrustAnnulus (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) ∧
      ∃ T_feas : ℝ → EuclideanSpace ℝ (Fin 3),
        (∀ t ∈ Set.Ioo 0 t_f, Bᵀ *ᵥ (NormedSpace.exp ((t_f - t) • Aᵀ) *ᵥ η) ≠ 0 →
          T_feas t = T_star t) ∧
        ({t ∈ Set.Icc 0 t_f | T_feas t ≠ T_star t}).Finite ∧
        IsPiecewiseAdmissibleProcess
          (fun t x T ↦ WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ T.ofLp) + g t)
          (fun _ _ T ↦ ‖T‖) (thrustAnnulus (EuclideanSpace ℝ (Fin 3)) ρMin ρMax)
          0 t_f x₀ x_star T_feas ∧
        (∀ t ∈ Set.Icc 0 t_f, ‖T_feas t‖ = σ_star t) ∧
        (∫ t in (0 : ℝ)..t_f, ‖T_feas t‖) = ∫ t in (0 : ℝ)..t_f, σ_star t :=
  losslessConvexification_lti_of_isControllable hctrl g ht_f hadm_star p₀ hη hmin

/-- Specialization of Bolza optimality equivalence under lossless convexification to
three-dimensional thrust vectors `EuclideanSpace ℝ (Fin 3)` on `[0, t_f]`. -/
theorem thrust3D_losslessConvexification_bolza {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n (Fin 3) ℝ} (hctrl : Matrix.IsControllable A B)
    (g : ℝ → EuclideanSpace ℝ n) (Φ : EuclideanSpace ℝ n → ℝ) (S_term : Set (EuclideanSpace ℝ n))
    {ρMin ρMax t_f : ℝ} (ht_f : 0 ≤ t_f) {x₀ : EuclideanSpace ℝ n}
    {x_star : ℝ → EuclideanSpace ℝ n} {T_star : ℝ → EuclideanSpace ℝ (Fin 3)} {σ_star : ℝ → ℝ}
    (hadm_star : IsPiecewiseAdmissibleProcess
      (fun t x (q : EuclideanSpace ℝ (Fin 3) × ℝ) ↦
        WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ q.1.ofLp) + g t)
      (fun _ _ q ↦ q.2) (liftedThrustCone (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) 0 t_f x₀ x_star
      (fun t ↦ (T_star t, σ_star t)))
    (p₀ : ℝ) {η : n → ℝ} (hη : η ≠ 0)
    (hmin : ∀ t ∈ Set.Ioo 0 t_f, IsMinOn (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        inner ℝ (WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((t_f - t) • Aᵀ) *ᵥ η))) q.1 +
          p₀ * q.2)
      (liftedThrustCone (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) (T_star t, σ_star t))
    (hopt_rel : ∀ (x : ℝ → EuclideanSpace ℝ n) (q : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ),
      IsPiecewiseAdmissibleProcess
        (fun t z v ↦ WithLp.toLp 2 (A *ᵥ z.ofLp + B *ᵥ v.1.ofLp) + g t) (fun _ _ v ↦ v.2)
        (liftedThrustCone (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) 0 t_f x₀ x q →
      x t_f ∈ S_term →
      bolzaCost (fun _ _ (v : EuclideanSpace ℝ (Fin 3) × ℝ) ↦ v.2) Φ 0 t_f x_star
          (fun t ↦ (T_star t, σ_star t)) ≤
        bolzaCost (fun _ _ (v : EuclideanSpace ℝ (Fin 3) × ℝ) ↦ v.2) Φ 0 t_f x q) :
    ∃ T_feas : ℝ → EuclideanSpace ℝ (Fin 3),
      IsPiecewiseAdmissibleProcess
        (fun t x T ↦ WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ T.ofLp) + g t)
        (fun _ _ T ↦ ‖T‖) (thrustAnnulus (EuclideanSpace ℝ (Fin 3)) ρMin ρMax)
        0 t_f x₀ x_star T_feas ∧
      bolzaCost (fun _ _ (T : EuclideanSpace ℝ (Fin 3)) ↦ ‖T‖) Φ 0 t_f x_star T_feas =
        bolzaCost (fun _ _ (q : EuclideanSpace ℝ (Fin 3) × ℝ) ↦ q.2) Φ 0 t_f x_star
          (fun t ↦ (T_star t, σ_star t)) ∧
      ∀ (x : ℝ → EuclideanSpace ℝ n) (T : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsPiecewiseAdmissibleProcess
          (fun t z v ↦ WithLp.toLp 2 (A *ᵥ z.ofLp + B *ᵥ v.ofLp) + g t)
          (fun _ _ v ↦ ‖v‖) (thrustAnnulus (EuclideanSpace ℝ (Fin 3)) ρMin ρMax)
          0 t_f x₀ x T →
        x t_f ∈ S_term →
        bolzaCost (fun _ _ (v : EuclideanSpace ℝ (Fin 3)) ↦ ‖v‖) Φ 0 t_f x_star T_feas ≤
          bolzaCost (fun _ _ (v : EuclideanSpace ℝ (Fin 3)) ↦ ‖v‖) Φ 0 t_f x T :=
  losslessConvexification_bolza_equivalence hctrl g Φ S_term ht_f hadm_star p₀ hη hmin hopt_rel

/-- Specialization of normal Pontryagin global optimality for fixed-endpoint lossless
convexification to three-dimensional thrust vectors `EuclideanSpace ℝ (Fin 3)` on `[0, t_f]`. -/
theorem thrust3D_losslessConvexification_pontryagin_optimal {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n (Fin 3) ℝ} (hctrl : Matrix.IsControllable A B)
    (g : ℝ → EuclideanSpace ℝ n) (Φ : EuclideanSpace ℝ n → ℝ)
    {ρMin ρMax t_f : ℝ} (ht_f : 0 ≤ t_f) {x₀ x_ref : EuclideanSpace ℝ n}
    {x_star : ℝ → EuclideanSpace ℝ n} {T_star : ℝ → EuclideanSpace ℝ (Fin 3)} {σ_star : ℝ → ℝ}
    (hadm_star : IsPiecewiseAdmissibleProcess
      (fun t x (q : EuclideanSpace ℝ (Fin 3) × ℝ) ↦
        WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ q.1.ofLp) + g t)
      (fun _ _ q ↦ q.2) (liftedThrustCone (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) 0 t_f x₀ x_star
      (fun t ↦ (T_star t, σ_star t)))
    (hterm_star : x_star t_f = x_ref) {p₀ : ℝ} (hp₀ : 0 < p₀) {η : n → ℝ} (hη : η ≠ 0)
    (hmin : ∀ t ∈ Set.Ioo 0 t_f, IsMinOn (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        inner ℝ (WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((t_f - t) • Aᵀ) *ᵥ η))) q.1 +
          p₀ * q.2)
      (liftedThrustCone (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) (T_star t, σ_star t)) :
    ∃ T_feas : ℝ → EuclideanSpace ℝ (Fin 3),
      IsPiecewiseAdmissibleProcess
        (fun t x T ↦ WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ T.ofLp) + g t)
        (fun _ _ T ↦ ‖T‖) (thrustAnnulus (EuclideanSpace ℝ (Fin 3)) ρMin ρMax)
        0 t_f x₀ x_star T_feas ∧
      (∫ t in (0 : ℝ)..t_f, ‖T_feas t‖) = (∫ t in (0 : ℝ)..t_f, σ_star t) ∧
      ∀ (x : ℝ → EuclideanSpace ℝ n) (T : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsPiecewiseAdmissibleProcess
          (fun t z v ↦ WithLp.toLp 2 (A *ᵥ z.ofLp + B *ᵥ v.ofLp) + g t)
          (fun _ _ v ↦ ‖v‖) (thrustAnnulus (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) 0 t_f x₀ x T →
        x t_f = x_ref →
        (∫ t in (0 : ℝ)..t_f, ‖T_feas t‖) ≤ (∫ t in (0 : ℝ)..t_f, ‖T t‖) ∧
        bolzaCost (fun _ _ (v : EuclideanSpace ℝ (Fin 3)) ↦ ‖v‖) Φ 0 t_f x_star T_feas ≤
          bolzaCost (fun _ _ (v : EuclideanSpace ℝ (Fin 3)) ↦ ‖v‖) Φ 0 t_f x T :=
  losslessConvexification_pontryagin_optimal_of_pos hctrl g Φ ht_f hadm_star hterm_star hp₀ hη hmin

end ThrustConvexification3D

section DoubleIntegrator3DWitness

private lemma isControllable_doubleInt3 :
    Matrix.IsControllable (Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 0)
      (Matrix.of fun (i : Fin 3 ⊕ Fin 3) (j : Fin 3) ↦
        match i with | Sum.inl _ => 0 | Sum.inr k => if k = j then 1 else 0) := by
  rw [Matrix.isControllable_iff_exists_posDef_controllabilityGramian]
  refine ⟨2, ?_⟩
  have hgram : Matrix.controllabilityGramian
      (Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 0)
      (Matrix.of fun (i : Fin 3 ⊕ Fin 3) (j : Fin 3) ↦
        match i with | Sum.inl _ => 0 | Sum.inr k => if k = j then 1 else 0) 2 = 1 := by
    rw [Matrix.controllabilityGramian_def, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one, Matrix.one_mul]
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Matrix.one_apply]
  rw [hgram]; exact Matrix.PosDef.one

private noncomputable def di3ZPos (t : ℝ) : ℝ := if t ≤ 1 then t else t - (t - 1) ^ 2
private noncomputable def di3ZVel (t : ℝ) : ℝ := if t ≤ 1 then 1 else 3 - 2 * t
private noncomputable def di3ZThrust (t : ℝ) : ℝ :=
  if t < 1 then 1 else if t = 1 then 0 else -1
private noncomputable def di3XStar (t : ℝ) : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) :=
  WithLp.toLp 2 (Sum.elim ![t, 0, di3ZPos t] ![1, 0, di3ZVel t])
private noncomputable def di3TStar (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, di3ZThrust t]

private lemma continuousOn_di3XStar : ContinuousOn di3XStar (Set.Icc 0 2) := by
  have hpos : Continuous di3ZPos := by
    unfold di3ZPos
    exact Continuous.if_le continuous_id (by fun_prop) continuous_id continuous_const
      fun t ht ↦ by rw [ht]; norm_num
  have hvel : Continuous di3ZVel := by
    unfold di3ZVel
    exact Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const
      fun t ht ↦ by rw [ht]; norm_num
  have hpi : Continuous fun t : ℝ ↦ Sum.elim ![t, 0, di3ZPos t] ![1, 0, di3ZVel t] := by
    refine continuous_pi fun i ↦ ?_
    rcases i with i | i <;> fin_cases i <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [continuous_id, continuous_const, hpos, continuous_const, continuous_const, hvel]
  exact ((WithLp.linearEquiv 2 ℝ (Fin 3 ⊕ Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
    hpi).continuousOn

private lemma di3_switching_eq (t : ℝ) :
    (Matrix.of fun (i : Fin 3 ⊕ Fin 3) (j : Fin 3) ↦
        match i with | Sum.inl _ => 0 | Sum.inr k => if k = j then 1 else 0)ᵀ *ᵥ
      (NormedSpace.exp ((2 - t) • (Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 0)ᵀ) *ᵥ
        Sum.elim ![0, 0, (-2 : ℝ)] ![0, 0, 2]) = ![0, 0, 2 * (t - 1)] := by
  let A : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := Matrix.fromBlocks 0 1 0 0
  have hA2 : A ^ 2 = 0 := by
    rw [pow_two]; ext (i | i) (j | j) <;> simp [A, Matrix.fromBlocks_multiply]
  have hsqT : Aᵀ ^ 2 = 0 := by rw [← Matrix.transpose_pow, hA2, Matrix.transpose_zero]
  have hexp : NormedSpace.exp ((2 - t) • Aᵀ) = 1 + (2 - t) • Aᵀ := by
    have hvan : ∀ i : ℕ, i ∉ Finset.range 2 →
        (Nat.factorial i : ℝ)⁻¹ • ((2 - t) • Aᵀ) ^ i = 0 := fun i hi ↦ by
      have hge : 2 ≤ i := not_lt.mp (Finset.mem_range.not.mp hi)
      rw [smul_pow, ← Nat.sub_add_cancel hge, pow_add Aᵀ, hsqT, mul_zero, smul_zero, smul_zero]
    rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
    rw [tsum_eq_sum (s := Finset.range 2) fun i hi ↦ by
      simpa [NormedSpace.expSeries_apply_eq] using hvan i hi]
    simp [Finset.sum_range_succ]
  rw [show Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 0 = A from rfl, hexp]
  ext j; fin_cases j
  · simp [A, Matrix.mulVec, dotProduct, Matrix.one_apply, Fin.sum_univ_three]
  · simp [A, Matrix.mulVec, dotProduct, Matrix.one_apply, Fin.sum_univ_three]
  · simp [A, Matrix.mulVec, dotProduct, Matrix.one_apply, Fin.sum_univ_three]; ring

private lemma di3_z_hasDerivAt {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 2 \ ({1} : Set ℝ)) :
    HasDerivAt di3ZPos (di3ZVel t) t ∧ HasDerivAt di3ZVel (di3ZThrust t - 1) t := by
  have ht1 : t ≠ 1 := fun h ↦ ht.2 (by simp [h])
  rcases lt_or_gt_of_ne ht1 with h1 | h1
  · refine ⟨((hasDerivAt_id t).congr_deriv (ite_eq_left h1.le).symm).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Iio.mem_nhds h1)
          fun s hs ↦ ite_eq_left (Set.mem_Iio.mp hs).le),
      ((hasDerivAt_const t (1 : ℝ)).congr_deriv
        (by rw [show di3ZThrust t = 1 from ite_eq_left h1]; norm_num)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Iio.mem_nhds h1)
          fun s hs ↦ ite_eq_left (Set.mem_Iio.mp hs).le)⟩
  · have hdt : di3ZThrust t = -1 := by
      dsimp only [di3ZThrust]; rw [ite_eq_right (not_lt.mpr h1.le), ite_eq_right h1.ne']
    have hvt : di3ZVel t = 3 - 2 * t := ite_eq_right (not_le.mpr h1)
    have hsq : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (t - 1)) t := by
      simpa [Function.comp_def] using
        (hasDerivAt_pow 2 (t - 1)).scomp t ((hasDerivAt_id t).sub_const 1)
    have hd0 : HasDerivAt (fun s : ℝ ↦ s - (s - 1) ^ 2) (di3ZVel t) t :=
      (HasDerivAt.sub (hasDerivAt_id t) hsq).congr_deriv (by rw [hvt]; ring)
    have hd1 : HasDerivAt (fun s : ℝ ↦ 3 - 2 * s) (di3ZThrust t - 1) t :=
      (HasDerivAt.sub (hasDerivAt_const t (3 : ℝ))
        ((hasDerivAt_id t).const_mul 2)).congr_deriv (by rw [hdt]; norm_num)
    exact ⟨hd0.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h1)
        fun s hs ↦ ite_eq_right (not_le.mpr (Set.mem_Ioi.mp hs))),
      hd1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h1)
        fun s hs ↦ ite_eq_right (not_le.mpr (Set.mem_Ioi.mp hs)))⟩

private lemma di3_hmin {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 2) :
    IsMinOn (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ 2 * (t - 1) * q.1.ofLp 2 + 3 * q.2)
      (liftedThrustCone (EuclideanSpace ℝ (Fin 3)) 1 2) (di3TStar t, (1 : ℝ)) := by
  intro q hq
  rw [mem_liftedThrustCone_iff] at hq
  have hq2_sq : (q.1.ofLp 2) ^ 2 ≤ q.2 ^ 2 := by
    have hsum : (q.1.ofLp 2) ^ 2 ≤ ‖q.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
      nlinarith [sq_nonneg (q.1.ofLp 0), sq_nonneg (q.1.ofLp 1)]
    exact hsum.trans (pow_le_pow_left₀ (norm_nonneg _) hq.1 2)
  have hq_abs : -(q.2) ≤ q.1.ofLp 2 ∧ q.1.ofLp 2 ≤ q.2 :=
    abs_le.mp (by rw [← Real.sqrt_sq_eq_abs]
                  exact Real.sqrt_le_iff.mpr ⟨by linarith [hq.2.1], hq2_sq⟩)
  change 2 * (t - 1) * di3ZThrust t + 3 * 1 ≤ 2 * (t - 1) * q.1.ofLp 2 + 3 * q.2
  rcases lt_trichotomy t 1 with h1 | rfl | h1
  · rw [show di3ZThrust t = 1 from ite_eq_left h1]
    have pA : (2 * t + 1) * (q.2 - 1) ≥ 0 := mul_nonneg (by linarith [ht.1]) (by linarith [hq.2.1])
    have pB : 2 * (1 - t) * (q.2 - q.1.ofLp 2) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    linarith
  · rw [show di3ZThrust 1 = 0 by dsimp only [di3ZThrust]; norm_num]; linarith [hq.2.1]
  · rw [show di3ZThrust t = -1 by
      dsimp only [di3ZThrust]; rw [ite_eq_right (not_lt.mpr h1.le), ite_eq_right h1.ne']]
    have pA : (5 - 2 * t) * (q.2 - 1) ≥ 0 := mul_nonneg (by linarith [ht.2]) (by linarith [hq.2.1])
    have pB : 2 * (t - 1) * (q.1.ofLp 2 + q.2) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    linarith

/-- **Three-DoF planar double-integrator powered-descent witness**: on `[0, 2]` with 6D position-
velocity state in `ℝ³ × ℝ³`, thrust control `T ∈ ℝ³` constrained to `thrustAnnulus (ℝ³) 1 2`,
initial velocity `(1, 0, 1)`, and downward gravity `(0, 0, -1)`, there exists a relaxed
`liftedThrustCone`-admissible process `(x_star, (T_star, σ_star))` exhibiting interior slack
`‖T_star 1‖ < σ_star 1` at `t = 1` whose lossless recovery yields a `thrustAnnulus`-feasible
control `T_feas` achieving minimum fuel cost `2`. -/
theorem doubleInt3D_lossless_witness :
    let A : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := Matrix.fromBlocks 0 1 0 0
    let B : Matrix (Fin 3 ⊕ Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ match i with | Sum.inl _ => 0 | Sum.inr k => if k = j then 1 else 0
    let g : ℝ → EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) :=
      fun _ ↦ WithLp.toLp 2 (Sum.elim (0 : Fin 3 → ℝ) ![0, 0, -1])
    let x₀ : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) := WithLp.toLp 2 (Sum.elim (0 : Fin 3 → ℝ) ![1, 0, 1])
    let x_ref : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) := WithLp.toLp 2 (Sum.elim ![2, 0, 1] ![1, 0, -1])
    Matrix.IsControllable A B ∧
      ∃ (x_star : ℝ → EuclideanSpace ℝ (Fin 3 ⊕ Fin 3))
        (T_star : ℝ → EuclideanSpace ℝ (Fin 3)) (σ_star : ℝ → ℝ)
        (T_feas : ℝ → EuclideanSpace ℝ (Fin 3)),
        x_star 2 = x_ref ∧ ‖T_star 1‖ < σ_star 1 ∧
        IsPiecewiseAdmissibleProcess
          (fun t x q ↦ WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ q.1.ofLp) + g t)
          (fun _ _ q ↦ q.2) (liftedThrustCone (EuclideanSpace ℝ (Fin 3)) 1 2) 0 2 x₀ x_star
          (fun t ↦ (T_star t, σ_star t)) ∧
        IsPiecewiseAdmissibleProcess
          (fun t x T ↦ WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ T.ofLp) + g t)
          (fun _ _ T ↦ ‖T‖) (thrustAnnulus (EuclideanSpace ℝ (Fin 3)) 1 2) 0 2 x₀ x_star T_feas ∧
        (∫ t in (0 : ℝ)..2, ‖T_feas t‖) = 2 ∧
        ∀ (x : ℝ → EuclideanSpace ℝ (Fin 3 ⊕ Fin 3)) (T : ℝ → EuclideanSpace ℝ (Fin 3)),
          IsPiecewiseAdmissibleProcess
            (fun t z v ↦ WithLp.toLp 2 (A *ᵥ z.ofLp + B *ᵥ v.ofLp) + g t)
            (fun _ _ v ↦ ‖v‖) (thrustAnnulus (EuclideanSpace ℝ (Fin 3)) 1 2) 0 2 x₀ x T →
          x 2 = x_ref → (2 : ℝ) ≤ ∫ t in (0 : ℝ)..2, ‖T t‖ := by
  intro A B g x₀ x_ref
  have hnorm_z : ∀ t : ℝ, ‖di3TStar t‖ = |di3ZThrust t| := fun t ↦ by
    rw [PiLp.norm_eq_of_L2]; simp [di3TStar, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]
  have hx0 : di3XStar 0 = x₀ := by
    ext (i | i) <;> fin_cases i <;> simp [di3XStar, di3ZPos, di3ZVel, x₀]
  have hx2 : di3XStar 2 = x_ref := by
    ext (i | i) <;> fin_cases i <;> simp [di3XStar, di3ZPos, di3ZVel, x_ref] <;> norm_num
  have hslack : ‖di3TStar 1‖ < (1 : ℝ) := by
    rw [hnorm_z, show di3ZThrust 1 = 0 by dsimp only [di3ZThrust]; norm_num]; norm_num
  have hmem_cone : ∀ t ∈ Set.Icc (0 : ℝ) 2,
      (di3TStar t, (1 : ℝ)) ∈ liftedThrustCone (EuclideanSpace ℝ (Fin 3)) 1 2 := fun t _ ↦ by
    rw [mem_liftedThrustCone_iff, hnorm_z]; dsimp only [di3ZThrust]; split_ifs <;> norm_num
  have hA_int : IntervalIntegrable
      (fun t ↦ WithLp.toLp 2 (A *ᵥ (di3XStar t).ofLp) + g t) volume 0 2 := by
    let toLpCLM : (Fin 3 ⊕ Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 ⊕ Fin 3 → ℝ)).symm.toContinuousLinearEquiv
    let ofLpCLM : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) →L[ℝ] (Fin 3 ⊕ Fin 3 → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 ⊕ Fin 3 → ℝ)).toContinuousLinearEquiv
    exact (ContinuousOn.add (toLpCLM.continuous.comp_continuousOn
      (A.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
        (ofLpCLM.continuous.comp_continuousOn continuousOn_di3XStar)))
      continuousOn_const).intervalIntegrable_of_Icc (by norm_num)
  have hB_int : IntervalIntegrable
      (fun t ↦ WithLp.toLp 2 (B *ᵥ (di3TStar t).ofLp)) volume 0 2 := by
    have hint_sub (a b : ℝ) (hab : a ≤ b) (c : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3))
        (hc : ∀ t ∈ Set.Ioo a b, WithLp.toLp 2 (B *ᵥ (di3TStar t).ofLp) = c) :
        IntervalIntegrable (fun t ↦ WithLp.toLp 2 (B *ᵥ (di3TStar t).ofLp)) volume a b := by
      refine (intervalIntegrable_const (c := c)).congr_ae ?_
      rw [Set.uIoc_of_le hab]; refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
      have hne : ∀ᵐ t ∂volume, t ≠ b := by simp [ae_iff]
      filter_upwards [hne] with t ht hIoc; exact (hc t ⟨hIoc.1, hIoc.2.lt_of_ne ht⟩).symm
    refine (hint_sub 0 1 (by norm_num) (WithLp.toLp 2 (B *ᵥ ![0, 0, 1])) fun t ht ↦ ?_).trans
      (hint_sub 1 2 (by norm_num) (WithLp.toLp 2 (B *ᵥ ![0, 0, -1])) fun t ht ↦ ?_)
    · congr 2; ext j; fin_cases j <;> simp [di3TStar, show di3ZThrust t = 1 from ite_eq_left ht.2]
    · congr 2; ext j; fin_cases j <;> simp [di3TStar, show di3ZThrust t = -1 by
        dsimp only [di3ZThrust]; rw [ite_eq_right (not_lt.mpr ht.1.le), ite_eq_right ht.1.ne']]
  have hf_int : IntervalIntegrable
      (fun t ↦ WithLp.toLp 2 (A *ᵥ (di3XStar t).ofLp + B *ᵥ (di3TStar t).ofLp) + g t)
      volume 0 2 :=
    (hA_int.add hB_int).congr fun t _ ↦ by ext i; simp only [PiLp.add_apply, Pi.add_apply]; ring
  have hdx_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 2 \ ({1} : Finset ℝ),
      HasDerivAt di3XStar
        (WithLp.toLp 2 (A *ᵥ (di3XStar t).ofLp + B *ᵥ (di3TStar t, (1 : ℝ)).1.ofLp) + g t) t := by
    intro t ht
    obtain ⟨hd0, hd1⟩ := di3_z_hasDerivAt (by simpa using ht)
    have hAx : A *ᵥ (di3XStar t).ofLp = Sum.elim ![1, 0, di3ZVel t] (0 : Fin 3 → ℝ) := by
      dsimp only [A, di3XStar]
      rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
        zero_add, add_zero]; rfl
    have hBT : B *ᵥ (di3TStar t).ofLp = Sum.elim (0 : Fin 3 → ℝ) ![0, 0, di3ZThrust t] := by
      ext (i | i) <;> fin_cases i <;> simp [B, di3TStar, Matrix.mulVec, dotProduct]
    have hpi : ∀ i : Fin 3 ⊕ Fin 3, HasDerivAt (fun s ↦ (di3XStar s).ofLp i)
        ((WithLp.toLp 2 (A *ᵥ (di3XStar t).ofLp + B *ᵥ (di3TStar t).ofLp) + g t).ofLp i) t := by
      intro i
      change HasDerivAt (fun s ↦ (di3XStar s).ofLp i)
        ((A *ᵥ (di3XStar t).ofLp + B *ᵥ (di3TStar t).ofLp +
          Sum.elim (0 : Fin 3 → ℝ) ![0, 0, (-1 : ℝ)]) i) t
      rw [hAx, hBT]
      rcases i with i | i <;> fin_cases i <;>
        simp only [di3XStar, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, add_zero, zero_add,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · exact hasDerivAt_id t
      · exact hasDerivAt_const t (0 : ℝ)
      · exact hd0
      · exact hasDerivAt_const t (1 : ℝ)
      · exact hasDerivAt_const t (0 : ℝ)
      · rw [← sub_eq_add_neg]; exact hd1
    let toLpCLM : (Fin 3 ⊕ Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 ⊕ Fin 3 → ℝ)).symm.toContinuousLinearEquiv
    exact toLpCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hpi)
  have hadm_star : IsPiecewiseAdmissibleProcess
      (fun t x (q : EuclideanSpace ℝ (Fin 3) × ℝ) ↦
        WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ q.1.ofLp) + g t)
      (fun _ _ q ↦ q.2) (liftedThrustCone (EuclideanSpace ℝ (Fin 3)) 1 2) 0 2 x₀ di3XStar
      (fun t ↦ (di3TStar t, (1 : ℝ))) :=
    isPiecewiseAdmissibleProcess_iff.mpr
      ⟨hx0, continuousOn_di3XStar, hmem_cone, hf_int, intervalIntegrable_const, {1}, hdx_deriv⟩
  let η : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim ![0, 0, (-2 : ℝ)] ![0, 0, 2]
  have hη : η ≠ 0 := by intro h0; have h := congrFun h0 (Sum.inr 2); norm_num [η] at h
  have hmin : ∀ t ∈ Set.Ioo (0 : ℝ) 2, IsMinOn (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      inner ℝ (WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((2 - t) • Aᵀ) *ᵥ η))) q.1 + (3 : ℝ) * q.2)
      (liftedThrustCone (EuclideanSpace ℝ (Fin 3)) 1 2) (di3TStar t, (1 : ℝ)) := by
    intro t ht
    have hsw : Bᵀ *ᵥ (NormedSpace.exp ((2 - t) • Aᵀ) *ᵥ η) = ![0, 0, 2 * (t - 1)] :=
      di3_switching_eq t
    have hw : (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        inner ℝ (WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((2 - t) • Aᵀ) *ᵥ η))) q.1 +
          (3 : ℝ) * q.2) = fun q ↦ 2 * (t - 1) * q.1.ofLp 2 + 3 * q.2 := by
      ext q; rw [hsw]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      ring
    rw [hw]; exact di3_hmin ht
  obtain ⟨T_feas, hadm_feas, hint_eq, hopt⟩ :=
    thrust3D_losslessConvexification_pontryagin_optimal (A := A) (B := B)
      isControllable_doubleInt3 g (fun _ ↦ (0 : ℝ)) (by norm_num) hadm_star hx2
      (by norm_num) hη hmin
  have hfuel2 : (∫ t in (0 : ℝ)..2, ‖T_feas t‖) = 2 := by
    rw [hint_eq, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  exact ⟨isControllable_doubleInt3, di3XStar, di3TStar, fun _ ↦ 1, T_feas, hx2, hslack,
    hadm_star, hadm_feas, hfuel2, fun x T hadm hx ↦ by linarith [(hopt x T hadm hx).1]⟩

end DoubleIntegrator3DWitness

section QuaternionConvexification

private lemma euclidean4_norm_eq_one_iff_dotProduct (q : EuclideanSpace ℝ (Fin 4)) :
    ‖q‖ = 1 ↔ q.ofLp ⬝ᵥ q.ofLp = 1 := by
  have hsq : ‖q‖ ^ 2 = q.ofLp ⬝ᵥ q.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  exact ⟨fun h ↦ by rw [← hsq, h, one_pow],
    fun h ↦ (sq_eq_sq₀ (norm_nonneg q) zero_le_one).mp (by rw [hsq, h, one_pow])⟩

/-- Pointwise unit-quaternion keep-out convexification: for any `M : Matrix (Fin 4) (Fin 4) ℝ`,
shift `μ : ℝ`, and unit quaternion `q : EuclideanSpace ℝ (Fin 4)` with `‖q‖ = 1`, the quadratic
keep-out constraint `qᵀ M q ≤ 0` is equivalent to `qᵀ (M + μ I) q ≤ μ`. -/
theorem quaternion_keepOut_convexification_iff (M : Matrix (Fin 4) (Fin 4) ℝ) (μ : ℝ)
    {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ = 1) :
    q.ofLp ⬝ᵥ (M *ᵥ q.ofLp) ≤ 0 ↔
      q.ofLp ⬝ᵥ ((M + μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ q.ofLp) ≤ μ :=
  dotProduct_mulVec_add_smul_one_le_iff M μ ((euclidean4_norm_eq_one_iff_dotProduct q).mp hq)

/-- Trajectory-level unit-quaternion keep-out convexification: for any symmetric
`M : Matrix (Fin 4) (Fin 4) ℝ`, there exists `μ ≥ 0` making `M + μ I` positive semidefinite and
the shifted sublevel set `{v | vᵀ (M + μ I) v ≤ μ}` convex, and for every unit-quaternion curve
`q : ℝ → EuclideanSpace ℝ (Fin 4)` (`∀ t ∈ [0, t_f], ‖q t‖ = 1`), `q(t)ᵀ M q(t) ≤ 0` on
`[0, t_f]` is equivalent to `q(t)ᵀ (M + μ I) q(t) ≤ μ` on `[0, t_f]`. -/
theorem quaternion_keepOut_trajectory_convexification {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M.IsSymm) :
    ∃ μ : ℝ, 0 ≤ μ ∧ (M + μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)).PosSemidef ∧
      Convex ℝ {v : Fin 4 → ℝ | v ⬝ᵥ ((M + μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ v) ≤ μ} ∧
      ∀ (t_f : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 4)), (∀ t ∈ Set.Icc 0 t_f, ‖q t‖ = 1) →
        ((∀ t ∈ Set.Icc 0 t_f, (q t).ofLp ⬝ᵥ (M *ᵥ (q t).ofLp) ≤ 0) ↔
          ∀ t ∈ Set.Icc 0 t_f,
            (q t).ofLp ⬝ᵥ ((M + μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ (q t).ofLp) ≤ μ) := by
  obtain ⟨μ, hμ0, hpsd⟩ := exists_nonneg_posSemidef_add_smul_one hM
  exact ⟨μ, hμ0, hpsd, convex_setOf_dotProduct_mulVec_le hpsd μ,
    fun _ _ hq ↦ forall₂_congr fun t ht ↦ quaternion_keepOut_convexification_iff M μ (hq t ht)⟩

/-- Sharp spectral criterion for quaternion keep-out positive semidefiniteness: `M + μ I ⪰ 0` if
and only if `-μ ≤ hM.eigenvalues i` for all `i : Fin 4`. -/
theorem quaternion_keepOut_spectral_shift_iff {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M.IsHermitian) (μ : ℝ) :
    (M + μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)).PosSemidef ↔ ∀ i : Fin 4, -μ ≤ hM.eigenvalues i :=
  posSemidef_add_smul_one_iff hM μ

/-- Concrete `Fin 4` quaternion boresight keep-out matrix witness: for
`M = diagonal ![1, -1, -1, 1]` (encoding `e₃ · R(q) e₃ = q₀² - q₁² - q₂² + q₃² ≤ 0`), `M` is
symmetric and non-PSD, both the raw and unit-sphere sublevel sets are nonconvex, whereas `μ = 1`
gives `(M + 1 • 1).PosSemidef`, convex shifted sublevel set, exact unit-quaternion equivalence, and
both feasible (`q_in`) and infeasible (`q_out`) unit quaternions. -/
theorem quaternion_keepOut_witness_fin4 :
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, 1]
    let q_in : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / √2, 1 / √2, 0, 0]
    let q_out : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]
    M.IsSymm ∧ ¬ M.PosSemidef ∧
      ¬ Convex ℝ {q : Fin 4 → ℝ | q ⬝ᵥ (M *ᵥ q) ≤ 0} ∧
      ¬ Convex ℝ {q : Fin 4 → ℝ | q ⬝ᵥ q = 1 ∧ q ⬝ᵥ (M *ᵥ q) ≤ 0} ∧
      (M + (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).PosSemidef ∧
      Convex ℝ {q : Fin 4 → ℝ |
        q ⬝ᵥ ((M + (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ q) ≤ 1} ∧
      (‖q_in‖ = 1 ∧ q_in.ofLp ⬝ᵥ (M *ᵥ q_in.ofLp) ≤ 0) ∧
      (‖q_out‖ = 1 ∧ ¬ q_out.ofLp ⬝ᵥ (M *ᵥ q_out.ofLp) ≤ 0) ∧
      ∀ q : EuclideanSpace ℝ (Fin 4), ‖q‖ = 1 →
        (q.ofLp ⬝ᵥ (M *ᵥ q.ofLp) ≤ 0 ↔
          q.ofLp ⬝ᵥ ((M + (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ q.ofLp) ≤ 1) := by
  intro M q_in q_out
  have hMsymm : M.IsSymm := Matrix.isSymm_diagonal _
  have hnotpsd : ¬ M.PosSemidef := fun hpsd ↦ by
    have hdiag := (Matrix.posSemidef_diagonal_iff).mp hpsd 1; norm_num at hdiag
  have hinv2 : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two]; norm_num
  let v₁ : Fin 4 → ℝ := ![1 / √2, 1 / √2, 0, 0]
  let v₂ : Fin 4 → ℝ := ![1 / √2, -(1 / √2), 0, 0]
  have hv₁_norm : v₁ ⬝ᵥ v₁ = 1 := by simp [v₁, dotProduct, Fin.sum_univ_four, hinv2]; norm_num
  have hv₂_norm : v₂ ⬝ᵥ v₂ = 1 := by simp [v₂, dotProduct, Fin.sum_univ_four, hinv2]; norm_num
  have hv₁_le : v₁ ⬝ᵥ (M *ᵥ v₁) ≤ 0 := by
    simp [M, v₁, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four]
  have hv₂_le : v₂ ⬝ᵥ (M *ᵥ v₂) ≤ 0 := by
    simp [M, v₂, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four]
  have hmid_gt : 0 < ((1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) ⬝ᵥ
      (M *ᵥ ((1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂)) := by
    have hmid : (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂ = ![1 / √2, 0, 0, 0] := by
      ext i; fin_cases i; · simp [v₁, v₂]; ring
      all_goals simp [v₁, v₂]
    rw [hmid]; simp [M, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four, hinv2]
  have hnc1 : ¬ Convex ℝ {q : Fin 4 → ℝ | q ⬝ᵥ (M *ᵥ q) ≤ 0} := fun hconv ↦ by
    have hmem := hconv (a := 1 / 2) (b := 1 / 2) hv₁_le hv₂_le (by norm_num) (by norm_num)
      (by norm_num)
    simp only [Set.mem_ofPred_eq] at hmem; linarith
  have hnc2 : ¬ Convex ℝ {q : Fin 4 → ℝ | q ⬝ᵥ q = 1 ∧ q ⬝ᵥ (M *ᵥ q) ≤ 0} := fun hconv ↦ by
    have hmem := hconv (a := 1 / 2) (b := 1 / 2) ⟨hv₁_norm, hv₁_le⟩ ⟨hv₂_norm, hv₂_le⟩
      (by norm_num) (by norm_num) (by norm_num)
    simp only [Set.mem_ofPred_eq] at hmem; linarith [hmem.2]
  have hpsd1 : (M + (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).PosSemidef := by
    have heq : M + (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) = Matrix.diagonal ![2, 0, 0, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M] <;> norm_num
    rw [heq, Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hqin_norm : ‖q_in‖ = 1 := (euclidean4_norm_eq_one_iff_dotProduct q_in).mpr hv₁_norm
  have hqout_norm : ‖q_out‖ = 1 := (euclidean4_norm_eq_one_iff_dotProduct q_out).mpr
    (by simp [q_out, dotProduct, Fin.sum_univ_four])
  have hqout_not : ¬ q_out.ofLp ⬝ᵥ (M *ᵥ q_out.ofLp) ≤ 0 := by
    simp [q_out, M, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four]
  exact ⟨hMsymm, hnotpsd, hnc1, hnc2, hpsd1, convex_setOf_dotProduct_mulVec_le hpsd1 1,
    ⟨hqin_norm, hv₁_le⟩, ⟨hqout_norm, hqout_not⟩,
    fun q hq ↦ quaternion_keepOut_convexification_iff M 1 hq⟩

end QuaternionConvexification

end Dynamics

/-! ## Section 2.5: Mixed-Integer Programming and If-Then Switching -/

namespace Optimization
open _root_.Optimization

section MixedIntegerSwitching

variable {Z ι γ : Type*}

/-- Pointwise and global identification of `∀ z, (∀ i, q z i < 0) → ∀ j, c z j = 0` with
`Optimization.IsAndAndSTC`. -/
theorem ifthen_iff_forall_isAndAndSTC (q : Z → ι → ℝ) (c : Z → γ → ℝ) :
    (∀ z : Z, (∀ i : ι, q z i < 0) → ∀ j : γ, c z j = 0) ↔
      ∀ z : Z, IsAndAndSTC (q z) (c z) :=
  forall_congr' fun z ↦ (isAndAndSTC_iff (q z) (c z)).symm

/-- Unconditional soundness of the Big-$M$ mixed-integer formulation: any feasible binary switching
vector `ζ` satisfying `Optimization.IsMipTriggered M (q z) (c z) ζ` enforces
`Optimization.IsAndAndSTC (q z) (c z)` regardless of `M` or box bounds. -/
theorem mip_ifthen_sound [Fintype ι] {M : ℝ} {q : Z → ι → ℝ} {c : Z → γ → ℝ}
    (h : ∀ z : Z, ∃ ζ : ι → ℝ, IsMipTriggered M (q z) (c z) ζ) :
    ∀ z : Z, IsAndAndSTC (q z) (c z) := fun z ↦
  let ⟨_, hζ⟩ := h z; hζ.isAndAndSTC

/-- Exact Big-$M$ mixed-integer equivalence under box bounds `∀ z i, |q z i| ≤ M` and
`∀ z j, |c z j| ≤ M`, both pointwise and globally over `z : Z`. -/
theorem mip_ifthen_equiv_of_boxBounds [Fintype ι] {M : ℝ} (q : Z → ι → ℝ) (c : Z → γ → ℝ)
    (hq : ∀ z i, |q z i| ≤ M) (hc : ∀ z j, |c z j| ≤ M) :
    (∀ z, IsAndAndSTC (q z) (c z) ↔ ∃ ζ : ι → ℝ, IsMipTriggered M (q z) (c z) ζ) ∧
      ((∀ z, IsAndAndSTC (q z) (c z)) ↔ ∀ z, ∃ ζ : ι → ℝ, IsMipTriggered M (q z) (c z) ζ) :=
  have hpt : ∀ z, IsAndAndSTC (q z) (c z) ↔ ∃ ζ : ι → ℝ, IsMipTriggered M (q z) (c z) ζ :=
    fun z ↦ isAndAndSTC_iff_exists_isMipTriggered (hq z) (hc z)
  ⟨hpt, forall_congr' hpt⟩

/-- Boundary ambiguity at `q = 0` and `Fin 2` sharpness witnesses for Big-$M$ switching:
both `ζ = 0` and `ζ = 1` are feasible at `(q, c) = (0, 0)`; when `q = 0, c = ![1, 0]` (`M = 1`),
`ζ = 0` is feasible while `ζ = 1` is infeasible; `M = 2` solves `(![-1, 1], ![0, 2])`; and `M = 1`
violating either box bound renders `IsMipTriggered` infeasible despite `IsAndAndSTC` holding. -/
theorem mip_boundary_ambiguity_and_fin2_witness :
    (∀ M : ℝ, 0 ≤ M →
      IsMipTriggered M (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) (fun _ ↦ 0) ∧
      IsMipTriggered M (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) (fun _ ↦ 1)) ∧
    (IsMipTriggered (1 : ℝ) (0 : Fin 2 → ℝ) ![1, 0] ![0, 0] ∧
      ¬ IsMipTriggered (1 : ℝ) (0 : Fin 2 → ℝ) ![1, 0] ![1, 1]) ∧
    IsMipTriggered (2 : ℝ) ![-1, 1] ![0, 2] ![1, 0] ∧
    (IsAndAndSTC ![-2, 1] ![0, 1] ∧
      ¬ ∃ ζ : Fin 2 → ℝ, IsMipTriggered (1 : ℝ) ![-2, 1] ![0, 1] ζ) ∧
    (IsAndAndSTC ![-1, 1] ![0, 2] ∧
      ¬ ∃ ζ : Fin 2 → ℝ, IsMipTriggered (1 : ℝ) ![-1, 1] ![0, 2] ζ) := by
  refine ⟨fun M hM ↦ ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [isMipTriggered_iff]
    exact ⟨fun _ ↦ isBinary_zero, fun _ ↦ ⟨by norm_num, by simpa using hM⟩,
      fun _ ↦ ⟨by simpa using neg_nonpos.mpr hM, by simpa using hM⟩⟩
  · rw [isMipTriggered_iff]
    exact ⟨fun _ ↦ isBinary_one, fun _ ↦ ⟨by simpa using neg_nonpos.mpr hM, by norm_num⟩,
      fun _ ↦ by simp⟩
  · rw [isMipTriggered_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> norm_num, fun j ↦ ?_⟩
    fin_cases j <;> simp [Fin.prod_univ_two]
  · intro h
    obtain ⟨_, _, hc⟩ := (isMipTriggered_iff 1 (0 : Fin 2 → ℝ) ![1, 0] ![1, 1]).mp h
    have hc0 := hc 0; simp [Fin.prod_univ_two] at hc0; norm_num at hc0
  · rw [isMipTriggered_iff]
    exact ⟨fun i ↦ by fin_cases i <;> [exact isBinary_one; exact isBinary_zero],
      fun i ↦ by fin_cases i <;> norm_num, fun j ↦ by fin_cases j <;> simp [Fin.prod_univ_two]⟩
  · intro h; exfalso; have := h 1; norm_num at this
  · rintro ⟨ζ, h⟩; obtain ⟨hbin, hq, _⟩ := (isMipTriggered_iff 1 ![-2, 1] ![0, 1] ζ).mp h
    have hq0 := hq 0; rcases hbin 0 with h0 | h1 <;> [rw [h0] at hq0; rw [h1] at hq0] <;>
      norm_num at hq0
  · intro h; exfalso; have := h 1; norm_num at this
  · rintro ⟨ζ, h⟩; obtain ⟨hbin, hq, hc⟩ := (isMipTriggered_iff 1 ![-1, 1] ![0, 2] ζ).mp h
    have hq0 := hq 0; have hq1 := hq 1; have hc1 := hc 1; rw [Fin.prod_univ_two] at hc1
    rcases hbin 0 with h0 | h1 <;> rcases hbin 1 with k0 | k1
    · rw [h0] at hq0; norm_num at hq0
    · rw [h0] at hq0; norm_num at hq0
    · rw [h1, k0] at hc1; norm_num at hc1
    · rw [k1] at hq1; norm_num at hq1

end MixedIntegerSwitching

/-! ## Section 2.5.1: State-Triggered Constraints and Logic Alternatives -/

section StateTriggeredFormulations

variable {Z : Type*}

/-- Pointwise scalar STC equivalence: `(q z < 0 → c z = 0)`, `IsTriggeredImplies (q z) (c z)`,
`IsSlackSTC (q z) (c z)`, and `IsMinSTC (q z) (c z)` are pairwise equivalent. -/
theorem scalar_stc_equivalences (q c : Z → ℝ) (z : Z) :
    ((q z < 0 → c z = 0) ↔ IsTriggeredImplies (q z) (c z)) ∧
      (IsTriggeredImplies (q z) (c z) ↔ IsSlackSTC (q z) (c z)) ∧
      (IsTriggeredImplies (q z) (c z) ↔ IsMinSTC (q z) (c z)) :=
  ⟨(isTriggeredImplies_iff (q z) (c z)).symm, isTriggeredImplies_iff_isSlackSTC (q z) (c z),
    isTriggeredImplies_iff_isMinSTC (q z) (c z)⟩

/-- Global `∀ z` equivalence between `∀ z, q z < 0 → c z = 0` and the slack and slack-free
minimum STC formulations. -/
theorem scalar_stc_forall_equivalences (q c : Z → ℝ) :
    ((∀ z : Z, q z < 0 → c z = 0) ↔ ∀ z : Z, IsSlackSTC (q z) (c z)) ∧
      ((∀ z : Z, q z < 0 → c z = 0) ↔ ∀ z : Z, IsMinSTC (q z) (c z)) :=
  ⟨forall_congr' fun z ↦
      (isTriggeredImplies_iff (q z) (c z)).symm.trans (isTriggeredImplies_iff_isSlackSTC _ _),
    forall_congr' fun z ↦
      (isTriggeredImplies_iff (q z) (c z)).symm.trans (isTriggeredImplies_iff_isMinSTC _ _)⟩

/-- Non-uniqueness of the slack variable `σ` in `IsSlackSTC`: whenever `0 ≤ q` and `c = 0`, every
`σ ≥ 0` satisfies the slack constraints (witnessed at `(q, c) = (1, 0)` by `σ = 0` and `σ = 2`). -/
theorem slackSTC_nonunique_witness :
    (∀ q σ : ℝ, 0 ≤ q → 0 ≤ σ → 0 ≤ q + σ ∧ σ * 0 = 0) ∧
      ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 + 0 ∧ (0 : ℝ) * 0 = 0) ∧
      ((0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 1 + 2 ∧ (2 : ℝ) * 0 = 0) :=
  ⟨fun _ _ hq hσ ↦ ⟨add_nonneg hq hσ, mul_zero _⟩, by norm_num, by norm_num⟩

/-- Strict inclusion over bidirectional complementarity: `BidirectionalLCP (q z) (c z)` implies
`IsTriggeredImplies (q z) (c z)`, while the converse fails even on `Z = ℝ` (`q z = z, c z = 0`). -/
theorem bidirectionalLCP_strict_inclusion :
    (∀ (q c : Z → ℝ), (∀ z, BidirectionalLCP (q z) (c z)) → ∀ z, IsTriggeredImplies (q z) (c z)) ∧
      (∃ q c : ℝ, IsTriggeredImplies q c ∧ ¬ BidirectionalLCP q c) ∧
      ((∀ z : ℝ, IsTriggeredImplies z 0) ∧ ¬ ∀ z : ℝ, BidirectionalLCP z 0) := by
  refine ⟨fun _ _ h z ↦ bidirectionalLCP_imp_isTriggeredImplies (h z),
    exists_isTriggeredImplies_not_bidirectionalLCP, fun z ↦ ?_, fun h ↦ ?_⟩
  · rw [isTriggeredImplies_iff]; intro _; rfl
  · have h1 : (1 : ℝ) < 0 := ((bidirectionalLCP_iff 1 0).mp (h 1)).mpr rfl; norm_num at h1

end StateTriggeredFormulations

section CompoundStateTriggered

variable {ι γ : Type*}

/-- Exact continuous product/sum characterizations of all four compound Boolean state-triggered
constraints `IsAndAndSTC`, `IsOrAndSTC`, `IsAndOrSTC`, and `IsOrOrSTC`. -/
theorem compound_stc_continuous_equivalences [Fintype ι] [Fintype γ]
    (q : ι → ℝ) (c : γ → ℝ) :
    (IsAndAndSTC q c ↔ ∀ j, (∏ i : ι, -min 0 (q i)) * c j = 0) ∧
      (IsOrAndSTC q c ↔ ∀ j, (∑ i : ι, -min 0 (q i)) * c j = 0) ∧
      (IsAndOrSTC q c ↔ (∏ i : ι, -min 0 (q i)) * (∏ j : γ, c j) = 0) ∧
      (IsOrOrSTC q c ↔ (∑ i : ι, -min 0 (q i)) * (∏ j : γ, c j) = 0) :=
  ⟨isAndAndSTC_iff_prod_min_mul q c, isOrAndSTC_iff_sum_min_mul q c,
    isAndOrSTC_iff_prod_min_mul_prod q c, isOrOrSTC_iff_sum_min_mul_prod q c⟩

/-- Extremal `min`/`sup'`/`inf'` continuous characterizations of the four compound Boolean STCs on
nonempty finite index sets. -/
theorem compound_stc_extremal_equivalences [Fintype ι] [Nonempty ι] [Fintype γ] [Nonempty γ]
    (q : ι → ℝ) (c : γ → ℝ) :
    (IsAndAndSTC q c ↔ ∀ j, -min 0 (Finset.univ.sup' Finset.univ_nonempty q) * c j = 0) ∧
      (IsOrAndSTC q c ↔ ∀ j, -min 0 (Finset.univ.inf' Finset.univ_nonempty q) * c j = 0) ∧
      (IsAndOrSTC q c ↔ -min 0 (Finset.univ.sup' Finset.univ_nonempty q) *
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |c j|) = 0) ∧
      (IsOrOrSTC q c ↔ -min 0 (Finset.univ.inf' Finset.univ_nonempty q) *
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |c j|) = 0) :=
  ⟨isAndAndSTC_iff_min_sup'_mul q c, isOrAndSTC_iff_min_inf'_mul q c,
    isAndOrSTC_iff_min_sup'_mul_inf'_abs q c, isOrOrSTC_iff_min_inf'_mul_inf'_abs q c⟩

/-- Implication diamond among the four compound Boolean STC classes:
`IsOrAndSTC` implies `IsAndAndSTC` and `IsOrOrSTC`, and both `IsAndAndSTC` and `IsOrOrSTC` imply
`IsAndOrSTC` (under nonemptiness of the universally quantified index type). -/
theorem compound_stc_implication_diamond (q : ι → ℝ) (c : γ → ℝ) :
    ([Nonempty ι] → IsOrAndSTC q c → IsAndAndSTC q c) ∧
      ([Nonempty γ] → IsOrAndSTC q c → IsOrOrSTC q c) ∧
      ([Nonempty γ] → IsAndAndSTC q c → IsAndOrSTC q c) ∧
      ([Nonempty ι] → IsOrOrSTC q c → IsAndOrSTC q c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hι h hq j; obtain ⟨i₀⟩ := hι; exact ((isOrAndSTC_iff q c).mp h) ⟨i₀, hq i₀⟩ j
  · intro hγ h hex; obtain ⟨j₀⟩ := hγ; exact ⟨j₀, ((isOrAndSTC_iff q c).mp h) hex j₀⟩
  · intro hγ h hq; obtain ⟨j₀⟩ := hγ; exact ⟨j₀, ((isAndAndSTC_iff q c).mp h) hq j₀⟩
  · intro hι h hq; obtain ⟨i₀⟩ := hι; exact ((isOrOrSTC_iff q c).mp h) ⟨i₀, hq i₀⟩

/-- Complete mutual separation of `IsAndAndSTC`, `IsOrAndSTC`, `IsAndOrSTC`, and `IsOrOrSTC` on
`Fin 2`: every implication not present in the diamond fails on explicit `(q, c)` pairs. -/
theorem compound_stc_mutual_separation :
    (IsAndAndSTC ![-1, 1] ![0, 1] ∧ IsAndOrSTC ![-1, 1] ![0, 1] ∧
        IsOrOrSTC ![-1, 1] ![0, 1] ∧ ¬ IsOrAndSTC ![-1, 1] ![0, 1]) ∧
      (IsAndOrSTC ![-1, -1] ![0, 1] ∧ IsOrOrSTC ![-1, -1] ![0, 1] ∧
        ¬ IsAndAndSTC ![-1, -1] ![0, 1] ∧ ¬ IsOrAndSTC ![-1, -1] ![0, 1]) ∧
      (IsAndAndSTC ![-1, 1] ![1, 1] ∧ IsAndOrSTC ![-1, 1] ![1, 1] ∧
        ¬ IsOrOrSTC ![-1, 1] ![1, 1] ∧ ¬ IsOrAndSTC ![-1, 1] ![1, 1]) := by
  obtain ⟨h1, h2, h3a, h3b, h3c⟩ := compound_stc_separation_witnesses
  refine ⟨h1, h2, h3a, h3b, h3c, fun h ↦ ?_⟩
  have hc := ((isOrAndSTC_iff ![-1, 1] ![1, 1]).mp h) ⟨0, by norm_num⟩ 0
  norm_num at hc

end CompoundStateTriggered

section AlternativeLogicFrameworks

/-- Homogeneous quadratic $\mathcal{S}$-procedure sufficiency in the `≥ 0` sign convention:
if `τ i ≥ 0` (`i ∈ s`) and `(-M₀) - ∑ i ∈ s, τ i • (-M i) ≤ 0`, then `x ⬝ᵥ M i *ᵥ x ≥ 0` for
all `i ∈ s` implies `x ⬝ᵥ M₀ *ᵥ x ≥ 0`. -/
theorem sProcedure_homog_nonneg_of_lmi {n ι : Type*} [Fintype n] {M₀ : Matrix n n ℝ}
    {s : Finset ι} {M : ι → Matrix n n ℝ} {τ : ι → ℝ} (hτ : ∀ i ∈ s, 0 ≤ τ i)
    (hLMI : (-M₀) - ∑ i ∈ s, τ i • (-M i) ≤ 0) {x : n → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x ⬝ᵥ M i *ᵥ x) :
    0 ≤ x ⬝ᵥ M₀ *ᵥ x := by
  have hx' : ∀ i ∈ s, x ⬝ᵥ (-M i) *ᵥ x ≤ 0 := fun i hi ↦ by
    rw [Matrix.neg_mulVec, dotProduct_neg, neg_nonpos]; exact hx i hi
  have h0 := Matrix.dotProduct_mulVec_nonpos_of_sProcedure hτ hLMI hx'
  rwa [Matrix.neg_mulVec, dotProduct_neg, neg_nonpos] at h0

/-- Inhomogeneous multi-constraint quadratic $\mathcal{S}$-procedure sufficiency: if `τ i ≥ 0`
(`i ∈ s`) and
`homogQuadMatrix (-Q₀) (-b₀) (-c₀) - ∑ i ∈ s, τ i • homogQuadMatrix (-Q i) (-b i) (-c i) ≤ 0`,
then `0 ≤ inhomogQuad (Q i) (b i) (c i) z` for all `i ∈ s` implies
`0 ≤ inhomogQuad Q₀ b₀ c₀ z`. -/
theorem sProcedure_inhomog_nonneg_of_lmi {n ι : Type*} [Fintype n]
    {Q₀ : Matrix n n ℝ} {b₀ : n → ℝ} {c₀ : ℝ} {s : Finset ι}
    {Q : ι → Matrix n n ℝ} {b : ι → n → ℝ} {c : ι → ℝ} {τ : ι → ℝ}
    (hτ : ∀ i ∈ s, 0 ≤ τ i)
    (hLMI : Matrix.homogQuadMatrix (-Q₀) (-b₀) (-c₀) -
      ∑ i ∈ s, τ i • Matrix.homogQuadMatrix (-Q i) (-b i) (-c i) ≤ 0)
    {z : n → ℝ} (hz : ∀ i ∈ s, 0 ≤ Matrix.inhomogQuad (Q i) (b i) (c i) z) :
    0 ≤ Matrix.inhomogQuad Q₀ b₀ c₀ z := by
  let zHom : n ⊕ Unit → ℝ := z ⊕ᵥ fun _ : Unit ↦ 1
  have hz' : ∀ i ∈ s, zHom ⬝ᵥ Matrix.homogQuadMatrix (-Q i) (-b i) (-c i) *ᵥ zHom ≤ 0 :=
    fun i hi ↦ by
      rw [Matrix.sumElim_one_dotProduct_homogQuadMatrix_mulVec, Matrix.inhomogQuad_neg, neg_nonpos]
      exact hz i hi
  have h0 := Matrix.dotProduct_mulVec_nonpos_of_sProcedure hτ hLMI hz'
  rwa [Matrix.sumElim_one_dotProduct_homogQuadMatrix_mulVec, Matrix.inhomogQuad_neg,
    neg_nonpos] at h0

/-- Exact single-constraint inhomogeneous Yakubovich $\mathcal{S}$-lemma in the `≥ 0` sign
convention: under Slater strict feasibility `∃ z₀, 0 < inhomogQuad Q₁ b₁ c₁ z₀` for symmetric
`Q₀, Q₁`, `∀ z, 0 ≤ inhomogQuad Q₁ b₁ c₁ z → 0 ≤ inhomogQuad Q₀ b₀ c₀ z` holds iff
there exists `lam ≥ 0` with `lam * inhomogQuad Q₁ b₁ c₁ z ≤ inhomogQuad Q₀ b₀ c₀ z` for all `z`.
-/
theorem sLemma_inhomog_nonneg_iff {n : Type*} [Fintype n] {Q₀ Q₁ : Matrix n n ℝ}
    (hQ₀ : Q₀.IsSymm) (hQ₁ : Q₁.IsSymm) {b₀ b₁ : n → ℝ} {c₀ c₁ : ℝ}
    (hSlater : ∃ z₀ : n → ℝ, 0 < Matrix.inhomogQuad Q₁ b₁ c₁ z₀) :
    (∀ z : n → ℝ, 0 ≤ Matrix.inhomogQuad Q₁ b₁ c₁ z → 0 ≤ Matrix.inhomogQuad Q₀ b₀ c₀ z) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧
        ∀ z : n → ℝ, lam * Matrix.inhomogQuad Q₁ b₁ c₁ z ≤ Matrix.inhomogQuad Q₀ b₀ c₀ z := by
  obtain ⟨z₀, hz₀⟩ := hSlater
  have hSlater' : ∃ z₀ : n → ℝ, Matrix.inhomogQuad (-Q₁) (-b₁) (-c₁) z₀ < 0 :=
    ⟨z₀, by rw [Matrix.inhomogQuad_neg]; linarith⟩
  have hneg := Matrix.sLemma_inhomog_iff (a := -b₀) (b := -b₁) (α := -c₀) (β := -c₁)
    hQ₀.neg hQ₁.neg hSlater'
  simp only [Matrix.inhomogQuad_neg, neg_nonpos, mul_neg, neg_le_neg_iff] at hneg
  exact hneg

/-- Concrete `Fin 2` witness exercising `sLemma_inhomog_nonneg_iff` on the unit disk
`1 - (z₀² + z₁²) ≥ 0 → 1 - z₀ ≥ 0`. -/
theorem sProcedure_sLemma_fin2_witness :
    let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := -1
    let b₀ : Fin 2 → ℝ := ![-(1 / 2 : ℝ), 0]
    let b₁ : Fin 2 → ℝ := 0
    let c₀ : ℝ := 1
    let c₁ : ℝ := 1
    Q₀.IsSymm ∧ Q₁.IsSymm ∧
      (∃ z₀ : Fin 2 → ℝ, 0 < Matrix.inhomogQuad Q₁ b₁ c₁ z₀) ∧
      (∀ z : Fin 2 → ℝ, 0 ≤ Matrix.inhomogQuad Q₁ b₁ c₁ z →
        0 ≤ Matrix.inhomogQuad Q₀ b₀ c₀ z) ∧
      (∃ lam : ℝ, 0 ≤ lam ∧
        ∀ z : Fin 2 → ℝ, lam * Matrix.inhomogQuad Q₁ b₁ c₁ z ≤ Matrix.inhomogQuad Q₀ b₀ c₀ z) ∧
      (∀ z : Fin 2 → ℝ, (1 / 2 : ℝ) * Matrix.inhomogQuad Q₁ b₁ c₁ z ≤
        Matrix.inhomogQuad Q₀ b₀ c₀ z) := by
  intro Q₀ Q₁ b₀ b₁ c₀ c₁
  have hQ₀ : Q₀.IsSymm := Matrix.isSymm_zero
  have hQ₁ : Q₁.IsSymm := Matrix.isSymm_one.neg
  have hSlater : ∃ z₀ : Fin 2 → ℝ, 0 < Matrix.inhomogQuad Q₁ b₁ c₁ z₀ :=
    ⟨0, by simp [Matrix.inhomogQuad_apply, c₁]⟩
  have hcert : ∀ z : Fin 2 → ℝ,
      (1 / 2 : ℝ) * Matrix.inhomogQuad Q₁ b₁ c₁ z ≤ Matrix.inhomogQuad Q₀ b₀ c₀ z := fun z ↦ by
    dsimp only [Q₀, Q₁, b₀, b₁, c₀, c₁]
    simp only [Matrix.inhomogQuad_apply, Matrix.zero_mulVec, Matrix.neg_mulVec,
      Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply, Pi.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (z 0 - 1), sq_nonneg (z 1)]
  have himp : ∀ z : Fin 2 → ℝ,
      0 ≤ Matrix.inhomogQuad Q₁ b₁ c₁ z → 0 ≤ Matrix.inhomogQuad Q₀ b₀ c₀ z :=
    fun z hz ↦ le_trans (mul_nonneg (by norm_num) hz) (hcert z)
  exact ⟨hQ₀, hQ₁, hSlater, himp, (sLemma_inhomog_nonneg_iff hQ₀ hQ₁ hSlater).mp himp, hcert⟩

/-- **Sum-of-squares (SOS) polynomial nonnegativity sufficiency**: if `p : MvPolynomial σ ℝ` admits
`p = ∑ i, s₀ i ^ 2 + qEq * pEq + ∑ j, sIneq j ^ 2 * pIneq`, then `p(z) ≥ 0` for every `z : σ → ℝ`
satisfying `pEq(z) = 0` and `pIneq(z) ≥ 0`. -/
theorem sos_nonneg_of_certificate {σ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {p pEq pIneq : MvPolynomial σ ℝ} {s₀ : ι₁ → MvPolynomial σ ℝ}
    {qEq : MvPolynomial σ ℝ} {sIneq : ι₂ → MvPolynomial σ ℝ}
    (hcert : p = (∑ i : ι₁, s₀ i ^ 2) + qEq * pEq + ∑ j : ι₂, sIneq j ^ 2 * pIneq)
    {z : σ → ℝ} (hzEq : MvPolynomial.eval z pEq = 0)
    (hzIneq : 0 ≤ MvPolynomial.eval z pIneq) :
    0 ≤ MvPolynomial.eval z p := by
  have heval : MvPolynomial.eval z p =
      (∑ i : ι₁, (MvPolynomial.eval z (s₀ i)) ^ 2) +
        MvPolynomial.eval z qEq * MvPolynomial.eval z pEq +
        ∑ j : ι₂, (MvPolynomial.eval z (sIneq j)) ^ 2 * MvPolynomial.eval z pIneq := by
    rw [hcert]; simp only [map_add, map_sum, map_pow, map_mul]
  rw [heval, hzEq, mul_zero, add_zero]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) hzIneq)

/-- Concrete `Fin 2` witness for SOS nonnegativity sufficiency: `p(z) = z₀ - z₀³` is negative at
`(2, 0)`, yet satisfies `p(z) ≥ 0` on `{1 - z₀² - z₁² = 0, z₀ ≥ 0}` via the certificate
`p = 0² + z₀ * (1 - z₀² - z₁²) + z₁² * z₀`. -/
theorem sos_fin2_witness :
    let p : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 - MvPolynomial.X 0 ^ 3
    let pEq : MvPolynomial (Fin 2) ℝ := 1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2
    let pIneq : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    (∀ z : Fin 2 → ℝ, MvPolynomial.eval z pEq = 0 → 0 ≤ MvPolynomial.eval z pIneq →
      0 ≤ MvPolynomial.eval z p) ∧
      MvPolynomial.eval ![2, 0] p < 0 := by
  intro p pEq pIneq
  have hcert : p = (∑ _i : Fin 1, (0 : MvPolynomial (Fin 2) ℝ) ^ 2) +
      MvPolynomial.X 0 * pEq + ∑ _j : Fin 1, MvPolynomial.X 1 ^ 2 * pIneq := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, p, pEq, pIneq]
    ring
  refine ⟨fun z hzEq hzIneq ↦ sos_nonneg_of_certificate hcert hzEq hzIneq, ?_⟩
  simp [p]; norm_num

end AlternativeLogicFrameworks

/-! ## Section 2.5.2: Homotopy Methods (RASHS and CSC) -/

section ActivationAndSigmoids

variable {ι γ : Type*}

/-- Under any feasible Big-$M$ switching assignment `IsMipTriggered M q c ζ`, the binary activation
product annihilates `c`: `(∏ i, ζ i) • c = 0` (and coordinatewise `(∏ i, ζ i) * c j = 0`). -/
theorem mip_implies_prod_smul_eq_zero [Fintype ι] {M : ℝ} {q : ι → ℝ} {c : γ → ℝ} {ζ : ι → ℝ}
    (h : IsMipTriggered M q c ζ) :
    (∏ i : ι, ζ i) • c = 0 ∧ ∀ j : γ, (∏ i : ι, ζ i) * c j = 0 := by
  obtain ⟨hbin, _, hc⟩ := (isMipTriggered_iff M q c ζ).mp h
  have hcoord : ∀ j : γ, (∏ i : ι, ζ i) * c j = 0 := fun j ↦ by
    by_cases h1 : ∀ i, ζ i = 1
    · have hprod : (∏ i : ι, ζ i) = 1 := Finset.prod_eq_one fun i _ ↦ h1 i
      have hcj := hc j; rw [hprod, sub_self, neg_zero, zero_mul] at hcj
      rw [le_antisymm hcj.2 hcj.1, mul_zero]
    · push Not at h1; obtain ⟨i₀, hi₀⟩ := h1
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) ((hbin i₀).resolve_right hi₀), zero_mul]
  exact ⟨funext fun j ↦ by simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hcoord j,
    hcoord⟩

/-- Under the threshold binary activation `ζ i = if q i < 0 then 1 else 0`, the if-then constraint
`IsAndAndSTC q c` is unconditionally equivalent to `(∏ i, ζ i) • c = 0`. -/
theorem isAndAndSTC_iff_threshold_prod_smul_eq_zero [Fintype ι] (q : ι → ℝ) (c : γ → ℝ) :
    IsAndAndSTC q c ↔ (∏ i : ι, if q i < 0 then (1 : ℝ) else 0) • c = 0 := by
  rw [isAndAndSTC_iff]
  constructor
  · intro h; ext j; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hneg : ∀ i, q i < 0
    · rw [h hneg j, mul_zero]
    · push Not at hneg; obtain ⟨i₀, hi₀⟩ := hneg
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right (not_lt.mpr hi₀)), zero_mul]
  · intro h hneg j
    have hprod : (∏ i : ι, if q i < 0 then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun i _ ↦ ite_eq_left (hneg i)
    have hj := congrFun h j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hprod, one_mul] at hj; exact hj

/-- Off the trigger boundary `∀ i, q i ≠ 0`, any binary vector `ζ` satisfying the Big-$M$ trigger
bounds `-ζ i * M ≤ q i ≤ (1 - ζ i) * M` equals the threshold indicator, so
`IsAndAndSTC q c ↔ (∏ i, ζ i) • c = 0`. -/
theorem isAndAndSTC_iff_mip_prod_smul_eq_zero_of_ne_zero [Fintype ι] {M : ℝ}
    {q : ι → ℝ} (hqne : ∀ i, q i ≠ 0) (c : γ → ℝ) {ζ : ι → ℝ} (hbin : ∀ i, IsBinary (ζ i))
    (hq : ∀ i, -ζ i * M ≤ q i ∧ q i ≤ (1 - ζ i) * M) :
    IsAndAndSTC q c ↔ (∏ i : ι, ζ i) • c = 0 := by
  have hζ : ∀ i, ζ i = if q i < 0 then 1 else 0 := fun i ↦ by
    rcases hbin i with h0 | h1
    · have hqi : 0 ≤ q i := by simpa [h0] using (hq i).1
      rw [h0, ite_eq_right (not_lt.mpr hqi)]
    · have hqi : q i ≤ 0 := by simpa [h1] using (hq i).2
      rw [h1, ite_eq_left (lt_of_le_of_ne hqi (hqne i))]
  rw [Finset.prod_congr rfl fun i _ ↦ hζ i]
  exact isAndAndSTC_iff_threshold_prod_smul_eq_zero q c

/-- Properties of the RASHS and CSC sigmoid homotopies: doubling relation
`cscSigmoid q κ = rashsSigmoid q (2 * κ)`, strict `(0, 1)` bounds on nonempty trigger sets,
off-boundary `κ → ∞` limits to `∏ i, if q i < 0 then 1 else 0`, and nonpositive-boundary `κ → ∞`
limits `2⁻¹ ^ #{i | q i = 0}`. -/
theorem sigmoid_homotopy_properties [Fintype ι] (q : ι → ℝ) :
    (∀ κ : ℝ, cscSigmoid q κ = rashsSigmoid q (2 * κ)) ∧
      ([Nonempty ι] → ∀ κ : ℝ,
        0 < rashsSigmoid q κ ∧ rashsSigmoid q κ < 1 ∧
        0 < cscSigmoid q κ ∧ cscSigmoid q κ < 1) ∧
      ((∀ i, q i ≠ 0) →
        Tendsto (fun κ ↦ rashsSigmoid q κ) atTop
          (𝓝 (∏ i : ι, if q i < 0 then (1 : ℝ) else 0)) ∧
        Tendsto (fun κ ↦ cscSigmoid q κ) atTop
          (𝓝 (∏ i : ι, if q i < 0 then (1 : ℝ) else 0))) ∧
      ((∀ i, q i ≤ 0) →
        Tendsto (fun κ ↦ rashsSigmoid q κ) atTop
          (𝓝 ((2 : ℝ)⁻¹ ^ (Finset.univ.filter fun i ↦ q i = 0).card)) ∧
        Tendsto (fun κ ↦ cscSigmoid q κ) atTop
          (𝓝 ((2 : ℝ)⁻¹ ^ (Finset.univ.filter fun i ↦ q i = 0).card))) := by
  refine ⟨fun κ ↦ cscSigmoid_eq_rashsSigmoid_two_mul q κ, ?_, fun hne ↦ ?_,
    fun hle ↦ ⟨tendsto_rashsSigmoid_atTop_of_nonpos hle, tendsto_cscSigmoid_atTop_of_nonpos hle⟩⟩
  · intro _ κ
    exact ⟨rashsSigmoid_pos q κ, rashsSigmoid_lt_one q κ,
      cscSigmoid_pos q κ, cscSigmoid_lt_one q κ⟩
  by_cases hneg : ∀ i, q i < 0
  · rw [Finset.prod_eq_one fun i _ ↦ ite_eq_left (hneg i)]
    exact ⟨tendsto_rashsSigmoid_atTop_one_of_neg hneg, tendsto_cscSigmoid_atTop_one_of_neg hneg⟩
  · push Not at hneg; obtain ⟨i₀, hi₀⟩ := hneg
    have hpos : ∃ i, 0 < q i := ⟨i₀, lt_of_le_of_ne hi₀ (hne i₀).symm⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right (not_lt.mpr hi₀))]
    exact ⟨tendsto_rashsSigmoid_atTop_zero_of_pos hpos, tendsto_cscSigmoid_atTop_zero_of_pos hpos⟩

end ActivationAndSigmoids

section MultiphaseHomotopySwitching

/-- Multiphase differential-automaton smoothed vector field in RASHS:
`∑ k, normalizedSigmoidWeight (fun m ↦ rashsSigmoid (q m t) κ) k • f k t`. -/
noncomputable def rashsSmoothedDynamics {γ : Type*} [Fintype γ] {ι : γ → Type*}
    [∀ k, Fintype (ι k)] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : ∀ k, ℝ → ι k → ℝ) (f : γ → ℝ → E) (t κ : ℝ) : E :=
  ∑ k : γ, normalizedSigmoidWeight (fun m ↦ rashsSigmoid (q m t) κ) k • f k t

/-- Definitional expansion of `Optimization.rashsSmoothedDynamics`. -/
lemma rashsSmoothedDynamics_def {γ : Type*} [Fintype γ] {ι : γ → Type*}
    [∀ k, Fintype (ι k)] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : ∀ k, ℝ → ι k → ℝ) (f : γ → ℝ → E) :
    rashsSmoothedDynamics q f = fun t κ ↦
      ∑ k : γ, normalizedSigmoidWeight (fun m ↦ rashsSigmoid (q m t) κ) k • f k t := by rfl

/-- Pointwise evaluation of `Optimization.rashsSmoothedDynamics`. -/
@[simp, grind =]
lemma rashsSmoothedDynamics_apply {γ : Type*} [Fintype γ] {ι : γ → Type*}
    [∀ k, Fintype (ι k)] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : ∀ k, ℝ → ι k → ℝ) (f : γ → ℝ → E) (t κ : ℝ) :
    rashsSmoothedDynamics q f t κ =
      ∑ k : γ, normalizedSigmoidWeight (fun m ↦ rashsSigmoid (q m t) κ) k • f k t := by rfl

/-- Composite smooth control (CSC) blended control input:
`∑ k, normalizedSigmoidWeight (fun m ↦ cscSigmoid (q m) κ) k • u k`. -/
noncomputable def cscSmoothedControl {γ : Type*} [Fintype γ] {ι : γ → Type*}
    [∀ k, Fintype (ι k)] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : ∀ k, ι k → ℝ) (u : γ → E) (κ : ℝ) : E :=
  ∑ k : γ, normalizedSigmoidWeight (fun m ↦ cscSigmoid (q m) κ) k • u k

/-- Definitional expansion of `Optimization.cscSmoothedControl`. -/
lemma cscSmoothedControl_def {γ : Type*} [Fintype γ] {ι : γ → Type*}
    [∀ k, Fintype (ι k)] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : ∀ k, ι k → ℝ) (u : γ → E) :
    cscSmoothedControl q u = fun κ ↦
      ∑ k : γ, normalizedSigmoidWeight (fun m ↦ cscSigmoid (q m) κ) k • u k := by rfl

/-- Pointwise evaluation of `Optimization.cscSmoothedControl`. -/
@[simp, grind =]
lemma cscSmoothedControl_apply {γ : Type*} [Fintype γ] {ι : γ → Type*}
    [∀ k, Fintype (ι k)] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : ∀ k, ι k → ℝ) (u : γ → E) (κ : ℝ) :
    cscSmoothedControl q u κ =
      ∑ k : γ, normalizedSigmoidWeight (fun m ↦ cscSigmoid (q m) κ) k • u k := by rfl

/-- Strictly positive normalization denominator for `rashsSmoothedDynamics` across a nonempty
finite family of phases. -/
theorem rashsSmoothedDynamics_denom_pos {γ : Type*} [Fintype γ] [Nonempty γ]
    {ι : γ → Type*} [∀ k, Fintype (ι k)] (q : ∀ k, ℝ → ι k → ℝ) (t κ : ℝ) :
    0 < ∑ k : γ, rashsSigmoid (q k t) κ :=
  sum_rashsSigmoid_pos (fun k ↦ q k t) κ

/-- Strictly positive normalization denominator for `cscSmoothedControl` across a nonempty finite
family of building-block control modes. -/
theorem cscSmoothedControl_denom_pos {γ : Type*} [Fintype γ] [Nonempty γ]
    {ι : γ → Type*} [∀ k, Fintype (ι k)] (q : ∀ k, ι k → ℝ) (κ : ℝ) :
    0 < ∑ k : γ, cscSigmoid (q k) κ :=
  sum_cscSigmoid_pos q κ

/-- For every `t` and `κ`, `rashsSmoothedDynamics q f t κ` lies in the convex hull of the phase
vector fields `Set.range fun k ↦ f k t`. -/
theorem rashsSmoothedDynamics_mem_convexHull {γ : Type*} [Fintype γ] [Nonempty γ]
    {ι : γ → Type*} [∀ k, Fintype (ι k)] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : ∀ k, ℝ → ι k → ℝ) (f : γ → ℝ → E) (t κ : ℝ) :
    rashsSmoothedDynamics q f t κ ∈ convexHull ℝ (Set.range fun k ↦ f k t) := by
  rw [rashsSmoothedDynamics_apply]
  exact sum_normalizedSigmoidWeight_rashsSigmoid_smul_mem_convexHull (fun k ↦ q k t) κ
    (fun k ↦ f k t)

/-- For every `κ`, `cscSmoothedControl q u κ` lies in the convex hull of the constituent controls
`Set.range u`. -/
theorem cscSmoothedControl_mem_convexHull {γ : Type*} [Fintype γ] [Nonempty γ]
    {ι : γ → Type*} [∀ k, Fintype (ι k)] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : ∀ k, ι k → ℝ) (u : γ → E) (κ : ℝ) :
    cscSmoothedControl q u κ ∈ convexHull ℝ (Set.range u) := by
  rw [cscSmoothedControl_apply]
  exact sum_normalizedSigmoidWeight_cscSigmoid_smul_mem_convexHull q κ u

private lemma tendsto_sum_normalizedSigmoidWeight_smul {γ : Type*} [Fintype γ]
    {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {w : γ → ℝ → ℝ} {k₀ : γ} (hw₀ : Tendsto (w k₀) atTop (𝓝 1))
    (hw_other : ∀ k : γ, k ≠ k₀ → Tendsto (w k) atTop (𝓝 0)) (v : γ → E) :
    Tendsto (fun κ ↦ ∑ k : γ, normalizedSigmoidWeight (fun m ↦ w m κ) k • v k)
      atTop (𝓝 (v k₀)) := by
  classical
  have hsum : Tendsto (fun κ ↦ ∑ m : γ, w m κ) atTop (𝓝 1) := by
    have hsplit : (fun κ ↦ ∑ m : γ, w m κ) =
        fun κ ↦ w k₀ κ + ∑ m ∈ Finset.univ.erase k₀, w m κ := by
      ext κ; rw [← Finset.add_sum_erase Finset.univ (fun m ↦ w m κ) (Finset.mem_univ k₀)]
    rw [hsplit]
    have hzero : Tendsto (fun κ ↦ ∑ m ∈ Finset.univ.erase k₀, w m κ) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _m ∈ Finset.univ.erase k₀, (0 : ℝ) from by simp]
      exact tendsto_finsetSum _ fun m hm ↦ hw_other m (Finset.ne_of_mem_erase hm)
    simpa using hw₀.add hzero
  have hwt : ∀ k : γ, Tendsto (fun κ ↦ normalizedSigmoidWeight (fun m ↦ w m κ) k) atTop
      (𝓝 (if k = k₀ then (1 : ℝ) else 0)) := fun k ↦ by
    simp_rw [normalizedSigmoidWeight_apply]
    by_cases hk : k = k₀
    · subst hk
      have hdiv : Tendsto (fun κ ↦ (w k / fun m ↦ ∑ j : γ, w j m) κ) atTop (𝓝 (1 / 1)) :=
        hw₀.div hsum one_ne_zero
      simpa only [↓reduceIte, Pi.div_apply, div_one] using hdiv
    · have hdiv : Tendsto (fun κ ↦ (w k / fun m ↦ ∑ j : γ, w j m) κ) atTop (𝓝 (0 / 1)) :=
        (hw_other k hk).div hsum one_ne_zero
      simpa only [hk, ↓reduceIte, Pi.div_apply, zero_div] using hdiv
  rw [show v k₀ = ∑ k : γ, (if k = k₀ then (1 : ℝ) else 0) • v k from by simp [Finset.sum_ite_eq']]
  exact tendsto_finsetSum Finset.univ fun k _ ↦ (hwt k).smul tendsto_const_nhds

/-- **Exact asymptotic convergence of RASHS smoothed dynamics**: if at time `t` mode `k₀` is
strictly active (`∀ i, q k₀ t i < 0`) and every other mode `k ≠ k₀` is strictly inactive
(`∃ i, 0 < q k t i`), then `rashsSmoothedDynamics q f t κ → f k₀ t` as `κ → +∞`. -/
theorem tendsto_rashsSmoothedDynamics_atTop {γ : Type*} [Fintype γ] {ι : γ → Type*}
    [∀ k, Fintype (ι k)] {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    (q : ∀ k, ℝ → ι k → ℝ) (f : γ → ℝ → E) {t : ℝ} {k₀ : γ}
    (hk₀ : ∀ i, q k₀ t i < 0) (hother : ∀ k : γ, k ≠ k₀ → ∃ i, 0 < q k t i) :
    Tendsto (fun κ ↦ rashsSmoothedDynamics q f t κ) atTop (𝓝 (f k₀ t)) := by
  simp_rw [rashsSmoothedDynamics_apply]
  exact tendsto_sum_normalizedSigmoidWeight_smul (w := fun m κ ↦ rashsSigmoid (q m t) κ)
    (tendsto_rashsSigmoid_atTop_one_of_neg hk₀)
    (fun k hk ↦ tendsto_rashsSigmoid_atTop_zero_of_pos (hother k hk)) (fun k ↦ f k t)

/-- Combined RASHS differential-automaton convergence: if `xdot t` satisfies
`∀ k, IsAndAndSTC (q k t) (fun _ ↦ ‖xdot t - f k t‖)` and `k₀` is uniquely strictly active at `t`,
then `rashsSmoothedDynamics q f t κ → xdot t` as `κ → +∞`. -/
theorem tendsto_rashsSmoothedDynamics_atTop_of_automaton {γ : Type*} [Fintype γ]
    {ι : γ → Type*} [∀ k, Fintype (ι k)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ∀ k, ℝ → ι k → ℝ) (f : γ → ℝ → E) (xdot : ℝ → E) {t : ℝ}
    (hauto : ∀ k : γ, IsAndAndSTC (q k t) (fun _ : Unit ↦ ‖xdot t - f k t‖))
    {k₀ : γ} (hk₀ : ∀ i, q k₀ t i < 0) (hother : ∀ k : γ, k ≠ k₀ → ∃ i, 0 < q k t i) :
    Tendsto (fun κ ↦ rashsSmoothedDynamics q f t κ) atTop (𝓝 (xdot t)) := by
  have hnorm := ((isAndAndSTC_iff (q k₀ t) (fun _ : Unit ↦ ‖xdot t - f k₀ t‖)).mp (hauto k₀))
    hk₀ ()
  rw [sub_eq_zero.mp (norm_eq_zero.mp hnorm)]
  exact tendsto_rashsSmoothedDynamics_atTop q f hk₀ hother

/-- **Exact asymptotic convergence of CSC smoothed control**: if mode `k₀` is strictly active
(`∀ i, q k₀ i < 0`) and every other mode `k ≠ k₀` is strictly inactive (`∃ i, 0 < q k i`), then
`cscSmoothedControl q u κ → u k₀` as `κ → +∞`. -/
theorem tendsto_cscSmoothedControl_atTop {γ : Type*} [Fintype γ] {ι : γ → Type*}
    [∀ k, Fintype (ι k)] {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    (q : ∀ k, ι k → ℝ) (u : γ → E) {k₀ : γ}
    (hk₀ : ∀ i, q k₀ i < 0) (hother : ∀ k : γ, k ≠ k₀ → ∃ i, 0 < q k i) :
    Tendsto (fun κ ↦ cscSmoothedControl q u κ) atTop (𝓝 (u k₀)) := by
  simp_rw [cscSmoothedControl_apply]
  exact tendsto_sum_normalizedSigmoidWeight_smul (w := fun m κ ↦ cscSigmoid (q m) κ)
    (tendsto_cscSigmoid_atTop_one_of_neg hk₀)
    (fun k hk ↦ tendsto_cscSigmoid_atTop_zero_of_pos (hother k hk)) u

/-- Combined CSC switching-law convergence: if `u_act` satisfies
`∀ k, IsAndAndSTC (q k) (fun _ ↦ ‖u_act - u k‖)` and `k₀` is uniquely strictly active, then
`cscSmoothedControl q u κ → u_act` as `κ → +∞`. -/
theorem tendsto_cscSmoothedControl_atTop_of_switching {γ : Type*} [Fintype γ] {ι : γ → Type*}
    [∀ k, Fintype (ι k)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ∀ k, ι k → ℝ) (u : γ → E) (u_act : E)
    (hsw : ∀ k : γ, IsAndAndSTC (q k) (fun _ : Unit ↦ ‖u_act - u k‖))
    {k₀ : γ} (hk₀ : ∀ i, q k₀ i < 0) (hother : ∀ k : γ, k ≠ k₀ → ∃ i, 0 < q k i) :
    Tendsto (fun κ ↦ cscSmoothedControl q u κ) atTop (𝓝 u_act) := by
  have hnorm := ((isAndAndSTC_iff (q k₀) (fun _ : Unit ↦ ‖u_act - u k₀‖)).mp (hsw k₀)) hk₀ ()
  rw [sub_eq_zero.mp (norm_eq_zero.mp hnorm)]
  exact tendsto_cscSmoothedControl_atTop q u hk₀ hother

/-- Concrete 2-phase (`Fin 2`) time-switching witness for RASHS and CSC: with trigger functions
`q 0 t = t - 1` (active on `t < 1`) and `q 1 t = 1 - t` (active on `1 < t`), both smoothed
formulations have strictly positive denominators, lie in the convex hull of constituent modes
for all `t, κ`, converge to mode `0` on `t < 1` and mode `1` on `t > 1`, and evaluate to the
exact midpoint at `t = 1`. -/
theorem twoPhase_switching_rashs_and_csc_witness :
    let q : Fin 2 → ℝ → Fin 1 → ℝ := fun k t _ ↦ if k = 0 then t - 1 else 1 - t
    let f : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun k _ ↦ if k = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]
    let u : Fin 2 → ℝ := ![1, -1]
    (∀ t κ : ℝ,
      0 < ∑ k : Fin 2, rashsSigmoid (q k t) κ ∧
      0 < ∑ k : Fin 2, cscSigmoid (q k t) κ ∧
      rashsSmoothedDynamics q f t κ ∈ convexHull ℝ (Set.range fun k ↦ f k t) ∧
      cscSmoothedControl (fun k ↦ q k t) u κ ∈ convexHull ℝ (Set.range u)) ∧
    (∀ t : ℝ, t < 1 →
      Tendsto (fun κ ↦ rashsSmoothedDynamics q f t κ) atTop (𝓝 (f 0 t)) ∧
      Tendsto (fun κ ↦ cscSmoothedControl (fun k ↦ q k t) u κ) atTop (𝓝 (u 0))) ∧
    (∀ t : ℝ, 1 < t →
      Tendsto (fun κ ↦ rashsSmoothedDynamics q f t κ) atTop (𝓝 (f 1 t)) ∧
      Tendsto (fun κ ↦ cscSmoothedControl (fun k ↦ q k t) u κ) atTop (𝓝 (u 1))) ∧
    (∀ κ : ℝ,
      rashsSmoothedDynamics q f 1 κ = (1 / 2 : ℝ) • f 0 1 + (1 / 2 : ℝ) • f 1 1 ∧
      cscSmoothedControl (fun k ↦ q k 1) u κ = 0) := by
  intro q f u
  refine ⟨fun t κ ↦ ⟨rashsSmoothedDynamics_denom_pos q t κ,
      cscSmoothedControl_denom_pos (fun k ↦ q k t) κ,
      rashsSmoothedDynamics_mem_convexHull q f t κ,
      cscSmoothedControl_mem_convexHull (fun k ↦ q k t) u κ⟩,
    fun t ht ↦ ⟨?_, ?_⟩, fun t ht ↦ ⟨?_, ?_⟩, fun κ ↦ ⟨?_, ?_⟩⟩
  · refine tendsto_rashsSmoothedDynamics_atTop q f (k₀ := 0)
      (fun _ ↦ by simp [q]; linarith) fun k hk ↦ ?_
    fin_cases k <;> [exact absurd rfl hk; exact ⟨0, by simp [q]; linarith⟩]
  · refine tendsto_cscSmoothedControl_atTop (fun k ↦ q k t) u (k₀ := 0)
      (fun _ ↦ by simp [q]; linarith) fun k hk ↦ ?_
    fin_cases k <;> [exact absurd rfl hk; exact ⟨0, by simp [q]; linarith⟩]
  · refine tendsto_rashsSmoothedDynamics_atTop q f (k₀ := 1)
      (fun _ ↦ by simp [q]; linarith) fun k hk ↦ ?_
    fin_cases k <;> [exact ⟨0, by simp [q]; linarith⟩; exact absurd rfl hk]
  · refine tendsto_cscSmoothedControl_atTop (fun k ↦ q k t) u (k₀ := 1)
      (fun _ ↦ by simp [q]; linarith) fun k hk ↦ ?_
    fin_cases k <;> [exact ⟨0, by simp [q]; linarith⟩; exact absurd rfl hk]
  · have hq0 : q 0 1 = 0 := by ext i; simp [q]
    have hq1 : q 1 1 = 0 := by ext i; simp [q]
    have hs0 : rashsSigmoid (q 0 1) κ = (2 : ℝ)⁻¹ := by
      rw [hq0, rashsSigmoid_at_zeros, Fintype.card_fin, pow_one]
    have hs1 : rashsSigmoid (q 1 1) κ = (2 : ℝ)⁻¹ := by
      rw [hq1, rashsSigmoid_at_zeros, Fintype.card_fin, pow_one]
    rw [rashsSmoothedDynamics_apply, Fin.sum_univ_two, normalizedSigmoidWeight_apply,
      normalizedSigmoidWeight_apply, Fin.sum_univ_two, hs0, hs1]; norm_num
  · have hq0 : q 0 1 = 0 := by ext i; simp [q]
    have hq1 : q 1 1 = 0 := by ext i; simp [q]
    have hs0 : cscSigmoid (q 0 1) κ = (2 : ℝ)⁻¹ := by
      rw [hq0, cscSigmoid_at_zeros, Fintype.card_fin, pow_one]
    have hs1 : cscSigmoid (q 1 1) κ = (2 : ℝ)⁻¹ := by
      rw [hq1, cscSigmoid_at_zeros, Fintype.card_fin, pow_one]
    rw [cscSmoothedControl_apply, Fin.sum_univ_two, normalizedSigmoidWeight_apply,
      normalizedSigmoidWeight_apply, Fin.sum_univ_two, hs0, hs1]; simp [u]

end MultiphaseHomotopySwitching

end Optimization

end Papers.arxiv_2108_02335
