module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bartosz Regula, "Tight constraints on probabilistic convertibility of quantum states",
arXiv:2112.11321 (v4), https://arxiv.org/abs/2112.11321 (Quantum 6, 817 (2022),
DOI: 10.22331/q-2022-09-22-817). Original paper copyright (c) 2021 Bartosz Regula, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2112_11321.Channels
public import Papers.arxiv_2112_11321.Distillation
public import Papers.arxiv_2112_11321.Monotones
public import Papers.arxiv_2112_11321.Operations
public import Papers.arxiv_2112_11321.ProjectiveProperties
public import Papers.arxiv_2112_11321.RobustnessDuality
public import Papers.arxiv_2112_11321.TradeoffDistill
public import TauCeti.Analysis.Matrix.Order

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses (`arXiv:2112.11321v4`)

Compiling counterexamples on genuine quantum resource theories satisfying every standing assumption
of Bartosz Regula, *"Tight constraints on probabilistic convertibility of quantum states"*
(`arXiv:2112.11321v4`, <https://arxiv.org/abs/2112.11321>), together with intended-domain
non-vacuity witnesses on qubit coherence and two-qubit PPT entanglement, proved under standard
Lean axioms.

## Main declarations (`namespace Papers.arxiv_2112_11321`)

- `counterexample_cor_prob_error_tight_infinite_robustness`: Counterexample to the tight
  distillation error identity for a maximally resourceful pure target state when
  `robustness F φ = ⊤`.
- `counterexample_cor_isotropic_nogo_large_error`: Counterexample to the isotropic-state no-go
  statement when `ε > 1 - stateOverlap F φ`.
- `counterexample_approxProbProgramAff_eq_constraint`: Counterexample showing the literal equality
  constraint `⟨W, ρ⟩ = (1 - ε) ⟨Z, ρ⟩` in the affine approximate probability program can be
  strictly smaller than `maxDistillProb`.
- `counterexample_thm_prob_ve_bounds_golden_infinite_robustness`: Counterexample to the golden-state
  trade-off equality for `fidelityProgram` when `robustness F φ = ⊤`.
- `nonvacuity_coherence_golden_state`: Joint non-vacuity witness on qubit coherence (`Fin 2`)
  satisfying all hypotheses of the golden-state distillation, isotropic no-go, and affine
  trade-off theorems, with an explicit nontrivial noisy-state evaluation.
- `nonvacuity_ppt_entanglement_resource`: Non-vacuity witness on two-qubit PPT states
  (`Fin 2 × Fin 2`) exhibiting the Bell state as a resourceful pure state outside
  `pptFreeStates (Fin 2) (Fin 2)`.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder CStarAlgebra ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2112_11321

/-! ### Shared Concrete Matrix and Vector Helpers -/

section ConcreteHelpers

private def plusVec : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹]

private def halfId2 : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

private def e0_2 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1

private def e2_3 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single (2 : Fin 3) 1

private def plus01Vec3 : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹, 0]

private def bellVec : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (Real.sqrt 2 : ℂ)⁻¹ else 0

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma norm_plusVec : ‖plusVec‖ = 1 := by
  have hsq : ‖plusVec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [plusVec, Fin.sum_univ_two]; norm_num
  nlinarith [norm_nonneg plusVec]

private lemma isPureState_plus : IsPureState (pureState plusVec) := ⟨plusVec, norm_plusVec, rfl⟩

private lemma pureState_plusVec_apply (i j : Fin 2) : pureState plusVec i j = (1 / 2 : ℂ) := by
  fin_cases i <;> fin_cases j <;> simp [pureState_apply, plusVec, inv_sqrt_two_mul_self]

private lemma isDensityMatrix_halfId2 : halfId2.IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.one.smul (by norm_num), by
    simp [halfId2, Complex.real_smul, Matrix.trace]⟩

private lemma halfId2_mem_coherence : halfId2 ∈ coherenceFreeStates (Fin 2) :=
  mem_coherenceFreeStates_iff.mpr ⟨isDensityMatrix_halfId2, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [halfId2, dephaseMatrix_apply]⟩

private lemma pureState_plus_notMem_coherence :
    pureState plusVec ∉ coherenceFreeStates (Fin 2) := fun hmem ↦ by
  have h01 := congrFun (congrFun (mem_coherenceFreeStates_iff.mp hmem).2 0) 1
  simp only [dephaseMatrix_apply, pureState_plusVec_apply] at h01
  norm_num at h01

private lemma pureState_plus_le_two_smul_halfId2 : pureState plusVec ≤ (2 : ℝ) • halfId2 := by
  have h2 : (2 : ℝ) • halfId2 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [halfId2, smul_smul]; norm_num
  exact h2 ▸ isDensityMatrix_le_one isPureState_plus.isDensityMatrix

private lemma hermTraceInner_plus_of_coherence {σ : Matrix (Fin 2) (Fin 2) ℂ}
    (hσ : σ ∈ coherenceFreeStates (Fin 2)) :
    Matrix.hermTraceInner (pureState plusVec) σ = 1 / 2 := by
  obtain ⟨hdm, hdiag⟩ := mem_coherenceFreeStates_iff.mp hσ
  have h01 : σ 0 1 = 0 := by simpa [dephaseMatrix_apply] using (congrFun (congrFun hdiag 0) 1).symm
  have h10 : σ 1 0 = 0 := by simpa [dephaseMatrix_apply] using (congrFun (congrFun hdiag 1) 0).symm
  have htr : (σ 0 0 + σ 1 1).re = 1 := by simpa [Matrix.trace, Fin.sum_univ_two] using hdm.re_trace
  rw [Matrix.hermTraceInner_def, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, pureState_plusVec_apply,
    h01, h10, mul_zero, add_zero, zero_add]
  have hsum : ((1 / 2 : ℂ) * σ 0 0 + (1 / 2 : ℂ) * σ 1 1) =
      ((1 / 2 : ℝ) : ℂ) * (σ 0 0 + σ 1 1) := by push_cast; ring
  rw [hsum, Complex.re_ofReal_mul, htr, mul_one]

private lemma stateOverlap_coherence_plus :
    stateOverlap (coherenceFreeStates (Fin 2)) (pureState plusVec) = ENNReal.ofReal (1 / 2) := by
  rw [stateOverlap_pureState _ isPureState_plus]
  exact le_antisymm (iSup₂_le fun σ hσ ↦ by rw [hermTraceInner_plus_of_coherence hσ])
    (le_iSup₂_of_le halfId2 halfId2_mem_coherence
      (by rw [hermTraceInner_plus_of_coherence halfId2_mem_coherence]))

private lemma affineOverlap_coherence_plus :
    affineOverlap (coherenceFreeStates (Fin 2)) (pureState plusVec) = ENNReal.ofReal (1 / 2) :=
  affineOverlap_eq_of_forall_eq ⟨halfId2, halfId2_mem_coherence⟩ (pureState plusVec) (1 / 2)
    fun _ hσ ↦ by rw [isPureState_plus.suppProj_eq]; exact hermTraceInner_plus_of_coherence hσ

private lemma inv_ofReal_half : (ENNReal.ofReal (1 / 2 : ℝ))⁻¹ = ENNReal.ofReal 2 := by
  rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num

private lemma robustness_coherence_plus :
    robustness (coherenceFreeStates (Fin 2)) (pureState plusVec) = ENNReal.ofReal 2 :=
  le_antisymm
    ((robustness_le_rMax halfId2_mem_coherence).trans
      (rMax_le_of_le (by norm_num) pureState_plus_le_two_smul_halfId2))
    (by
      have h := inv_robustness_le_stateOverlap_of_isPureState (coherenceFreeStates (Fin 2))
        isPureState_plus
      rw [stateOverlap_coherence_plus] at h
      simpa [inv_ofReal_half] using ENNReal.inv_le_inv.mpr h)

private lemma robustness_coherence_le_two {ω : Matrix (Fin 2) (Fin 2) ℂ}
    (hω : ω.IsDensityMatrix) : robustness (coherenceFreeStates (Fin 2)) ω ≤ ENNReal.ofReal 2 := by
  refine (robustness_le_rMax halfId2_mem_coherence).trans (rMax_le_of_le (by norm_num) ?_)
  have h2 : (2 : ℝ) • halfId2 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [halfId2, smul_smul]; norm_num
  exact h2 ▸ isDensityMatrix_le_one hω

private lemma hermTraceInner_single_right {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (i : m) :
    Matrix.hermTraceInner A (pureState (EuclideanSpace.single i (1 : ℂ))) = (A i i).re := by
  rw [hermTraceInner_pureState_right]
  have hmv : A.mulVec (EuclideanSpace.single i (1 : ℂ)).ofLp = fun k ↦ A k i := by
    ext k; simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
  rw [hmv, dotProduct, Complex.re_sum, Finset.sum_eq_single i]
  · simp [EuclideanSpace.single]
  · intro b _ hbi; simp [EuclideanSpace.single, Pi.single_eq_of_ne hbi]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma posSemidef_diag_nonneg {m : Type*} {A : Matrix m m ℂ} (hA : A.PosSemidef) (i : m) :
    0 ≤ (A i i).re ∧ (A i i).im = 0 := by
  have hnn := hA.2 (Finsupp.single i (1 : ℂ))
  have hval : (Finsupp.single i (1 : ℂ)).sum (fun a xa ↦
      (Finsupp.single i (1 : ℂ)).sum fun b xb ↦ star xa * A a b * xb) = A i i := by
    simp [Finsupp.sum_single_index]
  rw [hval] at hnn
  have h := Complex.nonneg_iff.mp hnn
  exact ⟨h.1, h.2.symm⟩

private lemma posSemidef_entry_eq_zero_of_le {m : Type*} {A B : Matrix m m ℂ}
    (hA : A.PosSemidef) (hle : A ≤ B) (i : m) (hB : B i i = 0) : A i i = 0 := by
  have hsub := posSemidef_diag_nonneg (Matrix.le_iff.mp hle) i
  have hAdiag := posSemidef_diag_nonneg hA i
  have hre_neg : 0 ≤ -(A i i).re := by simpa [Matrix.sub_apply, hB] using hsub.1
  exact Complex.ext (by simp; linarith [hAdiag.1, hre_neg]) (by simp [hAdiag.2])

end ConcreteHelpers

/-! ### 1. Counterexample to Corollary 13 Without Finite Target Robustness -/

section CounterexampleCor13

private def F3 : Set (Matrix (Fin 3) (Fin 3) ℂ) :=
  {σ | σ.IsDensityMatrix ∧ dephaseMatrix σ = σ ∧ σ 2 2 = 0}

private lemma isAffineResourceSet_F3 : IsAffineResourceSet F3 := by
  let V : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℂ) :=
    { carrier := {X | dephaseMatrix X = X ∧ X 2 2 = 0}
      add_mem' := fun {X Y} hX hY ↦ ⟨by
        ext i j; simp only [dephaseMatrix_apply, Matrix.add_apply]
        have hx : (if i = j then X i i else 0) = X i j := by
          simpa [dephaseMatrix_apply] using congrFun (congrFun hX.1 i) j
        have hy : (if i = j then Y i i else 0) = Y i j := by
          simpa [dephaseMatrix_apply] using congrFun (congrFun hY.1 i) j
        split_ifs with h
        · rw [h]
        · rw [← hx, ← hy, ite_eq_right_iff.mpr (fun heq ↦ (h heq).elim),
            ite_eq_right_iff.mpr (fun heq ↦ (h heq).elim), add_zero], by simp [hX.2, hY.2]⟩
      zero_mem' := ⟨by ext i j; simp [dephaseMatrix_apply], rfl⟩
      smul_mem' := fun c {X} hX ↦ ⟨by
        ext i j; simp only [dephaseMatrix_apply, Matrix.smul_apply, Complex.real_smul]
        have hx : (if i = j then X i i else 0) = X i j := by
          simpa [dephaseMatrix_apply] using congrFun (congrFun hX.1 i) j
        split_ifs with h
        · rw [h]
        · rw [← hx, ite_eq_right_iff.mpr (fun heq ↦ (h heq).elim), mul_zero], by simp [hX.2]⟩ }
  have hres : IsResourceSet F3 := ⟨fun _ h ↦ h.1,
    (isCompact_setOf_isDensityMatrix (Fin 3)).isClosed.inter V.isClosed_of_finiteDimensional⟩
  have hconv : Convex ℝ F3 := fun _ h₁ _ h₂ a b ha hb hab ↦
    ⟨Matrix.isDensityMatrix_iff.mpr
      ⟨(h₁.1.posSemidef.smul ha).add (h₂.1.posSemidef.smul hb), by
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h₁.1.trace, h₂.1.trace,
          Complex.real_smul, Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_add, hab,
          Complex.ofReal_one]⟩,
      V.add_mem (V.smul_mem a h₁.2) (V.smul_mem b h₂.2)⟩
  refine ⟨⟨hres, hconv⟩, Set.Subset.antisymm (fun σ hσ ↦ ⟨subset_affineSpan ℝ F3 hσ, hσ.1⟩)
    (fun X ⟨haff, hdm⟩ ↦ ⟨hdm, (affineSpan_le (Q := V.toAffineSubspace)).mpr
      (fun (σ : Matrix (Fin 3) (Fin 3) ℂ) (hσ : σ ∈ F3) ↦ hσ.2) haff⟩)⟩

private lemma norm_plus01Vec3 : ‖plus01Vec3‖ = 1 := by
  have hsq : ‖plus01Vec3‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [plus01Vec3, Fin.sum_univ_three]; norm_num
  nlinarith [norm_nonneg plus01Vec3]

private lemma isPureState_e2_3 : IsPureState (pureState e2_3) := ⟨e2_3, by simp [e2_3], rfl⟩

private lemma isPureState_plus01_3 : IsPureState (pureState plus01Vec3) :=
  ⟨plus01Vec3, norm_plus01Vec3, rfl⟩

private lemma pureState_e2_3_notMem_F3 : pureState e2_3 ∉ F3 := fun hmem ↦ by
  have h22 := hmem.2.2
  simp [pureState_apply, e2_3, EuclideanSpace.single] at h22

private lemma pureState_plus01_3_notMem_F3 : pureState plus01Vec3 ∉ F3 := fun hmem ↦ by
  have h01 := congrFun (congrFun hmem.2.1 0) 1
  simp [dephaseMatrix_apply, pureState_apply, plus01Vec3] at h01

private lemma robustness_F3_e2_eq_top : robustness F3 (pureState e2_3) = ⊤ := by
  rw [eq_top_iff, le_robustness_iff]
  intro σ hσ; rw [le_rMax_iff]; intro c _ hle
  have h22 := posSemidef_entry_eq_zero_of_le isPureState_e2_3.posSemidef hle 2 (by simp [hσ.2.2])
  simp [pureState_apply, e2_3, EuclideanSpace.single] at h22

private lemma stateOverlap_F3_e2_eq_zero : stateOverlap F3 (pureState e2_3) = 0 := by
  rw [stateOverlap_pureState F3 isPureState_e2_3, ENNReal.iSup_eq_zero]
  intro σ; rw [ENNReal.iSup_eq_zero]; intro hσ
  rw [ENNReal.ofReal_eq_zero, Matrix.hermTraceInner_comm, e2_3,
    hermTraceInner_single_right σ 2, hσ.2.2, Complex.zero_re]

private lemma projRobustness_F3_plus01_eq_top :
    projRobustness F3 (pureState plus01Vec3) = ⊤ := by
  by_contra hne
  obtain ⟨σ, hσ, hsupp⟩ := (projRobustness_lt_top_iff_exists_suppProj_eq
    isAffineResourceSet_F3.toIsConvexResourceSet.toIsResourceSet
    isPureState_plus01_3.isDensityMatrix).mp (lt_top_iff_ne_top.mpr hne)
  have hmul : pureState plus01Vec3 * σ = σ := by
    rw [← isPureState_plus01_3.suppProj_eq, ← hsupp, suppProj_mul hσ.1.isHermitian]
  have hinner : Matrix.hermTraceInner (pureState plus01Vec3) σ = 1 := by
    rw [Matrix.hermTraceInner_def, hmul, hσ.1.trace, Complex.one_re]
  have hle : (1 : ℝ≥0∞) ≤ stateOverlap F3 (pureState plus01Vec3) := by
    rw [stateOverlap_pureState F3 isPureState_plus01_3, ← ENNReal.ofReal_one, ← hinner]
    exact le_iSup₂_of_le σ hσ le_rfl
  exact not_lt_of_ge hle (stateOverlap_lt_one_of_isPureState_of_notMem
    isAffineResourceSet_F3.toIsConvexResourceSet.toIsResourceSet
    isPureState_plus01_3 pureState_plus01_3_notMem_F3)

private lemma exists_sigma0_F3_dom_plus01 :
    ∃ σ₀ ∈ F3, pureState plus01Vec3 ≤ (2 : ℝ) • σ₀ := by
  let σ₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(1 / 2 : ℂ), (1 / 2 : ℂ), 0]
  have hσ₀_psd : σ₀.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp
  have hσ₀_mem : σ₀ ∈ F3 := ⟨Matrix.isDensityMatrix_iff.mpr
    ⟨hσ₀_psd, by simp [σ₀, Matrix.trace, Fin.sum_univ_three]; norm_num⟩,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [σ₀, dephaseMatrix_apply], by simp [σ₀]⟩
  refine ⟨σ₀, hσ₀_mem, Matrix.le_iff.mpr ?_⟩
  let minus01Vec3 : EuclideanSpace ℂ (Fin 3) :=
    WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, -((Real.sqrt 2 : ℂ)⁻¹), 0]
  have heq : (2 : ℝ) • σ₀ - pureState plus01Vec3 = pureState minus01Vec3 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [σ₀, pureState_apply, plus01Vec3, minus01Vec3, Complex.real_smul,
        inv_sqrt_two_mul_self] <;> norm_num
  exact heq ▸ pureState_posSemidef minus01Vec3

/-- Counterexample to Corollary 13 (`thm:prob_error_tight`) when the target golden pure state `φ`
has infinite generalised robustness (`robustness F φ = ⊤`): on `Fin 3` diagonal states supported
on `{0, 1}`, `φ = |2⟩⟨2|` maximizes `robustness F`, `ρ = |+₀₁⟩⟨+₀₁|` has finite robustness `≤ 2`
and `projRobustness F ρ = ⊤` (giving `distillErrorLowerBound = 0`), yet every free operation with
positive success probability produces zero fidelity with `φ`, so `infDistillError F F ρ φ = 1 ≠ 0`.
-/
theorem counterexample_cor_prob_error_tight_infinite_robustness :
    let F : Set (Matrix (Fin 3) (Fin 3) ℂ) :=
      {σ | σ.IsDensityMatrix ∧ dephaseMatrix σ = σ ∧ σ 2 2 = 0}
    let φ : Matrix (Fin 3) (Fin 3) ℂ := pureState (EuclideanSpace.single (2 : Fin 3) 1)
    let ρ : Matrix (Fin 3) (Fin 3) ℂ :=
      pureState (WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹, 0])
    IsAffineResourceSet F ∧ IsPureState φ ∧ φ ∉ F ∧
      robustness F φ = ⊤ ∧
      (∀ ω : Matrix (Fin 3) (Fin 3) ℂ, ω.IsDensityMatrix → robustness F ω ≤ robustness F φ) ∧
      ρ.IsDensityMatrix ∧ projRobustness F ρ = ⊤ ∧
      robustness F ρ ≤ ENNReal.ofReal 2 ∧ robustness F ρ < ⊤ ∧
      stateOverlap F φ = 0 ∧
      distillErrorLowerBound (projRobustness F ρ) (stateOverlap F φ) = 0 ∧
      (∀ (Φ : Matrix (Fin 3) (Fin 3) ℂ →CP Matrix (Fin 3) (Fin 3) ℂ),
        IsFreeOp F F Φ → 0 < (Φ ρ).trace.re →
        uhlmannFidelity (((Φ ρ).trace.re)⁻¹ • Φ ρ) φ = 0) ∧
      infDistillError F F ρ φ = 1 := by
  dsimp only
  obtain ⟨σ₀, hσ₀_mem, hle_ρ⟩ := exists_sigma0_F3_dom_plus01
  have hrob_le : robustness F3 (pureState plus01Vec3) ≤ ENNReal.ofReal 2 :=
    (robustness_le_rMax hσ₀_mem).trans (rMax_le_of_le (by norm_num) hle_ρ)
  have hfid_zero : ∀ (Φ : Matrix (Fin 3) (Fin 3) ℂ →CP Matrix (Fin 3) (Fin 3) ℂ),
      IsFreeOp F3 F3 Φ → 0 < (Φ (pureState plus01Vec3)).trace.re →
      uhlmannFidelity (((Φ (pureState plus01Vec3)).trace.re)⁻¹ • Φ (pureState plus01Vec3))
        (pureState e2_3) = 0 := by
    intro Φ hΦ htr
    obtain ⟨π, hπ, p, _, _, hΦσ⟩ := (isFreeOp_iff.mp hΦ).2 σ₀ hσ₀_mem
    have hΦρ_psd : (Φ (pureState plus01Vec3)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp
        (map_zero Φ ▸ OrderHomClass.mono Φ isPureState_plus01_3.posSemidef.nonneg)
    have hΦ_le : Φ (pureState plus01Vec3) ≤ (2 * p) • π := by
      have hmono := OrderHomClass.mono Φ hle_ρ
      rw [← Complex.coe_smul (2 : ℝ) σ₀, map_smul, Complex.coe_smul, hΦσ, smul_smul] at hmono
      exact hmono
    have h22 := posSemidef_entry_eq_zero_of_le hΦρ_psd hΦ_le 2 (by simp [hπ.2.2])
    have hnorm_psd := hΦρ_psd.smul (inv_nonneg.mpr htr.le)
    rw [isPureState_e2_3.uhlmannFidelity_right hnorm_psd, e2_3, hermTraceInner_single_right _ 2]
    simp [h22]
  have hinf : infDistillError F3 F3 (pureState plus01Vec3) (pureState e2_3) = 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨Φ, hΦ, hΦ_id⟩ := IsFreeOp.id (F := F3)
      have htr : 0 < (Φ (pureState plus01Vec3)).trace.re := by
        rw [hΦ_id, isPureState_plus01_3.trace, Complex.one_re]; exact zero_lt_one
      rw [infDistillError_def]
      refine iInf_le_of_le Φ (iInf_le_of_le hΦ (iInf_le_of_le htr ?_))
      rw [hfid_zero Φ hΦ htr, sub_zero, ENNReal.ofReal_one]
    · rw [infDistillError_def]
      refine le_iInf fun Φ ↦ le_iInf fun hΦ ↦ le_iInf fun htr ↦ ?_
      rw [hfid_zero Φ hΦ htr, sub_zero, ENNReal.ofReal_one]
  have hmax : ∀ ω : Matrix (Fin 3) (Fin 3) ℂ, ω.IsDensityMatrix →
      robustness F3 ω ≤ robustness F3 (pureState e2_3) := fun _ _ ↦
    robustness_F3_e2_eq_top ▸ le_top
  have hlb0 : distillErrorLowerBound (projRobustness F3 (pureState plus01Vec3))
      (stateOverlap F3 (pureState e2_3)) = 0 := by
    rw [projRobustness_F3_plus01_eq_top, distillErrorLowerBound_top]
  exact ⟨isAffineResourceSet_F3, isPureState_e2_3, pureState_e2_3_notMem_F3,
    robustness_F3_e2_eq_top, hmax, isPureState_plus01_3.isDensityMatrix,
    projRobustness_F3_plus01_eq_top, hrob_le, hrob_le.trans_lt ENNReal.ofReal_lt_top,
    stateOverlap_F3_e2_eq_zero, hlb0, hfid_zero, hinf⟩

end CounterexampleCor13

/-! ### 2. Counterexample to Corollary 15 at Large Noise `ε > 1 - F_F(φ)` -/

section CounterexampleCor15

/-- Counterexample to Corollary 15 (`cor:isotropic_nogo`) when `ε > 1 - stateOverlap F φ`:
on qubit coherence `F = coherenceFreeStates (Fin 2)` with golden pure state `φ = |+⟩⟨+|` and
free state `σ = (1/2) I`, we have `stateOverlap F φ = 1/2`, `robustness F φ = 2`, and at
`ε = 3/4 > 1 - 1/2` the isotropic state `ρ_ε = isotropicState φ σ 2 (3/4)` has fidelity `1/4`
with `φ`, yet freely converts into `σ` which has strictly larger fidelity `1/2 = 1 - 1/2`. -/
theorem counterexample_cor_isotropic_nogo_large_error :
    let F : Set (Matrix (Fin 2) (Fin 2) ℂ) := coherenceFreeStates (Fin 2)
    let φ : Matrix (Fin 2) (Fin 2) ℂ :=
      pureState (WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹])
    let σ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let ρ_ε : Matrix (Fin 2) (Fin 2) ℂ := isotropicState φ σ 2 (3 / 4)
    IsAffineResourceSet F ∧ IsPureState φ ∧ φ ∉ F ∧ σ ∈ F ∧ φ ≤ (2 : ℝ) • σ ∧
      stateOverlap F φ = ENNReal.ofReal (1 / 2) ∧
      robustness F φ = ENNReal.ofReal 2 ∧
      robustness F φ = (stateOverlap F φ)⁻¹ ∧
      ρ_ε.IsDensityMatrix ∧
      uhlmannFidelity ρ_ε φ = 1 / 4 ∧
      uhlmannFidelity σ φ = 1 / 2 ∧
      ProbConvertsTo F F ρ_ε σ ∧
      1 - (1 / 2 : ℝ) ≤ uhlmannFidelity σ φ := by
  dsimp only
  have hρ_dm := isotropicState_isDensityMatrix isPureState_plus.isDensityMatrix
    isDensityMatrix_halfId2 (by norm_num) pureState_plus_le_two_smul_halfId2
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
  have hfid_ρε : uhlmannFidelity (isotropicState (pureState plusVec) halfId2 2 (3 / 4))
      (pureState plusVec) = 1 / 4 := by
    rw [uhlmannFidelity_isotropicState
      (isAffineResourceSet_coherenceFreeStates (Fin 2)).toIsConvexResourceSet.toIsResourceSet.1
      isPureState_plus (by norm_num) (by rw [stateOverlap_coherence_plus, inv_ofReal_half])
      halfId2_mem_coherence pureState_plus_le_two_smul_halfId2 (by norm_num) (by norm_num)]
    norm_num
  have hfid_σ : uhlmannFidelity halfId2 (pureState plusVec) = 1 / 2 := by
    rw [isPureState_plus.uhlmannFidelity_right isDensityMatrix_halfId2.posSemidef,
      Matrix.hermTraceInner_comm, hermTraceInner_plus_of_coherence halfId2_mem_coherence]
  let Φ : Matrix (Fin 2) (Fin 2) ℂ →CP Matrix (Fin 2) (Fin 2) ℂ :=
    measurePrepareCP (1 : Matrix (Fin 2) (Fin 2) ℂ) halfId2
      Matrix.PosSemidef.one isDensityMatrix_halfId2.posSemidef
  have hΦ_free : IsFreeOp (coherenceFreeStates (Fin 2)) (coherenceFreeStates (Fin 2)) Φ :=
    isFreeOp_iff.mpr ⟨(hsAdjoint_one_le_one_iff_trace_le Φ).mp (by
      rw [hsAdjoint_measurePrepareCP, Matrix.mul_one, isDensityMatrix_halfId2.trace, one_smul]),
      fun π hπ ↦ by
        have hπ_dm : π.IsDensityMatrix := (mem_coherenceFreeStates_iff.mp hπ).1
        refine ⟨halfId2, halfId2_mem_coherence, 1, zero_le_one, le_rfl, ?_⟩
        rw [measurePrepareCP_hermitian_apply _ _ _ _ hπ_dm.isHermitian,
          Matrix.hermTraceInner_def, one_mul, hπ_dm.trace, Complex.one_re]⟩
  have hΦ_ρ : Φ (isotropicState (pureState plusVec) halfId2 2 (3 / 4)) = (1 : ℝ) • halfId2 := by
    rw [measurePrepareCP_hermitian_apply _ _ _ _ hρ_dm.isHermitian,
      Matrix.hermTraceInner_def, one_mul, hρ_dm.trace, Complex.one_re]
  have hrob_inv : robustness (coherenceFreeStates (Fin 2)) (pureState plusVec) =
      (stateOverlap (coherenceFreeStates (Fin 2)) (pureState plusVec))⁻¹ := by
    rw [robustness_coherence_plus, stateOverlap_coherence_plus, inv_ofReal_half]
  have hfid_ge : 1 - (1 / 2 : ℝ) ≤ uhlmannFidelity halfId2 (pureState plusVec) := by linarith
  exact ⟨isAffineResourceSet_coherenceFreeStates (Fin 2), isPureState_plus,
    pureState_plus_notMem_coherence, halfId2_mem_coherence, pureState_plus_le_two_smul_halfId2,
    stateOverlap_coherence_plus, robustness_coherence_plus, hrob_inv, hρ_dm, hfid_ρε, hfid_σ,
    probConvertsTo_of_exact hΦ_free zero_lt_one isDensityMatrix_halfId2 hΦ_ρ, hfid_ge⟩

end CounterexampleCor15

/-! ### 3. Counterexample to Literal-Equality Constraint in Affine Trade-off Program -/

section CounterexampleAffEq

/-- Counterexample to the literal equality constraint `⟨W, ρ⟩ = (1 - ε) ⟨Z, ρ⟩` in the affine
approximate probability program `approxProbProgramAffEq` (Theorem 20, `eq:prob_ve_bounds_aff` /
Proposition 21): on qubit coherence with `φ = |+⟩⟨+|`, `ρ = (1/2) I ∈ F`, and `ε = 3/4`, the
identity channel achieves `maxDistillProb F F ρ φ (3/4) = 1`, whereas `approxProbProgramAffEq`
collapses to `0` because `⟨W, ρ⟩ = (1/4) ⟨Z, ρ⟩` and `⟨W, ρ⟩ = (1/2) ⟨Z, ρ⟩` force `⟨Z, ρ⟩ = 0`. -/
theorem counterexample_approxProbProgramAff_eq_constraint :
    let F : Set (Matrix (Fin 2) (Fin 2) ℂ) := coherenceFreeStates (Fin 2)
    let φ : Matrix (Fin 2) (Fin 2) ℂ :=
      pureState (WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹])
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    IsAffineResourceSet F ∧ IsPureState φ ∧ ρ.IsDensityMatrix ∧ ρ.PosDef ∧
      affineOverlap F φ = ENNReal.ofReal (1 / 2) ∧
      (affineOverlap F φ)⁻¹ = ENNReal.ofReal 2 ∧
      maxDistillProb F F ρ φ (3 / 4) = 1 ∧
      approxProbProgramAffEq F ρ (3 / 4) (affineOverlap F φ)⁻¹ = 0 ∧
      approxProbProgramAffEq F ρ (3 / 4) (affineOverlap F φ)⁻¹ <
        maxDistillProb F F ρ φ (3 / 4) := by
  dsimp only
  have hfid : uhlmannFidelity halfId2 (pureState plusVec) = 1 / 2 := by
    rw [isPureState_plus.uhlmannFidelity_right isDensityMatrix_halfId2.posSemidef,
      Matrix.hermTraceInner_comm, hermTraceInner_plus_of_coherence halfId2_mem_coherence]
  have hmaxP : maxDistillProb (coherenceFreeStates (Fin 2)) (coherenceFreeStates (Fin 2))
      halfId2 (pureState plusVec) (3 / 4) = 1 := by
    refine le_antisymm (maxDistillProb_le_one isDensityMatrix_halfId2) ?_
    obtain ⟨Φ, hΦ, hΦ_id⟩ := IsFreeOp.id (F := coherenceFreeStates (Fin 2))
    exact le_maxDistillProb_of_isFreeOp isDensityMatrix_halfId2 zero_le_one hΦ
      isDensityMatrix_halfId2 (by rw [hΦ_id, one_smul]) (by rw [hfid]; norm_num)
  have haffEq : approxProbProgramAffEq (coherenceFreeStates (Fin 2)) halfId2 (3 / 4)
      (affineOverlap (coherenceFreeStates (Fin 2)) (pureState plusVec))⁻¹ = 0 := by
    rw [affineOverlap_coherence_plus, inv_ofReal_half]
    refine le_antisymm ((approxProbProgramAffEq_le_iff).mpr fun W Z hfeas ↦ ?_) ?_
    · obtain ⟨hW0, hWZ, _, hWeq, hF_eq⟩ := isApproxProbAffEqFeasible_iff.mp hfeas
      have hZ_nn : 0 ≤ Matrix.hermTraceInner Z halfId2 :=
        (Matrix.nonneg_iff_posSemidef.mp (hW0.trans hWZ)).hermTraceInner_nonneg
          isDensityMatrix_halfId2.posSemidef
      have hW_nn : 0 ≤ Matrix.hermTraceInner W halfId2 :=
        (Matrix.nonneg_iff_posSemidef.mp hW0).hermTraceInner_nonneg
          isDensityMatrix_halfId2.posSemidef
      have hσ := hF_eq (ENNReal.ofReal_pos.mpr (by norm_num)).ne' halfId2 halfId2_mem_coherence
      rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)] at hσ
      have hW_half : Matrix.hermTraceInner W halfId2 =
          (2 : ℝ)⁻¹ * Matrix.hermTraceInner Z halfId2 :=
        (ENNReal.ofReal_eq_ofReal_iff hW_nn (mul_nonneg (by norm_num) hZ_nn)).mp hσ
      linarith
    · simpa using le_approxProbProgramAffEq_of_feasible (F := coherenceFreeStates (Fin 2))
        (ρ := halfId2) (ε := 3 / 4) (t := ENNReal.ofReal 2) (W := 0) (Z := 0)
        ⟨le_rfl, le_rfl, Matrix.PosSemidef.one.nonneg, by simp, fun _ _ _ ↦ by simp⟩
  have haff_inv : (affineOverlap (coherenceFreeStates (Fin 2)) (pureState plusVec))⁻¹ =
      ENNReal.ofReal 2 := by rw [affineOverlap_coherence_plus, inv_ofReal_half]
  have hlt : approxProbProgramAffEq (coherenceFreeStates (Fin 2)) halfId2 (3 / 4)
      (affineOverlap (coherenceFreeStates (Fin 2)) (pureState plusVec))⁻¹ <
      maxDistillProb (coherenceFreeStates (Fin 2)) (coherenceFreeStates (Fin 2))
        halfId2 (pureState plusVec) (3 / 4) := by linarith
  exact ⟨isAffineResourceSet_coherenceFreeStates (Fin 2), isPureState_plus,
    isDensityMatrix_halfId2, Matrix.PosDef.one.smul (by norm_num),
    affineOverlap_coherence_plus, haff_inv, hmaxP, haffEq, hlt⟩

end CounterexampleAffEq

/-! ### 4. Counterexample to Theorem 20 Golden-State Equality at Infinite Robustness -/

section CounterexampleThm19Inf

private def F1 : Set (Matrix (Fin 2) (Fin 2) ℂ) := {pureState e0_2}

private lemma isPureState_e0_2 : IsPureState (pureState e0_2) := ⟨e0_2, by simp [e0_2], rfl⟩

private lemma isAffineResourceSet_F1 : IsAffineResourceSet F1 :=
  isAffineResourceSet_singleton isPureState_e0_2.isDensityMatrix

private lemma pureState_plus_notMem_F1 : pureState plusVec ∉ F1 := fun hmem ↦ by
  have h11 := congrFun (congrFun (Set.mem_singleton_iff.mp hmem) 1) 1
  rw [pureState_plusVec_apply] at h11
  simp [pureState_apply, e0_2, EuclideanSpace.single] at h11

private lemma hermTraceInner_plus_e0_2 :
    Matrix.hermTraceInner (pureState plusVec) (pureState e0_2) = 1 / 2 := by
  rw [e0_2, hermTraceInner_single_right _ 0, pureState_plusVec_apply]; norm_num

private lemma robustness_F1_plus_eq_top : robustness F1 (pureState plusVec) = ⊤ := by
  rw [eq_top_iff, le_robustness_iff]; intro σ hσ
  rcases Set.mem_singleton_iff.mp hσ with rfl
  rw [le_rMax_iff]; intro c _ hle
  have h11 := posSemidef_entry_eq_zero_of_le isPureState_plus.posSemidef hle 1
    (by simp [pureState_apply, e0_2, EuclideanSpace.single])
  rw [pureState_plusVec_apply] at h11; norm_num at h11

private lemma stdRobustness_F1_plus_eq_top : stdRobustness F1 (pureState plusVec) = ⊤ :=
  eq_top_iff.mpr (robustness_F1_plus_eq_top ▸
    robustness_le_stdRobustness isAffineResourceSet_F1.toIsConvexResourceSet.toIsResourceSet.1 _)

private lemma stateOverlap_F1_plus :
    stateOverlap F1 (pureState plusVec) = ENNReal.ofReal (1 / 2) := by
  rw [stateOverlap_pureState F1 isPureState_plus]; simp [F1, hermTraceInner_plus_e0_2]

private lemma affineOverlap_F1_plus :
    affineOverlap F1 (pureState plusVec) = ENNReal.ofReal (1 / 2) :=
  affineOverlap_eq_of_forall_eq ⟨pureState e0_2, Set.mem_singleton _⟩ (pureState plusVec) (1 / 2)
    fun σ hσ ↦ by
      rcases Set.mem_singleton_iff.mp hσ with rfl
      rw [isPureState_plus.suppProj_eq]; exact hermTraceInner_plus_e0_2

/-- Counterexample to the Theorem 20 golden-state equality (`thm:prob_ve_bounds`) when
`robustness F φ = ⊤`: on the affine singleton resource theory `F = {|0⟩⟨0|}` with target
`φ = |+⟩⟨+|` and input `ρ = |0⟩⟨0|`, `φ` maximizes `robustness F`, satisfies
`robustness F φ = stdRobustness F φ = ⊤` and `stateOverlap F φ = affineOverlap F φ = 1/2`, yet
`1 - minDistillError F F ρ φ 1 = 1/2 = fidelityProgram F ρ 1 (stateOverlap F φ)⁻¹` while
`fidelityProgram F ρ 1 (stdRobustness F φ) = 0 ≠ 1/2`. -/
theorem counterexample_thm_prob_ve_bounds_golden_infinite_robustness :
    let F : Set (Matrix (Fin 2) (Fin 2) ℂ) := {pureState (EuclideanSpace.single (0 : Fin 2) 1)}
    let φ : Matrix (Fin 2) (Fin 2) ℂ :=
      pureState (WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹])
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := pureState (EuclideanSpace.single (0 : Fin 2) 1)
    IsAffineResourceSet F ∧ IsPureState φ ∧ φ ∉ F ∧ ρ.IsDensityMatrix ∧
      robustness F φ = ⊤ ∧ stdRobustness F φ = ⊤ ∧
      robustness F φ = stdRobustness F φ ∧
      (∀ ω : Matrix (Fin 2) (Fin 2) ℂ, ω.IsDensityMatrix → robustness F ω ≤ robustness F φ) ∧
      stateOverlap F φ = ENNReal.ofReal (1 / 2) ∧
      affineOverlap F φ = ENNReal.ofReal (1 / 2) ∧
      stateOverlap F φ = affineOverlap F φ ∧
      1 - minDistillError F F ρ φ 1 = 1 / 2 ∧
      fidelityProgram F ρ 1 (stateOverlap F φ)⁻¹ = 1 / 2 ∧
      fidelityProgram F ρ 1 (stdRobustness F φ) = 0 ∧
      fidelityProgram F ρ 1 (stdRobustness F φ) ≠ 1 - minDistillError F F ρ φ 1 := by
  dsimp only
  have he0_re : (pureState e0_2).trace.re = 1 := isPureState_e0_2.isDensityMatrix.re_trace
  have hfid_e0 : uhlmannFidelity (pureState e0_2) (pureState plusVec) = 1 / 2 := by
    rw [isPureState_plus.uhlmannFidelity_right isPureState_e0_2.posSemidef,
      Matrix.hermTraceInner_comm, hermTraceInner_plus_e0_2]
  have hminE : 1 - minDistillError F1 F1 (pureState e0_2) (pureState plusVec) 1 = 1 / 2 := by
    have hge : 1 / 2 ≤ minDistillError F1 F1 (pureState e0_2) (pureState plusVec) 1 := by
      rw [le_minDistillError_iff isAffineResourceSet_F1.toIsConvexResourceSet.toIsResourceSet
        isAffineResourceSet_F1.toIsConvexResourceSet.toIsResourceSet
        ⟨pureState e0_2, Set.mem_singleton _⟩ isPureState_e0_2.isDensityMatrix zero_le_one le_rfl]
      intro ε _ _ ⟨Φ, hΦ, τ, hτ, hΦρ, hfid⟩
      obtain ⟨π, hπ, p, _, _, hΦe0⟩ := (isFreeOp_iff.mp hΦ).2 (pureState e0_2) (Set.mem_singleton _)
      rcases Set.mem_singleton_iff.mp hπ with rfl
      have hτ_re : τ.trace.re = 1 := hτ.re_trace
      have htr : p = 1 := by
        have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X.trace.re) (hΦe0.symm.trans hΦρ)
        simp only [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul] at h
        rw [he0_re, hτ_re] at h; linarith
      have hτ_eq : τ = pureState e0_2 := by simpa [htr] using hΦρ.symm.trans hΦe0
      rw [hτ_eq, hfid_e0] at hfid; linarith
    have hle : minDistillError F1 F1 (pureState e0_2) (pureState plusVec) 1 ≤ 1 / 2 := by
      obtain ⟨Φ, hΦ, hΦ_id⟩ := IsFreeOp.id (F := F1)
      exact minDistillError_le_of_isFreeOp (by norm_num) (by norm_num) hΦ
        isPureState_e0_2.isDensityMatrix (by rw [hΦ_id, one_smul]) (by rw [hfid_e0]; norm_num)
    linarith
  have hfp_inv : fidelityProgram F1 (pureState e0_2) 1
      (stateOverlap F1 (pureState plusVec))⁻¹ = 1 / 2 := by
    rw [stateOverlap_F1_plus, inv_ofReal_half]
    refine le_antisymm ?_ ?_
    · rw [fidelityProgram_le_iff (by norm_num)]
      intro W Z hfeas
      obtain ⟨_, _, _, hZ_eq, hF_le⟩ := isFidelityProgramFeasible_iff.mp hfeas
      have hσ := hF_le (pureState e0_2) (Set.mem_singleton _)
      rw [hZ_eq, ENNReal.ofReal_one, mul_one,
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)] at hσ
      have hle := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hσ
      rw [div_one]; norm_num at hle ⊢; exact hle
    · have hfeas : IsFidelityProgramFeasible F1 (pureState e0_2) 1 (ENNReal.ofReal 2)
          ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 := by
        refine isFidelityProgramFeasible_iff.mpr ⟨(Matrix.PosSemidef.one.smul (by norm_num)).nonneg,
          ?_, le_rfl, ?_, fun σ hσ ↦ ?_⟩
        · rw [Matrix.le_iff, show (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 / 2 : ℝ) • 1 =
            (1 / 2 : ℝ) • 1 by
              ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> norm_num]
          exact Matrix.PosSemidef.one.smul (by norm_num)
        · rw [Matrix.hermTraceInner_def, one_mul, he0_re]
        · rcases Set.mem_singleton_iff.mp hσ with rfl
          rw [Matrix.hermTraceInner_smul_left, Matrix.hermTraceInner_def, one_mul, he0_re,
            mul_one, ENNReal.ofReal_one, mul_one,
            ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
          norm_num
      have hle := le_fidelityProgram_of_feasible hfeas
      rw [Matrix.hermTraceInner_smul_left, Matrix.hermTraceInner_def, one_mul, he0_re,
        mul_one, div_one] at hle
      exact hle
  have hfp_top : fidelityProgram F1 (pureState e0_2) 1
      (stdRobustness F1 (pureState plusVec)) = 0 := by
    rw [stdRobustness_F1_plus_eq_top]
    refine le_antisymm ((fidelityProgram_le_iff le_rfl).mpr fun W Z hfeas ↦ ?_)
      (fidelityProgram_nonneg isPureState_e0_2.posSemidef zero_le_one)
    have hσ := (isFidelityProgramFeasible_iff.mp hfeas).2.2.2.2
      (pureState e0_2) (Set.mem_singleton _)
    rw [ENNReal.inv_top, zero_mul, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hσ
    rw [div_one]; exact hσ
  have hrob_eq_std : robustness F1 (pureState plusVec) = stdRobustness F1 (pureState plusVec) :=
    robustness_F1_plus_eq_top.trans stdRobustness_F1_plus_eq_top.symm
  have hmax : ∀ ω : Matrix (Fin 2) (Fin 2) ℂ, ω.IsDensityMatrix →
      robustness F1 ω ≤ robustness F1 (pureState plusVec) := fun _ _ ↦
    robustness_F1_plus_eq_top ▸ le_top
  have hov_eq : stateOverlap F1 (pureState plusVec) = affineOverlap F1 (pureState plusVec) :=
    stateOverlap_F1_plus.trans affineOverlap_F1_plus.symm
  have hne : fidelityProgram F1 (pureState e0_2) 1 (stdRobustness F1 (pureState plusVec)) ≠
      1 - minDistillError F1 F1 (pureState e0_2) (pureState plusVec) 1 := by linarith
  exact ⟨isAffineResourceSet_F1, isPureState_plus, pureState_plus_notMem_F1,
    isPureState_e0_2.isDensityMatrix, robustness_F1_plus_eq_top, stdRobustness_F1_plus_eq_top,
    hrob_eq_std, hmax, stateOverlap_F1_plus, affineOverlap_F1_plus, hov_eq,
    hminE, hfp_inv, hfp_top, hne⟩

end CounterexampleThm19Inf

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

private def noisyPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  (3 / 4 : ℝ) • pureState plusVec + (1 / 4 : ℝ) • halfId2

private lemma noisyPlus_eq_isotropic :
    noisyPlus = isotropicState (pureState plusVec) halfId2 2 (1 / 8) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [noisyPlus, isotropicState_def, halfId2, Complex.real_smul] <;> ring

private lemma isDensityMatrix_noisyPlus : noisyPlus.IsDensityMatrix := by
  rw [noisyPlus_eq_isotropic]
  exact isotropicState_isDensityMatrix isPureState_plus.isDensityMatrix isDensityMatrix_halfId2
    (by norm_num) pureState_plus_le_two_smul_halfId2 (by norm_num) (by norm_num)

private lemma projRobustness_coherence_noisyPlus :
    projRobustness (coherenceFreeStates (Fin 2)) noisyPlus = ENNReal.ofReal 7 := by
  have hρ_dm := isDensityMatrix_noisyPlus
  refine le_antisymm ?_ ?_
  · refine (projRobustness_le_mul halfId2_mem_coherence).trans ?_
    have h1 : rMax noisyPlus halfId2 ≤ ENNReal.ofReal (7 / 4) := by
      refine rMax_le_of_le (by norm_num) (Matrix.le_iff.mpr ?_)
      let minusVec : EuclideanSpace ℂ (Fin 2) :=
        WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, -((Real.sqrt 2 : ℂ)⁻¹)]
      have heq : (7 / 4 : ℝ) • halfId2 - noisyPlus = (3 / 4 : ℝ) • pureState minusVec := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [noisyPlus, halfId2, pureState_apply, plusVec, minusVec, Complex.real_smul,
            inv_sqrt_two_mul_self] <;> norm_num
      exact heq ▸ (pureState_posSemidef minusVec).smul (by norm_num)
    have h2 : rMax halfId2 noisyPlus ≤ ENNReal.ofReal 4 := by
      refine rMax_le_of_le (by norm_num) (Matrix.le_iff.mpr ?_)
      have heq : (4 : ℝ) • noisyPlus - halfId2 = (3 : ℝ) • pureState plusVec := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [noisyPlus, halfId2, Complex.real_smul] <;> ring
      exact heq ▸ isPureState_plus.posSemidef.smul (by norm_num)
    calc rMax noisyPlus halfId2 * rMax halfId2 noisyPlus
        ≤ ENNReal.ofReal (7 / 4) * ENNReal.ofReal 4 := mul_le_mul' h1 h2
      _ = ENNReal.ofReal 7 := by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  · have hlow := probDistill_error_lower_bound
      (isAffineResourceSet_coherenceFreeStates (Fin 2)).toIsConvexResourceSet.toIsResourceSet
      (isAffineResourceSet_coherenceFreeStates (Fin 2)).toIsConvexResourceSet.toIsResourceSet
      hρ_dm hρ_dm isPureState_plus pureState_plus_notMem_coherence (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (probConvertsTo_refl _ hρ_dm) (by
        rw [noisyPlus_eq_isotropic, uhlmannFidelity_isotropicState
          (isAffineResourceSet_coherenceFreeStates (Fin 2)).toIsConvexResourceSet.toIsResourceSet.1
          isPureState_plus (by norm_num) (by rw [stateOverlap_coherence_plus, inv_ofReal_half])
          halfId2_mem_coherence pureState_plus_le_two_smul_halfId2 (by norm_num) (by norm_num)])
    rw [stateOverlap_coherence_plus,
      distillErrorLowerBound_of_pos (ENNReal.ofReal_pos.mpr (by norm_num))] at hlow
    have hcoeff : ENNReal.ofReal (1 / 2 : ℝ) / (1 - ENNReal.ofReal (1 / 2 : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num),
        ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)]
      norm_num
    rw [hcoeff, one_mul] at hlow
    have hinv : (ENNReal.ofReal (1 / 8 : ℝ))⁻¹ ≤
        projRobustness (coherenceFreeStates (Fin 2)) noisyPlus + 1 := by
      simpa only [inv_inv] using ENNReal.inv_le_inv.mpr hlow
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at hinv
    have h8 : ENNReal.ofReal (7 : ℝ) + 1 = ENNReal.ofReal ((1 / 8 : ℝ)⁻¹) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) zero_le_one]; norm_num
    rw [← h8] at hinv
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hinv

/-- Intended-domain non-vacuity witness on qubit coherence (`Fin 2`): the maximally coherent state
`φ = |+⟩⟨+|` jointly satisfies every hypothesis of Corollary 13 (`infDistillError_eq_of_isMax`),
Corollary 15 (`isotropicState_not_probConvertsTo_higher_fidelity` at `ε = 1/4`), and Theorem 20
(`distill_tradeoff_eq_of_isMax_affineOverlap`), and on the noisy state
`ρ = (3/4) φ + (1/4) (I/2)` explicitly evaluates `infDistillError = distillErrorLowerBound = 1/8`.
-/
theorem nonvacuity_coherence_golden_state :
    let F : Set (Matrix (Fin 2) (Fin 2) ℂ) := coherenceFreeStates (Fin 2)
    let φ : Matrix (Fin 2) (Fin 2) ℂ :=
      pureState (WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹])
    let σ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := (3 / 4 : ℝ) • φ + (1 / 4 : ℝ) • σ
    IsAffineResourceSet F ∧ IsPureState φ ∧ φ ∉ F ∧ σ ∈ F ∧ φ ≤ (2 : ℝ) • σ ∧
      robustness F φ < ⊤ ∧
      robustness F φ = ENNReal.ofReal 2 ∧
      stateOverlap F φ = ENNReal.ofReal (1 / 2) ∧
      affineOverlap F φ = ENNReal.ofReal (1 / 2) ∧
      (∀ ω : Matrix (Fin 2) (Fin 2) ℂ, ω.IsDensityMatrix → robustness F ω ≤ robustness F φ) ∧
      ρ.IsDensityMatrix ∧
      projRobustness F ρ = ENNReal.ofReal 7 ∧
      infDistillError F F ρ φ = distillErrorLowerBound (projRobustness F ρ) (stateOverlap F φ) ∧
      infDistillError F F ρ φ = ENNReal.ofReal (1 / 8) ∧
      (¬ ∃ τ : Matrix (Fin 2) (Fin 2) ℂ,
        τ.IsDensityMatrix ∧ ProbConvertsTo F F (isotropicState φ σ 2 (1 / 4)) τ ∧
          1 - (1 / 8 : ℝ) ≤ uhlmannFidelity τ φ) ∧
      (maxDistillProb F F ρ φ (1 / 4) =
          approxProbProgramAff F ρ (1 / 4) (affineOverlap F φ)⁻¹ ∧
        1 - minDistillError F F ρ φ (1 / 2) =
          fidelityProgramAff F ρ (1 / 2) (affineOverlap F φ)⁻¹) := by
  dsimp only
  have haff := isAffineResourceSet_coherenceFreeStates (Fin 2)
  have hconv := haff.toIsConvexResourceSet
  have hres := hconv.toIsResourceSet
  have hrob_lt : robustness (coherenceFreeStates (Fin 2)) (pureState plusVec) < ⊤ := by
    rw [robustness_coherence_plus]; exact ENNReal.ofReal_lt_top
  have hmax : ∀ ω : Matrix (Fin 2) (Fin 2) ℂ, ω.IsDensityMatrix →
      robustness (coherenceFreeStates (Fin 2)) ω ≤
        robustness (coherenceFreeStates (Fin 2)) (pureState plusVec) := fun ω hω ↦ by
    rw [robustness_coherence_plus]; exact robustness_coherence_le_two hω
  have hinf_eq := infDistillError_eq_of_isMax hconv hconv isDensityMatrix_noisyPlus
    isPureState_plus hrob_lt pureState_plus_notMem_coherence hmax (Or.inl haff)
  have hlb_val : distillErrorLowerBound (projRobustness (coherenceFreeStates (Fin 2)) noisyPlus)
      (stateOverlap (coherenceFreeStates (Fin 2)) (pureState plusVec)) =
      ENNReal.ofReal (1 / 8) := by
    rw [projRobustness_coherence_noisyPlus, stateOverlap_coherence_plus,
      distillErrorLowerBound_of_lt_top ENNReal.ofReal_lt_top]
    have hcoeff : ENNReal.ofReal (1 / 2 : ℝ) / (1 - ENNReal.ofReal (1 / 2 : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num),
        ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)]
      norm_num
    rw [hcoeff, one_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) zero_le_one,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 7 + 1)]
    norm_num
  have hnogo := isotropicState_not_probConvertsTo_higher_fidelity hres isPureState_plus
    pureState_plus_notMem_coherence (lam := 2) (by norm_num) robustness_coherence_plus
    (by rw [robustness_coherence_plus, stateOverlap_coherence_plus, inv_ofReal_half])
    halfId2_mem_coherence pureState_plus_le_two_smul_halfId2 (ε := 1 / 4) (ε' := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htrade := distill_tradeoff_eq_of_isMax_affineOverlap hres hconv
    ⟨halfId2, halfId2_mem_coherence⟩ isDensityMatrix_noisyPlus isPureState_plus hrob_lt hmax
    (by rw [stateOverlap_coherence_plus, affineOverlap_coherence_plus])
    (ε := 1 / 4) (p := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨haff, isPureState_plus, pureState_plus_notMem_coherence, halfId2_mem_coherence,
    pureState_plus_le_two_smul_halfId2, hrob_lt, robustness_coherence_plus,
    stateOverlap_coherence_plus, affineOverlap_coherence_plus, hmax, isDensityMatrix_noisyPlus,
    projRobustness_coherence_noisyPlus, hinf_eq, hinf_eq.trans hlb_val, hnogo,
    ⟨htrade.1, htrade.2.2.1⟩⟩

private lemma norm_bellVec : ‖bellVec‖ = 1 := by
  have hsq : ‖bellVec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp [bellVec, Fin.sum_univ_two]; norm_num
  nlinarith [norm_nonneg bellVec]

private lemma isPureState_bell : IsPureState (pureState bellVec) := ⟨bellVec, norm_bellVec, rfl⟩

/-- Intended-domain non-vacuity witness on two-qubit PPT entanglement (`Fin 2 × Fin 2`):
`pptFreeStates (Fin 2) (Fin 2)` is a nonempty convex resource set (containing the maximally mixed
state `(1/4) I`), and the Bell state `(|00⟩ + |11⟩) / √2` is a pure state lying outside
`pptFreeStates (Fin 2) (Fin 2)` because its partial transpose has quadratic form `-1/2 < 0` on
`(|01⟩ - |10⟩) / √2` (equivalently `-1 < 0` on `|01⟩ - |10⟩`). -/
theorem nonvacuity_ppt_entanglement_resource :
    let F : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := pptFreeStates (Fin 2) (Fin 2)
    let bellState : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      pureState (WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦
        if p.1 = p.2 then (Real.sqrt 2 : ℂ)⁻¹ else 0)
    IsConvexResourceSet F ∧ F.Nonempty ∧ IsPureState bellState ∧ bellState ∉ F := by
  dsimp only
  have hne : (pptFreeStates (Fin 2) (Fin 2)).Nonempty := by
    let ω₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      (1 / 4 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    have hω₀_dm : ω₀.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
      ⟨Matrix.PosSemidef.one.smul (by norm_num), by simp [ω₀, Complex.real_smul, Matrix.trace]⟩
    have hpt : partialTranspose ω₀ = ω₀ := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
        simp [ω₀, partialTranspose_apply]
    exact ⟨ω₀, mem_pptFreeStates_iff.mpr ⟨hω₀_dm, by rw [hpt]; exact hω₀_dm.posSemidef⟩⟩
  have hnot : pureState bellVec ∉ pptFreeStates (Fin 2) (Fin 2) := fun hmem ↦ by
    let v : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
    have hnn := (mem_pptFreeStates_iff.mp hmem).2.dotProduct_mulVec_nonneg v
    have hval : star v ⬝ᵥ (partialTranspose (pureState bellVec)).mulVec v = -(1 : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        Pi.star_apply, partialTranspose_apply, pureState_apply, bellVec, v]
      simp [inv_sqrt_two_mul_self]
      norm_num
    rw [hval] at hnn
    have hre := (Complex.nonneg_iff.mp hnn).1
    norm_num at hre
  exact ⟨isConvexResourceSet_pptFreeStates (Fin 2) (Fin 2), hne, isPureState_bell, hnot⟩

end NonVacuity

end Papers.arxiv_2112_11321
