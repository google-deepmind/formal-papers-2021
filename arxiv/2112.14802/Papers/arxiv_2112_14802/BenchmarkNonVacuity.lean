module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Pham, Christopher Hoyle,
   "Reliability-based topology optimization under random-field material model",
   arXiv:2112.14802v1, https://arxiv.org/abs/2112.14802. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14802.Benchmarks

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Full-Scale Coupled Plane-Stress `Q_1` MBB and L-Shaped Benchmark Non-Vacuity

Full-scale Section 4 coupled vector 2D plane-stress `Q_1` non-vacuity and Section 5 monotonicity
instantiations for Pham and Hoyle (`arXiv:2112.14802v1`) on:
- the `60 × 20` MBB symmetry half-domain (`mbbHalfQ1Mesh`, `1200` elements) and mirrored
  `120 × 20` full MBB beam (`mbbFullQ1Mesh`, `2400` elements), together with the Section 5
  spatially varying KL Gaussian DTO bound
  (`P_f ≥ 1 / 2`, `dto_nonStrictFailureProb_ge_one_half_of_symm`);
- the `60 × 60` L-shaped beam (`lShapeFullQ1Mesh`, `3600` elements, `2700` active / `900` void)
  with passive void-quadrant pinning (`pinLShapeVoid`).

## Main declarations

- `benchmark_mbbHalf_nonvacuity`: Full `60 × 20` MBB coupled plane-stress non-vacuity, full
  `120 × 20` mirrored equilibrium and volume-fraction invariance, Section 5 monotonicity, and
  spatially varying KL Gaussian DTO failure probability bound `1 / 2 ≤ P_f`.
- `benchmark_lShape_nonvacuity`: Full `60 × 60` L-shaped coupled plane-stress non-vacuity with
  void-pinned solid active design `pinLShapeVoid (fun _ ↦ 1)`, achievable volume-fraction bounds,
  and Section 5 monotonicity.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_14802

open Matrix MeasureTheory PaperLib ProbabilityTheory Set
open scoped BigOperators MatrixOrder

private lemma equilibriumDisp_const_scale_local {Elem Dof : Type*} [Fintype Elem] [Fintype Dof]
    [DecidableEq Dof] (M : ElasticMesh Elem Dof) {p ρc Ec : ℝ}
    (hρ : 0 < ρc) (hE : 0 < Ec) (f : Dof → ℝ) :
    equilibriumDisp M p (fun _ ↦ ρc) (fun _ ↦ Ec) f =
      (simpModulus ρc Ec p)⁻¹ • ((∑ e, M.unitStiffness e)⁻¹ *ᵥ f) := by
  have hunit : IsUnit (∑ e, M.unitStiffness e).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp M.sum_unitStiffness_posDef.isUnit
  have hinv : (simpModulus ρc Ec p • ∑ e, M.unitStiffness e)⁻¹ =
      (simpModulus ρc Ec p)⁻¹ • (∑ e, M.unitStiffness e)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (simpModulus_pos (p := p) hρ hE).ne', one_smul,
      Matrix.mul_nonsing_inv _ hunit]
  have hK : assembledStiffness M p (fun _ ↦ ρc) (fun _ ↦ Ec) =
      simpModulus ρc Ec p • ∑ e, M.unitStiffness e := by
    rw [assembledStiffness_def, ← Finset.smul_sum]
  rw [equilibriumDisp_def, hK, hinv, Matrix.smul_mulVec]

/-- Full-scale `60 × 20` MBB symmetry half-domain (`mbbHalfQ1Mesh`, `1200` elements) and mirrored
`120 × 20` full-domain (`mbbFullQ1Mesh`, `2400` elements) coupled plane-stress `Q_1` non-vacuity
theorem:
1. Nontrivial orthogonal Fredholm cosine modes `(lam, modes)` and KL Gaussian coordinates;
2. Non-constant admissible half-domain density `ρ` and its horizontally mirrored lift
   `mirrorMbbDensity ρ` with invariant `volumeFraction` and unique equilibrium on both meshes;
3. Non-vacuity of all 4 DTO and 12 RBTO feasible sets vs. void infeasibility, plus Section 5
   monotonicity trends (`optimalRbtoVolume` nondecreasing in `β` and nonincreasing in `b`);
4. Section 5 spatially varying KL Gaussian DTO bound (`1 / 2 ≤ P[u_0 - u ≤ 0]` and
   `P[0 < u_0 - u] ≤ P[u_0 - u < 0]`) for every DTO mean modulus `k ∈ Fin 4`. -/
theorem benchmark_mbbHalf_nonvacuity :
    let M := mbbHalfQ1Mesh
    let M_full := mbbFullQ1Mesh
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 1
    let dof₀ : FreeGridDof 60 20 (mbbHalfFixed 60 20) := ⟨((0, 20), 1), by decide⟩
    let f : FreeGridDof 60 20 (mbbHalfFixed 60 20) → ℝ := Pi.single dof₀ 1
    let dofIdx : Fin 1 → FreeGridDof 60 20 (mbbHalfFixed 60 20) := fun _ ↦ dof₀
    let dof₀_full : FreeGridDof 120 20 (mbbFullFixed 120 20) := ⟨((60, 20), 1), by decide⟩
    let f_full : FreeGridDof 120 20 (mbbFullFixed 120 20) → ℝ := Pi.single dof₀_full 1
    let ρ : MbbHalfElem → ℝ := fun e ↦ if e = (0, 0) then 1 / 2 else 1
    let ρ_void : MbbHalfElem → ℝ := fun _ ↦ benchMinDensity
    let u0 : Fin 1 → ℝ :=
      fun _ ↦ equilibriumDisp M benchSimpPenalty (fun _ ↦ 1 / 2) (fun _ ↦ 1) f dof₀
    ∃ (lam : Fin 2 → ℝ) (modes : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
      let E : Fin 4 → EuclideanSpace ℝ (Fin 2) → MbbHalfElem → ℝ :=
        fun k ω e ↦ benchUniformModulusField id lam modes mbbHalfCenter
          (benchUniformBounds k).1 (benchUniformBounds k).2 ω e
      let E_full : Fin 4 → EuclideanSpace ℝ (Fin 2) → MbbFullElem → ℝ :=
        fun k ω e ↦ benchUniformModulusField id lam modes mbbFullCenter
          (benchUniformBounds k).1 (benchUniformBounds k).2 ω e
      (∀ i, 0 < lam i) ∧ lam 0 ≠ lam 1 ∧
      (∀ i, modes i (WithLp.toLp 2 ![3 / 2, 3 / 2]) = 1) ∧
      (∫ x₁ in (0 : ℝ)..3, ∫ x₂ in (0 : ℝ)..3,
        modes 0 (WithLp.toLp 2 ![x₁, x₂]) * modes 1 (WithLp.toLp 2 ![x₁, x₂]) = 0) ∧
      (∀ (i : Fin 2) (s : EuclideanSpace ℝ (Fin 2)),
        s 0 ∈ Set.Icc (0 : ℝ) 3 → s 1 ∈ Set.Icc (0 : ℝ) 3 →
        ∫ x₁ in (0 : ℝ)..3, ∫ x₂ in (0 : ℝ)..3,
          expCov2D benchCorrLength benchCorrLength s (WithLp.toLp 2 ![x₁, x₂]) *
            modes i (WithLp.toLp 2 ![x₁, x₂]) = lam i * modes i s) ∧
      (0 < u0 0) ∧
      (IsAdmissibleDensity benchMinDensity ρ ∧ ρ (0, 0) ≠ ρ (59, 19)) ∧
      IsAdmissibleDensity benchMinDensity (mirrorMbbDensity ρ) ∧
      volumeFraction M_full (mirrorMbbDensity ρ) = volumeFraction M ρ ∧
      (∀ k ω, (assembledStiffness M benchSimpPenalty ρ (E k ω)).PosDef ∧
        ∃! u, assembledStiffness M benchSimpPenalty ρ (E k ω) *ᵥ u = f) ∧
      (∀ k ω,
        (assembledStiffness M_full benchSimpPenalty (mirrorMbbDensity ρ) (E_full k ω)).PosDef ∧
        ∃! u,
          assembledStiffness M_full benchSimpPenalty (mirrorMbbDensity ρ) (E_full k ω) *ᵥ u =
            f_full) ∧
      (∀ k : Fin 4,
        IsDtoFeasible M benchSimpPenalty benchMinDensity
          (fun _ ↦ benchDtoMeanModuli k) f dofIdx u0 ρ ∧
        ¬ IsDtoFeasible M benchSimpPenalty benchMinDensity
          (fun _ ↦ benchDtoMeanModuli k) f dofIdx u0 ρ_void) ∧
      (∀ (i : Fin 3) (k : Fin 4),
        IsRbtoRiaFeasible M P benchSimpPenalty benchMinDensity
          (E k) f dofIdx u0 (fun _ ↦ targetFailureProb (benchReliabilityTargets i)) ρ ∧
        ¬ IsRbtoRiaFeasible M P benchSimpPenalty benchMinDensity
          (E k) f dofIdx u0 (fun _ ↦ targetFailureProb (benchReliabilityTargets i)) ρ_void) ∧
      (∀ (k : Fin 4) {i₁ i₂ : Fin 3}, i₁ ≤ i₂ →
        optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k) f dofIdx u0
          (fun _ ↦ targetFailureProb (benchReliabilityTargets i₁)) ≤
        optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k) f dofIdx u0
          (fun _ ↦ targetFailureProb (benchReliabilityTargets i₂))) ∧
      (∀ (i : Fin 3) {k₁ k₂ : Fin 4}, k₁ ≤ k₂ →
        optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k₂) f dofIdx u0
          (fun _ ↦ targetFailureProb (benchReliabilityTargets i)) ≤
        optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k₁) f dofIdx u0
          (fun _ ↦ targetFailureProb (benchReliabilityTargets i))) ∧
      (∀ k : Fin 4,
        let u0_dto :=
          equilibriumDisp M benchSimpPenalty ρ (fun _ ↦ benchDtoMeanModuli k) f dof₀
        P.real {ω | 0 < dispLimitState M benchSimpPenalty u0_dto dof₀ f ρ (E k ω)} ≤
          P.real {ω | dispLimitState M benchSimpPenalty u0_dto dof₀ f ρ (E k ω) < 0} ∧
        1 / 2 ≤
          P.real {ω | dispLimitState M benchSimpPenalty u0_dto dof₀ f ρ (E k ω) ≤ 0}) := by
  obtain ⟨lam, modes, hlam_pos, hlam_ne, hmodes_norm, hmodes_orth, hmodes_eig⟩ :=
    exists_benchExpCov2D_eigenmodes
  refine ⟨lam, modes, hlam_pos, hlam_ne, hmodes_norm, hmodes_orth, hmodes_eig, ?_⟩
  let M := mbbHalfQ1Mesh
  let M_full := mbbFullQ1Mesh
  let P : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 1
  let dof₀ : FreeGridDof 60 20 (mbbHalfFixed 60 20) := ⟨((0, 20), 1), by decide⟩
  let f : FreeGridDof 60 20 (mbbHalfFixed 60 20) → ℝ := Pi.single dof₀ 1
  let dof₀_full : FreeGridDof 120 20 (mbbFullFixed 120 20) := ⟨((60, 20), 1), by decide⟩
  let f_full : FreeGridDof 120 20 (mbbFullFixed 120 20) → ℝ := Pi.single dof₀_full 1
  let ρ : MbbHalfElem → ℝ := fun e ↦ if e = (0, 0) then 1 / 2 else 1
  let u0_val : ℝ := equilibriumDisp M benchSimpPenalty (fun _ ↦ 1 / 2) (fun _ ↦ 1) f dof₀
  let E : Fin 4 → EuclideanSpace ℝ (Fin 2) → MbbHalfElem → ℝ :=
    fun k ω e ↦ benchUniformModulusField id lam modes mbbHalfCenter
      (benchUniformBounds k).1 (benchUniformBounds k).2 ω e
  let E_full : Fin 4 → EuclideanSpace ℝ (Fin 2) → MbbFullElem → ℝ :=
    fun k ω e ↦ benchUniformModulusField id lam modes mbbFullCenter
      (benchUniformBounds k).1 (benchUniformBounds k).2 ω e
  have hp_nonneg : (0 : ℝ) ≤ benchSimpPenalty := by rw [benchSimpPenalty_def]; norm_num
  have hρmin_pos : (0 : ℝ) < benchMinDensity := by rw [benchMinDensity_def]; norm_num
  have hρ_half : ∀ e, 1 / 2 ≤ ρ e := fun e ↦ by dsimp [ρ]; split_ifs <;> norm_num
  have hρ_adm : IsAdmissibleDensity benchMinDensity ρ := by
    rw [isAdmissibleDensity_iff]; intro e; dsimp [ρ]; rw [benchMinDensity_def]
    split_ifs <;> constructor <;> norm_num
  have hρ_lo : ∀ e, benchMinDensity ≤ ρ e := fun e ↦
    ((isAdmissibleDensity_iff benchMinDensity ρ).mp hρ_adm e).1
  have hρ_ne : ρ (0, 0) ≠ ρ (59, 19) := by simp [ρ]
  have hρ_full_adm := isAdmissibleDensity_mirrorMbbDensity_bench hρ_adm
  have hρ_full_lo : ∀ e, benchMinDensity ≤ mirrorMbbDensity ρ e := fun e ↦
    ((isAdmissibleDensity_iff benchMinDensity (mirrorMbbDensity ρ)).mp hρ_full_adm e).1
  have hE_ge_one : ∀ k ω e, 1 ≤ E k ω e := fun k ω e ↦ by
    dsimp only [E]; simpa only [benchUniformBounds_fst_eq_one k] using
      (benchUniformModulusField_mem_Icc id lam modes mbbHalfCenter
        (benchUniformBounds_pos_lt k).2.le ω e).1
  have hE_full_ge_one : ∀ k ω e, 1 ≤ E_full k ω e := fun k ω e ↦ by
    dsimp only [E_full]; simpa only [benchUniformBounds_fst_eq_one k] using
      (benchUniformModulusField_mem_Icc id lam modes mbbFullCenter
        (benchUniformBounds_pos_lt k).2.le ω e).1
  have hvol_frac : volumeFraction M_full (mirrorMbbDensity ρ) = volumeFraction M ρ :=
    volumeFraction_mirrorMbbDensity_of_unitVol M_full M
      (fun _ ↦ by dsimp only [M_full]; rw [mbbFullQ1Mesh_def,
        planeStressQ1GridElasticMesh_elemVol, one_pow])
      (fun _ ↦ by dsimp only [M]; rw [mbbHalfQ1Mesh_def,
        planeStressQ1GridElasticMesh_elemVol, one_pow]) ρ
  obtain ⟨hu0_pos, hdisp_le, hdisp_void_gt⟩ := equilibriumDisp_half_vs_void M ρ hρ_half dof₀
  obtain ⟨hdto, hrbto, hmono_b, hanti_m⟩ :=
    benchmark_dto_rbto_package M mbbHalfCenter ρ hρ_adm dof₀ lam modes u0_val
      hdisp_le hdisp_void_gt
  have hdto_half : ∀ k : Fin 4,
      let u0_dto := equilibriumDisp M benchSimpPenalty ρ (fun _ ↦ benchDtoMeanModuli k) f dof₀
      P.real {ω | 0 < dispLimitState M benchSimpPenalty u0_dto dof₀ f ρ (E k ω)} ≤
        P.real {ω | dispLimitState M benchSimpPenalty u0_dto dof₀ f ρ (E k ω) < 0} ∧
      1 / 2 ≤ P.real {ω | dispLimitState M benchSimpPenalty u0_dto dof₀ f ρ (E k ω) ≤ 0} := by
    intro k u0_dto
    let y : EuclideanSpace ℝ (Fin 2) → MbbHalfElem → ℝ :=
      fun ω e ↦ benchKlRandomField id lam modes ω (mbbHalfCenter e)
    have hy_meas : Measurable y := by
      refine measurable_pi_iff.mpr fun e ↦ ?_
      simp only [y, benchKlRandomField_def, klTruncatedField_apply, id_eq, zero_add,
        Fin.sum_univ_two]
      exact (by fun_prop : Continuous fun ω : EuclideanSpace ℝ (Fin 2) ↦
        Real.sqrt (lam 0) * ω 0 * modes 0 (mbbHalfCenter e) +
        Real.sqrt (lam 1) * ω 1 * modes 1 (mbbHalfCenter e)).measurable
    have hy_neg : (fun ω e ↦ -y ω e) = y ∘ Neg.neg := by
      ext ω e
      simp only [y, Function.comp_apply, benchKlRandomField_def, klTruncatedField_apply, id_eq,
        zero_add, PiLp.neg_apply, Fin.sum_univ_two]
      ring
    have hP_neg : Measure.map (Neg.neg : EuclideanSpace ℝ (Fin 2) → _) P = P := by
      have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 2)) (Matrix.PosSemidef.one (R := ℝ))
        (0 : EuclideanSpace ℝ (Fin 2)) (-1 : ℝ)
      simpa [P, show (fun z : EuclideanSpace ℝ (Fin 2) ↦
          (0 : EuclideanSpace ℝ (Fin 2)) + (-1 : ℝ) • z) = Neg.neg from by ext; simp] using hmap
    have hy_symm : Measure.map (fun ω e ↦ -y ω e) P = Measure.map y P := by
      rw [hy_neg, ← AEMeasurable.map_map_of_aemeasurable hy_meas.aemeasurable
        measurable_neg.aemeasurable, hP_neg]
    have htight : equilibriumDisp M benchSimpPenalty ρ
        (fun _ ↦ ((benchUniformBounds k).1 + (benchUniformBounds k).2) / 2)
        (Pi.single dof₀ 1) dof₀ = u0_dto := by
      simp only [benchUniformBounds_midpoint k, u0_dto, f]
    have hbounds := benchUniformBounds_pos_lt k
    have hE_eq : ∀ ω, E k ω = fun e ↦
        uniformYoungsModulus (benchUniformBounds k).1 (benchUniformBounds k).2 (y ω e) :=
      fun ω ↦ funext fun e ↦ by
        simp only [E, y, benchUniformModulusField_def, benchKlRandomField_def,
          uniformYoungsModulus_def]
    simp_rw [hE_eq]
    exact dto_nonStrictFailureProb_ge_one_half_of_symm (P := P) M hp_nonneg hρmin_pos hbounds.1
      hbounds.2 zero_le_one hρ_lo y hy_meas hy_symm dof₀ htight
  refine ⟨hu0_pos, ⟨hρ_adm, hρ_ne⟩, hρ_full_adm, hvol_frac, ?_, ?_,
    hdto, hrbto, hmono_b, hanti_m, hdto_half⟩
  · intro k ω
    have hK := assembledStiffness_posDef M hp_nonneg hρmin_pos one_pos hρ_lo (hE_ge_one k ω)
    exact ⟨hK, existsUnique_equilibrium_eq M hK f⟩
  · intro k ω
    have hK :=
      assembledStiffness_posDef M_full hp_nonneg hρmin_pos one_pos hρ_full_lo (hE_full_ge_one k ω)
    exact ⟨hK, existsUnique_equilibrium_eq M_full hK f_full⟩

/-- Full-scale `60 × 60` L-shaped coupled vector 2D plane-stress `Q_1` non-vacuity theorem
(`lShapeFullQ1Mesh`, `3600` elements, top-edge clamping `lShapeFixed 60 60 30`, tip load at
`((60, 30), 1)`, void-pinned active solid density `ρ = pinLShapeVoid (fun _ ↦ 1)`):
1. Nontrivial orthogonal Fredholm cosine modes `(lam, modes)` on `[0, 3]²`;
2. Void-pinned design admissibility, exact maximum volume fraction `3001 / 4000`, achievable
   volume-fraction range `[1 / 1000, 3001 / 4000]`, and global PD equilibrium for all `ω`;
3. Non-vacuity of all 4 DTO and 12 RBTO feasible sets vs. all-void infeasibility (proved via
   `lShape60_disp_sq_le_activeEnergy` and `lShape60_unit_diag_le_four`) plus Section 5 monotonicity.
-/
theorem benchmark_lShape_nonvacuity :
    let M := lShapeFullQ1Mesh
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 1
    let dof₀ : FreeGridDof 60 60 (lShapeFixed 60 60 30) := ⟨((60, 30), 1), by decide⟩
    let f : FreeGridDof 60 60 (lShapeFixed 60 60 30) → ℝ := Pi.single dof₀ 1
    let dofIdx : Fin 1 → FreeGridDof 60 60 (lShapeFixed 60 60 30) := fun _ ↦ dof₀
    let ρ : LShapeGridElem → ℝ := pinLShapeVoid (fun _ ↦ 1)
    let ρ_void : LShapeGridElem → ℝ := fun _ ↦ benchMinDensity
    let u0 : Fin 1 → ℝ :=
      fun _ ↦ equilibriumDisp M benchSimpPenalty ρ (fun _ ↦ 1) f dof₀
    ∃ (lam : Fin 2 → ℝ) (modes : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
      let E : Fin 4 → EuclideanSpace ℝ (Fin 2) → LShapeGridElem → ℝ :=
        fun k ω e ↦ benchUniformModulusField id lam modes lShapeCenter
          (benchUniformBounds k).1 (benchUniformBounds k).2 ω e
      (∀ i, 0 < lam i) ∧ lam 0 ≠ lam 1 ∧
      (∀ i, modes i (WithLp.toLp 2 ![3 / 2, 3 / 2]) = 1) ∧
      (∫ x₁ in (0 : ℝ)..3, ∫ x₂ in (0 : ℝ)..3,
        modes 0 (WithLp.toLp 2 ![x₁, x₂]) * modes 1 (WithLp.toLp 2 ![x₁, x₂]) = 0) ∧
      (∀ (i : Fin 2) (s : EuclideanSpace ℝ (Fin 2)),
        s 0 ∈ Set.Icc (0 : ℝ) 3 → s 1 ∈ Set.Icc (0 : ℝ) 3 →
        ∫ x₁ in (0 : ℝ)..3, ∫ x₂ in (0 : ℝ)..3,
          expCov2D benchCorrLength benchCorrLength s (WithLp.toLp 2 ![x₁, x₂]) *
            modes i (WithLp.toLp 2 ![x₁, x₂]) = lam i * modes i s) ∧
      (0 < u0 0) ∧
      IsAdmissibleDensity benchMinDensity ρ ∧
      volumeFraction M ρ = 3001 / 4000 ∧
      (∀ ρ', IsAdmissibleDensity benchMinDensity ρ' →
        volumeFraction M (pinLShapeVoid ρ') ∈ Set.Icc (1 / 1000) (3001 / 4000)) ∧
      (∀ k ω, (assembledStiffness M benchSimpPenalty ρ (E k ω)).PosDef ∧
        ∃! u, assembledStiffness M benchSimpPenalty ρ (E k ω) *ᵥ u = f) ∧
      (∀ k : Fin 4,
        IsDtoFeasible M benchSimpPenalty benchMinDensity
          (fun _ ↦ benchDtoMeanModuli k) f dofIdx u0 ρ ∧
        ¬ IsDtoFeasible M benchSimpPenalty benchMinDensity
          (fun _ ↦ benchDtoMeanModuli k) f dofIdx u0 ρ_void) ∧
      (∀ (i : Fin 3) (k : Fin 4),
        IsRbtoRiaFeasible M P benchSimpPenalty benchMinDensity
          (E k) f dofIdx u0 (fun _ ↦ targetFailureProb (benchReliabilityTargets i)) ρ ∧
        ¬ IsRbtoRiaFeasible M P benchSimpPenalty benchMinDensity
          (E k) f dofIdx u0 (fun _ ↦ targetFailureProb (benchReliabilityTargets i)) ρ_void) ∧
      (∀ (k : Fin 4) {i₁ i₂ : Fin 3}, i₁ ≤ i₂ →
        optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k) f dofIdx u0
          (fun _ ↦ targetFailureProb (benchReliabilityTargets i₁)) ≤
        optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k) f dofIdx u0
          (fun _ ↦ targetFailureProb (benchReliabilityTargets i₂))) ∧
      (∀ (i : Fin 3) {k₁ k₂ : Fin 4}, k₁ ≤ k₂ →
        optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k₂) f dofIdx u0
          (fun _ ↦ targetFailureProb (benchReliabilityTargets i)) ≤
        optimalRbtoVolume M P benchSimpPenalty benchMinDensity (E k₁) f dofIdx u0
          (fun _ ↦ targetFailureProb (benchReliabilityTargets i))) := by
  obtain ⟨lam, modes, hlam_pos, hlam_ne, hmodes_norm, hmodes_orth, hmodes_eig⟩ :=
    exists_benchExpCov2D_eigenmodes
  refine ⟨lam, modes, hlam_pos, hlam_ne, hmodes_norm, hmodes_orth, hmodes_eig, ?_⟩
  let M := lShapeFullQ1Mesh
  let dof₀ : FreeGridDof 60 60 (lShapeFixed 60 60 30) := ⟨((60, 30), 1), by decide⟩
  let f : FreeGridDof 60 60 (lShapeFixed 60 60 30) → ℝ := Pi.single dof₀ 1
  let ρ : LShapeGridElem → ℝ := pinLShapeVoid (fun _ ↦ 1)
  let ρ_void : LShapeGridElem → ℝ := fun _ ↦ benchMinDensity
  let u0_val : ℝ := equilibriumDisp M benchSimpPenalty ρ (fun _ ↦ 1) f dof₀
  let E : Fin 4 → EuclideanSpace ℝ (Fin 2) → LShapeGridElem → ℝ :=
    fun k ω e ↦ benchUniformModulusField id lam modes lShapeCenter
      (benchUniformBounds k).1 (benchUniformBounds k).2 ω e
  have hp_nonneg : (0 : ℝ) ≤ benchSimpPenalty := by rw [benchSimpPenalty_def]; norm_num
  have hρmin_pos : (0 : ℝ) < benchMinDensity := by rw [benchMinDensity_def]; norm_num
  have hρ_one_adm : IsAdmissibleDensity benchMinDensity (fun _ : LShapeGridElem ↦ (1 : ℝ)) := by
    rw [isAdmissibleDensity_iff]; intro _; rw [benchMinDensity_def]; constructor <;> norm_num
  have hρ_adm : IsAdmissibleDensity benchMinDensity ρ :=
    isAdmissibleDensity_pinLShapeVoid hρ_one_adm
  have hρ_lo : ∀ e, benchMinDensity ≤ ρ e := fun e ↦
    ((isAdmissibleDensity_iff benchMinDensity ρ).mp hρ_adm e).1
  have hE_ge_one : ∀ k ω e, 1 ≤ E k ω e := fun k ω e ↦ by
    dsimp only [E]; simpa only [benchUniformBounds_fst_eq_one k] using
      (benchUniformModulusField_mem_Icc id lam modes lShapeCenter
        (benchUniformBounds_pos_lt k).2.le ω e).1
  have hK_ρ : (assembledStiffness M benchSimpPenalty ρ (fun _ ↦ 1)).PosDef :=
    assembledStiffness_posDef M hp_nonneg hρmin_pos one_pos hρ_lo (fun _ ↦ le_rfl)
  have hu0_pos : 0 < u0_val := by
    have hne : f ≠ 0 := fun h0 ↦ by simpa [f] using congrFun h0 dof₀
    simpa [u0_val, f, equilibriumDisp_single_eq_inv_mul_compliance] using
      structuralCompliance_pos M hK_ρ hne
  have hdisp_le : ∀ {E₀ : LShapeGridElem → ℝ}, (∀ e, 1 ≤ E₀ e) →
      equilibriumDisp M benchSimpPenalty ρ E₀ f dof₀ ≤ u0_val := fun hE₀ ↦
    equilibriumDisp_single_antitone M hp_nonneg hK_ρ (fun e ↦ hρmin_pos.le.trans (hρ_lo e))
      (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one) hE₀ dof₀ zero_le_one
  have hu0_upper : u0_val ≤ 57000000 := by
    let v := equilibriumDisp M benchSimpPenalty ρ (fun _ ↦ 1) f
    have hv_eq : assembledStiffness M benchSimpPenalty ρ (fun _ ↦ 1) *ᵥ v = f :=
      assembledStiffness_mulVec_equilibriumDisp M hK_ρ f
    have hquad_eq : v ⬝ᵥ (assembledStiffness M benchSimpPenalty ρ (fun _ ↦ 1) *ᵥ v) = u0_val := by
      rw [hv_eq, dotProduct_comm]; simp [u0_val, v, f]
    let E_elem : Fin 60 × Fin 60 → ℝ := fun e ↦
      (elemRestrictMatrix 60 60 (lShapeFixed 60 60 30) e *ᵥ v) ⬝ᵥ
        (planeStressQ1ElemStiffness 1 (3 / 10) *ᵥ
          (elemRestrictMatrix 60 60 (lShapeFixed 60 60 30) e *ᵥ v))
    have hE_act_le : (∑ e : Fin 60 × Fin 60,
        if 30 ≤ e.1.1 ∧ 30 ≤ e.2.1 then 0 else E_elem e) ≤
        v ⬝ᵥ (assembledStiffness M benchSimpPenalty ρ (fun _ ↦ 1) *ᵥ v) := by
      rw [assembledStiffness_def, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      have hterm : v ⬝ᵥ ((simpModulus (ρ e) 1 benchSimpPenalty • M.unitStiffness e) *ᵥ v) =
          simpModulus (ρ e) 1 benchSimpPenalty * E_elem e := by
        have hunit_eq : M.unitStiffness e =
            planeStressQ1GlobalElemStiffness 60 60 (lShapeFixed 60 60 30) 1 (3 / 10) e := by
          dsimp only [M]
          rw [lShapeFullQ1Mesh_def, planeStressQ1GridElasticMesh_unitStiffness,
            benchPoissonsRatio_def]
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hunit_eq,
          planeStressQ1GlobalElemStiffness_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          dotProduct_mulVec, vecMul_transpose, ← Matrix.mulVec_mulVec]
      rw [hterm]
      split_ifs with hvoid
      · have hEnn : 0 ≤ E_elem e := by
          simpa only [E_elem, star_trivial] using
            (posSemidef_planeStressQ1ElemStiffness 1 (by norm_num)
              (by norm_num)).dotProduct_mulVec_nonneg _
        have hsimp_nn : 0 ≤ simpModulus (ρ e) 1 benchSimpPenalty := by
          rw [simpModulus_def]
          exact mul_nonneg (Real.rpow_nonneg (hρmin_pos.le.trans (hρ_lo e)) _) zero_le_one
        exact mul_nonneg hsimp_nn hEnn
      · have hact : ¬ IsLShapeVoidElem e := by rw [isLShapeVoidElem_iff]; exact hvoid
        have hρ1 : ρ e = 1 := pinLShapeVoid_of_active _ hact
        have hsimp1 : simpModulus (ρ e) 1 benchSimpPenalty = 1 := by
          rw [hρ1, simpModulus_def, Real.one_rpow, mul_one]
        rw [hsimp1, one_mul]
    have hsq := lShape60_disp_sq_le_activeEnergy v
    have hsq' : u0_val ^ 2 ≤ 57000000 * u0_val := by
      change v dof₀ ^ 2 ≤ 57000000 * u0_val
      exact hsq.trans (mul_le_mul_of_nonneg_left (hE_act_le.trans hquad_eq.le) (by norm_num))
    nlinarith [hu0_pos]
  have hdisp_void_gt : ∀ {E₀ : LShapeGridElem → ℝ},
      (∀ e, 1 ≤ E₀ e) → (∀ e, E₀ e ≤ 17 / 10) →
      u0_val < equilibriumDisp M benchSimpPenalty ρ_void E₀ f dof₀ := fun hE₀_ge hE₀_le ↦ by
    have hK_void := assembledStiffness_posDef M hp_nonneg hρmin_pos one_pos (fun _ ↦ le_rfl) hE₀_ge
    have h1 := equilibriumDisp_single_antitone M hp_nonneg hK_void (fun _ ↦ hρmin_pos.le)
      (fun _ ↦ le_rfl) (fun e ↦ zero_le_one.trans (hE₀_ge e)) hE₀_le dof₀ zero_le_one
    have hK1_pos : (∑ e, M.unitStiffness e).PosDef := M.sum_unitStiffness_posDef
    have hdiag4 : f ⬝ᵥ ((∑ e, M.unitStiffness e) *ᵥ f) ≤ 4 := by
      have heq : (∑ e, M.unitStiffness e) = ∑ e : Fin 60 × Fin 60,
          planeStressQ1GlobalElemStiffness 60 60 (lShapeFixed 60 60 30) 1 (3 / 10) e := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        dsimp only [M]
        rw [lShapeFullQ1Mesh_def, planeStressQ1GridElasticMesh_unitStiffness,
          benchPoissonsRatio_def]
      rw [heq]; exact lShape60_unit_diag_le_four
    have hcs := sq_dotProduct_le_inv_mul hK1_pos f
    have hf1 : f ⬝ᵥ f = 1 := by simp [f]
    have hinv_ge : (1 / 4 : ℝ) ≤ f ⬝ᵥ ((∑ e, M.unitStiffness e)⁻¹ *ᵥ f) := by
      rw [hf1] at hcs
      have hk1_pos : 0 < f ⬝ᵥ ((∑ e, M.unitStiffness e) *ᵥ f) := by
        have hne : f ≠ 0 := fun h0 ↦ by simpa [f] using congrFun h0 dof₀
        simpa only [star_trivial] using hK1_pos.dotProduct_mulVec_pos hne
      nlinarith
    have hscale : equilibriumDisp M benchSimpPenalty ρ_void (fun _ ↦ 17 / 10) f dof₀ =
        (10 ^ 10 / 17 : ℝ) * (f ⬝ᵥ ((∑ e, M.unitStiffness e)⁻¹ *ᵥ f)) := by
      have hdot : f ⬝ᵥ ((∑ e, M.unitStiffness e)⁻¹ *ᵥ f) =
          ((∑ e, M.unitStiffness e)⁻¹ *ᵥ f) dof₀ := by
        dsimp only [f]; rw [single_dotProduct, one_mul]
      rw [equilibriumDisp_const_scale_local M hρmin_pos (by norm_num) f, Pi.smul_apply, smul_eq_mul,
        show (simpModulus benchMinDensity (17 / 10) benchSimpPenalty)⁻¹ = 10 ^ 10 / 17 by
          rw [simpModulus_def, benchMinDensity_def, benchSimpPenalty_def]; norm_num,
        hdot]
    linarith [hu0_upper, h1, hscale, hinv_ge]
  obtain ⟨hdto, hrbto, hmono_b, hanti_m⟩ :=
    benchmark_dto_rbto_package M lShapeCenter ρ hρ_adm dof₀ lam modes u0_val
      hdisp_le hdisp_void_gt
  refine ⟨hu0_pos, hρ_adm, lShapeFullQ1Mesh_volumeFraction_max, fun ρ' hρ' ↦ ?_, ?_,
    hdto, hrbto, hmono_b, hanti_m⟩
  · exact volumeFraction_pinLShapeVoid_mem_Icc_of_unitVol M
      (fun _ ↦ by dsimp only [M]; rw [lShapeFullQ1Mesh_def,
        planeStressQ1GridElasticMesh_elemVol, one_pow]) hρ'
  · intro k ω
    have hK := assembledStiffness_posDef M hp_nonneg hρmin_pos one_pos hρ_lo (hE_ge_one k ω)
    exact ⟨hK, existsUnique_equilibrium_eq M hK f⟩

end Papers.arxiv_2112_14802

end
