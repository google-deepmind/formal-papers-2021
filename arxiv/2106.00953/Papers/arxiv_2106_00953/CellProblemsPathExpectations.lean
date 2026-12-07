module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.PeriodErgodicity
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi

/-!
# Path Laws, Telescoping Drift Sums, and Uniform Expectation Bounds `(467)`–`(478)`

This module formalizes the probabilistic path-expectation estimates in the first half of
Section 4.2 (`sec:ProbabilisticProof`) of `TDFlows-JSCV6.tex`
(`arXiv:2106.00953v1`):

1. **Pathwise Markov law**: `measurable_schemePath2DFrom` and `schemePath2DFrom_law` identifying the
   pushforward of `Measure.infinitePi (fun _ ↦ stdGaussian2D)` under the modulo-1 projection of
   `schemePath2DFrom` with `multiStepKernel2D`.
2. **Telescoping drift expectations `(467)`**: `integrable_schemePath2DFrom`,
   `schemePath2DFrom_zero_expectation_path`, and `schemePath2DFrom_zero_expectation` (plus the
   second-component counterpart `schemePath2DFrom_one_expectation` via `shiftedVel2`).
3. **Shifted second-component velocity (Remark 4.4)**: `shiftedVel2`,
   `isSmoothSpaceTime_shiftedVel2`, `shiftedVel2_meanZero_x1`, and `shiftedVel2_meanZero`.
4. **Exponential decay & uniform-in-`n` bounds `(472)`–`(478)`**:
   `decay_expectation_472_of_meanZero`, `decay_expectation_472`, `abs_scheme_expectation_le`, and
   `abs_scheme_expectation_one_le`.

## Main declarations

* `Papers.«arxiv-2106.00953».schemePath2DFrom_law`
* `Papers.«arxiv-2106.00953».schemePath2DFrom_zero_expectation`,
  `Papers.«arxiv-2106.00953».schemePath2DFrom_one_expectation`
* `Papers.«arxiv-2106.00953».shiftedVel2`, `Papers.«arxiv-2106.00953».shiftedVel2_meanZero_x1`,
  `Papers.«arxiv-2106.00953».shiftedVel2_meanZero`
* `Papers.«arxiv-2106.00953».decay_expectation_472`,
  `Papers.«arxiv-2106.00953».abs_scheme_expectation_le`,
  `Papers.«arxiv-2106.00953».abs_scheme_expectation_one_le`

## Source correspondence

Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):
* Section 4.2 (`sec:ProbabilisticProof`): Eqns. `(467)`–`(478)` (`bounded_Ep`,
  `eqn:decay_expactation`, `bounded_Ep2`) and the $\tilde v_2$ spatial zero-mean property from
  Remark 4.4 (lines 743–745).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ContDiff Real Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. Pathwise Law, Telescoping Drift Sums, and Uniform Expectation Bounds `(467)`–`(478)` -/

section BoundedExpectations

private theorem measurable_liftStepDet2D (v : VelocityField 2) (dt τ : ℝ) :
    Measurable (liftStepDet2D v dt τ) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  · change Measurable fun x : Fin 2 → ℝ ↦ liftStepDet2D v dt τ x 0
    simp_rw [liftStepDet2D_zero]
    exact (measurable_pi_apply 0).add (measurable_const.mul
      ((v.smooth 0).measurable.comp (measurable_spaceTimeLift.comp
        (measurable_const.prodMk measurable_id))))
  · change Measurable fun x : Fin 2 → ℝ ↦ liftStepDet2D v dt τ x 1
    simp_rw [liftStepDet2D_one]
    refine (measurable_pi_apply 1).add (measurable_const.mul
      ((v.smooth 1).measurable.comp (measurable_spaceTimeLift.comp
        (measurable_const.prodMk (measurable_pi_iff.mpr fun j ↦ ?_)))))
    fin_cases j
    · exact (measurable_pi_apply 0).add (measurable_const.mul
        ((v.smooth 0).measurable.comp (measurable_spaceTimeLift.comp
          (measurable_const.prodMk measurable_id))))
    · exact measurable_pi_apply 1

private theorem measurable_liftStep2D (v : VelocityField 2) (σ dt τ : ℝ) :
    Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ liftStep2D v σ dt τ q.1 q.2) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp_rw [liftStep2D_apply]
  exact ((measurable_pi_apply i).comp ((measurable_liftStepDet2D v dt τ).comp measurable_snd)).add
    (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))

/-- Measurability of the lifted $\mathbb{R}^2$ path `ξ ↦ schemePath2DFrom v σ dt τ₀ ξ x₀ k` on
the canonical i.i.d. Gaussian sequence space. -/
theorem measurable_schemePath2DFrom (v : VelocityField 2) (σ dt τ₀ : ℝ) (x₀ : Fin 2 → ℝ)
    (k : ℕ) :
    Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦ schemePath2DFrom v σ dt τ₀ ξ x₀ k) := by
  induction k with
  | zero =>
    simp_rw [schemePath2DFrom_zero]
    exact measurable_const
  | succ k ih =>
    simp_rw [schemePath2DFrom_succ]
    exact (measurable_liftStep2D v σ dt _).comp ((measurable_pi_apply k).prodMk ih)

private def truncNoiseSeq (k : ℕ) (η : Finset.range k → Fin 2 → ℝ) (m : ℕ) : Fin 2 → ℝ :=
  if hm : m ∈ Finset.range k then η ⟨m, hm⟩ else 0

private theorem measurable_truncNoiseSeq (k : ℕ) : Measurable (truncNoiseSeq k) := by
  refine measurable_pi_iff.mpr fun m ↦ ?_
  dsimp only [truncNoiseSeq]
  split_ifs with hm
  · exact measurable_pi_apply (⟨m, hm⟩ : Finset.range k)
  · exact measurable_const

private theorem schemePath2DFrom_truncNoiseSeq (v : VelocityField 2) (σ dt τ₀ : ℝ)
    (x₀ : Fin 2 → ℝ) (k : ℕ) (ξ : ℕ → Fin 2 → ℝ) :
    ∀ m ≤ k, schemePath2DFrom v σ dt τ₀ (truncNoiseSeq k ((Finset.range k).restrict ξ)) x₀ m =
      schemePath2DFrom v σ dt τ₀ ξ x₀ m := by
  intro m hm
  induction m with
  | zero => rw [schemePath2DFrom_zero, schemePath2DFrom_zero]
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_le hm
    have hm_mem : m ∈ Finset.range k := Finset.mem_range.mpr hm_lt
    simp only [schemePath2DFrom_succ, ih hm_lt.le]
    congr 1
    simp [truncNoiseSeq, hm_mem]

private theorem indepFun_schemePath2DFrom_next (v : VelocityField 2) (σ dt τ₀ : ℝ)
    (x₀ : Fin 2 → ℝ) (k : ℕ) :
    IndepFun
      (fun ξ : ℕ → Fin 2 → ℝ ↦
        (fun i : Fin 2 ↦ (schemePath2DFrom v σ dt τ₀ ξ x₀ k i : UnitAddCircle)))
      (fun ξ : ℕ → Fin 2 → ℝ ↦ ξ k)
      (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) := by
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ ↦ stdGaussian2D) (X := fun _ ζ ↦ ζ)
    (fun _ ↦ measurable_id)
  have hdisj : Disjoint (Finset.range k) ({k} : Finset ℕ) := by
    simp [Finset.disjoint_singleton_right]
  have hpair := hind.indepFun_finset (Finset.range k) {k} hdisj (fun _ ↦ measurable_pi_apply _)
  let φ : (Finset.range k → Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun η i ↦
    (schemePath2DFrom v σ dt τ₀ (truncNoiseSeq k η) x₀ k i : UnitAddCircle)
  let ψ : (({k} : Finset ℕ) → Fin 2 → ℝ) → Fin 2 → ℝ := fun η ↦
    η ⟨k, Finset.mem_singleton_self k⟩
  have hφm : Measurable φ := measurable_pi_iff.mpr fun i ↦
    AddCircle.measurable_mk'.comp ((measurable_pi_apply i).comp
      ((measurable_schemePath2DFrom v σ dt τ₀ x₀ k).comp (measurable_truncNoiseSeq k)))
  have hψm : Measurable ψ :=
    measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ({k} : Finset ℕ))
  have hcomp := hpair.comp hφm hψm
  have hleft : (φ ∘ fun ξ (i : Finset.range k) ↦ ξ i.1) = fun ξ : ℕ → Fin 2 → ℝ ↦
      fun i : Fin 2 ↦ (schemePath2DFrom v σ dt τ₀ ξ x₀ k i : UnitAddCircle) := by
    ext ξ i
    dsimp only [Function.comp_apply, φ]
    exact congrArg (fun p : Fin 2 → ℝ ↦ (p i : UnitAddCircle))
      (schemePath2DFrom_truncNoiseSeq v σ dt τ₀ x₀ k ξ k le_rfl)
  simpa only [hleft, ψ, Function.comp_def] using hcomp

/-- Exact pushforward law identity: the modulo-1 projection of the `k`-step $\mathbb{R}^2$
splitting trajectory `schemePath2DFrom` under `Measure.infinitePi (fun _ ↦ stdGaussian2D)` equals
the `k`-step transition kernel `multiStepKernel2D`. -/
theorem schemePath2DFrom_law (v : VelocityField 2) (σ dt τ₀ : ℝ) (x₀ : Fin 2 → ℝ) (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)).map
        (fun ξ ↦ fun i : Fin 2 ↦ (schemePath2DFrom v σ dt τ₀ ξ x₀ k i : UnitAddCircle)) =
      multiStepKernel2D v σ dt (τ₀ : UnitAddCircle) k (fun i ↦ (x₀ i : UnitAddCircle)) := by
  let probP : Measure (ℕ → Fin 2 → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)
  let x₀_tor : UnitAddTorus (Fin 2) := fun i ↦ (x₀ i : UnitAddCircle)
  induction k with
  | zero =>
    rw [multiStepKernel2D_zero, Kernel.id_apply]
    simp only [schemePath2DFrom_zero, Measure.map_const, measure_univ, one_smul]
  | succ k ih =>
    let Yk : (ℕ → Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun ξ i ↦
      (schemePath2DFrom v σ dt τ₀ ξ x₀ k i : UnitAddCircle)
    let Zk : (ℕ → Fin 2 → ℝ) → Fin 2 → ℝ := fun ξ ↦ ξ k
    have hYk_meas : Measurable Yk := measurable_pi_iff.mpr fun i ↦
      AddCircle.measurable_mk'.comp ((measurable_pi_apply i).comp
        (measurable_schemePath2DFrom v σ dt τ₀ x₀ k))
    have hZk_meas : Measurable Zk := measurable_pi_apply k
    have hprod_law : probP.map (fun ξ ↦ (Yk ξ, Zk ξ)) =
        (multiStepKernel2D v σ dt (τ₀ : UnitAddCircle) k x₀_tor).prod stdGaussian2D := by
      have hind := indepFun_schemePath2DFrom_next v σ dt τ₀ x₀ k
      rw [hind.map_prod_eq_prod_map_map hYk_meas.aemeasurable hZk_meas.aemeasurable, ih,
        Measure.infinitePi_map_eval]
    let τk : UnitAddCircle := (τ₀ : UnitAddCircle) + ((k : ℝ) * dt : UnitAddCircle)
    let F : UnitAddTorus (Fin 2) × (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun q ↦
      torusStepDet2D v dt τk q.1 + fun i ↦ ((σ * Real.sqrt dt * q.2 i : ℝ) : UnitAddCircle)
    have hF_meas : Measurable F :=
      ((measurable_torusStepDet2D v dt).comp (measurable_const.prodMk measurable_fst)).add
        (measurable_pi_iff.mpr fun i ↦ AddCircle.measurable_mk'.comp
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)))
    have hnext : (fun ξ : ℕ → Fin 2 → ℝ ↦
        fun i : Fin 2 ↦ (schemePath2DFrom v σ dt τ₀ ξ x₀ (k + 1) i : UnitAddCircle)) =
        F ∘ fun ξ ↦ (Yk ξ, Zk ξ) := by
      ext ξ i
      dsimp only [Function.comp_apply, F, Yk, Zk]
      rw [schemePath2DFrom_succ, liftStep2D_apply, QuotientAddGroup.mk_add, Pi.add_apply]
      have hτ_coe : ((τ₀ + (k : ℝ) * dt : ℝ) : UnitAddCircle) = τk := by
        rw [QuotientAddGroup.mk_add]
      have hdet := congrFun (torusStepDet2D_coe v dt (τ₀ + (k : ℝ) * dt)
        (schemePath2DFrom v σ dt τ₀ ξ x₀ k)) i
      rw [hτ_coe] at hdet
      change ((liftStepDet2D v dt (τ₀ + (k : ℝ) * dt)
          (schemePath2DFrom v σ dt τ₀ ξ x₀ k) i : ℝ) : UnitAddCircle) +
          ((σ * Real.sqrt dt * ξ k i : ℝ) : UnitAddCircle) =
        torusStepDet2D v dt τk (fun j ↦ (schemePath2DFrom v σ dt τ₀ ξ x₀ k j : UnitAddCircle)) i +
          ((σ * Real.sqrt dt * ξ k i : ℝ) : UnitAddCircle)
      rw [← hdet]
    rw [hnext, ← Measure.map_map hF_meas (hYk_meas.prodMk hZk_meas), hprod_law,
      multiStepKernel2D_succ]
    ext E hE
    rw [Measure.map_apply hF_meas hE, Measure.prod_apply (hF_meas hE),
      Kernel.comp_apply' _ _ _ hE]
    refine lintegral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hFy_meas : Measurable (fun ζ : Fin 2 → ℝ ↦ F (y, ζ)) :=
      hF_meas.comp (measurable_const.prodMk measurable_id)
    have hpre : Prod.mk y ⁻¹' (F ⁻¹' E) = (fun ζ ↦ F (y, ζ)) ⁻¹' E := rfl
    dsimp only
    rw [hpre, ← Measure.map_apply hFy_meas hE, stepKernel2D_apply]

private theorem map_eval_coord_gaussianReal (k : ℕ) (i : Fin 2) :
    (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)).map (fun ξ : ℕ → Fin 2 → ℝ ↦ ξ k i) =
      gaussianReal 0 1 := by
  have hcomp : (fun ξ : ℕ → Fin 2 → ℝ ↦ ξ k i) = (fun ζ : Fin 2 → ℝ ↦ ζ i) ∘ fun ξ ↦ ξ k := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply k),
    Measure.infinitePi_map_eval, stdGaussian2D_def,
    (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).map_eq]

private theorem integrable_eval_coord (k : ℕ) (i : Fin 2) :
    Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦ ξ k i)
      (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) := by
  have h1 : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
  rw [← map_eval_coord_gaussianReal k i] at h1
  exact (integrable_map_measure h1.aestronglyMeasurable
    ((measurable_pi_apply i).comp (measurable_pi_apply k)).aemeasurable).mp h1

private theorem integral_eval_coord (k : ℕ) (i : Fin 2) :
    ∫ ξ : ℕ → Fin 2 → ℝ, ξ k i ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) = 0 := by
  have hmeas : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦ ξ k i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply k)
  have hcomp : ∫ ξ : ℕ → Fin 2 → ℝ, ξ k i ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) =
      ∫ x : ℝ, id x ∂((Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)).map
        (fun ξ : ℕ → Fin 2 → ℝ ↦ ξ k i)) :=
    (integral_map hmeas.aemeasurable (measurable_id (α := ℝ)).aestronglyMeasurable).symm
  rw [hcomp, map_eval_coord_gaussianReal k i]
  exact integral_id_gaussianReal

private theorem integrable_vel_comp_path (v : VelocityField 2) (σ dt τ₀ : ℝ) (x₀ : Fin 2 → ℝ)
    {g : SpaceTimeTorus 2 → ℝ} (hgm : Measurable g) {M : ℝ} (hgb : ∀ p, |g p| ≤ M)
    (τf : ℕ → ℝ) (F : ℕ → (Fin 2 → ℝ) → Fin 2 → ℝ) (hFm : ∀ k, Measurable (F k)) (k : ℕ) :
    Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦
        g (spaceTimeLift (τf k) (F k (schemePath2DFrom v σ dt τ₀ ξ x₀ k))))
      (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) := by
  refine .of_bound ?_ M (Eventually.of_forall fun ξ ↦ ?_)
  · exact (hgm.comp (measurable_spaceTimeLift.comp (measurable_const.prodMk
      ((hFm k).comp (measurable_schemePath2DFrom v σ dt τ₀ x₀ k))))).aestronglyMeasurable
  · simpa only [Real.norm_eq_abs] using hgb _

/-- Integrability of each coordinate of `schemePath2DFrom` under
`Measure.infinitePi (fun _ ↦ stdGaussian2D)`. -/
theorem integrable_schemePath2DFrom (v : VelocityField 2) (σ dt τ₀ : ℝ) (x₀ : Fin 2 → ℝ)
    (n : ℕ) (i : Fin 2) :
    Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦ schemePath2DFrom v σ dt τ₀ ξ x₀ n i)
      (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) := by
  induction n generalizing i with
  | zero =>
    simp_rw [schemePath2DFrom_zero]
    exact integrable_const (x₀ i)
  | succ n ih =>
    have hnoise : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦ σ * Real.sqrt dt * ξ n i)
        (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) :=
      (integrable_eval_coord n i).const_mul _
    obtain ⟨M0, _, hM0⟩ := (v.smooth 0).exists_abs_le
    obtain ⟨M1, _, hM1⟩ := (v.smooth 1).exists_abs_le
    fin_cases i
    · change Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦
          schemePath2DFrom v σ dt τ₀ ξ x₀ (n + 1) 0) _
      have hdrift : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦
          dt * v.val 0 (spaceTimeLift (τ₀ + (n : ℝ) * dt + dt / 2)
            (schemePath2DFrom v σ dt τ₀ ξ x₀ n)))
          (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) :=
        (integrable_vel_comp_path v σ dt τ₀ x₀ (v.smooth 0).measurable hM0
          (fun k ↦ τ₀ + (k : ℝ) * dt + dt / 2) (fun _ ↦ id) (fun _ ↦ measurable_id) n).const_mul
            dt
      simp_rw [schemePath2DFrom_succ, liftStep2D_apply, liftStepDet2D_zero]
      exact ((ih 0).add hdrift).add hnoise
    · change Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦
          schemePath2DFrom v σ dt τ₀ ξ x₀ (n + 1) 1) _
      have hlift : Measurable (fun x : Fin 2 → ℝ ↦
          ![x 0 + dt * v.val 0 (spaceTimeLift (τ₀ + (n : ℝ) * dt + dt / 2) x), x 1]) := by
        refine measurable_pi_iff.mpr fun j ↦ ?_
        fin_cases j
        · exact (measurable_pi_apply 0).add (measurable_const.mul
            ((v.smooth 0).measurable.comp (measurable_spaceTimeLift.comp
              (measurable_const.prodMk measurable_id))))
        · exact measurable_pi_apply 1
      have hdrift : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦
          dt * v.val 1 (spaceTimeLift (τ₀ + (n : ℝ) * dt + dt / 2)
            ![schemePath2DFrom v σ dt τ₀ ξ x₀ n 0 +
                dt * v.val 0 (spaceTimeLift (τ₀ + (n : ℝ) * dt + dt / 2)
                  (schemePath2DFrom v σ dt τ₀ ξ x₀ n)),
              schemePath2DFrom v σ dt τ₀ ξ x₀ n 1]))
          (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) :=
        (integrable_vel_comp_path v σ dt τ₀ x₀ (v.smooth 1).measurable hM1
          (fun k ↦ τ₀ + (k : ℝ) * dt + dt / 2)
          (fun _ x ↦ ![x 0 + dt * v.val 0 (spaceTimeLift (τ₀ + (n : ℝ) * dt + dt / 2) x), x 1])
          (fun _ ↦ hlift) n).const_mul dt
      simp_rw [schemePath2DFrom_succ, liftStep2D_apply, liftStepDet2D_one]
      exact ((ih 1).add hdrift).add hnoise

private theorem schemePath2DFrom_expectation_law (v : VelocityField 2) (σ dt τ₀ : ℝ)
    (x₀ : Fin 2 → ℝ) {g : SpaceTimeTorus 2 → ℝ} (hgm : Measurable g) (k : ℕ) (τ' : ℝ) :
    (∫ ξ, g (spaceTimeLift τ' (schemePath2DFrom v σ dt τ₀ ξ x₀ k))
        ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D))) =
      ∫ y, g ((τ' : UnitAddCircle), y)
        ∂(multiStepKernel2D v σ dt (τ₀ : UnitAddCircle) k (fun i ↦ (x₀ i : UnitAddCircle))) := by
  have hlaw := (schemePath2DFrom_law v σ dt τ₀ x₀ k).symm
  have hmeas_y : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦
      fun i : Fin 2 ↦ (schemePath2DFrom v σ dt τ₀ ξ x₀ k i : UnitAddCircle)) :=
    measurable_pi_iff.mpr fun i ↦ AddCircle.measurable_mk'.comp
      ((measurable_pi_apply i).comp (measurable_schemePath2DFrom v σ dt τ₀ x₀ k))
  have hmeas_g : AEStronglyMeasurable (fun y : UnitAddTorus (Fin 2) ↦ g ((τ' : UnitAddCircle), y))
      ((Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)).map
        (fun ξ ↦ fun i : Fin 2 ↦ (schemePath2DFrom v σ dt τ₀ ξ x₀ k i : UnitAddCircle))) :=
    (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  simp_rw [spaceTimeLift_apply]
  rw [hlaw, integral_map hmeas_y.aemeasurable hmeas_g]

/-- **Eqn. `(467)` (pathwise form)**: exact telescoping expectation sum for $x_1^n$ along
`schemePath2DFrom`. -/
theorem schemePath2DFrom_zero_expectation_path (v : VelocityField 2) (σ dt τ₀ : ℝ)
    (x₀ : Fin 2 → ℝ) (n : ℕ) :
    ∫ ξ, schemePath2DFrom v σ dt τ₀ ξ x₀ n 0
        ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) =
      x₀ 0 + dt * ∑ k ∈ Finset.range n,
        ∫ ξ, v.val 0 (spaceTimeLift (τ₀ + ((k : ℝ) + 1 / 2) * dt)
            (schemePath2DFrom v σ dt τ₀ ξ x₀ k))
          ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) := by
  let probP : Measure (ℕ → Fin 2 → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)
  induction n with
  | zero =>
    simp_rw [schemePath2DFrom_zero]
    simp
  | succ n ih =>
    obtain ⟨M0, _, hM0⟩ := (v.smooth 0).exists_abs_le
    have htime : τ₀ + (n : ℝ) * dt + dt / 2 = τ₀ + ((n : ℝ) + 1 / 2) * dt := by ring
    have hdrift : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦
        dt * v.val 0 (spaceTimeLift (τ₀ + ((n : ℝ) + 1 / 2) * dt)
          (schemePath2DFrom v σ dt τ₀ ξ x₀ n))) probP :=
      (integrable_vel_comp_path v σ dt τ₀ x₀ (v.smooth 0).measurable hM0
        (fun k ↦ τ₀ + ((k : ℝ) + 1 / 2) * dt) (fun _ ↦ id) (fun _ ↦ measurable_id) n).const_mul
          dt
    have hnoise : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦ σ * Real.sqrt dt * ξ n 0) probP :=
      (integrable_eval_coord n 0).const_mul _
    have hadd : ∫ ξ, schemePath2DFrom v σ dt τ₀ ξ x₀ (n + 1) 0 ∂probP =
        (∫ ξ, schemePath2DFrom v σ dt τ₀ ξ x₀ n 0 ∂probP) +
          ∫ ξ, dt * v.val 0 (spaceTimeLift (τ₀ + ((n : ℝ) + 1 / 2) * dt)
            (schemePath2DFrom v σ dt τ₀ ξ x₀ n)) ∂probP := by
      simp_rw [schemePath2DFrom_succ, liftStep2D_apply, liftStepDet2D_zero, htime]
      have h1 := integral_add ((integrable_schemePath2DFrom v σ dt τ₀ x₀ n 0).add hdrift) hnoise
      have h2 := integral_add (integrable_schemePath2DFrom v σ dt τ₀ x₀ n 0) hdrift
      have h3 : (∫ ξ : ℕ → Fin 2 → ℝ, σ * Real.sqrt dt * ξ n 0 ∂probP) = 0 := by
        rw [integral_const_mul, integral_eval_coord n 0, mul_zero]
      dsimp only [Pi.add_apply] at h1 h2
      rw [h1, h2, h3, add_zero]
    rw [hadd, ih, Finset.sum_range_succ, mul_add, integral_const_mul]
    ring

/-- **Eqn. `(467)` (kernel-law form)**: $\mathbb{E}[x_1^n]$ expressed in terms of the
multi-step Markov transition kernel `multiStepKernel2D`. -/
theorem schemePath2DFrom_zero_expectation (v : VelocityField 2) (σ dt τ₀ : ℝ)
    (x₀ : Fin 2 → ℝ) (n : ℕ) :
    ∫ ξ, schemePath2DFrom v σ dt τ₀ ξ x₀ n 0
        ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) =
      x₀ 0 + dt * ∑ k ∈ Finset.range n,
        ∫ y, v.val 0 (((τ₀ + ((k : ℝ) + 1 / 2) * dt : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ dt (τ₀ : UnitAddCircle) k
            (fun i ↦ (x₀ i : UnitAddCircle))) := by
  rw [schemePath2DFrom_zero_expectation_path]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact schemePath2DFrom_expectation_law v σ dt τ₀ x₀ (v.smooth 0).measurable k _

/-- Second-component velocity shifted by the symplectic half-step of `v₁`,
$\tilde{v}_2(\tau, x_1, x_2) = v_2(\tau, x_1 + v_1(\tau, x_2)\Delta t, x_2)$ (Remark 4.4). -/
def shiftedVel2 (v : VelocityField 2) (dt : ℝ) (p : SpaceTimeTorus 2) : ℝ :=
  v.val 1 (p.1, ![p.2 0 + ((dt * v.val 0 p : ℝ) : UnitAddCircle), p.2 1])

/-- Definitional unfolding of `shiftedVel2`. -/
theorem shiftedVel2_def (v : VelocityField 2) (dt : ℝ) :
    shiftedVel2 v dt = fun p ↦
      v.val 1 (p.1, ![p.2 0 + ((dt * v.val 0 p : ℝ) : UnitAddCircle), p.2 1]) :=
  by rfl

/-- Pointwise evaluation of `shiftedVel2`. -/
@[simp] theorem shiftedVel2_apply (v : VelocityField 2) (dt : ℝ) (p : SpaceTimeTorus 2) :
    shiftedVel2 v dt p =
      v.val 1 (p.1, ![p.2 0 + ((dt * v.val 0 p : ℝ) : UnitAddCircle), p.2 1]) :=
  by rfl

/-- Smoothness of `shiftedVel2` on `SpaceTimeTorus 2`. -/
theorem isSmoothSpaceTime_shiftedVel2 (v : VelocityField 2) (dt : ℝ) :
    IsSmoothSpaceTime 2 (shiftedVel2 v dt) := by
  rw [isSmoothSpaceTime_iff]
  have hv0 := isSmoothSpaceTime_iff.mp (v.smooth 0)
  have hv1 := isSmoothSpaceTime_iff.mp (v.smooth 1)
  let G : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ) := fun q ↦
    (q.1, fun i ↦ if i = 0 then q.2 0 + dt * v.val 0 (spaceTimeLift q.1 q.2) else q.2 1)
  have hG : ContDiff ℝ ∞ G := by
    refine contDiff_fst.prodMk (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd).add
        (contDiff_const.mul hv0)
    · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_snd
  have heq : (fun q : ℝ × (Fin 2 → ℝ) ↦ shiftedVel2 v dt (spaceTimeLift q.1 q.2)) =
      fun q ↦ v.val 1 (spaceTimeLift (G q).1 (G q).2) := by
    ext q
    simp only [shiftedVel2_apply, spaceTimeLift_apply, G]
    congr 2
    ext j
    fin_cases j <;> simp [QuotientAddGroup.mk_add]
  rw [heq]
  exact hv1.comp hG

/-- Pointwise zero mean of `shiftedVel2` in the first spatial coordinate $x_1$ (Remark 4.4):
$\int_{\mathbb{T}} \tilde v_2(\tau, x_1, x_2)\,dx_1 = 0$ for every $\tau, x_2$. -/
theorem shiftedVel2_meanZero_x1 (v : VelocityField 2) (dt : ℝ) (τ x₂ : UnitAddCircle) :
    ∫ x₁ : UnitAddCircle, shiftedVel2 v dt (τ, ![x₁, x₂]) = 0 := by
  let c : UnitAddCircle := ((dt * v.val 0 (τ, ![0, x₂]) : ℝ) : UnitAddCircle)
  have hshift : (fun x₁ : UnitAddCircle ↦ shiftedVel2 v dt (τ, ![x₁, x₂])) =
      fun x₁ ↦ v.val 1 (τ, ![x₁ + c, x₂]) := by
    ext x₁
    simp only [shiftedVel2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hv0 : v.val 0 (τ, ![x₁, x₂]) = v.val 0 (τ, ![0, x₂]) :=
      v.indepCoord 0 τ ![x₁, x₂] ![0, x₂] fun j hj ↦ by fin_cases j <;> simp_all
    rw [hv0]
  rw [hshift]
  have heq : (fun x₁ : UnitAddCircle ↦ v.val 1 (τ, ![x₁ + c, x₂])) =
      fun x₁ ↦ (fun z : UnitAddCircle ↦ v.val 1 (τ, ![z, x₂])) (x₁ + c) := rfl
  rw [heq, integral_add_right_eq_self (fun z : UnitAddCircle ↦ v.val 1 (τ, ![z, x₂])) c]
  exact v.meanZero_coord1 τ x₂

/-- Spatial zero-mean property `IsMeanZeroSpace 2 (shiftedVel2 v dt)`. -/
theorem shiftedVel2_meanZero (v : VelocityField 2) (dt : ℝ) :
    IsMeanZeroSpace 2 (shiftedVel2 v dt) := by
  rw [isMeanZeroSpace_iff]
  intro τ
  let e : UnitAddTorus (Fin 2) ≃ᵐ (UnitAddCircle × UnitAddCircle) :=
    MeasurableEquiv.piFinTwo fun _ ↦ UnitAddCircle
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinTwo fun _ ↦ UnitAddCircle
  have hcont : Continuous (fun q : UnitAddCircle × UnitAddCircle ↦
      shiftedVel2 v dt (τ, ![q.1, q.2])) :=
    (isSmoothSpaceTime_shiftedVel2 v dt).continuous.comp (continuous_const.prodMk
      (continuous_pi fun j ↦ by fin_cases j <;> [exact continuous_fst; exact continuous_snd]))
  have hfub : Integrable (fun q : UnitAddCircle × UnitAddCircle ↦
      shiftedVel2 v dt (τ, ![q.1, q.2])) (volume.prod volume) :=
    hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have heq : (∫ x : UnitAddTorus (Fin 2), shiftedVel2 v dt (τ, x)) =
      ∫ q : UnitAddCircle × UnitAddCircle, shiftedVel2 v dt (τ, ![q.1, q.2]) := by
    have hpi : ∀ x : UnitAddTorus (Fin 2), ![x 0, x 1] = x := fun x ↦ by
      ext i; fin_cases i <;> rfl
    have hmp' := hmp.integral_comp' (g := fun q : UnitAddCircle × UnitAddCircle ↦
      shiftedVel2 v dt (τ, ![q.1, q.2]))
    simpa only [e, MeasurableEquiv.piFinTwo_apply, hpi] using hmp'
  rw [heq, Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hfub]
  simp_rw [shiftedVel2_meanZero_x1 v dt τ]
  exact integral_zero (α := UnitAddCircle) (G := ℝ)

/-- `supNorm (shiftedVel2 v dt) ≤ supNorm (v.val 1)`. -/
theorem supNorm_shiftedVel2_le (v : VelocityField 2) (dt : ℝ) :
    supNorm (shiftedVel2 v dt) ≤ supNorm (v.val 1) :=
  supNorm_le (supNorm_nonneg _) fun p ↦ by
    simpa only [shiftedVel2_apply] using
      abs_le_supNorm_of_continuous (v.smooth 1).continuous _

/-- Second-component analogue of `(467)`: $\mathbb{E}[x_2^n]$ expressed via `shiftedVel2` and
`multiStepKernel2D`. -/
theorem schemePath2DFrom_one_expectation (v : VelocityField 2) (σ dt τ₀ : ℝ)
    (x₀ : Fin 2 → ℝ) (n : ℕ) :
    ∫ ξ, schemePath2DFrom v σ dt τ₀ ξ x₀ n 1
        ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) =
      x₀ 1 + dt * ∑ k ∈ Finset.range n,
        ∫ y, shiftedVel2 v dt (((τ₀ + ((k : ℝ) + 1 / 2) * dt : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ dt (τ₀ : UnitAddCircle) k
            (fun i ↦ (x₀ i : UnitAddCircle))) := by
  let probP : Measure (ℕ → Fin 2 → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)
  induction n with
  | zero =>
    simp_rw [schemePath2DFrom_zero]
    simp
  | succ n ih =>
    obtain ⟨M1, _, hM1⟩ := (isSmoothSpaceTime_shiftedVel2 v dt).exists_abs_le
    have htime : τ₀ + (n : ℝ) * dt + dt / 2 = τ₀ + ((n : ℝ) + 1 / 2) * dt := by ring
    have hlift_eq : ∀ ξ : ℕ → Fin 2 → ℝ,
        v.val 1 (spaceTimeLift (τ₀ + (n : ℝ) * dt + dt / 2)
          ![schemePath2DFrom v σ dt τ₀ ξ x₀ n 0 +
              dt * v.val 0 (spaceTimeLift (τ₀ + (n : ℝ) * dt + dt / 2)
                (schemePath2DFrom v σ dt τ₀ ξ x₀ n)),
            schemePath2DFrom v σ dt τ₀ ξ x₀ n 1]) =
        shiftedVel2 v dt (spaceTimeLift (τ₀ + ((n : ℝ) + 1 / 2) * dt)
          (schemePath2DFrom v σ dt τ₀ ξ x₀ n)) := fun ξ ↦ by
      simp only [shiftedVel2_apply, spaceTimeLift_apply, htime]
      congr 2
      ext j
      fin_cases j <;> simp [QuotientAddGroup.mk_add]
    have hdrift : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦
        dt * shiftedVel2 v dt (spaceTimeLift (τ₀ + ((n : ℝ) + 1 / 2) * dt)
          (schemePath2DFrom v σ dt τ₀ ξ x₀ n))) probP :=
      (integrable_vel_comp_path v σ dt τ₀ x₀ (isSmoothSpaceTime_shiftedVel2 v dt).measurable hM1
        (fun k ↦ τ₀ + ((k : ℝ) + 1 / 2) * dt) (fun _ ↦ id) (fun _ ↦ measurable_id) n).const_mul
          dt
    have hnoise : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦ σ * Real.sqrt dt * ξ n 1) probP :=
      (integrable_eval_coord n 1).const_mul _
    have hadd : ∫ ξ, schemePath2DFrom v σ dt τ₀ ξ x₀ (n + 1) 1 ∂probP =
        (∫ ξ, schemePath2DFrom v σ dt τ₀ ξ x₀ n 1 ∂probP) +
          ∫ ξ, dt * shiftedVel2 v dt (spaceTimeLift (τ₀ + ((n : ℝ) + 1 / 2) * dt)
            (schemePath2DFrom v σ dt τ₀ ξ x₀ n)) ∂probP := by
      simp_rw [schemePath2DFrom_succ, liftStep2D_apply, liftStepDet2D_one, hlift_eq]
      have h1 := integral_add ((integrable_schemePath2DFrom v σ dt τ₀ x₀ n 1).add hdrift) hnoise
      have h2 := integral_add (integrable_schemePath2DFrom v σ dt τ₀ x₀ n 1) hdrift
      have h3 : (∫ ξ : ℕ → Fin 2 → ℝ, σ * Real.sqrt dt * ξ n 1 ∂probP) = 0 := by
        rw [integral_const_mul, integral_eval_coord n 1, mul_zero]
      dsimp only [Pi.add_apply] at h1 h2
      rw [h1, h2, h3, add_zero]
    have hlaw_term :
        (∫ ξ, shiftedVel2 v dt (spaceTimeLift (τ₀ + ((n : ℝ) + 1 / 2) * dt)
            (schemePath2DFrom v σ dt τ₀ ξ x₀ n)) ∂probP) =
          ∫ y, shiftedVel2 v dt (((τ₀ + ((n : ℝ) + 1 / 2) * dt : ℝ) : UnitAddCircle), y)
            ∂(multiStepKernel2D v σ dt (τ₀ : UnitAddCircle) n
              (fun i ↦ (x₀ i : UnitAddCircle))) :=
      schemePath2DFrom_expectation_law v σ dt τ₀ x₀
        (isSmoothSpaceTime_shiftedVel2 v dt).measurable n _
    rw [hadd, ih, Finset.sum_range_succ, mul_add, integral_const_mul, hlaw_term]
    ring

/-- General exponential mixing estimate `(472)` for any bounded measurable spatial-mean-zero
function `g : SpaceTimeTorus 2 → ℝ`. -/
theorem decay_expectation_472_of_meanZero (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) :
    let δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
    let ρ : ℝ := Real.log (1 / (1 - δ)) / N
    let C : ℝ := 2 / (1 - δ)
    0 < ρ ∧ 0 < C ∧
    ∀ {g : SpaceTimeTorus 2 → ℝ} {M : ℝ}, 0 ≤ M → Measurable g → (∀ p, |g p| ≤ M) →
      IsMeanZeroSpace 2 g →
      ∀ (τ : UnitAddCircle) (k : ℕ) (x : UnitAddTorus (Fin 2)),
        |∫ y, g (τ + ((((k : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
            ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ k x)| ≤ C * M * Real.exp (-ρ * k) := by
  dsimp only
  obtain ⟨hρ_pos, hC_pos, hmix⟩ := multiStepKernel2D_mixing_decay v hσ hN
  refine ⟨hρ_pos, hC_pos, fun {g} {M} hM hgm hgb hgmean τ k x ↦ ?_⟩
  let τ' : UnitAddCircle := τ + ((((k : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle)
  exact hmix hM (hgm.comp (measurable_const.prodMk measurable_id))
    (fun y ↦ hgb (τ', y)) (isMeanZeroSpace_iff.mp hgmean τ') τ k x

/-- **Eqn. `(472)`**: uniform-in-`(τ, x)` exponential decay of
`𝔼[v₁(τ + (k + 1/2)/N, X^k) | X^0 = x]`. -/
theorem decay_expectation_472 (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) :
    let δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
    let ρ : ℝ := Real.log (1 / (1 - δ)) / N
    let C : ℝ := 2 / (1 - δ)
    0 < ρ ∧ 0 < C ∧
    ∀ (τ : UnitAddCircle) (k : ℕ) (x : UnitAddTorus (Fin 2)),
      |∫ y, v.val 0 (τ + ((((k : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ k x)| ≤
        C * supNorm (v.val 0) * Real.exp (-ρ * k) := by
  dsimp only
  obtain ⟨hρ_pos, hC_pos, hgen⟩ := decay_expectation_472_of_meanZero v hσ hN
  exact ⟨hρ_pos, hC_pos, fun τ k x ↦ hgen (supNorm_nonneg _) (v.smooth 0).measurable
    (fun p ↦ abs_le_supNorm_of_continuous (v.smooth 0).continuous p) (v.meanZero 0) τ k x⟩

private theorem abs_scheme_expectation_coord_le (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) {g : SpaceTimeTorus 2 → ℝ} (hgm : Measurable g) {M : ℝ} (hM : 0 ≤ M)
    (hgb : ∀ p, |g p| ≤ M) (hgmean : IsMeanZeroSpace 2 g) :
    let δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
    let ρ : ℝ := Real.log (1 / (1 - δ)) / N
    let C : ℝ := 2 / (1 - δ)
    ∀ (n : ℕ) (τ : UnitAddCircle) (x : UnitAddTorus (Fin 2)),
      |(1 / (N : ℝ)) * ∑ k ∈ Finset.range n,
        ∫ y, g (τ + ((((k : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ k x)| ≤
        ((1 / (N : ℝ)) * C / (1 - Real.exp (-ρ))) * M := by
  dsimp only
  obtain ⟨hρ_pos, hC_pos, hgen⟩ := decay_expectation_472_of_meanZero v hσ hN
  set δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
  set ρ : ℝ := Real.log (1 / (1 - δ)) / N
  set C : ℝ := 2 / (1 - δ)
  have hlt1 : Real.exp (-ρ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hρ_pos)
  have h1r_pos : 0 < 1 - Real.exp (-ρ) := sub_pos.mpr hlt1
  intro n τ x
  have hdt0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  rw [abs_mul, abs_of_nonneg hdt0]
  have hsum_le : |∑ k ∈ Finset.range n,
      ∫ y, g (τ + ((((k : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
        ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ k x)| ≤
      (C * M) / (1 - Real.exp (-ρ)) := by
    calc |∑ k ∈ Finset.range n,
          ∫ y, g (τ + ((((k : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
            ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ k x)|
        ≤ ∑ k ∈ Finset.range n,
            |∫ y, g (τ + ((((k : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
              ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ k x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range n, C * M * Real.exp (-ρ * k) :=
            Finset.sum_le_sum fun k _ ↦ hgen hM hgm hgb hgmean τ k x
      _ = (C * M) * ∑ k ∈ Finset.range n, (Real.exp (-ρ)) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Real.exp_nat_mul, mul_comm (k : ℝ) (-ρ)]
      _ ≤ (C * M) * (1 - Real.exp (-ρ))⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC_pos.le hM)
            rw [geom_sum_eq hlt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
            exact div_le_div_of_nonneg_right
              (sub_le_self 1 (pow_nonneg (Real.exp_pos _).le n)) h1r_pos.le
      _ = (C * M) / (1 - Real.exp (-ρ)) := (div_eq_mul_inv _ _).symm
  calc (1 / (N : ℝ)) * |∑ k ∈ Finset.range n,
        ∫ y, g (τ + ((((k : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ k x)|
      ≤ (1 / (N : ℝ)) * ((C * M) / (1 - Real.exp (-ρ))) := mul_le_mul_of_nonneg_left hsum_le hdt0
    _ = ((1 / (N : ℝ)) * C / (1 - Real.exp (-ρ))) * M := by ring

/-- **Eqn. `(476)`**: uniform-in-`n` bound on $|\mathbb{E}[x_1^n]|$ independent of `n`, `τ₀`, and
`x₀`. -/
theorem abs_scheme_expectation_le (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (τ₀ : ℝ) (x₀ : Fin 2 → ℝ) (n : ℕ),
      |∫ ξ, schemePath2DFrom v σ (1 / (N : ℝ)) τ₀ ξ x₀ n 0
          ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D))| ≤
        |x₀ 0| + C₁ * supNorm (v.val 0) := by
  obtain ⟨hρ_pos, _, _⟩ := decay_expectation_472 v hσ hN
  set δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
  set ρ : ℝ := Real.log (1 / (1 - δ)) / N
  set C : ℝ := 2 / (1 - δ)
  have h1r : 0 < 1 - Real.exp (-ρ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hρ_pos))
  refine ⟨(1 / (N : ℝ)) * C / (1 - Real.exp (-ρ)), by positivity, fun τ₀ x₀ n ↦ ?_⟩
  rw [schemePath2DFrom_zero_expectation]
  refine (abs_add_le _ _).trans ?_
  have hbound := abs_scheme_expectation_coord_le v hσ hN (v.smooth 0).measurable
    (supNorm_nonneg (v.val 0)) (fun p ↦ abs_le_supNorm_of_continuous (v.smooth 0).continuous p)
    (v.meanZero 0) n (τ₀ : UnitAddCircle) (fun i ↦ (x₀ i : UnitAddCircle))
  simpa only [QuotientAddGroup.mk_add] using add_le_add_right hbound |x₀ 0|

/-- **Eqn. `(478)`**: uniform-in-`n` bound on $|\mathbb{E}[x_2^n]|$ independent of `n`, `τ₀`, and
`x₀`. -/
theorem abs_scheme_expectation_one_le (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (τ₀ : ℝ) (x₀ : Fin 2 → ℝ) (n : ℕ),
      |∫ ξ, schemePath2DFrom v σ (1 / (N : ℝ)) τ₀ ξ x₀ n 1
          ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D))| ≤
        |x₀ 1| + C₂ * supNorm (v.val 1) := by
  obtain ⟨hρ_pos, _, _⟩ := decay_expectation_472 v hσ hN
  set δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
  set ρ : ℝ := Real.log (1 / (1 - δ)) / N
  set C : ℝ := 2 / (1 - δ)
  have h1r : 0 < 1 - Real.exp (-ρ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hρ_pos))
  refine ⟨(1 / (N : ℝ)) * C / (1 - Real.exp (-ρ)), by positivity, fun τ₀ x₀ n ↦ ?_⟩
  rw [schemePath2DFrom_one_expectation]
  refine (abs_add_le _ _).trans ?_
  have hbound := abs_scheme_expectation_coord_le v hσ hN
    (isSmoothSpaceTime_shiftedVel2 v (1 / (N : ℝ))).measurable
    (supNorm_nonneg (v.val 1))
    (fun p ↦ (abs_le_supNorm_of_continuous
      (isSmoothSpaceTime_shiftedVel2 v (1 / (N : ℝ))).continuous p).trans
      (supNorm_shiftedVel2_le v (1 / (N : ℝ))))
    (shiftedVel2_meanZero v (1 / (N : ℝ))) n (τ₀ : UnitAddCircle)
    (fun i ↦ (x₀ i : UnitAddCircle))
  simpa only [QuotientAddGroup.mk_add] using add_le_add_right hbound |x₀ 1|

end BoundedExpectations

end Papers.arxiv_2106_00953
