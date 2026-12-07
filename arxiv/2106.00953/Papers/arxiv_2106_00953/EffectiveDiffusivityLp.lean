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

public import Papers.arxiv_2106_00953.CellConvergence

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi

/-!
# Pathwise $L^p$ Integrability, Prefix Independence, and Effective Drift for `arxiv-2106.00953`

This module establishes the probabilistic foundations along sample paths `schemePath2DFrom` /
`schemePath2D` on `Measure.infinitePi (fun _ ↦ stdGaussian2D)` needed in Section 4.4
(`sec:EstimateEffectiveDiffusivity`) of `TDFlows-JSCV6.tex`
(`arXiv:2106.00953v1`):

1. **$L^p$ integrability & prefix independence**: `memLp_eval_coord`, `memLp_schemePath2DFrom`,
   `integrable_sq_schemePath2DFrom`, `integrable_schemePath2DFrom_mul_bounded`,
   `indepFun_schemePath2DFrom_step`, and `integrable_schemePath2DFrom_comp_noise`.
2. **Effective one-step drift**: `driftAtStep` (`v.val 0` for component `0` and
   `shiftedVel2 v dt` for component `1`), with smoothness, spatial zero-mean, sup-norm bound,
   and exact increment identity `schemePath2D_step_sub_eq`.

## Main declarations

* `Papers.«arxiv-2106.00953».memLp_eval_coord`,
  `Papers.«arxiv-2106.00953».memLp_schemePath2DFrom`,
  `Papers.«arxiv-2106.00953».integrable_sq_schemePath2DFrom`,
  `Papers.«arxiv-2106.00953».integrable_schemePath2DFrom_mul_bounded`
* `Papers.«arxiv-2106.00953».indepFun_schemePath2DFrom_step`,
  `Papers.«arxiv-2106.00953».integrable_schemePath2DFrom_comp_noise`,
  `Papers.«arxiv-2106.00953».integral_abs_eval_coord_le`
* `Papers.«arxiv-2106.00953».driftAtStep`,
  `Papers.«arxiv-2106.00953».driftAtStep_smooth`,
  `Papers.«arxiv-2106.00953».driftAtStep_meanZero`,
  `Papers.«arxiv-2106.00953».abs_driftAtStep_le`,
  `Papers.«arxiv-2106.00953».schemePath2D_step_sub_eq`

## Source correspondence

* Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`),
  Section 4.4 (`sec:EstimateEffectiveDiffusivity`), lines 627–647 and Remark 4.4 at line 743.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. $L^p$ Integrability, Prefix Independence, and Step Conditioning -/

section PathLpAndIndependence

private abbrev probP2D : Measure (ℕ → Fin 2 → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)

private def truncSeq2D (k : ℕ) (η : Finset.range k → Fin 2 → ℝ) (m : ℕ) : Fin 2 → ℝ :=
  if hm : m ∈ Finset.range k then η ⟨m, hm⟩ else 0

private lemma measurable_truncSeq2D (k : ℕ) : Measurable (truncSeq2D k) := by
  refine measurable_pi_iff.mpr fun m ↦ ?_
  dsimp only [truncSeq2D]
  split_ifs with hm
  · exact measurable_pi_apply (⟨m, hm⟩ : Finset.range k)
  · exact measurable_const

private lemma schemePath2DFrom_truncSeq2D (v : VelocityField 2) (σ dt τ₀ : ℝ) (x₀ : Fin 2 → ℝ)
    (k : ℕ) (ξ : ℕ → Fin 2 → ℝ) :
    ∀ m ≤ k, schemePath2DFrom v σ dt τ₀ (truncSeq2D k ((Finset.range k).restrict ξ)) x₀ m =
      schemePath2DFrom v σ dt τ₀ ξ x₀ m := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_le hm
    have hm_mem : m ∈ Finset.range k := Finset.mem_range.mpr hm_lt
    simp only [schemePath2DFrom_succ, ih hm_lt.le]
    congr 1
    simp [truncSeq2D, hm_mem]

private lemma map_eval_coord_gaussianReal' (k : ℕ) (i : Fin 2) :
    probP2D.map (fun ξ : ℕ → Fin 2 → ℝ ↦ ξ k i) = gaussianReal 0 1 := by
  have hcomp : (fun ξ : ℕ → Fin 2 → ℝ ↦ ξ k i) = (fun ζ : Fin 2 → ℝ ↦ ζ i) ∘ fun ξ ↦ ξ k :=
    rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply k),
    Measure.infinitePi_map_eval, stdGaussian2D_def,
    (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).map_eq]

/-- $L^p$ membership of each coordinate noise increment `ξ k c`. -/
theorem memLp_eval_coord (k : ℕ) (c : Fin 2) (p : ℝ≥0) :
    MemLp (fun ξ : ℕ → Fin 2 → ℝ ↦ ξ k c) p
      (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) := by
  have hmp : MeasurePreserving (fun ξ : ℕ → Fin 2 → ℝ ↦ ξ k c) probP2D (gaussianReal 0 1) :=
    ⟨(measurable_pi_apply c).comp (measurable_pi_apply k), map_eval_coord_gaussianReal' k c⟩
  exact (memLp_id_gaussianReal p).comp_measurePreserving hmp

/-- $L^p$ membership of every coordinate of `schemePath2DFrom` under
`Measure.infinitePi (fun _ ↦ stdGaussian2D)`. -/
theorem memLp_schemePath2DFrom (v : VelocityField 2) (σ dt τ₀ : ℝ) (x₀ : Fin 2 → ℝ)
    (n : ℕ) (c : Fin 2) (p : ℝ≥0) :
    MemLp (fun ξ : ℕ → Fin 2 → ℝ ↦ schemePath2DFrom v σ dt τ₀ ξ x₀ n c) p
      (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) := by
  induction n generalizing c with
  | zero =>
    simp_rw [schemePath2DFrom_zero]
    exact memLp_const (x₀ c)
  | succ n ih =>
    have hnoise : MemLp (fun ξ : ℕ → Fin 2 → ℝ ↦ σ * Real.sqrt dt * ξ n c) p probP2D :=
      (memLp_eval_coord n c p).const_mul _
    obtain ⟨M0, _, hM0⟩ := (v.smooth 0).exists_abs_le
    obtain ⟨M1, _, hM1⟩ := (v.smooth 1).exists_abs_le
    have hsm := measurable_schemePath2DFrom v σ dt τ₀ x₀
    rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
    · have hdrift : MemLp (fun ξ : ℕ → Fin 2 → ℝ ↦
          dt * v.val 0 (spaceTimeLift (τ₀ + (n : ℝ) * dt + dt / 2)
            (schemePath2DFrom v σ dt τ₀ ξ x₀ n))) p probP2D := by
        refine MemLp.of_bound ?_ (|dt| * M0) (Eventually.of_forall fun ξ ↦ ?_)
        · exact (measurable_const.mul ((v.smooth 0).measurable.comp
            (measurable_spaceTimeLift.comp (measurable_const.prodMk
              (hsm n))))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hM0 _) (abs_nonneg _)
      simp_rw [schemePath2DFrom_succ, liftStep2D_apply, liftStepDet2D_zero]
      exact ((ih 0).add hdrift).add hnoise
    · have hdrift : MemLp (fun ξ : ℕ → Fin 2 → ℝ ↦
          dt * v.val 1 (spaceTimeLift (τ₀ + (n : ℝ) * dt + dt / 2)
            ![schemePath2DFrom v σ dt τ₀ ξ x₀ n 0 +
                dt * v.val 0 (spaceTimeLift (τ₀ + (n : ℝ) * dt + dt / 2)
                  (schemePath2DFrom v σ dt τ₀ ξ x₀ n)),
              schemePath2DFrom v σ dt τ₀ ξ x₀ n 1])) p probP2D := by
        have hlift : Measurable (fun x : Fin 2 → ℝ ↦
            ![x 0 + dt * v.val 0 (spaceTimeLift (τ₀ + (n : ℝ) * dt + dt / 2) x), x 1]) := by
          refine measurable_pi_iff.mpr fun j ↦ ?_
          fin_cases j
          · exact (measurable_pi_apply 0).add (measurable_const.mul
              ((v.smooth 0).measurable.comp (measurable_spaceTimeLift.comp
                (measurable_const.prodMk measurable_id))))
          · exact measurable_pi_apply 1
        refine MemLp.of_bound ?_ (|dt| * M1) (Eventually.of_forall fun ξ ↦ ?_)
        · exact (measurable_const.mul ((v.smooth 1).measurable.comp
            (measurable_spaceTimeLift.comp (measurable_const.prodMk
              (hlift.comp (hsm n)))))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hM1 _) (abs_nonneg _)
      simp_rw [schemePath2DFrom_succ, liftStep2D_apply, liftStepDet2D_one]
      exact ((ih 1).add hdrift).add hnoise

/-- $L^2$ integrability of `(schemePath2DFrom ... n c) ^ 2`. -/
theorem integrable_sq_schemePath2DFrom (v : VelocityField 2) (σ dt τ₀ : ℝ) (x₀ : Fin 2 → ℝ)
    (n : ℕ) (c : Fin 2) :
    Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦ (schemePath2DFrom v σ dt τ₀ ξ x₀ n c) ^ 2)
      (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) :=
  (memLp_schemePath2DFrom v σ dt τ₀ x₀ n c 2).integrable_sq

/-- Integrability of `schemePath2DFrom ... n c * f ξ` for any bounded measurable `f`. -/
theorem integrable_schemePath2DFrom_mul_bounded (v : VelocityField 2) (σ dt τ₀ : ℝ)
    (x₀ : Fin 2 → ℝ) (n : ℕ) (c : Fin 2) {f : (ℕ → Fin 2 → ℝ) → ℝ}
    (hf_meas : AEStronglyMeasurable f (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)))
    {M : ℝ} (hf_bd : ∀ ξ, |f ξ| ≤ M) :
    Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦ schemePath2DFrom v σ dt τ₀ ξ x₀ n c * f ξ)
      (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) := by
  have hi := integrable_schemePath2DFrom v σ dt τ₀ x₀ n c
  exact hi.mul_bdd hf_meas (Eventually.of_forall fun ξ ↦ by
    simpa only [Real.norm_eq_abs] using hf_bd ξ)

/-- Independence of the $\mathbb{R}^2$ state `schemePath2DFrom ... k` from the next noise vector
`ξ k`. -/
theorem indepFun_schemePath2DFrom_step (v : VelocityField 2) (σ dt τ₀ : ℝ) (x₀ : Fin 2 → ℝ)
    (k : ℕ) :
    IndepFun
      (fun ξ : ℕ → Fin 2 → ℝ ↦ schemePath2DFrom v σ dt τ₀ ξ x₀ k)
      (fun ξ : ℕ → Fin 2 → ℝ ↦ ξ k)
      (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) := by
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ ↦ stdGaussian2D) (X := fun _ ζ ↦ ζ)
    (fun _ ↦ measurable_id)
  have hdisj : Disjoint (Finset.range k) ({k} : Finset ℕ) := by
    simp [Finset.disjoint_singleton_right]
  have hpair := hind.indepFun_finset (Finset.range k) {k} hdisj (fun _ ↦ measurable_pi_apply _)
  let φ : (Finset.range k → Fin 2 → ℝ) → Fin 2 → ℝ := fun η ↦
    schemePath2DFrom v σ dt τ₀ (truncSeq2D k η) x₀ k
  let ψ : (({k} : Finset ℕ) → Fin 2 → ℝ) → Fin 2 → ℝ := fun η ↦
    η ⟨k, Finset.mem_singleton_self k⟩
  have hφm : Measurable φ :=
    (measurable_schemePath2DFrom v σ dt τ₀ x₀ k).comp (measurable_truncSeq2D k)
  have hψm : Measurable ψ :=
    measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ({k} : Finset ℕ))
  have hcomp := hpair.comp hφm hψm
  have hleft : (φ ∘ fun ξ (i : Finset.range k) ↦ ξ i.1) =
      fun ξ : ℕ → Fin 2 → ℝ ↦ schemePath2DFrom v σ dt τ₀ ξ x₀ k := by
    ext ξ c
    exact congrFun (schemePath2DFrom_truncSeq2D v σ dt τ₀ x₀ k ξ k le_rfl) c
  simpa only [hleft, ψ, Function.comp_def] using hcomp

private lemma integrable_norm_schemePath2DFrom_map (v : VelocityField 2) (σ dt τ₀ : ℝ)
    (x₀ : Fin 2 → ℝ) (k : ℕ) :
    Integrable (fun x : Fin 2 → ℝ ↦ 1 + ‖x‖)
      (probP2D.map (fun ξ ↦ schemePath2DFrom v σ dt τ₀ ξ x₀ k)) := by
  have hm : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦ schemePath2DFrom v σ dt τ₀ ξ x₀ k) :=
    measurable_schemePath2DFrom v σ dt τ₀ x₀ k
  have h1 : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦
      1 + (|schemePath2DFrom v σ dt τ₀ ξ x₀ k 0| + |schemePath2DFrom v σ dt τ₀ ξ x₀ k 1|))
      probP2D :=
    (integrable_const (1 : ℝ)).add
      (((integrable_schemePath2DFrom v σ dt τ₀ x₀ k 0).abs).add
        ((integrable_schemePath2DFrom v σ dt τ₀ x₀ k 1).abs))
  have hdom : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦
      1 + ‖schemePath2DFrom v σ dt τ₀ ξ x₀ k‖) probP2D := by
    refine h1.mono' (by fun_prop) (Eventually.of_forall fun ξ ↦ ?_)
    have hnorm : ‖schemePath2DFrom v σ dt τ₀ ξ x₀ k‖ ≤
        |schemePath2DFrom v σ dt τ₀ ξ x₀ k 0| + |schemePath2DFrom v σ dt τ₀ ξ x₀ k 1| := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro c; fin_cases c <;> simp [Real.norm_eq_abs, abs_nonneg]
    rw [Real.norm_of_nonneg (by positivity)]
    linarith
  exact (integrable_map_measure (by fun_prop) hm.aemeasurable).mpr hdom

/-- Conditioning and integrability of measurable functions of `(X^k, ξ^k)` growing at most
linearly in `X^k` and polynomially in `ξ^k`. -/
theorem integrable_schemePath2DFrom_comp_noise (v : VelocityField 2) (σ dt τ₀ : ℝ)
    (x₀ : Fin 2 → ℝ) (k : ℕ) {Φ : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ} (hΦ_meas : Measurable Φ)
    {K : ℝ} {m : ℕ}
    (hΦ_bd : ∀ x ζ : Fin 2 → ℝ, |Φ (x, ζ)| ≤ K * (1 + ‖x‖) * (1 + ‖ζ‖) ^ m) :
    Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦ Φ (schemePath2DFrom v σ dt τ₀ ξ x₀ k, ξ k))
        (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) ∧
      (∫ ξ : ℕ → Fin 2 → ℝ, Φ (schemePath2DFrom v σ dt τ₀ ξ x₀ k, ξ k)
          ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D))) =
        ∫ ξ : ℕ → Fin 2 → ℝ,
          (∫ ζ : Fin 2 → ℝ, Φ (schemePath2DFrom v σ dt τ₀ ξ x₀ k, ζ) ∂stdGaussian2D)
          ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) := by
  let Xk := fun ξ : ℕ → Fin 2 → ℝ ↦ schemePath2DFrom v σ dt τ₀ ξ x₀ k
  have hXk_meas : Measurable Xk := measurable_schemePath2DFrom v σ dt τ₀ x₀ k
  have hZk_meas : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦ ξ k) := measurable_pi_apply k
  have hind := indepFun_schemePath2DFrom_step v σ dt τ₀ x₀ k
  have hprod_law : probP2D.map (fun ξ ↦ (Xk ξ, ξ k)) = (probP2D.map Xk).prod stdGaussian2D := by
    rw [hind.map_prod_eq_prod_map_map hXk_meas.aemeasurable hZk_meas.aemeasurable,
      Measure.infinitePi_map_eval]
  have hdom_x : Integrable (fun x : Fin 2 → ℝ ↦ K * (1 + ‖x‖)) (probP2D.map Xk) :=
    (integrable_norm_schemePath2DFrom_map v σ dt τ₀ x₀ k).const_mul K
  have hdom_z : Integrable (fun ζ : Fin 2 → ℝ ↦ (1 + ‖ζ‖) ^ m) stdGaussian2D :=
    integrable_one_add_norm_pow_stdGaussian2D m
  have hΦ_int : Integrable Φ ((probP2D.map Xk).prod stdGaussian2D) := by
    refine (hdom_x.mul_prod hdom_z).mono' hΦ_meas.aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hΦ_bd q.1 q.2).trans_eq (by ring)
  have h_int : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦ Φ (Xk ξ, ξ k)) probP2D := by
    have hΦ_map : Integrable Φ (probP2D.map fun ξ ↦ (Xk ξ, ξ k)) := by
      rwa [hprod_law]
    exact (integrable_map_measure hΦ_meas.aestronglyMeasurable
      (hXk_meas.prodMk hZk_meas).aemeasurable).mp hΦ_map
  have h1 : (∫ ξ : ℕ → Fin 2 → ℝ, Φ (Xk ξ, ξ k) ∂probP2D) =
      ∫ q : (Fin 2 → ℝ) × (Fin 2 → ℝ), Φ q ∂((probP2D.map Xk).prod stdGaussian2D) := by
    rw [← hprod_law, integral_map (hXk_meas.prodMk hZk_meas).aemeasurable
      hΦ_meas.aestronglyMeasurable]
  have hinner_meas :
      Measurable (fun x : Fin 2 → ℝ ↦ ∫ ζ : Fin 2 → ℝ, Φ (x, ζ) ∂stdGaussian2D) :=
    hΦ_meas.stronglyMeasurable.integral_prod_right'.measurable
  have h2 : (∫ q : (Fin 2 → ℝ) × (Fin 2 → ℝ), Φ q ∂((probP2D.map Xk).prod stdGaussian2D)) =
      ∫ ξ : ℕ → Fin 2 → ℝ, (∫ ζ : Fin 2 → ℝ, Φ (Xk ξ, ζ) ∂stdGaussian2D) ∂probP2D := by
    rw [MeasureTheory.integral_prod Φ hΦ_int,
      ← integral_map hXk_meas.aemeasurable hinner_meas.aestronglyMeasurable]
  exact ⟨h_int, h1.trans h2⟩

/-- First absolute moment bound `𝔼[|ξ k c|] ≤ 1` for standard normal increments. -/
theorem integral_abs_eval_coord_le (k : ℕ) (c : Fin 2) :
    ∫ ξ : ℕ → Fin 2 → ℝ, |ξ k c|
      ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) ≤ 1 := by
  have h1 : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦ (ξ k c) ^ 2) probP2D :=
    (memLp_eval_coord k c 2).integrable_sq
  have habs : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦ |ξ k c|) probP2D :=
    ((memLp_eval_coord k c 2).integrable one_le_two).abs
  have hdom : ∫ ξ : ℕ → Fin 2 → ℝ, |ξ k c| ∂probP2D ≤
      ∫ ξ : ℕ → Fin 2 → ℝ, ((1 : ℝ) + (ξ k c) ^ 2) / 2 ∂probP2D := by
    refine integral_mono habs (((integrable_const (1 : ℝ)).add h1).div_const 2) fun ξ ↦ ?_
    have hsq : 0 ≤ (|ξ k c| - 1) ^ 2 := sq_nonneg _
    have hs : |ξ k c| ^ 2 = (ξ k c) ^ 2 := sq_abs _
    linarith
  have hsq_int : (∫ ξ : ℕ → Fin 2 → ℝ, (ξ k c) ^ 2 ∂probP2D) = 1 := by
    have hm : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦ ξ k c) :=
      (measurable_pi_apply c).comp (measurable_pi_apply k)
    have hcomp := (integral_map hm.aemeasurable
      ((measurable_id (α := ℝ)).pow_const 2).aestronglyMeasurable (μ := probP2D)).symm
    rw [map_eval_coord_gaussianReal' k c] at hcomp
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := (1 : ℝ≥0))
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    have hv' : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by simpa using hv
    exact hcomp.trans hv'
  have hrhs : (∫ ξ : ℕ → Fin 2 → ℝ, ((1 : ℝ) + (ξ k c) ^ 2) / 2 ∂probP2D) = 1 := by
    rw [integral_div, integral_add (integrable_const 1) h1, integral_const, probReal_univ,
      one_smul, hsq_int]
    norm_num
  exact hdom.trans_eq hrhs

/-- Measurability of `(x, ζ) ↦ liftStep2D v σ dt τ ζ x`. -/
theorem measurable_liftStep2D_prod (v : VelocityField 2) (σ dt τ : ℝ) :
    Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ liftStep2D v σ dt τ q.2 q.1) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · simp_rw [liftStep2D_apply, liftStepDet2D_zero]
    exact ((measurable_pi_apply 0).comp measurable_fst |>.add
      (measurable_const.mul ((v.smooth 0).measurable.comp (measurable_spaceTimeLift.comp
        (measurable_const.prodMk measurable_fst))))).add
      (measurable_const.mul ((measurable_pi_apply 0).comp measurable_snd))
  · simp_rw [liftStep2D_apply, liftStepDet2D_one]
    have hmid : Measurable (fun x : Fin 2 → ℝ ↦
        ![x 0 + dt * v.val 0 (spaceTimeLift (τ + dt / 2) x), x 1]) := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      fin_cases j
      · exact (measurable_pi_apply 0).add (measurable_const.mul
          ((v.smooth 0).measurable.comp (measurable_spaceTimeLift.comp
            (measurable_const.prodMk measurable_id))))
      · exact measurable_pi_apply 1
    exact ((measurable_pi_apply 1).comp measurable_fst |>.add
      (measurable_const.mul ((v.smooth 1).measurable.comp (measurable_spaceTimeLift.comp
        (measurable_const.prodMk (hmid.comp measurable_fst)))))).add
      (measurable_const.mul ((measurable_pi_apply 1).comp measurable_snd))

end PathLpAndIndependence

/-! ### 2. Effective One-Step Drift and Step Increment Identity -/

section EffectiveDrift

/-- Effective one-step drift for component `c : Fin 2`: `v.val 0` when `c = 0`, and
`shiftedVel2 v dt` when `c = 1`. -/
def driftAtStep (v : VelocityField 2) (dt : ℝ) (c : Fin 2) : SpaceTimeTorus 2 → ℝ :=
  match c with
  | 0 => v.val 0
  | 1 => shiftedVel2 v dt

/-- Component `0` evaluation of `driftAtStep`. -/
@[simp] theorem driftAtStep_zero (v : VelocityField 2) (dt : ℝ) :
    driftAtStep v dt 0 = v.val 0 := by rfl

/-- Component `1` evaluation of `driftAtStep`. -/
@[simp] theorem driftAtStep_one (v : VelocityField 2) (dt : ℝ) :
    driftAtStep v dt 1 = shiftedVel2 v dt := by rfl

/-- Smoothness of `driftAtStep v dt c`. -/
theorem driftAtStep_smooth (v : VelocityField 2) (dt : ℝ) (c : Fin 2) :
    IsSmoothSpaceTime 2 (driftAtStep v dt c) := by
  fin_cases c
  · exact v.smooth 0
  · exact isSmoothSpaceTime_shiftedVel2 v dt

/-- Spatial zero-mean property of `driftAtStep v dt c`. -/
theorem driftAtStep_meanZero (v : VelocityField 2) (dt : ℝ) (c : Fin 2) :
    IsMeanZeroSpace 2 (driftAtStep v dt c) := by
  fin_cases c
  · exact v.meanZero 0
  · exact shiftedVel2_meanZero v dt

/-- Uniform sup-norm bound on `driftAtStep v dt c`. -/
theorem abs_driftAtStep_le (v : VelocityField 2) (dt : ℝ) (c : Fin 2) (p : SpaceTimeTorus 2) :
    |driftAtStep v dt c p| ≤ supNorm (v.val c) := by
  fin_cases c
  · exact abs_le_supNorm_of_continuous (v.smooth 0).continuous p
  · exact (abs_le_supNorm_of_continuous
      (isSmoothSpaceTime_shiftedVel2 v dt).continuous p).trans (supNorm_shiftedVel2_le v dt)

/-- Measurability of `x ↦ driftAtStep v dt c (spaceTimeLift τ x)`. -/
theorem measurable_driftAtStep_on_x (v : VelocityField 2) (dt τ : ℝ) (c : Fin 2) :
    Measurable (fun x : Fin 2 → ℝ ↦ driftAtStep v dt c (spaceTimeLift τ x)) :=
  (driftAtStep_smooth v dt c).measurable.comp (measurable_spaceTimeLift.comp
    (measurable_const.prodMk measurable_id))

/-- Exact one-step increment identity for component `c : Fin 2` along `schemePath2D` using
`driftAtStep`. -/
theorem schemePath2D_step_sub_eq (v : VelocityField 2) (σ dt : ℝ) (ξ : ℕ → Fin 2 → ℝ)
    (x₀ : Fin 2 → ℝ) (k : ℕ) (c : Fin 2) :
    schemePath2D v σ dt ξ x₀ (k + 1) c - schemePath2D v σ dt ξ x₀ k c =
      dt * driftAtStep v dt c
          (spaceTimeLift (((k : ℝ) + 1 / 2) * dt) (schemePath2D v σ dt ξ x₀ k)) +
        σ * Real.sqrt dt * ξ k c := by
  have htime : (k : ℝ) * dt + dt / 2 = ((k : ℝ) + 1 / 2) * dt := by ring
  rw [schemePath2D_succ, liftStep2D_apply]
  rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
  · rw [liftStepDet2D_zero, htime, driftAtStep_zero]
    ring
  · rw [liftStepDet2D_one, htime, driftAtStep_one, shiftedVel2_apply]
    simp only [spaceTimeLift_apply]
    have heq : v.val 1 (((((k : ℝ) + 1 / 2) * dt : ℝ) : UnitAddCircle),
        fun i : Fin 2 ↦ (![schemePath2D v σ dt ξ x₀ k 0 + dt * v.val 0
          (((((k : ℝ) + 1 / 2) * dt : ℝ) : UnitAddCircle),
            fun i ↦ (schemePath2D v σ dt ξ x₀ k i : UnitAddCircle)),
          schemePath2D v σ dt ξ x₀ k 1] i : UnitAddCircle)) =
        v.val 1 (((((k : ℝ) + 1 / 2) * dt : ℝ) : UnitAddCircle),
          ![(schemePath2D v σ dt ξ x₀ k 0 : UnitAddCircle) +
              ((dt * v.val 0 (((((k : ℝ) + 1 / 2) * dt : ℝ) : UnitAddCircle),
                fun i ↦ (schemePath2D v σ dt ξ x₀ k i : UnitAddCircle)) : ℝ) : UnitAddCircle),
            (schemePath2D v σ dt ξ x₀ k 1 : UnitAddCircle)]) := by
      congr 2; ext j; fin_cases j <;> simp [QuotientAddGroup.mk_add]
    rw [heq]
    ring

end EffectiveDrift

end Papers.arxiv_2106_00953
