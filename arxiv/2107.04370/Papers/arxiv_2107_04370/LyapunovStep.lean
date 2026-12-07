module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomeng Chen, Lingying Huang, Lidong He,
   Subhrakanti Dey, Ling Shi, "A Differential Private Method for Distributed Optimization in
   Directed Networks via State Decomposition", arXiv:2107.04370 (v2),
   https://arxiv.org/abs/2107.04370. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04370.Convergence

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Trajectory Measurability, Horizon Integrability, and Average Gradient-Track Bound

Establishes measurability and quadratic noise domination for `sdLyapVec`, Bochner integrability
over the finite-horizon product noise measure `noiseHorizonMeasure θ K`, coordinate-wise
conditional expectation monotonicity `integral_pi_coord_mono`, and Lemma 2's conditional average
gradient-tracking second-moment bound `integral_avgGradTrack_sq_le` (`(40)`, `\label{bary}`) used in
Lemma 9 (`\label{mainl}`, Appendix `\label{ap1}`).

## Main declarations

* `Papers.arxiv_2107_04370.sdLyapVec_measurable_and_sq_bound`: measurability and quadratic noise
  growth bound for each component of `sdLyapVec`.
* `Papers.arxiv_2107_04370.integrable_sdLyapVec_horizon`: Bochner integrability of `sdLyapVec`
  under `noiseHorizonMeasure θ K`.
* `Papers.arxiv_2107_04370.integral_pi_coord_mono`: coordinate-wise conditional expectation
  monotonicity over `noiseHorizonMeasure θ K`.
* `Papers.arxiv_2107_04370.integral_avgGradTrack_sq_le`: conditional second-moment bound
  `(40)` on `𝔼[‖ȳ_k‖₂² | ℱ_k]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix InnerProductSpace NNReal

namespace Papers.arxiv_2107_04370

/-- Per-step noise vector `Fin n → EuclideanSpace ℝ (Fin p)` across all `n` agents. -/
abbrev StepVec (n p : ℕ) := Fin n → EuclideanSpace ℝ (Fin p)

/-! ### 1. Trajectory Measurability and Quadratic Noise Growth -/

section LyapunovMeasurability

private lemma norm_matAct_le {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℕ}
    (M : Matrix ι κ ℝ) (X : κ → EuclideanSpace ℝ (Fin p)) :
    ‖matAct M X‖ ≤ (∑ i : ι, ∑ j : κ, |M i j|) * ‖X‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hrow : ‖matAct M X i‖ ≤ (∑ j : κ, |M i j|) * ‖X‖ := by
    rw [matAct_apply, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm X j) (abs_nonneg _))
  have hsum_le : ∑ j : κ, |M i j| ≤ ∑ a : ι, ∑ j : κ, |M a j| :=
    Finset.single_le_sum (f := fun a : ι ↦ ∑ j : κ, |M a j|)
      (fun a _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  exact hrow.trans (mul_le_mul_of_nonneg_right hsum_le (norm_nonneg X))

/-- Measurability of the `k`-step `SD-Push-Pull` trajectory as a function of the noise
sequence `ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)`. -/
lemma measurable_sdPushPullTraj_aux {n p : ℕ}
    (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hg : ∀ i : Fin n, Measurable (g i)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    Measurable fun ξ : ℕ → StepVec n p ↦ sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k := by
  let tr := sdPushPullTraj (p := p) R Ctilde α β g η x₀ y₀α y₀β
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hx := measurable_fst.comp ih
    have hyα := measurable_fst.comp (measurable_snd.comp ih)
    have hyβ := measurable_snd.comp (measurable_snd.comp ih)
    have hyαNext : Measurable fun ξ ↦ (tr ξ (k + 1)).2.1 := Measurable.of_eval fun i ↦ by
      simp only [tr, sdPushPullTraj_succ, sdPushPullStep_def]
      exact ((Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply j).comp hyα).const_smul (Ctilde i j)).add
        (((measurable_pi_apply i).comp hyβ).const_smul (1 - β i))).add
        ((measurable_pi_apply i).comp (measurable_pi_apply k))
    have hyβNext : Measurable fun ξ ↦ (tr ξ (k + 1)).2.2 := Measurable.of_eval fun i ↦ by
      simp only [tr, sdPushPullTraj_succ, sdPushPullStep_def]
      exact ((((measurable_pi_apply i).comp hyα).const_smul (α i)).add
        (((measurable_pi_apply i).comp hyβ).const_smul (β i))).add
        ((hg i).comp ((measurable_pi_apply i).comp hx))
    have hxNext : Measurable fun ξ ↦ (tr ξ (k + 1)).1 := Measurable.of_eval fun i ↦ by
      simp only [tr, sdPushPullTraj_succ, sdPushPullStep_def]
      exact Finset.measurable_sum Finset.univ fun j _ ↦ (((measurable_pi_apply j).comp hx).sub
        ((((measurable_pi_apply j).comp hyαNext).sub
          ((measurable_pi_apply j).comp hyα)).const_smul η)).const_smul (R i j)
    exact hxNext.prodMk (hyαNext.prodMk hyβNext)

private lemma sdPushPullTraj_norm_bound {n p : ℕ} {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p)) (m : ℕ) :
    ∃ C_m D_m : ℝ, 0 ≤ C_m ∧ 0 ≤ D_m ∧ ∀ ξ : ℕ → StepVec n p,
      ‖(sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ m).1‖ +
      ‖(sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ m).2.1‖ +
      ‖(sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ m).2.2‖ ≤
        C_m + D_m * ∑ t ∈ Finset.range m, ∑ i : Fin n, ‖ξ t i‖ := by
  induction m with
  | zero =>
    refine ⟨‖x₀‖ + ‖y₀α‖ + ‖y₀β‖, 0, by positivity, le_rfl,
      fun _ ↦ by simp [sdPushPullTraj_zero]⟩
  | succ m ih =>
    obtain ⟨C_m, D_m, hCm, hDm, hbd⟩ := ih
    let cC := ∑ i : Fin n, ∑ j : Fin n, |Ctilde i j|
    let cR := ∑ i : Fin n, ∑ j : Fin n, |R i j|
    let c1β := ∑ i : Fin n, |1 - β i|
    let cα := ∑ i : Fin n, |α i|
    let cβ := ∑ i : Fin n, |β i|
    let cG0 := ∑ i : Fin n, ‖g i 0‖
    let K_mat : ℝ :=
      cC + c1β + cα + cβ + L + cR * (1 + |η| * (cC + c1β + 1)) + cR * |η| + 1
    have hK_nn : 0 ≤ K_mat := by have := hCost.2.1; positivity
    refine ⟨K_mat * C_m + cG0, K_mat * D_m + K_mat, by positivity, by positivity, fun ξ ↦ ?_⟩
    set s := sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ m
    have hsmul_bd (w : Fin n → ℝ) (X : StepVec n p) :
        ‖fun i ↦ w i • X i‖ ≤ (∑ i : Fin n, |w i|) * ‖X‖ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; rw [norm_smul, Real.norm_eq_abs]
      calc
        |w i| * ‖X i‖ ≤ |w i| * ‖X‖ :=
          mul_le_mul_of_nonneg_left (norm_le_pi_norm X i) (abs_nonneg _)
        _ ≤ (∑ j : Fin n, |w j|) * ‖X‖ :=
          mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun j : Fin n ↦ |w j|)
              (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)) (norm_nonneg X)
    have hyα_bd : ‖(sdPushPullStep R Ctilde α β g η (ξ m) s).2.1‖ ≤
        cC * ‖s.2.1‖ + c1β * ‖s.2.2‖ + ∑ i : Fin n, ‖ξ m i‖ := by
      rw [sdPushPullStep_def]; dsimp only [cC, c1β]
      have hξm : ‖ξ m‖ ≤ ∑ i : Fin n, ‖ξ m i‖ :=
        (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun i ↦
          Finset.single_le_sum (f := fun j : Fin n ↦ ‖ξ m j‖)
            (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_matAct_le Ctilde s.2.1)
          (hsmul_bd (fun i ↦ 1 - β i) s.2.2))) hξm)
    have hyβ_bd : ‖(sdPushPullStep R Ctilde α β g η (ξ m) s).2.2‖ ≤
        cα * ‖s.2.1‖ + cβ * ‖s.2.2‖ + L * ‖s.1‖ + cG0 := by
      have hg_bd : ‖fun i : Fin n ↦ g i (s.1 i)‖ ≤ L * ‖s.1‖ + cG0 := by
        rw [pi_norm_le_iff_of_nonneg (by have := hCost.2.1; positivity)]
        intro i
        have h1 := hCost.norm_grad_sub_le i (s.1 i) 0
        simp only [sub_zero] at h1
        have h2 : ‖g i (s.1 i)‖ ≤ ‖g i (s.1 i) - g i 0‖ + ‖g i 0‖ := by
          simpa using norm_add_le (g i (s.1 i) - g i 0) (g i 0)
        have h3 : ‖g i (s.1 i) - g i 0‖ ≤ L * ‖s.1‖ :=
          h1.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm s.1 i) hCost.2.1.le)
        have h4 : ‖g i 0‖ ≤ cG0 :=
          Finset.single_le_sum (f := fun j : Fin n ↦ ‖g j 0‖)
            (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
        linarith
      have h12 : ‖(fun i ↦ α i • s.2.1 i) + (fun i ↦ β i • s.2.2 i)‖ ≤
          cα * ‖s.2.1‖ + cβ * ‖s.2.2‖ :=
        (norm_add_le _ _).trans (add_le_add (hsmul_bd α s.2.1) (hsmul_bd β s.2.2))
      have h123 : ‖(fun i ↦ α i • s.2.1 i) + (fun i ↦ β i • s.2.2 i) + (fun i ↦ g i (s.1 i))‖ ≤
          cα * ‖s.2.1‖ + cβ * ‖s.2.2‖ + L * ‖s.1‖ + cG0 := by
        have h := (norm_add_le _ _).trans (add_le_add h12 hg_bd)
        linarith
      exact h123
    have hx_bd : ‖(sdPushPullStep R Ctilde α β g η (ξ m) s).1‖ ≤
        cR * (‖s.1‖ + |η| * (cC * ‖s.2.1‖ + c1β * ‖s.2.2‖ +
          (∑ i : Fin n, ‖ξ m i‖) + ‖s.2.1‖)) := by
      have hsm : ‖η • ((sdPushPullStep R Ctilde α β g η (ξ m) s).2.1 - s.2.1)‖ =
          |η| * ‖(sdPushPullStep R Ctilde α β g η (ξ m) s).2.1 - s.2.1‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      have hx1 : (sdPushPullStep R Ctilde α β g η (ξ m) s).1 =
          matAct R (s.1 - η • ((sdPushPullStep R Ctilde α β g η (ξ m) s).2.1 - s.2.1)) := rfl
      rw [hx1]
      refine (norm_matAct_le R _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) (by positivity))
      rw [hsm]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add hyα_bd le_rfl)) (abs_nonneg _)
    simp only [sdPushPullTraj_succ, Finset.sum_range_succ]
    change ‖(sdPushPullStep R Ctilde α β g η (ξ m) s).1‖ +
        ‖(sdPushPullStep R Ctilde α β g η (ξ m) s).2.1‖ +
        ‖(sdPushPullStep R Ctilde α β g η (ξ m) s).2.2‖ ≤
      (K_mat * C_m + cG0) +
        (K_mat * D_m + K_mat) *
          ((∑ t ∈ Finset.range m, ∑ i : Fin n, ‖ξ t i‖) + ∑ i : Fin n, ‖ξ m i‖)
    have hstep_bd : ‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖ ≤
        C_m + D_m * ∑ t ∈ Finset.range m, ∑ i : Fin n, ‖ξ t i‖ := hbd ξ
    have hs1 := norm_nonneg s.1
    have hs2 := norm_nonneg s.2.1
    have hs3 := norm_nonneg s.2.2
    have hξs : 0 ≤ ∑ i : Fin n, ‖ξ m i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    have hcC : 0 ≤ cC := by positivity
    have hcR : 0 ≤ cR := by positivity
    have hc1β : 0 ≤ c1β := by positivity
    have hcα : 0 ≤ cα := by positivity
    have hcβ : 0 ≤ cβ := by positivity
    have hL : 0 ≤ L := hCost.2.1.le
    have hx_bd2 : ‖(sdPushPullStep R Ctilde α β g η (ξ m) s).1‖ ≤
        cR * (1 + |η| * (cC + c1β + 1)) * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) +
          cR * |η| * (∑ i : Fin n, ‖ξ m i‖) := by
      have hinner : ‖s.1‖ + |η| * (cC * ‖s.2.1‖ + c1β * ‖s.2.2‖ +
          (∑ i : Fin n, ‖ξ m i‖) + ‖s.2.1‖) ≤
          (1 + |η| * (cC + c1β + 1)) * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) +
            |η| * (∑ i : Fin n, ‖ξ m i‖) := by
        have h1 : cC * ‖s.2.1‖ ≤ cC * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hcC
        have h2 : c1β * ‖s.2.2‖ ≤ c1β * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hc1β
        have h3 : cC * ‖s.2.1‖ + c1β * ‖s.2.2‖ + (∑ i : Fin n, ‖ξ m i‖) + ‖s.2.1‖ ≤
            (cC + c1β + 1) * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) + ∑ i : Fin n, ‖ξ m i‖ := by
          rw [add_mul, add_mul, one_mul]; linarith
        have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg η)
        rw [mul_add, add_mul, one_mul] at h4 ⊢
        linarith
      calc
        ‖(sdPushPullStep R Ctilde α β g η (ξ m) s).1‖ ≤
            cR * (‖s.1‖ + |η| * (cC * ‖s.2.1‖ + c1β * ‖s.2.2‖ +
              (∑ i : Fin n, ‖ξ m i‖) + ‖s.2.1‖)) := hx_bd
        _ ≤ cR * ((1 + |η| * (cC + c1β + 1)) * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) +
              |η| * (∑ i : Fin n, ‖ξ m i‖)) :=
            mul_le_mul_of_nonneg_left hinner hcR
        _ = cR * (1 + |η| * (cC + c1β + 1)) * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) +
              cR * |η| * (∑ i : Fin n, ‖ξ m i‖) := by ring
    have hsum3 : ‖(sdPushPullStep R Ctilde α β g η (ξ m) s).1‖ +
        ‖(sdPushPullStep R Ctilde α β g η (ξ m) s).2.1‖ +
        ‖(sdPushPullStep R Ctilde α β g η (ξ m) s).2.2‖ ≤
        K_mat * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) + K_mat * (∑ i : Fin n, ‖ξ m i‖) + cG0 := by
      have hyα2 : ‖(sdPushPullStep R Ctilde α β g η (ξ m) s).2.1‖ ≤
          (cC + c1β) * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) + 1 * (∑ i : Fin n, ‖ξ m i‖) := by
        have : cC * ‖s.2.1‖ ≤ cC * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hcC
        have : c1β * ‖s.2.2‖ ≤ c1β * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hc1β
        rw [add_mul, one_mul]; linarith
      have hyβ2 : ‖(sdPushPullStep R Ctilde α β g η (ξ m) s).2.2‖ ≤
          (cα + cβ + L) * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) + cG0 := by
        have : cα * ‖s.2.1‖ ≤ cα * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hcα
        have : cβ * ‖s.2.2‖ ≤ cβ * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hcβ
        have : L * ‖s.1‖ ≤ L * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hL
        rw [add_mul, add_mul]; linarith
      have hK_split1 : K_mat * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) =
          (cC + c1β) * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) +
          (cα + cβ + L) * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) +
          cR * (1 + |η| * (cC + c1β + 1)) * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) +
          (cR * |η| + 1) * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) := by dsimp only [K_mat]; ring
      have hK_split2 : K_mat * (∑ i : Fin n, ‖ξ m i‖) =
          (cC + c1β + cα + cβ + L + cR * (1 + |η| * (cC + c1β + 1))) * (∑ i : Fin n, ‖ξ m i‖) +
          cR * |η| * (∑ i : Fin n, ‖ξ m i‖) + 1 * (∑ i : Fin n, ‖ξ m i‖) := by
        dsimp only [K_mat]; ring
      have hpos1 : 0 ≤ (cR * |η| + 1) * (‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖) := by positivity
      have hpos2 : 0 ≤ (cC + c1β + cα + cβ + L + cR * (1 + |η| * (cC + c1β + 1))) *
          (∑ i : Fin n, ‖ξ m i‖) := by positivity
      linarith
    have hmulK := mul_le_mul_of_nonneg_left hstep_bd hK_nn
    have hpos3 : 0 ≤ K_mat * D_m * (∑ i : Fin n, ‖ξ m i‖) :=
      mul_nonneg (mul_nonneg hK_nn hDm) hξs
    have hpos4 : 0 ≤ K_mat * ∑ t ∈ Finset.range m, ∑ i : Fin n, ‖ξ t i‖ :=
      mul_nonneg hK_nn (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hgoal_eq : (K_mat * C_m + cG0) +
        (K_mat * D_m + K_mat) *
          ((∑ t ∈ Finset.range m, ∑ i : Fin n, ‖ξ t i‖) + ∑ i : Fin n, ‖ξ m i‖) =
        K_mat * (C_m + D_m * ∑ t ∈ Finset.range m, ∑ i : Fin n, ‖ξ t i‖) +
          K_mat * (∑ i : Fin n, ‖ξ m i‖) + cG0 +
          K_mat * D_m * (∑ i : Fin n, ‖ξ m i‖) +
          K_mat * ∑ t ∈ Finset.range m, ∑ i : Fin n, ‖ξ t i‖ := by ring
    linarith

private lemma inducedMatNorm_le_const_mul_norm {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {ν : (ι → ℝ) → ℝ} (hν : IsVectorNorm ν) (Z : ι → EuclideanSpace ℝ (Fin p)) :
    inducedMatNorm ν Z ≤ Real.sqrt p * (∑ i : ι, ν (Pi.single i 1)) * ‖Z‖ := by
  have hsum_nn : 0 ≤ ∑ i : ι, ν (Pi.single i 1) :=
    Finset.sum_nonneg fun i _ ↦ hν.nonneg (Pi.single i 1)
  have hcol (r : Fin p) : ν (fun i ↦ Z i r) ≤ (∑ i : ι, ν (Pi.single i 1)) * ‖Z‖ := by
    have heq : (fun i : ι ↦ Z i r) = ∑ i : ι, (Z i r) • (Pi.single i (1 : ℝ) : ι → ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [heq]; refine (hν.sum_le Finset.univ _).trans ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hν.smul, mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs _).symm.trans_le
        ((PiLp.norm_apply_le (Z i) r).trans (norm_le_pi_norm Z i)))
      (hν.nonneg _)
  suffices hsq : (inducedMatNorm ν Z) ^ 2 ≤
      (Real.sqrt p * (∑ i : ι, ν (Pi.single i 1)) * ‖Z‖) ^ 2 by
    have h1 := inducedMatNorm_nonneg ν Z
    have h2 : 0 ≤ Real.sqrt p * (∑ i : ι, ν (Pi.single i 1)) * ‖Z‖ := by positivity
    nlinarith
  rw [inducedMatNorm_sq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    ∑ r : Fin p, (ν (fun i ↦ Z i r)) ^ 2
        ≤ ∑ _ : Fin p, ((∑ i : ι, ν (Pi.single i 1)) * ‖Z‖) ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ by
            have := hcol r; nlinarith [hν.nonneg (fun i ↦ Z i r), norm_nonneg Z]
    _ = (p : ℝ) * ((∑ i : ι, ν (Pi.single i 1)) * ‖Z‖) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = (p : ℝ) * (∑ i : ι, ν (Pi.single i 1)) ^ 2 * ‖Z‖ ^ 2 := by ring

private lemma measurable_sdLyapVec {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    {normR' : (Fin n → ℝ) → ℝ} (hnormR' : IsVectorNorm normR')
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} (hnormC' : IsVectorNorm normC')
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) (m : ℕ) (i : Fin 3) :
    Measurable (fun ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p) ↦
      sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ m i) := by
  have hm0 := measurable_sdPushPullTraj_aux R Ctilde α β hCost.measurable_grad η x₀ y₀α y₀β m
  have hm1 := measurable_sdPushPullTraj_aux R Ctilde α β hCost.measurable_grad η x₀ y₀α y₀β (m + 1)
  have hmx : Measurable (fun ξ : ℕ → StepVec n p ↦
      (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ m).1) := measurable_fst.comp hm0
  have hmyt : Measurable (fun ξ : ℕ → StepVec n p ↦
      gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ m) :=
    (Measurable.of_eval fun a ↦ match a with
      | Sum.inl j => (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp hm1))
      | Sum.inr j =>
          (measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp hm1))).sub
      (Measurable.of_eval fun a ↦ match a with
        | Sum.inl j => (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp hm0))
        | Sum.inr j =>
            (measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp hm0)))
  have hmavgX : Measurable (fun ξ : ℕ → StepVec n p ↦
      weightedAvgX u (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ m).1) :=
    (Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp hmx).const_smul (u j)).const_smul (1 / (n : ℝ))
  have hmavgY : Measurable (fun ξ : ℕ → StepVec n p ↦
      avgGradTrack (gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ m)) :=
    (Finset.measurable_sum Finset.univ fun a _ ↦
      (measurable_pi_apply a).comp hmyt).const_smul (1 / (n : ℝ))
  fin_cases i
  · exact ((hmavgX.sub measurable_const).norm).pow_const 2
  · exact ((Finset.measurable_sum Finset.univ fun r _ ↦
      (hnormR'.continuous.measurable.comp (Measurable.of_eval fun j ↦
        (measurable_pi_apply r).comp ((WithLp.measurable_ofLp 2 _).comp
          (((measurable_pi_apply j).comp hmx).sub hmavgX)))).pow_const 2).sqrt).pow_const 2
  · exact ((Finset.measurable_sum Finset.univ fun r _ ↦
      (hnormC'.continuous.measurable.comp (Measurable.of_eval fun a ↦
        (measurable_pi_apply r).comp ((WithLp.measurable_ofLp 2 _).comp
          (((measurable_pi_apply a).comp hmyt).sub
            (hmavgY.const_smul (v a)))))).pow_const 2).sqrt).pow_const 2

private lemma sq_bound_of_sqrt_le {x a b S : ℝ} (hx0 : 0 ≤ x)
    (hlin : Real.sqrt x ≤ a + b * S) :
    x ≤ 2 * a ^ 2 + 2 * b ^ 2 * S ^ 2 := by
  have h1 : x ≤ (a + b * S) ^ 2 := by
    have h2 : (Real.sqrt x) ^ 2 ≤ (a + b * S) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (Real.sqrt_nonneg x) hlin
    rwa [Real.sq_sqrt hx0] at h2
  have h3 : 0 ≤ (a - b * S) ^ 2 := sq_nonneg (a - b * S)
  linarith [show (a + b * S) ^ 2 + (a - b * S) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 * S ^ 2 by ring]

/-- Measurability and quadratic noise bound for each component of `sdLyapVec`. -/
theorem sdLyapVec_measurable_and_sq_bound {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    {normR' : (Fin n → ℝ) → ℝ} (hnormR' : IsVectorNorm normR')
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} (hnormC' : IsVectorNorm normC')
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) (m : ℕ) (i : Fin 3) :
    Measurable (fun ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p) ↦
      sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ m i) ∧
    ∃ A_m B_m : ℝ, 0 ≤ A_m ∧ 0 ≤ B_m ∧ ∀ ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p),
      sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ m i ≤
        A_m + B_m * ∑ t ∈ Finset.range (m + 2), ∑ j : Fin n, ‖ξ t j‖ ^ 2 := by
  refine ⟨measurable_sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC' u v m i, ?_⟩
  obtain ⟨C0, D0, hC0, hD0, hb0⟩ :=
    sdPushPullTraj_norm_bound hCost R Ctilde α β η x₀ y₀α y₀β m
  obtain ⟨C1, D1, hC1, hD1, hb1⟩ :=
    sdPushPullTraj_norm_bound hCost R Ctilde α β η x₀ y₀α y₀β (m + 1)
  let CR := Real.sqrt p * ∑ j : Fin n, normR' (Pi.single j 1)
  let CC := Real.sqrt p * ∑ a : Fin n ⊕ Fin n, normC' (Pi.single a 1)
  let Cu := (∑ j : Fin n, |u j|) / (n : ℝ)
  let Cv := Finset.univ.sup' Finset.univ_nonempty (fun a : Fin n ⊕ Fin n ↦ |v a|)
  let M_fac := (1 + CR + CC) * (1 + Cu + 2 * Cv)
  let K0 := M_fac * (C0 + C1 + ‖optimalPoint hCost‖ + 1)
  let K1 := M_fac * (D0 + D1 + 1)
  have hCR : 0 ≤ CR := by
    have : 0 ≤ ∑ j : Fin n, normR' (Pi.single j 1) :=
      Finset.sum_nonneg fun j _ ↦ hnormR'.nonneg _
    positivity
  have hCC : 0 ≤ CC := by
    have : 0 ≤ ∑ a : Fin n ⊕ Fin n, normC' (Pi.single a 1) :=
      Finset.sum_nonneg fun a _ ↦ hnormC'.nonneg _
    positivity
  have hCv : 0 ≤ Cv :=
    (abs_nonneg _).trans (Finset.le_sup' (fun b : Fin n ⊕ Fin n ↦ |v b|)
      (Finset.mem_univ (Sum.inl (0 : Fin n))))
  have hCu : 0 ≤ Cu := by positivity
  have hM_nn : 0 ≤ M_fac := by positivity
  have hK0 : 0 ≤ K0 := by positivity
  have hK1 : 0 ≤ K1 := by positivity
  refine ⟨2 * K0 ^ 2, 2 * K1 ^ 2 * ((m + 2) * n : ℝ), by positivity, by positivity, fun ξ ↦ ?_⟩
  set xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ m).1
  set ytk := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ m
  let Sξ := ∑ t ∈ Finset.range (m + 2), ∑ j : Fin n, ‖ξ t j‖
  have hSξ : 0 ≤ Sξ := by positivity
  have hsub_le (r : ℕ) (hr : r ≤ m + 2) :
      ∑ t ∈ Finset.range r, ∑ j : Fin n, ‖ξ t j‖ ≤ Sξ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr) fun _ _ _ ↦ by positivity
  have hxk_bd : ‖xk‖ ≤ C0 + D0 * Sξ := by
    have h0 := hb0 ξ
    have hs := mul_le_mul_of_nonneg_left (hsub_le m (by omega)) hD0
    have := norm_nonneg (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ m).2.1
    have := norm_nonneg (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ m).2.2
    linarith
  have hytk_bd : ‖ytk‖ ≤ (C0 + C1) + (D0 + D1) * Sξ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    have h0 := hb0 ξ
    have h1 := hb1 ξ
    have hs0 := mul_le_mul_of_nonneg_left (hsub_le m (by omega)) hD0
    have hs1 := mul_le_mul_of_nonneg_left (hsub_le (m + 1) (by omega)) hD1
    have := norm_nonneg (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ (m + 1)).1
    have := norm_nonneg (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ m).1
    rw [add_mul]
    cases a with
    | inl j =>
      simp only [ytk, gradDiffTraj_def, stackedY_def, Pi.sub_apply, Sum.elim_inl]
      have ha1 := norm_le_pi_norm (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ (m + 1)).2.1 j
      have ha0 := norm_le_pi_norm (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ m).2.1 j
      have := norm_nonneg (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ (m + 1)).2.2
      have := norm_nonneg (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ m).2.2
      exact (norm_sub_le _ _).trans (by linarith)
    | inr j =>
      simp only [ytk, gradDiffTraj_def, stackedY_def, Pi.sub_apply, Sum.elim_inr]
      have ha1 := norm_le_pi_norm (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ (m + 1)).2.2 j
      have ha0 := norm_le_pi_norm (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ m).2.2 j
      have := norm_nonneg (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ (m + 1)).2.1
      have := norm_nonneg (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ m).2.1
      exact (norm_sub_le _ _).trans (by linarith)
  have havgX_bd : ‖weightedAvgX u xk‖ ≤ Cu * ‖xk‖ := by
    rw [weightedAvgX_def, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
    change ‖∑ j : Fin n, u j • xk j‖ / (n : ℝ) ≤ ((∑ j : Fin n, |u j|) / (n : ℝ)) * ‖xk‖
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right
      ((norm_sum_le (Finset.univ : Finset (Fin n)) (fun j ↦ u j • xk j)).trans ?_)
      (Nat.cast_nonneg _)
    exact (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm xk j) (abs_nonneg _)).trans_eq
      (Finset.sum_mul _ _ _).symm
  have havgY_bd : ‖avgGradTrack ytk‖ ≤ 2 * ‖ytk‖ := by
    rw [avgGradTrack_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hsum2 : ‖∑ a : Fin n ⊕ Fin n, ytk a‖ ≤ 2 * (n : ℝ) * ‖ytk‖ :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ ↦ norm_le_pi_norm ytk a).trans
        (by simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_sum, two_mul, add_mul]))
    calc
      1 / (n : ℝ) * ‖∑ a : Fin n ⊕ Fin n, ytk a‖ ≤ 1 / (n : ℝ) * (2 * (n : ℝ) * ‖ytk‖) := by
        gcongr
      _ = 2 * ‖ytk‖ := by field_simp [hn_pos.ne']
  let B_base := (C0 + C1 + ‖optimalPoint hCost‖ + 1) + (D0 + D1 + 1) * Sξ
  have hB_nn : 0 ≤ B_base := by dsimp only [B_base]; positivity
  have hCu_nn : 0 ≤ 1 + Cu + 2 * Cv := by positivity
  have hxk_B : ‖xk‖ ≤ B_base := by
    dsimp only [B_base]
    have h1 : D0 * Sξ ≤ (D0 + D1 + 1) * Sξ := mul_le_mul_of_nonneg_right (by linarith) hSξ
    have h2 : 0 ≤ C1 + ‖optimalPoint hCost‖ + 1 := by positivity
    linarith
  have hytk_B : ‖ytk‖ ≤ B_base := by
    dsimp only [B_base]
    have h1 : (D0 + D1) * Sξ ≤ (D0 + D1 + 1) * Sξ := mul_le_mul_of_nonneg_right (by linarith) hSξ
    have h2 : 0 ≤ ‖optimalPoint hCost‖ + 1 := by positivity
    linarith
  have hlin : Real.sqrt (sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ m i) ≤
      K0 + K1 * Sξ := by
    have hK_eq : K0 + K1 * Sξ = M_fac * B_base := by dsimp only [K0, K1, B_base]; ring
    rw [hK_eq]
    rcases i with ⟨_ | _ | _ | k, hk⟩
    · change Real.sqrt (‖(weightedAvgX u xk : EuclideanSpace ℝ (Fin p)) - optimalPoint hCost‖ ^ 2) ≤
        M_fac * B_base
      rw [Real.sqrt_sq (norm_nonneg _)]
      have htri : ‖(weightedAvgX u xk : EuclideanSpace ℝ (Fin p)) - optimalPoint hCost‖ ≤
          ‖weightedAvgX u xk‖ + ‖optimalPoint hCost‖ :=
        norm_sub_le (weightedAvgX u xk : EuclideanSpace ℝ (Fin p)) (optimalPoint hCost)
      have hsub : ‖weightedAvgX u xk‖ + ‖optimalPoint hCost‖ ≤ (1 + Cu + 2 * Cv) * B_base := by
        have h1 : Cu * ‖xk‖ ≤ Cu * B_base := mul_le_mul_of_nonneg_left hxk_B hCu
        have h2 : ‖optimalPoint hCost‖ ≤ 1 * B_base := by
          dsimp only [B_base]
          linarith [show 0 ≤ C0 + C1 + 1 + (D0 + D1 + 1) * Sξ by positivity]
        have h3 : 0 ≤ 2 * Cv * B_base := by positivity
        rw [add_mul, add_mul]; linarith
      have h1_le : 1 ≤ 1 + CR + CC := by linarith
      exact htri.trans (hsub.trans (by
        simpa [M_fac, mul_assoc] using mul_le_mul_of_nonneg_right h1_le (mul_nonneg hCu_nn hB_nn)))
    · change Real.sqrt ((inducedMatNorm normR' (fun j ↦ xk j - weightedAvgX u xk)) ^ 2) ≤
        M_fac * B_base
      rw [Real.sqrt_sq (inducedMatNorm_nonneg _ _)]
      have h1 : inducedMatNorm normR' (fun j ↦ xk j - weightedAvgX u xk) ≤
          CR * ‖(fun j : Fin n ↦ xk j - weightedAvgX u xk)‖ :=
        inducedMatNorm_le_const_mul_norm hnormR' (fun j ↦ xk j - weightedAvgX u xk)
      have h2 : ‖(fun j : Fin n ↦ xk j - weightedAvgX u xk)‖ ≤ ‖xk‖ + ‖weightedAvgX u xk‖ :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦
          (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm xk j) le_rfl)
      have h3 : ‖xk‖ + ‖weightedAvgX u xk‖ ≤ (1 + Cu + 2 * Cv) * B_base := by
        have hcu : Cu * ‖xk‖ ≤ Cu * B_base := mul_le_mul_of_nonneg_left hxk_B hCu
        have hcv : 0 ≤ 2 * Cv * B_base := by positivity
        rw [add_mul, add_mul, one_mul]; linarith
      have hCR_le : CR ≤ 1 + CR + CC := by linarith
      exact h1.trans ((mul_le_mul_of_nonneg_left (h2.trans h3) hCR).trans (by
        simpa [M_fac, mul_assoc] using mul_le_mul_of_nonneg_right hCR_le
          (mul_nonneg hCu_nn hB_nn)))
    · change Real.sqrt ((inducedMatNorm normC' (fun a ↦ ytk a - v a • avgGradTrack ytk)) ^ 2) ≤
        M_fac * B_base
      rw [Real.sqrt_sq (inducedMatNorm_nonneg _ _)]
      have h1 : inducedMatNorm normC' (fun a ↦ ytk a - v a • avgGradTrack ytk) ≤
          CC * ‖(fun a : Fin n ⊕ Fin n ↦ ytk a - v a • avgGradTrack ytk)‖ :=
        inducedMatNorm_le_const_mul_norm hnormC' (fun a ↦ ytk a - v a • avgGradTrack ytk)
      have h2 : ‖(fun a : Fin n ⊕ Fin n ↦ ytk a - v a • avgGradTrack ytk)‖ ≤
          ‖ytk‖ + Cv * ‖avgGradTrack ytk‖ :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a ↦
          (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm ytk a) (by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right
              (Finset.le_sup' (fun b : Fin n ⊕ Fin n ↦ |v b|) (Finset.mem_univ a))
              (norm_nonneg _)))
      have h3 : ‖ytk‖ + Cv * ‖avgGradTrack ytk‖ ≤ (1 + Cu + 2 * Cv) * B_base := by
        have hcv1 : Cv * ‖avgGradTrack ytk‖ ≤ Cv * (2 * ‖ytk‖) :=
          mul_le_mul_of_nonneg_left havgY_bd hCv
        have hcv2 : 2 * Cv * ‖ytk‖ ≤ 2 * Cv * B_base :=
          mul_le_mul_of_nonneg_left hytk_B (by positivity)
        have hcu : 0 ≤ Cu * B_base := by positivity
        rw [add_mul, add_mul, one_mul]; linarith
      have hCC_le : CC ≤ 1 + CR + CC := by linarith
      exact h1.trans ((mul_le_mul_of_nonneg_left (h2.trans h3) hCC).trans (by
        simpa [M_fac, mul_assoc] using mul_le_mul_of_nonneg_right hCC_le
          (mul_nonneg hCu_nn hB_nn)))
    · omega
  have hcs : Sξ ^ 2 ≤ ((m + 2) * n : ℝ) * ∑ t ∈ Finset.range (m + 2), ∑ j : Fin n, ‖ξ t j‖ ^ 2 := by
    let S_idx := Finset.range (m + 2) ×ˢ (Finset.univ : Finset (Fin n))
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt S_idx (fun _ ↦ (1 : ℝ)) (fun q ↦ ‖ξ q.1 q.2‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_product, Finset.card_range,
      Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      nsmul_eq_mul, mul_one, S_idx, Finset.sum_product] at h1
    have hsq : Sξ ^ 2 ≤ (Real.sqrt (((m + 2 : ℝ) * (n : ℝ))) *
        Real.sqrt (∑ t ∈ Finset.range (m + 2), ∑ j : Fin n, ‖ξ t j‖ ^ 2)) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self hSξ h1
    rwa [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  have hnn : 0 ≤ sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ m i := by
    rcases i with ⟨_ | _ | _ | k, hk⟩
    · change 0 ≤ ‖weightedAvgX u xk - optimalPoint hCost‖ ^ 2; positivity
    · change 0 ≤ (inducedMatNorm normR' (fun j ↦ xk j - weightedAvgX u xk)) ^ 2; positivity
    · change 0 ≤ (inducedMatNorm normC' (fun a ↦ ytk a - v a • avgGradTrack ytk)) ^ 2; positivity
    · omega
  have hsq_lyap := sq_bound_of_sqrt_le hnn hlin
  have hmul_cs := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * K1 ^ 2)
  linarith

end LyapunovMeasurability

/-! ### 2. Horizon Integrability and Coordinate Splitting -/

section HorizonIntegrability

private lemma integrable_comp_pi_eval' {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) {f : X i → ℝ} (hf : Integrable f (μ i)) :
    Integrable (fun x : ∀ j, X j ↦ f (x i)) (Measure.pi μ) := by
  have hmap : Integrable f ((Measure.pi μ).map (Function.eval i)) := by
    rwa [(measurePreserving_eval μ i).map_eq]
  exact (integrable_map_measure hmap.aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).mp hmap

private lemma integral_comp_pi_eval' {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) {f : X i → ℝ} (hf : Integrable f (μ i)) :
    ∫ x : ∀ j, X j, f (x i) ∂(Measure.pi μ) = ∫ y : X i, f y ∂(μ i) := by
  have haes : AEStronglyMeasurable f ((Measure.pi μ).map (Function.eval i)) := by
    rw [(measurePreserving_eval μ i).map_eq]
    exact hf.aestronglyMeasurable
  rw [← (measurePreserving_eval μ i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable haes]

private lemma integrable_finsetSum {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset β} {f : β → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finsetSum {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset β} {f : β → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_norm_sq_laplace' {p : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x‖ ^ 2)
      (InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) b) := by
  rw [InformationTheory.laplaceEuclideanMeasure_def]
  refine (integrable_map_measure (by fun_prop)
    (WithLp.measurable_toLp 2 (Fin p → ℝ)).aemeasurable).mpr ?_
  have hcoord : ∀ r : Fin p, Integrable (fun y : Fin p → ℝ ↦ (y r) ^ 2)
      (InformationTheory.laplacePiMeasure (fun _ : Fin p ↦ (0 : ℝ)) b) := by
    intro r
    have _ : ∀ j : Fin p, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (0 : ℝ) b) :=
      fun _ ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
    have h2 : Integrable (fun z : ℝ ↦ z ^ 2) (TauCeti.Probability.laplaceMeasure (0 : ℝ) b) := by
      simpa [sq_abs] using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b) 0 2
    rw [← InformationTheory.laplacePiMeasure_map_eval hb (fun _ : Fin p ↦ (0 : ℝ)) r] at h2
    exact (integrable_map_measure h2.aestronglyMeasurable
      (measurable_pi_apply r).aemeasurable).mp h2
  have hsum : Integrable (fun y : Fin p → ℝ ↦ ∑ r : Fin p, (y r) ^ 2)
      (InformationTheory.laplacePiMeasure (fun _ : Fin p ↦ (0 : ℝ)) b) :=
    integrable_finsetSum fun r _ ↦ hcoord r
  refine hsum.congr (ae_of_all _ fun y ↦ ?_)
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

lemma integrable_noiseStep_norm_sq {n p : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) (i : Fin n) :
    Integrable (fun w : StepVec n p ↦ ‖w i‖ ^ 2) (noiseStepMeasure (p := p) θ) := by
  let μ : Fin n → Measure (EuclideanSpace ℝ (Fin p)) := fun k ↦
    InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) (θ k)
  have _ : ∀ k, IsProbabilityMeasure (μ k) :=
    fun k ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hθ k) 0
  exact integrable_comp_pi_eval' μ i (integrable_norm_sq_laplace' (hθ i))

lemma integral_noiseStep_norm_sq_le {n p : ℕ} [NeZero n] {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) (i : Fin n) :
    let θbar := Finset.univ.sup' Finset.univ_nonempty θ
    ∫ w : StepVec n p, ‖w i‖ ^ 2 ∂(noiseStepMeasure (p := p) θ) ≤ 2 * (p : ℝ) * θbar ^ 2 := by
  dsimp only
  set θbar := Finset.univ.sup' Finset.univ_nonempty θ
  let μ : Fin n → Measure (EuclideanSpace ℝ (Fin p)) := fun k ↦
    InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) (θ k)
  have _ : ∀ k, IsProbabilityMeasure (μ k) :=
    fun k ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hθ k) 0
  change ∫ w : StepVec n p, ‖w i‖ ^ 2 ∂(Measure.pi μ) ≤ _
  rw [integral_comp_pi_eval' μ i (integrable_norm_sq_laplace' (hθ i))]
  have hval : ∫ x : EuclideanSpace ℝ (Fin p), ‖x‖ ^ 2 ∂(μ i) = 2 * (p : ℝ) * (θ i) ^ 2 := by
    simpa using InformationTheory.integral_norm_sq_sub_laplaceEuclideanMeasure (hθ i)
      (0 : EuclideanSpace ℝ (Fin p))
  rw [hval]
  have hθle : θ i ≤ θbar := Finset.le_sup' θ (Finset.mem_univ i)
  have hsq : (θ i) ^ 2 ≤ θbar ^ 2 := by nlinarith [hθ i]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

lemma integral_noiseStep_inner_eq_zero {n p : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) {i j : Fin n} (hij : i ≠ j) :
    ∫ w : StepVec n p, ⟪w i, w j⟫_ℝ ∂(noiseStepMeasure (p := p) θ) = 0 := by
  let μ : Fin n → Measure (EuclideanSpace ℝ (Fin p)) := fun k ↦
    InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) (θ k)
  have _ : ∀ k, IsProbabilityMeasure (μ k) :=
    fun k ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hθ k) 0
  have hint_i : Integrable (fun w : StepVec n p ↦ ‖w i‖ ^ 2) (Measure.pi μ) :=
    integrable_comp_pi_eval' μ i (integrable_norm_sq_laplace' (hθ i))
  have hint_j : Integrable (fun w : StepVec n p ↦ ‖w j‖ ^ 2) (Measure.pi μ) :=
    integrable_comp_pi_eval' μ j (integrable_norm_sq_laplace' (hθ j))
  have hint_ij : Integrable (fun w : StepVec n p ↦ ⟪w i, w j⟫_ℝ) (Measure.pi μ) := by
    refine ((hint_i.add hint_j).mono' (by fun_prop) (ae_of_all _ fun w ↦ ?_))
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (w i) (w j)
    nlinarith [sq_nonneg (‖w i‖ - ‖w j‖)]
  let κ : StepVec n p → Measure (StepVec n p) := fun w ↦ (μ i).map (Function.update w i)
  have hκ_meas : Measurable κ := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    let g : StepVec n p → EuclideanSpace ℝ (Fin p) → ℝ≥0∞ :=
      fun w x ↦ (Function.update w i ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) x
    have hg : Measurable (Function.uncurry g) :=
      measurable_const.indicator (hs.preimage (measurable_update' (a := i)))
    have hrew : (fun w ↦ κ w s) = fun w ↦ ∫⁻ x, g w x ∂(μ i) := by
      ext w
      rw [Measure.map_apply (measurable_update w) hs, ← one_mul ((μ i) _),
        ← lintegral_indicator_const ((measurable_update w) hs) (1 : ℝ≥0∞)]
    rw [hrew]; exact hg.lintegral_prod_right
  have hsplit : Measure.pi μ = (Measure.pi μ).bind κ := by
    refine Measure.pi_eq fun s hs ↦ ?_
    have hS : MeasurableSet (Set.univ.pi s) :=
      MeasurableSet.pi Set.countable_univ fun k _ ↦ hs k
    rw [Measure.bind_apply hS hκ_meas.aemeasurable]
    let S₀ : Set (Fin n) := {k : Fin n | k ≠ i}
    have hinner : ∀ w, κ w (Set.univ.pi s) = (S₀.pi s).indicator (fun _ ↦ μ i (s i)) w := fun w ↦ by
      rw [Measure.map_apply (measurable_update w) hS]
      by_cases hx : w ∈ S₀.pi s
      · rw [show Function.update w i ⁻¹' Set.univ.pi s = s i by
            ext y; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
            exact ⟨fun h ↦ by simpa using h i, fun hy k ↦ if hk : k = i then
              by subst hk; simpa using hy else by rw [Function.update_of_ne hk]; exact hx k hk⟩,
          Set.indicator_of_mem hx]
      · rw [show Function.update w i ⁻¹' Set.univ.pi s = ∅ by
            ext y; simp only [S₀, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
              Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall] at hx ⊢
            obtain ⟨k, hk, hxk⟩ := hx; exact ⟨k, by rwa [Function.update_of_ne hk]⟩,
          measure_empty, Set.indicator_of_notMem hx]
    have hS0 : S₀.pi s = Set.univ.pi (Function.update s i Set.univ) := by
      ext w; simp only [S₀, Set.mem_pi, Set.mem_ofPred_eq, Set.mem_univ, forall_true_left]
      exact ⟨fun hx k ↦ if hk : k = i then by subst hk; simp else by simpa [hk] using hx k hk,
        fun hx k hk ↦ by simpa [hk] using hx k⟩
    simp_rw [hinner]
    rw [lintegral_indicator (MeasurableSet.pi (Set.to_countable _) fun k _ ↦ hs k),
      setLIntegral_const, hS0, Measure.pi_pi,
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ μ k (Function.update s i Set.univ k))
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ μ k (s k)) (Finset.mem_univ i)]
    simp only [Function.update_self, measure_univ, one_mul]
    exact congrArg (μ i (s i) * ·) (Finset.prod_congr rfl fun k hk ↦
      congrArg (μ k) (Function.update_of_ne (Finset.ne_of_mem_erase hk) Set.univ s))
  have hinner_all : ∀ w : StepVec n p, ∫ η : StepVec n p, ⟪η i, η j⟫_ℝ ∂(κ w) = 0 := by
    intro w
    rw [integral_map (measurable_update w).aemeasurable (by fun_prop)]
    have hupd : ∀ x : EuclideanSpace ℝ (Fin p),
        ⟪(Function.update w i x) i, (Function.update w i x) j⟫_ℝ = ⟪x, w j⟫_ℝ := fun x ↦ by
      rw [Function.update_self, Function.update_of_ne hij.symm]
    simp_rw [hupd]
    have hcomm := (innerSL ℝ (w j)).integral_comp_comm
      (InformationTheory.integrable_id_laplaceEuclideanMeasure 0 (θ i))
    have hzero : ∫ x : EuclideanSpace ℝ (Fin p), x ∂(μ i) = 0 :=
      InformationTheory.integral_id_laplaceEuclideanMeasure (hθ i) 0
    calc
      ∫ x : EuclideanSpace ℝ (Fin p), ⟪x, w j⟫_ℝ ∂(μ i)
          = ∫ x : EuclideanSpace ℝ (Fin p), ⟪w j, x⟫_ℝ ∂(μ i) :=
            integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm (w j) x)
      _ = ⟪w j, ∫ x : EuclideanSpace ℝ (Fin p), x ∂(μ i)⟫_ℝ := hcomm
      _ = 0 := by rw [hzero, inner_zero_right]
  have hint_inner : ∀ w : StepVec n p, Integrable (fun η : StepVec n p ↦ ⟪η i, η j⟫_ℝ) (κ w) := by
    intro w
    rw [integrable_map_measure (by fun_prop) (measurable_update w).aemeasurable]
    have hupd : ∀ x : EuclideanSpace ℝ (Fin p),
        ⟪(Function.update w i x) i, (Function.update w i x) j⟫_ℝ = ⟪x, w j⟫_ℝ := fun x ↦ by
      rw [Function.update_self, Function.update_of_ne hij.symm]
    refine ((InformationTheory.integrable_id_laplaceEuclideanMeasure 0 (θ i)).norm.const_mul
      ‖w j‖).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    dsimp only [Function.comp_apply, id_eq]
    rw [Real.norm_eq_abs, hupd x, mul_comm]
    exact abs_real_inner_le_norm x (w j)
  have hpos_neg : ∀ (w : StepVec n p),
      ∫⁻ η : StepVec n p, ENNReal.ofReal ⟪η i, η j⟫_ℝ ∂(κ w) =
      ∫⁻ η : StepVec n p, ENNReal.ofReal (-⟪η i, η j⟫_ℝ) ∂(κ w) := by
    intro w
    have heq0 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint_inner w)
    rw [hinner_all w] at heq0
    have hfin1 : (∫⁻ η : StepVec n p, ENNReal.ofReal ⟪η i, η j⟫_ℝ ∂(κ w)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hint_inner w).2.ne
        (lintegral_mono fun _ ↦ Real.ofReal_le_eNorm _)
    have hfin2 : (∫⁻ η : StepVec n p, ENNReal.ofReal (-⟪η i, η j⟫_ℝ) ∂(κ w)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hint_inner w).neg.2.ne
        (lintegral_mono fun _ ↦ Real.ofReal_le_eNorm _)
    exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp (sub_eq_zero.mp heq0.symm)
  change ∫ w : StepVec n p, ⟪w i, w j⟫_ℝ ∂(Measure.pi μ) = 0
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint_ij]
  conv_lhs => rw [hsplit]
  rw [Measure.lintegral_bind hκ_meas.aemeasurable (by fun_prop),
    Measure.lintegral_bind hκ_meas.aemeasurable (by fun_prop)]
  simp_rw [hpos_neg]
  exact sub_self _

lemma integrable_extendHorizon_norm_sq {n p : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) (K t : ℕ) (i : Fin n) :
    Integrable (fun ξ : Fin (K + 1) → StepVec n p ↦ ‖extendHorizonNoise ξ t i‖ ^ 2)
      (noiseHorizonMeasure (p := p) θ K) := by
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  by_cases ht : t ≤ K
  · have h_eq : (fun ξ : Fin (K + 1) → StepVec n p ↦ ‖extendHorizonNoise ξ t i‖ ^ 2) =
        fun ξ ↦ ‖ξ ⟨t, Nat.lt_succ_of_le ht⟩ i‖ ^ 2 := by
      ext ξ; simp [extendHorizonNoise_def, ht]
    rw [h_eq]
    exact integrable_comp_pi_eval' (fun _ : Fin (K + 1) ↦ noiseStepMeasure (p := p) θ)
      ⟨t, Nat.lt_succ_of_le ht⟩ (integrable_noiseStep_norm_sq hθ i)
  · have h_eq : (fun ξ : Fin (K + 1) → StepVec n p ↦ ‖extendHorizonNoise ξ t i‖ ^ 2) = 0 := by
      ext ξ; simp [extendHorizonNoise_def, ht]
    rw [h_eq]; exact integrable_zero _ _ _

lemma measurable_extendHorizon' {n p K : ℕ} :
    Measurable (extendHorizonNoise (n := n) (p := p) (K := K)) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  simp only [extendHorizonNoise_def]
  split_ifs with hk
  exacts [measurable_pi_apply (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (K + 1)), measurable_const]

/-- Each component of `sdLyapVec` is integrable under `noiseHorizonMeasure θ K`. -/
theorem integrable_sdLyapVec_horizon {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    {normR' : (Fin n → ℝ) → ℝ} (hnormR' : IsVectorNorm normR')
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} (hnormC' : IsVectorNorm normC')
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ)
    {θ : Fin n → ℝ} (hθ : ∀ i : Fin n, 0 < θ i) (K m : ℕ) (i : Fin 3) :
    Integrable (fun ξ : Fin (K + 1) → Fin n → EuclideanSpace ℝ (Fin p) ↦
        sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
          (extendHorizonNoise ξ) m i)
      (noiseHorizonMeasure (p := p) θ K) := by
  obtain ⟨hm, A_m, B_m, _, hBm, hbd⟩ :=
    sdLyapVec_measurable_and_sq_bound hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC' u v m i
  have hmeas : Measurable (fun ξ : Fin (K + 1) → StepVec n p ↦
      sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (extendHorizonNoise ξ) m i) := hm.comp measurable_extendHorizon'
  have _ := isProbabilityMeasure_noiseHorizonMeasure (p := p) hθ K
  have hdom : Integrable (fun ξ : Fin (K + 1) → StepVec n p ↦
      A_m + B_m * ∑ t ∈ Finset.range (m + 2), ∑ j : Fin n,
        ‖extendHorizonNoise ξ t j‖ ^ 2) (noiseHorizonMeasure (p := p) θ K) :=
    (integrable_const A_m).add ((integrable_finsetSum fun t _ ↦
      integrable_finsetSum fun j _ ↦
        integrable_extendHorizon_norm_sq hθ K t j).const_mul B_m)
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  have hnn : 0 ≤ sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
      (extendHorizonNoise ξ) m i := by
    rcases i with ⟨_ | _ | _ | k, hk⟩
    · change 0 ≤ ‖weightedAvgX u _ - optimalPoint hCost‖ ^ 2; positivity
    · change 0 ≤ (inducedMatNorm normR' _) ^ 2; positivity
    · change 0 ≤ (inducedMatNorm normC' _) ^ 2; positivity
    · omega
  rw [Real.norm_of_nonneg hnn]
  exact hbd (extendHorizonNoise ξ)

lemma integrable_sdLyapVec_horizon_coord {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    {normR' : (Fin n → ℝ) → ℝ} (hnormR' : IsVectorNorm normR')
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} (hnormC' : IsVectorNorm normC')
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ)
    {θ : Fin n → ℝ} (hθ : ∀ i : Fin n, 0 < θ i) (K m : ℕ) (i : Fin 3)
    (t₀ : Fin (K + 1)) (ξ : Fin (K + 1) → StepVec n p) :
    Integrable (fun w : StepVec n p ↦
      sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (extendHorizonNoise (Function.update ξ t₀ w)) m i) (noiseStepMeasure (p := p) θ) := by
  obtain ⟨hm, A_m, B_m, _, hBm, hbd⟩ :=
    sdLyapVec_measurable_and_sq_bound hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC' u v m i
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  have hdom : Integrable (fun w : StepVec n p ↦
      A_m + B_m * ∑ t ∈ Finset.range (m + 2), ∑ j : Fin n,
        ‖extendHorizonNoise (Function.update ξ t₀ w) t j‖ ^ 2)
      (noiseStepMeasure (p := p) θ) := by
    refine (integrable_const A_m).add ((integrable_finsetSum fun t _ ↦
      integrable_finsetSum fun j _ ↦ ?_).const_mul B_m)
    by_cases hle : t ≤ K
    · by_cases hteq : (⟨t, Nat.lt_succ_of_le hle⟩ : Fin (K + 1)) = t₀
      · subst hteq; simp only [extendHorizonNoise_def, hle, ↓reduceDIte, Function.update_self]
        exact integrable_noiseStep_norm_sq hθ j
      · simp only [extendHorizonNoise_def, hle, ↓reduceDIte, Function.update_of_ne hteq]
        exact integrable_const _
    · simp only [extendHorizonNoise_def, hle, ↓reduceDIte]; exact integrable_const _
  refine hdom.mono' ((hm.comp measurable_extendHorizon').comp
    (measurable_update ξ)).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  have hnn : 0 ≤ sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
      (extendHorizonNoise (Function.update ξ t₀ w)) m i := by
    rcases i with ⟨_ | _ | _ | k, hk⟩
    · change 0 ≤ ‖weightedAvgX u _ - optimalPoint hCost‖ ^ 2; positivity
    · change 0 ≤ (inducedMatNorm normR' _) ^ 2; positivity
    · change 0 ≤ (inducedMatNorm normC' _) ^ 2; positivity
    · omega
  rw [Real.norm_of_nonneg hnn]
  exact hbd _

lemma integral_pi_coord_mono {n p K : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) (t : Fin (K + 1))
    {F G : (Fin (K + 1) → StepVec n p) → ℝ}
    (hFm : Measurable F) (hFnn : ∀ ξ, 0 ≤ F ξ)
    (hFstep : ∀ ξ, Integrable (fun w : StepVec n p ↦ F (Function.update ξ t w))
      (noiseStepMeasure (p := p) θ))
    (hGi : Integrable G (noiseHorizonMeasure (p := p) θ K))
    (hGnn : ∀ ξ, 0 ≤ G ξ)
    (hle : ∀ ξ, ∫ w : StepVec n p, F (Function.update ξ t w) ∂(noiseStepMeasure (p := p) θ) ≤ G ξ) :
    ∫ ξ, F ξ ∂(noiseHorizonMeasure (p := p) θ K) ≤
      ∫ ξ, G ξ ∂(noiseHorizonMeasure (p := p) θ K) := by
  let S := noiseStepMeasure (p := p) θ
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  let P : Measure (Fin (K + 1) → StepVec n p) := Measure.pi (fun _ ↦ S)
  let κ : (Fin (K + 1) → StepVec n p) → Measure (Fin (K + 1) → StepVec n p) :=
    fun ξ ↦ S.map (Function.update ξ t)
  have hκ_meas : Measurable κ := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    let g : (Fin (K + 1) → StepVec n p) → StepVec n p → ℝ≥0∞ :=
      fun ξ w ↦ (Function.update ξ t ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) w
    have hg : Measurable (Function.uncurry g) :=
      measurable_const.indicator (hs.preimage (measurable_update' (a := t)))
    have hrew : (fun ξ ↦ κ ξ s) = fun ξ ↦ ∫⁻ w, g ξ w ∂S := by
      ext ξ
      rw [Measure.map_apply (measurable_update ξ) hs, ← one_mul (S _),
        ← lintegral_indicator_const ((measurable_update ξ) hs) (1 : ℝ≥0∞)]
    rw [hrew]; exact hg.lintegral_prod_right
  have hsplit : P = P.bind κ := by
    refine Measure.pi_eq fun s hs ↦ ?_
    have hS : MeasurableSet (Set.univ.pi s) :=
      MeasurableSet.pi Set.countable_univ fun k _ ↦ hs k
    rw [Measure.bind_apply hS hκ_meas.aemeasurable]
    let S₀ : Set (Fin (K + 1)) := {k : Fin (K + 1) | k ≠ t}
    have hinner : ∀ ξ, κ ξ (Set.univ.pi s) = (S₀.pi s).indicator (fun _ ↦ S (s t)) ξ := fun ξ ↦ by
      rw [Measure.map_apply (measurable_update ξ) hS]
      by_cases hx : ξ ∈ S₀.pi s
      · rw [show Function.update ξ t ⁻¹' Set.univ.pi s = s t by
            ext w; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
            exact ⟨fun h ↦ by simpa using h t, fun hw k ↦ if hk : k = t then
              by subst hk; simpa using hw else by rw [Function.update_of_ne hk]; exact hx k hk⟩,
          Set.indicator_of_mem hx]
      · rw [show Function.update ξ t ⁻¹' Set.univ.pi s = ∅ by
            ext w; simp only [S₀, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
              Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall] at hx ⊢
            obtain ⟨k, hk, hxk⟩ := hx; exact ⟨k, by rwa [Function.update_of_ne hk]⟩,
          measure_empty, Set.indicator_of_notMem hx]
    have hS0 : S₀.pi s = Set.univ.pi (Function.update s t Set.univ) := by
      ext ξ; simp only [S₀, Set.mem_pi, Set.mem_ofPred_eq, Set.mem_univ, forall_true_left]
      exact ⟨fun hx k ↦ if hk : k = t then by subst hk; simp else by simpa [hk] using hx k hk,
        fun hx k hk ↦ by simpa [hk] using hx k⟩
    simp_rw [hinner]
    rw [lintegral_indicator (MeasurableSet.pi (Set.to_countable _) fun k _ ↦ hs k),
      setLIntegral_const, hS0, Measure.pi_pi,
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ S (Function.update s t Set.univ k))
        (Finset.mem_univ t),
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ S (s k)) (Finset.mem_univ t)]
    simp only [Function.update_self, measure_univ, one_mul]
    exact congrArg (S (s t) * ·) (Finset.prod_congr rfl fun k hk ↦
      congrArg S (Function.update_of_ne (Finset.ne_of_mem_erase hk) Set.univ s))
  have hGiP : Integrable G P := hGi
  change ∫ ξ, F ξ ∂P ≤ ∫ ξ, G ξ ∂P
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hFnn) hFm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hGnn) hGiP.aestronglyMeasurable]
  have hG_fin : ∫⁻ a, ENNReal.ofReal (G a) ∂P ≠ ∞ := by
    have heq : (fun a ↦ ENNReal.ofReal (G a)) = (fun a ↦ ‖G a‖ₑ) := by
      ext a; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hGnn a)]
    rw [heq]; exact hGiP.2.ne
  refine ENNReal.toReal_mono hG_fin ?_
  conv_lhs => rw [hsplit]
  rw [Measure.lintegral_bind hκ_meas.aemeasurable (by fun_prop)]
  refine lintegral_mono fun ξ ↦ ?_
  have hmap : ∫⁻ η, ENNReal.ofReal (F η) ∂(κ ξ) =
      ∫⁻ w, ENNReal.ofReal (F (Function.update ξ t w)) ∂S :=
    lintegral_map (by fun_prop) (measurable_update ξ)
  rw [hmap, ← ofReal_integral_eq_lintegral_ofReal (hFstep ξ) (ae_of_all _ fun w ↦ hFnn _)]
  exact ENNReal.ofReal_le_ofReal (hle ξ)

end HorizonIntegrability

/-! ### 3. Prefix Invariance, Lemma 2 Tracking Bound, and Row 0 Lyapunov Step -/

section LyapunovRow0

lemma sdPushPullTraj_congr_prefix {n p : ℕ}
    (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    {ξ₁ ξ₂ : ℕ → StepVec n p} {m : ℕ} (h : ∀ t < m, ξ₁ t = ξ₂ t) :
    sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ₁ m =
      sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sdPushPullTraj_succ]
    rw [ih (fun t ht ↦ h t (Nat.lt_succ_of_lt ht)), h m (Nat.lt_succ_self m)]

lemma gradDiffTraj_congr_prefix {n p : ℕ}
    (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    {ξ₁ ξ₂ : ℕ → StepVec n p} {m : ℕ} (h : ∀ t ≤ m, ξ₁ t = ξ₂ t) :
    gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ₁ m =
      gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ₂ m := by
  simp only [gradDiffTraj_def, stackedY_def]
  rw [sdPushPullTraj_congr_prefix R Ctilde α β g η x₀ y₀α y₀β
      (fun t ht ↦ h t (Nat.lt_succ_iff.mp ht)),
    sdPushPullTraj_congr_prefix R Ctilde α β g η x₀ y₀α y₀β
      (fun t ht ↦ h t ht.le)]

lemma sdLyapVec_congr_prefix {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (normR' : (Fin n → ℝ) → ℝ) (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ)
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ)
    {ξ₁ ξ₂ : ℕ → StepVec n p} {m : ℕ} (h : ∀ t ≤ m, ξ₁ t = ξ₂ t) :
    sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ₁ m =
      sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ₂ m := by
  simp only [sdLyapVec_def]
  rw [congrArg Prod.fst (sdPushPullTraj_congr_prefix R Ctilde α β g η x₀ y₀α y₀β
        (fun t ht ↦ h t ht.le)),
    gradDiffTraj_congr_prefix R Ctilde α β g η x₀ y₀α y₀β h]

private lemma euclidean_add_sq_le {p : ℕ} (U V : EuclideanSpace ℝ (Fin p))
    {τ : ℝ} (hτ : 1 < τ) :
    ‖U + V‖ ^ 2 ≤ τ * ‖U‖ ^ 2 + (τ / (τ - 1)) * ‖V‖ ^ 2 := by
  have hτ1 : 0 < τ - 1 := sub_pos.mpr hτ
  have h1 : ‖U + V‖ ^ 2 ≤ (‖U‖ + ‖V‖) ^ 2 := by
    nlinarith [norm_add_le U V, norm_nonneg (U + V), norm_nonneg U, norm_nonneg V]
  have hdiv1 := (le_div_iff₀ hτ1).mpr (by nlinarith [sq_nonneg ((τ - 1) * ‖U‖ - ‖V‖)] :
    (2 * ‖U‖ * ‖V‖) * (τ - 1) ≤ ((τ - 1) * ‖U‖ ^ 2) * (τ - 1) + ‖V‖ ^ 2)
  rw [add_div, mul_div_cancel_right₀ _ hτ1.ne'] at hdiv1
  have hdiv2 : (τ / (τ - 1)) * ‖V‖ ^ 2 = ‖V‖ ^ 2 + ‖V‖ ^ 2 / (τ - 1) := by
    rw [div_mul_eq_mul_div, show τ * ‖V‖ ^ 2 = (τ - 1) * ‖V‖ ^ 2 + ‖V‖ ^ 2 by ring,
      add_div, mul_div_cancel_left₀ _ hτ1.ne', add_comm]
  linarith

private lemma euclidean_add₃_sq_le {p : ℕ} (U₁ U₂ U₃ : EuclideanSpace ℝ (Fin p))
    {τ : ℝ} (hτ : 1 < τ) :
    ‖U₁ + U₂ + U₃‖ ^ 2 ≤ τ * ‖U₁‖ ^ 2 + (2 * τ / (τ - 1)) * (‖U₂‖ ^ 2 + ‖U₃‖ ^ 2) := by
  have hτ1 : 0 < τ - 1 := sub_pos.mpr hτ
  rw [add_assoc]
  have h2 := euclidean_add_sq_le U₂ U₃ (by norm_num : (1 : ℝ) < 2)
  norm_num at h2
  have h2' := mul_le_mul_of_nonneg_left h2 (div_nonneg (by linarith : 0 ≤ τ) hτ1.le)
  have hcoef : (τ / (τ - 1)) * (2 * (‖U₂‖ ^ 2 + ‖U₃‖ ^ 2)) =
      (2 * τ / (τ - 1)) * (‖U₂‖ ^ 2 + ‖U₃‖ ^ 2) := by field_simp
  linarith [euclidean_add_sq_le U₁ (U₂ + U₃) hτ]

lemma integrable_sdLyapVec_upd1 {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    {normR' : (Fin n → ℝ) → ℝ} (hnormR' : IsVectorNorm normR')
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} (hnormC' : IsVectorNorm normC')
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ)
    {θ : Fin n → ℝ} (hθ : ∀ i : Fin n, 0 < θ i)
    (ξ_past : ℕ → StepVec n p) (k m : ℕ) (i : Fin 3) :
    Integrable (fun w : StepVec n p ↦
      sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
        (Function.update ξ_past k w) m i) (noiseStepMeasure (p := p) θ) := by
  obtain ⟨hm, A_m, B_m, _, hBm, hbd⟩ :=
    sdLyapVec_measurable_and_sq_bound hCost R Ctilde α β η x₀ y₀α y₀β hnormR' hnormC' u v m i
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  have hdom : Integrable (fun w : StepVec n p ↦
      A_m + B_m * ∑ t ∈ Finset.range (m + 2), ∑ j : Fin n,
        ‖Function.update ξ_past k w t j‖ ^ 2) (noiseStepMeasure (p := p) θ) := by
    refine (integrable_const A_m).add ((integrable_finsetSum fun t _ ↦
      integrable_finsetSum fun j _ ↦ ?_).const_mul B_m)
    by_cases htk : t = k
    · subst htk; simpa using integrable_noiseStep_norm_sq hθ j
    · simp only [Function.update_of_ne htk]; exact integrable_const _
  refine hdom.mono' (hm.comp (measurable_update ξ_past)).aestronglyMeasurable
    (ae_of_all _ fun w ↦ ?_)
  have hnn : 0 ≤ sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v
      (Function.update ξ_past k w) m i := by
    rcases i with ⟨_ | _ | _ | k, hk⟩
    · change 0 ≤ ‖weightedAvgX u _ - optimalPoint hCost‖ ^ 2; positivity
    · change 0 ≤ (inducedMatNorm normR' _) ^ 2; positivity
    · change 0 ≤ (inducedMatNorm normC' _) ^ 2; positivity
    · omega
  rw [Real.norm_of_nonneg hnn]
  exact hbd _

lemma norm_l2Vec_le_of_eqv {ι : Type*} [Fintype ι] {ν : (ι → ℝ) → ℝ}
    (hlow : ∀ x : ι → ℝ, l2VecNorm x ≤ ν x) {p : ℕ} (Z : ι → EuclideanSpace ℝ (Fin p)) :
    inducedMatNorm l2VecNorm Z ≤ inducedMatNorm ν Z :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ ↦ by
    have := hlow (fun i ↦ Z i r)
    nlinarith [l2VecNorm_nonneg (fun i ↦ Z i r), ν (fun i ↦ Z i r)])

lemma norm_eqv_le_const_mul_l2 {ι : Type*} [Fintype ι] {ν : (ι → ℝ) → ℝ}
    (hν : IsVectorNorm ν) {δ : ℝ} (hδ : 0 ≤ δ)
    (hup : ∀ x : ι → ℝ, ν x ≤ δ * l2VecNorm x) {p : ℕ} (Z : ι → EuclideanSpace ℝ (Fin p)) :
    inducedMatNorm ν Z ≤ δ * inducedMatNorm l2VecNorm Z := by
  suffices hsq : (inducedMatNorm ν Z) ^ 2 ≤ (δ * inducedMatNorm l2VecNorm Z) ^ 2 by
    nlinarith [inducedMatNorm_nonneg ν Z, mul_nonneg hδ (inducedMatNorm_nonneg l2VecNorm Z)]
  rw [inducedMatNorm_sq, mul_pow, inducedMatNorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have := hup (fun i ↦ Z i r)
  nlinarith [hν.nonneg (fun i ↦ Z i r), mul_nonneg hδ (l2VecNorm_nonneg (fun i ↦ Z i r))]

/-- Conditional second moment bound `(40)` on `ȳ_k` (`\label{bary}`) from Lemma 2. -/
lemma integral_avgGradTrack_sq_le {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hC : stateDecompMatrix Ctilde α β ∈ Matrix.colStochastic ℝ (Fin n ⊕ Fin n))
    (u : Fin n → ℝ) (η : ℝ) (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    {θ : Fin n → ℝ} (hθ : ∀ i : Fin n, 0 < θ i)
    (ξ_past : ℕ → StepVec n p) (k : ℕ) :
    let θbar := Finset.univ.sup' Finset.univ_nonempty θ
    let xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ_past k).1
    let xbar := weightedAvgX u xk
    ∫ w : StepVec n p,
        ‖avgGradTrack (gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β
          (Function.update ξ_past k w) k)‖ ^ 2 ∂(noiseStepMeasure (p := p) θ) ≤
      2 * (p : ℝ) * θbar ^ 2 / (n : ℝ) +
        (2 * L ^ 2 / (n : ℝ)) * (inducedMatNorm l2VecNorm (fun i ↦ xk i - xbar)) ^ 2 +
        2 * L ^ 2 * ‖xbar - optimalPoint hCost‖ ^ 2 := by
  dsimp only
  set θbar := Finset.univ.sup' Finset.univ_nonempty θ
  set xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ_past k).1
  set xbar := weightedAvgX u xk
  let S := noiseStepMeasure (p := p) θ
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let hk : EuclideanSpace ℝ (Fin p) := (1 / (n : ℝ)) • ∑ i : Fin n, g i (xk i)
  let gk : EuclideanSpace ℝ (Fin p) := (1 / (n : ℝ)) • ∑ i : Fin n, g i xbar
  have hybar_eq (w : StepVec n p) :
      avgGradTrack (gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k w) k) =
        hk + (1 / (n : ℝ)) • ∑ i : Fin n, w i := by
    have hxk_eq :
        (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β (Function.update ξ_past k w) k).1 = xk :=
      congrArg Prod.fst (sdPushPullTraj_congr_prefix R Ctilde α β g η x₀ y₀α y₀β
        fun t ht ↦ Function.update_of_ne ht.ne w ξ_past)
    simpa [avgGradTrack_def, hk, hxk_eq] using
      avgGradTrack_eq (R := R) hC g η x₀ y₀α y₀β (Function.update ξ_past k w) k
  simp_rw [hybar_eq]
  have hint_w (i : Fin n) : Integrable (fun w : StepVec n p ↦ w i) S := by
    let μ : Fin n → Measure (EuclideanSpace ℝ (Fin p)) := fun m ↦
      InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) (θ m)
    have _ : ∀ m, IsProbabilityMeasure (μ m) :=
      fun m ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hθ m) 0
    exact integrable_eval (InformationTheory.integrable_id_laplaceEuclideanMeasure 0 (θ i))
  have hmean_w (i : Fin n) : ∫ w : StepVec n p, w i ∂S = 0 := by
    let μ : Fin n → Measure (EuclideanSpace ℝ (Fin p)) := fun m ↦
      InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) (θ m)
    have _ : ∀ m, IsProbabilityMeasure (μ m) :=
      fun m ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hθ m) 0
    change ∫ w : StepVec n p, w i ∂(Measure.pi μ) = 0
    rw [integral_eval, InformationTheory.integral_id_laplaceEuclideanMeasure (hθ i) 0]
  have hint_sum_raw : Integrable (fun w : StepVec n p ↦ ∑ i : Fin n, w i) S := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hrew : (fun w : StepVec n p ↦ ∑ i ∈ insert a s, w i) =
          (fun w ↦ w a) + (fun w ↦ ∑ i ∈ s, w i) := by
        ext w; simp [Finset.sum_insert ha]
      rw [hrew]; exact (hint_w a).add ih
  have hint_sum : Integrable (fun w : StepVec n p ↦ (1 / (n : ℝ)) • ∑ i : Fin n, w i) S :=
    hint_sum_raw.smul (1 / (n : ℝ))
  have hint_sq : Integrable (fun w : StepVec n p ↦ ‖(1 / (n : ℝ)) • ∑ i : Fin n, w i‖ ^ 2) S := by
    refine ((integrable_finsetSum (s := Finset.univ)
      (f := fun (i : Fin n) (w : StepVec n p) ↦ ‖w i‖ ^ 2)
      fun i _ ↦ integrable_noiseStep_norm_sq hθ i).const_mul
      ((1 / (n : ℝ)) ^ 2 * (n : ℝ))).mono' (by fun_prop) (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h1 := norm_sum_le (Finset.univ : Finset (Fin n)) (fun i ↦ w i)
    have h2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖w i‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h2
    have h3 : (∑ i : Fin n, ‖w i‖) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖w i‖ ^ 2 := by
      have hsq2 : (∑ i : Fin n, ‖w i‖) ^ 2 ≤
          (Real.sqrt n * Real.sqrt (∑ i : Fin n, ‖w i‖ ^ 2)) ^ 2 := by
        nlinarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ norm_nonneg (w i)),
          Real.sqrt_nonneg n, Real.sqrt_nonneg (∑ i : Fin n, ‖w i‖ ^ 2)]
      rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)] at hsq2
    nlinarith [norm_nonneg (∑ i : Fin n, w i)]
  have hint_in : Integrable (fun w : StepVec n p ↦ ⟪hk, (1 / (n : ℝ)) • ∑ i : Fin n, w i⟫_ℝ) S := by
    refine (hint_sum.norm.const_mul ‖hk‖).mono' (by fun_prop) (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm hk _
  have hexp : ∀ w : StepVec n p, ‖hk + (1 / (n : ℝ)) • ∑ i : Fin n, w i‖ ^ 2 =
      ‖hk‖ ^ 2 + 2 * ⟪hk, (1 / (n : ℝ)) • ∑ i : Fin n, w i⟫_ℝ +
        ‖(1 / (n : ℝ)) • ∑ i : Fin n, w i‖ ^ 2 := fun w ↦ norm_add_sq_real _ _
  simp_rw [hexp]
  have hint1 := integral_add ((integrable_const (‖hk‖ ^ 2)).add (hint_in.const_mul 2)) hint_sq
  have hint2 := integral_add (integrable_const (‖hk‖ ^ 2)) (hint_in.const_mul 2)
  simp only [Pi.add_apply] at hint1 hint2
  rw [hint1, hint2, integral_const_mul 2]
  simp only [integral_const, probReal_univ, one_smul]
  have hcross : ∫ w : StepVec n p, ⟪hk, (1 / (n : ℝ)) • ∑ i : Fin n, w i⟫_ℝ ∂S = 0 := by
    simp_rw [inner_smul_right, inner_sum]
    rw [integral_const_mul, integral_finsetSum (s := Finset.univ)
      (f := fun (i : Fin n) (w : StepVec n p) ↦ ⟪hk, w i⟫_ℝ) fun i _ ↦ by
      refine ((hint_w i).norm.const_mul ‖hk‖).mono'
        (((innerSL ℝ hk).continuous.comp (continuous_apply i)).aestronglyMeasurable)
        (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm hk _]
    have hterm (i : Fin n) : ∫ w : StepVec n p, ⟪hk, w i⟫_ℝ ∂S = 0 := by
      change ∫ w : StepVec n p, innerSL ℝ hk (w i) ∂S = 0
      rw [(innerSL ℝ hk).integral_comp_comm (hint_w i), hmean_w i, map_zero]
    simp [hterm]
  rw [hcross, mul_zero, add_zero]
  have hhk_bd : ‖hk‖ ^ 2 ≤ 2 * ‖hk - gk‖ ^ 2 + 2 * ‖gk‖ ^ 2 := by
    have htri : ‖hk‖ ≤ ‖hk - gk‖ + ‖gk‖ := by
      simpa using norm_add_le (hk - gk) gk
    nlinarith [sq_nonneg (‖hk - gk‖ - ‖gk‖), norm_nonneg hk]
  have h1 := norm_avgGrad_sub_le hCost xk xbar
  have h2 := norm_avgGrad_at_avg_le hCost xbar
  have h1sq : 2 * ‖hk - gk‖ ^ 2 ≤
      (2 * L ^ 2 / (n : ℝ)) * (inducedMatNorm l2VecNorm (fun i ↦ xk i - xbar)) ^ 2 := by
    have hsq1 : ‖hk - gk‖ ^ 2 ≤
        ((L / Real.sqrt n) * inducedMatNorm l2VecNorm (fun i ↦ xk i - xbar)) ^ 2 := by
      nlinarith [norm_nonneg (hk - gk), hCost.2.1, Real.sqrt_nonneg n,
        inducedMatNorm_nonneg l2VecNorm (fun i ↦ xk i - xbar)]
    calc
      2 * ‖hk - gk‖ ^ 2 ≤ 2 * ((L / Real.sqrt n) *
          inducedMatNorm l2VecNorm (fun i ↦ xk i - xbar)) ^ 2 := by linarith
      _ = (2 * L ^ 2 / (Real.sqrt n) ^ 2) *
          (inducedMatNorm l2VecNorm (fun i ↦ xk i - xbar)) ^ 2 := by ring
      _ = (2 * L ^ 2 / (n : ℝ)) * (inducedMatNorm l2VecNorm (fun i ↦ xk i - xbar)) ^ 2 := by
          rw [Real.sq_sqrt hn_pos.le]
  have h2sq : 2 * ‖gk‖ ^ 2 ≤ 2 * L ^ 2 * ‖xbar - optimalPoint hCost‖ ^ 2 := by
    have hsq2 : ‖gk‖ ^ 2 ≤ (L * ‖xbar - optimalPoint hCost‖) ^ 2 := by
      nlinarith [norm_nonneg gk, hCost.2.1, norm_nonneg (xbar - optimalPoint hCost)]
    nlinarith
  have h3 := expected_gradTrack_sub_avgGrad_sq_le (p := p) hθ
  linarith

end LyapunovRow0

end Papers.arxiv_2107_04370
