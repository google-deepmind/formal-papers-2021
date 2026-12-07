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

public import Papers.arxiv_2107_04370.Defs
public import Papers.arxiv_2107_04370.SpectralNorms
public import Papers.arxiv_2107_04370.Privacy

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Convergence Analysis of SD-Push-Pull

Formalizes Section III (`\label{lemma2}`, `\label{lemma3}`, `\label{lemma8}`, `\label{mainl}`,
`\label{th1}`) and Appendix A (`\label{ap1}`, `(39)`–`(42)`) of Chen, Huang, He, Dey, and Shi
(`arXiv:2107.04370v2`), establishing the $3 \times 3$ Lyapunov system of inequalities and
exponential convergence to an explicit steady-state neighborhood of the global minimizer.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib.Optimization.FirstOrder
open scoped BigOperators ENNReal Matrix InnerProductSpace NNReal

namespace Papers.arxiv_2107_04370

private abbrev StepVec (n p : ℕ) := Fin n → EuclideanSpace ℝ (Fin p)

/-! ### 1. Supporting Lemmas 2 and 3 (`\label{lemma2}`, `\label{lemma3}`) -/

section Lemma2And3

/-- Lemma 2 (`\label{lemma2}`, part 1): Lipschitz bound on the difference between the average
local gradient `h_k = (1/n) ∑ i, g i (x i)` and `g_k = (1/n) ∑ i, g i xbar`. -/
theorem norm_avgGrad_sub_le {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (xbar : EuclideanSpace ℝ (Fin p)) :
    ‖(1 / (n : ℝ)) • (∑ i : Fin n, g i (x i)) -
      (1 / (n : ℝ)) • (∑ i : Fin n, g i xbar)‖ ≤
      (L / Real.sqrt n) * inducedMatNorm l2VecNorm (fun i ↦ x i - xbar) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hdiff : (1 / (n : ℝ)) • (∑ i : Fin n, g i (x i)) -
      (1 / (n : ℝ)) • (∑ i : Fin n, g i xbar) =
      (1 / (n : ℝ)) • ∑ i : Fin n, (g i (x i) - g i xbar) := by
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum_le : ‖∑ i : Fin n, (g i (x i) - g i xbar)‖ ≤
      L * ∑ i : Fin n, ‖x i - xbar‖ := by
    calc
      ‖∑ i : Fin n, (g i (x i) - g i xbar)‖
          ≤ ∑ i : Fin n, ‖g i (x i) - g i xbar‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, L * ‖x i - xbar‖ :=
          Finset.sum_le_sum fun i _ ↦ hCost.norm_grad_sub_le i (x i) xbar
      _ = L * ∑ i : Fin n, ‖x i - xbar‖ := by rw [← Finset.mul_sum]
  have hcs : ∑ i : Fin n, ‖x i - xbar‖ ≤
      Real.sqrt n * inducedMatNorm l2VecNorm (fun i ↦ x i - xbar) := by
    have hraw := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖x i - xbar‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hraw
    have hsq : Real.sqrt (∑ i : Fin n, ‖x i - xbar‖ ^ 2) =
        inducedMatNorm l2VecNorm (fun i ↦ x i - xbar) := by
      rw [← inducedMatNorm_l2_sq, Real.sqrt_sq (inducedMatNorm_nonneg _ _)]
    rwa [hsq] at hraw
  calc
    1 / (n : ℝ) * ‖∑ i : Fin n, (g i (x i) - g i xbar)‖
        ≤ 1 / (n : ℝ) * (L * (Real.sqrt n *
            inducedMatNorm l2VecNorm (fun i ↦ x i - xbar))) := by
          gcongr
          exact hsum_le.trans (mul_le_mul_of_nonneg_left hcs hCost.2.1.le)
    _ = (L / Real.sqrt n) * inducedMatNorm l2VecNorm (fun i ↦ x i - xbar) := by
          field_simp [hn_pos.ne', hsqrt_pos.ne']
          rw [Real.sq_sqrt hn_pos.le]
          ring

/-- Lemma 2 (`\label{lemma2}`, part 2): Lipschitz bound on `g_k = (1/n) ∑ i, g i xbar` in terms
of distance to the global minimizer `optimalPoint hCost`. -/
theorem norm_avgGrad_at_avg_le {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g) (xbar : EuclideanSpace ℝ (Fin p)) :
    ‖(1 / (n : ℝ)) • (∑ i : Fin n, g i xbar)‖ ≤ L * ‖xbar - optimalPoint hCost‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hopt0 : ∑ i : Fin n, g i (optimalPoint hCost) = 0 := globalGrad_optimalPoint_eq_zero hCost
  have heq : (1 / (n : ℝ)) • (∑ i : Fin n, g i xbar) =
      (1 / (n : ℝ)) • ∑ i : Fin n, (g i xbar - g i (optimalPoint hCost)) := by
    rw [Finset.sum_sub_distrib, hopt0, sub_zero]
  rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖∑ i : Fin n, (g i xbar - g i (optimalPoint hCost))‖ ≤
      (n : ℝ) * (L * ‖xbar - optimalPoint hCost‖) := by
    calc
      ‖∑ i : Fin n, (g i xbar - g i (optimalPoint hCost))‖
          ≤ ∑ i : Fin n, ‖g i xbar - g i (optimalPoint hCost)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, L * ‖xbar - optimalPoint hCost‖ :=
          Finset.sum_le_sum fun i _ ↦ hCost.norm_grad_sub_le i xbar (optimalPoint hCost)
      _ = (n : ℝ) * (L * ‖xbar - optimalPoint hCost‖) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc
    1 / (n : ℝ) * ‖∑ i : Fin n, (g i xbar - g i (optimalPoint hCost))‖
        ≤ 1 / (n : ℝ) * ((n : ℝ) * (L * ‖xbar - optimalPoint hCost‖)) := by gcongr
    _ = L * ‖xbar - optimalPoint hCost‖ := by field_simp [hn_pos.ne']

private lemma integrable_comp_pi_eval {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) {f : X i → ℝ} (hf : Integrable f (μ i)) :
    Integrable (fun x : ∀ j, X j ↦ f (x i)) (Measure.pi μ) := by
  have hmap : Integrable f ((Measure.pi μ).map (Function.eval i)) := by
    rwa [(measurePreserving_eval μ i).map_eq]
  exact (integrable_map_measure hmap.aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).mp hmap

private lemma integral_comp_pi_eval {ι : Type*} [Fintype ι] {X : ι → Type*}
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

private lemma integrable_norm_sq_laplaceEuclideanMeasure {p : ℕ} {b : ℝ} (hb : 0 < b) :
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

private lemma integral_norm_sq_laplaceEuclideanMeasure_zero {p : ℕ} {b : ℝ} (hb : 0 < b) :
    ∫ x : EuclideanSpace ℝ (Fin p), ‖x‖ ^ 2 ∂
      (InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) b) =
      2 * (p : ℝ) * b ^ 2 := by
  simpa using InformationTheory.integral_norm_sq_sub_laplaceEuclideanMeasure hb
    (0 : EuclideanSpace ℝ (Fin p))

private lemma integral_inner_noiseStepMeasure_eq_zero {n p : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) {i j : Fin n} (hij : i ≠ j) :
    ∫ ξ : StepVec n p, ⟪ξ i, ξ j⟫_ℝ ∂(noiseStepMeasure (p := p) θ) = 0 := by
  let μ : Fin n → Measure (EuclideanSpace ℝ (Fin p)) := fun k ↦
    InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) (θ k)
  have _ : ∀ k, IsProbabilityMeasure (μ k) :=
    fun k ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hθ k) 0
  have hint_i : Integrable (fun ξ : StepVec n p ↦ ‖ξ i‖ ^ 2) (Measure.pi μ) :=
    integrable_comp_pi_eval μ i (integrable_norm_sq_laplaceEuclideanMeasure (hθ i))
  have hint_j : Integrable (fun ξ : StepVec n p ↦ ‖ξ j‖ ^ 2) (Measure.pi μ) :=
    integrable_comp_pi_eval μ j (integrable_norm_sq_laplaceEuclideanMeasure (hθ j))
  have hint_ij : Integrable (fun ξ : StepVec n p ↦ ⟪ξ i, ξ j⟫_ℝ) (Measure.pi μ) := by
    refine ((hint_i.add hint_j).mono' (by fun_prop) (ae_of_all _ fun ξ ↦ ?_))
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (ξ i) (ξ j)
    nlinarith [sq_nonneg (‖ξ i‖ - ‖ξ j‖)]
  let κ : StepVec n p → Measure (StepVec n p) :=
    fun ξ ↦ (μ i).map (Function.update ξ i)
  have hκ_meas : Measurable κ := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    let g : StepVec n p → EuclideanSpace ℝ (Fin p) → ℝ≥0∞ :=
      fun ξ x ↦ (Function.update ξ i ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) x
    have hg : Measurable (Function.uncurry g) :=
      measurable_const.indicator (hs.preimage (measurable_update' (a := i)))
    have hrew : (fun ξ ↦ κ ξ s) = fun ξ ↦ ∫⁻ x, g ξ x ∂(μ i) := by
      ext ξ
      rw [Measure.map_apply (measurable_update ξ) hs, ← one_mul ((μ i) _),
        ← lintegral_indicator_const ((measurable_update ξ) hs) (1 : ℝ≥0∞)]
    rw [hrew]
    exact hg.lintegral_prod_right
  have hsplit : Measure.pi μ = (Measure.pi μ).bind κ := by
    refine Measure.pi_eq fun s hs ↦ ?_
    have hS : MeasurableSet (Set.univ.pi s) :=
      MeasurableSet.pi Set.countable_univ fun k _ ↦ hs k
    rw [Measure.bind_apply hS hκ_meas.aemeasurable]
    let S₀ : Set (Fin n) := {k : Fin n | k ≠ i}
    have hinner : ∀ ξ : StepVec n p, κ ξ (Set.univ.pi s) =
        (S₀.pi s).indicator (fun _ ↦ μ i (s i)) ξ := fun ξ ↦ by
      rw [Measure.map_apply (measurable_update ξ) hS]
      by_cases hx : ξ ∈ S₀.pi s
      · rw [show Function.update ξ i ⁻¹' Set.univ.pi s = s i by
            ext y
            simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
            exact ⟨fun h ↦ by simpa using h i, fun hy k ↦ if hk : k = i then
              by subst hk; simpa using hy else by rw [Function.update_of_ne hk]; exact hx k hk⟩,
          Set.indicator_of_mem hx]
      · rw [show Function.update ξ i ⁻¹' Set.univ.pi s = ∅ by
            ext y
            simp only [S₀, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
              Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall] at hx ⊢
            obtain ⟨k, hk, hxk⟩ := hx
            exact ⟨k, by rwa [Function.update_of_ne hk]⟩,
          measure_empty, Set.indicator_of_notMem hx]
    have hS0 : S₀.pi s = Set.univ.pi (Function.update s i Set.univ) := by
      ext ξ
      simp only [S₀, Set.mem_pi, Set.mem_ofPred_eq, Set.mem_univ, forall_true_left]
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
  have hinner_all : ∀ ξ : StepVec n p, ∫ η : StepVec n p, ⟪η i, η j⟫_ℝ ∂(κ ξ) = 0 := by
    intro ξ
    rw [integral_map (measurable_update ξ).aemeasurable (by fun_prop)]
    have hupd : ∀ x : EuclideanSpace ℝ (Fin p),
        ⟪(Function.update ξ i x) i, (Function.update ξ i x) j⟫_ℝ = ⟪x, ξ j⟫_ℝ := fun x ↦ by
      rw [Function.update_self, Function.update_of_ne hij.symm]
    simp_rw [hupd]
    have hcomm := (innerSL ℝ (ξ j)).integral_comp_comm
      (InformationTheory.integrable_id_laplaceEuclideanMeasure 0 (θ i))
    have hzero : ∫ x : EuclideanSpace ℝ (Fin p), x ∂(μ i) = 0 :=
      InformationTheory.integral_id_laplaceEuclideanMeasure (hθ i) 0
    calc
      ∫ x : EuclideanSpace ℝ (Fin p), ⟪x, ξ j⟫_ℝ ∂(μ i)
          = ∫ x : EuclideanSpace ℝ (Fin p), ⟪ξ j, x⟫_ℝ ∂(μ i) :=
            integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm (ξ j) x)
      _ = ⟪ξ j, ∫ x : EuclideanSpace ℝ (Fin p), x ∂(μ i)⟫_ℝ := hcomm
      _ = 0 := by rw [hzero, inner_zero_right]
  have hint_inner : ∀ ξ : StepVec n p, Integrable (fun η : StepVec n p ↦ ⟪η i, η j⟫_ℝ) (κ ξ) := by
    intro ξ
    rw [integrable_map_measure (by fun_prop) (measurable_update ξ).aemeasurable]
    have hupd : ∀ x : EuclideanSpace ℝ (Fin p),
        ⟪(Function.update ξ i x) i, (Function.update ξ i x) j⟫_ℝ = ⟪x, ξ j⟫_ℝ := fun x ↦ by
      rw [Function.update_self, Function.update_of_ne hij.symm]
    refine ((InformationTheory.integrable_id_laplaceEuclideanMeasure 0 (θ i)).norm.const_mul
      ‖ξ j‖).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    dsimp only [Function.comp_apply, id_eq]
    rw [Real.norm_eq_abs, hupd x, mul_comm]
    exact abs_real_inner_le_norm x (ξ j)
  have hpos_neg : ∀ (ξ : StepVec n p),
      ∫⁻ η : StepVec n p, ENNReal.ofReal ⟪η i, η j⟫_ℝ ∂(κ ξ) =
      ∫⁻ η : StepVec n p, ENNReal.ofReal (-⟪η i, η j⟫_ℝ) ∂(κ ξ) := by
    intro ξ
    have heq0 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint_inner ξ)
    rw [hinner_all ξ] at heq0
    have hfin1 : (∫⁻ η : StepVec n p, ENNReal.ofReal ⟪η i, η j⟫_ℝ ∂(κ ξ)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hint_inner ξ).2.ne
        (lintegral_mono fun _ ↦ Real.ofReal_le_eNorm _)
    have hfin2 : (∫⁻ η : StepVec n p, ENNReal.ofReal (-⟪η i, η j⟫_ℝ) ∂(κ ξ)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hint_inner ξ).neg.2.ne
        (lintegral_mono fun _ ↦ Real.ofReal_le_eNorm _)
    exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp (sub_eq_zero.mp heq0.symm)
  change ∫ ξ : StepVec n p, ⟪ξ i, ξ j⟫_ℝ ∂(Measure.pi μ) = 0
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint_ij]
  conv_lhs => rw [hsplit]
  rw [Measure.lintegral_bind hκ_meas.aemeasurable (by fun_prop),
    Measure.lintegral_bind hκ_meas.aemeasurable (by fun_prop)]
  simp_rw [hpos_neg]
  exact sub_self _

/-- Lemma 2 (`\label{lemma2}`, part 3): conditional/step second moment bound
`𝔼[‖ȳ_k - h_k‖_2^2 | ℱ_k] = 𝔼[‖(1/n) ∑ i, ξ_{i,k}‖_2^2] ≤ 2 p θ̄^2 / n`. -/
theorem expected_gradTrack_sub_avgGrad_sq_le {n p : ℕ} [NeZero n] {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) :
    let θbar := Finset.univ.sup' Finset.univ_nonempty θ
    ∫ ξ_step, ‖(1 / (n : ℝ)) • (∑ i : Fin n, ξ_step i)‖ ^ 2 ∂(noiseStepMeasure (p := p) θ) ≤
      2 * (p : ℝ) * θbar ^ 2 / (n : ℝ) := by
  dsimp only
  set θbar := Finset.univ.sup' Finset.univ_nonempty θ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let μ : Fin n → Measure (EuclideanSpace ℝ (Fin p)) := fun k ↦
    InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) (θ k)
  have _ : ∀ k, IsProbabilityMeasure (μ k) :=
    fun k ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hθ k) 0
  have hint_diag : ∀ i : Fin n, Integrable (fun ξ : StepVec n p ↦ ‖ξ i‖ ^ 2)
      (Measure.pi μ) := fun i ↦
    integrable_comp_pi_eval μ i (integrable_norm_sq_laplaceEuclideanMeasure (hθ i))
  have hint_pair : ∀ i j : Fin n, Integrable (fun ξ : StepVec n p ↦ ⟪ξ i, ξ j⟫_ℝ)
      (Measure.pi μ) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa [real_inner_self_eq_norm_sq] using hint_diag i
    · refine ((hint_diag i).add (hint_diag j)).mono' (by fun_prop) (ae_of_all _ fun ξ ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs]
      have hcs := abs_real_inner_le_norm (ξ i) (ξ j)
      nlinarith [sq_nonneg (‖ξ i‖ - ‖ξ j‖)]
  have hnorm_expand : ∀ ξ : StepVec n p,
      ‖(1 / (n : ℝ)) • (∑ i : Fin n, ξ i)‖ ^ 2 =
        (1 / (n : ℝ)) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, ξ j⟫_ℝ := by
    intro ξ
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, ← real_inner_self_eq_norm_sq,
      sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  change ∫ ξ : StepVec n p, ‖(1 / (n : ℝ)) • (∑ i : Fin n, ξ i)‖ ^ 2 ∂(Measure.pi μ) ≤ _
  simp_rw [hnorm_expand]
  rw [integral_const_mul, integral_finsetSum fun i _ ↦
    integrable_finsetSum fun j _ ↦ hint_pair i j]
  simp_rw [integral_finsetSum fun j _ ↦ hint_pair _ j]
  have hdiag_val : ∀ i : Fin n,
      ∫ ξ : StepVec n p, ⟪ξ i, ξ i⟫_ℝ ∂(Measure.pi μ) ≤ 2 * (p : ℝ) * θbar ^ 2 := by
    intro i
    simp_rw [real_inner_self_eq_norm_sq]
    rw [integral_comp_pi_eval μ i (integrable_norm_sq_laplaceEuclideanMeasure (hθ i)),
      integral_norm_sq_laplaceEuclideanMeasure_zero (hθ i)]
    have hθle : θ i ≤ θbar := Finset.le_sup' θ (Finset.mem_univ i)
    have hsq_le : (θ i) ^ 2 ≤ θbar ^ 2 := by nlinarith [hθ i]
    have hp0 : (0 : ℝ) ≤ 2 * (p : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left hsq_le hp0
  have hsum_le : ∑ i : Fin n, ∑ j : Fin n,
      ∫ ξ : StepVec n p, ⟪ξ i, ξ j⟫_ℝ ∂(Measure.pi μ) ≤ (n : ℝ) * (2 * (p : ℝ) * θbar ^ 2) := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, ∫ ξ : StepVec n p, ⟪ξ i, ξ j⟫_ℝ ∂(Measure.pi μ)
          = ∑ i : Fin n, ∫ ξ : StepVec n p, ⟪ξ i, ξ i⟫_ℝ ∂(Measure.pi μ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · intro j _ hji
              exact integral_inner_noiseStepMeasure_eq_zero hθ hji.symm
            · simp
      _ ≤ ∑ _ : Fin n, 2 * (p : ℝ) * θbar ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hdiag_val i
      _ = (n : ℝ) * (2 * (p : ℝ) * θbar ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
  calc
    (1 / (n : ℝ)) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        ∫ ξ : StepVec n p, ⟪ξ i, ξ j⟫_ℝ ∂(Measure.pi μ)
        ≤ (1 / (n : ℝ)) ^ 2 * ((n : ℝ) * (2 * (p : ℝ) * θbar ^ 2)) := by gcongr
    _ = 2 * (p : ℝ) * θbar ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']

/-- Integrability of `‖∑ j, c j • ξ j‖²` under `noiseStepMeasure θ`. -/
lemma integrable_linComb_norm_sq_noiseStepMeasure {n p : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) (c : Fin n → ℝ) :
    Integrable (fun ξ : Fin n → EuclideanSpace ℝ (Fin p) ↦ ‖∑ j : Fin n, c j • ξ j‖ ^ 2)
      (noiseStepMeasure (p := p) θ) := by
  let μ : Fin n → Measure (EuclideanSpace ℝ (Fin p)) := fun k ↦
    InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) (θ k)
  have _ : ∀ k, IsProbabilityMeasure (μ k) :=
    fun k ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hθ k) 0
  have hint_diag (i : Fin n) : Integrable (fun ξ : StepVec n p ↦ ‖ξ i‖ ^ 2) (Measure.pi μ) :=
    integrable_comp_pi_eval μ i (integrable_norm_sq_laplaceEuclideanMeasure (hθ i))
  have hint_pair (i j : Fin n) :
      Integrable (fun ξ : StepVec n p ↦ ⟪ξ i, ξ j⟫_ℝ) (Measure.pi μ) := by
    by_cases hij : i = j
    · subst hij; simpa [real_inner_self_eq_norm_sq] using hint_diag i
    · refine ((hint_diag i).add (hint_diag j)).mono' (by fun_prop) (ae_of_all _ fun ξ ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs]
      have hcs := abs_real_inner_le_norm (ξ i) (ξ j)
      nlinarith [sq_nonneg (‖ξ i‖ - ‖ξ j‖)]
  have hexp : (fun ξ : StepVec n p ↦ ‖∑ j : Fin n, c j • ξ j‖ ^ 2) =
      fun ξ ↦ ∑ i : Fin n, ∑ j : Fin n, (c i * c j) * ⟪ξ i, ξ j⟫_ℝ := by
    ext ξ; rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  change Integrable (fun ξ : StepVec n p ↦ ‖∑ j : Fin n, c j • ξ j‖ ^ 2) (Measure.pi μ)
  rw [hexp]
  exact integrable_finsetSum fun i _ ↦ integrable_finsetSum fun j _ ↦
    (hint_pair i j).const_mul _

/-- Exact second moment of a linear combination `∑ j, c j • ξ j` under `noiseStepMeasure θ`. -/
lemma integral_linComb_norm_sq_noiseStepMeasure {n p : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) (c : Fin n → ℝ) :
    ∫ ξ : Fin n → EuclideanSpace ℝ (Fin p), ‖∑ j : Fin n, c j • ξ j‖ ^ 2 ∂
      (noiseStepMeasure (p := p) θ) = ∑ j : Fin n, (c j) ^ 2 * (2 * (p : ℝ) * (θ j) ^ 2) := by
  let μ : Fin n → Measure (EuclideanSpace ℝ (Fin p)) := fun k ↦
    InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) (θ k)
  have _ : ∀ k, IsProbabilityMeasure (μ k) :=
    fun k ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hθ k) 0
  have hint_diag (i : Fin n) : Integrable (fun ξ : StepVec n p ↦ ‖ξ i‖ ^ 2) (Measure.pi μ) :=
    integrable_comp_pi_eval μ i (integrable_norm_sq_laplaceEuclideanMeasure (hθ i))
  have hint_pair (i j : Fin n) :
      Integrable (fun ξ : StepVec n p ↦ ⟪ξ i, ξ j⟫_ℝ) (Measure.pi μ) := by
    by_cases hij : i = j
    · subst hij; simpa [real_inner_self_eq_norm_sq] using hint_diag i
    · refine ((hint_diag i).add (hint_diag j)).mono' (by fun_prop) (ae_of_all _ fun ξ ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs]
      have hcs := abs_real_inner_le_norm (ξ i) (ξ j)
      nlinarith [sq_nonneg (‖ξ i‖ - ‖ξ j‖)]
  have hexp (ξ : StepVec n p) :
      ‖∑ j : Fin n, c j • ξ j‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (c i * c j) * ⟪ξ i, ξ j⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  change ∫ ξ : StepVec n p, ‖∑ j : Fin n, c j • ξ j‖ ^ 2 ∂(Measure.pi μ) = _
  simp_rw [hexp]
  rw [integral_finsetSum fun i _ ↦ integrable_finsetSum fun j _ ↦ (hint_pair i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum fun j _ ↦ (hint_pair i j).const_mul _]
  rw [Finset.sum_eq_single i]
  · rw [integral_const_mul, ← sq]
    simp_rw [real_inner_self_eq_norm_sq]
    rw [integral_comp_pi_eval μ i (integrable_norm_sq_laplaceEuclideanMeasure (hθ i)),
      integral_norm_sq_laplaceEuclideanMeasure_zero (hθ i)]
  · intro j _ hji
    have hzero : ∫ ξ : StepVec n p, ⟪ξ i, ξ j⟫_ℝ ∂(Measure.pi μ) = 0 :=
      integral_inner_noiseStepMeasure_eq_zero hθ hji.symm
    rw [integral_const_mul, hzero, mul_zero]
  · simp

/-- Integrability of `⟪v, ∑ j, c j • ξ j⟫_ℝ` under `noiseStepMeasure θ`. -/
lemma integrable_inner_linComb_noiseStepMeasure {n p : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) (v : EuclideanSpace ℝ (Fin p)) (c : Fin n → ℝ) :
    Integrable (fun ξ : Fin n → EuclideanSpace ℝ (Fin p) ↦ ⟪v, ∑ j : Fin n, c j • ξ j⟫_ℝ)
      (noiseStepMeasure (p := p) θ) := by
  let μ : Fin n → Measure (EuclideanSpace ℝ (Fin p)) := fun k ↦
    InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) (θ k)
  have _ : ∀ k, IsProbabilityMeasure (μ k) :=
    fun k ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hθ k) 0
  have hint_j (j : Fin n) : Integrable (fun ξ : StepVec n p ↦ ⟪v, ξ j⟫_ℝ) (Measure.pi μ) := by
    have hnorm : Integrable (fun ξ : StepVec n p ↦ ‖ξ j‖) (Measure.pi μ) :=
      integrable_comp_pi_eval μ j
        (InformationTheory.integrable_id_laplaceEuclideanMeasure 0 (θ j)).norm
    have haesm : AEStronglyMeasurable (fun ξ : StepVec n p ↦ ⟪v, ξ j⟫_ℝ) (Measure.pi μ) :=
      ((innerSL ℝ v).continuous.comp (continuous_apply j)).measurable.aestronglyMeasurable
    refine (hnorm.const_mul ‖v‖).mono' haesm (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm v (ξ j)
  have hexp : (fun ξ : StepVec n p ↦ ⟪v, ∑ j : Fin n, c j • ξ j⟫_ℝ) =
      fun ξ ↦ ∑ j : Fin n, c j * ⟪v, ξ j⟫_ℝ := by
    ext ξ; rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right]
  change Integrable (fun ξ : StepVec n p ↦ ⟪v, ∑ j : Fin n, c j • ξ j⟫_ℝ) (Measure.pi μ)
  rw [hexp]; exact integrable_finsetSum fun j _ ↦ (hint_j j).const_mul _

/-- Mean zero of `⟪v, ∑ j, c j • ξ j⟫_ℝ` under `noiseStepMeasure θ`. -/
lemma integral_inner_linComb_noiseStepMeasure {n p : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) (v : EuclideanSpace ℝ (Fin p)) (c : Fin n → ℝ) :
    ∫ ξ : Fin n → EuclideanSpace ℝ (Fin p), ⟪v, ∑ j : Fin n, c j • ξ j⟫_ℝ ∂
      (noiseStepMeasure (p := p) θ) = 0 := by
  let μ : Fin n → Measure (EuclideanSpace ℝ (Fin p)) := fun k ↦
    InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) (θ k)
  have _ : ∀ k, IsProbabilityMeasure (μ k) :=
    fun k ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hθ k) 0
  have hint_j (j : Fin n) : Integrable (fun ξ : StepVec n p ↦ ⟪v, ξ j⟫_ℝ) (Measure.pi μ) := by
    have hnorm : Integrable (fun ξ : StepVec n p ↦ ‖ξ j‖) (Measure.pi μ) :=
      integrable_comp_pi_eval μ j
        (InformationTheory.integrable_id_laplaceEuclideanMeasure 0 (θ j)).norm
    have haesm : AEStronglyMeasurable (fun ξ : StepVec n p ↦ ⟪v, ξ j⟫_ℝ) (Measure.pi μ) :=
      ((innerSL ℝ v).continuous.comp (continuous_apply j)).measurable.aestronglyMeasurable
    refine (hnorm.const_mul ‖v‖).mono' haesm (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm v (ξ j)
  have hexp (ξ : StepVec n p) : ⟪v, ∑ j : Fin n, c j • ξ j⟫_ℝ = ∑ j : Fin n, c j * ⟪v, ξ j⟫_ℝ := by
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right]
  change ∫ ξ : StepVec n p, ⟪v, ∑ j : Fin n, c j • ξ j⟫_ℝ ∂(Measure.pi μ) = 0
  simp_rw [hexp]
  rw [integral_finsetSum fun j _ ↦ (hint_j j).const_mul _]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul]
  have hid : ∫ ξ : StepVec n p, ⟪v, ξ j⟫_ℝ ∂(Measure.pi μ) = 0 := by
    have h1 : ∫ ξ : StepVec n p, ⟪v, ξ j⟫_ℝ ∂(Measure.pi μ) =
        ∫ x : EuclideanSpace ℝ (Fin p), ⟪v, x⟫_ℝ ∂(μ j) := by
      refine integral_comp_pi_eval μ j ?_
      refine ((InformationTheory.integrable_id_laplaceEuclideanMeasure 0 (θ j)).norm.const_mul
        ‖v‖).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm v x
    rw [h1]
    have hcomm := (innerSL ℝ v).integral_comp_comm
      (InformationTheory.integrable_id_laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) (θ j))
    have hid0 := InformationTheory.integral_id_laplaceEuclideanMeasure (hθ j)
      (0 : EuclideanSpace ℝ (Fin p))
    simpa [hid0] using hcomm
  rw [hid, mul_zero]

/-- Expected squared `ℓ₂`-difference of two independent step-noise vectors `(ξ_k, ξ_{k+1})`
drawn from `noiseStepMeasure θ`: `𝔼[‖ξ_{k+1} - ξ_k‖_2^2] ≤ 4 p n θ̄^2`. -/
lemma expected_noise_diff_sq_le {n p : ℕ} [NeZero n] {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) :
    let θbar := Finset.univ.sup' Finset.univ_nonempty θ
    ∫ q : (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → EuclideanSpace ℝ (Fin p)),
        ∑ i : Fin n, ‖q.2 i - q.1 i‖ ^ 2 ∂
      ((noiseStepMeasure (p := p) θ).prod (noiseStepMeasure (p := p) θ)) ≤
      4 * (p : ℝ) * (n : ℝ) * θbar ^ 2 := by
  dsimp only
  set θbar := Finset.univ.sup' Finset.univ_nonempty θ
  let μ : Fin n → Measure (EuclideanSpace ℝ (Fin p)) := fun k ↦
    InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin p)) (θ k)
  have _ : ∀ k, IsProbabilityMeasure (μ k) :=
    fun k ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hθ k) 0
  let S : Measure (StepVec n p) := Measure.pi μ
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  have hint_one : ∀ i : Fin n, Integrable (fun ξ : StepVec n p ↦ ‖ξ i‖ ^ 2) S := fun i ↦
    integrable_comp_pi_eval μ i (integrable_norm_sq_laplaceEuclideanMeasure (hθ i))
  have hint_id : ∀ i : Fin n, Integrable (fun ξ : StepVec n p ↦ ξ i) S := fun i ↦
    integrable_eval (InformationTheory.integrable_id_laplaceEuclideanMeasure 0 (θ i))
  have hint_norm : ∀ i : Fin n, Integrable (fun ξ : StepVec n p ↦ ‖ξ i‖) S :=
    fun i ↦ (hint_id i).norm
  have hmean_zero : ∀ i : Fin n, ∫ ξ : StepVec n p, ξ i ∂S = 0 := by
    intro i
    change ∫ ξ : StepVec n p, ξ i ∂(Measure.pi μ) = 0
    rw [integral_eval, InformationTheory.integral_id_laplaceEuclideanMeasure (hθ i) 0]
  have hint_term : ∀ i : Fin n, Integrable (fun q : StepVec n p × StepVec n p ↦ ‖q.2 i - q.1 i‖ ^ 2)
      (S.prod S) := by
    intro i
    refine
      ((((hint_one i).comp_snd (μ := S)).add ((hint_one i).comp_fst (ν := S))).const_mul 2).mono'
        (by fun_prop) (ae_of_all _ fun q ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖q.2 i - q.1 i‖))]
    have htri := norm_sub_le (q.2 i) (q.1 i)
    nlinarith [sq_nonneg (‖q.2 i‖ - ‖q.1 i‖), norm_nonneg (q.2 i - q.1 i),
      norm_nonneg (q.2 i), norm_nonneg (q.1 i)]
  change ∫ q : StepVec n p × StepVec n p, ∑ i : Fin n, ‖q.2 i - q.1 i‖ ^ 2 ∂(S.prod S) ≤ _
  rw [integral_finsetSum fun i _ ↦ hint_term i]
  have hi_le : ∀ i : Fin n,
      ∫ q : StepVec n p × StepVec n p, ‖q.2 i - q.1 i‖ ^ 2 ∂(S.prod S) ≤
        4 * (p : ℝ) * θbar ^ 2 := by
    intro i
    have hexp : ∀ q : StepVec n p × StepVec n p,
        ‖q.2 i - q.1 i‖ ^ 2 = ‖q.2 i‖ ^ 2 - 2 * ⟪q.2 i, q.1 i⟫_ℝ + ‖q.1 i‖ ^ 2 := by
      intro q
      rw [norm_sub_sq_real]
    simp_rw [hexp]
    have hint_in :
        Integrable (fun q : StepVec n p × StepVec n p ↦ ⟪q.2 i, q.1 i⟫_ℝ) (S.prod S) := by
      refine (Integrable.mul_prod (hint_norm i) (hint_norm i)).mono'
        (by fun_prop) (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_eq_abs, mul_comm]
      exact abs_real_inner_le_norm (q.2 i) (q.1 i)
    have h1 : Integrable (fun q : StepVec n p × StepVec n p ↦ ‖q.2 i‖ ^ 2) (S.prod S) :=
      (hint_one i).comp_snd (μ := S)
    have h2 : Integrable (fun q : StepVec n p × StepVec n p ↦ ‖q.1 i‖ ^ 2) (S.prod S) :=
      (hint_one i).comp_fst (ν := S)
    have hlin : ∫ q : StepVec n p × StepVec n p,
        (‖q.2 i‖ ^ 2 - 2 * ⟪q.2 i, q.1 i⟫_ℝ + ‖q.1 i‖ ^ 2) ∂(S.prod S) =
        (∫ q : StepVec n p × StepVec n p, ‖q.2 i‖ ^ 2 ∂(S.prod S)) -
        2 * (∫ q : StepVec n p × StepVec n p, ⟪q.2 i, q.1 i⟫_ℝ ∂(S.prod S)) +
        (∫ q : StepVec n p × StepVec n p, ‖q.1 i‖ ^ 2 ∂(S.prod S)) :=
      (integral_add (h1.sub (hint_in.const_mul 2)) h2).trans
        (congrArg (· + _) ((integral_sub h1 (hint_in.const_mul 2)).trans
          (congrArg (_ - ·) (integral_const_mul 2 _))))
    rw [hlin, integral_prod _ h1, integral_prod _ h2]
    simp only [integral_const, probReal_univ, one_smul]
    have hin_zero : ∫ q : StepVec n p × StepVec n p, ⟪q.2 i, q.1 i⟫_ℝ ∂(S.prod S) = 0 := by
      rw [integral_prod _ hint_in]
      have hinner : ∀ x : StepVec n p, ∫ y : StepVec n p, ⟪y i, x i⟫_ℝ ∂S = 0 := by
        intro x
        have hcomm := (innerSL ℝ (x i)).integral_comp_comm (hint_id i)
        simp only [innerSL_apply_apply, hmean_zero i, inner_zero_right] at hcomm
        simpa [real_inner_comm] using hcomm
      simp [hinner]
    rw [hin_zero, mul_zero, sub_zero]
    change (∫ ξ : StepVec n p, ‖ξ i‖ ^ 2 ∂(Measure.pi μ)) +
      (∫ ξ : StepVec n p, ‖ξ i‖ ^ 2 ∂(Measure.pi μ)) ≤ _
    rw [integral_comp_pi_eval μ i (integrable_norm_sq_laplaceEuclideanMeasure (hθ i)),
      integral_norm_sq_laplaceEuclideanMeasure_zero (hθ i)]
    have hθle : θ i ≤ θbar := Finset.le_sup' θ (Finset.mem_univ i)
    have hsq_le : (θ i) ^ 2 ≤ θbar ^ 2 := by nlinarith [hθ i]
    have hp0 : (0 : ℝ) ≤ 4 * (p : ℝ) := by positivity
    calc
      2 * (p : ℝ) * (θ i) ^ 2 + 2 * (p : ℝ) * (θ i) ^ 2 = 4 * (p : ℝ) * (θ i) ^ 2 := by ring
      _ ≤ 4 * (p : ℝ) * θbar ^ 2 := mul_le_mul_of_nonneg_left hsq_le hp0
  calc
    ∑ i : Fin n, ∫ q : StepVec n p × StepVec n p, ‖q.2 i - q.1 i‖ ^ 2 ∂(S.prod S)
        ≤ ∑ _ : Fin n, 4 * (p : ℝ) * θbar ^ 2 := Finset.sum_le_sum fun i _ ↦ hi_le i
    _ = 4 * (p : ℝ) * (n : ℝ) * θbar ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma strongConvexOn_avgObj {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g) :
    StrongConvexOn Set.univ μ (fun x ↦ (1 / (n : ℝ)) * globalObj f x) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsc := hCost.strongConvexOn_globalObj
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := hsc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  have hrhs : (1 / (n : ℝ)) *
      (a * globalObj f x + b * globalObj f y - a * b * ((n : ℝ) * μ / 2 * ‖x - y‖ ^ 2)) =
      a * ((1 / (n : ℝ)) * globalObj f x) + b * ((1 / (n : ℝ)) * globalObj f y) -
        a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
    field_simp [hn_pos.ne']
  linarith

private lemma hasLipschitzGrad_avgObj {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g) :
    TauCeti.HasLipschitzGrad L (fun x ↦ (1 / (n : ℝ)) * globalObj f x)
      (fun x ↦ (1 / (n : ℝ)) • ∑ i : Fin n, g i x) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  refine ⟨hCost.2.1.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hfd :=
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hCost.hasGradientAt_globalObj x)).const_smul
        (1 / (n : ℝ))
    refine hfd.congr_fderiv ?_
    ext v
    simp [innerSL_apply_apply]
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
    have hsum : ‖∑ i : Fin n, (g i x - g i y)‖ ≤ (n : ℝ) * (L * ‖x - y‖) := by
      calc
        ‖∑ i : Fin n, (g i x - g i y)‖ ≤ ∑ i : Fin n, ‖g i x - g i y‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, L * ‖x - y‖ :=
            Finset.sum_le_sum fun i _ ↦ hCost.norm_grad_sub_le i x y
        _ = (n : ℝ) * (L * ‖x - y‖) := by simp [Finset.sum_const, nsmul_eq_mul]
    calc
      1 / (n : ℝ) * ‖∑ i : Fin n, (g i x - g i y)‖ ≤ 1 / (n : ℝ) * ((n : ℝ) * (L * ‖x - y‖)) := by
        gcongr
      _ = L * ‖x - y‖ := by field_simp [hn_pos.ne']

/-- Lemma 3 (`\label{lemma3}`, general step size `0 < η'`, covering `0 < η' < 2 / μ` and
`0 < η' < 2 / L`): gradient descent on the average objective contracts toward `optimalPoint hCost`
with factor `max |1 - μ * η'| |1 - L * η'|`. -/
theorem gradient_descent_contraction_general {n p : ℕ} [NeZero n] {μ L η' : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g) (hη0 : 0 < η')
    (x : EuclideanSpace ℝ (Fin p)) :
    ‖x - η' • ((1 / (n : ℝ)) • ∑ i : Fin n, g i x) - optimalPoint hCost‖ ≤
      max |1 - μ * η'| |1 - L * η'| * ‖x - optimalPoint hCost‖ := by
  let xstar := optimalPoint hCost
  let G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun z ↦ (1 / (n : ℝ)) • ∑ i : Fin n, g i z
  have hsc := strongConvexOn_avgObj hCost
  have hsmooth := hasLipschitzGrad_avgObj hCost
  have hGxstar : (1 / (n : ℝ)) • ∑ i : Fin n, g i xstar = 0 := by
    simp [xstar, show ∑ i : Fin n, g i (optimalPoint hCost) = 0 from
      globalGrad_optimalPoint_eq_zero hCost]
  by_cases hle : η' ≤ 2 / (μ + L)
  · by_cases hp : p = 0
    · subst hp
      rw [Subsingleton.elim
        (x - η' • ((1 / (n : ℝ)) • ∑ i : Fin n, g i x) - optimalPoint hCost) 0, norm_zero]
      exact mul_nonneg ((abs_nonneg _).trans (le_max_left _ _)) (norm_nonneg _)
    · have hnt : Nontrivial (EuclideanSpace ℝ (Fin p)) := by
        refine ⟨⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun heq ↦ ?_⟩⟩
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v ⟨0, Nat.pos_of_ne_zero hp⟩) heq
        simp at h0
      have hcontr :=
        TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial
          hCost.1 hCost.2.1 hsc hsmooth hη0.le hle x xstar
      rw [hGxstar, smul_zero, sub_zero] at hcontr
      have habs : 1 - μ * η' ≤ max |1 - μ * η'| |1 - L * η'| :=
        (le_abs_self _).trans (le_max_left _ _)
      exact hcontr.trans (mul_le_mul_of_nonneg_right habs (norm_nonneg _))
  · push Not at hle
    have hsum_pos : 0 < μ + L := add_pos hCost.1 hCost.2.1
    have h2_le : 2 ≤ η' * (μ + L) := (div_lt_iff₀ hsum_pos).mp hle |>.le
    have hnest := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
      hCost.1 hCost.2.1 hsc hsmooth x xstar
    rw [hGxstar, sub_zero] at hnest
    have hGx_lip : ‖G x‖ ≤ L * ‖x - xstar‖ := by
      dsimp only [G]
      rw [← sub_zero ((1 / (n : ℝ)) • ∑ i : Fin n, g i x), ← hGxstar]
      exact hsmooth.lipschitz x xstar
    have hGx_sq : ‖G x‖ ^ 2 ≤ L ^ 2 * ‖x - xstar‖ ^ 2 := by
      nlinarith [norm_nonneg (G x), hCost.2.1]
    have hstep_eq : x - η' • G x - xstar = (x - xstar) - η' • G x := by abel
    have hexp : ‖x - η' • G x - xstar‖ ^ 2 =
        ‖x - xstar‖ ^ 2 - 2 * η' * ⟪G x, x - xstar⟫_ℝ + η' ^ 2 * ‖G x‖ ^ 2 := by
      rw [hstep_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη0.le, real_inner_smul_right,
        real_inner_comm, mul_pow]
      ring
    have hnest_mul : (μ + L) * (μ * L / (μ + L) * ‖x - xstar‖ ^ 2 + 1 / (μ + L) * ‖G x‖ ^ 2) ≤
        (μ + L) * ⟪G x, x - xstar⟫_ℝ := mul_le_mul_of_nonneg_left hnest hsum_pos.le
    have hlhs_nest : (μ + L) * (μ * L / (μ + L) * ‖x - xstar‖ ^ 2 + 1 / (μ + L) * ‖G x‖ ^ 2) =
        μ * L * ‖x - xstar‖ ^ 2 + ‖G x‖ ^ 2 := by
      field_simp [hsum_pos.ne']
    rw [hlhs_nest] at hnest_mul
    have hcoeff_nn : 0 ≤ η' ^ 2 * (μ + L) - 2 * η' := by nlinarith
    have hcomb : (μ + L) * ‖x - η' • G x - xstar‖ ^ 2 ≤
        (μ + L) * ((1 - L * η') ^ 2 * ‖x - xstar‖ ^ 2) := by
      have h1 : 2 * η' * (μ * L * ‖x - xstar‖ ^ 2 + ‖G x‖ ^ 2) ≤
          2 * η' * ((μ + L) * ⟪G x, x - xstar⟫_ℝ) :=
        mul_le_mul_of_nonneg_left hnest_mul (by positivity)
      have h2 : (η' ^ 2 * (μ + L) - 2 * η') * ‖G x‖ ^ 2 ≤
          (η' ^ 2 * (μ + L) - 2 * η') * (L ^ 2 * ‖x - xstar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hGx_sq hcoeff_nn
      calc
        (μ + L) * ‖x - η' • G x - xstar‖ ^ 2
            = (μ + L) * ‖x - xstar‖ ^ 2 - 2 * η' * ((μ + L) * ⟪G x, x - xstar⟫_ℝ) +
                (η' ^ 2 * (μ + L)) * ‖G x‖ ^ 2 := by rw [hexp]; ring
        _ ≤ (μ + L) * ‖x - xstar‖ ^ 2 - 2 * η' * (μ * L * ‖x - xstar‖ ^ 2 + ‖G x‖ ^ 2) +
                (η' ^ 2 * (μ + L)) * ‖G x‖ ^ 2 := by linarith
        _ = (μ + L - 2 * η' * μ * L) * ‖x - xstar‖ ^ 2 +
                (η' ^ 2 * (μ + L) - 2 * η') * ‖G x‖ ^ 2 := by ring
        _ ≤ (μ + L - 2 * η' * μ * L) * ‖x - xstar‖ ^ 2 +
                (η' ^ 2 * (μ + L) - 2 * η') * (L ^ 2 * ‖x - xstar‖ ^ 2) := by linarith
        _ = (μ + L) * ((1 - L * η') ^ 2 * ‖x - xstar‖ ^ 2) := by ring
    have hsq_le : ‖x - η' • G x - xstar‖ ^ 2 ≤ (|1 - L * η'| * ‖x - xstar‖) ^ 2 := by
      rw [mul_pow, sq_abs]
      exact le_of_mul_le_mul_left hcomb hsum_pos
    have hnorm_le : ‖x - η' • G x - xstar‖ ≤ |1 - L * η'| * ‖x - xstar‖ :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp hsq_le
    exact hnorm_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Lemma 3 (`\label{lemma3}`): for `0 < η'` and `η' ≤ 2 / (μ + L)` (in particular for
`η' < 1 / (μ + L)`), gradient descent on the average objective contracts with
factor `1 - η' * μ`. -/
theorem gradient_descent_contraction {n p : ℕ} [NeZero n] {μ L η' : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g) (hη0 : 0 < η') (hη : η' ≤ 2 / (μ + L))
    (x : EuclideanSpace ℝ (Fin p)) :
    ‖x - η' • ((1 / (n : ℝ)) • ∑ i : Fin n, g i x) - optimalPoint hCost‖ ≤
      (1 - η' * μ) * ‖x - optimalPoint hCost‖ := by
  let xstar := optimalPoint hCost
  by_cases hp : p = 0
  · subst hp
    rw [Subsingleton.elim
      (x - η' • ((1 / (n : ℝ)) • ∑ i : Fin n, g i x) - optimalPoint hCost) 0,
      Subsingleton.elim x xstar, sub_self, norm_zero, mul_zero]
  · have hnt : Nontrivial (EuclideanSpace ℝ (Fin p)) := by
      refine ⟨⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun heq ↦ ?_⟩⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v ⟨0, Nat.pos_of_ne_zero hp⟩) heq
      simp at h0
    have hcontr := TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial
      hCost.1 hCost.2.1 (strongConvexOn_avgObj hCost) (hasLipschitzGrad_avgObj hCost)
      hη0.le hη x xstar
    have hGxstar : (1 / (n : ℝ)) • ∑ i : Fin n, g i xstar = 0 := by
      simp [xstar, show ∑ i : Fin n, g i (optimalPoint hCost) = 0 from
        globalGrad_optimalPoint_eq_zero hCost]
    rw [hGxstar, smul_zero, sub_zero, mul_comm μ η'] at hcontr
    exact hcontr

end Lemma2And3

/-! ### 2. $3 \times 3$ Nonnegative Matrix Criterion (`\label{lemma8}`) -/

section Matrix3Criterion

private lemma det_fin3_explicit (B : Matrix (Fin 3) (Fin 3) ℝ) :
    B.det = B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) -
            B 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0) +
            B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0) := by
  rw [Matrix.det_fin_three]
  ring

private lemma adjugate_fin3_entries (B : Matrix (Fin 3) (Fin 3) ℝ) :
    B.adjugate 0 0 = B 1 1 * B 2 2 - B 1 2 * B 2 1 ∧
    B.adjugate 0 1 = -(B 0 1 * B 2 2 - B 0 2 * B 2 1) ∧
    B.adjugate 0 2 = B 0 1 * B 1 2 - B 0 2 * B 1 1 ∧
    B.adjugate 1 0 = -(B 1 0 * B 2 2 - B 1 2 * B 2 0) ∧
    B.adjugate 1 1 = B 0 0 * B 2 2 - B 0 2 * B 2 0 ∧
    B.adjugate 1 2 = -(B 0 0 * B 1 2 - B 0 2 * B 1 0) ∧
    B.adjugate 2 0 = B 1 0 * B 2 1 - B 1 1 * B 2 0 ∧
    B.adjugate 2 1 = -(B 0 0 * B 2 1 - B 0 1 * B 2 0) ∧
    B.adjugate 2 2 = B 0 0 * B 1 1 - B 0 1 * B 1 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] <;>
    ring

private lemma matrix3_adjugate_diag_pos_and_offdiag_nonneg {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hdiag : ∀ i : Fin 3, 0 < B i i) (hoff : ∀ i j : Fin 3, i ≠ j → B i j ≤ 0)
    (hdet : 0 < B.det) :
    (∀ i : Fin 3, 0 < B.adjugate i i) ∧ (∀ i j : Fin 3, 0 ≤ B.adjugate i j) := by
  have hb00 := hdiag 0; have hb11 := hdiag 1; have hb22 := hdiag 2
  have hb01 := hoff 0 1 (by decide); have hb02 := hoff 0 2 (by decide)
  have hb10 := hoff 1 0 (by decide); have hb12 := hoff 1 2 (by decide)
  have hb20 := hoff 2 0 (by decide); have hb21 := hoff 2 1 (by decide)
  have hdet' := det_fin3_explicit B
  obtain ⟨ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22⟩ := adjugate_fin3_entries B
  have h00 : 0 < B.adjugate 0 0 := by
    have h1 : B 0 1 * (B 1 0 * B 2 2) ≥ 0 := mul_nonneg_of_nonpos_of_nonpos hb01
      (mul_nonpos_of_nonpos_of_nonneg hb10 hb22.le)
    have h2 : B 0 1 * (B 1 2 * B 2 0) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb01
      (mul_nonneg_of_nonpos_of_nonpos hb12 hb20)
    have h3 : B 0 2 * (B 1 0 * B 2 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb02
      (mul_nonneg_of_nonpos_of_nonpos hb10 hb21)
    have h4 : B 0 2 * (B 1 1 * B 2 0) ≥ 0 := mul_nonneg_of_nonpos_of_nonpos hb02
      (mul_nonpos_of_nonneg_of_nonpos hb11.le hb20)
    have hprod : 0 < B 0 0 * B.adjugate 0 0 := by rw [ha00]; linarith
    exact pos_of_mul_pos_right hprod hb00.le
  have h11 : 0 < B.adjugate 1 1 := by
    have h1 : B 0 1 * (B 1 0 * B 2 2) ≥ 0 := mul_nonneg_of_nonpos_of_nonpos hb01
      (mul_nonpos_of_nonpos_of_nonneg hb10 hb22.le)
    have h2 : B 0 1 * (B 1 2 * B 2 0) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb01
      (mul_nonneg_of_nonpos_of_nonpos hb12 hb20)
    have h3 : B 0 2 * (B 1 0 * B 2 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb02
      (mul_nonneg_of_nonpos_of_nonpos hb10 hb21)
    have h4 : B 0 0 * (B 1 2 * B 2 1) ≥ 0 := mul_nonneg hb00.le
      (mul_nonneg_of_nonpos_of_nonpos hb12 hb21)
    have hprod : 0 < B 1 1 * B.adjugate 1 1 := by rw [ha11]; linarith
    exact pos_of_mul_pos_right hprod hb11.le
  have h22 : 0 < B.adjugate 2 2 := by
    have h1 : B 0 0 * (B 1 2 * B 2 1) ≥ 0 := mul_nonneg hb00.le
      (mul_nonneg_of_nonpos_of_nonpos hb12 hb21)
    have h2 : B 0 1 * (B 1 2 * B 2 0) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb01
      (mul_nonneg_of_nonpos_of_nonpos hb12 hb20)
    have h3 : B 0 2 * (B 1 0 * B 2 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb02
      (mul_nonneg_of_nonpos_of_nonpos hb10 hb21)
    have h4 : B 0 2 * (B 1 1 * B 2 0) ≥ 0 := mul_nonneg_of_nonpos_of_nonpos hb02
      (mul_nonpos_of_nonneg_of_nonpos hb11.le hb20)
    have hprod : 0 < B 2 2 * B.adjugate 2 2 := by rw [ha22]; linarith
    exact pos_of_mul_pos_right hprod hb22.le
  refine ⟨fun i ↦ by fin_cases i <;> assumption, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact h00.le
  · rw [ha01]; have := mul_nonpos_of_nonpos_of_nonneg hb01 hb22.le
    have := mul_nonneg_of_nonpos_of_nonpos hb02 hb21; linarith
  · rw [ha02]; have := mul_nonneg_of_nonpos_of_nonpos hb01 hb12
    have := mul_nonpos_of_nonpos_of_nonneg hb02 hb11.le; linarith
  · rw [ha10]; have := mul_nonpos_of_nonpos_of_nonneg hb10 hb22.le
    have := mul_nonneg_of_nonpos_of_nonpos hb12 hb20; linarith
  · exact h11.le
  · rw [ha12]; have := mul_nonpos_of_nonneg_of_nonpos hb00.le hb12
    have := mul_nonneg_of_nonpos_of_nonpos hb02 hb10; linarith
  · rw [ha20]; have := mul_nonneg_of_nonpos_of_nonpos hb10 hb21
    have := mul_nonpos_of_nonneg_of_nonpos hb11.le hb20; linarith
  · rw [ha21]; have := mul_nonpos_of_nonneg_of_nonpos hb00.le hb21
    have := mul_nonneg_of_nonpos_of_nonpos hb01 hb20; linarith
  · exact h22.le

/-- Lemma 7 (`\label{lemma8}`): for a $3 \times 3$ nonnegative matrix `M` with `M i i < lam` and
`0 < (lam • 1 - M).det`, there exists a strictly positive Lyapunov weight vector `w > 0` and
`0 < γ ≤ lam` such that `M *ᵥ w ≤ (lam - γ) • w` componentwise. -/
theorem matrix3_pos_lyapunov_vec_of_det_pos (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM_nn : ∀ i j : Fin 3, 0 ≤ M i j) {lam : ℝ} (hlam : 0 < lam)
    (hdiag : ∀ i : Fin 3, M i i < lam)
    (hdet : 0 < (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det) :
    ∃ (w : Fin 3 → ℝ) (γ : ℝ),
      (∀ i : Fin 3, 0 < w i) ∧ 0 < γ ∧ γ ≤ lam ∧
      ∀ i : Fin 3, (M.mulVec w) i ≤ (lam - γ) * w i := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := lam • 1 - M
  have hB_diag : ∀ i : Fin 3, 0 < B i i := fun i ↦ by
    simp [B, sub_pos.mpr (hdiag i)]
  have hB_off : ∀ i j : Fin 3, i ≠ j → B i j ≤ 0 := fun i j hij ↦ by
    simp [B, hij, hM_nn i j]
  obtain ⟨hadj_diag, hadj_nn⟩ := matrix3_adjugate_diag_pos_and_offdiag_nonneg hB_diag hB_off hdet
  let w : Fin 3 → ℝ := B.adjugate.mulVec (fun _ ↦ 1)
  have hw_pos : ∀ i : Fin 3, 0 < w i := fun i ↦ by
    have hsum : w i = ∑ j : Fin 3, B.adjugate i j := by
      simp [w, Matrix.mulVec, dotProduct]
    rw [hsum]
    exact lt_of_lt_of_le (hadj_diag i)
      (Finset.single_le_sum (fun j _ ↦ hadj_nn i j) (Finset.mem_univ i))
  have hBw : ∀ i : Fin 3, (B.mulVec w) i = B.det := by
    intro i
    have hmul : B.mulVec w = (B * B.adjugate).mulVec (fun _ ↦ 1) := by
      simp [w, Matrix.mulVec_mulVec]
    rw [hmul, Matrix.mul_adjugate]
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hMw : ∀ i : Fin 3, (M.mulVec w) i = lam * w i - B.det := by
    intro i
    have h1 := hBw i
    simp only [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at h1
    linarith
  let wmax : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  have hwmax_pos : 0 < wmax := lt_of_lt_of_le (hw_pos 0) (Finset.le_sup' w (Finset.mem_univ 0))
  have hw_le_max : ∀ i : Fin 3, w i ≤ wmax := fun i ↦ Finset.le_sup' w (Finset.mem_univ i)
  let γ : ℝ := B.det / wmax
  have hγ_pos : 0 < γ := div_pos hdet hwmax_pos
  have hγ_le_lam : γ ≤ lam := by
    rw [div_le_iff₀ hwmax_pos]
    have hMw0 : 0 ≤ (M.mulVec w) 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM_nn 0 j) (hw_pos j).le
    have hdet_le : B.det ≤ lam * w 0 := by linarith [hMw 0]
    exact hdet_le.trans (mul_le_mul_of_nonneg_left (hw_le_max 0) hlam.le)
  refine ⟨w, γ, hw_pos, hγ_pos, hγ_le_lam, fun i ↦ ?_⟩
  have hγw : γ * w i ≤ B.det := by
    calc
      γ * w i ≤ γ * wmax := mul_le_mul_of_nonneg_left (hw_le_max i) hγ_pos.le
      _ = B.det := div_mul_cancel₀ _ hwmax_pos.ne'
  linarith [hMw i]

private lemma matrix3_pow_nonneg {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM_nn : ∀ i j : Fin 3, 0 ≤ M i j) (k : ℕ) (i j : Fin 3) : 0 ≤ (M ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (hM_nn l j)

/-- Geometric power bound for a $3 \times 3$ nonnegative matrix satisfying `det(lam I - M) > 0`. -/
theorem matrix3_pow_mulVec_le (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM_nn : ∀ i j : Fin 3, 0 ≤ M i j) {lam : ℝ} (hlam : 0 < lam)
    (hdiag : ∀ i : Fin 3, M i i < lam)
    (hdet : 0 < (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det) (v₀ : Fin 3 → ℝ) :
    ∃ (w : Fin 3 → ℝ) (γ C₀ : ℝ),
      (∀ i : Fin 3, 0 < w i) ∧ 0 < γ ∧ γ ≤ lam ∧ 0 ≤ C₀ ∧
      ∀ (k : ℕ) (i : Fin 3), ((M ^ k).mulVec v₀) i ≤ (lam - γ) ^ k * C₀ * w i := by
  obtain ⟨w, γ, hw_pos, hγ_pos, hγ_le, hMw⟩ :=
    matrix3_pos_lyapunov_vec_of_det_pos M hM_nn hlam hdiag hdet
  have hρ_nn : 0 ≤ lam - γ := sub_nonneg.mpr hγ_le
  have hpow_w : ∀ (k : ℕ) (i : Fin 3), ((M ^ k).mulVec w) i ≤ (lam - γ) ^ k * w i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have h1 : (M.mulVec ((M ^ k).mulVec w)) i ≤ (M.mulVec (fun j ↦ (lam - γ) ^ k * w j)) i := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (hM_nn i j)
      have h2 : (M.mulVec (fun j ↦ (lam - γ) ^ k * w j)) i = (lam - γ) ^ k * (M.mulVec w) i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h2] at h1
      calc
        (M.mulVec ((M ^ k).mulVec w)) i ≤ (lam - γ) ^ k * (M.mulVec w) i := h1
        _ ≤ (lam - γ) ^ k * ((lam - γ) * w i) :=
            mul_le_mul_of_nonneg_left (hMw i) (pow_nonneg hρ_nn k)
        _ = (lam - γ) ^ (k + 1) * w i := by rw [pow_succ']; ring
  let C₀ : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v₀ i / w i))
  have hC₀_nn : 0 ≤ C₀ := le_max_left _ _
  have hv₀_le : ∀ j : Fin 3, v₀ j ≤ C₀ * w j := fun j ↦ by
    have hle : v₀ j / w j ≤ C₀ :=
      (Finset.le_sup' (fun i ↦ v₀ i / w i) (Finset.mem_univ j)).trans (le_max_right _ _)
    exact (div_le_iff₀ (hw_pos j)).mp hle
  refine ⟨w, γ, C₀, hw_pos, hγ_pos, hγ_le, hC₀_nn, fun k i ↦ ?_⟩
  have h1 : ((M ^ k).mulVec v₀) i ≤ ((M ^ k).mulVec (fun j ↦ C₀ * w j)) i := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hv₀_le j) (matrix3_pow_nonneg hM_nn k i j)
  have h2 : ((M ^ k).mulVec (fun j ↦ C₀ * w j)) i = C₀ * ((M ^ k).mulVec w) i := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h2] at h1
  calc
    ((M ^ k).mulVec v₀) i ≤ C₀ * ((M ^ k).mulVec w) i := h1
    _ ≤ C₀ * ((lam - γ) ^ k * w i) := mul_le_mul_of_nonneg_left (hpow_w k i) hC₀_nn
    _ = (lam - γ) ^ k * C₀ * w i := by ring

/-- Neumann partial-sum bound `∑ l < k, M^l b ≤ (I - M)⁻¹ b` for a $3 \times 3$ nonnegative matrix
`M` with `M i i < 1` and `det(I - M) > 0`. -/
theorem matrix3_neumann_sum_le (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM_nn : ∀ i j : Fin 3, 0 ≤ M i j) (hdiag : ∀ i : Fin 3, M i i < 1)
    (hdet : 0 < ((1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det)
    {b : Fin 3 → ℝ} (hb : ∀ i : Fin 3, 0 ≤ b i) (k : ℕ) (i : Fin 3) :
    ∑ l ∈ Finset.range k, ((M ^ l).mulVec b) i ≤
      (((1 : Matrix (Fin 3) (Fin 3) ℝ) - M)⁻¹.mulVec b) i := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := 1 - M
  have hB_diag : ∀ j : Fin 3, 0 < B j j := fun j ↦ by simp [B, sub_pos.mpr (hdiag j)]
  have hB_off : ∀ r s : Fin 3, r ≠ s → B r s ≤ 0 := fun r s hrs ↦ by
    simp [B, hrs, hM_nn r s]
  obtain ⟨_, hadj_nn⟩ := matrix3_adjugate_diag_pos_and_offdiag_nonneg hB_diag hB_off hdet
  have hBinv_nn : ∀ r s : Fin 3, 0 ≤ B⁻¹ r s := fun r s ↦ by
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hdet.le) (hadj_nn r s)
  have hBinv_mul : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hdet.ne')
  let S : Matrix (Fin 3) (Fin 3) ℝ := ∑ l ∈ Finset.range k, M ^ l
  have htele : B * S = 1 - M ^ k := by
    dsimp [B, S]
    rw [Matrix.mul_sum]
    have hterm : ∀ l : ℕ, (1 - M) * M ^ l = M ^ l - M ^ (l + 1) := fun l ↦ by
      rw [sub_mul, one_mul, pow_succ']
    simp_rw [hterm]
    exact Finset.sum_range_sub' (fun l ↦ M ^ l) k
  have hS_eq : S = B⁻¹ - B⁻¹ * M ^ k := by
    calc
      S = (B⁻¹ * B) * S := by rw [hBinv_mul, one_mul]
      _ = B⁻¹ * (B * S) := Matrix.mul_assoc _ _ _
      _ = B⁻¹ * (1 - M ^ k) := by rw [htele]
      _ = B⁻¹ - B⁻¹ * M ^ k := by rw [mul_sub, mul_one]
  have hrem_nn : 0 ≤ ((B⁻¹ * M ^ k).mulVec b) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (hb j)
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hBinv_nn i l) (matrix3_pow_nonneg hM_nn k l j)
  have hsum_vec : ∑ l ∈ Finset.range k, ((M ^ l).mulVec b) i = (S.mulVec b) i := by
    simp [S, Matrix.sum_mulVec]
  rw [hsum_vec, hS_eq, Matrix.sub_mulVec, Pi.sub_apply]
  change (B⁻¹.mulVec b) i - ((B⁻¹ * M ^ k).mulVec b) i ≤ (B⁻¹.mulVec b) i
  linarith

private lemma realSpectralRadius_smul_of_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {c : ℝ} (hc : 0 ≤ c) : (c • M).realSpectralRadius = c * M.realSpectralRadius := by
  have hlinf_smul (r : ℝ) (hr : 0 ≤ r) (N : Matrix (Fin n) (Fin n) ℝ) :
      (r • N).linftyOpNorm = r * N.linftyOpNorm := by
    rw [Matrix.linftyOpNorm_def, Matrix.linftyOpNorm_def]
    have hterm (i : Fin n) : ∑ j : Fin n, ‖(r • N) i j‖₊ =
        Real.toNNReal r * ∑ j : Fin n, ‖N i j‖₊ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ext; simp [Matrix.smul_apply, Real.norm_of_nonneg hr, Real.coe_toNNReal r hr]
    simp_rw [hterm]
    have hsup : Finset.univ.sup (fun i : Fin n ↦ Real.toNNReal r * ∑ j : Fin n, ‖N i j‖₊) =
        Real.toNNReal r * Finset.univ.sup (fun i : Fin n ↦ ∑ j : Fin n, ‖N i j‖₊) := by
      refine le_antisymm (Finset.sup_le fun i _ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup (f := fun a : Fin n ↦ ∑ j : Fin n, ‖N a j‖₊)
          (Finset.mem_univ i)) bot_le) ?_
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hr_pos : (0 : ℝ≥0) < Real.toNNReal r :=
          Real.toNNReal_pos.mpr (lt_of_le_of_ne hr (Ne.symm hr0))
        rw [← le_div_iff₀' hr_pos]
        refine Finset.sup_le fun i _ ↦ (le_div_iff₀' hr_pos).mpr ?_
        exact Finset.le_sup (f := fun a : Fin n ↦ Real.toNNReal r * ∑ j : Fin n, ‖N a j‖₊)
          (Finset.mem_univ i)
    rw [hsup, NNReal.coe_mul, Real.coe_toNNReal r hr]
  have htend1 := Matrix.tendsto_linftyOpNorm_pow_one_div_realSpectralRadius (c • M)
  have htend2 : Filter.Tendsto (fun k : ℕ ↦ c * ((M ^ k).linftyOpNorm) ^ (1 / (k : ℝ)))
      Filter.atTop (nhds (c * M.realSpectralRadius)) :=
    tendsto_const_nhds.mul (Matrix.tendsto_linftyOpNorm_pow_one_div_realSpectralRadius M)
  have hev : (fun k : ℕ ↦ (((c • M) ^ k).linftyOpNorm) ^ (1 / (k : ℝ))) =ᶠ[Filter.atTop]
      fun k : ℕ ↦ c * ((M ^ k).linftyOpNorm) ^ (1 / (k : ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    dsimp only
    have hpow_smul : ∀ m : ℕ, (c • M) ^ m = c ^ m • M ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        simp only [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
    rw [hpow_smul k, hlinf_smul (c ^ k) (pow_nonneg hc k),
      Real.mul_rpow (pow_nonneg hc k) (M ^ k).linftyOpNorm_nonneg,
      show (1 : ℝ) / (k : ℝ) = (k : ℝ)⁻¹ by rw [one_div],
      Real.pow_rpow_inv_natCast hc (Nat.ne_of_gt hk)]
  exact tendsto_nhds_unique (htend1.congr' hev) htend2

/-- Lemma 7 (`\label{lemma8}`): For a nonnegative $3 \times 3$ matrix `M` with `M i i < lam`
(`lam > 0`), `M.realSpectralRadius < lam ↔ 0 < (lam • 1 - M).det`. -/
theorem matrix3_realSpectralRadius_lt_iff_det_pos (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM_nn : ∀ i j : Fin 3, 0 ≤ M i j) {lam : ℝ} (hlam : 0 < lam)
    (hdiag : ∀ i : Fin 3, M i i < lam) :
    M.realSpectralRadius < lam ↔ 0 < (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det := by
  constructor
  · intro hρ_lt
    have hdet_ne : ∀ t : ℝ, M.realSpectralRadius < t →
        (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det ≠ 0 := by
      intro t ht hdet0
      let Mℂ : Matrix (Fin 3) (Fin 3) ℂ := M.map Complex.ofRealHom
      have hmap : (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).map Complex.ofRealHom =
          algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) (t : ℂ) - Mℂ := by
        ext i j
        simp only [Mℂ, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, Algebra.algebraMap_eq_smul_one, Complex.ofRealHom_eq_coe]
        split_ifs <;> simp
      have hdetℂ : (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) (t : ℂ) - Mℂ).det = 0 := by
        rw [← hmap]
        change ((RingHom.mapMatrix Complex.ofRealHom)
          (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M)).det = 0
        rw [← RingHom.map_det, hdet0, map_zero]
      have hnot_unit : ¬ IsUnit (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) (t : ℂ) - Mℂ) :=
        mt (fun hu ↦ (Matrix.isUnit_iff_isUnit_det _).mp hu)
          (by rw [hdetℂ]; exact not_isUnit_zero)
      have hmem : (t : ℂ) ∈ spectrum ℂ Mℂ := spectrum.mem_iff.mpr hnot_unit
      have hle : (‖(t : ℂ)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal M.realSpectralRadius := by
        rw [M.ofReal_realSpectralRadius_eq, spectralRadius_eq_of_unital]
        exact le_iSup₂_of_le (t : ℂ) hmem le_rfl
      have hof : ENNReal.ofReal |t| = (‖(t : ℂ)‖₊ : ℝ≥0∞) := by
        rw [Complex.nnNorm_real, ENNReal.coe_nnreal_eq, coe_nnNorm, Real.norm_eq_abs]
      rw [← hof] at hle
      have habs : |t| ≤ M.realSpectralRadius :=
        (ENNReal.ofReal_le_ofReal_iff M.realSpectralRadius_nonneg).mp hle
      linarith [le_abs_self t]
    let f : ℝ → ℝ := fun t ↦ (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det
    obtain ⟨a, b, c, hf⟩ : ∃ a b c : ℝ, ∀ t : ℝ, f t = t ^ 3 + a * t ^ 2 + b * t + c := by
      refine ⟨-(M 0 0 + M 1 1 + M 2 2),
        M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 -
          M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 1 2 * M 2 1,
        -(M 0 0 * M 1 1 * M 2 2) + M 0 0 * M 1 2 * M 2 1 + M 0 1 * M 1 0 * M 2 2 -
          M 0 1 * M 1 2 * M 2 0 - M 0 2 * M 1 0 * M 2 1 + M 0 2 * M 1 1 * M 2 0, fun t ↦ ?_⟩
      simp only [f, Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.isValue]
      norm_num
      ring
    have hf_cont : Continuous f := by
      have : f = fun t ↦ t ^ 3 + a * t ^ 2 + b * t + c := funext hf
      rw [this]; fun_prop
    let T : ℝ := max lam (1 + |a| + |b| + |c|)
    have hlam_T : lam ≤ T := le_max_left _ _
    have hT_ge1 : 1 ≤ T := le_trans (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c])
      (le_max_right _ _)
    have hT_pos : 0 < f T := by
      rw [hf T]
      have ha : -(|a| * T ^ 2) ≤ a * T ^ 2 := by
        nlinarith [neg_abs_le a, sq_nonneg T]
      have hb : -(|b| * T ^ 2) ≤ b * T := by
        have h1 : -|b| ≤ b := neg_abs_le b
        have h2 : -(|b| * T) ≤ b * T :=
          (neg_mul |b| T).symm ▸ mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hT_ge1)
        have h3 : |b| * T ≤ |b| * T ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg b)
        linarith
      have hc : -(|c| * T ^ 2) ≤ c := by
        have h1 : -|c| ≤ c := neg_abs_le c
        have h2 : |c| ≤ |c| * T ^ 2 :=
          le_mul_of_one_le_right (abs_nonneg c) (by nlinarith)
        linarith
      have hsum_le : |a| + |b| + |c| ≤ T - 1 := by linarith [le_max_right lam (1 + |a| + |b| + |c|)]
      nlinarith [sq_nonneg T]
    by_contra! hle0
    obtain ⟨t, ht_mem, ht0⟩ := intermediate_value_Icc hlam_T hf_cont.continuousOn
      ⟨hle0, hT_pos.le⟩
    exact hdet_ne t (lt_of_lt_of_le hρ_lt ht_mem.1) ht0
  · intro hdet
    let B : Matrix (Fin 3) (Fin 3) ℝ := lam • 1 - M
    have hB_diag : ∀ i : Fin 3, 0 < B i i := fun i ↦ by simp [B, sub_pos.mpr (hdiag i)]
    have hB_off : ∀ i j : Fin 3, i ≠ j → B i j ≤ 0 := fun i j hij ↦ by simp [B, hij, hM_nn i j]
    obtain ⟨_, hadj_nn⟩ := matrix3_adjugate_diag_pos_and_offdiag_nonneg hB_diag hB_off hdet
    have hBinv_nn : ∀ i j : Fin 3, 0 ≤ B⁻¹ i j := fun i j ↦ by
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hdet.le) (hadj_nn i j)
    let A : Matrix (Fin 3) (Fin 3) ℝ := lam⁻¹ • M
    let U : Matrix (Fin 3) (Fin 3) ℝ := lam • B⁻¹
    have hA_nn : ∀ i j : Fin 3, 0 ≤ A i j := fun i j ↦ mul_nonneg (inv_nonneg.mpr hlam.le)
      (hM_nn i j)
    have hU_nn : ∀ i j : Fin 3, 0 ≤ U i j := fun i j ↦ mul_nonneg hlam.le (hBinv_nn i j)
    have hAU : (1 - A) * U = 1 := by
      have h1A : 1 - A = lam⁻¹ • B := by
        ext i j
        simp only [A, B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> field_simp [hlam.ne']
      rw [h1A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
      exact Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hdet.ne')
    have hA_lt1 : A.realSpectralRadius < 1 :=
      Matrix.realSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg hA_nn hAU hU_nn
    rw [show A = lam⁻¹ • M from rfl,
      realSpectralRadius_smul_of_nonneg M (inv_nonneg.mpr hlam.le)] at hA_lt1
    have hmul := mul_lt_mul_of_pos_left hA_lt1 hlam
    rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, mul_one] at hmul

/-- Lemma 7 (`\label{lemma8}`), stated with `Matrix.perronRoot`. -/
theorem matrix3_perronRoot_lt_iff_det_pos (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM_nn : ∀ i j : Fin 3, 0 ≤ M i j) {lam : ℝ} (hlam : 0 < lam)
    (hdiag : ∀ i : Fin 3, M i i < lam) :
    M.perronRoot < lam ↔ 0 < (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det := by
  rw [← realSpectralRadius_eq_perronRoot M]
  exact matrix3_realSpectralRadius_lt_iff_det_pos M hM_nn hlam hdiag

/-- Any entrywise strictly positive $3 \times 3$ matrix is irreducible. -/
theorem matrix3_pos_isIrreducible {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM_pos : ∀ i j : Fin 3, 0 < M i j) : M.IsIrreducible :=
  (Matrix.isIrreducible_iff_forall_hasAccess (fun i j ↦ (hM_pos i j).le)).mpr fun i j ↦
    ⟨1, le_rfl, by simpa using hM_pos i j⟩

/-- For an entrywise strictly positive $3 \times 3$ matrix `M` with `M i i < lam` (`lam > 0`) and
`0 < (lam • 1 - M).det`, `0 < M.realSpectralRadius < lam` and `M` admits a strictly positive
right Perron eigenvector `w` (`M *ᵥ w = M.realSpectralRadius • w`). -/
theorem matrix3_perron_eigenvector_of_pos_det_pos {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM_pos : ∀ i j : Fin 3, 0 < M i j) {lam : ℝ} (hlam : 0 < lam)
    (hdiag : ∀ i : Fin 3, M i i < lam)
    (hdet : 0 < (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det) :
    0 < M.realSpectralRadius ∧ M.realSpectralRadius < lam ∧
    ∃ w : Fin 3 → ℝ, (∀ i : Fin 3, 0 < w i) ∧
      M.mulVec w = M.realSpectralRadius • w := by
  have hρ_lt := (matrix3_realSpectralRadius_lt_iff_det_pos M
    (fun i j ↦ (hM_pos i j).le) hlam hdiag).mpr hdet
  obtain ⟨r, hr_pos, hr_eq, w, _, hw_pos, _, hMw, _⟩ :=
    (matrix3_pos_isIrreducible hM_pos).exists_normalized_perron_eigenvectors
  rw [← realSpectralRadius_eq_perronRoot M] at hr_eq
  rw [← hr_eq]
  exact ⟨hr_pos, hr_eq ▸ hρ_lt, w, hw_pos, hMw⟩

end Matrix3Criterion

/-! ### 3. Lemma 9 (`\label{mainl}`, Appendix `\label{ap1}`, `(39)`–`(42)`): Lyapunov System -/

section Lemma9

/-- Auxiliary operator norm `‖T‖_{R',C'}` for the projection `T = [I_n  0_n]`. -/
noncomputable def sdOpNormT {n : ℕ} (normR' : (Fin n → ℝ) → ℝ)
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ) : ℝ :=
  inducedOpNorm₂ normR' normC' (stateProjMatrix n)

theorem sdOpNormT_def {n : ℕ} (normR' : (Fin n → ℝ) → ℝ)
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ) :
    sdOpNormT normR' normC' = inducedOpNorm₂ normR' normC' (stateProjMatrix n) := rfl

/-- Positivity `0 < ‖T‖_{R',C'}` for `[NeZero n]`. -/
theorem sdOpNormT_pos {n : ℕ} [NeZero n] {normR' : (Fin n → ℝ) → ℝ} (hnormR' : IsVectorNorm normR')
    {normC' : (Fin n ⊕ Fin n → ℝ) → ℝ} (hnormC' : IsVectorNorm normC') :
    0 < sdOpNormT normR' normC' := by
  let e₁ : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  have he₁_pos : 0 < normC' e₁ := hnormC'.pos_of_ne_zero fun h0 ↦ by
    have hval := congrFun h0 (Sum.inl 0); simp [e₁] at hval
  have hTe₁ : (stateProjMatrix n).mulVec e₁ = fun _ : Fin n ↦ 1 := by
    ext i
    simp [stateProjMatrix_def, Matrix.mulVec, dotProduct, e₁, Fintype.sum_sum_type,
      Matrix.one_apply]
  have h1_pos : 0 < normR' (fun _ : Fin n ↦ 1) := hnormR'.pos_of_ne_zero fun h0 ↦ by
    have hval := congrFun h0 0; norm_num at hval
  have hle := inducedOpNorm₂_mulVec_le hnormR' hnormC' (stateProjMatrix n) e₁
  rw [hTe₁] at hle
  rw [sdOpNormT_def]
  by_contra! hle0
  have hop0 : inducedOpNorm₂ normR' normC' (stateProjMatrix n) = 0 :=
    le_antisymm hle0 (inducedOpNorm₂_nonneg hnormR' hnormC' _)
  rw [hop0, zero_mul] at hle
  linarith

/-- Constant `c₁ = 2 uᵀ T v L² / (μ n²)` from `(39)` (`\label{c1}`). -/
noncomputable def sdConst1 {n : ℕ} (μ L : ℝ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  2 * (∑ i : Fin n, u i * v (Sum.inl i)) * L ^ 2 / (μ * (n : ℝ) ^ 2)

theorem sdConst1_def {n : ℕ} (μ L : ℝ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) :
    sdConst1 μ L u v = 2 * (∑ i : Fin n, u i * v (Sum.inl i)) * L ^ 2 / (μ * (n : ℝ) ^ 2) := rfl

/-- Constant `c₂ = 2 ‖uᵀ T‖₂² / (uᵀ T v μ n)` from `(39)` (`\label{c1}`). -/
noncomputable def sdConst2 {n : ℕ} (μ : ℝ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  2 * (∑ i : Fin n, (u i) ^ 2) / ((∑ i : Fin n, u i * v (Sum.inl i)) * μ * (n : ℝ))

theorem sdConst2_def {n : ℕ} (μ : ℝ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) :
    sdConst2 μ u v =
      2 * (∑ i : Fin n, (u i) ^ 2) / ((∑ i : Fin n, u i * v (Sum.inl i)) * μ * (n : ℝ)) := rfl

/-- Constant `c₃ = 2 p (uᵀ T v)² / n³` as printed in `(39)` (`\label{c1}`). -/
noncomputable def sdConst3 (n p : ℕ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  2 * (p : ℝ) * (∑ i : Fin n, u i * v (Sum.inl i)) ^ 2 / (n : ℝ) ^ 3

theorem sdConst3_def (n p : ℕ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) :
    sdConst3 n p u v = 2 * (p : ℝ) * (∑ i : Fin n, u i * v (Sum.inl i)) ^ 2 / (n : ℝ) ^ 3 := rfl

/-- Repaired constant `c₃` including `4 p (uᵀ T v) / n²` from the covariance cross-term
`2 𝔼[⟨-(η/n) uᵀ ξ_k + (η'/n) 1_nᵀ ξ_k, -(η'/n) 1_nᵀ ξ_k⟩]` in Appendix A
(`\label{ap1}`, `private_pushpull_new.tex:751–758`). -/
noncomputable def sdConst3Rep (n p : ℕ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  sdConst3 n p u v + 4 * (p : ℝ) * (∑ i : Fin n, u i * v (Sum.inl i)) / (n : ℝ) ^ 2

theorem sdConst3Rep_def (n p : ℕ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) :
    sdConst3Rep n p u v =
      sdConst3 n p u v + 4 * (p : ℝ) * (∑ i : Fin n, u i * v (Sum.inl i)) / (n : ℝ) ^ 2 := rfl

/-- Constant `c₄ = 8 σ_R² L² δ_{R,2} ‖T v‖_{R'}² / (1 - σ_R²)` from `(41)` (`\label{c2}`). -/
noncomputable def sdConst4 {n : ℕ} (L σ_R δ_R2 : ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  8 * σ_R ^ 2 * L ^ 2 * δ_R2 * (normR' (fun i ↦ v (Sum.inl i))) ^ 2 / (1 - σ_R ^ 2)

theorem sdConst4_def {n : ℕ} (L σ_R δ_R2 : ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (v : Fin n ⊕ Fin n → ℝ) :
    sdConst4 L σ_R δ_R2 normR' v =
      8 * σ_R ^ 2 * L ^ 2 * δ_R2 * (normR' (fun i ↦ v (Sum.inl i))) ^ 2 / (1 - σ_R ^ 2) := rfl

/-- Constant `c₅ = 8 σ_R² L² δ_{R,2} ‖T v‖_{R'}² / ((1 - σ_R²) n)` from `(41)` (`\label{c2}`). -/
noncomputable def sdConst5 {n : ℕ} (L σ_R δ_R2 : ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  8 * σ_R ^ 2 * L ^ 2 * δ_R2 * (normR' (fun i ↦ v (Sum.inl i))) ^ 2 / ((1 - σ_R ^ 2) * (n : ℝ))

theorem sdConst5_def {n : ℕ} (L σ_R δ_R2 : ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (v : Fin n ⊕ Fin n → ℝ) :
    sdConst5 L σ_R δ_R2 normR' v =
      8 * σ_R ^ 2 * L ^ 2 * δ_R2 * (normR' (fun i ↦ v (Sum.inl i))) ^ 2 /
        ((1 - σ_R ^ 2) * (n : ℝ)) := rfl

/-- Constant `c₆ = 4 σ_R² δ_{R,C} ‖T‖_{R',C'}² / (1 - σ_R²)` from `(41)` (`\label{c2}`). -/
noncomputable def sdConst6 {n : ℕ} (σ_R δ_RC : ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ) : ℝ :=
  4 * σ_R ^ 2 * δ_RC * (sdOpNormT normR' normC') ^ 2 / (1 - σ_R ^ 2)

theorem sdConst6_def {n : ℕ} (σ_R δ_RC : ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ) :
    sdConst6 σ_R δ_RC normR' normC' =
      4 * σ_R ^ 2 * δ_RC * (sdOpNormT normR' normC') ^ 2 / (1 - σ_R ^ 2) := rfl

/-- Constant `c₇ = 8 p σ_R² δ_{R,2} ‖T v‖_{R'}² / ((1 - σ_R²) n)` from `(41)` (`\label{c2}`). -/
noncomputable def sdConst7 (n p : ℕ) (σ_R δ_R2 : ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  8 * (p : ℝ) * σ_R ^ 2 * δ_R2 * (normR' (fun i ↦ v (Sum.inl i))) ^ 2 /
    ((1 - σ_R ^ 2) * (n : ℝ))

theorem sdConst7_def (n p : ℕ) (σ_R δ_R2 : ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (v : Fin n ⊕ Fin n → ℝ) :
    sdConst7 n p σ_R δ_R2 normR' v =
      8 * (p : ℝ) * σ_R ^ 2 * δ_R2 * (normR' (fun i ↦ v (Sum.inl i))) ^ 2 /
        ((1 - σ_R ^ 2) * (n : ℝ)) := rfl

/-- Constant `c₈ = 12 δ_{C,2}² L⁴ ‖I_{2n} - v 1_{2n}ᵀ / n‖₂² ‖R T‖₂² ‖v‖₂² / (1 - σ_C²)`
from `(42)` (`\label{c3}`). -/
noncomputable def sdConst8 {n : ℕ} (L σ_C δ_C2 : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  let Q_C := (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
    (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)
  let RT := R * stateProjMatrix n
  12 * δ_C2 ^ 2 * L ^ 4 * (inducedOpNorm l2VecNorm Q_C) ^ 2 *
    (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 * (l2VecNorm v) ^ 2 / (1 - σ_C ^ 2)

theorem sdConst8_def {n : ℕ} (L σ_C δ_C2 : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n ⊕ Fin n → ℝ) :
    sdConst8 L σ_C δ_C2 R v =
      12 * δ_C2 ^ 2 * L ^ 4 *
        (inducedOpNorm l2VecNorm ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
          (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1))) ^ 2 *
        (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix n)) ^ 2 *
        (l2VecNorm v) ^ 2 / (1 - σ_C ^ 2) := rfl

/-- Constant `c₉` from `(42)` (`\label{c3}`). -/
noncomputable def sdConst9 {n : ℕ} (L σ_C δ_C2 : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  let Q_C := (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
    (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)
  let RT := R * stateProjMatrix n
  2 * δ_C2 ^ 2 * (inducedOpNorm l2VecNorm Q_C) ^ 2 / (1 - σ_C ^ 2) *
    (3 * L ^ 2 * (inducedOpNorm l2VecNorm (R - 1)) ^ 2 +
      6 * L ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 * (l2VecNorm v) ^ 2 / (n : ℝ))

theorem sdConst9_def {n : ℕ} (L σ_C δ_C2 : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n ⊕ Fin n → ℝ) :
    sdConst9 L σ_C δ_C2 R v =
      2 * δ_C2 ^ 2 *
        (inducedOpNorm l2VecNorm ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
          (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1))) ^ 2 / (1 - σ_C ^ 2) *
        (3 * L ^ 2 * (inducedOpNorm l2VecNorm (R - 1)) ^ 2 +
          6 * L ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix n)) ^ 2 *
            (l2VecNorm v) ^ 2 / (n : ℝ)) := rfl

/-- Constant `c₁₀ = 6 δ_{C,2}² L² ‖I_{2n} - v 1_{2n}ᵀ / n‖₂² ‖R T‖₂² / (1 - σ_C²)`
from `(42)` (`\label{c3}`). -/
noncomputable def sdConst10 {n : ℕ} (L σ_C δ_C2 : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  let Q_C := (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
    (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)
  let RT := R * stateProjMatrix n
  6 * δ_C2 ^ 2 * L ^ 2 * (inducedOpNorm l2VecNorm Q_C) ^ 2 *
    (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 / (1 - σ_C ^ 2)

theorem sdConst10_def {n : ℕ} (L σ_C δ_C2 : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n ⊕ Fin n → ℝ) :
    sdConst10 L σ_C δ_C2 R v =
      6 * δ_C2 ^ 2 * L ^ 2 *
        (inducedOpNorm l2VecNorm ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
          (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1))) ^ 2 *
        (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix n)) ^ 2 / (1 - σ_C ^ 2) := rfl

/-- Constant `c₁₁` as printed in `(42)` (`\label{c3}`) (omitting the `4 p n θ̄²`
noise-difference term). -/
noncomputable def sdConst11Paper (n p : ℕ) (σ_C δ_C2 : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  let Q_C := (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
    (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)
  let RT := R * stateProjMatrix n
  12 * δ_C2 ^ 2 * (p : ℝ) * (inducedOpNorm l2VecNorm Q_C) ^ 2 *
    (inducedOpNorm₂ l2VecNorm l2VecNorm RT) ^ 2 * (l2VecNorm v) ^ 2 / ((1 - σ_C ^ 2) * (n : ℝ))

theorem sdConst11Paper_def (n p : ℕ) (σ_C δ_C2 : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n ⊕ Fin n → ℝ) :
    sdConst11Paper n p σ_C δ_C2 R v =
      12 * δ_C2 ^ 2 * (p : ℝ) *
        (inducedOpNorm l2VecNorm ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
          (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1))) ^ 2 *
        (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix n)) ^ 2 *
        (l2VecNorm v) ^ 2 / ((1 - σ_C ^ 2) * (n : ℝ)) := rfl

/-- Repaired constant `c₁₁` including `8 δ_{C,2}² p n ‖I_{2n} - v 1_{2n}ᵀ / n‖₂² / (1 - σ_C²)`
from `𝔼[‖ξ_{k+1} - ξ_k‖₂²] ≤ 4 p n θ̄²` in Appendix A (`(42)`, `\label{c3}`). -/
noncomputable def sdConst11 (n p : ℕ) (σ_C δ_C2 : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  let Q_C := (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
    (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)
  sdConst11Paper n p σ_C δ_C2 R v +
    8 * δ_C2 ^ 2 * (p : ℝ) * (n : ℝ) * (inducedOpNorm l2VecNorm Q_C) ^ 2 / (1 - σ_C ^ 2)

theorem sdConst11_def (n p : ℕ) (σ_C δ_C2 : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n ⊕ Fin n → ℝ) :
    sdConst11 n p σ_C δ_C2 R v =
      sdConst11Paper n p σ_C δ_C2 R v +
        8 * δ_C2 ^ 2 * (p : ℝ) * (n : ℝ) *
          (inducedOpNorm l2VecNorm ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
            (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1))) ^ 2 / (1 - σ_C ^ 2) := rfl

/-- Transition matrix `A ∈ ℝ^{3×3}` from Lemma 9 (`\label{mainl}`). -/
noncomputable def sdTransitionMatrix {n : ℕ} (μ L η σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let η' := effStepSize η u v
  let c₁ := sdConst1 μ L u v
  let c₂ := sdConst2 μ u v
  let c₄ := sdConst4 L σ_R δ_R2 normR' v
  let c₅ := sdConst5 L σ_R δ_R2 normR' v
  let c₆ := sdConst6 σ_R δ_RC normR' normC'
  let c₈ := sdConst8 L σ_C δ_C2 R v
  let c₉ := sdConst9 L σ_C δ_C2 R v
  let c₁₀ := sdConst10 L σ_C δ_C2 R v
  !![1 - η' * μ, c₁ * η, c₂ * η;
     c₄ * η ^ 2, (1 + σ_R ^ 2) / 2 + c₅ * η ^ 2, c₆ * η ^ 2;
     c₈ * η ^ 2, c₉, (1 + σ_C ^ 2) / 2 + c₁₀ * η ^ 2]

theorem sdTransitionMatrix_def {n : ℕ} (μ L η σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) :
    sdTransitionMatrix μ L η σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v =
      !![1 - effStepSize η u v * μ, sdConst1 μ L u v * η, sdConst2 μ u v * η;
         sdConst4 L σ_R δ_R2 normR' v * η ^ 2,
           (1 + σ_R ^ 2) / 2 + sdConst5 L σ_R δ_R2 normR' v * η ^ 2,
           sdConst6 σ_R δ_RC normR' normC' * η ^ 2;
         sdConst8 L σ_C δ_C2 R v * η ^ 2, sdConst9 L σ_C δ_C2 R v,
           (1 + σ_C ^ 2) / 2 + sdConst10 L σ_C δ_C2 R v * η ^ 2] := rfl

/-- Noise vector `b = [c₃ η², c₇ η², c₁₁]ᵀ θ̄²` from Lemma 9 (`\label{mainl}`). -/
noncomputable def sdNoiseVec (n p : ℕ) (η σ_R σ_C δ_R2 δ_C2 : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) (θ : Fin n → ℝ) [NeZero n] :
    Fin 3 → ℝ :=
  let θbar := Finset.univ.sup' Finset.univ_nonempty θ
  let c₃ := sdConst3Rep n p u v
  let c₇ := sdConst7 n p σ_R δ_R2 normR' v
  let c₁₁ := sdConst11 n p σ_C δ_C2 R v
  ![c₃ * η ^ 2 * θbar ^ 2, c₇ * η ^ 2 * θbar ^ 2, c₁₁ * θbar ^ 2]

theorem sdNoiseVec_def (n p : ℕ) (η σ_R σ_C δ_R2 δ_C2 : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (normR' : (Fin n → ℝ) → ℝ)
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ) (θ : Fin n → ℝ) [NeZero n] :
    sdNoiseVec n p η σ_R σ_C δ_R2 δ_C2 R normR' u v θ =
      let θbar := Finset.univ.sup' Finset.univ_nonempty θ
      ![sdConst3Rep n p u v * η ^ 2 * θbar ^ 2,
        sdConst7 n p σ_R δ_R2 normR' v * η ^ 2 * θbar ^ 2,
        sdConst11 n p σ_C δ_C2 R v * θbar ^ 2] := rfl

/-- The 3-component Lyapunov error vector
`[‖x̄_k - x*‖₂², ‖x_k - 1_n x̄_k‖_{R'}², ‖ỹ_k - v ȳ_k‖_{C'}²]ᵀ` at step `k`. -/
noncomputable def sdLyapVec {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (normR' : (Fin n → ℝ) → ℝ) (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ)
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ)
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) : Fin 3 → ℝ :=
  let xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).1
  let ytk := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ k
  ![‖weightedAvgX u xk - optimalPoint hCost‖ ^ 2,
    (inducedMatNorm normR' (fun i ↦ xk i - weightedAvgX u xk)) ^ 2,
    (inducedMatNorm normC' (fun a ↦ ytk a - v a • avgGradTrack ytk)) ^ 2]

theorem sdLyapVec_def {n p : ℕ} [NeZero n] {μ L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hCost : IsStrongConvexSmoothCost μ L f g)
    (R Ctilde : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) (η : ℝ)
    (x₀ y₀α y₀β : Fin n → EuclideanSpace ℝ (Fin p))
    (normR' : (Fin n → ℝ) → ℝ) (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ)
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ)
    (ξ : ℕ → Fin n → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    sdLyapVec hCost R Ctilde α β η x₀ y₀α y₀β normR' normC' u v ξ k =
      let xk := (sdPushPullTraj R Ctilde α β g η x₀ y₀α y₀β ξ k).1
      let ytk := gradDiffTraj R Ctilde α β g η x₀ y₀α y₀β ξ k
      ![‖weightedAvgX u xk - optimalPoint hCost‖ ^ 2,
        (inducedMatNorm normR' (fun i ↦ xk i - weightedAvgX u xk)) ^ 2,
        (inducedMatNorm normC' (fun a ↦ ytk a - v a • avgGradTrack ytk)) ^ 2] := rfl

end Lemma9

end Papers.arxiv_2107_04370
