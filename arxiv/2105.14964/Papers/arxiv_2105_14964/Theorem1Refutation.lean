module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viswanathan Ramachandran, Astrid Barreiro,
   Gabriele Liga, Alex Alvarado, "A Capacity Region Outer Bound for the Two-User Perturbative
   Nonlinear Fiber Optical Channel", arXiv:2105.14964 (v3), https://arxiv.org/abs/2105.14964.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14964.CodingModel
public import Papers.arxiv_2105_14964.OuterBoundRegion

import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
import PaperLib.InformationTheory.Coding.CoveringRate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.Variance

/-!
# Operational Refutation of the Claimed Capacity Region Outer Bound

This module constructs an end-to-end operational counterexample under standard Lean axioms showing
that the claimed capacity region outer bound (Theorem 1, Equations (7)–(9) in
`Capacity_Bounds_WDM.tex:171-179`) does not hold in general for the memoryless approximated
two-user WDM interference channel (Equations (5)–(6)).

Under the per-codeword average power constraints $\frac{1}{n} \sum_{k=1}^n |X_k|^2 \le P_1$ and
$\frac{1}{n} \sum_{k=1}^n |W_k|^2 \le P_2$, both users burst into a $1/M$ fraction of slots
($m = \lfloor n / M \rfloor$ active slots with constant envelopes $|X_k|^2 = M P_1$,
$|W_k|^2 = M P_2$, and zero elsewhere). Deterministic cross-phase modulation gains
$\alpha_1 = 1 + g_{(x)} M P_2$ and $\alpha_2 = 1 + g_{(w)} M P_1$ scale linearly in $M$, so
phase-precompensated constant-amplitude BPSK plus hard-decision decoding reduces each active
subchannel to a binary symmetric channel with crossover probability $\le 1/64$, achieving rate
$1 / (4 M) = \Theta(1 / \sigma)$ for $M = \lceil \sigma \rceil$ while $U_1, U_2, U_{\mathrm{sum}}$
decay as $O(1 / \sigma^2)$.

## Main declarations

* `Papers.arxiv_2105_14964.exists_standing_hypotheses_witness`: non-vacuity witness for all
  standing hypotheses with $(0, 0)$ in `capacityRegion` and `nonnegOuterBoundRegion`.
* `Papers.arxiv_2105_14964.isAchievableRatePair_bursting_bpsk`: operational achievability of
  $(1 / (4 M), 1 / (4 M))$ via synchronized $1/M$-duty-cycle constant-amplitude BPSK coding.
* `Papers.arxiv_2105_14964.thm_OBwdm_false_imaginary_xpm`,
  `Papers.arxiv_2105_14964.thm_OBwdm_false_pos_real_gain`: concrete refutations at $\sigma = 100$.
* `Papers.arxiv_2105_14964.thm_OBwdm_false`: parametric refutation for arbitrary nonzero
  $g_{(x)}, g_{(w)}$ and $P_1, P_2 > 0$ at all sufficiently large $\sigma \ge \sigma_0$.
* `Papers.arxiv_2105_14964.not_forall_capacityRegion_subset_outerBoundRegion`: negated universal
  statement of Theorem 1 under all standing parameter hypotheses.

## Source correspondence & errata

* Refutes Section III, Theorem 1 (`\label{thm:OBwdm}`, `Capacity_Bounds_WDM.tex:171-179`), whose
  Appendix A proof assumes Gaussian-like fourth-moment scaling $\mathbb{E}[|W|^4] = 2 P_2^2$ rather
  than optimizing over arbitrary power-constrained input distributions.
-/

public section

namespace Papers.arxiv_2105_14964

open MeasureTheory ProbabilityTheory Filter Topology InformationTheory
open scoped Real ENNReal

noncomputable section

/-! ### Standing-Hypothesis Non-Vacuity Witness -/

/-- Non-vacuity witness showing that the standing parameter hypotheses $g_{(x)} \ne 0$,
$g_{(w)} \ne 0$, $P_1 > 0$, $P_2 > 0$, $\sigma > 0$ are jointly satisfiable, with $(0, 0)$ in
both `capacityRegion` and `nonnegOuterBoundRegion`. -/
theorem exists_standing_hypotheses_witness :
    ∃ (g_x g_w : ℂ) (P₁ P₂ σ : ℝ),
      g_x ≠ 0 ∧ g_w ≠ 0 ∧ 0 < P₁ ∧ 0 < P₂ ∧ 0 < σ ∧
      (0, 0) ∈ capacityRegion g_x g_w P₁ P₂ σ ∧
      (0, 0) ∈ nonnegOuterBoundRegion g_x g_w P₁ P₂ σ := by
  refine ⟨Complex.I, Complex.I, 1, 1, 100, Complex.I_ne_zero, Complex.I_ne_zero,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact zero_mem_capacityRegion (g_x := Complex.I) (g_w := Complex.I) (σ := 100)
      (by norm_num) (by norm_num)
  · exact zero_mem_nonnegOuterBoundRegion (g_x := Complex.I) (g_w := Complex.I) (σ := 100)
      (by norm_num) (by norm_num)

/-! ### Gaussian Tail Probability, Entropy Bound, and BPSK-to-BSC Reduction -/

private def gaussTailProb (σ A : ℝ) : ℝ :=
  ((gaussianReal 0 (Real.toNNReal (σ ^ 2))) (Set.Ici A)).toReal

private theorem gaussTailProb_nonneg (σ A : ℝ) : 0 ≤ gaussTailProb σ A := ENNReal.toReal_nonneg

private theorem gaussTailProb_le_one (σ A : ℝ) : gaussTailProb σ A ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private theorem gaussianReal_Ioi_eq_Ici {σ : ℝ} (hσ : 0 < σ) (A : ℝ) :
    (gaussianReal 0 (Real.toNNReal (σ ^ 2))) (Set.Ioi A) =
      (gaussianReal 0 (Real.toNNReal (σ ^ 2))) (Set.Ici A) := by
  have hv : Real.toNNReal (σ ^ 2) ≠ 0 := fun h ↦ by
    have : σ ^ 2 ≤ 0 := Real.toNNReal_eq_zero.mp h; nlinarith
  have hsingle : (gaussianReal 0 (Real.toNNReal (σ ^ 2))) {A} = 0 :=
    gaussianReal_absolutelyContinuous 0 hv Real.volume_singleton
  rw [show Set.Ici A = Set.Ioi A ∪ {A} by
      ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff,
        le_iff_lt_or_eq]; tauto,
    measure_union (by rw [Set.disjoint_singleton_right]; simp) (measurableSet_singleton A),
    hsingle, add_zero]

private theorem gaussianReal_Iio_neg_eq_Ici {σ : ℝ} (hσ : 0 < σ) (A : ℝ) :
    (gaussianReal 0 (Real.toNNReal (σ ^ 2))) (Set.Iio (-A)) =
      (gaussianReal 0 (Real.toNNReal (σ ^ 2))) (Set.Ici A) := by
  have hneg : (gaussianReal 0 (Real.toNNReal (σ ^ 2))).map (fun x : ℝ ↦ -x) =
      gaussianReal 0 (Real.toNNReal (σ ^ 2)) := by
    simpa using gaussianReal_map_neg (μ := 0) (v := Real.toNNReal (σ ^ 2))
  calc
    (gaussianReal 0 (Real.toNNReal (σ ^ 2))) (Set.Iio (-A))
        = ((gaussianReal 0 (Real.toNNReal (σ ^ 2))).map (fun x : ℝ ↦ -x)) (Set.Iio (-A)) := by
            rw [hneg]
    _ = (gaussianReal 0 (Real.toNNReal (σ ^ 2))) (Set.Ioi A) := by
            rw [Measure.map_apply measurable_neg measurableSet_Iio]; congr 1; ext x; simp
    _ = (gaussianReal 0 (Real.toNNReal (σ ^ 2))) (Set.Ici A) := gaussianReal_Ioi_eq_Ici hσ A

private theorem gaussTailProb_le_sq_div_sq {σ A : ℝ} (hA : 0 < A) :
    gaussTailProb σ A ≤ σ ^ 2 / A ^ 2 := by
  set μ : Measure ℝ := gaussianReal 0 (Real.toNNReal (σ ^ 2))
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) μ := (memLp_id_gaussianReal 2).integrable_sq
  have hsq_int : ∫ x : ℝ, x ^ 2 ∂μ = σ ^ 2 := by
    have hvar : variance id μ = σ ^ 2 := by
      rw [variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg σ)]
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    have hmean : ∫ x : ℝ, x ∂μ = 0 := integral_id_gaussianReal
    simpa [hmean] using hvar
  have hmarkov : A ^ 2 * μ.real {x : ℝ | A ^ 2 ≤ x ^ 2} ≤ σ ^ 2 := by
    have h := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun x : ℝ ↦ sq_nonneg x) hint (A ^ 2)
    rwa [hsq_int] at h
  have hsub : Set.Ici A ⊆ {x : ℝ | A ^ 2 ≤ x ^ 2} := fun x hx ↦ by
    change A ^ 2 ≤ x ^ 2; have : A ≤ x := hx; nlinarith
  have hA2 : 0 < A ^ 2 := sq_pos_of_pos hA
  rw [le_div_iff₀ hA2]
  have hmul : A ^ 2 * gaussTailProb σ A ≤ A ^ 2 * μ.real {x : ℝ | A ^ 2 ≤ x ^ 2} :=
    mul_le_mul_of_nonneg_left (measureReal_mono hsub) hA2.le
  linarith

private theorem gaussTailProb_le_one_div_64 {σ A : ℝ} (hσ : 0 < σ) (h8 : 8 * σ ≤ A) :
    gaussTailProb σ A ≤ 1 / 64 := by
  have hA : 0 < A := by linarith
  exact (gaussTailProb_le_sq_div_sq hA).trans
    (by rw [div_le_div_iff₀ (sq_pos_of_pos hA) (by norm_num : (0 : ℝ) < 64)]; nlinarith)

private theorem half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have hlog := Real.log_lt_log (Real.exp_pos 1)
    (lt_trans Real.exp_one_lt_d9 (by norm_num : _ < (2 : ℝ) ^ 2))
  rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog; linarith

private theorem qaryEntropyBase_two_lt_half {ε : ℝ} (hε0 : 0 ≤ ε) (hε64 : ε ≤ 1 / 64) :
    Real.qaryEntropyBase 2 ε < 1 / 2 := by
  have hmono : Real.qaryEntropyBase 2 ε ≤ Real.qaryEntropyBase 2 (1 / 64) :=
    (Real.qaryEntropyBase_strictMonoOn (by norm_num)).monotoneOn
      ⟨hε0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hε64
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog64 : Real.logb 2 (1 / 64 : ℝ) = -6 := by
    rw [Real.logb, show (1 / 64 : ℝ) = ((2 : ℝ) ^ 6)⁻¹ by norm_num, Real.log_inv, Real.log_pow,
      Nat.cast_ofNat]
    field_simp [hlog2.ne']
  have hlog63 : -((63 / 64 : ℝ) * Real.logb 2 (63 / 64)) < 1 / 32 := by
    have hinv : -Real.logb 2 (63 / 64 : ℝ) = Real.log (64 / 63 : ℝ) / Real.log 2 := by
      rw [Real.logb, show (64 / 63 : ℝ) = (63 / 64 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_div]
    have hlog_le : Real.log (64 / 63 : ℝ) ≤ 1 / 63 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 64 / 63)]
    have hdiv1 : (63 / 64 : ℝ) * (Real.log (64 / 63 : ℝ) / Real.log 2) ≤
        (1 / 64 : ℝ) / Real.log 2 := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hlog2.le
    have hdiv2 : (1 / 64 : ℝ) / Real.log 2 < (1 / 64 : ℝ) / (1 / 2 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) half_lt_log_two
    rw [show -((63 / 64 : ℝ) * Real.logb 2 (63 / 64)) =
        (63 / 64 : ℝ) * (Real.log (64 / 63 : ℝ) / Real.log 2) by rw [← hinv]; ring]
    linarith
  have h64 : Real.qaryEntropyBase 2 (1 / 64) < 1 / 2 := by
    rw [Real.qaryEntropyBase_eq_logb]
    simp only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, Real.logb_one, mul_zero,
      zero_sub, show 1 - (1 / 64 : ℝ) = 63 / 64 by norm_num, hlog64]
    linarith
  exact lt_of_le_of_lt hmono h64

private def bpskSym (α : ℂ) (P : ℝ) (b : Bool) : ℂ :=
  if b then (star α / (‖α‖ : ℂ)) * (Real.sqrt P : ℂ)
  else -((star α / (‖α‖ : ℂ)) * (Real.sqrt P : ℂ))

private def hardDec (y : ℂ) : Bool := decide (0 ≤ y.re)

private theorem norm_sq_bpskSym {α : ℂ} {P : ℝ} (hα : α ≠ 0) (hP : 0 ≤ P) (b : Bool) :
    ‖bpskSym α P b‖ ^ 2 = P := by
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  rw [show ‖bpskSym α P b‖ = Real.sqrt P by
    unfold bpskSym; cases b <;>
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg P),
        div_self hα_pos.ne'], Real.sq_sqrt hP]

private theorem mul_bpskSym_re {α : ℂ} {P : ℝ} (hα : α ≠ 0) (b : Bool) :
    (α * bpskSym α P b).re = if b then ‖α‖ * Real.sqrt P else -(‖α‖ * Real.sqrt P) := by
  have hα_ne : (‖α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα)
  have hmul_conj : α * (star α / (‖α‖ : ℂ)) = (‖α‖ : ℂ) := by
    rw [mul_div_assoc', Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hα_ne]
  unfold bpskSym
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, ← mul_assoc, hmul_conj]
    rw [← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]
  · simp only [↓reduceIte, ← mul_assoc, hmul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem measurable_hardDec : Measurable hardDec := by
  rw [show hardDec = fun y : ℂ ↦ if 0 ≤ y.re then true else false by
    ext y; unfold hardDec; by_cases hy : 0 ≤ y.re <;> simp [hy]]
  exact Measurable.ite (measurableSet_le measurable_const Complex.continuous_re.measurable)
    measurable_const measurable_const

private theorem map_hardDec_complexGaussianNoise {σ : ℝ} (hσ : 0 < σ) {α : ℂ} (hα : α ≠ 0)
    (P : ℝ) (b : Bool) :
    (complexGaussianNoise σ).map (fun n ↦ hardDec (α * bpskSym α P b + n)) =
      (binarySymmetricChannel (gaussTailProb σ (‖α‖ * Real.sqrt P))
        (gaussTailProb_nonneg σ _) (gaussTailProb_le_one σ _) b).toMeasure := by
  set A : ℝ := ‖α‖ * Real.sqrt P
  have hf_meas : Measurable (fun n : ℂ ↦ hardDec (α * bpskSym α P b + n)) :=
    measurable_hardDec.comp (measurable_const.add measurable_id)
  have hε : ENNReal.ofReal (gaussTailProb σ A) =
      (gaussianReal 0 (Real.toNNReal (σ ^ 2))) (Set.Ici A) :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have h1mε : ENNReal.ofReal (1 - gaussTailProb σ A) =
      1 - (gaussianReal 0 (Real.toNNReal (σ ^ 2))) (Set.Ici A) := by
    rw [ENNReal.ofReal_sub 1 (gaussTailProb_nonneg σ A), ENNReal.ofReal_one, hε]
  have hre : ∀ S : Set ℝ, MeasurableSet S →
      (complexGaussianNoise σ) (Complex.re ⁻¹' S) =
        (gaussianReal 0 (Real.toNNReal (σ ^ 2))) S := fun S hS ↦ by
    rw [← Measure.map_apply Complex.continuous_re.measurable hS, map_re_complexGaussianNoise]
  have hre_iff : ∀ (c : Bool) (n : ℂ),
      0 ≤ (α * bpskSym α P c + n).re ↔ if c then -A ≤ n.re else A ≤ n.re := fun c n ↦ by
    rw [Complex.add_re, mul_bpskSym_re hα c]
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> intro h <;> linarith
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply hf_meas (measurableSet_singleton y),
    PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y), binarySymmetricChannel_apply]
  cases b <;> cases y
  · rw [show (fun n : ℂ ↦ hardDec (α * bpskSym α P false + n)) ⁻¹' {false} =
        Complex.re ⁻¹' Set.Iio A by
        ext n; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iio, hardDec,
          decide_eq_false_iff_not, hre_iff, Bool.false_eq_true, ↓reduceIte, not_le],
      hre _ measurableSet_Iio, show Set.Iio A = (Set.Ici A)ᶜ by ext x; simp,
      prob_compl_eq_one_sub measurableSet_Ici]
    simpa only [↓reduceIte] using h1mε.symm
  · rw [show (fun n : ℂ ↦ hardDec (α * bpskSym α P false + n)) ⁻¹' {true} =
        Complex.re ⁻¹' Set.Ici A by
        ext n; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ici, hardDec,
          decide_eq_true_eq, hre_iff, Bool.false_eq_true, ↓reduceIte],
      hre _ measurableSet_Ici]
    simpa only [Bool.true_eq_false, ↓reduceIte] using hε.symm
  · rw [show (fun n : ℂ ↦ hardDec (α * bpskSym α P true + n)) ⁻¹' {false} =
        Complex.re ⁻¹' Set.Iio (-A) by
        ext n; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iio, hardDec,
          decide_eq_false_iff_not, hre_iff, ↓reduceIte, not_le],
      hre _ measurableSet_Iio, gaussianReal_Iio_neg_eq_Ici hσ A]
    simpa only [Bool.false_eq_true, ↓reduceIte] using hε.symm
  · rw [show (fun n : ℂ ↦ hardDec (α * bpskSym α P true + n)) ⁻¹' {true} =
        Complex.re ⁻¹' Set.Ici (-A) by
        ext n; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ici, hardDec,
          decide_eq_true_eq, hre_iff, ↓reduceIte],
      hre _ measurableSet_Ici, show Set.Ici (-A) = (Set.Iio (-A))ᶜ by ext x; simp,
      prob_compl_eq_one_sub measurableSet_Iio, gaussianReal_Iio_neg_eq_Ici hσ A]
    simpa only [↓reduceIte] using h1mε.symm

private theorem measure_pi_toMeasure_pmf {m : ℕ} (p : Fin m → PMF Bool) :
    Measure.pi (fun k : Fin m ↦ (p k).toMeasure) = (PMF.pi p).toMeasure := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.pi_singleton, PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y),
    PMF.pi_apply]
  exact Finset.prod_congr rfl fun k _ ↦
    PMF.toMeasure_apply_singleton (p k) (y k) (measurableSet_singleton (y k))

private theorem map_pi_hardDec_eq_dmcExtend {σ : ℝ} (hσ : 0 < σ) {α : ℂ} (hα : α ≠ 0)
    (P : ℝ) (m : ℕ) (x : Fin m → Bool) :
    (Measure.pi fun _ : Fin m ↦ complexGaussianNoise σ).map
        (fun noise (k : Fin m) ↦ hardDec (α * bpskSym α P (x k) + noise k)) =
      (dmcExtend m (binarySymmetricChannel (gaussTailProb σ (‖α‖ * Real.sqrt P))
        (gaussTailProb_nonneg σ _) (gaussTailProb_le_one σ _)) x).toMeasure := by
  have hmeas : ∀ k : Fin m,
      AEMeasurable (fun n : ℂ ↦ hardDec (α * bpskSym α P (x k) + n))
        (complexGaussianNoise σ) := fun _ ↦
    (measurable_hardDec.comp (measurable_const.add measurable_id)).aemeasurable
  have hsf : ∀ k : Fin m, SigmaFinite ((complexGaussianNoise σ).map
      (fun n : ℂ ↦ hardDec (α * bpskSym α P (x k) + n))) := fun k ↦ by
    rw [map_hardDec_complexGaussianNoise hσ hα P (x k)]; infer_instance
  rw [Measure.pi_map_pi hmeas]
  simp_rw [map_hardDec_complexGaussianNoise hσ hα P]
  rw [measure_pi_toMeasure_pmf, dmcExtend_apply]

private theorem map_prefix_pi_complexGaussianNoise (σ : ℝ) {m n : ℕ} (hm : m ≤ n) :
    (Measure.pi fun _ : Fin n ↦ complexGaussianNoise σ).map
        (fun f (k : Fin m) ↦ f (Fin.castLE hm k)) =
      Measure.pi fun _ : Fin m ↦ complexGaussianNoise σ := by
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  have hres : Measurable (fun (f : Fin n → ℂ) (k : Fin m) ↦ f (Fin.castLE hm k)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (Fin.castLE hm k)
  rw [Measure.map_apply hres (MeasurableSet.univ_pi hs)]
  let t : Fin n → Set ℂ := fun j ↦ if hj : j.1 < m then s ⟨j.1, hj⟩ else Set.univ
  have hpre : (fun (f : Fin n → ℂ) (k : Fin m) ↦ f (Fin.castLE hm k)) ⁻¹' Set.univ.pi s =
      Set.univ.pi t := by
    ext f; simp only [Set.mem_preimage, Set.mem_univ_pi, t]
    exact ⟨fun hf j ↦ by split_ifs with hj; exacts [hf ⟨j.1, hj⟩, trivial],
      fun hf k ↦ by simpa [k.2] using hf (Fin.castLE hm k)⟩
  rw [hpre, Measure.pi_pi]
  simp_rw [show ∀ j : Fin n, complexGaussianNoise σ (t j) =
      if hj : j.1 < m then complexGaussianNoise σ (s ⟨j.1, hj⟩) else 1 from
    fun j ↦ by dsimp [t]; split_ifs <;> simp]
  rw [← Finset.prod_subset (Finset.filter_subset (fun j : Fin n ↦ j.1 < m) Finset.univ)
    (fun j _ hj ↦ by
      have hj' : ¬ j.1 < m := by simpa [Finset.mem_filter] using hj
      simp [hj'])]
  exact Finset.prod_bij (fun (j : Fin n) hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := m)) h))
    (fun k _ ↦ ⟨Fin.castLE hm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, by ext; rfl⟩)
    (fun j hj ↦ by have hj' : j.1 < m := (Finset.mem_filter.mp hj).2; simp [hj'])

private theorem toMeasure_real_errorSet_eq_codeWordError {m M : ℕ}
    (W : DiscreteChannel Bool Bool) (C : ChannelBlockCode Bool Bool m M) (msg : Fin M) :
    ((dmcExtend m W (C.encoder msg)).toMeasure).real {y : Fin m → Bool | C.decoder y ≠ msg} =
      codeWordError W C msg := by
  rw [Measure.real, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun y _ ↦ by
      by_cases hy : y ∈ {y : Fin m → Bool | C.decoder y ≠ msg}
      · rw [Set.indicator_of_mem hy]; exact (dmcExtend m W (C.encoder msg)).apply_ne_top y
      · rw [Set.indicator_of_notMem hy]; simp), codeWordError_def]
  exact Finset.sum_congr rfl fun y _ ↦ by by_cases hy : C.decoder y ≠ msg <;> simp [hy]

private theorem bpsk_subchannel_error {σ P : ℝ} (hσ : 0 < σ) {α : ℂ} (hα : α ≠ 0)
    {m n K : ℕ} (hm : m ≤ n) {μ : Measure ((Fin n → ℂ) × (Fin n → ℂ))}
    {proj : (Fin n → ℂ) × (Fin n → ℂ) → (Fin n → ℂ)}
    (hproj_meas : Measurable proj)
    (hproj_map : μ.map proj = Measure.pi fun _ : Fin n ↦ complexGaussianNoise σ)
    (C_bsc : ChannelBlockCode Bool Bool m K) (msg : Fin K) :
    μ.real {nw | C_bsc.decoder (fun k : Fin m ↦
        hardDec (α * bpskSym α P (C_bsc.encoder msg k) + proj nw (Fin.castLE hm k))) ≠ msg} =
      codeWordError (binarySymmetricChannel (gaussTailProb σ (‖α‖ * Real.sqrt P))
        (gaussTailProb_nonneg σ _) (gaussTailProb_le_one σ _)) C_bsc msg := by
  let f : (Fin n → ℂ) × (Fin n → ℂ) → (Fin m → Bool) :=
    fun nw k ↦ hardDec (α * bpskSym α P (C_bsc.encoder msg k) + proj nw (Fin.castLE hm k))
  have hm_pi : Measurable (fun (noise : Fin m → ℂ) (k : Fin m) ↦
      hardDec (α * bpskSym α P (C_bsc.encoder msg k) + noise k)) :=
    Measurable.of_eval fun k ↦
      measurable_hardDec.comp (measurable_const.add (measurable_pi_apply k))
  have hm_res : Measurable (fun (g : Fin n → ℂ) (k : Fin m) ↦ g (Fin.castLE hm k)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (Fin.castLE hm k)
  have hf_meas : Measurable f := hm_pi.comp (hm_res.comp hproj_meas)
  have hmap : μ.map f = (dmcExtend m (binarySymmetricChannel (gaussTailProb σ (‖α‖ * Real.sqrt P))
      (gaussTailProb_nonneg σ _) (gaussTailProb_le_one σ _)) (C_bsc.encoder msg)).toMeasure := by
    change μ.map ((fun (noise : Fin m → ℂ) (k : Fin m) ↦
      hardDec (α * bpskSym α P (C_bsc.encoder msg k) + noise k)) ∘
      ((fun (g : Fin n → ℂ) (k : Fin m) ↦ g (Fin.castLE hm k)) ∘ proj)) = _
    rw [← Measure.map_map hm_pi (hm_res.comp hproj_meas), ← Measure.map_map hm_res hproj_meas,
      hproj_map, map_prefix_pi_complexGaussianNoise σ hm,
      map_pi_hardDec_eq_dmcExtend hσ hα P m (C_bsc.encoder msg)]
  rw [← toMeasure_real_errorSet_eq_codeWordError _ C_bsc msg, ← hmap, Measure.real, Measure.real,
    Measure.map_apply hf_meas MeasurableSet.of_discrete]
  rfl

private theorem sum_ite_lt_fin {m n : ℕ} (hm : m ≤ n) (c : ℝ) :
    (∑ k : Fin n, if k.1 < m then c else 0) = (m : ℝ) * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter fun k : Fin n ↦ k.1 < m).card = m :=
    (Finset.card_bij (fun (k : Fin n) hk ↦ (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ _ k₂ _ h ↦ Fin.ext (congrArg (Fin.val (n := m)) h))
      (fun j _ ↦ ⟨Fin.castLE hm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
        by ext; rfl⟩)).trans (Fintype.card_fin m)
  exact_mod_cast hcard

/-! ### Synchronized Bursting Constant-Amplitude BPSK Achievability -/

/-- Operational achievability of $(1 / (4 M), 1 / (4 M))$ via synchronized $1 / M$-duty-cycle
constant-amplitude BPSK coding on the memoryless two-user WDM channel whenever the effective
burst-slot signal amplitudes satisfy $8 \sigma \le |1 + g_{(x)} M P_2| \sqrt{M P_1}$ and
$8 \sigma \le |1 + g_{(w)} M P_1| \sqrt{M P_2}$. -/
theorem isAchievableRatePair_bursting_bpsk {g_x g_w : ℂ} {P₁ P₂ σ : ℝ} {M : ℕ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hσ : 0 < σ) (hM : 1 ≤ M)
    (h1 : 8 * σ ≤ ‖(1 : ℂ) + g_x * (((M : ℝ) * P₂ : ℝ) : ℂ)‖ * Real.sqrt ((M : ℝ) * P₁))
    (h2 : 8 * σ ≤ ‖(1 : ℂ) + g_w * (((M : ℝ) * P₁ : ℝ) : ℂ)‖ * Real.sqrt ((M : ℝ) * P₂)) :
    IsAchievableRatePair g_x g_w P₁ P₂ σ (1 / (4 * (M : ℝ)), 1 / (4 * (M : ℝ))) := by
  set α₁ : ℂ := 1 + g_x * (((M : ℝ) * P₂ : ℝ) : ℂ)
  set α₂ : ℂ := 1 + g_w * (((M : ℝ) * P₁ : ℝ) : ℂ)
  have hα₁ : α₁ ≠ 0 := fun h0 ↦ by rw [show ‖α₁‖ = 0 by simp [h0], zero_mul] at h1; linarith
  have hα₂ : α₂ ≠ 0 := fun h0 ↦ by rw [show ‖α₂‖ = 0 by simp [h0], zero_mul] at h2; linarith
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMP₁ : 0 ≤ (M : ℝ) * P₁ := by positivity
  have hMP₂ : 0 ≤ (M : ℝ) * P₂ := by positivity
  set W₁ : DiscreteChannel Bool Bool := binarySymmetricChannel
    (gaussTailProb σ (‖α₁‖ * Real.sqrt ((M : ℝ) * P₁))) (gaussTailProb_nonneg _ _)
    (gaussTailProb_le_one _ _)
  set W₂ : DiscreteChannel Bool Bool := binarySymmetricChannel
    (gaussTailProb σ (‖α₂‖ * Real.sqrt ((M : ℝ) * P₂))) (gaussTailProb_nonneg _ _)
    (gaussTailProb_le_one _ _)
  obtain ⟨_, M₁', C₁, hM₁', herr₁⟩ := isAchievableMaxRate_of_lt_infoCapacity (W := W₁)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by
      rw [infoCapacity_binarySymmetricChannel]
      linarith [qaryEntropyBase_two_lt_half (gaussTailProb_nonneg σ _)
        (gaussTailProb_le_one_div_64 hσ h1)])
  obtain ⟨_, M₂', C₂, hM₂', herr₂⟩ := isAchievableMaxRate_of_lt_infoCapacity (W := W₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by
      rw [infoCapacity_binarySymmetricChannel]
      linarith [qaryEntropyBase_two_lt_half (gaussTailProb_nonneg σ _)
        (gaussTailProb_le_one_div_64 hσ h2)])
  let M₁ : ℕ → ℕ := fun n ↦ if M ≤ n then M₁' (n / M) else 2
  let M₂ : ℕ → ℕ := fun n ↦ if M ≤ n then M₂' (n / M) else 2
  let C : ∀ n, TwoUserBlockCode n (M₁ n) (M₂ n) := fun n ↦ by
    by_cases hMn : M ≤ n
    · have hm_le : n / M ≤ n := Nat.div_le_self n M
      have heq1 : M₁ n = M₁' (n / M) := ite_eq_left_iff.mpr fun h ↦ absurd hMn h
      have heq2 : M₂ n = M₂' (n / M) := ite_eq_left_iff.mpr fun h ↦ absurd hMn h
      exact
        { enc1 := fun m₁ k ↦ if hk : k.1 < n / M then
              bpskSym α₁ ((M : ℝ) * P₁) ((C₁ (n / M)).encoder (Fin.cast heq1 m₁) ⟨k.1, hk⟩) else 0
          enc2 := fun m₂ k ↦ if hk : k.1 < n / M then
              bpskSym α₂ ((M : ℝ) * P₂) ((C₂ (n / M)).encoder (Fin.cast heq2 m₂) ⟨k.1, hk⟩) else 0
          dec1 := fun y ↦ Fin.cast heq1.symm
              ((C₁ (n / M)).decoder fun k : Fin (n / M) ↦ hardDec (y (Fin.castLE hm_le k)))
          dec2 := fun z ↦ Fin.cast heq2.symm
              ((C₂ (n / M)).decoder fun k : Fin (n / M) ↦ hardDec (z (Fin.castLE hm_le k))) }
    · exact ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ ⟨0, by simp [M₁, hMn]⟩,
        fun _ ↦ ⟨0, by simp [M₂, hMn]⟩⟩
  rw [isAchievableRatePair_def]
  refine ⟨by positivity, by positivity, M₁, M₂, C, ?_, ?_⟩
  · intro n hn
    by_cases hMn : M ≤ n
    · set m : ℕ := n / M
      have hm1 : 1 ≤ m := Nat.div_pos hMn hM
      have hm_le : m ≤ n := Nat.div_le_self n M
      have heq1 : M₁ n = M₁' m := ite_eq_left_iff.mpr fun h ↦ absurd hMn h
      have heq2 : M₂ n = M₂' m := ite_eq_left_iff.mpr fun h ↦ absurd hMn h
      have hM₁_spec := hM₁' m hm1
      have hM₂_spec := hM₂' m hm1
      have hrate_exp : (n : ℝ) * (1 / (4 * (M : ℝ))) ≤ (m : ℝ) * (1 / 2) := by
        have hn_lt : n < (m + 1) * M := by
          simpa [m, Nat.add_mul, Nat.one_mul] using Nat.lt_div_mul_add (a := n) hM
        have hn_r : (n : ℝ) ≤ 2 * (m : ℝ) * (M : ℝ) := by
          have : (m + 1) * M ≤ (2 * m) * M := Nat.mul_le_mul_right M (by omega)
          exact_mod_cast (by omega : n ≤ 2 * m * M)
        rw [mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hpow_aux : ∀ {K : ℕ}, 1 ≤ K → (1 : ℝ) / 2 ≤ Real.logb 2 K / (m : ℝ) →
          (2 : ℝ) ^ ((n : ℝ) * (1 / (4 * (M : ℝ)))) ≤ (K : ℝ) := fun {K} hK1 hKr ↦ by
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
        have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
        have hlog : (m : ℝ) * (1 / 2) ≤ Real.logb 2 K := by linarith [(le_div_iff₀ hm_pos).mp hKr]
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hrate_exp.trans hlog)).trans_eq
          (Real.rpow_logb two_pos (by norm_num) hK_pos)
      let pre : (Fin n → ℂ) → (Fin m → Bool) := fun y k ↦ hardDec (y (Fin.castLE hm_le k))
      have hpre_meas : Measurable pre :=
        Measurable.of_eval fun _ ↦ measurable_hardDec.comp (measurable_pi_apply _)
      have hdec1_meas : Measurable (C n).dec1 := by
        rw [show (C n).dec1 = (fun b ↦ Fin.cast heq1.symm ((C₁ m).decoder b)) ∘ pre by
          ext y; simp [C, hMn, m, pre]]
        exact (measurable_of_finite _).comp hpre_meas
      have hdec2_meas : Measurable (C n).dec2 := by
        rw [show (C n).dec2 = (fun b ↦ Fin.cast heq2.symm ((C₂ m).decoder b)) ∘ pre by
          ext z; simp [C, hMn, m, pre]]
        exact (measurable_of_finite _).comp hpre_meas
      have hpow_code : CodeSatisfiesPerCodewordPower (C n) P₁ P₂ := by
        rw [codeSatisfiesPerCodewordPower_iff]
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have hmM_le : (m : ℝ) * (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n M
        refine ⟨fun m₁ ↦ ?_, fun m₂ ↦ ?_⟩
        · have hsum : (∑ k : Fin n, ‖(C n).enc1 m₁ k‖ ^ 2) = (m : ℝ) * ((M : ℝ) * P₁) := by
            simp_rw [show ∀ k : Fin n, ‖(C n).enc1 m₁ k‖ ^ 2 = if k.1 < m then (M : ℝ) * P₁ else 0
              from fun k ↦ by
                simp only [C, hMn, dite_true, m]; split_ifs
                · exact norm_sq_bpskSym hα₁ hMP₁ _
                · simp]
            exact sum_ite_lt_fin hm_le ((M : ℝ) * P₁)
          rw [hsum, div_le_iff₀ hn_pos]; nlinarith
        · have hsum : (∑ k : Fin n, ‖(C n).enc2 m₂ k‖ ^ 2) = (m : ℝ) * ((M : ℝ) * P₂) := by
            simp_rw [show ∀ k : Fin n, ‖(C n).enc2 m₂ k‖ ^ 2 = if k.1 < m then (M : ℝ) * P₂ else 0
              from fun k ↦ by
                simp only [C, hMn, dite_true, m]; split_ifs
                · exact norm_sq_bpskSym hα₂ hMP₂ _
                · simp]
            exact sum_ite_lt_fin hm_le ((M : ℝ) * P₂)
          rw [hsum, div_le_iff₀ hn_pos]; nlinarith
      refine ⟨by simpa [M₁, hMn] using hM₁_spec.1, by simpa [M₂, hMn] using hM₂_spec.1,
        by simpa [M₁, hMn] using hpow_aux hM₁_spec.1 hM₁_spec.2,
        by simpa [M₂, hMn] using hpow_aux hM₂_spec.1 hM₂_spec.2,
        hdec1_meas, hdec2_meas, hpow_code⟩
    · have hn_lt : (n : ℝ) < M := by exact_mod_cast Nat.lt_of_not_ge hMn
      have hpow_le : (2 : ℝ) ^ ((n : ℝ) * (1 / (4 * (M : ℝ)))) ≤ (2 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by rw [mul_one_div, div_le_one (by positivity)]; linarith :
            (n : ℝ) * (1 / (4 * (M : ℝ))) ≤ 1)
      refine ⟨by simp [M₁, hMn], by simp [M₂, hMn],
        by simpa [M₁, hMn] using hpow_le, by simpa [M₂, hMn] using hpow_le,
        by simp [C, hMn], by simp [C, hMn], ?_⟩
      rw [codeSatisfiesPerCodewordPower_iff]
      exact ⟨fun _ ↦ by simpa [C, hMn] using hP₁.le, fun _ ↦ by simpa [C, hMn] using hP₂.le⟩
  · have hdiv_atTop : Tendsto (fun n : ℕ ↦ n / M) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b * M, fun n hn ↦ (Nat.le_div_iff_mul_le hM).mpr hn⟩
    refine squeeze_zero'
      (Filter.Eventually.of_forall fun n ↦ memlessAvgBlockError_nonneg g_x g_w σ (C n)) ?_
      (by simpa [add_zero] using (herr₁.comp hdiv_atTop).add (herr₂.comp hdiv_atTop))
    filter_upwards [eventually_ge_atTop M] with n hMn
    have hm1 : 1 ≤ n / M := Nat.div_pos hMn hM
    have hm_le : n / M ≤ n := Nat.div_le_self n M
    have heq1 : M₁ n = M₁' (n / M) := ite_eq_left_iff.mpr fun h ↦ absurd hMn h
    have heq2 : M₂ n = M₂' (n / M) := ite_eq_left_iff.mpr fun h ↦ absurd hMn h
    refine memlessAvgBlockError_le_of_forall_le (by rw [heq1]; have := (hM₁' _ hm1).1; omega)
      (by rw [heq2]; have := (hM₂' _ hm1).1; omega) fun m₁ m₂ ↦ ?_
    rw [memlessCodewordError_def]
    refine (blockErrorProb_le_add_userErrorProb _ _ _ _ _ _).trans (add_le_add ?_ ?_)
    · let msg₁ : Fin (M₁' (n / M)) := Fin.cast heq1 m₁
      have hset₁ : {nw : (Fin n → ℂ) × (Fin n → ℂ) |
            (C n).dec1 (fun k ↦ memlessOutputY g_x ((C n).enc1 m₁ k) ((C n).enc2 m₂ k) (nw.1 k)) ≠
              m₁} =
          {nw | (C₁ (n / M)).decoder (fun k : Fin (n / M) ↦
            hardDec (α₁ * bpskSym α₁ ((M : ℝ) * P₁) ((C₁ (n / M)).encoder msg₁ k) +
              nw.1 (Fin.castLE hm_le k))) ≠ msg₁} := by
        ext nw; simp only [Set.mem_ofPred_eq]
        rw [show (C n).dec1 (fun k ↦ memlessOutputY g_x ((C n).enc1 m₁ k) ((C n).enc2 m₂ k)
              (nw.1 k)) = Fin.cast heq1.symm ((C₁ (n / M)).decoder fun k : Fin (n / M) ↦
              hardDec (α₁ * bpskSym α₁ ((M : ℝ) * P₁) ((C₁ (n / M)).encoder msg₁ k) +
                nw.1 (Fin.castLE hm_le k))) by
          simp only [C, hMn, dite_true]; congr 2; ext k
          have hk : (Fin.castLE hm_le k).1 < n / M := k.2
          simp only [hk, dite_true]
          rw [memlessOutputY_eq_mul_add, ← Complex.ofReal_pow, norm_sq_bpskSym hα₂ hMP₂]; rfl]
        exact ⟨fun h hb ↦ h (by simp [hb, msg₁]),
          fun h hb ↦ h (by simpa [msg₁] using congrArg (Fin.cast heq1) hb)⟩
      have herr₁' : user1ErrorProb (blockNoiseLaw n σ) (C n) (fun _ ↦ m₁)
            (fun nw k ↦ memlessOutputY g_x ((C n).enc1 m₁ k) ((C n).enc2 m₂ k) (nw.1 k)) =
          codeWordError W₁ (C₁ (n / M)) msg₁ := by
        rw [user1ErrorProb_def, hset₁]
        exact bpsk_subchannel_error hσ hα₁ hm_le measurable_fst
          (by rw [blockNoiseLaw_def, Measure.map_fst_prod, measure_univ, one_smul]) (C₁ (n / M)) _
      exact herr₁'.trans_le (codeWordError_le_maxBlockError W₁ (C₁ (n / M)) msg₁)
    · let msg₂ : Fin (M₂' (n / M)) := Fin.cast heq2 m₂
      have hset₂ : {nw : (Fin n → ℂ) × (Fin n → ℂ) |
            (C n).dec2 (fun k ↦ memlessOutputZ g_w ((C n).enc1 m₁ k) ((C n).enc2 m₂ k) (nw.2 k)) ≠
              m₂} =
          {nw | (C₂ (n / M)).decoder (fun k : Fin (n / M) ↦
            hardDec (α₂ * bpskSym α₂ ((M : ℝ) * P₂) ((C₂ (n / M)).encoder msg₂ k) +
              nw.2 (Fin.castLE hm_le k))) ≠ msg₂} := by
        ext nw; simp only [Set.mem_ofPred_eq]
        rw [show (C n).dec2 (fun k ↦ memlessOutputZ g_w ((C n).enc1 m₁ k) ((C n).enc2 m₂ k)
              (nw.2 k)) = Fin.cast heq2.symm ((C₂ (n / M)).decoder fun k : Fin (n / M) ↦
              hardDec (α₂ * bpskSym α₂ ((M : ℝ) * P₂) ((C₂ (n / M)).encoder msg₂ k) +
                nw.2 (Fin.castLE hm_le k))) by
          simp only [C, hMn, dite_true]; congr 2; ext k
          have hk : (Fin.castLE hm_le k).1 < n / M := k.2
          simp only [hk, dite_true]
          rw [memlessOutputZ_eq_mul_add, ← Complex.ofReal_pow, norm_sq_bpskSym hα₁ hMP₁]; rfl]
        exact ⟨fun h hb ↦ h (by simp [hb, msg₂]),
          fun h hb ↦ h (by simpa [msg₂] using congrArg (Fin.cast heq2) hb)⟩
      have herr₂' : user2ErrorProb (blockNoiseLaw n σ) (C n) (fun _ ↦ m₂)
            (fun nw k ↦ memlessOutputZ g_w ((C n).enc1 m₁ k) ((C n).enc2 m₂ k) (nw.2 k)) =
          codeWordError W₂ (C₂ (n / M)) msg₂ := by
        rw [user2ErrorProb_def, hset₂]
        exact bpsk_subchannel_error hσ hα₂ hm_le measurable_snd
          (by rw [blockNoiseLaw_def, Measure.map_snd_prod, measure_univ, one_smul]) (C₂ (n / M)) _
      exact herr₂'.trans_le (codeWordError_le_maxBlockError W₂ (C₂ (n / M)) msg₂)

/-! ### Elementary Upper Bounds on `outerBoundU1`, `outerBoundU2`, and `outerBoundUSum` -/

private theorem logb_two_one_add_le_two_mul {u : ℝ} (hu : 0 ≤ u) :
    Real.logb 2 (1 + u) ≤ 2 * u := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.logb, div_le_iff₀ hlog2]
  have : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
  nlinarith [half_lt_log_two]

private theorem outerBoundU1_le_div_sq {g_x : ℂ} {P₁ P₂ σ : ℝ} (hP₁ : 0 ≤ P₁) :
    outerBoundU1 g_x P₁ P₂ σ ≤ quadGainFactor2 g_x P₂ * P₁ / σ ^ 2 := by
  rw [outerBoundU1_def]
  have hu : 0 ≤ quadGainFactor2 g_x P₂ * P₁ / (2 * σ ^ 2) := by
    have := quadGainFactor2_nonneg g_x P₂; positivity
  linarith [logb_two_one_add_le_two_mul hu,
    show 2 * (quadGainFactor2 g_x P₂ * P₁ / (2 * σ ^ 2)) =
      quadGainFactor2 g_x P₂ * P₁ / σ ^ 2 by ring]

private theorem outerBoundU2_le_div_sq {g_w : ℂ} {P₁ P₂ σ : ℝ} (hP₂ : 0 ≤ P₂) :
    outerBoundU2 g_w P₁ P₂ σ ≤ quadGainFactor2 g_w P₁ * P₂ / σ ^ 2 := by
  rw [outerBoundU2_eq_outerBoundU1]; exact outerBoundU1_le_div_sq hP₂

private theorem outerBoundUSum_le_div_sq {g_x g_w : ℂ} {P₁ P₂ σ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : σ ≠ 0) :
    outerBoundUSum g_x g_w P₁ P₂ σ ≤
      (quadGainFactor4 g_x P₂ * P₁ + quadGainFactor4 g_w P₁ * P₂) / σ ^ 2 := by
  rw [outerBoundUSum_eq_quadGainFactor4 hP₁ hP₂ hσ]
  have hu : 0 ≤ (quadGainFactor4 g_x P₂ * P₁ + quadGainFactor4 g_w P₁ * P₂) / (4 * σ ^ 2) := by
    have := quadGainFactor4_nonneg g_x P₂; have := quadGainFactor4_nonneg g_w P₁; positivity
  linarith [logb_two_one_add_le_two_mul hu,
    show 2 * (2 * ((quadGainFactor4 g_x P₂ * P₁ + quadGainFactor4 g_w P₁ * P₂) / (4 * σ ^ 2))) =
      (quadGainFactor4 g_x P₂ * P₁ + quadGainFactor4 g_w P₁ * P₂) / σ ^ 2 by ring]

private theorem burst_snr_of_bounds {g : ℂ} {P₁ P₂ σ : ℝ} {M : ℕ}
    (hg : g ≠ 0) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hσ : 0 < σ) (hM_ge : σ ≤ (M : ℝ))
    (hc1 : 2 / (‖g‖ * P₂) ≤ σ) (hc2 : 256 / (‖g‖ ^ 2 * P₂ ^ 2 * P₁) ≤ σ) :
    8 * σ ≤ ‖(1 : ℂ) + g * (((M : ℝ) * P₂ : ℝ) : ℂ)‖ * Real.sqrt ((M : ℝ) * P₁) := by
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have htri : ‖g‖ * ((M : ℝ) * P₂) - 1 ≤ ‖(1 : ℂ) + g * (((M : ℝ) * P₂ : ℝ) : ℂ)‖ := by
    simpa [add_comm (1 : ℂ), abs_of_pos hP₂] using
      norm_sub_norm_le (g * (((M : ℝ) * P₂ : ℝ) : ℂ)) (-(1 : ℂ))
  have h2le : 2 ≤ ‖g‖ * P₂ * (M : ℝ) := by
    have : 2 ≤ ‖g‖ * P₂ * σ := by linarith [(div_le_iff₀ (mul_pos hg_pos hP₂)).mp hc1]
    nlinarith [mul_pos hg_pos hP₂]
  have hamp : ‖g‖ * P₂ / 2 * σ ≤ ‖(1 : ℂ) + g * (((M : ℝ) * P₂ : ℝ) : ℂ)‖ := by
    linarith [mul_le_mul_of_nonneg_left hM_ge (by positivity : 0 ≤ ‖g‖ * P₂ / 2)]
  have hsqrt : 16 / (‖g‖ * P₂) ≤ Real.sqrt ((M : ℝ) * P₁) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1' : 256 ≤ σ * (‖g‖ ^ 2 * P₂ ^ 2 * P₁) := (div_le_iff₀ (by positivity)).mp hc2
    have h2' : 256 / (‖g‖ * P₂) ^ 2 ≤ σ * P₁ := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith [mul_le_mul_of_nonneg_right hM_ge hP₁.le,
      show (16 / (‖g‖ * P₂)) ^ 2 = 256 / (‖g‖ * P₂) ^ 2 by ring]
  calc
    8 * σ = (‖g‖ * P₂ / 2 * σ) * (16 / (‖g‖ * P₂)) := by field_simp [hg_pos.ne', hP₂.ne']; ring
    _ ≤ _ := mul_le_mul hamp hsqrt (by positivity) (norm_nonneg _)

/-! ### Concrete and Parametric Refutations of the Outer Bound -/

private theorem refute_sym_unit_100 {g : ℂ} (hnorm : (80 : ℝ) ≤ ‖(1 : ℂ) + g * (100 : ℂ)‖)
    (hq2 : quadGainFactor2 g 1 < 25) (hq4 : quadGainFactor4 g 1 < 25) :
    let R : ℝ × ℝ := (1 / 400, 1 / 400)
    R ∈ capacityRegion g g 1 1 100 ∧ outerBoundU1 g 1 1 100 < R.1 ∧
      outerBoundU2 g 1 1 100 < R.2 ∧ outerBoundUSum g g 1 1 100 < R.1 + R.2 ∧
      R ∉ outerBoundRegion g g 1 1 100 := by
  have hsqrt100 : Real.sqrt (100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsnr : 8 * (100 : ℝ) ≤
      ‖(1 : ℂ) + g * (((100 : ℕ) * (1 : ℝ) : ℝ) : ℂ)‖ * Real.sqrt ((100 : ℕ) * (1 : ℝ)) := by
    simp only [Nat.cast_ofNat, mul_one, Complex.ofReal_ofNat, hsqrt100]; linarith
  have hach : IsAchievableRatePair g g 1 1 100 (1 / 400, 1 / 400) := by
    have h := isAchievableRatePair_bursting_bpsk (g_x := g) (g_w := g) (P₁ := 1) (P₂ := 1)
      (σ := 100) (M := 100) (by norm_num) (by norm_num) (by norm_num) (by decide) hsnr hsnr
    norm_num at h; exact h
  have hU1 : outerBoundU1 g 1 1 100 < (1 / 400 : ℝ) := by
    linarith [outerBoundU1_le_div_sq (g_x := g) (P₁ := 1) (P₂ := 1) (σ := 100) (by norm_num)]
  refine ⟨hach.mem_capacityRegion, hU1, by rwa [outerBoundU2_eq_outerBoundU1], by
    linarith [outerBoundUSum_le_div_sq (g_x := g) (g_w := g) (P₁ := 1) (P₂ := 1) (σ := 100)
      (by norm_num) (by norm_num) (by norm_num)],
    fun hmem ↦ by rw [mem_outerBoundRegion_iff] at hmem; linarith [hmem.1]⟩

/-- Concrete counterexample at purely imaginary cross-phase modulation coupling
$g_{(x)} = g_{(w)} = i$, unit powers $P_1 = P_2 = 1$, and noise standard deviation $\sigma = 100$:
the rate pair $(1/400, 1/400)$ belongs to `capacityRegion` yet strictly exceeds $U_1$, $U_2$, and
$U_{\mathrm{sum}}$, hence lies outside `outerBoundRegion`. -/
theorem thm_OBwdm_false_imaginary_xpm :
    let R : ℝ × ℝ := (1 / 400, 1 / 400)
    R ∈ capacityRegion Complex.I Complex.I 1 1 100 ∧
      outerBoundU1 Complex.I 1 1 100 < R.1 ∧
      outerBoundU2 Complex.I 1 1 100 < R.2 ∧
      outerBoundUSum Complex.I Complex.I 1 1 100 < R.1 + R.2 ∧
      R ∉ outerBoundRegion Complex.I Complex.I 1 1 100 := by
  refine refute_sym_unit_100 ?_ (by rw [quadGainFactor2_def]; norm_num)
    (by rw [quadGainFactor4_def]; norm_num)
  have hsq : ‖(1 : ℂ) + Complex.I * (100 : ℂ)‖ ^ 2 = 10001 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  nlinarith [norm_nonneg ((1 : ℂ) + Complex.I * (100 : ℂ))]

/-- Concrete counterexample at positive real coupling $g_{(x)} = g_{(w)} = 1$, unit powers
$P_1 = P_2 = 1$, and noise standard deviation $\sigma = 100$: the rate pair $(1/400, 1/400)$
belongs to `capacityRegion` yet strictly exceeds $U_1$, $U_2$, and $U_{\mathrm{sum}}$, hence lies
outside `outerBoundRegion`. -/
theorem thm_OBwdm_false_pos_real_gain :
    let R : ℝ × ℝ := (1 / 400, 1 / 400)
    R ∈ capacityRegion 1 1 1 1 100 ∧
      outerBoundU1 1 1 1 100 < R.1 ∧
      outerBoundU2 1 1 1 100 < R.2 ∧
      outerBoundUSum 1 1 1 1 100 < R.1 + R.2 ∧
      R ∉ outerBoundRegion 1 1 1 1 100 := by
  refine refute_sym_unit_100 ?_ (by rw [quadGainFactor2_def]; norm_num)
    (by rw [quadGainFactor4_def]; norm_num)
  rw [show (1 : ℂ) + (1 : ℂ) * (100 : ℂ) = ((101 : ℝ) : ℂ) by norm_num,
    Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 101)]
  norm_num

/-- Parametric refutation of the claimed outer bound: for every pair of nonzero complex coupling
coefficients $g_{(x)}, g_{(w)} \ne 0$ and every pair of positive power budgets $P_1, P_2 > 0$,
there exists $\sigma_0 > 0$ such that for all $\sigma \ge \sigma_0$, some achievable rate pair
$R \in \mathcal{C}$ simultaneously violates all three inequalities $R_1 \le U_1$, $R_2 \le U_2$,
and $R_1 + R_2 \le U_{\mathrm{sum}}$. -/
theorem thm_OBwdm_false {g_x g_w : ℂ} {P₁ P₂ : ℝ}
    (hgx : g_x ≠ 0) (hgw : g_w ≠ 0) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    ∃ σ₀ > 0, ∀ σ ≥ σ₀, ∃ R : ℝ × ℝ,
      R ∈ capacityRegion g_x g_w P₁ P₂ σ ∧
      outerBoundU1 g_x P₁ P₂ σ < R.1 ∧
      outerBoundU2 g_w P₁ P₂ σ < R.2 ∧
      outerBoundUSum g_x g_w P₁ P₂ σ < R.1 + R.2 ∧
      R ∉ outerBoundRegion g_x g_w P₁ P₂ σ := by
  let B : ℝ := quadGainFactor4 g_x P₂ * P₁ + quadGainFactor4 g_w P₁ * P₂
  let σ₀ : ℝ := max 1 (max (2 / (‖g_x‖ * P₂)) (max (2 / (‖g_w‖ * P₁))
    (max (256 / (‖g_x‖ ^ 2 * P₂ ^ 2 * P₁)) (max (256 / (‖g_w‖ ^ 2 * P₁ ^ 2 * P₂)) (8 * B + 1)))))
  refine ⟨σ₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun σ hσ ↦ ?_⟩
  obtain ⟨hσ_ge1, hσ_c1, hσ_c2, hσ_c3, hσ_c4, hσ_c5⟩ :
      1 ≤ σ ∧ 2 / (‖g_x‖ * P₂) ≤ σ ∧ 2 / (‖g_w‖ * P₁) ≤ σ ∧
      256 / (‖g_x‖ ^ 2 * P₂ ^ 2 * P₁) ≤ σ ∧ 256 / (‖g_w‖ ^ 2 * P₁ ^ 2 * P₂) ≤ σ ∧
      8 * B + 1 ≤ σ := by simpa only [σ₀, max_le_iff] using hσ
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ_ge1
  let M : ℕ := Nat.ceil σ
  have hM_ge : σ ≤ (M : ℝ) := Nat.le_ceil σ
  have hM_ge1 : 1 ≤ M := by exact_mod_cast le_trans hσ_ge1 hM_ge
  have hM_le : (M : ℝ) ≤ 2 * σ := by linarith [Nat.ceil_lt_add_one hσ_pos.le]
  let R : ℝ × ℝ := (1 / (4 * (M : ℝ)), 1 / (4 * (M : ℝ)))
  have hach : IsAchievableRatePair g_x g_w P₁ P₂ σ R :=
    isAchievableRatePair_bursting_bpsk hP₁ hP₂ hσ_pos hM_ge1
      (burst_snr_of_bounds hgx hP₁ hP₂ hσ_pos hM_ge hσ_c1 hσ_c3)
      (burst_snr_of_bounds hgw hP₂ hP₁ hσ_pos hM_ge hσ_c2 hσ_c4)
  have hB_lt : B / σ ^ 2 < 1 / (4 * (M : ℝ)) := by
    have h1' : B / σ ^ 2 < 1 / (8 * σ) := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos hσ_pos) (by positivity : (0 : ℝ) < 8 * σ)]; nlinarith
    exact lt_of_lt_of_le h1' (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hU1 : outerBoundU1 g_x P₁ P₂ σ < R.1 := by
    have hle := outerBoundU1_le_div_sq (g_x := g_x) (P₁ := P₁) (P₂ := P₂) (σ := σ) hP₁.le
    have hnum : quadGainFactor2 g_x P₂ * P₁ ≤ B := by
      have := quadGainFactor2_le_quadGainFactor4 g_x P₂
      have := quadGainFactor4_nonneg g_w P₁; dsimp [B]; nlinarith
    exact lt_of_le_of_lt (hle.trans (div_le_div_of_nonneg_right hnum (sq_nonneg σ))) hB_lt
  have hU2 : outerBoundU2 g_w P₁ P₂ σ < R.2 := by
    have hle := outerBoundU2_le_div_sq (g_w := g_w) (P₁ := P₁) (P₂ := P₂) (σ := σ) hP₂.le
    have hnum : quadGainFactor2 g_w P₁ * P₂ ≤ B := by
      have := quadGainFactor4_nonneg g_x P₂
      have := quadGainFactor2_le_quadGainFactor4 g_w P₁; dsimp [B]; nlinarith
    exact lt_of_le_of_lt (hle.trans (div_le_div_of_nonneg_right hnum (sq_nonneg σ))) hB_lt
  have hUSum : outerBoundUSum g_x g_w P₁ P₂ σ < R.1 + R.2 := by
    have hle := outerBoundUSum_le_div_sq (g_x := g_x) (g_w := g_w) hP₁.le hP₂.le hσ_pos.ne'
    have hR_pos : (0 : ℝ) < 1 / (4 * (M : ℝ)) := by positivity
    exact lt_of_le_of_lt hle (by dsimp [R]; linarith)
  refine ⟨R, hach.mem_capacityRegion, hU1, hU2, hUSum, ?_⟩
  rw [mem_outerBoundRegion_iff]; intro hmem; linarith [hmem.1]

/-- Negated universal form of the claimed outer bound under all standing parameter hypotheses
$g_{(x)}, g_{(w)} \ne 0$ and $P_1, P_2, \sigma > 0$. -/
theorem not_forall_capacityRegion_subset_outerBoundRegion :
    ¬ ∀ (g_x g_w : ℂ) (P₁ P₂ σ : ℝ),
      g_x ≠ 0 → g_w ≠ 0 → 0 < P₁ → 0 < P₂ → 0 < σ →
      capacityRegion g_x g_w P₁ P₂ σ ⊆ outerBoundRegion g_x g_w P₁ P₂ σ := by
  intro h
  have hsub := h Complex.I Complex.I 1 1 100 Complex.I_ne_zero Complex.I_ne_zero
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hmem, _, _, _, hnot⟩ := thm_OBwdm_false_imaginary_xpm
  exact hnot (hsub hmem)

end

end Papers.arxiv_2105_14964
