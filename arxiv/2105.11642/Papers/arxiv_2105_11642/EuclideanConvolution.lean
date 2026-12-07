module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, "Fourier majorants
   that match norms", arXiv:2105.11642, https://arxiv.org/abs/2105.11642. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11642.EuclideanMajorant

import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Iterated Convolutions and Dual Lower Bounds on $\mathbb{R}^n$

This module provides the Euclidean convolution, $L^{2j}$ upper majorant, dual infimum lower
bound, and $L^p$ continuity lemmas used in the proof of Appendix A Theorem A.1 of John J. F.
Fournier, *Fourier majorants that match norms*
(`arXiv:2105.11642`):

1. **Iterated Convolutions & $L^{2j}$ Upper Majorant (`eLpNorm_fourierInv_le_of_norm_le`)**:
   using `Real.fourierInv_mul_convolution_eq` and Plancherel's theorem on $L^1 \cap L^2$
   (`MeasureTheory.Integrable.eLpNorm_fourier_two_eq`), if $\|\varphi(\xi)\| \le d(\xi)$ for a
   nonnegative bounded compactly supported function $d$, then $\|\check{\varphi}\|_{2j} \le
   \|\check{d}\|_{2j}$.
2. **Dual Infimum Lower Bound (`one_div_norm_le_euclideanDualInf`)**: for $p = 2j/(2j-1)$
   ($j \ge 2$) and nontrivial $f \in L^p(E)$, $1 / \|f\|_p \le K_p(\widehat{f})$.
3. **$L^p$ Continuity of $G \mapsto G^j (\overline{G})^{j-1}$
   (`tendsto_lpIntegerMajorantPowerLp`)**: continuity of `lpIntegerMajorantPowerLp` from
   $L^{2j}(E)$ to $L^p(E)$.

## Source correspondence

* `main.tex:1617`: Appendix A, proof of Theorem A.1.

## Formalization Notes

None.
-/

public section

noncomputable section

open Distribution Filter MeasureTheory Metric Set Topology SchwartzMap
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace RealInnerProductSpace
  FourierTransform Distributions Pointwise Convolution

namespace Papers.arxiv_2105_11642

section IteratedConvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Iterated `k`-fold complex convolution `g ⋆ g ⋆ ... ⋆ g` (`k ≥ 1`). -/
def complexConvPow : ℕ → (E → ℂ) → (E → ℂ)
  | 0, _ => 0
  | 1, g => g
  | k + 2, g => (complexConvPow (k + 1) g) ⋆[ContinuousLinearMap.mul ℂ ℂ] g

/-- Iterated `k`-fold real convolution `d ⋆ d ⋆ ... ⋆ d` (`k ≥ 1`). -/
def realConvPow : ℕ → (E → ℝ) → (E → ℝ)
  | 0, _ => 0
  | 1, d => d
  | k + 2, d => (realConvPow (k + 1) d) ⋆[ContinuousLinearMap.mul ℝ ℝ] d

lemma complexConvPow_one (g : E → ℂ) : complexConvPow 1 g = g := by rfl

lemma realConvPow_one (d : E → ℝ) : realConvPow 1 d = d := by rfl

lemma integrable_and_bdd_convolution_complex {f₁ f₂ : E → ℂ}
    (hf₁ : Integrable f₁ (volume : Measure E)) (hf₂ : Integrable f₂ (volume : Measure E))
    {M₂ : ℝ} (hM₂ : ∀ ξ : E, ‖f₂ ξ‖ ≤ M₂) :
    Integrable (f₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] f₂) (volume : Measure E) ∧
      ∃ M : ℝ, ∀ ξ : E, ‖(f₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] f₂) ξ‖ ≤ M := by
  have hint : Integrable (f₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] f₂) (volume : Measure E) :=
    (hf₁.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hf₂).integral_prod_left
  refine ⟨hint, (∫ t : E, ‖f₁ t‖) * max M₂ 0, fun x ↦ ?_⟩
  rw [convolution_def]
  have hint_prod : Integrable (fun t : E ↦ ‖f₁ t‖ * ‖f₂ (x - t)‖) (volume : Measure E) := by
    have h1 := hf₁.norm
    have h2 : AEStronglyMeasurable (fun t : E ↦ ‖f₂ (x - t)‖) (volume : Measure E) :=
      (hf₂.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).norm
    have hb : Integrable (fun t : E ↦ ‖f₂ (x - t)‖ * ‖f₁ t‖) (volume : Measure E) :=
      h1.bdd_mul h2 (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (hM₂ (x - t)).trans (le_max_left M₂ 0))
    exact hb.congr (Eventually.of_forall fun t ↦ mul_comm _ _)
  calc ‖∫ t : E, f₁ t * f₂ (x - t)‖
      ≤ ∫ t : E, ‖f₁ t * f₂ (x - t)‖ := norm_integral_le_integral_norm _
    _ = ∫ t : E, ‖f₁ t‖ * ‖f₂ (x - t)‖ := by simp_rw [norm_mul]
    _ ≤ ∫ t : E, ‖f₁ t‖ * max M₂ 0 := by
          refine integral_mono hint_prod (hf₁.norm.mul_const _) fun t ↦ ?_
          exact mul_le_mul_of_nonneg_left ((hM₂ (x - t)).trans (le_max_left M₂ 0)) (norm_nonneg _)
    _ = (∫ t : E, ‖f₁ t‖) * max M₂ 0 := integral_mul_const _ _

lemma integrable_and_bdd_complexConvPow {k : ℕ} (hk : 1 ≤ k) {g : E → ℂ}
    (hg : Integrable g (volume : Measure E)) {M : ℝ} (hM : ∀ ξ : E, ‖g ξ‖ ≤ M) :
    Integrable (complexConvPow k g) (volume : Measure E) ∧
      ∃ M_k : ℝ, ∀ ξ : E, ‖complexConvPow k g ξ‖ ≤ M_k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction m with
  | zero => exact ⟨hg, M, hM⟩
  | succ m ih =>
    obtain ⟨hf₁, _⟩ := ih
    exact integrable_and_bdd_convolution_complex hf₁ hg hM

lemma memLp_two_of_integrable_bdd {h : E → ℂ}
    (hh : Integrable h (volume : Measure E)) {M : ℝ} (hM : ∀ ξ : E, ‖h ξ‖ ≤ M) :
    MemLp h 2 (volume : Measure E) := by
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    two_ne_zero ENNReal.ofNat_ne_top hh.aestronglyMeasurable]
  set C : ℝ := max M 0
  have hC_nn : 0 ≤ C := le_max_right M 0
  have hdom : ∀ x : E, ‖h x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal C * ‖h x‖ₑ := by
    intro x
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      ← ENNReal.ofReal_mul hC_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_two, sq]
    exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left M 0)) (norm_nonneg _)
  calc ∫⁻ x : E, ‖h x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x : E, ENNReal.ofReal C * ‖h x‖ₑ := lintegral_mono hdom
    _ = ENNReal.ofReal C * ∫⁻ x : E, ‖h x‖ₑ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh.2

lemma fourierInv_complexConvPow {k : ℕ} (hk : 1 ≤ k) {g : E → ℂ}
    (hg : Integrable g (volume : Measure E)) {M : ℝ} (hM : ∀ ξ : E, ‖g ξ‖ ≤ M) (x : E) :
    𝓕⁻ (complexConvPow k g) x = (𝓕⁻ g x) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction m with
  | zero => simp [complexConvPow]
  | succ m ih =>
    obtain ⟨hf₁, _⟩ := integrable_and_bdd_complexConvPow (by omega : 1 ≤ m + 1) hg hM
    change 𝓕⁻ ((complexConvPow (m + 1) g) ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x = _
    rw [Real.fourierInv_mul_convolution_eq hf₁ hg x, ih, ← pow_succ]

lemma integrable_bdd_nonneg_convolution_real {d₁ d₂ : E → ℝ}
    (hd₁ : Integrable d₁ (volume : Measure E)) (hd₁_nn : ∀ ξ : E, 0 ≤ d₁ ξ)
    (hd₂ : Integrable d₂ (volume : Measure E)) (hd₂_nn : ∀ ξ : E, 0 ≤ d₂ ξ)
    {M₂ : ℝ} (hM₂ : ∀ ξ : E, d₂ ξ ≤ M₂) :
    Integrable (d₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] d₂) (volume : Measure E) ∧
      (∀ ξ : E, 0 ≤ (d₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] d₂) ξ) ∧
      ∃ M : ℝ, ∀ ξ : E, (d₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] d₂) ξ ≤ M := by
  have hint : Integrable (d₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] d₂) (volume : Measure E) :=
    (hd₁.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hd₂).integral_prod_left
  refine ⟨hint, fun x ↦ ?_, (∫ t : E, d₁ t) * max M₂ 0, fun x ↦ ?_⟩
  · rw [convolution_def]
    exact integral_nonneg fun t ↦ mul_nonneg (hd₁_nn t) (hd₂_nn (x - t))
  · rw [convolution_def]
    have hint_prod : Integrable (fun t : E ↦ d₁ t * d₂ (x - t)) (volume : Measure E) := by
      have h2 : AEStronglyMeasurable (fun t : E ↦ d₂ (x - t)) (volume : Measure E) :=
        hd₂.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
      have hb : Integrable (fun t : E ↦ d₂ (x - t) * d₁ t) (volume : Measure E) :=
        hd₁.bdd_mul h2 (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (hd₂_nn _)]
          exact (hM₂ (x - t)).trans (le_max_left M₂ 0))
      exact hb.congr (Eventually.of_forall fun t ↦ mul_comm _ _)
    calc ∫ t : E, d₁ t * d₂ (x - t)
        ≤ ∫ t : E, d₁ t * max M₂ 0 := by
          refine integral_mono hint_prod (hd₁.mul_const _) fun t ↦ ?_
          exact mul_le_mul_of_nonneg_left ((hM₂ (x - t)).trans (le_max_left M₂ 0)) (hd₁_nn t)
      _ = (∫ t : E, d₁ t) * max M₂ 0 := integral_mul_const _ _

lemma integrable_bdd_nonneg_realConvPow {k : ℕ} (hk : 1 ≤ k) {d : E → ℝ}
    (hd : Integrable d (volume : Measure E)) (hd_nn : ∀ ξ : E, 0 ≤ d ξ)
    {M : ℝ} (hM : ∀ ξ : E, d ξ ≤ M) :
    Integrable (realConvPow k d) (volume : Measure E) ∧
      (∀ ξ : E, 0 ≤ realConvPow k d ξ) ∧
      ∃ M_k : ℝ, ∀ ξ : E, realConvPow k d ξ ≤ M_k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction m with
  | zero => exact ⟨hd, hd_nn, M, hM⟩
  | succ m ih =>
    obtain ⟨hd₁, hd₁_nn, _⟩ := ih
    exact integrable_bdd_nonneg_convolution_real hd₁ hd₁_nn hd hd_nn hM

lemma ofReal_convolution {d₁ d₂ : E → ℝ} (x : E) :
    ((fun ξ : E ↦ (d₁ ξ : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun ξ : E ↦ (d₂ ξ : ℂ))) x =
      (((d₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] d₂) x : ℝ) : ℂ) := by
  rw [convolution_def, convolution_def]
  simp only [ContinuousLinearMap.mul_apply', ← Complex.ofReal_mul]
  exact integral_ofReal

lemma ofReal_realConvPow {k : ℕ} (hk : 1 ≤ k) (d : E → ℝ) (x : E) :
    complexConvPow k (fun ξ : E ↦ (d ξ : ℂ)) x = ((realConvPow k d x : ℝ) : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    change ((complexConvPow (m + 1) (fun ξ : E ↦ (d ξ : ℂ))) ⋆[ContinuousLinearMap.mul ℂ ℂ]
      (fun ξ : E ↦ (d ξ : ℂ))) x = _
    have hfun : complexConvPow (m + 1) (fun ξ : E ↦ (d ξ : ℂ)) =
        fun ξ : E ↦ (realConvPow (m + 1) d ξ : ℂ) := funext fun ξ ↦ ih ξ
    rw [hfun, ofReal_convolution]
    rfl

lemma norm_complexConvPow_le_realConvPow {k : ℕ} (hk : 1 ≤ k) {φ : E → ℂ}
    (hφ : Integrable φ (volume : Measure E)) {M_φ : ℝ} (hM_φ : ∀ ξ : E, ‖φ ξ‖ ≤ M_φ)
    {d : E → ℝ} (hd : Integrable d (volume : Measure E)) (hd_nn : ∀ ξ : E, 0 ≤ d ξ)
    {M_d : ℝ} (hM_d : ∀ ξ : E, d ξ ≤ M_d) (hle : ∀ ξ : E, ‖φ ξ‖ ≤ d ξ) (x : E) :
    ‖complexConvPow k φ x‖ ≤ realConvPow k d x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction m generalizing x with
  | zero => exact hle x
  | succ m ih =>
    obtain ⟨hφ₁, _⟩ := integrable_and_bdd_complexConvPow (by omega : 1 ≤ m + 1) hφ hM_φ
    obtain ⟨hd₁, hd₁_nn, _⟩ :=
      integrable_bdd_nonneg_realConvPow (by omega : 1 ≤ m + 1) hd hd_nn hM_d
    change ‖(complexConvPow (m + 1) φ ⋆[ContinuousLinearMap.mul ℂ ℂ] φ) x‖ ≤
      (realConvPow (m + 1) d ⋆[ContinuousLinearMap.mul ℝ ℝ] d) x
    rw [convolution_def, convolution_def]
    have hint1 : Integrable (fun t : E ↦ ‖complexConvPow (m + 1) φ t‖ * ‖φ (x - t)‖)
        (volume : Measure E) := by
      have h2 : AEStronglyMeasurable (fun t : E ↦ ‖φ (x - t)‖) (volume : Measure E) :=
        (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).norm
      have hb : Integrable (fun t : E ↦ ‖φ (x - t)‖ * ‖complexConvPow (m + 1) φ t‖)
          (volume : Measure E) :=
        hφ₁.norm.bdd_mul h2 (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (hM_φ (x - t)).trans (le_max_left M_φ 0))
      exact hb.congr (Eventually.of_forall fun t ↦ mul_comm _ _)
    have hint2 : Integrable (fun t : E ↦ realConvPow (m + 1) d t * d (x - t))
        (volume : Measure E) := by
      have h2 : AEStronglyMeasurable (fun t : E ↦ d (x - t)) (volume : Measure E) :=
        hd.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
      have hb : Integrable (fun t : E ↦ d (x - t) * realConvPow (m + 1) d t)
          (volume : Measure E) :=
        hd₁.bdd_mul h2 (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (hd_nn _)]
          exact (hM_d (x - t)).trans (le_max_left M_d 0))
      exact hb.congr (Eventually.of_forall fun t ↦ mul_comm _ _)
    calc ‖∫ t : E, complexConvPow (m + 1) φ t * φ (x - t)‖
        ≤ ∫ t : E, ‖complexConvPow (m + 1) φ t * φ (x - t)‖ := norm_integral_le_integral_norm _
      _ = ∫ t : E, ‖complexConvPow (m + 1) φ t‖ * ‖φ (x - t)‖ := by simp_rw [norm_mul]
      _ ≤ ∫ t : E, realConvPow (m + 1) d t * d (x - t) := by
          refine integral_mono hint1 hint2 fun t ↦ ?_
          exact mul_le_mul (ih t) (hle (x - t)) (norm_nonneg _) (hd₁_nn t)

lemma eLpNorm_fourierInv_two_eq {h : E → ℂ}
    (hh : Integrable h (volume : Measure E)) {M : ℝ} (hM : ∀ ξ : E, ‖h ξ‖ ≤ M) :
    eLpNorm (𝓕⁻ h) 2 (volume : Measure E) = eLpNorm h 2 (volume : Measure E) := by
  have hh₂ : MemLp h 2 (volume : Measure E) := memLp_two_of_integrable_bdd hh hM
  have hneg_eq : 𝓕⁻ h = (𝓕 h) ∘ Neg.neg := funext fun x ↦ Real.fourierInv_eq_fourier_neg h x
  rw [hneg_eq, eLpNorm_comp_measurePreserving
    (hh.memLp_fourier_two hh₂).aestronglyMeasurable (Measure.measurePreserving_neg volume)]
  exact hh.eLpNorm_fourier_two_eq hh₂

lemma eLpNorm_pow_two_eq_eLpNorm_rpow {j : ℕ} (hj : 1 ≤ j) {h : E → ℂ}
    (hh_mem : MemLp h (dualEvenExponent j) (volume : Measure E))
    (hhj_mem : MemLp (fun x : E ↦ (h x) ^ j) 2 (volume : Measure E)) :
    eLpNorm (fun x : E ↦ (h x) ^ j) 2 (volume : Measure E) =
      (eLpNorm h (dualEvenExponent j) (volume : Measure E)) ^ (j : ℝ) := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hq_ne_zero : dualEvenExponent j ≠ 0 := dualEvenExponent_ne_zero hj
  have hq_ne_top : dualEvenExponent j ≠ ∞ := dualEvenExponent_ne_top j
  have hq_real : (dualEvenExponent j).toReal = 2 * (j : ℝ) := by
    rw [dualEvenExponent_def, ENNReal.toReal_natCast]; push_cast; ring
  have hq_pos : 0 < (dualEvenExponent j).toReal := ENNReal.toReal_pos hq_ne_zero hq_ne_top
  rw [← ENNReal.toReal_eq_toReal_iff' hhj_mem.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hj_pos.le hh_mem.eLpNorm_ne_top),
    ← ENNReal.toReal_rpow (eLpNorm h (dualEvenExponent j) (volume : Measure E)) (j : ℝ)]
  have h1 := congrArg ENNReal.toReal
    (hhj_mem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top)
  have h2 := congrArg ENNReal.toReal
    (hh_mem.eLpNorm_eq_integral_rpow_norm hq_ne_zero hq_ne_top)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    ENNReal.toReal_ofNat] at h1
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    hq_real] at h2
  rw [h1, h2, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
    inv_mul_eq_div, show (j : ℝ) / (2 * (j : ℝ)) = 2⁻¹ by field_simp]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_comm (j : ℝ) 2]

/-- $L^{2j}$ upper majorant bound: if `‖φ ξ‖ ≤ d ξ` for a nonnegative bounded compactly
supported function `d`, then `‖𝓕⁻ φ‖_{2j} ≤ ‖𝓕⁻ d‖_{2j}`. -/
lemma eLpNorm_fourierInv_le_of_norm_le {j : ℕ} (hj : 1 ≤ j) {φ : E → ℂ}
    (hφ : Integrable φ (volume : Measure E)) {M_φ : ℝ} (hM_φ : ∀ ξ : E, ‖φ ξ‖ ≤ M_φ)
    {d : E → ℝ} (hd : IsNonnegBoundedCompactFun d) (hle : ∀ ξ : E, ‖φ ξ‖ ≤ d ξ) :
    MemLp (𝓕⁻ φ) (dualEvenExponent j) (volume : Measure E) ∧
      eLpNorm (𝓕⁻ φ) (dualEvenExponent j) (volume : Measure E) ≤
        eLpNorm (𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ))) (dualEvenExponent j) (volume : Measure E) := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have h2le : 2 ≤ dualEvenExponent j := by
    rw [dualEvenExponent_def]; exact_mod_cast (show 2 ≤ 2 * j by omega)
  have hd_nn : ∀ ξ : E, 0 ≤ d ξ := hd.2.1
  obtain ⟨M_d, hM_d⟩ := hd.2.2.1
  obtain ⟨hφj_int, M_φj, hM_φj⟩ := integrable_and_bdd_complexConvPow hj hφ hM_φ
  let d_c : E → ℂ := fun ξ : E ↦ (d ξ : ℂ)
  have hd_c_int : Integrable d_c (volume : Measure E) :=
    IsNonnegBoundedCompactFun.integrable_ofReal hd
  have hM_dc : ∀ ξ : E, ‖d_c ξ‖ ≤ M_d := fun ξ ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (hd_nn ξ)]; exact hM_d ξ
  obtain ⟨hdcj_int, M_dcj, hM_dcj⟩ := integrable_and_bdd_complexConvPow hj hd_c_int hM_dc
  have hpt_le : ∀ x : E, ‖complexConvPow j φ x‖ ≤ ‖complexConvPow j d_c x‖ := by
    intro x
    rw [ofReal_realConvPow hj d x, Complex.norm_real,
      Real.norm_of_nonneg
        ((integrable_bdd_nonneg_realConvPow hj (IsNonnegBoundedCompactFun.integrable hd)
          hd_nn hM_d).2.1 x)]
    exact norm_complexConvPow_le_realConvPow hj hφ hM_φ
      (IsNonnegBoundedCompactFun.integrable hd) hd_nn hM_d hle x
  have hL2_le : eLpNorm (complexConvPow j φ) 2 (volume : Measure E) ≤
      eLpNorm (complexConvPow j d_c) 2 (volume : Measure E) :=
    eLpNorm_mono hφj_int.aestronglyMeasurable hpt_le
  have hφj_mem2 : MemLp (fun x : E ↦ (𝓕⁻ φ x) ^ j) 2 (volume : Measure E) := by
    have heq : (fun x : E ↦ (𝓕⁻ φ x) ^ j) = (𝓕 (complexConvPow j φ)) ∘ Neg.neg :=
      funext fun x ↦ by
        rw [Function.comp_apply, ← Real.fourierInv_eq_fourier_neg,
          fourierInv_complexConvPow hj hφ hM_φ x]
    rw [heq]
    have hmem2 := hφj_int.memLp_fourier_two (memLp_two_of_integrable_bdd hφj_int hM_φj)
    exact hmem2.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hdcj_mem2 : MemLp (fun x : E ↦ (𝓕⁻ d_c x) ^ j) 2 (volume : Measure E) := by
    have heq : (fun x : E ↦ (𝓕⁻ d_c x) ^ j) = (𝓕 (complexConvPow j d_c)) ∘ Neg.neg :=
      funext fun x ↦ by
        rw [Function.comp_apply, ← Real.fourierInv_eq_fourier_neg,
          fourierInv_complexConvPow hj hd_c_int hM_dc x]
    rw [heq]
    have hmem2 := hdcj_int.memLp_fourier_two (memLp_two_of_integrable_bdd hdcj_int hM_dcj)
    exact hmem2.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hpow_le_L2 : eLpNorm (fun x : E ↦ (𝓕⁻ φ x) ^ j) 2 (volume : Measure E) ≤
      eLpNorm (fun x : E ↦ (𝓕⁻ d_c x) ^ j) 2 (volume : Measure E) := by
    have heq1 : (fun x : E ↦ (𝓕⁻ φ x) ^ j) = 𝓕⁻ (complexConvPow j φ) :=
      funext fun x ↦ (fourierInv_complexConvPow hj hφ hM_φ x).symm
    have heq2 : (fun x : E ↦ (𝓕⁻ d_c x) ^ j) = 𝓕⁻ (complexConvPow j d_c) :=
      funext fun x ↦ (fourierInv_complexConvPow hj hd_c_int hM_dc x).symm
    rw [heq1, heq2, eLpNorm_fourierInv_two_eq hφj_int hM_φj,
      eLpNorm_fourierInv_two_eq hdcj_int hM_dcj]
    exact hL2_le
  have hφ_mem_q : MemLp (𝓕⁻ φ) (dualEvenExponent j) (volume : Measure E) := by
    have hq_ne_zero : dualEvenExponent j ≠ 0 := dualEvenExponent_ne_zero hj
    have hq_ne_top : dualEvenExponent j ≠ ∞ := dualEvenExponent_ne_top j
    have hq_real : (dualEvenExponent j).toReal = 2 * (j : ℝ) := by
      rw [dualEvenExponent_def, ENNReal.toReal_natCast]; push_cast; ring
    have hmeas : AEStronglyMeasurable (𝓕⁻ φ) volume := hφ.continuous_fourierInv.aestronglyMeasurable
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq_ne_zero hq_ne_top hmeas]
    have h2 := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hφj_mem2.aestronglyMeasurable).mp hφj_mem2.eLpNorm_lt_top
    have hpt : ∀ x : E, ‖𝓕⁻ φ x‖ₑ ^ (dualEvenExponent j).toReal = ‖(𝓕⁻ φ x) ^ j‖ₑ ^ (2 : ℝ) := by
      intro x
      simp only [eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        hq_real, mul_comm (j : ℝ) 2]
    simp_rw [hpt]
    exact h2
  have hpow_le : (eLpNorm (𝓕⁻ φ) (dualEvenExponent j) (volume : Measure E)) ^ (j : ℝ) ≤
      (eLpNorm (𝓕⁻ d_c) (dualEvenExponent j) (volume : Measure E)) ^ (j : ℝ) := by
    rw [← eLpNorm_pow_two_eq_eLpNorm_rpow hj hφ_mem_q hφj_mem2,
      ← eLpNorm_pow_two_eq_eLpNorm_rpow hj
        (IsNonnegBoundedCompactFun.memLp_fourierInv hd h2le) hdcj_mem2]
    exact hpow_le_L2
  exact ⟨hφ_mem_q, (ENNReal.rpow_le_rpow_iff hj_pos).mp hpow_le⟩

lemma starRingEnd_fourierInv_ofReal (d : E → ℝ) (x : E) :
    starRingEnd ℂ (𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) x) =
      𝓕⁻ (fun η : E ↦ (d (-η) : ℂ)) x := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  change starRingEnd ℂ (∫ ξ : E, (Real.fourierChar ⟪ξ, x⟫ : ℂ) * (d ξ : ℂ)) =
    ∫ η : E, (Real.fourierChar ⟪η, x⟫ : ℂ) * (d (-η) : ℂ)
  rw [← integral_conj]
  have hchg := integral_neg_eq_self (μ := volume)
    (fun η : E ↦ (Real.fourierChar ⟪η, x⟫ : ℂ) * (d (-η) : ℂ))
  rw [← hchg]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [neg_neg, map_mul, Complex.conj_ofReal, Real.fourierChar_apply, Real.fourierChar_apply,
    ← Complex.exp_conj]
  congr 2
  simp only [Complex.conj_ofReal, map_mul, inner_neg_left]
  norm_num

lemma convolution_congr_ae_real {f₁ g₁ f₂ g₂ : E → ℝ}
    (hf : f₁ =ᵐ[volume] g₁) (hg : f₂ =ᵐ[volume] g₂) (x : E) :
    (f₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] f₂) x =
      (g₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] g₂) x := by
  rw [convolution_def, convolution_def]
  have hg_sub : (fun t : E ↦ f₂ (x - t)) =ᵐ[volume] (fun t : E ↦ g₂ (x - t)) :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hg
  refine integral_congr_ae ?_
  filter_upwards [hf, hg_sub] with t hft hgt
  simp [hft, hgt]

lemma realConvPow_congr_ae {k : ℕ} (hk : 2 ≤ k) {d₁ d₂ : E → ℝ}
    (hd : d₁ =ᵐ[volume] d₂) (x : E) :
    realConvPow k d₁ x = realConvPow k d₂ x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [Nat.add_comm 2 m]
  induction m generalizing x with
  | zero => exact convolution_congr_ae_real hd hd x
  | succ m ih =>
    change (realConvPow (m + 2) d₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] d₁) x =
      (realConvPow (m + 2) d₂ ⋆[ContinuousLinearMap.mul ℝ ℝ] d₂) x
    exact convolution_congr_ae_real
      (Eventually.of_forall fun y ↦ ih y) hd x

lemma support_convolution_real_subset (d₁ d₂ : E → ℝ) :
    Function.support (d₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] d₂) ⊆
      Function.support d₁ + Function.support d₂ := by
  intro x hx
  rw [Function.mem_support, convolution_def] at hx
  by_contra hnot
  have hzero : ∫ t : E, ((ContinuousLinearMap.mul ℝ ℝ) (d₁ t)) (d₂ (x - t)) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht1 : t ∈ Function.support d₁
    · have ht2 : x - t ∉ Function.support d₂ := fun hmem ↦
        hnot ⟨t, ht1, x - t, hmem, add_sub_cancel t x⟩
      simp [Function.notMem_support.mp ht2]
    · simp [Function.notMem_support.mp ht1]
  exact hx hzero

lemma support_realConvPow_subset {k : ℕ} (hk : 1 ≤ k) (d : E → ℝ) :
    Function.support (realConvPow k d) ⊆
      Nat.rec {(0 : E)} (fun _ acc ↦ acc + Function.support d) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction m with
  | zero =>
    intro x hx
    exact ⟨0, Set.mem_singleton 0, x, hx, zero_add x⟩
  | succ m ih =>
    have hsub := support_convolution_real_subset (realConvPow (m + 1) d) d
    refine hsub.trans ?_
    exact Set.add_subset_add_right ih

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma isBounded_add_set {A B : Set E} (hA : Bornology.IsBounded A)
    (hB : Bornology.IsBounded B) : Bornology.IsBounded (A + B) := by
  obtain ⟨R₁, hR₁⟩ := hA.subset_closedBall (0 : E)
  obtain ⟨R₂, hR₂⟩ := hB.subset_closedBall (0 : E)
  refine Metric.isBounded_iff_subset_closedBall (0 : E) |>.mpr ⟨max R₁ 0 + max R₂ 0, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have ha' : a ∈ Metric.closedBall (0 : E) R₁ := hR₁ ha
  have hb' : b ∈ Metric.closedBall (0 : E) R₂ := hR₂ hb
  rw [Metric.mem_closedBall, dist_zero_right] at ha' hb' ⊢
  calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    _ ≤ max R₁ 0 + max R₂ 0 :=
        add_le_add (ha'.trans (le_max_left R₁ 0)) (hb'.trans (le_max_left R₂ 0))

lemma isNonnegBoundedCompactFun_convolution {d₁ d₂ : E → ℝ}
    (hd₁ : IsNonnegBoundedCompactFun d₁) (hd₂ : IsNonnegBoundedCompactFun d₂) :
    IsNonnegBoundedCompactFun (d₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] d₂) := by
  obtain ⟨M₂, hM₂⟩ := hd₂.2.2.1
  obtain ⟨_, hnn, M, hM⟩ := integrable_bdd_nonneg_convolution_real
    (IsNonnegBoundedCompactFun.integrable hd₁) hd₁.2.1
    (IsNonnegBoundedCompactFun.integrable hd₂) hd₂.2.1 hM₂
  have hmeas : Measurable (d₁ ⋆[ContinuousLinearMap.mul ℝ ℝ] d₂) := by
    have hprod : Measurable (fun p : E × E ↦ d₁ p.2 * d₂ (p.1 - p.2)) :=
      (hd₁.1.comp measurable_snd).mul
        (hd₂.1.comp (measurable_fst.sub measurable_snd))
    exact hprod.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨hmeas, hnn, ⟨M, hM⟩, ?_⟩
  exact (isBounded_add_set hd₁.2.2.2 hd₂.2.2.2).subset (support_convolution_real_subset d₁ d₂)

lemma isNonnegBoundedCompactFun_realConvPow {k : ℕ} (hk : 1 ≤ k) {d : E → ℝ}
    (hd : IsNonnegBoundedCompactFun d) : IsNonnegBoundedCompactFun (realConvPow k d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction m with
  | zero => exact hd
  | succ m ih => exact isNonnegBoundedCompactFun_convolution ih hd

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma isNonnegBoundedCompactFun_neg {d : E → ℝ}
    (hd : IsNonnegBoundedCompactFun d) : IsNonnegBoundedCompactFun (fun η : E ↦ d (-η)) := by
  rcases hd with ⟨hmeas, hnn, ⟨M, hM⟩, hsupp⟩
  refine ⟨hmeas.comp measurable_neg, fun η ↦ hnn (-η), ⟨M, fun η ↦ hM (-η)⟩, ?_⟩
  obtain ⟨R, hR⟩ := hsupp.subset_closedBall (0 : E)
  refine Metric.isBounded_iff_subset_closedBall (0 : E) |>.mpr ⟨R, fun η hη ↦ ?_⟩
  have hmem : -η ∈ Metric.closedBall (0 : E) R := hR hη
  simpa [Metric.mem_closedBall, dist_zero_right] using hmem

end IteratedConvolution

section DualInfLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Lower bound `1 / ‖f‖ ≤ K_p(𝓕_p f)` for `p = 2j / (2j - 1)` (`j ≥ 2`) and `‖f‖ ≠ 0`
(Appendix A, proof of Theorem A.1, `main.tex:1617`). -/
lemma one_div_norm_le_euclideanDualInf {j : ℕ} (hj : 2 ≤ j)
    [Fact (1 ≤ specialExponent j)]
    (f : Lp ℂ (specialExponent j) (volume : Measure E)) (hf : ‖f‖ ≠ 0) :
    1 / ‖f‖ ≤
      euclideanDualInf (specialExponent j)
        (fourierTransformLp E (specialExponent j) (specialExponent_le_two hj) f) := by
  have hj1 : 1 ≤ j := by omega
  have hp1 : 1 < specialExponent j := one_lt_specialExponent hj
  have hp2 : specialExponent j ≤ 2 := specialExponent_le_two hj
  have hconj_eq : (specialExponent j).conjExponent = dualEvenExponent j :=
    conjExponent_specialExponent hj1
  have hconj : (specialExponent j).HolderConjugate (specialExponent j).conjExponent :=
    ENNReal.HolderConjugate.conjExponent hp1.le
  have hp_ne_top : specialExponent j ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hq_ne_top : (specialExponent j).conjExponent ≠ ∞ := conjExponent_ne_top_of_one_lt hp1
  set c : Lp ℂ (specialExponent j).conjExponent (volume : Measure E) :=
    fourierTransformLp E (specialExponent j) hp2 f
  have hc_ne : ‖c‖ ≠ 0 := fourierTransformLp_ne_zero_of_ne_zero hp2 hf
  have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
  refine le_csInf ((euclideanDualSet_nonempty hp1 hp2 hc_ne).image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [div_le_iff₀ hf_pos, mul_comm]
  obtain ⟨d, hd, _, hd_int, hw_ae⟩ := hw
  obtain ⟨c₀, hc₀_meas, hc₀_ae⟩ := (Lp.memLp c).aestronglyMeasurable
  have hc₀_m : Measurable c₀ := hc₀_meas.measurable
  let ε : E → ℂ := fun ξ ↦ if c₀ ξ = 0 then 1 else c₀ ξ / ((‖c₀ ξ‖ : ℝ) : ℂ)
  have hε_meas : Measurable ε := by
    refine Measurable.ite
      (hc₀_meas.measurableSet_eq_fun stronglyMeasurable_const) measurable_const ?_
    exact hc₀_m.div (Complex.continuous_ofReal.measurable.comp hc₀_m.norm)
  have hε_norm : ∀ ξ : E, ‖ε ξ‖ = 1 := by
    intro ξ
    dsimp only [ε]
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  let φ : E → ℂ := fun ξ ↦ ε ξ * (d ξ : ℂ)
  have hφ_meas : Measurable φ := hε_meas.mul (Complex.continuous_ofReal.measurable.comp hd.1)
  have hφ_norm : ∀ ξ : E, ‖φ ξ‖ = d ξ := by
    intro ξ
    dsimp only [φ]
    rw [norm_mul, hε_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (hd.2.1 ξ)]
  have hφ_int : Integrable φ (volume : Measure E) := by
    refine (IsNonnegBoundedCompactFun.integrable hd).mono' hφ_meas.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [hφ_norm]
  obtain ⟨M_d, hM_d⟩ := hd.2.2.1
  have hφ_bdd : ∀ ξ : E, ‖φ ξ‖ ≤ M_d := fun ξ ↦ (hφ_norm ξ).le.trans (hM_d ξ)
  obtain ⟨hinv_mem_2j, hinv_norm_le⟩ :=
    eLpNorm_fourierInv_le_of_norm_le hj1 hφ_int hφ_bdd hd (fun ξ ↦ (hφ_norm ξ).le)
  have hinv_mem_q : MemLp (𝓕⁻ φ) (specialExponent j).conjExponent (volume : Measure E) := by
    rw [MemLp, hconj_eq]; exact hinv_mem_2j
  let w' : Lp ℂ (specialExponent j).conjExponent (volume : Measure E) := hinv_mem_q.toLp _
  have hw'_ae : (w' : E → ℂ) =ᵐ[volume] 𝓕⁻ φ := hinv_mem_q.coeFn_toLp
  have h2le : 2 ≤ dualEvenExponent j := by
    rw [dualEvenExponent_def]; exact_mod_cast (show 2 ≤ 2 * j by omega)
  have hw'_norm_le : ‖w'‖ ≤ ‖w‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hw'_ae, eLpNorm_congr_ae hw_ae, hconj_eq]
    exact ENNReal.toReal_mono (IsNonnegBoundedCompactFun.memLp_fourierInv hd h2le).eLpNorm_ne_top
      hinv_norm_le
  have hparseval_w' : ∫ ξ : E, (c : E → ℂ) ξ * starRingEnd ℂ (φ ξ) =
      ∫ x : E, (f : E → ℂ) x * starRingEnd ℂ ((w' : E → ℂ) x) := by
    have hL1_cont : Continuous fun u : Lp ℂ (specialExponent j) volume ↦
        ∫ ξ : E, (fourierTransformLp E (specialExponent j) hp2 u : E → ℂ) ξ *
          starRingEnd ℂ (φ ξ) := by
      have hφ_conj_mem : MemLp (fun ξ : E ↦ starRingEnd ℂ (φ ξ)) (specialExponent j) volume := by
        have hm : AEStronglyMeasurable (fun ξ : E ↦ starRingEnd ℂ (φ ξ)) volume :=
          Complex.conjCLE.continuous.comp_aestronglyMeasurable hφ_meas.aestronglyMeasurable
        rw [MemLp, eLpNorm_congr_norm_ae hm
          (IsNonnegBoundedCompactFun.memLp_ofReal hd
            (q := specialExponent j)).aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ by
            rw [RCLike.norm_conj, hφ_norm, Complex.norm_real, Real.norm_of_nonneg (hd.2.1 ξ)])]
        exact (IsNonnegBoundedCompactFun.memLp_ofReal hd
          (q := specialExponent j)).eLpNorm_lt_top
      let L₁ : Lp ℂ (specialExponent j) volume →L[ℂ] ℂ :=
        LinearMap.mkContinuous
          { toFun := fun u ↦ ∫ ξ : E,
              (fourierTransformLp E (specialExponent j) hp2 u : E → ℂ) ξ * starRingEnd ℂ (φ ξ)
            map_add' := fun u v ↦ by
              have hu := (Lp.memLp (fourierTransformLp E (specialExponent j) hp2 u)).integrable_mul
                hφ_conj_mem
              have hv := (Lp.memLp (fourierTransformLp E (specialExponent j) hp2 v)).integrable_mul
                hφ_conj_mem
              have hadd : ∀ᵐ ξ : E,
                  (fourierTransformLp E (specialExponent j) hp2 (u + v) : E → ℂ) ξ *
                      starRingEnd ℂ (φ ξ) =
                    (fourierTransformLp E (specialExponent j) hp2 u : E → ℂ) ξ *
                        starRingEnd ℂ (φ ξ) +
                      (fourierTransformLp E (specialExponent j) hp2 v : E → ℂ) ξ *
                        starRingEnd ℂ (φ ξ) := by
                rw [map_add]
                filter_upwards [Lp.coeFn_add
                  (fourierTransformLp E (specialExponent j) hp2 u)
                  (fourierTransformLp E (specialExponent j) hp2 v)] with ξ hξ
                rw [hξ, Pi.add_apply, add_mul]
              rw [integral_congr_ae hadd]
              exact integral_add hu hv
            map_smul' := fun a u ↦ by
              rw [RingHom.id_apply]
              have hsm : ∀ᵐ ξ : E,
                  (fourierTransformLp E (specialExponent j) hp2 (a • u) : E → ℂ) ξ *
                      starRingEnd ℂ (φ ξ) =
                    a • ((fourierTransformLp E (specialExponent j) hp2 u : E → ℂ) ξ *
                      starRingEnd ℂ (φ ξ)) := by
                rw [map_smul]
                filter_upwards [Lp.coeFn_smul a
                  (fourierTransformLp E (specialExponent j) hp2 u)] with ξ hξ
                rw [hξ, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
              rw [integral_congr_ae hsm, integral_smul] }
          ‖hφ_conj_mem.toLp (fun ξ ↦ starRingEnd ℂ (φ ξ))‖
          fun u ↦ by
            calc ‖∫ ξ : E, (fourierTransformLp E (specialExponent j) hp2 u : E → ℂ) ξ *
                    starRingEnd ℂ (φ ξ)‖
                ≤ (eLpNorm (fourierTransformLp E (specialExponent j) hp2 u : E → ℂ)
                    (specialExponent j).conjExponent volume).toReal *
                  (eLpNorm (fun ξ ↦ starRingEnd ℂ (φ ξ)) (specialExponent j) volume).toReal :=
                    norm_integral_mul_le_norm_mul_norm hconj.symm hq_ne_top hp_ne_top
                      (Lp.memLp _) hφ_conj_mem
              _ = ‖fourierTransformLp E (specialExponent j) hp2 u‖ *
                    ‖hφ_conj_mem.toLp (fun ξ ↦ starRingEnd ℂ (φ ξ))‖ := by
                  rw [← Lp.norm_def,
                    ← eLpNorm_congr_ae hφ_conj_mem.coeFn_toLp, ← Lp.norm_def]
              _ ≤ ‖u‖ * ‖hφ_conj_mem.toLp (fun ξ ↦ starRingEnd ℂ (φ ξ))‖ := by
                  gcongr
                  exact ((ContinuousLinearMap.le_opNorm _ u).trans
                    (mul_le_mul_of_nonneg_right
                      (norm_fourierTransformLp_le (E := E) hp2) (norm_nonneg u))).trans_eq
                    (one_mul _)
              _ = ‖hφ_conj_mem.toLp (fun ξ ↦ starRingEnd ℂ (φ ξ))‖ * ‖u‖ := mul_comm _ _
      exact L₁.continuous
    have hw'_conj_mem :
        MemLp (fun x : E ↦ starRingEnd ℂ ((w' : E → ℂ) x))
          (specialExponent j).conjExponent volume := by
      have hm : AEStronglyMeasurable (fun x : E ↦ starRingEnd ℂ ((w' : E → ℂ) x)) volume :=
        Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.memLp w').aestronglyMeasurable
      rw [MemLp, eLpNorm_congr_norm_ae hm (Lp.memLp w').aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ RCLike.norm_conj _)]
      exact (Lp.memLp w').eLpNorm_lt_top
    let L₂ : Lp ℂ (specialExponent j) volume →L[ℂ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun u ↦ ∫ x : E, (u : E → ℂ) x * starRingEnd ℂ ((w' : E → ℂ) x)
          map_add' := fun u v ↦ by
            have hu := (Lp.memLp u).integrable_mul hw'_conj_mem
            have hv := (Lp.memLp v).integrable_mul hw'_conj_mem
            have hadd : ∀ᵐ x : E,
                (u + v : Lp ℂ (specialExponent j) volume) x * starRingEnd ℂ ((w' : E → ℂ) x) =
                  (u : E → ℂ) x * starRingEnd ℂ ((w' : E → ℂ) x) +
                    (v : E → ℂ) x * starRingEnd ℂ ((w' : E → ℂ) x) := by
              filter_upwards [Lp.coeFn_add u v] with x hx
              rw [hx, Pi.add_apply, add_mul]
            rw [integral_congr_ae hadd]
            exact integral_add hu hv
          map_smul' := fun a u ↦ by
            rw [RingHom.id_apply]
            have hsm : ∀ᵐ x : E,
                (a • u : Lp ℂ (specialExponent j) volume) x * starRingEnd ℂ ((w' : E → ℂ) x) =
                  a • ((u : E → ℂ) x * starRingEnd ℂ ((w' : E → ℂ) x)) := by
              filter_upwards [Lp.coeFn_smul a u] with x hx
              rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
            rw [integral_congr_ae hsm, integral_smul] }
        ‖w'‖
        fun u ↦ by
          calc ‖∫ x : E, (u : E → ℂ) x * starRingEnd ℂ ((w' : E → ℂ) x)‖
              ≤ (eLpNorm (u : E → ℂ) (specialExponent j) volume).toReal *
                  (eLpNorm (fun x : E ↦ starRingEnd ℂ ((w' : E → ℂ) x))
                    (specialExponent j).conjExponent volume).toReal :=
                  norm_integral_mul_le_norm_mul_norm hconj hp_ne_top hq_ne_top
                    (Lp.memLp u) hw'_conj_mem
            _ = ‖u‖ * ‖w'‖ := by
                rw [← Lp.norm_def,
                  eLpNorm_congr_norm_ae hw'_conj_mem.aestronglyMeasurable
                    (Lp.memLp w').aestronglyMeasurable
                    (Eventually.of_forall fun _ ↦ RCLike.norm_conj _),
                  ← Lp.norm_def]
            _ = ‖w'‖ * ‖u‖ := mul_comm _ _
    have hschwartz : ∀ ψ : 𝓢(E, ℂ),
        (∫ ξ : E, (fourierTransformLp E (specialExponent j) hp2
            (SchwartzMap.toLpCLM ℂ (E := E) ℂ (specialExponent j) volume ψ) : E → ℂ) ξ *
          starRingEnd ℂ (φ ξ)) =
        L₂ (SchwartzMap.toLpCLM ℂ (E := E) ℂ (specialExponent j) volume ψ) := by
      intro ψ
      dsimp only [L₂, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      have htoe := SchwartzMap.coeFn_toLp ψ (specialExponent j) (volume : Measure E)
      have hint_lhs : ∫ ξ : E, (fourierTransformLp E (specialExponent j) hp2
          (SchwartzMap.toLpCLM ℂ (E := E) ℂ (specialExponent j) volume ψ) : E → ℂ) ξ *
            starRingEnd ℂ (φ ξ) =
          ∫ ξ : E, (𝓕 ψ) ξ * starRingEnd ℂ (φ ξ) := by
        rw [SchwartzMap.toLpCLM_apply, fourierTransformLp_toLp_schwartz hp2 ψ]
        refine integral_congr_ae ?_
        filter_upwards [SchwartzMap.coeFn_toLp (𝓕 ψ) (specialExponent j).conjExponent
          (volume : Measure E)] with ξ hξ
        rw [hξ]
      have hint_rhs : ∫ x : E,
          (SchwartzMap.toLpCLM ℂ (E := E) ℂ (specialExponent j) volume ψ : E → ℂ) x *
            starRingEnd ℂ ((w' : E → ℂ) x) =
          ∫ x : E, (ψ : E → ℂ) x * starRingEnd ℂ (𝓕⁻ φ x) := by
        rw [SchwartzMap.toLpCLM_apply]
        refine integral_congr_ae ?_
        filter_upwards [htoe, hw'_ae] with x hx1 hx2
        rw [hx1, hx2]
      rw [hint_lhs, hint_rhs]
      have hL : Continuous fun p : E × E ↦ (innerₗ E) p.1 p.2 := by
        simp only [innerₗ_apply_apply]; fun_prop
      have hφ_conj_int : Integrable (fun ξ : E ↦ starRingEnd ℂ (φ ξ)) volume :=
        (IsNonnegBoundedCompactFun.integrable hd).mono'
          (Complex.conjCLE.continuous.comp_aestronglyMeasurable hφ_meas.aestronglyMeasurable)
          (Eventually.of_forall fun ξ ↦ by rw [RCLike.norm_conj, hφ_norm])
      have hfub := VectorFourier.integral_fourierIntegral_smul_eq_flip
        Real.continuous_fourierChar hL
        (ψ.integrable (μ := volume))
        hφ_conj_int
      rw [flip_innerₗ] at hfub
      have hconj_fourier : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E)
          (fun ξ : E ↦ starRingEnd ℂ (φ ξ)) = fun x : E ↦ starRingEnd ℂ (𝓕⁻ φ x) := by
        ext x
        rw [Real.fourierInv_eq]
        dsimp only [VectorFourier.fourierIntegral]
        simp only [innerₗ_apply_apply, Circle.smul_def, smul_eq_mul]
        rw [← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [Real.fourierChar_apply, Real.fourierChar_apply,
          map_mul (starRingEnd ℂ) (Complex.exp _), ← Complex.exp_conj]
        congr 2
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul,
          Complex.ofReal_neg]
        ring
      rw [hconj_fourier] at hfub
      exact hfub
    have hdense : DenseRange
        (SchwartzMap.toLpCLM ℂ (E := E) ℂ (specialExponent j) volume).toLinearMap :=
      SchwartzMap.denseRange_toLpCLM hp_ne_top
    exact congrFun (hdense.equalizer hL1_cont L₂.continuous (funext hschwartz)) f
  have hint_one : ∫ ξ : E, (c : E → ℂ) ξ * starRingEnd ℂ (φ ξ) = 1 := by
    have hae_eq : ∀ᵐ ξ : E, (c : E → ℂ) ξ * starRingEnd ℂ (φ ξ) =
        ((‖(c : E → ℂ) ξ‖ * d ξ : ℝ) : ℂ) := by
      filter_upwards [hc₀_ae] with ξ hξ
      rw [hξ]
      dsimp only [φ, ε]
      by_cases h0 : c₀ ξ = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, map_mul, Complex.conj_ofReal, map_div₀]
        rw [← mul_assoc, mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow, sq, mul_div_cancel_right₀ _
            (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)), Complex.ofReal_mul]
    rw [integral_congr_ae hae_eq]
    change ∫ ξ : E, RCLike.ofReal (‖(c : E → ℂ) ξ‖ * d ξ) = 1
    rw [integral_ofReal, hd_int]
    simp
  have hw'_conj_mem :
      MemLp (fun x : E ↦ starRingEnd ℂ ((w' : E → ℂ) x))
        (specialExponent j).conjExponent volume := by
    have hm : AEStronglyMeasurable (fun x : E ↦ starRingEnd ℂ ((w' : E → ℂ) x)) volume :=
      Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.memLp w').aestronglyMeasurable
    rw [MemLp, eLpNorm_congr_norm_ae hm (Lp.memLp w').aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ RCLike.norm_conj _)]
    exact (Lp.memLp w').eLpNorm_lt_top
  calc 1 = ‖(1 : ℂ)‖ := by simp
    _ = ‖∫ x : E, (f : E → ℂ) x * starRingEnd ℂ ((w' : E → ℂ) x)‖ := by
          rw [← hparseval_w', hint_one]
    _ ≤ (eLpNorm (f : E → ℂ) (specialExponent j) volume).toReal *
          (eLpNorm (fun x : E ↦ starRingEnd ℂ ((w' : E → ℂ) x))
            (specialExponent j).conjExponent volume).toReal :=
          norm_integral_mul_le_norm_mul_norm hconj hp_ne_top hq_ne_top
            (Lp.memLp f) hw'_conj_mem
    _ = ‖f‖ * ‖w'‖ := by
          rw [← Lp.norm_def,
            eLpNorm_congr_norm_ae hw'_conj_mem.aestronglyMeasurable
              (Lp.memLp w').aestronglyMeasurable
              (Eventually.of_forall fun _ ↦ RCLike.norm_conj _),
            ← Lp.norm_def]
    _ ≤ ‖f‖ * ‖w‖ := mul_le_mul_of_nonneg_left hw'_norm_le (norm_nonneg f)

end DualInfLowerBound

section MajorantPowerContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Continuity of `lpIntegerMajorantPowerLp hj : L^{2j}(E) → L^{2j/(2j-1)}(E)`
(Appendix A, proof of Theorem A.1, `main.tex:1617`). -/
lemma tendsto_lpIntegerMajorantPowerLp {j : ℕ} (hj : 2 ≤ j)
    [Fact (1 ≤ dualEvenExponent j)] [Fact (1 ≤ specialExponent j)]
    {u : ℕ → Lp ℂ (dualEvenExponent j) (volume : Measure E)}
    {h : Lp ℂ (dualEvenExponent j) (volume : Measure E)}
    (hu : Tendsto u atTop (𝓝 h)) :
    Tendsto (fun n : ℕ ↦ lpIntegerMajorantPowerLp hj (u n)) atTop
      (𝓝 (lpIntegerMajorantPowerLp hj h)) := by
  have hj1 : 1 ≤ j := by omega
  have hp_ne_zero : specialExponent j ≠ 0 := specialExponent_ne_zero hj1
  have hp_ne_top : specialExponent j ≠ ∞ := specialExponent_ne_top hj1
  set pR : ℝ := (specialExponent j).toReal
  have hp_real : pR = (2 * (j : ℝ)) / (2 * (j : ℝ) - 1) :=
    specialExponent_toReal hj1
  have hp_pos : 0 < pR := ENNReal.toReal_pos hp_ne_zero hp_ne_top
  have hq_ne_zero : dualEvenExponent j ≠ 0 := dualEvenExponent_ne_zero hj1
  have hq_ne_top : dualEvenExponent j ≠ ∞ := dualEvenExponent_ne_top j
  set qR : ℝ := (dualEvenExponent j).toReal
  have hq_real : qR = 2 * (j : ℝ) := by
    dsimp [qR]; rw [dualEvenExponent_def, ENNReal.toReal_natCast]; push_cast; ring
  have hq_pos : 0 < qR := ENNReal.toReal_pos hq_ne_zero hq_ne_top
  have hj_real_ge2 : (2 : ℝ) ≤ j := Nat.cast_le.mpr hj
  have h2j1_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
  have h2j2_pos : (0 : ℝ) < 2 * (j : ℝ) - 2 := by linarith
  set r₁ : ℝ≥0∞ := ENNReal.ofReal ((2 * (j : ℝ) - 1) / (2 * (j : ℝ) - 2))
  set r₂ : ℝ≥0∞ := ENNReal.ofReal (2 * (j : ℝ) - 1)
  have hr₁_real : r₁.toReal = (2 * (j : ℝ) - 1) / (2 * (j : ℝ) - 2) :=
    ENNReal.toReal_ofReal (by positivity)
  have hr₂_real : r₂.toReal = 2 * (j : ℝ) - 1 :=
    ENNReal.toReal_ofReal h2j1_pos.le
  have hr₁_ne_top : r₁ ≠ ∞ := ENNReal.ofReal_ne_top
  have hr₂_ne_top : r₂ ≠ ∞ := ENNReal.ofReal_ne_top
  have hr₁_pos : 0 < r₁.toReal := by rw [hr₁_real]; positivity
  have hr₂_pos : 0 < r₂.toReal := by rw [hr₂_real]; exact h2j1_pos
  have hr_conj : r₁.HolderConjugate r₂ := by
    rw [ENNReal.holderConjugate_iff,
      ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_inv_of_pos h2j1_pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_one]
    congr 1
    field_simp [h2j1_pos.ne', h2j2_pos.ne']
    ring
  have hstep : ∀ g₁ g₂ : Lp ℂ (dualEvenExponent j) (volume : Measure E),
      ‖lpIntegerMajorantPowerLp hj g₁ - lpIntegerMajorantPowerLp hj g₂‖ ≤
        (2 * (j : ℝ) - 1) * (‖g₁‖ ^ (2 * j - 2) + ‖g₂‖ ^ (2 * j - 2)) * ‖g₁ - g₂‖ := by
    intro g₁ g₂
    have hae_sub : ((lpIntegerMajorantPowerLp hj g₁ - lpIntegerMajorantPowerLp hj g₂ :
        Lp ℂ (specialExponent j) volume) : E → ℂ) =ᵐ[volume]
        fun x : E ↦ lpIntegerMajorantPower j ((g₁ : E → ℂ) x) -
          lpIntegerMajorantPower j ((g₂ : E → ℂ) x) := by
      filter_upwards [Lp.coeFn_sub (lpIntegerMajorantPowerLp hj g₁)
          (lpIntegerMajorantPowerLp hj g₂),
        coeFn_lpIntegerMajorantPowerLp hj g₁,
        coeFn_lpIntegerMajorantPowerLp hj g₂] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    let A : E → ℝ := fun x : E ↦ ‖(g₁ : E → ℂ) x‖ ^ (2 * j - 2) + ‖(g₂ : E → ℂ) x‖ ^ (2 * j - 2)
    let B : E → ℝ := fun x : E ↦ ‖(g₁ : E → ℂ) x - (g₂ : E → ℂ) x‖
    have hA_meas : AEStronglyMeasurable A (volume : Measure E) :=
      ((Lp.memLp g₁).aestronglyMeasurable.norm.pow _).add
        ((Lp.memLp g₂).aestronglyMeasurable.norm.pow _)
    have hB_meas : AEStronglyMeasurable B (volume : Measure E) :=
      ((Lp.memLp g₁).aestronglyMeasurable.sub (Lp.memLp g₂).aestronglyMeasurable).norm
    have hAp_mem : MemLp (fun x : E ↦ ((A x ^ pR : ℝ) : ℂ)) r₁ (volume : Measure E) := by
      have hm : AEStronglyMeasurable (fun x : E ↦ ((A x ^ pR : ℝ) : ℂ)) volume :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hA_meas.aemeasurable.pow_const pR).aestronglyMeasurable
      rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        hr_conj.ne_zero hr₁_ne_top hm]
      have hpow_le : ∀ x : E, ‖((A x ^ pR : ℝ) : ℂ)‖ₑ ^ r₁.toReal ≤
          ENNReal.ofReal ((2 : ℝ) ^ (2 * (j : ℝ) - 1)) *
            (‖(g₁ : E → ℂ) x‖ₑ ^ qR + ‖(g₂ : E → ℂ) x‖ₑ ^ qR) := by
        intro x
        have hAnn : 0 ≤ A x := by dsimp [A]; positivity
        rw [← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hAnn _),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hAnn _) hr₁_pos.le,
          ← ofReal_norm, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le,
          ← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg (norm_nonneg _) _),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.rpow_mul hAnn]
        have hexp : pR * r₁.toReal = 2 * (j : ℝ) / (2 * (j : ℝ) - 2) := by
          rw [hp_real, hr₁_real]; field_simp [h2j1_pos.ne', h2j2_pos.ne']
        have h2j2_cast : ((2 * j - 2 : ℕ) : ℝ) = 2 * (j : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ 2 * j)]
          push_cast
          ring
        set M : ℝ := max (‖(g₁ : E → ℂ) x‖ ^ (2 * j - 2)) (‖(g₂ : E → ℂ) x‖ ^ (2 * j - 2))
        have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
        have hA_le_2M : A x ≤ 2 * M := by
          dsimp [A, M]
          linarith [le_max_left (‖(g₁ : E → ℂ) x‖ ^ (2 * j - 2)) (‖(g₂ : E → ℂ) x‖ ^ (2 * j - 2)),
            le_max_right (‖(g₁ : E → ℂ) x‖ ^ (2 * j - 2)) (‖(g₂ : E → ℂ) x‖ ^ (2 * j - 2))]
        calc (A x) ^ (pR * r₁.toReal)
            ≤ (2 * M) ^ (2 * (j : ℝ) / (2 * (j : ℝ) - 2)) := by
              rw [hexp]; exact Real.rpow_le_rpow hAnn hA_le_2M (by positivity)
          _ = (2 : ℝ) ^ (2 * (j : ℝ) / (2 * (j : ℝ) - 2)) *
                M ^ (2 * (j : ℝ) / (2 * (j : ℝ) - 2)) :=
              Real.mul_rpow (by positivity) hM_nn
          _ ≤ (2 : ℝ) ^ (2 * (j : ℝ) - 1) *
                (‖(g₁ : E → ℂ) x‖ ^ qR + ‖(g₂ : E → ℂ) x‖ ^ qR) := by
              have h2_le : (2 : ℝ) ^ (2 * (j : ℝ) / (2 * (j : ℝ) - 2)) ≤
                  (2 : ℝ) ^ (2 * (j : ℝ) - 1) := by
                refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                rw [div_le_iff₀ h2j2_pos]
                nlinarith
              have hM_le : M ^ (2 * (j : ℝ) / (2 * (j : ℝ) - 2)) ≤
                  ‖(g₁ : E → ℂ) x‖ ^ qR + ‖(g₂ : E → ℂ) x‖ ^ qR := by
                rcases le_total (‖(g₁ : E → ℂ) x‖ ^ (2 * j - 2))
                    (‖(g₂ : E → ℂ) x‖ ^ (2 * j - 2)) with hle12 | hle21
                · dsimp only [M]
                  rw [max_eq_right hle12, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
                    h2j2_cast, mul_div_cancel₀ _ h2j2_pos.ne', ← hq_real]
                  exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
                · dsimp only [M]
                  rw [max_eq_left hle21, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
                    h2j2_cast, mul_div_cancel₀ _ h2j2_pos.ne', ← hq_real]
                  exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
              exact mul_le_mul h2_le hM_le (Real.rpow_nonneg hM_nn _) (by positivity)
      have hlt1 : (∫⁻ x : E, ‖(g₁ : E → ℂ) x‖ₑ ^ qR) < ∞ :=
        (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq_ne_zero hq_ne_top
          (Lp.memLp g₁).aestronglyMeasurable).mp (Lp.memLp g₁).eLpNorm_lt_top
      have hlt2 : (∫⁻ x : E, ‖(g₂ : E → ℂ) x‖ₑ ^ qR) < ∞ :=
        (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq_ne_zero hq_ne_top
          (Lp.memLp g₂).aestronglyMeasurable).mp (Lp.memLp g₂).eLpNorm_lt_top
      calc ∫⁻ x : E, ‖((A x ^ pR : ℝ) : ℂ)‖ₑ ^ r₁.toReal
          ≤ ∫⁻ x : E, ENNReal.ofReal ((2 : ℝ) ^ (2 * (j : ℝ) - 1)) *
              (‖(g₁ : E → ℂ) x‖ₑ ^ qR + ‖(g₂ : E → ℂ) x‖ₑ ^ qR) := lintegral_mono hpow_le
        _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * (j : ℝ) - 1)) *
              ((∫⁻ x : E, ‖(g₁ : E → ℂ) x‖ₑ ^ qR) +
                (∫⁻ x : E, ‖(g₂ : E → ℂ) x‖ₑ ^ qR)) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_add_left' (((Lp.memLp g₁).aestronglyMeasurable.eNorm).pow_const _)]
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hlt1, hlt2⟩)
    have hBp_mem : MemLp (fun x : E ↦ ((B x ^ pR : ℝ) : ℂ)) r₂ (volume : Measure E) := by
      have hm : AEStronglyMeasurable (fun x : E ↦ ((B x ^ pR : ℝ) : ℂ)) volume :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hB_meas.aemeasurable.pow_const pR).aestronglyMeasurable
      rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        hr_conj.symm.ne_zero hr₂_ne_top hm]
      have hpow_eq : ∀ x : E, ‖((B x ^ pR : ℝ) : ℂ)‖ₑ ^ r₂.toReal =
          ‖(g₁ : E → ℂ) x - (g₂ : E → ℂ) x‖ₑ ^ qR := by
        intro x
        have hBnn : 0 ≤ B x := norm_nonneg _
        rw [← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hBnn _),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hBnn _) hr₂_pos.le,
          ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
        congr 1
        rw [← Real.rpow_mul hBnn, hp_real, hr₂_real, hq_real,
          div_mul_cancel₀ _ h2j1_pos.ne']
      simp_rw [hpow_eq]
      have hdiff_mem : MemLp (fun x : E ↦ (g₁ : E → ℂ) x - (g₂ : E → ℂ) x)
          (dualEvenExponent j) volume :=
        (Lp.memLp g₁).sub (Lp.memLp g₂)
      exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq_ne_zero hq_ne_top
        hdiff_mem.aestronglyMeasurable).mp hdiff_mem.eLpNorm_lt_top
    have hholder := norm_integral_mul_le_norm_mul_norm hr_conj hr₁_ne_top hr₂_ne_top hAp_mem hBp_mem
    have hA_r1_norm : (eLpNorm (fun x : E ↦ ((A x ^ pR : ℝ) : ℂ)) r₁ volume).toReal ≤
        (‖g₁‖ ^ (2 * j - 2) + ‖g₂‖ ^ (2 * j - 2)) ^ pR := by
      have h1 := congrArg ENNReal.toReal
        (hAp_mem.eLpNorm_eq_integral_rpow_norm hr_conj.ne_zero hr₁_ne_top)
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
        ← one_div] at h1
      rw [h1]
      have h2j2_cast : ((2 * j - 2 : ℕ) : ℝ) = 2 * (j : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * j)]
        push_cast
        ring
      have hnorm1 : (∫ x : E, ‖(g₁ : E → ℂ) x‖ ^ qR) ^ ((2 * (j : ℝ) - 2) / (2 * (j : ℝ))) =
          ‖g₁‖ ^ (2 * j - 2) := by
        have h := congrArg ENNReal.toReal
          ((Lp.memLp g₁).eLpNorm_eq_integral_rpow_norm hq_ne_zero hq_ne_top)
        rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
          ← Lp.norm_def] at h
        calc (∫ x : E, ‖(g₁ : E → ℂ) x‖ ^ qR) ^ ((2 * (j : ℝ) - 2) / (2 * (j : ℝ)))
            = ((∫ x : E, ‖(g₁ : E → ℂ) x‖ ^ qR) ^ qR⁻¹) ^ (2 * (j : ℝ) - 2) := by
              rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), hq_real, div_eq_inv_mul,
                mul_comm]
          _ = ‖g₁‖ ^ (2 * j - 2) := by rw [← h, ← h2j2_cast, Real.rpow_natCast]
      have hnorm2 : (∫ x : E, ‖(g₂ : E → ℂ) x‖ ^ qR) ^ ((2 * (j : ℝ) - 2) / (2 * (j : ℝ))) =
          ‖g₂‖ ^ (2 * j - 2) := by
        have h := congrArg ENNReal.toReal
          ((Lp.memLp g₂).eLpNorm_eq_integral_rpow_norm hq_ne_zero hq_ne_top)
        rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
          ← Lp.norm_def] at h
        calc (∫ x : E, ‖(g₂ : E → ℂ) x‖ ^ qR) ^ ((2 * (j : ℝ) - 2) / (2 * (j : ℝ)))
            = ((∫ x : E, ‖(g₂ : E → ℂ) x‖ ^ qR) ^ qR⁻¹) ^ (2 * (j : ℝ) - 2) := by
              rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), hq_real, div_eq_inv_mul,
                mul_comm]
          _ = ‖g₂‖ ^ (2 * j - 2) := by rw [← h, ← h2j2_cast, Real.rpow_natCast]
      have hp_int_eq : (∫ x : E, ‖((A x ^ pR : ℝ) : ℂ)‖ ^ r₁.toReal) =
          ∫ x : E, A x ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 2)) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hAnn : 0 ≤ A x := by dsimp [A]; positivity
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hAnn _),
          ← Real.rpow_mul hAnn, hp_real, hr₁_real]
        congr 1
        field_simp [h2j1_pos.ne', h2j2_pos.ne']
      rw [hp_int_eq]
      set s : ℝ≥0∞ := ENNReal.ofReal ((2 * (j : ℝ)) / (2 * (j : ℝ) - 2))
      have hs_real : s.toReal = (2 * (j : ℝ)) / (2 * (j : ℝ) - 2) :=
        ENNReal.toReal_ofReal (by positivity)
      have hs_ge1 : 1 ≤ s := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ h2j2_pos]; linarith)
      have hs_ne_zero : s ≠ 0 := (zero_lt_one.trans_le hs_ge1).ne'
      have hs_ne_top : s ≠ ∞ := ENNReal.ofReal_ne_top
      let fA₁ : E → ℂ := fun x : E ↦ ((‖(g₁ : E → ℂ) x‖ ^ (2 * j - 2) : ℝ) : ℂ)
      let fA₂ : E → ℂ := fun x : E ↦ ((‖(g₂ : E → ℂ) x‖ ^ (2 * j - 2) : ℝ) : ℂ)
      have hfA₁_mem : MemLp fA₁ s (volume : Measure E) := by
        have hm : AEStronglyMeasurable fA₁ volume :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable
            ((Lp.memLp g₁).aestronglyMeasurable.norm.pow _)
        rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hs_ne_zero hs_ne_top hm]
        have hpt : ∀ x : E, ‖fA₁ x‖ₑ ^ s.toReal = ‖(g₁ : E → ℂ) x‖ₑ ^ qR := by
          intro x
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by rw [hs_real]; positivity),
            ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), hs_real, h2j2_cast,
            mul_div_cancel₀ _ h2j2_pos.ne', ← hq_real]
        simp_rw [hpt]
        exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq_ne_zero hq_ne_top
          (Lp.memLp g₁).aestronglyMeasurable).mp (Lp.memLp g₁).eLpNorm_lt_top
      have hfA₂_mem : MemLp fA₂ s (volume : Measure E) := by
        have hm : AEStronglyMeasurable fA₂ volume :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable
            ((Lp.memLp g₂).aestronglyMeasurable.norm.pow _)
        rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hs_ne_zero hs_ne_top hm]
        have hpt : ∀ x : E, ‖fA₂ x‖ₑ ^ s.toReal = ‖(g₂ : E → ℂ) x‖ₑ ^ qR := by
          intro x
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by rw [hs_real]; positivity),
            ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), hs_real, h2j2_cast,
            mul_div_cancel₀ _ h2j2_pos.ne', ← hq_real]
        simp_rw [hpt]
        exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq_ne_zero hq_ne_top
          (Lp.memLp g₂).aestronglyMeasurable).mp (Lp.memLp g₂).eLpNorm_lt_top
      have hmink := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfA₁_mem.eLpNorm_ne_top,
        hfA₂_mem.eLpNorm_ne_top⟩) (eLpNorm_add_le hs_ge1)
      rw [ENNReal.toReal_add hfA₁_mem.eLpNorm_ne_top hfA₂_mem.eLpNorm_ne_top] at hmink
      have hsum_eq : eLpNorm (fA₁ + fA₂) s volume =
          eLpNorm (fun x : E ↦ ((A x : ℝ) : ℂ)) s volume := by
        refine eLpNorm_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp [fA₁, fA₂, A]
      rw [hsum_eq] at hmink
      have hfA_sum_mem : MemLp (fun x : E ↦ ((A x : ℝ) : ℂ)) s volume := by
        have h1 := hfA₁_mem.add hfA₂_mem
        rw [MemLp] at h1 ⊢
        rwa [← hsum_eq]
      have hsA := congrArg ENNReal.toReal
        (hfA_sum_mem.eLpNorm_eq_integral_rpow_norm hs_ne_zero hs_ne_top)
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
        ← one_div] at hsA
      have hsA1 := congrArg ENNReal.toReal
        (hfA₁_mem.eLpNorm_eq_integral_rpow_norm hs_ne_zero hs_ne_top)
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
        ← one_div] at hsA1
      have hsA2 := congrArg ENNReal.toReal
        (hfA₂_mem.eLpNorm_eq_integral_rpow_norm hs_ne_zero hs_ne_top)
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
        ← one_div] at hsA2
      have hA_le_norms : (∫ x : E, A x ^ s.toReal) ^ (1 / s.toReal) ≤
          ‖g₁‖ ^ (2 * j - 2) + ‖g₂‖ ^ (2 * j - 2) := by
        have hstep1 : (∫ x : E, A x ^ s.toReal) ^ (1 / s.toReal) ≤
            (∫ x : E, ‖fA₁ x‖ ^ s.toReal) ^ (1 / s.toReal) +
              (∫ x : E, ‖fA₂ x‖ ^ s.toReal) ^ (1 / s.toReal) := by
          have hA_eq : (∫ x : E, A x ^ s.toReal) ^ (1 / s.toReal) =
              (∫ x : E, ‖((A x : ℝ) : ℂ)‖ ^ s.toReal) ^ (1 / s.toReal) := by
            congr 1
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            have hAnn : 0 ≤ A x := by dsimp [A]; positivity
            rw [Complex.norm_real, Real.norm_of_nonneg hAnn]
          rw [hA_eq, ← hsA, ← hsA1, ← hsA2]
          exact hmink
        have hfA1_eq : (∫ x : E, ‖fA₁ x‖ ^ s.toReal) ^ (1 / s.toReal) = ‖g₁‖ ^ (2 * j - 2) := by
          rw [hs_real, one_div_div, ← hnorm1]
          congr 2
          ext x
          dsimp only [fA₁]
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
            ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), h2j2_cast,
            mul_div_cancel₀ _ h2j2_pos.ne', ← hq_real]
        have hfA2_eq : (∫ x : E, ‖fA₂ x‖ ^ s.toReal) ^ (1 / s.toReal) = ‖g₂‖ ^ (2 * j - 2) := by
          rw [hs_real, one_div_div, ← hnorm2]
          congr 2
          ext x
          dsimp only [fA₂]
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
            ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), h2j2_cast,
            mul_div_cancel₀ _ h2j2_pos.ne', ← hq_real]
        linarith
      have hpower_rel : (1 / s.toReal) * pR = 1 / r₁.toReal := by
        rw [hs_real, hp_real, hr₁_real]
        field_simp [h2j1_pos.ne', h2j2_pos.ne']
      calc (∫ x : E, A x ^ (2 * (j : ℝ) / (2 * (j : ℝ) - 2))) ^ (1 / r₁.toReal)
          = ((∫ x : E, A x ^ s.toReal) ^ (1 / s.toReal)) ^ pR := by
              rw [← hs_real, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), hpower_rel]
        _ ≤ (‖g₁‖ ^ (2 * j - 2) + ‖g₂‖ ^ (2 * j - 2)) ^ pR :=
              Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
                hA_le_norms hp_pos.le
    have hB_r2_norm : (eLpNorm (fun x : E ↦ ((B x ^ pR : ℝ) : ℂ)) r₂ volume).toReal =
        ‖g₁ - g₂‖ ^ pR := by
      have h1 := congrArg ENNReal.toReal
        (hBp_mem.eLpNorm_eq_integral_rpow_norm hr_conj.symm.ne_zero hr₂_ne_top)
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
        ← one_div] at h1
      rw [h1]
      have hdiff_norm : (∫ x : E, ‖(g₁ : E → ℂ) x - (g₂ : E → ℂ) x‖ ^ qR) ^ (1 / qR) =
          ‖g₁ - g₂‖ := by
        have h := congrArg ENNReal.toReal
          (((Lp.memLp g₁).sub (Lp.memLp g₂)).eLpNorm_eq_integral_rpow_norm hq_ne_zero hq_ne_top)
        rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
          ← one_div] at h
        rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub g₁ g₂)]
        exact h.symm
      have hB_int_eq : (∫ x : E, ‖((B x ^ pR : ℝ) : ℂ)‖ ^ r₂.toReal) =
          ∫ x : E, ‖(g₁ : E → ℂ) x - (g₂ : E → ℂ) x‖ ^ qR := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hBnn : 0 ≤ B x := norm_nonneg _
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hBnn _),
          ← Real.rpow_mul hBnn, hp_real, hr₂_real, hq_real, div_mul_cancel₀ _ h2j1_pos.ne']
      rw [hB_int_eq, ← hdiff_norm, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
      congr 1
      rw [hq_real, hr₂_real, hp_real]
      field_simp [h2j1_pos.ne']
    have hLp_pow : ‖lpIntegerMajorantPowerLp hj g₁ - lpIntegerMajorantPowerLp hj g₂‖ ^ pR ≤
        ((2 * (j : ℝ) - 1) * (‖g₁‖ ^ (2 * j - 2) + ‖g₂‖ ^ (2 * j - 2)) * ‖g₁ - g₂‖) ^ pR := by
      have hnorm_p := congrArg ENNReal.toReal
        ((Lp.memLp (lpIntegerMajorantPowerLp hj g₁ -
          lpIntegerMajorantPowerLp hj g₂)).eLpNorm_eq_integral_rpow_norm
          hp_ne_zero hp_ne_top)
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
        ← Lp.norm_def] at hnorm_p
      have hpow_eq : ‖lpIntegerMajorantPowerLp hj g₁ - lpIntegerMajorantPowerLp hj g₂‖ ^ pR =
          ∫ x : E, ‖((lpIntegerMajorantPowerLp hj g₁ - lpIntegerMajorantPowerLp hj g₂ :
            Lp ℂ (specialExponent j) volume) : E → ℂ) x‖ ^ pR := by
        rw [hnorm_p, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
          inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
      rw [hpow_eq]
      have hint_lhs : Integrable (fun x : E ↦
          ‖((lpIntegerMajorantPowerLp hj g₁ - lpIntegerMajorantPowerLp hj g₂ :
            Lp ℂ (specialExponent j) volume) : E → ℂ) x‖ ^ pR) volume :=
        (Lp.memLp (lpIntegerMajorantPowerLp hj g₁ -
          lpIntegerMajorantPowerLp hj g₂)).integrable_norm_rpow hp_ne_zero hp_ne_top
      have hint_rhs : Integrable (fun x : E ↦
          ((2 * (j : ℝ) - 1) ^ pR) * (A x ^ pR * B x ^ pR)) volume := by
        have hm := hAp_mem.integrable_mul hBp_mem
        have hre := Complex.reCLM.integrable_comp
          (hm.const_mul (((2 * (j : ℝ) - 1) ^ pR : ℝ) : ℂ))
        refine hre.congr (Eventually.of_forall fun x ↦ ?_)
        dsimp only [Function.comp_apply, Pi.mul_apply]
        simp
      calc ∫ x : E, ‖((lpIntegerMajorantPowerLp hj g₁ - lpIntegerMajorantPowerLp hj g₂ :
              Lp ℂ (specialExponent j) volume) : E → ℂ) x‖ ^ pR
          ≤ ∫ x : E, ((2 * (j : ℝ) - 1) ^ pR) * (A x ^ pR * B x ^ pR) := by
              refine integral_mono_ae hint_lhs hint_rhs ?_
              filter_upwards [hae_sub] with x hx
              rw [hx, ← Real.mul_rpow (by positivity) (by positivity),
                ← Real.mul_rpow (by positivity) (by positivity)]
              refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
              have hpt := norm_lpIntegerMajorantPower_sub_le hj ((g₁ : E → ℂ) x) ((g₂ : E → ℂ) x)
              simpa only [A, B, mul_assoc] using hpt
        _ = ((2 * (j : ℝ) - 1) ^ pR) * ∫ x : E, A x ^ pR * B x ^ pR :=
              integral_const_mul _ _
        _ ≤ ((2 * (j : ℝ) - 1) ^ pR) *
              ((‖g₁‖ ^ (2 * j - 2) + ‖g₂‖ ^ (2 * j - 2)) ^ pR * ‖g₁ - g₂‖ ^ pR) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hint_real : ∫ x : E, A x ^ pR * B x ^ pR =
                  ‖∫ x : E, ((A x ^ pR : ℝ) : ℂ) * ((B x ^ pR : ℝ) : ℂ)‖ := by
                have hnonneg : 0 ≤ ∫ x : E, A x ^ pR * B x ^ pR :=
                  integral_nonneg fun x ↦ by dsimp [A, B]; positivity
                rw [← Complex.norm_of_nonneg hnonneg]
                congr 1
                change RCLike.ofReal (∫ x : E, A x ^ pR * B x ^ pR) =
                  ∫ x : E, RCLike.ofReal (A x ^ pR) * RCLike.ofReal (B x ^ pR)
                simp_rw [← map_mul, integral_ofReal]
              rw [hint_real]
              exact hholder.trans (mul_le_mul_of_nonneg_right hA_r1_norm (by positivity) |>.trans_eq
                (by rw [hB_r2_norm]))
        _ = ((2 * (j : ℝ) - 1) * (‖g₁‖ ^ (2 * j - 2) + ‖g₂‖ ^ (2 * j - 2)) * ‖g₁ - g₂‖) ^ pR := by
              rw [← Real.mul_rpow (by positivity) (by positivity),
                ← Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp_pos).mp hLp_pow
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hu 1 zero_lt_one
  set M₀ : ℝ := (2 * (j : ℝ) - 1) * ((‖h‖ + 1) ^ (2 * j - 2) + ‖h‖ ^ (2 * j - 2)) + 1
  have hM₀_pos : 0 < M₀ := by positivity
  obtain ⟨N₁, hN₁⟩ := hu (ε / M₀) (div_pos hε hM₀_pos)
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  have hn0 : dist (u n) h < 1 := hN₀ n (le_of_max_le_left hn)
  have hn1 : dist (u n) h < ε / M₀ := hN₁ n (le_of_max_le_right hn)
  have hun_le : ‖u n‖ ≤ ‖h‖ + 1 := by
    have hsub := norm_sub_norm_le (u n) h
    rw [← dist_eq_norm] at hsub
    linarith
  rw [dist_eq_norm] at hn1 ⊢
  calc ‖lpIntegerMajorantPowerLp hj (u n) - lpIntegerMajorantPowerLp hj h‖
      ≤ (2 * (j : ℝ) - 1) * (‖u n‖ ^ (2 * j - 2) + ‖h‖ ^ (2 * j - 2)) * ‖u n - h‖ :=
          hstep (u n) h
    _ ≤ M₀ * ‖u n - h‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hpow_le : ‖u n‖ ^ (2 * j - 2) ≤ (‖h‖ + 1) ^ (2 * j - 2) :=
            pow_le_pow_left₀ (norm_nonneg _) hun_le _
          dsimp [M₀]
          nlinarith
    _ < M₀ * (ε / M₀) := mul_lt_mul_of_pos_left hn1 hM₀_pos
    _ = ε := mul_div_cancel₀ ε hM₀_pos.ne'

end MajorantPowerContinuity

end Papers.arxiv_2105_11642
