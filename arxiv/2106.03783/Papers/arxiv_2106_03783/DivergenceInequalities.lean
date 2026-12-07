module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Federici, Ryota Tomioka, Patrick
   Forré, "An Information-theoretic Approach to Distribution Shifts", arXiv:2106.03783 (v2),
   https://arxiv.org/abs/2106.03783. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.KullbackLeibler.JensenShannonMetric
public import PaperLib.InformationTheory.VajdaPinsker.ReversePinsker
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Divergence Ratio and Pinsker-Type Latent Error Bounds (`arXiv:2106.03783v2`)

This module formalizes Appendix B.4 (`Sason2016`, `Gilardoni2010`, `Binette2019`) of Federici,
Tomioka, and Forré, *"An Information-theoretic Approach to Distribution Shifts"*
(`arXiv:2106.03783v2`), including disproofs of the literal statement discrepancies and their
sharp repaired theorems under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_03783.literalSasonF`, `Papers.arxiv_2106_03783.literalSasonG`,
  `Papers.arxiv_2106_03783.literalSasonK`, `Papers.arxiv_2106_03783.literalSasonSup`,
  `Papers.arxiv_2106_03783.appendix_b4_sason_literal_counterexample`: Case-1 refutation of the
  literal Sason–Verdú ratio inequality in Appendix B.4.1.
* `Papers.arxiv_2106_03783.normSasonF`, `Papers.arxiv_2106_03783.normSasonG`,
  `Papers.arxiv_2106_03783.normSasonK`,
  `Papers.arxiv_2106_03783.tendsto_normSasonK_nhdsNE_one`,
  `Papers.arxiv_2106_03783.sason_verdu_kl_le_mul_jensenShannonDiv`,
  `Papers.arxiv_2106_03783.sason_verdu_kl_le_mul_jensenShannonDiv_fintype`: normalized
  $f$-divergence generators ($k_{\mathrm{norm}}(1) = 4$) and sharp Sason–Verdú KL upper bound.
* `Papers.arxiv_2106_03783.jsdGen`, `Papers.arxiv_2106_03783.hasDerivAt_jsdGen`,
  `Papers.arxiv_2106_03783.hasDerivAt_deriv_jsdGen`,
  `Papers.arxiv_2106_03783.jsdGen_second_deriv_at_one`,
  `Papers.arxiv_2106_03783.appendix_b4_gilardoni_literal_counterexample`,
  `Papers.arxiv_2106_03783.appendix_b4_binette_literal_counterexample`: exact second derivative
  $f''(1) = 1/4$ (vs. $4$) and disproofs of the literal Gilardoni and Binette bounds.
* `Papers.arxiv_2106_03783.tvDist_le_sqrt_eight_mul_jensenShannonDiv`,
  `Papers.arxiv_2106_03783.probTvDist_le_sqrt_two_mul_jensenShannonDiv`,
  `Papers.arxiv_2106_03783.inv_sqrt_two_mul_probTvDist_le_sqrt_jensenShannonDiv`,
  `Papers.arxiv_2106_03783.klDiv_le_ofReal_sqrt_two_mul_binetteConst_mul_sqrt_jensenShannonDiv`,
  `Papers.arxiv_2106_03783.klDiv_le_ofReal_sqrt_two_mul_binetteConst_fintype`: sharp repaired
  Gilardoni–Pinsker and Binette–Gilardoni bounds.

## Source correspondence

* Appendix B.4.1 (`sections/neurips/appendix.tex:142-162`): Sason–Verdú ratio bound.
* Appendix B.4.2 (`sections/neurips/appendix.tex:163-183`): Gilardoni–Binette Pinsker bounds.

## Formalization notes

* Case-1 discrepancies in Appendix B.4.1 (`appendix.tex:146-162`) and Appendix B.4.2
  (`appendix.tex:167, 181`): refuted by `appendix_b4_sason_literal_counterexample`,
  `jsdGen_second_deriv_at_one`, `appendix_b4_gilardoni_literal_counterexample`, and
  `appendix_b4_binette_literal_counterexample`; repaired by
  `sason_verdu_kl_le_mul_jensenShannonDiv`, `probTvDist_le_sqrt_two_mul_jensenShannonDiv`, and
  `klDiv_le_ofReal_sqrt_two_mul_binetteConst_mul_sqrt_jensenShannonDiv`. See
  `## Formalization Notes` in `README.md`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_03783

/-! ### Appendix B.4.1 (`Sason2016` ratio of $f$-divergences) -/

section AppendixB4SasonVerdu

private lemma bernoulliBool_apply (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (bernoulliMeasure true false p).real {true} = (p : ℝ) ∧
    (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) ∧
    (∀ y : Bool, bernoulliMeasure true false p {y} ≠ 0) := by
  have ht : (bernoulliMeasure true false p).real {true} = (p : ℝ) :=
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      (by simp) (by simp)
  have hf : (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
    bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) (by simp)
  refine ⟨ht, hf, fun y h0 ↦ ?_⟩
  have h0r : (bernoulliMeasure true false p).real {y} = 0 := by
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  cases y <;> linarith

/-- Literal generator $f(r) = r \log r$ from Appendix B.4.1 (`appendix.tex:160`). -/
def literalSasonF (r : ℝ) : ℝ := r * Real.log r

/-- Definitional unfolding of `literalSasonF`. -/
theorem literalSasonF_def (r : ℝ) : literalSasonF r = r * Real.log r := by rfl

/-- Literal generator $g(r) = \frac{1}{2}[r \log r - (r + 1)\log\frac{r + 1}{2}]$
from Appendix B.4.1 (`appendix.tex:161`). -/
def literalSasonG (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (r * Real.log r - (r + 1) * Real.log ((r + 1) / 2))

/-- Definitional unfolding of `literalSasonG`. -/
theorem literalSasonG_def (r : ℝ) :
    literalSasonG r = (1 / 2 : ℝ) * (r * Real.log r - (r + 1) * Real.log ((r + 1) / 2)) := by
  rfl

/-- Literal ratio $k(r)$ from Appendix B.4.1 (`appendix.tex:154-156`), with $k(1) = 1$. -/
def literalSasonK (r : ℝ) : ℝ :=
  if r = 1 then 1 else literalSasonF r / literalSasonG r

/-- Definitional unfolding of `literalSasonK`. -/
theorem literalSasonK_def (r : ℝ) :
    literalSasonK r = if r = 1 then 1 else literalSasonF r / literalSasonG r := by rfl

/-- Literal supremum $K(P, Q) = \sup_y k(P(y) / Q(y))$ on a finite nonempty space
(`appendix.tex:150`). -/
def literalSasonSup {β : Type*} [Fintype β] [Nonempty β] [MeasurableSpace β]
    (P Q : Measure β) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun y ↦ literalSasonK (P.real {y} / Q.real {y})

/-- Definitional unfolding of `literalSasonSup`. -/
theorem literalSasonSup_def {β : Type*} [Fintype β] [Nonempty β] [MeasurableSpace β]
    (P Q : Measure β) :
    literalSasonSup P Q =
      Finset.univ.sup' Finset.univ_nonempty fun y ↦ literalSasonK (P.real {y} / Q.real {y}) := by
  rfl

/-- Normalized nonnegative KL divergence generator `klFun r = r log r + 1 - r`. -/
def normSasonF (r : ℝ) : ℝ := klFun r

/-- Definitional unfolding of `normSasonF`. -/
theorem normSasonF_def (r : ℝ) : normSasonF r = klFun r := by rfl

/-- Normalized nonnegative JSD generator $g(r) = \frac{1}{2} K_{\mathrm{JS}}(r, 1)$. -/
def normSasonG (r : ℝ) : ℝ := (1 / 2 : ℝ) * jsKernel r 1

/-- Definitional unfolding of `normSasonG`. -/
theorem normSasonG_def (r : ℝ) : normSasonG r = (1 / 2 : ℝ) * jsKernel r 1 := by rfl

/-- For `0 ≤ r`, `normSasonG r` coincides with `literalSasonG r`. -/
theorem normSasonG_eq_literalSasonG {r : ℝ} (hr : 0 ≤ r) :
    normSasonG r = literalSasonG r := by
  rw [normSasonG_def, literalSasonG_def, jsKernel_def]
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Real.log_inv]
  · have hr1 : 0 < r + 1 := by linarith
    have hr2 : 0 < (r + 1) / 2 := by linarith
    rw [show 2 * r / (r + 1) = r / ((r + 1) / 2) by field_simp,
      show 2 * 1 / (r + 1) = ((r + 1) / 2)⁻¹ by field_simp,
      Real.log_div hr_pos.ne' hr2.ne', Real.log_inv]
    ring

/-- Nonnegativity of `normSasonF` for `0 ≤ r`. -/
theorem normSasonF_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ normSasonF r := klFun_nonneg hr

/-- Nonnegativity of `normSasonG` for `0 ≤ r`. -/
theorem normSasonG_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ normSasonG r := by
  rw [normSasonG_def]; exact mul_nonneg (by norm_num) (jsKernel_nonneg hr zero_le_one)

/-- Strict positivity of `normSasonG` for `0 ≤ r` and `r ≠ 1`. -/
theorem normSasonG_pos {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≠ 1) : 0 < normSasonG r := by
  refine lt_of_le_of_ne (normSasonG_nonneg hr) fun h0 ↦ hr1 ?_
  rw [normSasonG_def, eq_comm, mul_eq_zero, or_iff_right (by norm_num)] at h0
  exact (jsKernel_eq_zero_iff hr zero_le_one).1 h0

/-- Normalized Sason–Verdú ratio $k_{\mathrm{norm}}(r) = \mathrm{klFun}(r) / g(r)$ with continuous
extension $k_{\mathrm{norm}}(1) = f''(1) / g''(1) = 4$. -/
def normSasonK (r : ℝ) : ℝ :=
  if r = 1 then 4 else normSasonF r / normSasonG r

/-- Definitional unfolding of `normSasonK`. -/
theorem normSasonK_def (r : ℝ) :
    normSasonK r = if r = 1 then 4 else normSasonF r / normSasonG r := by rfl

/-- Nonnegativity of `normSasonK` for `0 ≤ r`. -/
theorem normSasonK_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ normSasonK r := by
  rw [normSasonK_def]; split_ifs
  · norm_num
  · exact div_nonneg (normSasonF_nonneg hr) (normSasonG_nonneg hr)

/-- Continuous endpoint value of `normSasonK` at `r = 0`: `normSasonK 0 = 2 / Real.log 2`. -/
theorem normSasonK_zero : normSasonK 0 = 2 / Real.log 2 := by
  rw [normSasonK_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
    normSasonF_def, klFun_zero, normSasonG_eq_literalSasonG le_rfl, literalSasonG_def]
  simp only [zero_mul, zero_add, one_mul, zero_sub, one_div, Real.log_inv]
  field_simp

/-- **Counterexample to the literal Sason–Verdú inequality in Appendix B.4.1**
(`appendix.tex:146-162`): taking $P = \mathrm{Ber}(3/4)$ and $Q = \mathrm{Ber}(1/8)$ on `Bool`,
$P \ll Q$, $K_{\mathrm{lit}}(P, Q) > 2$, and $\mathrm{JSD}(P, Q) \le \log 2 < \mathrm{KL}(P \Vert Q)
< K_{\mathrm{lit}}(P, Q) \, \mathrm{KL}(P \Vert Q)$. -/
theorem appendix_b4_sason_literal_counterexample :
    ∃ (P Q : Measure Bool), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≪ Q ∧
      2 < literalSasonSup P Q ∧
      jensenShannonDiv P Q < klDiv P Q ∧
      jensenShannonDiv P Q < ENNReal.ofReal (literalSasonSup P Q) * klDiv P Q ∧
      (jensenShannonDiv P Q).toReal < literalSasonSup P Q * (klDiv P Q).toReal := by
  let P : Measure Bool := bernoulliMeasure true false ⟨3 / 4, by norm_num, by norm_num⟩
  let Q : Measure Bool := bernoulliMeasure true false ⟨1 / 8, by norm_num, by norm_num⟩
  obtain ⟨hPt, hPf_raw, _⟩ := bernoulliBool_apply ⟨3 / 4, by norm_num, by norm_num⟩
    (by norm_num) (by norm_num)
  obtain ⟨hQt, hQf_raw, hQ_pos⟩ := bernoulliBool_apply ⟨1 / 8, by norm_num, by norm_num⟩
    (by norm_num) (by norm_num)
  have hPf : P.real {false} = 1 / 4 := by dsimp [P]; rw [hPf_raw]; norm_num
  have hQf : Q.real {false} = 7 / 8 := by dsimp [Q]; rw [hQf_raw]; norm_num
  have hPQ : P ≪ Q := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hQ_pos
  have hk6 : 2 < literalSasonK 6 := by
    rw [literalSasonK_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num), literalSasonF_def]
    have hg_pos : 0 < literalSasonG 6 := by
      rw [← normSasonG_eq_literalSasonG (by norm_num)]
      exact normSasonG_pos (by norm_num) (by norm_num)
    have hg_lt : literalSasonG 6 < (1 / 2 : ℝ) * (6 * Real.log 6) := by
      rw [literalSasonG_def]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < (6 + 1) / 2)]
    rw [lt_div_iff₀ hg_pos]; linarith
  have hK_gt : 2 < literalSasonSup P Q := by
    refine lt_of_lt_of_le hk6 ?_
    rw [literalSasonSup_def,
      show (6 : ℝ) = P.real {true} / Q.real {true} by dsimp [P, Q]; rw [hPt, hQt]; norm_num]
    exact Finset.le_sup' (fun y : Bool ↦ literalSasonK (P.real {y} / Q.real {y}))
      (Finset.mem_univ true)
  have hkl_eq : klDiv P Q = ENNReal.ofReal ((1 / 4 : ℝ) * Real.log (432 / 7)) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hQ_pos, probReal_univ, probReal_univ,
      add_sub_cancel_right, Fintype.sum_bool, hPt, hPf, hQt, hQf]
    congr 1; dsimp
    rw [show (3 / 4 : ℝ) / (1 / 8) = 6 by norm_num,
      show (1 / 4 : ℝ) / (7 / 8) = 2 / 7 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (432 : ℝ) = 6 ^ (3 : ℕ) * 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Nat.cast_ofNat]
    ring
  have hlog_gt : Real.log 2 < (1 / 4 : ℝ) * Real.log (432 / 7) := by
    have hlog := Real.log_lt_log (by norm_num) (show (16 : ℝ) < 432 / 7 by norm_num)
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at hlog; linarith
  have hlt_kl : jensenShannonDiv P Q < klDiv P Q := by
    refine lt_of_le_of_lt jensenShannonDiv_le_ofReal_log_two ?_
    rw [hkl_eq, ENNReal.ofReal_lt_ofReal_iff (lt_trans (Real.log_pos (by norm_num)) hlog_gt)]
    exact hlog_gt
  have hkl_top : klDiv P Q ≠ ∞ := by rw [hkl_eq]; exact ENNReal.ofReal_ne_top
  have hlt_mul : jensenShannonDiv P Q < ENNReal.ofReal (literalSasonSup P Q) * klDiv P Q := by
    refine lt_of_lt_of_le hlt_kl ?_
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (literalSasonSup P Q) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    calc klDiv P Q = 1 * klDiv P Q := (one_mul _).symm
      _ ≤ ENNReal.ofReal (literalSasonSup P Q) * klDiv P Q := by gcongr
  have hlt_real :
      (jensenShannonDiv P Q).toReal < literalSasonSup P Q * (klDiv P Q).toReal := by
    have hr := ENNReal.toReal_strict_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl_top) hlt_mul
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hr
  exact ⟨P, Q, inferInstance, inferInstance, hPQ, hK_gt, hlt_kl, hlt_mul, hlt_real⟩

/-- Integral representation of `jensenShannonDiv P Q` for `P ≪ Q` via `normSasonG`:
$(D_{\mathrm{JS}}(P, Q)).\mathrm{toReal} = \int g_{\mathrm{norm}}(dP/dQ)\,dQ$. -/
theorem toReal_jensenShannonDiv_eq_integral_normSasonG {β : Type*} [MeasurableSpace β]
    (P Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    Integrable (fun y ↦ normSasonG (P.rnDeriv Q y).toReal) Q ∧
      (jensenShannonDiv P Q).toReal = ∫ y, normSasonG (P.rnDeriv Q y).toReal ∂Q := by
  have hint0 : Integrable (fun y ↦ jsKernel (P.rnDeriv Q y).toReal (Q.rnDeriv Q y).toReal) Q :=
    integrable_jsKernel_rnDeriv P Q Q
  have hae : (fun y ↦ normSasonG (P.rnDeriv Q y).toReal) =ᵐ[Q]
      fun y ↦ (1 / 2 : ℝ) * jsKernel (P.rnDeriv Q y).toReal (Q.rnDeriv Q y).toReal := by
    filter_upwards [Q.rnDeriv_self] with y hy
    rw [normSasonG_def, hy, ENNReal.toReal_one]
  refine ⟨(hint0.const_mul (1 / 2 : ℝ)).congr hae.symm, ?_⟩
  have h2 := two_mul_toReal_jensenShannonDiv_eq_integral hPQ Measure.AbsolutelyContinuous.rfl
  rw [integral_congr_ae hae, integral_const_mul]; linarith

/-- **Repaired Sason–Verdú ratio inequality**: for probability measures `P ≪ Q`, if
`normSasonK (P.rnDeriv Q y).toReal ≤ C` holds `Q`-almost everywhere, then
$\mathrm{KL}(P \Vert Q) \le C \, D_{\mathrm{JS}}(P, Q)$. -/
theorem sason_verdu_kl_le_mul_jensenShannonDiv {β : Type*} [MeasurableSpace β]
    (P Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    {C : ℝ} (hbound : ∀ᵐ y ∂Q, normSasonK (P.rnDeriv Q y).toReal ≤ C) :
    klDiv P Q ≤ ENNReal.ofReal C * jensenShannonDiv P Q := by
  classical
  have hC : 0 ≤ C := by
    obtain ⟨y, hy⟩ := hbound.exists
    exact (normSasonK_nonneg ENNReal.toReal_nonneg).trans hy
  obtain ⟨hint_g, hjs_eq⟩ := toReal_jensenShannonDiv_eq_integral_normSasonG P Q hPQ
  have hae_le : ∀ᵐ y ∂Q,
      normSasonF (P.rnDeriv Q y).toReal ≤ C * normSasonG (P.rnDeriv Q y).toReal := by
    filter_upwards [hbound] with y hy
    set r := (P.rnDeriv Q y).toReal
    by_cases hr1 : r = 1
    · simp [normSasonF_def, normSasonG_def, hr1, klFun_one]
    · have hg_pos : 0 < normSasonG r := normSasonG_pos ENNReal.toReal_nonneg hr1
      rwa [normSasonK_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr1, div_le_iff₀ hg_pos] at hy
  have hint_f : Integrable (fun y ↦ klFun (P.rnDeriv Q y).toReal) Q := by
    refine (hint_g.const_mul C).mono'
      (stronglyMeasurable_klFun.comp_measurable
        (P.measurable_rnDeriv Q).ennreal_toReal).aestronglyMeasurable ?_
    filter_upwards [hae_le] with y hy
    rw [Real.norm_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg)]; exact hy
  have hkl_int : Integrable (llr P Q) P := (integrable_klFun_rnDeriv_iff hPQ).1 hint_f
  rw [klDiv_eq_integral_klFun, ite_eq_left_iff.mpr fun h ↦ (h ⟨hPQ, hkl_int⟩).elim,
    ← ENNReal.ofReal_toReal jensenShannonDiv_ne_top, ← ENNReal.ofReal_mul hC]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hjs_eq, ← integral_const_mul]
  exact integral_mono_ae hint_f (hint_g.const_mul C) hae_le

/-- **Finite-space Sason–Verdú ratio inequality**: on a finite nonempty measurable space with
full-support reference measure `Q`, letting $K := \max_y k_{\mathrm{norm}}(P(y) / Q(y))$,
$0 \le K$ and $\mathrm{KL}(P \Vert Q) \le K \, D_{\mathrm{JS}}(P, Q)$. -/
theorem sason_verdu_kl_le_mul_jensenShannonDiv_fintype {β : Type*} [Fintype β] [Nonempty β]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (P Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQ : ∀ y : β, Q {y} ≠ 0) :
    let K := Finset.univ.sup' Finset.univ_nonempty fun y ↦ normSasonK (P.real {y} / Q.real {y})
    0 ≤ K ∧ klDiv P Q ≤ ENNReal.ofReal K * jensenShannonDiv P Q := by
  intro K
  have hPQ : P ≪ Q := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hQ
  obtain ⟨y₀, _⟩ := Finset.univ_nonempty (α := β)
  have hK_nn : 0 ≤ K :=
    (normSasonK_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)).trans
      (Finset.le_sup' (fun y : β ↦ normSasonK (P.real {y} / Q.real {y})) (Finset.mem_univ y₀))
  refine ⟨hK_nn, sason_verdu_kl_le_mul_jensenShannonDiv P Q hPQ (ae_of_all _ fun y ↦ ?_)⟩
  rw [Measure.rnDeriv_eq_measure_singleton_div (hQ y) (measure_ne_top Q _), ENNReal.toReal_div]
  exact Finset.le_sup' (fun x : β ↦ normSasonK (P.real {x} / Q.real {x})) (Finset.mem_univ y)

end AppendixB4SasonVerdu

/-! ### Appendix B.4.2 (`Gilardoni2010` and `Binette2019` Pinsker bounds) -/

section AppendixB4Pinsker

/-- JSD generator $f(t) = \frac{1}{2}\bigl[(t+1)\log\frac{2}{t+1} + t \log t\bigr]$ from
Appendix B.4.2 (`appendix.tex:169`). -/
def jsdGen (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((t + 1) * Real.log (2 / (t + 1)) + t * Real.log t)

/-- Definitional unfolding of `jsdGen`. -/
theorem jsdGen_def (t : ℝ) :
    jsdGen t = (1 / 2 : ℝ) * ((t + 1) * Real.log (2 / (t + 1)) + t * Real.log t) := by rfl

/-- First derivative of `jsdGen` on `(0, ∞)`:
$f'(t) = \frac{1}{2}\bigl(\log t - \log \frac{t + 1}{2}\bigr)$. -/
theorem hasDerivAt_jsdGen {t : ℝ} (ht : 0 < t) :
    HasDerivAt jsdGen ((1 / 2 : ℝ) * (Real.log t - Real.log ((t + 1) / 2))) t := by
  have ht1 : t + 1 ≠ 0 := by linarith
  have hd_t1 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 t := by simpa using (hasDerivAt_id t).add_const 1
  have hd_div : HasDerivAt (fun x : ℝ ↦ 2 / (x + 1)) (-(2 * 1) / (t + 1) ^ 2) t := by
    convert (hasDerivAt_const t 2).div hd_t1 ht1 using 1; ring
  have hd_sum : HasDerivAt jsdGen ((1 / 2 : ℝ) * (1 * Real.log (2 / (t + 1)) +
      (t + 1) * ((-(2 * 1) / (t + 1) ^ 2) / (2 / (t + 1))) + (Real.log t + 1))) t := by
    convert ((hd_t1.mul (hd_div.log (div_ne_zero two_ne_zero ht1))).add
      (hasDerivAt_mul_log ht.ne')).const_mul (1 / 2 : ℝ) using 1
    ext x; simp [jsdGen_def]
  refine hd_sum.congr_deriv ?_
  have hcancel : (t + 1) * ((-(2 * 1) / (t + 1) ^ 2) / (2 / (t + 1))) = -1 := by field_simp
  have hlog : Real.log (2 / (t + 1)) = -Real.log ((t + 1) / 2) := by
    rw [← Real.log_inv, inv_div]
  rw [hcancel, one_mul, hlog]; ring

private lemma jsdGen_deriv_eq_nhds {t : ℝ} (ht : 0 < t) :
    deriv jsdGen =ᶠ[nhds t]
      fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.log x - Real.log ((x + 1) / 2)) := by
  filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx; exact (hasDerivAt_jsdGen hx).deriv

/-- Second derivative of `jsdGen` on `(0, ∞)`:
$f''(t) = \frac{1}{2 t (t + 1)}$. -/
theorem hasDerivAt_deriv_jsdGen {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv jsdGen) (1 / (2 * t * (t + 1))) t := by
  have ht1 : (t + 1) / 2 ≠ 0 := by linarith
  have hd_half : HasDerivAt (fun x : ℝ ↦ (x + 1) / 2) (1 / 2) t := by
    simpa using ((hasDerivAt_id t).add_const 1).div_const 2
  have hd_rhs : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.log x - Real.log ((x + 1) / 2)))
      ((1 / 2 : ℝ) * (t⁻¹ - (1 / 2 : ℝ) / ((t + 1) / 2))) t :=
    ((Real.hasDerivAt_log ht.ne').sub (hd_half.log ht1)).const_mul (1 / 2 : ℝ)
  refine (hd_rhs.congr_of_eventuallyEq (jsdGen_deriv_eq_nhds ht)).congr_deriv ?_
  have hne1 : t ≠ 0 := ht.ne'
  have hne2 : t + 1 ≠ 0 := by linarith
  field_simp; ring

/-- Exact evaluation $f''(1) = 1/4$ (refuting $f''(1) = 4$ in Appendix B.4.2,
`appendix.tex:167`). -/
theorem jsdGen_second_deriv_at_one : deriv (deriv jsdGen) 1 = 1 / 4 := by
  rw [(hasDerivAt_deriv_jsdGen zero_lt_one).deriv]; norm_num

/-- Continuous extension $\lim_{r \to 1} k_{\mathrm{norm}}(r) = f''(1)/g''(1) = 4$ (justifying
`normSasonK 1 = 4` vs. the source text's `literalSasonK 1 = 1`). -/
theorem tendsto_normSasonK_nhdsNE_one :
    Filter.Tendsto normSasonK (nhdsWithin 1 {1}ᶜ) (nhds 4) := by
  have hIoo : Set.Ioo (0 : ℝ) 2 ∈ nhds 1 := isOpen_Ioo.mem_nhds (by norm_num)
  have hIoo_ne : Set.Ioo (0 : ℝ) 2 ∈ nhdsWithin (1 : ℝ) {1}ᶜ := nhdsWithin_le_nhds hIoo
  let d1 : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (Real.log x - Real.log ((x + 1) / 2))
  have hdf1 : ∀ᶠ r in nhdsWithin (1 : ℝ) {1}ᶜ, HasDerivAt klFun (Real.log r) r :=
    Filter.Eventually.mono hIoo_ne fun _ hr ↦ hasDerivAt_klFun hr.1.ne'
  have hdg1 : ∀ᶠ r in nhdsWithin (1 : ℝ) {1}ᶜ, HasDerivAt jsdGen (d1 r) r :=
    Filter.Eventually.mono hIoo_ne fun _ hr ↦ hasDerivAt_jsdGen hr.1
  have hg1_ne : ∀ᶠ r in nhdsWithin (1 : ℝ) {1}ᶜ, d1 r ≠ 0 := by
    refine eventually_nhdsWithin_iff.2 (Filter.Eventually.mono hIoo fun r hr hr1 ↦ ?_)
    have hr1' : r ≠ 1 := hr1
    refine mul_ne_zero (by norm_num) (sub_ne_zero.mpr fun hlog ↦ hr1' ?_)
    have hlog' := congrArg Real.exp hlog
    rw [Real.exp_log hr.1, Real.exp_log (by linarith [hr.1])] at hlog'; linarith
  have hdiv1 : Filter.Tendsto (fun r : ℝ ↦ Real.log r / d1 r) (nhdsWithin 1 {1}ᶜ) (nhds 4) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ r⁻¹ / (1 / (2 * r * (r + 1)))) 1 :=
      (continuousAt_id.inv₀ one_ne_zero).div
        (continuousAt_const.div ((continuousAt_const.mul continuousAt_id).mul
          (continuousAt_id.add continuousAt_const)) (by norm_num)) (by norm_num)
    exact HasDerivAt.lhopital_zero_nhdsNE
      (Filter.Eventually.mono hIoo_ne fun _ hr ↦ Real.hasDerivAt_log hr.1.ne')
      (Filter.Eventually.mono hIoo_ne fun _ hr ↦
        (hasDerivAt_deriv_jsdGen hr.1).congr_of_eventuallyEq (jsdGen_deriv_eq_nhds hr.1).symm)
      (Filter.Eventually.mono hIoo_ne fun r hr ↦
        have hr0 : 0 < r := hr.1; div_ne_zero one_ne_zero (by positivity))
      (((Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
        (congrArg nhds Real.log_one))
      ((((hasDerivAt_deriv_jsdGen zero_lt_one).congr_of_eventuallyEq
        (jsdGen_deriv_eq_nhds zero_lt_one).symm).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (congrArg nhds (by
          show (1 / 2 : ℝ) * (Real.log 1 - Real.log ((1 + 1) / 2)) = 0; norm_num)))
      ((hcont.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (congrArg nhds (by norm_num)))
  refine (HasDerivAt.lhopital_zero_nhdsNE hdf1 hdg1 hg1_ne
    ((continuous_klFun.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq
      (congrArg nhds klFun_one))
    (((hasDerivAt_jsdGen zero_lt_one).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (congrArg nhds (by rw [jsdGen_def]; norm_num)))
    hdiv1).congr' ?_
  filter_upwards [hIoo_ne, self_mem_nhdsWithin] with r hr hr1
  have hr1' : r ≠ 1 := hr1
  have hjs_eq : jsdGen r = normSasonG r := by
    rw [normSasonG_eq_literalSasonG hr.1.le, literalSasonG_def, jsdGen_def,
      show Real.log (2 / (r + 1)) = -Real.log ((r + 1) / 2) by rw [← Real.log_inv, inv_div]]
    ring
  rw [normSasonK_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr1', normSasonF_def, hjs_eq]

/-- **Counterexample to the literal Gilardoni–Pinsker bound in Appendix B.4.2**
(`appendix.tex:167`): taking `P = Measure.dirac false` and `Q = Measure.dirac true` on `Bool`,
`probTvDist P Q = 1`, `tvDist P Q = 2`, `jensenShannonDiv P Q = ENNReal.ofReal (Real.log 2)`, and
$\sqrt{\mathrm{JSD}(P, Q)} < \sqrt{2}\,D_{\mathrm{TV}}(P, Q)$ for both `probTvDist` and `tvDist`. -/
theorem appendix_b4_gilardoni_literal_counterexample :
    ∃ (P Q : Measure Bool), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      ProbabilityTheory.probTvDist P Q = 1 ∧ tvDist P Q = 2 ∧
      jensenShannonDiv P Q = ENNReal.ofReal (Real.log 2) ∧
      Real.sqrt (jensenShannonDiv P Q).toReal <
        Real.sqrt 2 * ProbabilityTheory.probTvDist P Q ∧
      Real.sqrt (jensenShannonDiv P Q).toReal < Real.sqrt 2 * tvDist P Q := by
  let P : Measure Bool := Measure.dirac false
  let Q : Measure Bool := Measure.dirac true
  have hprob_tv : ProbabilityTheory.probTvDist P Q = 1 := by
    rw [probTvDist_dirac_left]; simp [Q, measureReal_def]
  have htv : tvDist P Q = 2 := by rw [probTvDist_def] at hprob_tv; linarith
  have hjs : jensenShannonDiv P Q = ENNReal.ofReal (Real.log 2) :=
    jensenShannonDiv_dirac_of_ne Bool.false_ne_true
  have hlt1 : Real.sqrt (jensenShannonDiv P Q).toReal <
      Real.sqrt 2 * ProbabilityTheory.probTvDist P Q := by
    rw [hjs, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num)), hprob_tv, mul_one]
    exact Real.sqrt_lt_sqrt (Real.log_nonneg (by norm_num))
      (lt_of_le_of_lt (Real.log_le_sub_one_of_pos two_pos) (by norm_num))
  have hlt2 : Real.sqrt (jensenShannonDiv P Q).toReal < Real.sqrt 2 * tvDist P Q := by
    nlinarith [Real.sqrt_pos.mpr two_pos]
  exact ⟨P, Q, inferInstance, inferInstance, hprob_tv, htv, hjs, hlt1, hlt2⟩

/-- **Counterexample to the literal Binette–Gilardoni bound in Appendix B.4.2**
(`appendix.tex:181`): taking $P = \mathrm{Ber}(1/4)$ and $Q = \mathrm{Ber}(3/4)$ on `Bool` with
$m = 1/3$ and $M = 3$, $m \le \frac{dP}{dQ} \le M$ everywhere, $\mathrm{binetteConst}(1/3, 3) =
\log 3$, $\mathrm{KL}(P \Vert Q) = \frac{1}{2}\log 3$, $\mathrm{JSD}(P, Q) = \frac{3}{4}\log 3 -
\log 2$, and $\frac{1}{\sqrt{2}}\,\mathrm{binetteConst}(m, M)\,\sqrt{\mathrm{JSD}(P, Q)} <
\mathrm{KL}(P \Vert Q)$. -/
theorem appendix_b4_binette_literal_counterexample :
    ∃ (P Q : Measure Bool), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≪ Q ∧
      (∀ y : Bool, (P.rnDeriv Q y).toReal ∈ Set.Icc (1 / 3 : ℝ) 3) ∧
      klDiv P Q = ENNReal.ofReal ((1 / 2 : ℝ) * Real.log 3) ∧
      jensenShannonDiv P Q = ENNReal.ofReal ((3 / 4 : ℝ) * Real.log 3 - Real.log 2) ∧
      binetteConst (1 / 3 : ℝ) 3 = Real.log 3 ∧
      (1 / Real.sqrt 2) * binetteConst (1 / 3 : ℝ) 3 *
          Real.sqrt (jensenShannonDiv P Q).toReal < (klDiv P Q).toReal := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 4, by norm_num, by norm_num⟩
  let Q : Measure Bool := bernoulliMeasure true false ⟨3 / 4, by norm_num, by norm_num⟩
  obtain ⟨hPt, hPf_raw, _⟩ := bernoulliBool_apply ⟨1 / 4, by norm_num, by norm_num⟩
    (by norm_num) (by norm_num)
  obtain ⟨hQt, hQf_raw, hQ_pos⟩ := bernoulliBool_apply ⟨3 / 4, by norm_num, by norm_num⟩
    (by norm_num) (by norm_num)
  have hPf : P.real {false} = 3 / 4 := by dsimp [P]; rw [hPf_raw]; norm_num
  have hQf : Q.real {false} = 1 / 4 := by dsimp [Q]; rw [hQf_raw]; norm_num
  have hPQ : P ≪ Q := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hQ_pos
  have hrn : ∀ y : Bool, (P.rnDeriv Q y).toReal ∈ Set.Icc (1 / 3 : ℝ) 3 := fun y ↦ by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hQ_pos y) (measure_ne_top Q _),
      ENNReal.toReal_div]
    change P.real {y} / Q.real {y} ∈ Set.Icc (1 / 3 : ℝ) 3
    dsimp [P, Q] at hPt hQt ⊢
    cases y <;> [rw [hPf, hQf]; rw [hPt, hQt]] <;> norm_num
  have hkl_eq : klDiv P Q = ENNReal.ofReal ((1 / 2 : ℝ) * Real.log 3) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hQ_pos, probReal_univ, probReal_univ,
      add_sub_cancel_right, Fintype.sum_bool]
    dsimp [P, Q] at hPt hQt ⊢; rw [hPt, hPf, hQt, hQf]
    congr 1
    rw [show (1 / 4 : ℝ) / (3 / 4) = 3⁻¹ by norm_num,
      show (3 / 4 : ℝ) / (1 / 4) = 3 by norm_num, Real.log_inv]; ring
  let Mmid : Measure Bool := (2⁻¹ : ℝ≥0) • P + (2⁻¹ : ℝ≥0) • Q
  have hMmid_real (y : Bool) : Mmid.real {y} = 1 / 2 := by
    rw [measureReal_def]; dsimp [Mmid]
    rw [add_apply, smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul,
      smul_eq_mul, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
        (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    dsimp [P, Q] at hPt hQt ⊢
    cases y <;> [rw [hPf, hQf]; rw [hPt, hQt]] <;> norm_num
  have hMmid_pos (y : Bool) : Mmid {y} ≠ 0 := fun h0 ↦ by
    have h := hMmid_real y; rw [measureReal_def, h0, ENNReal.toReal_zero] at h; norm_num at h
  have hMmid_univ : Mmid.real Set.univ = 1 := by
    rw [← Finset.coe_univ, ← sum_measureReal_singleton, Fintype.sum_bool, hMmid_real, hMmid_real]
    norm_num
  have hkl_half (μ : Measure Bool) [IsProbabilityMeasure μ]
      (hμ : (μ.real {true} = 1 / 4 ∧ μ.real {false} = 3 / 4) ∨
            (μ.real {true} = 3 / 4 ∧ μ.real {false} = 1 / 4)) :
      klDiv μ Mmid = ENNReal.ofReal ((3 / 4 : ℝ) * Real.log 3 - Real.log 2) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hMmid_pos, hMmid_univ, probReal_univ,
      add_sub_cancel_right, Fintype.sum_bool, hMmid_real, hMmid_real]
    congr 1
    rcases hμ with ⟨ht, hf⟩ | ⟨ht, hf⟩ <;>
    · rw [ht, hf, show (1 / 4 : ℝ) / (1 / 2) = 2⁻¹ by norm_num,
        show (3 / 4 : ℝ) / (1 / 2) = 3 / 2 by norm_num, Real.log_inv,
        Real.log_div (by norm_num) two_ne_zero]; ring
  have hkl_P_M := hkl_half P (Or.inl ⟨hPt, hPf⟩)
  have hkl_Q_M := hkl_half Q (Or.inr ⟨hQt, hQf⟩)
  have hjs_eq : jensenShannonDiv P Q = ENNReal.ofReal ((3 / 4 : ℝ) * Real.log 3 - Real.log 2) := by
    rw [jensenShannonDiv_def]
    change ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv P Mmid + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv Q Mmid = _
    rw [hkl_P_M, hkl_Q_M, ← add_mul, ← ENNReal.coe_add,
      show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by ext; norm_num, ENNReal.coe_one, one_mul]
  have hbin : binetteConst (1 / 3 : ℝ) 3 = Real.log 3 := by
    rw [binetteConst_def, show (1 / 3 : ℝ) = 3⁻¹ by norm_num, Real.log_inv]; ring
  have hjs_pos : 0 < (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
    have hlog := Real.log_lt_log (by norm_num) (show (16 : ℝ) < 27 by norm_num)
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num,
      Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hlog; linarith
  have hjs_lt_half : (3 / 4 : ℝ) * Real.log 3 - Real.log 2 < 1 / 2 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hexp2 : (27 / 16 : ℝ) < Real.exp 2 := by
      calc (27 / 16 : ℝ) < 2 ^ (2 : ℕ) := by norm_num
        _ < (Real.exp 1) ^ (2 : ℕ) := by gcongr
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hlog := (Real.log_lt_iff_lt_exp (by norm_num)).2 hexp2
    rw [Real.log_div (by norm_num) (by norm_num), show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num,
      show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow, Real.log_pow,
      Nat.cast_ofNat, Nat.cast_ofNat] at hlog; linarith
  have hstrict : (1 / Real.sqrt 2) * binetteConst (1 / 3 : ℝ) 3 *
      Real.sqrt (jensenShannonDiv P Q).toReal < (klDiv P Q).toReal := by
    rw [hbin, hjs_eq, hkl_eq, ENNReal.toReal_ofReal hjs_pos.le,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))]
    have hsqrt_lt :
        (1 / Real.sqrt 2) * Real.sqrt ((3 / 4 : ℝ) * Real.log 3 - Real.log 2) < 1 / 2 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hjs_pos.le]; linarith
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  exact ⟨P, Q, inferInstance, inferInstance, hPQ, hrn, hkl_eq, hjs_eq, hbin, hstrict⟩

/-- **Repaired Gilardoni–Pinsker bound (unnormalized `tvDist`)**:
$V(P, Q) \le \sqrt{8\,D_{\mathrm{JS}}(P, Q)}$. -/
theorem tvDist_le_sqrt_eight_mul_jensenShannonDiv {β : Type*} [MeasurableSpace β]
    (P Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvDist P Q ≤ Real.sqrt (8 * (jensenShannonDiv P Q).toReal) := by
  have h8 := etvDist_sq_le_eight_mul_jensenShannonDiv (μ := P) (ν := Q)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) jensenShannonDiv_ne_top) h8
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  change tvDist P Q ^ 2 ≤ 8 * (jensenShannonDiv P Q).toReal at hreal
  exact Real.le_sqrt_of_sq_le hreal

/-- **Repaired Gilardoni–Pinsker bound (normalized `probTvDist`)**:
$d_{\mathrm{TV}}(P, Q) \le \sqrt{2\,D_{\mathrm{JS}}(P, Q)}$ (equivalently
$\frac{1}{\sqrt{2}}\,d_{\mathrm{TV}}(P, Q) \le \sqrt{D_{\mathrm{JS}}(P, Q)}$). -/
theorem probTvDist_le_sqrt_two_mul_jensenShannonDiv {β : Type*} [MeasurableSpace β]
    (P Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ProbabilityTheory.probTvDist P Q ≤ Real.sqrt (2 * (jensenShannonDiv P Q).toReal) := by
  have h := tvDist_le_sqrt_eight_mul_jensenShannonDiv P Q
  rw [ProbabilityTheory.probTvDist_def]
  have h8 : Real.sqrt (8 * (jensenShannonDiv P Q).toReal) =
      2 * Real.sqrt (2 * (jensenShannonDiv P Q).toReal) := by
    rw [show (8 : ℝ) * (jensenShannonDiv P Q).toReal =
      2 ^ 2 * (2 * (jensenShannonDiv P Q).toReal) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  linarith

/-- Equivalent $\frac{1}{\sqrt{2}}\,d_{\mathrm{TV}}(P, Q) \le \sqrt{D_{\mathrm{JS}}(P, Q)}$ form
of the repaired Gilardoni–Pinsker bound. -/
theorem inv_sqrt_two_mul_probTvDist_le_sqrt_jensenShannonDiv {β : Type*} [MeasurableSpace β]
    (P Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    Real.sqrt (2⁻¹ : ℝ) * ProbabilityTheory.probTvDist P Q ≤
      Real.sqrt (jensenShannonDiv P Q).toReal := by
  have h := probTvDist_le_sqrt_two_mul_jensenShannonDiv P Q
  calc Real.sqrt (2⁻¹ : ℝ) * ProbabilityTheory.probTvDist P Q
      ≤ Real.sqrt (2⁻¹ : ℝ) * Real.sqrt (2 * (jensenShannonDiv P Q).toReal) := by gcongr
    _ = Real.sqrt (2⁻¹ * (2 * (jensenShannonDiv P Q).toReal)) := by
        rw [← Real.sqrt_mul (by norm_num)]
    _ = Real.sqrt (jensenShannonDiv P Q).toReal := by congr 1; ring

private lemma eq_of_ae_rnDeriv_one_side {β : Type*} [MeasurableSpace β] (P Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) {s : ℝ} (hs : s ≠ 0)
    (hle : ∀ᵐ x ∂Q, 0 ≤ s * ((P.rnDeriv Q x).toReal - 1)) : P = Q := by
  set r : β → ℝ := fun x ↦ (P.rnDeriv Q x).toReal
  have hr_int : Integrable r Q := Measure.integrable_toReal_rnDeriv
  have hsub_int : Integrable (fun x ↦ s * (r x - 1)) Q :=
    (hr_int.sub (integrable_const 1)).const_mul s
  have hsub_zero : ∫ x, s * (r x - 1) ∂Q = 0 := by
    rw [integral_const_mul, integral_sub hr_int (integrable_const 1),
      Measure.integral_toReal_rnDeriv hPQ, integral_const, probReal_univ, probReal_univ,
      smul_eq_mul, mul_one, sub_self, mul_zero]
  refine (Measure.rnDeriv_eq_one_iff_eq hPQ).mp ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hle hsub_int).mp hsub_zero,
    P.rnDeriv_ne_top Q] with x hx htop
  have hrx : r x = 1 := by
    rcases mul_eq_zero.1 hx with rfl | h0
    · exact absurd rfl hs
    · linarith
  rw [Pi.one_apply, ← ENNReal.ofReal_toReal htop]
  change ENNReal.ofReal (r x) = 1; rw [hrx, ENNReal.ofReal_one]

/-- **Repaired Binette–Gilardoni bound** (`appendix.tex:181` with corrected factor $\sqrt{2}$ in
place of $1/\sqrt{2}$): for probability measures `P ≪ Q` with $m \le \frac{dP}{dQ} \le M$
`Q`-almost everywhere ($0 < m \le 1 \le M$),
$\mathrm{KL}(P \Vert Q) \le \sqrt{2}\,\mathrm{binetteConst}(m, M)\,\sqrt{D_{\mathrm{JS}}(P, Q)}$. -/
theorem klDiv_le_ofReal_sqrt_two_mul_binetteConst_mul_sqrt_jensenShannonDiv
    {β : Type*} [MeasurableSpace β] (P Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    {m M : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hM1 : 1 ≤ M)
    (hbound : ∀ᵐ x ∂Q, ENNReal.ofReal m ≤ P.rnDeriv Q x ∧ P.rnDeriv Q x ≤ ENNReal.ofReal M) :
    klDiv P Q ≤ ENNReal.ofReal
      (Real.sqrt 2 * binetteConst m M * Real.sqrt (jensenShannonDiv P Q).toReal) := by
  have hbin := klDiv_le_ofReal_probTvDist_mul_binetteConst P Q hPQ hm0 hm1 hM1 hbound
  rcases eq_or_lt_of_le hm1 with rfl | hm_lt
  · have hPQ_eq : P = Q := eq_of_ae_rnDeriv_one_side P Q hPQ one_ne_zero (by
      filter_upwards [hbound, P.rnDeriv_ne_top Q] with x ⟨hx, _⟩ htop
      exact mul_nonneg zero_le_one (sub_nonneg.2 (by simpa using ENNReal.toReal_mono htop hx)))
    simp [hPQ_eq]
  rcases eq_or_lt_of_le hM1 with rfl | hM_gt
  · have hPQ_eq : P = Q := eq_of_ae_rnDeriv_one_side P Q hPQ (s := -1) (by norm_num) (by
      filter_upwards [hbound] with x ⟨_, hx⟩
      linarith [show (P.rnDeriv Q x).toReal ≤ 1 by
        simpa using ENNReal.toReal_mono (by norm_num) hx])
    simp [hPQ_eq]
  have hpos := binetteConst_pos hm0.le hm_lt hM_gt
  have htv := probTvDist_le_sqrt_two_mul_jensenShannonDiv P Q
  refine hbin.trans (ENNReal.ofReal_le_ofReal ?_)
  calc ProbabilityTheory.probTvDist P Q * binetteConst m M
      ≤ Real.sqrt (2 * (jensenShannonDiv P Q).toReal) * binetteConst m M :=
        mul_le_mul_of_nonneg_right htv hpos.le
    _ = Real.sqrt 2 * binetteConst m M * Real.sqrt (jensenShannonDiv P Q).toReal := by
        rw [Real.sqrt_mul (by norm_num)]; ring

/-- **Finite-space repaired Binette–Gilardoni bound**: on a finite nonempty measurable space where
both `P` and `Q` charge every singleton, setting $m := \min_y P(y)/Q(y)$ and
$M := \max_y P(y)/Q(y)$, $0 < m \le 1 \le M$ and
$\mathrm{KL}(P \Vert Q) \le \sqrt{2}\,\mathrm{binetteConst}(m, M)\,\sqrt{D_{\mathrm{JS}}(P, Q)}$. -/
theorem klDiv_le_ofReal_sqrt_two_mul_binetteConst_fintype
    {β : Type*} [Fintype β] [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ y : β, P {y} ≠ 0) (hQ : ∀ y : β, Q {y} ≠ 0) :
    let m := Finset.univ.inf' Finset.univ_nonempty fun y ↦ P.real {y} / Q.real {y}
    let M := Finset.univ.sup' Finset.univ_nonempty fun y ↦ P.real {y} / Q.real {y}
    0 < m ∧ m ≤ 1 ∧ 1 ≤ M ∧
      klDiv P Q ≤ ENNReal.ofReal (Real.sqrt 2 * binetteConst m M *
        Real.sqrt (jensenShannonDiv P Q).toReal) := by
  intro m M
  have hPQ : P ≪ Q := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hQ
  have hQy_pos (y : β) : 0 < Q.real {y} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos (hQ y) (measure_ne_top Q _)
  have hPy_pos (y : β) : 0 < P.real {y} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos (hP y) (measure_ne_top P _)
  have hm0 : 0 < m := (Finset.lt_inf'_iff _).2 fun y _ ↦ div_pos (hPy_pos y) (hQy_pos y)
  have hm1 : m ≤ 1 := by
    by_contra hm_gt
    push Not at hm_gt
    have hall (y : β) : Q.real {y} < P.real {y} := by
      simpa only [one_mul] using (lt_div_iff₀ (hQy_pos y)).1
        (hm_gt.trans_le (Finset.inf'_le (fun x : β ↦ P.real {x} / Q.real {x}) (Finset.mem_univ y)))
    have hsum : ∑ y : β, Q.real {y} < ∑ y : β, P.real {y} :=
      Finset.sum_lt_sum (fun y _ ↦ (hall y).le) ⟨Classical.arbitrary β, Finset.mem_univ _, hall _⟩
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ,
      sum_measureReal_singleton, Finset.coe_univ, probReal_univ] at hsum
    exact lt_irrefl 1 hsum
  have hM1 : 1 ≤ M := by
    by_contra hM_lt
    push Not at hM_lt
    have hall (y : β) : P.real {y} < Q.real {y} := by
      simpa only [one_mul] using (div_lt_iff₀ (hQy_pos y)).1
        ((Finset.le_sup' (fun x : β ↦ P.real {x} / Q.real {x}) (Finset.mem_univ y)).trans_lt
          hM_lt)
    have hsum : ∑ y : β, P.real {y} < ∑ y : β, Q.real {y} :=
      Finset.sum_lt_sum (fun y _ ↦ (hall y).le) ⟨Classical.arbitrary β, Finset.mem_univ _, hall _⟩
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ,
      sum_measureReal_singleton, Finset.coe_univ, probReal_univ] at hsum
    exact lt_irrefl 1 hsum
  refine ⟨hm0, hm1, hM1,
    klDiv_le_ofReal_sqrt_two_mul_binetteConst_mul_sqrt_jensenShannonDiv P Q hPQ hm0 hm1 hM1
      (ae_of_all _ fun y ↦ ?_)⟩
  rw [Measure.rnDeriv_eq_measure_singleton_div (hQ y) (measure_ne_top Q _),
    ← ofReal_measureReal (measure_ne_top P {y}), ← ofReal_measureReal (measure_ne_top Q {y}),
    ← ENNReal.ofReal_div_of_pos (hQy_pos y)]
  exact ⟨ENNReal.ofReal_le_ofReal
      (Finset.inf'_le (fun x : β ↦ P.real {x} / Q.real {x}) (Finset.mem_univ y)),
    ENNReal.ofReal_le_ofReal
      (Finset.le_sup' (fun x : β ↦ P.real {x} / Q.real {x}) (Finset.mem_univ y))⟩

end AppendixB4Pinsker

end Papers.arxiv_2106_03783
