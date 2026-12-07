module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Feyzmahdavian, Mikael Johansson,
   "Asynchronous Iterations in Optimization: New Sequence Results and Sharper Algorithmic
   Guarantees", arXiv:2109.04522 (v1), https://arxiv.org/abs/2109.04522. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04522.AsyncSGDRecurrence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Papers.arxiv_2109_04522.Sequences
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Probability.Independence.InfinitePi

/-!
# Asynchronous Stochastic Gradient Descent: Convergence Rates and Complexity

Running average delay (`avgDelay`), worker-count average-delay bound
(`avgDelay_le_sub_one_of_workers`), step-size-weighted ergodic average (`weightedAvgIter`),
delay-adaptive convergence rates, `ε`-optimality iteration complexity bounds, fixed-horizon
convergence guarantees for convex and strongly convex `L`-smooth objectives, smooth non-convex
delay-adaptive convergence rate, and a concrete Rademacher noise witness on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2109_04522.avgDelay`,
  `Papers.arxiv_2109_04522.avgDelay_le_sub_one_of_workers`,
  `Papers.arxiv_2109_04522.weightedAvgIter`:
  running average delay, `M`-worker average-delay bound `avgDelay τ K ≤ M - 1`, and
  step-size-weighted ergodic iterate average.
* `Papers.arxiv_2109_04522.asyncSGD_convex_rate`,
  `Papers.arxiv_2109_04522.asyncSGD_stronglyConvex_rate`:
  average-delay convergence rates for convex and `μsc`-strongly convex `L`-smooth objectives.
* `Papers.arxiv_2109_04522.asyncSGD_convex_complexity`,
  `Papers.arxiv_2109_04522.asyncSGD_stronglyConvex_complexity`:
  `ε`-optimality iteration complexity bounds for convex and `μsc`-strongly convex objectives.
* `Papers.arxiv_2109_04522.asyncSGD_convex_fixed_horizon`,
  `Papers.arxiv_2109_04522.asyncSGD_stronglyConvex_fixed_horizon`:
  fixed-horizon convergence rates for convex and `μsc`-strongly convex objectives.
* `Papers.arxiv_2109_04522.asyncSGD_nonconvex_rate`:
  delay-adaptive convergence rate for smooth (possibly non-convex) objectives.
* `Papers.arxiv_2109_04522.asyncSGD_rademacher_witness`:
  concrete intended-domain witness on `EuclideanSpace ℝ (Fin 2)` with canonical Rademacher noise
  `TauCeti.Probability.rademacherMeasure` on `Measure.infinitePi`.

## Source correspondence

From `PIAG1.tex` (`arXiv:2109.04522v2`, Subsection 4.2
`` and Appendix D ``):

* Assumptions 4.10, 4.11, 4.12 (``–``):
  `TauCeti.HasLipschitzGrad`, `Papers.arxiv_2109_04522.HasBoundedVarianceOracle`, and bounded
  delays `∀ k, τ k ≤ τMax`.
* Remark 4.13 (``):
  `Papers.arxiv_2109_04522.avgDelay_le_sub_one_of_workers`.
* Theorem 4.15 (``):
  `Papers.arxiv_2109_04522.avgDelay`, `Papers.arxiv_2109_04522.weightedAvgIter`,
  `Papers.arxiv_2109_04522.asyncSGD_convex_rate`,
  `Papers.arxiv_2109_04522.asyncSGD_stronglyConvex_rate`.
* Theorem 4.16 (``):
  `Papers.arxiv_2109_04522.asyncSGD_convex_complexity`,
  `Papers.arxiv_2109_04522.asyncSGD_stronglyConvex_complexity`.
* Theorem 4.17 (``):
  `Papers.arxiv_2109_04522.asyncSGD_convex_fixed_horizon`,
  `Papers.arxiv_2109_04522.asyncSGD_stronglyConvex_fixed_horizon`.
* Subsection 4.2.1 non-convex delay-adaptive rate (`PIAG1.tex:1469`):
  `Papers.arxiv_2109_04522.asyncSGD_nonconvex_rate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_04522

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal

/-! ### Average delay, `M`-worker average-delay bound, and weighted ergodic average -/

/-- Running average delay over iterations `0, ..., K`. -/
noncomputable def avgDelay (τ : ℕ → ℕ) (K : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (K + 1), (τ k : ℝ)) / ((K + 1 : ℕ) : ℝ)

/-- Defining formula for `avgDelay`. -/
theorem avgDelay_def (τ : ℕ → ℕ) (K : ℕ) :
    avgDelay τ K = (∑ k ∈ Finset.range (K + 1), (τ k : ℝ)) / ((K + 1 : ℕ) : ℝ) := rfl

/-- In an `M`-worker asynchronous schedule (`M ≥ 1`) where each step reads a previously generated
iterate (`τ k ≤ k`) and any two updates `k₁ < k₂` from the same worker `w k₁ = w k₂` satisfy
`k₁ < k₂ - τ k₂`, the running average delay satisfies `avgDelay τ K ≤ (M : ℝ) - 1`. -/
theorem avgDelay_le_sub_one_of_workers {M : ℕ} [NeZero M] {τ : ℕ → ℕ} {w : ℕ → Fin M}
    (hle : ∀ k, τ k ≤ k)
    (hsep : ∀ ⦃k₁ k₂ : ℕ⦄, k₁ < k₂ → w k₁ = w k₂ → k₁ < k₂ - τ k₂) (K : ℕ) :
    avgDelay τ K ≤ (M : ℝ) - 1 := by
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
  let S : ℕ → Finset ℕ := fun m ↦ (Finset.range (K + 1)).filter (fun k ↦ k - τ k ≤ m ∧ m < k)
  have hsum_eq : ∑ k ∈ Finset.range (K + 1), τ k = ∑ m ∈ Finset.range K, (S m).card := by
    have hk_eq : ∀ k ∈ Finset.range (K + 1),
        τ k = ∑ m ∈ Finset.range K, if k - τ k ≤ m ∧ m < k then 1 else 0 := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : (Finset.range K).filter (fun m ↦ k - τ k ≤ m ∧ m < k) =
          Finset.Ico (k - τ k) k := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt, Nat.card_Ico]; have := hle k; omega
    rw [Finset.sum_congr rfl hk_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_boole, Nat.cast_id]
  have hcard_le : ∀ m ∈ Finset.range K, (S m).card ≤ M - 1 := fun m _ ↦ by
    have hinj : Set.InjOn w (S m) := fun k₁ hk₁ k₂ hk₂ hw ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have := hsep hlt hw; omega
      · rfl
      · have := hsep hgt hw.symm; omega
    have himg : (S m).image w ⊆ Finset.univ.erase (w m) := fun u hu ↦ by
      rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
      rw [Finset.mem_filter] at hk
      refine Finset.mem_erase.mpr ⟨fun hwk ↦ ?_, Finset.mem_univ _⟩
      have := hsep hk.2.2 hwk.symm; omega
    calc (S m).card
      _ = ((S m).image w).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.erase (w m)).card := Finset.card_le_card himg
      _ = M - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ _)]
  have hnat_le : ∑ k ∈ Finset.range (K + 1), τ k ≤ (K + 1) * (M - 1) := by
    calc ∑ k ∈ Finset.range (K + 1), τ k
      _ = ∑ m ∈ Finset.range K, (S m).card := hsum_eq
      _ ≤ ∑ _m ∈ Finset.range K, (M - 1) := Finset.sum_le_sum hcard_le
      _ = K * (M - 1) := by simp
      _ ≤ (K + 1) * (M - 1) := Nat.mul_le_mul_right (M - 1) (Nat.le_succ K)
  have hreal_le : ∑ k ∈ Finset.range (K + 1), (τ k : ℝ) ≤
      ((K + 1 : ℕ) : ℝ) * ((M : ℝ) - 1) := by
    have hcast : ((∑ k ∈ Finset.range (K + 1), τ k : ℕ) : ℝ) ≤
        (((K + 1) * (M - 1) : ℕ) : ℝ) := by exact_mod_cast hnat_le
    simpa [Nat.cast_mul, Nat.cast_sub hM1] using hcast
  rw [avgDelay_def, div_le_iff₀ (by positivity)]
  linarith

/-- Step-size-weighted average of the iterates `x 0 ω, ..., x K ω`. -/
noncomputable def weightedAvgIter {H : Type*} [AddCommGroup H] [Module ℝ H] {Ω : Type*}
    (γSeq : ℕ → ℝ) (x : ℕ → Ω → H) (K : ℕ) (ω : Ω) : H :=
  (∑ k ∈ Finset.range (K + 1), γSeq k)⁻¹ • ∑ k ∈ Finset.range (K + 1), γSeq k • x k ω

/-- Defining formula for `weightedAvgIter`. -/
theorem weightedAvgIter_def {H : Type*} [AddCommGroup H] [Module ℝ H] {Ω : Type*}
    (γSeq : ℕ → ℝ) (x : ℕ → Ω → H) (K : ℕ) (ω : Ω) :
    weightedAvgIter γSeq x K ω =
      (∑ k ∈ Finset.range (K + 1), γSeq k)⁻¹ • ∑ k ∈ Finset.range (K + 1), γSeq k • x k ω := rfl

private lemma measurable_weightedAvgIter {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {Ω : Type*} [MeasurableSpace Ω] (γSeq : ℕ → ℝ) {x : ℕ → Ω → H}
    (hx : ∀ k, Measurable (x k)) (K : ℕ) :
    Measurable (weightedAvgIter γSeq x K) := by
  unfold weightedAvgIter
  exact (Finset.measurable_sum (Finset.range (K + 1)) fun k _ ↦
    (hx k).const_smul (γSeq k)).const_smul _

/-! ### Convergence rates, iteration complexity, and fixed-horizon guarantees -/

section Theorems

private lemma one_div_min_eq_max {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / min a b = max (1 / a) (1 / b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left ((one_div_le_one_div hb ha).mpr h)]
  · rw [min_eq_right h, max_eq_right ((one_div_le_one_div ha hb).mpr h)]

private lemma max_div_of_nonneg {a b c : ℝ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

private lemma card_filter_le_ge_half {τ : ℕ → ℕ} {τMax K m : ℕ} {τTh : ℝ}
    (hτ : ∀ k, τ k ≤ τMax) (hτTh : 0 ≤ τTh)
    (hmin : min (2 * avgDelay τ K) (τMax : ℝ) ≤ τTh) (hm₁ : K ≤ m) (hm₂ : m ≤ K + 1) :
    ((m : ℝ) / 2) ≤ (((Finset.range m).filter (fun k ↦ (τ k : ℝ) ≤ τTh)).card : ℝ) := by
  rcases le_total (2 * avgDelay τ K) (τMax : ℝ) with havg | hmax
  · have havgTh : 2 * avgDelay τ K ≤ τTh := by simpa [min_eq_left havg] using hmin
    let good := (Finset.range m).filter (fun k ↦ (τ k : ℝ) ≤ τTh)
    let bad := (Finset.range m).filter (fun k ↦ ¬ (τ k : ℝ) ≤ τTh); by_contra! hlt
    have hsum_card : good.card + bad.card = m := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.range m)
        (fun k ↦ (τ k : ℝ) ≤ τTh)
      simpa only [good, bad, Finset.card_range] using h
    have hlt_nat : 2 * good.card < m := by exact_mod_cast (by linarith : (2 * good.card : ℝ) < m)
    have hbad_ge : K + 1 ≤ 2 * bad.card := by omega
    have hbad_ne : bad.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h0; rw [h0, Finset.card_empty] at hbad_ge; omega
    rcases hτTh.eq_or_lt with h0 | hτ_pos
    · obtain ⟨k, hk⟩ := hbad_ne; rw [Finset.mem_filter, Finset.mem_range, ← h0] at hk
      have hk_pos : (1 : ℝ) ≤ (τ k : ℝ) := by
        exact_mod_cast (show 1 ≤ τ k from by exact_mod_cast (not_le.mp hk.2))
      have hsum_ge := hk_pos.trans (Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (α := ℝ) (τ j))
        (Finset.mem_range.mpr (by omega : k < K + 1)))
      have : 0 < 2 * avgDelay τ K := by rw [avgDelay_def]; positivity
      linarith [h0 ▸ havgTh]
    · have hsum_lt : (bad.card : ℝ) * τTh < ∑ k ∈ bad, (τ k : ℝ) := by
        rw [show (bad.card : ℝ) * τTh = ∑ _k ∈ bad, τTh by simp]
        exact Finset.sum_lt_sum_of_nonempty hbad_ne fun k hk ↦ not_le.mp (Finset.mem_filter.mp hk).2
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
        rw [Finset.mem_filter, Finset.mem_range] at hk; exact Finset.mem_range.mpr (by omega) :
        bad ⊆ Finset.range (K + 1)) (fun k _ _ ↦ Nat.cast_nonneg (α := ℝ) (τ k))
      have hK_le : ((K + 1 : ℕ) : ℝ) * τTh ≤ 2 * (bad.card : ℝ) * τTh :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_ge) hτ_pos.le
      have havg_lt : τTh < 2 * avgDelay τ K := by
        rw [avgDelay_def, mul_div_assoc', lt_div_iff₀ (by positivity)]; linarith
      linarith
  · have hmaxTh : (τMax : ℝ) ≤ τTh := by simpa [min_eq_right hmax] using hmin
    have hfilt : (Finset.range m).filter (fun k ↦ (τ k : ℝ) ≤ τTh) = Finset.range m := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      exact fun _ ↦ (by exact_mod_cast hτ k : (τ k : ℝ) ≤ τMax).trans hmaxTh
    rw [hfilt, Finset.card_range]; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma card_good_succ (τ : ℕ → ℕ) (τTh : ℝ) (n : ℕ) :
    ((Finset.range (n + 1)).filter (fun k ↦ (τ k : ℝ) ≤ τTh)).card =
      if (τ n : ℝ) ≤ τTh then ((Finset.range n).filter (fun k ↦ (τ k : ℝ) ≤ τTh)).card + 1
      else ((Finset.range n).filter (fun k ↦ (τ k : ℝ) ≤ τTh)).card := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> [rw [Finset.card_insert_of_notMem (by simp)]; rfl]

private lemma sum_Ico_add_self_le_Icc {W : ℕ → ℝ} {τ : ℕ → ℕ} {d k : ℕ}
    (hW_nn : ∀ m, 0 ≤ W m) (hd : τ k ≤ d) :
    ∑ l ∈ Finset.Ico (k - τ k) k, W l + W k ≤ ∑ l ∈ Finset.Icc (k - d) k, W l := by
  have hdisj : k ∉ Finset.Ico (k - τ k) k := by simp
  have hsub : insert k (Finset.Ico (k - τ k) k) ⊆ Finset.Icc (k - d) k := fun l hl ↦ by
    rw [Finset.mem_insert, Finset.mem_Ico] at hl; rw [Finset.mem_Icc]
    rcases hl with rfl | ⟨h1, h2⟩
    · exact ⟨Nat.sub_le l d, le_rfl⟩
    · exact ⟨le_trans (Nat.sub_le_sub_left hd k) h1, h2.le⟩
  rw [add_comm, ← Finset.sum_insert hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ ↦ hW_nn l

private lemma sum_Ico_step_sq_le {τ : ℕ → ℕ} {γ τTh : ℝ} {k : ℕ}
    (hγ₀ : 0 < γ) (hk : (τ k : ℝ) ≤ τTh) :
    ∑ l ∈ Finset.Ico (k - τ k) k, (delayAdaptiveStep τ τTh γ l) ^ 2 ≤ τTh * γ ^ 2 := by
  refine (Finset.sum_le_sum fun l _ ↦ pow_le_pow_left₀ (delayAdaptiveStep_nonneg hγ₀.le l)
    (delayAdaptiveStep_le hγ₀.le l) 2).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show (Finset.Ico (k - τ k) k).card ≤ τ k by rw [Nat.card_Ico]; omega))
    (sq_nonneg γ)).trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))

private lemma delayed_sum_step_bound {W : ℕ → ℝ} {τ : ℕ → ℕ} {L σ γ τTh : ℝ} {d k : ℕ}
    (hW_nn : ∀ m, 0 ≤ W m) (hL : 0 < L) (hγ₀ : 0 < γ) (hk : (τ k : ℝ) ≤ τTh) (hd : τ k ≤ d) :
    let γSeq := delayAdaptiveStep τ τTh γ
    2 * γ * (τ k : ℝ) * L * (∑ l ∈ Finset.Ico (k - τ k) k, W l) - (1 / (γ * L) - 1) * W k +
        (γ ^ 2 + 2 * γ * L * ∑ l ∈ Finset.Ico (k - τ k) k, γSeq l ^ 2) * σ ^ 2 ≤
      (2 * γ * τTh * L) * (∑ l ∈ Finset.Icc (k - d) k, W l) -
        (1 / (γ * L) + 2 * γ * τTh * L - 1) * W k + (1 + 2 * γ * τTh * L) * γ ^ 2 * σ ^ 2 := by
  intro γSeq
  have hsum_W_le := sum_Ico_add_self_le_Icc hW_nn hd
  have hsum_γ_le := sum_Ico_step_sq_le hγ₀ hk
  have hτTh_nn : 0 ≤ τTh := (Nat.cast_nonneg (τ k)).trans hk
  have hp_nn : 0 ≤ 2 * γ * τTh * L := by positivity
  have h2γL : 0 ≤ 2 * γ * L := by positivity
  have hW_sub : ∑ l ∈ Finset.Ico (k - τ k) k, W l ≤
      ∑ l ∈ Finset.Icc (k - d) k, W l - W k := by linarith [hsum_W_le]
  have h1 : 2 * γ * (τ k : ℝ) * L * ∑ l ∈ Finset.Ico (k - τ k) k, W l ≤
      (2 * γ * τTh * L) * (∑ l ∈ Finset.Icc (k - d) k, W l - W k) :=
    (mul_le_mul_of_nonneg_right (by nlinarith : 2 * γ * (τ k : ℝ) * L ≤ 2 * γ * τTh * L)
      (Finset.sum_nonneg fun l _ ↦ hW_nn l)).trans (mul_le_mul_of_nonneg_left hW_sub hp_nn)
  have h2 := mul_le_mul_of_nonneg_right (by nlinarith [hsum_γ_le] :
    γ ^ 2 + 2 * γ * L * ∑ l ∈ Finset.Ico (k - τ k) k, γSeq l ^ 2 ≤
      (1 + 2 * γ * τTh * L) * γ ^ 2) (sq_nonneg σ)
  linarith

private lemma delay_sum_step_sum_le (τ : ℕ → ℕ) (γ τTh : ℝ) (hγ₀ : 0 < γ) {K τMax : ℕ}
    (hτ : ∀ k, τ k ≤ τMax) (hτTh : 0 ≤ τTh) (hmin_τ : min (2 * avgDelay τ K) (τMax : ℝ) ≤ τTh) :
    γ * (((K + 1 : ℕ) : ℝ) / 2) ≤ ∑ k ∈ Finset.range (K + 1), delayAdaptiveStep τ τTh γ k := by
  have hS_eq : ∑ k ∈ Finset.range (K + 1), delayAdaptiveStep τ τTh γ k =
      γ * (((Finset.range (K + 1)).filter (fun k ↦ (τ k : ℝ) ≤ τTh)).card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (K + 1)) (fun k ↦ (τ k : ℝ) ≤ τTh),
      Finset.sum_congr rfl fun k hk ↦ delayAdaptiveStep_of_le (Finset.mem_filter.mp hk).2,
      Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.sum_eq_zero fun k hk ↦
        delayAdaptiveStep_of_gt (not_le.mp (Finset.mem_filter.mp hk).2), add_zero]
  rw [hS_eq]; exact mul_le_mul_of_nonneg_left
    (card_filter_le_ge_half hτ hτTh hmin_τ (Nat.le_succ K) le_rfl) hγ₀.le

private lemma exp_bound_of_log_step {H : Type*} [NormedAddCommGroup H]
    {μsc L σ τTh ε γ K_r : ℝ} {x₀ xStar : H}
    (hμsc : 0 < μsc) (hε : 0 < ε) (hγ_pos : 0 < γ) (hK_nn : 0 ≤ K_r)
    (hγ_eq : γ = min (1 / (L * (2 * τTh + 1))) (ε * μsc / (4 * σ ^ 2)))
    (hK : 2 * max (L * (2 * τTh + 1) / μsc) (4 * σ ^ 2 / (μsc ^ 2 * ε)) *
      Real.log (2 * ‖x₀ - xStar‖ ^ 2 / ε) ≤ K_r) :
    Real.exp (-(γ * μsc * K_r) / 2) * ‖x₀ - xStar‖ ^ 2 ≤ ε / 2 := by
  by_cases hle : 2 * ‖x₀ - xStar‖ ^ 2 / ε ≤ 1
  · have hexp1 : Real.exp (-(γ * μsc * K_r) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) zero_le_two)
    exact (mul_le_mul_of_nonneg_right hexp1 (sq_nonneg _)).trans
      (by linarith [(div_le_one hε).mp hle])
  · have hnorm_pos : 0 < ‖x₀ - xStar‖ ^ 2 := by linarith [(one_lt_div hε).mp (not_le.mp hle)]
    have hn0 : ‖x₀ - xStar‖ ≠ 0 := fun h ↦ by simp [h] at hnorm_pos
    have hL_pos : 0 < L * (2 * τTh + 1) := by
      by_contra! hle0; have h1 : 1 / (L * (2 * τTh + 1)) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos zero_le_one hle0
      have : γ ≤ 0 := hγ_eq ▸ (min_le_left _ _).trans h1; linarith
    have hσ_pos : 0 < 4 * σ ^ 2 := by
      by_contra! hle0; have hσ0 : σ = 0 := by nlinarith
      have : γ ≤ 0 := hγ_eq ▸ (min_le_right _ _).trans (by simp [hσ0]); linarith
    have hμ0 := hμsc.ne'; have hε0 := hε.ne'; have hγ0' := hγ_pos.ne'
    have hmax_μ : (1 / γ) / μsc = max (L * (2 * τTh + 1) / μsc) (4 * σ ^ 2 / (μsc ^ 2 * ε)) := by
      rw [hγ_eq, one_div_min_eq_max (by positivity) (by positivity), one_div_one_div,
        one_div_div, max_div_of_nonneg hμsc.le]; congr 1; field_simp
    have hlog_le : Real.log (2 * ‖x₀ - xStar‖ ^ 2 / ε) ≤ γ * μsc * K_r / 2 := by
      rw [show 2 * max (L * (2 * τTh + 1) / μsc) (4 * σ ^ 2 / (μsc ^ 2 * ε)) =
          2 / (γ * μsc) by rw [← hmax_μ]; ring] at hK
      have hmul := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ γ * μsc / 2)
      linarith [show γ * μsc / 2 * (2 / (γ * μsc) * Real.log (2 * ‖x₀ - xStar‖ ^ 2 / ε)) =
        Real.log (2 * ‖x₀ - xStar‖ ^ 2 / ε) by field_simp]
    have hneg_le : -(γ * μsc * K_r) / 2 ≤ -Real.log (2 * ‖x₀ - xStar‖ ^ 2 / ε) := by linarith
    have hexp_le : Real.exp (-(γ * μsc * K_r) / 2) ≤ ε / (2 * ‖x₀ - xStar‖ ^ 2) :=
      (Real.exp_le_exp.mpr hneg_le).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
    exact (mul_le_mul_of_nonneg_right hexp_le hnorm_pos.le).trans_eq (by field_simp)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Ξ : Type*} [MeasurableSpace Ξ] {D : Measure Ξ}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
variable {L σ τTh : ℝ} {τMax K : ℕ} {F : H → ℝ} {gradF : H → H} {gradf : H → Ξ → H}
variable {xStar x₀ : H} {τ : ℕ → ℕ} {ξ : ℕ → Ω → Ξ}

/-- Convex convergence rate for asynchronous SGD with delay-adaptive step sizes:
`𝔼[F (x̄_K) - F*] ≤ ‖x₀ - xStar‖ ^ 2 / (γ * (K + 1)) + (1 + √2) * γ * σ ^ 2`. -/
theorem asyncSGD_convex_rate {γ : ℝ} (hL : 0 < L) (hconv : ConvexOn ℝ Set.univ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) (hmin : IsMinOn F Set.univ xStar)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ) (hind : iIndepFun ξ μ)
    (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D) (hτ : ∀ k, τ k ≤ τMax)
    (hτTh : 0 ≤ τTh) (hmin_τ : min (2 * avgDelay τ K) (τMax : ℝ) ≤ τTh)
    (hγ₀ : 0 < γ) (hγ : γ ≤ 1 / (L * (τTh * Real.sqrt 2 + 1))) :
    let γSeq := delayAdaptiveStep τ τTh γ; let x := asyncSGDIter gradf τ γSeq x₀ ξ
    ∫ ω, (F (weightedAvgIter γSeq x K ω) - F xStar) ∂μ ≤
      ‖x₀ - xStar‖ ^ 2 / (γ * ((K + 1 : ℕ) : ℝ)) + (1 + Real.sqrt 2) * γ * σ ^ 2 := by
  intro γSeq x; let d : ℕ := Nat.floor τTh; have hd_le : (d : ℝ) ≤ τTh := Nat.floor_le hτTh
  let V : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ
  let W : ℕ → ℝ := fun k ↦ γSeq k ^ 2 * ∫ ω, ‖gradF (x (k - τ k) ω)‖ ^ 2 ∂μ
  let X : ℕ → ℝ := fun k ↦ 2 * γSeq k * ∫ ω, (F (x k ω) - F xStar) ∂μ
  let p : ℝ := 2 * γ * τTh * L; let r : ℝ := 1 / (γ * L) + 2 * γ * τTh * L - 1
  let e : ℝ := (1 + 2 * γ * τTh * L) * γ ^ 2 * σ ^ 2
  have hV_nn : ∀ k, 0 ≤ V k := fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hW_nn : ∀ k, 0 ≤ W k := fun k ↦
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hp_nn : 0 ≤ p := by positivity
  have hγL_mul : γ * L * (τTh * Real.sqrt 2 + 1) ≤ 1 := by
    have := (le_div_iff₀ (by positivity : 0 < L * (τTh * Real.sqrt 2 + 1))).mp hγ; linarith
  have hpr : ∀ _k : ℕ, ∑ _l ∈ Finset.range (d + 1), p ≤ r := fun _ ↦ by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_le := mul_le_mul_of_nonneg_right
      (by push_cast; linarith : ((d + 1 : ℕ) : ℝ) ≤ τTh + 1) hp_nn
    have hsq := sq_mul_sq_add_le_one (mul_pos hγ₀ hL).le
      (mul_nonneg hτTh (Real.sqrt_nonneg 2)) hγL_mul
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    have hdiff : 2 * γ * τTh ^ 2 * L ≤ 1 / (γ * L) - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ (mul_pos hγ₀ hL)]; nlinarith
    linarith [show (τTh + 1) * p = 2 * γ * τTh ^ 2 * L + 2 * γ * τTh * L by dsimp only [p]; ring]
  have hrec : ∀ k, X k + V (k + 1) ≤
      V k + p * (∑ l ∈ Finset.Icc (k - d) k, W l) - r * W k + e := fun k ↦ by
    by_cases hk : (τ k : ℝ) ≤ τTh
    · have hγk : γSeq k = γ := delayAdaptiveStep_of_le hk
      have hrec_k := asyncSGD_convex_recurrence hL hconv hsmooth hmin hvar τ γSeq x₀
        hind hmeas hlaw (hγk ▸ hγ₀)
      have hbd := delayed_sum_step_bound (σ := σ) hW_nn hL hγ₀ hk ((Nat.le_floor_iff hτTh).mpr hk)
      dsimp only [V, W, X, p, r, e, d, x] at hrec_k hbd ⊢; rw [hγk] at hrec_k hbd ⊢; linarith
    · have hγk : γSeq k = 0 := delayAdaptiveStep_of_gt (not_le.mp hk)
      have hVk1 := asyncSGD_integral_norm_sq_succ_of_step_zero (μ := μ) gradf τ x₀ ξ xStar hγk
      simp only [V, X, W, hγk, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at hVk1 ⊢
      linarith [hVk1, mul_nonneg hp_nn
        (Finset.sum_nonneg (s := Finset.Icc (k - d) k) fun l _ ↦ hW_nn l),
        show 0 ≤ e by positivity]
  have hsum_X := sum_le_of_delayed_sum_one hV_nn hW_nn (fun _ ↦ hp_nn) (fun _ ↦ le_rfl) hpr hrec K
  have he_le : e ≤ (1 + Real.sqrt 2) * γ ^ 2 * σ ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left (show γ * L * (τTh * Real.sqrt 2) ≤ 1 by
      have : 0 ≤ γ * L := (mul_pos hγ₀ hL).le; linarith) (Real.sqrt_nonneg 2)
    have hr : Real.sqrt 2 * (γ * L * (τTh * Real.sqrt 2)) = 2 * γ * τTh * L := by
      rw [show Real.sqrt 2 * (γ * L * (τTh * Real.sqrt 2)) =
        (Real.sqrt 2 * Real.sqrt 2) * γ * τTh * L by ring, Real.mul_self_sqrt (by norm_num)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      (sq_nonneg _)
  have hsum_e : ∑ _k ∈ Finset.range (K + 1), e ≤
      ((K + 1 : ℕ) : ℝ) * ((1 + Real.sqrt 2) * γ ^ 2 * σ ^ 2) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left he_le (Nat.cast_nonneg _)
  have hrewX : ∑ k ∈ Finset.range (K + 1), X k =
      2 * ∑ k ∈ Finset.range (K + 1), γSeq k * ∫ ω, (F (x k ω) - F xStar) ∂μ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [X]; ring
  have hsum_X_bound : 2 * ∑ k ∈ Finset.range (K + 1), γSeq k * ∫ ω, (F (x k ω) - F xStar) ∂μ ≤
      ‖x₀ - xStar‖ ^ 2 + ((K + 1 : ℕ) : ℝ) * ((1 + Real.sqrt 2) * γ ^ 2 * σ ^ 2) := by
    linarith [hsum_X, hsum_e, show V 0 = ‖x₀ - xStar‖ ^ 2 by simp [V, x], hrewX]
  let S : ℝ := ∑ k ∈ Finset.range (K + 1), γSeq k
  have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hS_ge : γ * (((K + 1 : ℕ) : ℝ) / 2) ≤ S :=
    delay_sum_step_sum_le τ γ τTh hγ₀ hτ hτTh hmin_τ
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS_ge; have hS0 := hS_pos.ne'
  have hjensen_pt : ∀ ω, F (weightedAvgIter γSeq x K ω) - F xStar ≤
      ∑ k ∈ Finset.range (K + 1), (γSeq k / S) * (F (x k ω) - F xStar) := fun ω ↦ by
    have hw_nn : ∀ k ∈ Finset.range (K + 1), 0 ≤ γSeq k / S := fun k _ ↦
      div_nonneg (delayAdaptiveStep_nonneg hγ₀.le k) hS_pos.le
    have hw_sum : ∑ k ∈ Finset.range (K + 1), γSeq k / S = 1 := by
      rw [← Finset.sum_div]; exact div_self hS0
    have hj := hconv.map_sum_le (p := fun k ↦ x k ω) hw_nn hw_sum fun _ _ ↦ mem_univ _
    have hj' : F (weightedAvgIter γSeq x K ω) ≤
        ∑ k ∈ Finset.range (K + 1), (γSeq k / S) * F (x k ω) := by
      rw [show weightedAvgIter γSeq x K ω =
          ∑ k ∈ Finset.range (K + 1), (γSeq k / S) • x k ω from by
        rw [weightedAvgIter_def, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [smul_smul]; congr 1; change S⁻¹ * γSeq k = γSeq k / S; ring]
      exact hj.trans_eq (Finset.sum_congr rfl fun _ _ ↦ rfl)
    have hconst : F xStar = ∑ k ∈ Finset.range (K + 1), (γSeq k / S) * F xStar := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    have hsub : ∑ k ∈ Finset.range (K + 1), (γSeq k / S) * (F (x k ω) - F xStar) =
        (∑ k ∈ Finset.range (K + 1), (γSeq k / S) * F (x k ω)) -
          ∑ k ∈ Finset.range (K + 1), (γSeq k / S) * F xStar := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
    linarith
  have hsum_F_int := integrable_finsetSum (Finset.range (K + 1)) fun k _ ↦
    (integrable_sub_min_asyncSGDIter hsmooth (fun y ↦ hmin (mem_univ y)) hvar hind hmeas hlaw
      (τ := τ) (γSeq := γSeq) (x₀ := x₀) k).const_mul (γSeq k / S)
  have havg_int : Integrable (fun ω ↦ F (weightedAvgIter γSeq x K ω) - F xStar) μ := by
    have hm_avg := (hsmooth.continuous.measurable.comp
      (measurable_weightedAvgIter γSeq
        (measurable_asyncSGDIter gradf τ γSeq x₀ hvar.2.1 hmeas) K)).sub_const (F xStar)
    exact Integrable.mono' hsum_F_int hm_avg.stronglyMeasurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (hmin (mem_univ _)))]
        exact hjensen_pt ω)
  have hint_avg : ∫ ω, (F (weightedAvgIter γSeq x K ω) - F xStar) ∂μ ≤
      (2 * ∑ k ∈ Finset.range (K + 1), γSeq k * ∫ ω, (F (x k ω) - F xStar) ∂μ) / (2 * S) := by
    have hm := integral_mono havg_int hsum_F_int hjensen_pt
    rw [integral_finsetSum _ fun k _ ↦ (integrable_sub_min_asyncSGDIter hsmooth
      (fun y ↦ hmin (mem_univ y)) hvar hind hmeas hlaw (τ := τ) (γSeq := γSeq) (x₀ := x₀)
        k).const_mul (γSeq k / S),
      show ∑ k ∈ Finset.range (K + 1), ∫ ω, (γSeq k / S) * (F (x k ω) - F xStar) ∂μ =
        (2 * ∑ k ∈ Finset.range (K + 1), γSeq k * ∫ ω, (F (x k ω) - F xStar) ∂μ) / (2 * S) from by
      simp_rw [integral_const_mul]; rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by field_simp] at hm
    exact hm
  have h1 := hint_avg.trans (div_le_div_of_nonneg_right hsum_X_bound (by positivity))
  have h2 := h1.trans (div_le_div_of_nonneg_left (by positivity) (mul_pos hγ₀ hK1_pos)
    (by linarith))
  have hγ0' := hγ₀.ne'; have hK0' := hK1_pos.ne'; exact h2.trans_eq (by field_simp)

private lemma pow_one_sub_le_exp_half {γ μsc τTh : ℝ} {τ : ℕ → ℕ} {τMax K : ℕ}
    (hγ₀ : 0 < γ) (hμsc : 0 < μsc) (hq_nn : 0 ≤ 1 - γ * μsc)
    (hτ : ∀ k, τ k ≤ τMax) (hτTh : 0 ≤ τTh) (hmin_τ : min (2 * avgDelay τ K) (τMax : ℝ) ≤ τTh) :
    (1 - γ * μsc) ^ ((Finset.range K).filter (fun k ↦ (τ k : ℝ) ≤ τTh)).card ≤
      Real.exp (-(γ * μsc * (K : ℝ)) / 2) := by
  have hcard := card_filter_le_ge_half hτ hτTh hmin_τ le_rfl (Nat.le_succ K)
  refine (pow_le_pow_left₀ hq_nn (Real.one_sub_le_exp_neg (γ * μsc)) _).trans ?_
  rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hγ₀ hμsc, hcard])

private lemma asyncSGD_stronglyConvex_rate_zero [Nontrivial H] {μsc γ : ℝ}
    (hμsc : 0 < μsc) (hL : 0 < L) (hsc : StrongConvexOn Set.univ μsc F)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) (hmin : IsMinOn F Set.univ xStar)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ) (hind : iIndepFun ξ μ)
    (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D) (hτ : ∀ k, τ k ≤ τMax)
    (hmin_τ : min (2 * avgDelay τ K) (τMax : ℝ) ≤ 0) (hγ₀ : 0 < γ) (hγ : γ ≤ 1 / L) :
    let γSeq := delayAdaptiveStep τ 0 γ; let x := asyncSGDIter gradf τ γSeq x₀ ξ
    ∫ ω, ‖x K ω - xStar‖ ^ 2 ∂μ ≤
      Real.exp (-(γ * μsc * (K : ℝ)) / 2) * ‖x₀ - xStar‖ ^ 2 + 2 * γ * σ ^ 2 / μsc := by
  intro γSeq x; have hμL : μsc ≤ L := hsc.le_of_hasLipschitzGrad hsmooth
  let V : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ
  let qMin : ℝ := 1 - γ * μsc; have hγL_le : γ * L ≤ 1 := (le_div_iff₀ hL).mp hγ
  have hq_nn : 0 ≤ qMin := by dsimp only [qMin]; nlinarith
  let a : ℕ → ℕ := fun n ↦ ((Finset.range n).filter (fun k ↦ (τ k : ℝ) ≤ 0)).card
  have hstep : ∀ n, V n ≤ qMin ^ a n * V 0 + (γ ^ 2 * σ ^ 2) / (γ * μsc) := fun n ↦ by
    induction n with
    | zero =>
      rw [show a 0 = 0 by simp [a], pow_zero, one_mul]
      exact le_add_of_nonneg_right (by positivity)
    | succ n ih =>
      rw [show a (n + 1) = if (τ n : ℝ) ≤ 0 then a n + 1 else a n from card_good_succ τ 0 n]
      by_cases hn : (τ n : ℝ) ≤ 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
        have hn0 : τ n = 0 := by exact_mod_cast (le_antisymm hn (Nat.cast_nonneg _))
        have hγn : γSeq n = γ := delayAdaptiveStep_of_le hn
        have hrec_n := asyncSGD_stronglyConvex_recurrence hμsc hL hsc hsmooth hmin hvar
          τ γSeq x₀ hind hmeas hlaw (hγn ▸ hγ₀)
        have hW_coeff : 0 ≤ 1 / (γ * L) - 1 :=
          sub_nonneg.mpr ((one_le_div (mul_pos hγ₀ hL)).mpr hγL_le)
        have hWn_nn : 0 ≤ γ ^ 2 * ∫ ω, ‖gradF (x (n - 0) ω)‖ ^ 2 ∂μ := by positivity
        dsimp only [V, qMin, x] at hrec_n hWn_nn ih ⊢
        rw [hγn, hn0, show Finset.Ico (n - 0) n = ∅ by simp, Finset.sum_empty, Finset.sum_empty]
          at hrec_n
        have hmul := mul_le_mul_of_nonneg_left ih hq_nn
        have := (mul_pos hγ₀ hμsc).ne'
        have hid : (1 - γ * μsc) * (γ ^ 2 * σ ^ 2 / (γ * μsc)) + γ ^ 2 * σ ^ 2 =
            γ ^ 2 * σ ^ 2 / (γ * μsc) := by field_simp; ring
        rw [pow_succ']; linarith [mul_nonneg hW_coeff hWn_nn]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
        have hVn1 : V (n + 1) = V n := asyncSGD_integral_norm_sq_succ_of_step_zero gradf τ x₀ ξ
          xStar (delayAdaptiveStep_of_gt (not_le.mp hn))
        rwa [hVn1]
  have hnoise : (γ ^ 2 * σ ^ 2) / (γ * μsc) ≤ 2 * γ * σ ^ 2 / μsc := by
    have hγ0' := hγ₀.ne'
    rw [show (γ ^ 2 * σ ^ 2) / (γ * μsc) = γ * σ ^ 2 / μsc by field_simp,
      show 2 * γ * σ ^ 2 / μsc = 2 * (γ * σ ^ 2 / μsc) by ring]
    linarith [show 0 ≤ γ * σ ^ 2 / μsc by positivity]
  have hqV : qMin ^ a K * V 0 ≤ Real.exp (-(γ * μsc * (K : ℝ)) / 2) * ‖x₀ - xStar‖ ^ 2 := by
    rw [show V 0 = ‖x₀ - xStar‖ ^ 2 by simp [V, x]]
    exact mul_le_mul_of_nonneg_right
      (pow_one_sub_le_exp_half hγ₀ hμsc hq_nn hτ le_rfl hmin_τ) (sq_nonneg _)
  linarith [hstep K, hnoise, hqV]

private lemma asyncSGD_stronglyConvex_rate_pos [Nontrivial H] {μsc γ : ℝ}
    (hμsc : 0 < μsc) (hL : 0 < L) (hsc : StrongConvexOn Set.univ μsc F)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) (hmin : IsMinOn F Set.univ xStar)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ) (hind : iIndepFun ξ μ)
    (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D) (hτ : ∀ k, τ k ≤ τMax)
    (hτTh : 0 < τTh) (hK : 1 ≤ K) (hmin_τ : min (2 * avgDelay τ K) (τMax : ℝ) ≤ τTh)
    (hγ₀ : 0 < γ) (hγ : γ ≤ 1 / (L * (2 * τTh + 1))) :
    let γSeq := delayAdaptiveStep τ τTh γ; let x := asyncSGDIter gradf τ γSeq x₀ ξ
    ∫ ω, ‖x K ω - xStar‖ ^ 2 ∂μ ≤
      Real.exp (-(γ * μsc * (K : ℝ)) / 2) * ‖x₀ - xStar‖ ^ 2 + 2 * γ * σ ^ 2 / μsc := by
  intro γSeq x; have hμL : μsc ≤ L := hsc.le_of_hasLipschitzGrad hsmooth
  let V : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ
  let W : ℕ → ℝ := fun k ↦ γSeq k ^ 2 * ∫ ω, ‖gradF (x (k - τ k) ω)‖ ^ 2 ∂μ
  have hW_nn : ∀ k, 0 ≤ W k := fun k ↦
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  let d : ℕ := Nat.floor τTh; have hd_le : (d : ℝ) ≤ τTh := Nat.floor_le hτTh.le
  have hγL_mul : γ * L * (2 * τTh + 1) ≤ 1 := by
    have := (le_div_iff₀ (by positivity : 0 < L * (2 * τTh + 1))).mp hγ; linarith
  let qMin : ℝ := 1 - γ * μsc
  have hqMin_lt : qMin < 1 := by dsimp only [qMin]; linarith [mul_pos hγ₀ hμsc]
  have hq_pos : 0 < qMin := sub_pos.mpr (by
    have h1 := mul_le_mul_of_nonneg_left hμL hγ₀.le
    have h2 : γ * L < γ * L * (2 * τTh + 1) := by nlinarith [mul_pos hγ₀ hL]
    linarith)
  let q : ℕ → ℝ := fun k ↦ if (τ k : ℝ) ≤ τTh then qMin else 1
  let e : ℕ → ℝ := fun k ↦ if (τ k : ℝ) ≤ τTh then (1 + 2 * γ * τTh * L) * γ ^ 2 * σ ^ 2 else 0
  let p : ℝ := 2 * γ * τTh * L; let r : ℝ := 1 / (γ * L) + 2 * γ * τTh * L - 1
  have hp_nn : 0 ≤ p := by positivity
  have hq_ge : ∀ k, qMin ≤ q k := fun k ↦ by
    dsimp only [q]; split_ifs <;> [exact le_rfl; exact hqMin_lt.le]
  have hτq : (2 * d + 1 : ℝ) ≤ 1 / (1 - qMin) := by
    rw [show 1 - qMin = γ * μsc by dsimp only [qMin]; ring, le_div_iff₀ (mul_pos hγ₀ hμsc)]
    linarith [mul_le_mul (by linarith : (2 * d + 1 : ℝ) ≤ 2 * τTh + 1)
      (mul_le_mul_of_nonneg_left hμL hγ₀.le) (mul_pos hγ₀ hμsc).le (by positivity)]
  have hτp : (2 * d + 1 : ℝ) * p ≤ r := by
    have hsq := sq_mul_sq_add_le_one (mul_pos hγ₀ hL).le (by positivity : 0 ≤ 2 * τTh) hγL_mul
    have h2d := mul_le_mul_of_nonneg_right (by linarith : (2 * d + 1 : ℝ) ≤ 2 * τTh + 1) hp_nn
    have hdiff : 4 * γ * τTh ^ 2 * L ≤ 1 / (γ * L) - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ (mul_pos hγ₀ hL)]; nlinarith
    linarith [show (2 * τTh + 1) * p = 4 * γ * τTh ^ 2 * L + 2 * γ * τTh * L by
      dsimp only [p]; ring]
  have hrec : ∀ k, (0 : ℝ) + V (k + 1) ≤
      q k * V k + p * (∑ l ∈ Finset.Icc (k - d) k, W l) - r * W k + e k := fun k ↦ by
    rw [zero_add]; by_cases hk : (τ k : ℝ) ≤ τTh
    · have hγk : γSeq k = γ := delayAdaptiveStep_of_le hk
      have hrec_k := asyncSGD_stronglyConvex_recurrence hμsc hL hsc hsmooth hmin hvar
        τ γSeq x₀ hind hmeas hlaw (hγk ▸ hγ₀)
      have hbd :=
        delayed_sum_step_bound (σ := σ) hW_nn hL hγ₀ hk ((Nat.le_floor_iff hτTh.le).mpr hk)
      simp only [q, e, hk, ↓reduceIte]; dsimp only [V, W, qMin, p, r, d, x] at hrec_k hbd ⊢
      rw [hγk] at hrec_k hbd ⊢; linarith [hrec_k, hbd]
    · have hγk : γSeq k = 0 := delayAdaptiveStep_of_gt (not_le.mp hk)
      have hVk1 := asyncSGD_integral_norm_sq_succ_of_step_zero (μ := μ) gradf τ x₀ ξ xStar hγk
      simp only [q, e, W, hk, ↓reduceIte, hγk, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul, one_mul, mul_zero, sub_zero, add_zero]
      dsimp only [V, x] at hVk1 ⊢; rw [hVk1]
      linarith [mul_nonneg hp_nn (Finset.sum_nonneg (s := Finset.Icc (k - d) k) fun l _ ↦ hW_nn l)]
  have hseq := le_of_delayed_sum_nonneg (X := fun _ ↦ 0) (τ := fun _ ↦ d) (τMax := d)
    hW_nn (fun _ ↦ le_rfl) hp_nn hq_pos hqMin_lt hq_ge (fun _ ↦ le_rfl) hτq hτp hrec (K - 1)
  rw [Nat.sub_add_cancel hK] at hseq
  let a : ℕ → ℕ := fun n ↦ ((Finset.range n).filter (fun k ↦ (τ k : ℝ) ≤ τTh)).card
  have hQ_eq : ∀ n, cumProd q n = qMin ^ a n := fun n ↦ by
    induction n with
    | zero => simp [cumProd_zero, a]
    | succ n ih =>
      dsimp only [a] at ih ⊢
      rw [cumProd_succ, card_good_succ τ τTh n]
      by_cases hn : (τ n : ℝ) ≤ τTh <;> simp [q, hn, ih, pow_succ]
  let c : ℝ := (1 + 2 * γ * τTh * L) * γ ^ 2 * σ ^ 2
  have hA_le : ∀ n, cumProd q n * ∑ k ∈ Finset.range n, e k / cumProd q (k + 1) ≤
      c / (1 - qMin) := fun n ↦ by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
      exact div_nonneg (by positivity) (sub_pos.mpr hqMin_lt).le
    | succ n ih =>
      have hq_all : ∀ m, 0 < q m := fun m ↦ lt_of_lt_of_le hq_pos (hq_ge m)
      rw [Finset.sum_range_succ, mul_add, cumProd_succ,
        mul_div_cancel₀ _ (mul_pos (cumProd_pos hq_all n) (hq_all n)).ne']
      by_cases hn : (τ n : ℝ) ≤ τTh
      · simp only [q, e, hn, ↓reduceIte, c]; have := (sub_pos.mpr hqMin_lt).ne'
        have hid : qMin * (c / (1 - qMin)) + c = c / (1 - qMin) := by field_simp; ring
        have hmul := mul_le_mul_of_nonneg_left ih hq_pos.le; dsimp only [c] at hid hmul ⊢; linarith
      · have hqn : q n = 1 := by simp [q, hn]
        have hen : e n = 0 := by simp [e, hn]
        rw [hqn, hen, mul_one, add_zero]
        exact ih
  have hc_le : c ≤ 2 * γ ^ 2 * σ ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by have : 0 ≤ γ * L := (mul_pos hγ₀ hL).le; linarith) (sq_nonneg _)) (sq_nonneg _)
  have hnoise : c / (1 - qMin) ≤ 2 * γ * σ ^ 2 / μsc := by
    rw [show 1 - qMin = γ * μsc by dsimp only [qMin]; ring]; have hγ0' := hγ₀.ne'
    have h1 := div_le_div_of_nonneg_right hc_le (mul_pos hγ₀ hμsc).le
    have h2 : (2 * γ ^ 2 * σ ^ 2) / (γ * μsc) = 2 * γ * σ ^ 2 / μsc := by field_simp
    linarith
  have hQ_K : cumProd q K * V 0 ≤ Real.exp (-(γ * μsc * (K : ℝ)) / 2) * ‖x₀ - xStar‖ ^ 2 :=
    (show cumProd q K * V 0 = qMin ^ a K * ‖x₀ - xStar‖ ^ 2 by simp [hQ_eq K, V, x]).trans_le
      (mul_le_mul_of_nonneg_right (pow_one_sub_le_exp_half hγ₀ hμsc hq_pos.le hτ hτTh.le hmin_τ)
        (sq_nonneg _))
  rw [mul_add] at hseq; linarith [hseq, hQ_K, hA_le K, hnoise]

/-- Strongly convex convergence rate for asynchronous SGD with delay-adaptive step sizes:
`𝔼[‖x K - xStar‖ ^ 2] ≤ exp (-γ * μsc * K / 2) * ‖x₀ - xStar‖ ^ 2 + 2 * γ * σ ^ 2 / μsc`. -/
theorem asyncSGD_stronglyConvex_rate {μsc γ : ℝ} (hμsc : 0 < μsc) (hL : 0 < L)
    (hsc : StrongConvexOn Set.univ μsc F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hmin : IsMinOn F Set.univ xStar) (hvar : HasBoundedVarianceOracle gradF gradf D σ)
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D)
    (hτ : ∀ k, τ k ≤ τMax) (hτTh : 0 ≤ τTh) (hK : 1 ≤ K)
    (hmin_τ : min (2 * avgDelay τ K) (τMax : ℝ) ≤ τTh)
    (hγ₀ : 0 < γ) (hγ : γ ≤ 1 / (L * (2 * τTh + 1))) :
    let γSeq := delayAdaptiveStep τ τTh γ; let x := asyncSGDIter gradf τ γSeq x₀ ξ
    ∫ ω, ‖x K ω - xStar‖ ^ 2 ∂μ ≤
      Real.exp (-(γ * μsc * (K : ℝ)) / 2) * ‖x₀ - xStar‖ ^ 2 + 2 * γ * σ ^ 2 / μsc := by
  intro γSeq x; by_cases hsub : Subsingleton H
  · have hzero : ∫ ω, ‖x K ω - xStar‖ ^ 2 ∂μ = 0 := by
      rw [show (fun ω ↦ ‖x K ω - xStar‖ ^ 2) = fun _ ↦ 0 from funext fun ω ↦ by
        rw [Subsingleton.elim (x K ω) xStar, sub_self, norm_zero, sq, mul_zero], integral_zero]
    rw [hzero]; positivity
  · have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    rcases hτTh.eq_or_lt with rfl | hτ_pos
    · exact asyncSGD_stronglyConvex_rate_zero hμsc hL hsc hsmooth hmin hvar hind hmeas hlaw hτ
        hmin_τ hγ₀ (by simpa using hγ)
    · exact asyncSGD_stronglyConvex_rate_pos hμsc hL hsc hsmooth hmin hvar hind hmeas hlaw hτ
        hτ_pos hK hmin_τ hγ₀ hγ

/-- Iteration complexity of asynchronous SGD for convex `L`-smooth objectives. -/
theorem asyncSGD_convex_complexity {ε : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hε : 0 < ε)
    (hconv : ConvexOn ℝ Set.univ F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hmin : IsMinOn F Set.univ xStar) (hvar : HasBoundedVarianceOracle gradF gradf D σ)
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D)
    (hτ : ∀ k, τ k ≤ τMax) (hτTh : 0 ≤ τTh) (hmin_τ : min (2 * avgDelay τ K) (τMax : ℝ) ≤ τTh)
    (hK : 2 * max (L * (τTh * Real.sqrt 2 + 1) / ε)
      (2 * (Real.sqrt 2 + 1) * σ ^ 2 / ε ^ 2) * ‖x₀ - xStar‖ ^ 2 - 1 ≤ (K : ℝ)) :
    let γ := min (1 / (L * (τTh * Real.sqrt 2 + 1))) (ε / (2 * (Real.sqrt 2 + 1) * σ ^ 2))
    let γSeq := delayAdaptiveStep τ τTh γ; let x := asyncSGDIter gradf τ γSeq x₀ ξ
    ∫ ω, (F (weightedAvgIter γSeq x K ω) - F xStar) ∂μ ≤ ε := by
  intro γ γSeq x; have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
  have hrate := asyncSGD_convex_rate (xStar := xStar) (x₀ := x₀) hL hconv hsmooth hmin hvar
    hind hmeas hlaw hτ hτTh hmin_τ hγ_pos (min_le_left _ _)
  have h1 : Real.sqrt 2 + 1 ≠ 0 := by positivity
  have h2 := hσ.ne'
  have hγ0' := hγ_pos.ne'; have hε0' := hε.ne'
  have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hmul_n := mul_le_mul_of_nonneg_left (min_le_right _ _ : γ ≤ _) (by positivity :
    0 ≤ (1 + Real.sqrt 2) * σ ^ 2)
  have heq_n : (1 + Real.sqrt 2) * (ε / (2 * (Real.sqrt 2 + 1) * σ ^ 2)) * σ ^ 2 = ε / 2 := by
    field_simp; ring
  have hmax_ε : (1 / γ) / ε = max (L * (τTh * Real.sqrt 2 + 1) / ε)
      (2 * (Real.sqrt 2 + 1) * σ ^ 2 / ε ^ 2) := by
    rw [one_div_min_eq_max (by positivity) (by positivity), one_div_one_div, one_div_div,
      max_div_of_nonneg hε.le]; congr 1; ring
  have hK_rew : 2 * ‖x₀ - xStar‖ ^ 2 / (γ * ε) = 2 * max (L * (τTh * Real.sqrt 2 + 1) / ε)
      (2 * (Real.sqrt 2 + 1) * σ ^ 2 / ε ^ 2) * ‖x₀ - xStar‖ ^ 2 := by rw [← hmax_ε]; field_simp
  have hinv_le : 2 * ‖x₀ - xStar‖ ^ 2 / (γ * ε) ≤ ((K + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hmul_k := mul_le_mul_of_nonneg_left hinv_le (mul_pos hγ_pos hε).le
  have heq_k : γ * ε * (2 * ‖x₀ - xStar‖ ^ 2 / (γ * ε)) = 2 * ‖x₀ - xStar‖ ^ 2 := by field_simp
  have hfirst : ‖x₀ - xStar‖ ^ 2 / (γ * ((K + 1 : ℕ) : ℝ)) ≤ ε / 2 := by
    rw [div_le_iff₀ (mul_pos hγ_pos hK1_pos)]; linarith
  dsimp only [γSeq, x] at hrate ⊢; linarith

/-- Iteration complexity of asynchronous SGD for `μsc`-strongly convex `L`-smooth objectives. -/
theorem asyncSGD_stronglyConvex_complexity {μsc ε : ℝ} (hμsc : 0 < μsc) (hL : 0 < L) (hσ : 0 < σ)
    (hε : 0 < ε) (hsc : StrongConvexOn Set.univ μsc F)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) (hmin : IsMinOn F Set.univ xStar)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ) (hind : iIndepFun ξ μ)
    (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D) (hτ : ∀ k, τ k ≤ τMax)
    (hτTh : 0 ≤ τTh) (hmin_τ : min (2 * avgDelay τ K) (τMax : ℝ) ≤ τTh)
    (hK : 2 * max (L * (2 * τTh + 1) / μsc) (4 * σ ^ 2 / (μsc ^ 2 * ε)) *
      Real.log (2 * ‖x₀ - xStar‖ ^ 2 / ε) ≤ (K : ℝ)) :
    let γ := min (1 / (L * (2 * τTh + 1))) (ε * μsc / (4 * σ ^ 2))
    let γSeq := delayAdaptiveStep τ τTh γ; let x := asyncSGDIter gradf τ γSeq x₀ ξ
    ∫ ω, ‖x K ω - xStar‖ ^ 2 ∂μ ≤ ε := by
  intro γ γSeq x; have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
  have hfirst := exp_bound_of_log_step hμsc hε hγ_pos (Nat.cast_nonneg K) rfl hK
  rcases Nat.eq_zero_or_pos K with rfl | hK1
  · simp only [Nat.cast_zero, mul_zero, neg_zero, zero_div, Real.exp_zero, one_mul] at hfirst
    have hx0 : ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ = ‖x₀ - xStar‖ ^ 2 := by simp [x]
    linarith
  · have hrate := asyncSGD_stronglyConvex_rate (xStar := xStar) (x₀ := x₀) hμsc hL hsc hsmooth
      hmin hvar hind hmeas hlaw hτ hτTh hK1 hmin_τ hγ_pos (min_le_left _ _)
    have hσ0 := hσ.ne'; have hμ0 := hμsc.ne'
    have hmul := mul_le_mul_of_nonneg_left (min_le_right _ _ : γ ≤ _)
      (by positivity : 0 ≤ 2 * σ ^ 2 / μsc)
    have heq : 2 * σ ^ 2 / μsc * (ε * μsc / (4 * σ ^ 2)) = ε / 2 := by field_simp; ring
    have hrew : 2 * γ * σ ^ 2 / μsc = 2 * σ ^ 2 / μsc * γ := by ring
    dsimp only [γSeq, x] at hrate ⊢; linarith

/-- Fixed-horizon convergence rate of asynchronous SGD for convex `L`-smooth objectives. -/
theorem asyncSGD_convex_fixed_horizon (hL : 0 < L) (hσ : 0 < σ) (hx₀ : x₀ ≠ xStar)
    (hconv : ConvexOn ℝ Set.univ F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hmin : IsMinOn F Set.univ xStar) (hvar : HasBoundedVarianceOracle gradF gradf D σ)
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D)
    (hτ : ∀ k, τ k ≤ τMax) (hτTh : 0 ≤ τTh) (hmin_τ : min (2 * avgDelay τ K) (τMax : ℝ) ≤ τTh) :
    let γ := min (1 / (L * (τTh * Real.sqrt 2 + 1)))
      (‖x₀ - xStar‖ / (σ * Real.sqrt (Real.sqrt 2 + 1) * Real.sqrt ((K + 1 : ℕ) : ℝ)))
    let γSeq := delayAdaptiveStep τ τTh γ; let x := asyncSGDIter gradf τ γSeq x₀ ξ
    ∫ ω, (F (weightedAvgIter γSeq x K ω) - F xStar) ∂μ ≤
      L * (τTh * Real.sqrt 2 + 1) * ‖x₀ - xStar‖ ^ 2 / ((K + 1 : ℕ) : ℝ) +
        2 * Real.sqrt (Real.sqrt 2 + 1) * σ * ‖x₀ - xStar‖ / Real.sqrt ((K + 1 : ℕ) : ℝ) := by
  intro γ γSeq x; have hnorm_pos : 0 < ‖x₀ - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₀)
  have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hsK_pos := Real.sqrt_pos.mpr hK1_pos
  have hs21_pos := Real.sqrt_pos.mpr (by positivity : 0 < Real.sqrt 2 + 1)
  have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
  have hrate := asyncSGD_convex_rate (xStar := xStar) (x₀ := x₀) hL hconv hsmooth hmin hvar
    hind hmeas hlaw hτ hτTh hmin_τ hγ_pos (min_le_left _ _)
  have hsq21 := Real.mul_self_sqrt (by positivity : 0 ≤ Real.sqrt 2 + 1)
  have hsqK := Real.mul_self_sqrt hK1_pos.le; have hσ0 := hσ.ne'; have hs21_ne := hs21_pos.ne'
  have hsK_ne := hsK_pos.ne'; have hK_ne := hK1_pos.ne'; have hγ_ne := hγ_pos.ne'
  have hn_ne := hnorm_pos.ne'
  have hnoise : (1 + Real.sqrt 2) * γ * σ ^ 2 ≤
      (1 + Real.sqrt 2) * σ ^ 2 *
        (‖x₀ - xStar‖ / (σ * Real.sqrt (Real.sqrt 2 + 1) * Real.sqrt ((K + 1 : ℕ) : ℝ))) := by
    have hm := mul_le_mul_of_nonneg_left (min_le_right _ _ : γ ≤ _)
      (by positivity : 0 ≤ (1 + Real.sqrt 2) * σ ^ 2)
    linarith
  have heq_n : (1 + Real.sqrt 2) * σ ^ 2 *
      (‖x₀ - xStar‖ / (σ * Real.sqrt (Real.sqrt 2 + 1) * Real.sqrt ((K + 1 : ℕ) : ℝ))) =
      Real.sqrt (Real.sqrt 2 + 1) * σ * ‖x₀ - xStar‖ / Real.sqrt ((K + 1 : ℕ) : ℝ) := by
    field_simp; nlinarith [hsq21]
  have hinv_le : 1 / γ ≤ L * (τTh * Real.sqrt 2 + 1) +
      σ * Real.sqrt (Real.sqrt 2 + 1) * Real.sqrt ((K + 1 : ℕ) : ℝ) / ‖x₀ - xStar‖ := by
    rw [one_div_min_eq_max (by positivity) (by positivity), one_div_one_div, one_div_div]
    exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  have hmul := mul_le_mul_of_nonneg_right hinv_le
    (by positivity : 0 ≤ ‖x₀ - xStar‖ ^ 2 / ((K + 1 : ℕ) : ℝ))
  have hlhs : 1 / γ * (‖x₀ - xStar‖ ^ 2 / ((K + 1 : ℕ) : ℝ)) =
      ‖x₀ - xStar‖ ^ 2 / (γ * ((K + 1 : ℕ) : ℝ)) := by field_simp
  have hdiv : Real.sqrt ((K + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) =
      1 / Real.sqrt ((K + 1 : ℕ) : ℝ) := by nth_rw 2 [← hsqK]; field_simp
  have hrhs : (L * (τTh * Real.sqrt 2 + 1) +
      σ * Real.sqrt (Real.sqrt 2 + 1) * Real.sqrt ((K + 1 : ℕ) : ℝ) / ‖x₀ - xStar‖) *
      (‖x₀ - xStar‖ ^ 2 / ((K + 1 : ℕ) : ℝ)) =
      L * (τTh * Real.sqrt 2 + 1) * ‖x₀ - xStar‖ ^ 2 / ((K + 1 : ℕ) : ℝ) +
      Real.sqrt (Real.sqrt 2 + 1) * σ * ‖x₀ - xStar‖ / Real.sqrt ((K + 1 : ℕ) : ℝ) := by
    have ha : (L * (τTh * Real.sqrt 2 + 1) +
        σ * Real.sqrt (Real.sqrt 2 + 1) * Real.sqrt ((K + 1 : ℕ) : ℝ) / ‖x₀ - xStar‖) *
        (‖x₀ - xStar‖ ^ 2 / ((K + 1 : ℕ) : ℝ)) =
        L * (τTh * Real.sqrt 2 + 1) * ‖x₀ - xStar‖ ^ 2 / ((K + 1 : ℕ) : ℝ) +
        (σ * Real.sqrt (Real.sqrt 2 + 1) * ‖x₀ - xStar‖) *
          (Real.sqrt ((K + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) := by field_simp
    rw [ha, hdiv]; ring
  have htwo : 2 * Real.sqrt (Real.sqrt 2 + 1) * σ * ‖x₀ - xStar‖ /
      Real.sqrt ((K + 1 : ℕ) : ℝ) =
      2 * (Real.sqrt (Real.sqrt 2 + 1) * σ * ‖x₀ - xStar‖ /
        Real.sqrt ((K + 1 : ℕ) : ℝ)) := by ring
  dsimp only [γSeq, x] at hrate ⊢; linarith

/-- Fixed-horizon convergence rate of asynchronous SGD for `μsc`-strongly convex `L`-smooth
objectives. -/
theorem asyncSGD_stronglyConvex_fixed_horizon {μsc : ℝ} (hμsc : 0 < μsc) (hL : 0 < L)
    (hσ : 0 < σ) (hK1 : 1 ≤ K) (hsc : StrongConvexOn Set.univ μsc F)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) (hmin : IsMinOn F Set.univ xStar)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ) (hind : iIndepFun ξ μ)
    (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D) (hτ : ∀ k, τ k ≤ τMax)
    (hτTh : 0 ≤ τTh) (hmin_τ : min (2 * avgDelay τ K) (τMax : ℝ) ≤ τTh) :
    let γ := min (1 / (L * (2 * τTh + 1)))
      (2 / (μsc * (K : ℝ)) * Real.log (1 + μsc ^ 2 * (K : ℝ) * ‖x₀ - xStar‖ ^ 2 / (4 * σ ^ 2)))
    let γSeq := delayAdaptiveStep τ τTh γ; let x := asyncSGDIter gradf τ γSeq x₀ ξ
    ∫ ω, ‖x K ω - xStar‖ ^ 2 ∂μ ≤
      Real.exp (-(μsc * (K : ℝ)) / (2 * L * (2 * τTh + 1))) * ‖x₀ - xStar‖ ^ 2 +
        (4 * σ ^ 2 / (μsc ^ 2 * (K : ℝ))) *
          (1 + Real.log (1 + μsc ^ 2 * (K : ℝ) * ‖x₀ - xStar‖ ^ 2 / (4 * σ ^ 2))) := by
  intro γ γSeq x
  by_cases hx₀ : x₀ = xStar
  · have hγ0 : γ = 0 := by
      simp only [γ, hx₀, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, zero_div, add_zero, Real.log_one, min_eq_right_iff]
      positivity
    have hx_eq : ∀ n ω, x n ω = xStar := by
      intro n; induction n with
      | zero => intro ω; simp [x, hx₀]
      | succ n ih =>
        intro ω; dsimp only [x] at ih ⊢
        rw [asyncSGDIter_succ_of_step_zero gradf τ x₀ ξ
          (by simp [γSeq, delayAdaptiveStep_def, hγ0]), ih ω]
    have hint0 : ∫ ω, ‖x K ω - xStar‖ ^ 2 ∂μ = 0 := by simp [hx_eq K]
    rw [hint0, hx₀]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_div, add_zero, Real.log_one, zero_add]
    positivity
  · have hnorm_pos : 0 < ‖x₀ - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₀)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hK1
    let C : ℝ := 1 + μsc ^ 2 * (K : ℝ) * ‖x₀ - xStar‖ ^ 2 / (4 * σ ^ 2)
    have hlog_pos := Real.log_pos (show 1 < C by dsimp only [C]; linarith
      [show 0 < μsc ^ 2 * (K : ℝ) * ‖x₀ - xStar‖ ^ 2 / (4 * σ ^ 2) by positivity])
    have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
    have hrate := asyncSGD_stronglyConvex_rate (xStar := xStar) (x₀ := x₀) hμsc hL hsc hsmooth
      hmin hvar hind hmeas hlaw hτ hτTh hK1 hmin_τ hγ_pos (min_le_left _ _)
    dsimp only [γSeq, x] at hrate ⊢
    rcases le_total (1 / (L * (2 * τTh + 1))) (2 / (μsc * (K : ℝ)) * Real.log C) with hAB | hBA
    · have hγ_eq : γ = 1 / (L * (2 * τTh + 1)) := min_eq_left hAB
      have hden : L * (2 * τTh + 1) ≠ 0 := by positivity
      have hμ0 := hμsc.ne'; have hK0 := hK_pos.ne'
      have hfirst : Real.exp (-(γ * μsc * (K : ℝ)) / 2) * ‖x₀ - xStar‖ ^ 2 =
          Real.exp (-(μsc * (K : ℝ)) / (2 * L * (2 * τTh + 1))) * ‖x₀ - xStar‖ ^ 2 := by
        rw [hγ_eq]; congr 2; field_simp
      have h1 := mul_le_mul_of_nonneg_left (hγ_eq ▸ hAB) (by positivity : 0 ≤ 2 * σ ^ 2 / μsc)
      have h2 : 2 * σ ^ 2 / μsc * (2 / (μsc * (K : ℝ)) * Real.log C) =
          (4 * σ ^ 2 / (μsc ^ 2 * (K : ℝ))) * Real.log C := by field_simp; ring
      have h3 : 0 ≤ 4 * σ ^ 2 / (μsc ^ 2 * (K : ℝ)) := by positivity
      linarith [show 2 * γ * σ ^ 2 / μsc = 2 * σ ^ 2 / μsc * γ by ring]
    · have hγ_eq : γ = 2 / (μsc * (K : ℝ)) * Real.log C := min_eq_right hBA
      have hμ0 := hμsc.ne'; have hK0 := hK_pos.ne'; have hσ0 := hσ.ne'; have hn0 := hnorm_pos.ne'
      have harg : -(γ * μsc * (K : ℝ)) / 2 = -Real.log C := by rw [hγ_eq]; field_simp
      have hinv := inv_anti₀
        (by positivity : 0 < μsc ^ 2 * (K : ℝ) * ‖x₀ - xStar‖ ^ 2 / (4 * σ ^ 2))
        (show μsc ^ 2 * (K : ℝ) * ‖x₀ - xStar‖ ^ 2 / (4 * σ ^ 2) ≤ C by dsimp only [C]; linarith)
      have hmul := mul_le_mul_of_nonneg_right hinv (sq_nonneg ‖x₀ - xStar‖)
      have heq : (μsc ^ 2 * (K : ℝ) * ‖x₀ - xStar‖ ^ 2 / (4 * σ ^ 2))⁻¹ * ‖x₀ - xStar‖ ^ 2 =
          4 * σ ^ 2 / (μsc ^ 2 * (K : ℝ)) := by field_simp
      have hfirst : Real.exp (-(γ * μsc * (K : ℝ)) / 2) * ‖x₀ - xStar‖ ^ 2 ≤
          4 * σ ^ 2 / (μsc ^ 2 * (K : ℝ)) := by
        rw [harg, Real.exp_neg, Real.exp_log (by dsimp only [C]; positivity)]; linarith
      have hsecond : 2 * γ * σ ^ 2 / μsc = (4 * σ ^ 2 / (μsc ^ 2 * (K : ℝ))) * Real.log C := by
        rw [hγ_eq]; field_simp; ring
      linarith [show 0 ≤ Real.exp (-(μsc * (K : ℝ)) / (2 * L * (2 * τTh + 1))) *
        ‖x₀ - xStar‖ ^ 2 by positivity]

/-- Smooth non-convex convergence rate for asynchronous SGD with delay-adaptive step sizes:
for any global lower bound `FStar ≤ F` and `0 < γ ≤ 1 / (2 * L * (τTh + 1))`, the
step-size-weighted average expected squared gradient norm satisfies
`(∑ γ_k)⁻¹ * ∑ γ_k * 𝔼[‖gradF (x k)‖ ^ 2] ≤ 4 * (F x₀ - FStar) / (γ * (K + 1)) +
6 * γ * L * σ ^ 2`. -/
theorem asyncSGD_nonconvex_rate {FStar γ : ℝ} (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) (hlow : ∀ x : H, FStar ≤ F x)
    (hvar : HasBoundedVarianceOracle gradF gradf D σ) (hind : iIndepFun ξ μ)
    (hmeas : ∀ j, Measurable (ξ j)) (hlaw : ∀ j, μ.map (ξ j) = D) (hτ : ∀ k, τ k ≤ τMax)
    (hτTh : 0 ≤ τTh) (hmin_τ : min (2 * avgDelay τ K) (τMax : ℝ) ≤ τTh)
    (hγ₀ : 0 < γ) (hγ : γ ≤ 1 / (2 * L * (τTh + 1))) :
    let γSeq := delayAdaptiveStep τ τTh γ; let x := asyncSGDIter gradf τ γSeq x₀ ξ
    (∑ k ∈ Finset.range (K + 1), γSeq k)⁻¹ *
        ∑ k ∈ Finset.range (K + 1), γSeq k * ∫ ω, ‖gradF (x k ω)‖ ^ 2 ∂μ ≤
      4 * (F x₀ - FStar) / (γ * ((K + 1 : ℕ) : ℝ)) + 6 * γ * L * σ ^ 2 := by
  intro γSeq x
  let d : ℕ := Nat.floor τTh
  have hd_le : (d : ℝ) ≤ τTh := Nat.floor_le hτTh
  let V : ℕ → ℝ := fun k ↦ ∫ ω, (F (x k ω) - FStar) ∂μ
  let W : ℕ → ℝ := fun k ↦ γSeq k ^ 2 * ∫ ω, ‖gradF (x (k - τ k) ω)‖ ^ 2 ∂μ
  let X : ℕ → ℝ := fun k ↦ (γSeq k / 2) * ∫ ω, ‖gradF (x k ω)‖ ^ 2 ∂μ
  let p : ℝ := γ * τTh * L ^ 2
  let r : ℝ := 1 / (4 * γ) + γ * τTh * L ^ 2
  let e : ℝ := (γ ^ 2 * L + γ ^ 3 * τTh * L ^ 2) * σ ^ 2
  have hV_nn : ∀ k, 0 ≤ V k := fun k ↦ integral_nonneg fun ω ↦ sub_nonneg.mpr (hlow (x k ω))
  have hW_nn : ∀ k, 0 ≤ W k := fun k ↦
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hp_nn : 0 ≤ p := by positivity
  have h2γL : 2 * γ * L * (τTh + 1) ≤ 1 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * L * (τTh + 1))).mp hγ; linarith
  have h2γLτ : 2 * γ * L * τTh ≤ 1 := by nlinarith [mul_pos hγ₀ hL]
  have hpr : ∀ _k : ℕ, ∑ _l ∈ Finset.range (d + 1), p ≤ r := fun _ ↦ by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_le := mul_le_mul_of_nonneg_right
      (by push_cast; linarith : ((d + 1 : ℕ) : ℝ) ≤ τTh + 1) hp_nn
    have hsq : (2 * γ * L * τTh) ^ 2 ≤ 1 := by nlinarith [mul_nonneg (mul_pos hγ₀ hL).le hτTh]
    have hdiff : γ * τTh ^ 2 * L ^ 2 ≤ 1 / (4 * γ) := by
      rw [le_div_iff₀ (by positivity : 0 < 4 * γ)]; nlinarith
    linarith [show (τTh + 1) * p = γ * τTh ^ 2 * L ^ 2 + γ * τTh * L ^ 2 by dsimp only [p]; ring]
  have hrec : ∀ k, X k + V (k + 1) ≤
      V k + p * (∑ l ∈ Finset.Icc (k - d) k, W l) - r * W k + e := fun k ↦ by
    have hrec_k := asyncSGD_nonconvex_recurrence hL hsmooth hlow hvar τ x₀
      hind hmeas hlaw hτTh hγ₀ hγ k
    by_cases hk : (τ k : ℝ) ≤ τTh
    · have hW_le := sum_Ico_add_self_le_Icc hW_nn ((Nat.le_floor_iff hτTh).mpr hk)
      have hγ_le := sum_Ico_step_sq_le hγ₀ hk
      have hW_sub : ∑ l ∈ Finset.Ico (k - τ k) k, W l ≤
          ∑ l ∈ Finset.Icc (k - d) k, W l - W k := by linarith [hW_le]
      have hcoeff_le : γ * (τ k : ℝ) * L ^ 2 ≤ γ * τTh * L ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hγ₀.le) (sq_nonneg L)
      have h1 : γ * (τ k : ℝ) * L ^ 2 * ∑ l ∈ Finset.Ico (k - τ k) k, W l ≤
          (γ * τTh * L ^ 2) * (∑ l ∈ Finset.Icc (k - d) k, W l - W k) :=
        (mul_le_mul_of_nonneg_right hcoeff_le (Finset.sum_nonneg fun l _ ↦ hW_nn l)).trans
          (mul_le_mul_of_nonneg_left hW_sub hp_nn)
      have h2_in : γ ^ 2 * L + γ * L ^ 2 * ∑ l ∈ Finset.Ico (k - τ k) k, γSeq l ^ 2 ≤
          γ ^ 2 * L + γ ^ 3 * τTh * L ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hγ_le (by positivity : 0 ≤ γ * L ^ 2)
        dsimp only [γSeq]
        linarith [show γ * L ^ 2 * (τTh * γ ^ 2) = γ ^ 3 * τTh * L ^ 2 by ring]
      have h2 := mul_le_mul_of_nonneg_right h2_in (sq_nonneg σ)
      simp only [hk, ↓reduceIte] at hrec_k
      dsimp only [V, W, X, p, r, e, d, γSeq, x] at hrec_k h1 h2 ⊢
      rw [delayAdaptiveStep_of_le hk] at hrec_k h1 ⊢
      linarith
    · have hγk : delayAdaptiveStep τ τTh γ k = 0 := delayAdaptiveStep_of_gt (not_le.mp hk)
      simp only [hk, ↓reduceIte] at hrec_k
      dsimp only [V, W, X, p, r, e, γSeq, x] at hrec_k ⊢
      rw [hγk] at hrec_k ⊢
      linarith [hrec_k, mul_nonneg hp_nn
        (Finset.sum_nonneg (s := Finset.Icc (k - d) k) fun l _ ↦ hW_nn l),
        show 0 ≤ e by positivity]
  have hsum_X := sum_le_of_delayed_sum_one hV_nn hW_nn (fun _ ↦ hp_nn) (fun _ ↦ le_rfl) hpr hrec K
  have he_le : e ≤ (3 / 2) * γ ^ 2 * L * σ ^ 2 := by
    dsimp only [e]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg σ)
    have hmul := mul_le_mul_of_nonneg_left h2γLτ (by positivity : 0 ≤ γ ^ 2 * L / 2)
    linarith
  have hsum_e : ∑ _k ∈ Finset.range (K + 1), e ≤
      ((K + 1 : ℕ) : ℝ) * ((3 / 2) * γ ^ 2 * L * σ ^ 2) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left he_le (Nat.cast_nonneg _)
  have hrewX : 2 * ∑ k ∈ Finset.range (K + 1), X k =
      ∑ k ∈ Finset.range (K + 1), γSeq k * ∫ ω, ‖gradF (x k ω)‖ ^ 2 ∂μ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [X]; ring
  have hV0 : V 0 = F x₀ - FStar := by simp [V, x]
  have hF0_nn : 0 ≤ F x₀ - FStar := sub_nonneg.mpr (hlow x₀)
  have hnum_le : ∑ k ∈ Finset.range (K + 1), γSeq k * ∫ ω, ‖gradF (x k ω)‖ ^ 2 ∂μ ≤
      2 * (F x₀ - FStar) + 3 * ((K + 1 : ℕ) : ℝ) * γ ^ 2 * L * σ ^ 2 := by
    linarith [hsum_X, hsum_e, hrewX, hV0]
  let S : ℝ := ∑ k ∈ Finset.range (K + 1), γSeq k
  have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hS_ge : γ * (((K + 1 : ℕ) : ℝ) / 2) ≤ S :=
    delay_sum_step_sum_le τ γ τTh hγ₀ hτ hτTh hmin_τ
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS_ge
  have h1 : S⁻¹ * ∑ k ∈ Finset.range (K + 1), γSeq k * ∫ ω, ‖gradF (x k ω)‖ ^ 2 ∂μ ≤
      (2 * (F x₀ - FStar) + 3 * ((K + 1 : ℕ) : ℝ) * γ ^ 2 * L * σ ^ 2) / S := by
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hnum_le hS_pos.le
  have h2 := h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hS_ge)
  have hγ_ne := hγ₀.ne'; have hK_ne := hK1_pos.ne'
  exact h2.trans_eq (by field_simp; ring)

end Theorems

/-! ### Concrete intended-domain non-vacuity witness -/

section Witness

/-- Concrete intended-domain witness instantiating the `M`-worker average-delay bound and the
convex, strongly convex, and smooth non-convex convergence rate, iteration complexity, and
fixed-horizon theorems on `EuclideanSpace ℝ (Fin 2)` with quadratic objective
`F(x) = (1 / 2) * ‖x‖ ^ 2`, i.i.d. canonical Rademacher noise
`TauCeti.Probability.rademacherMeasure` on `Measure.infinitePi`, unit gradient-noise bound
`σ = 1`, nonzero initial iterate `x₀`, and `2`-worker alternating delays `τ k = k % 2`
(`τMax = 1`, `τTh = 1`). -/
theorem asyncSGD_rademacher_witness :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let gradf : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x z ↦ x + z • e₀
    let τ : ℕ → ℕ := fun k ↦ k % 2
    let D : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ D)
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
    x₀ ≠ 0 ∧ StrongConvexOn Set.univ (1 : ℝ) F ∧ ConvexOn ℝ Set.univ F ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) F id ∧ IsMinOn F Set.univ 0 ∧
      HasBoundedVarianceOracle id gradf D 1 ∧ iIndepFun ξ μ ∧
      (∀ K : ℕ, avgDelay τ K ≤ (2 : ℝ) - 1) ∧
      (∀ K : ℕ, let γ := (1 : ℝ) / (Real.sqrt 2 + 1); let γSeq := delayAdaptiveStep τ 1 γ
        let x := asyncSGDIter gradf τ γSeq x₀ ξ; ∫ ω, (F (weightedAvgIter γSeq x K ω) - F 0) ∂μ ≤
          ‖x₀ - 0‖ ^ 2 / (γ * ((K + 1 : ℕ) : ℝ)) + (1 + Real.sqrt 2) * γ * 1 ^ 2) ∧
      (∀ K : ℕ, 1 ≤ K → let γ := (1 : ℝ) / 3; let γSeq := delayAdaptiveStep τ 1 γ
        let x := asyncSGDIter gradf τ γSeq x₀ ξ; ∫ ω, ‖x K ω - 0‖ ^ 2 ∂μ ≤
          Real.exp (-(γ * 1 * (K : ℝ)) / 2) * ‖x₀ - 0‖ ^ 2 + 2 * γ * 1 ^ 2 / 1) ∧
      (∀ K : ℕ, 2 * max (1 * (1 * Real.sqrt 2 + 1) / (1 / 4 : ℝ))
          (2 * (Real.sqrt 2 + 1) * 1 ^ 2 / (1 / 4 : ℝ) ^ 2) * ‖x₀ - 0‖ ^ 2 - 1 ≤ (K : ℝ) →
        let γ := min (1 / (1 * (1 * Real.sqrt 2 + 1)))
          ((1 / 4 : ℝ) / (2 * (Real.sqrt 2 + 1) * 1 ^ 2))
        let γSeq := delayAdaptiveStep τ 1 γ; let x := asyncSGDIter gradf τ γSeq x₀ ξ
        ∫ ω, (F (weightedAvgIter γSeq x K ω) - F 0) ∂μ ≤ 1 / 4) ∧
      (∀ K : ℕ, 2 * max (1 * (2 * 1 + 1) / 1) (4 * 1 ^ 2 / (1 ^ 2 * (1 / 4 : ℝ))) *
          Real.log (2 * ‖x₀ - 0‖ ^ 2 / (1 / 4 : ℝ)) ≤ (K : ℝ) →
        let γ := min (1 / (1 * (2 * 1 + 1))) ((1 / 4 : ℝ) * 1 / (4 * 1 ^ 2))
        let γSeq := delayAdaptiveStep τ 1 γ; let x := asyncSGDIter gradf τ γSeq x₀ ξ
        ∫ ω, ‖x K ω - 0‖ ^ 2 ∂μ ≤ 1 / 4) ∧
      (let γ := min (1 / (1 * (1 * Real.sqrt 2 + 1)))
          (‖x₀ - 0‖ / (1 * Real.sqrt (Real.sqrt 2 + 1) * Real.sqrt ((4 + 1 : ℕ) : ℝ)))
       let γSeq := delayAdaptiveStep τ 1 γ; let x := asyncSGDIter gradf τ γSeq x₀ ξ
       ∫ ω, (F (weightedAvgIter γSeq x 4 ω) - F 0) ∂μ ≤
         1 * (1 * Real.sqrt 2 + 1) * ‖x₀ - 0‖ ^ 2 / ((4 + 1 : ℕ) : ℝ) +
           2 * Real.sqrt (Real.sqrt 2 + 1) * 1 * ‖x₀ - 0‖ / Real.sqrt ((4 + 1 : ℕ) : ℝ)) ∧
      (let γ := min (1 / (1 * (2 * 1 + 1)))
          (2 / (1 * (4 : ℝ)) * Real.log (1 + 1 ^ 2 * (4 : ℝ) * ‖x₀ - 0‖ ^ 2 / (4 * 1 ^ 2)))
       let γSeq := delayAdaptiveStep τ 1 γ; let x := asyncSGDIter gradf τ γSeq x₀ ξ
       ∫ ω, ‖x 4 ω - 0‖ ^ 2 ∂μ ≤
         Real.exp (-(1 * (4 : ℝ)) / (2 * 1 * (2 * 1 + 1))) * ‖x₀ - 0‖ ^ 2 +
           (4 * 1 ^ 2 / (1 ^ 2 * (4 : ℝ))) *
             (1 + Real.log (1 + 1 ^ 2 * (4 : ℝ) * ‖x₀ - 0‖ ^ 2 / (4 * 1 ^ 2)))) ∧
      (∀ K : ℕ, let γ := (1 : ℝ) / 4; let γSeq := delayAdaptiveStep τ 1 γ
        let x := asyncSGDIter gradf τ γSeq x₀ ξ
        (∑ k ∈ Finset.range (K + 1), γSeq k)⁻¹ *
            ∑ k ∈ Finset.range (K + 1), γSeq k * ∫ ω, ‖id (x k ω)‖ ^ 2 ∂μ ≤
          4 * (F x₀ - F 0) / (γ * ((K + 1 : ℕ) : ℝ)) + 6 * γ * 1 * 1 ^ 2) := by
  intro F e₀ x₀ gradf τ D μ ξ
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h1 : x₀ 1 = 0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h; simp [x₀] at h1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hsc : StrongConvexOn Set.univ (1 : ℝ) F := by
    simpa [F] using TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin 2)) (1 : ℝ)
  have hconv : ConvexOn ℝ Set.univ F := strongConvexOn_zero.mp (hsc.mono zero_le_one)
  have hsmooth : TauCeti.HasLipschitzGrad (1 : ℝ) F id := by
    rw [show F = fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 2 from
      funext fun y ↦ by simp [F, div_eq_inv_mul]]; exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hmin : IsMinOn F Set.univ 0 := fun y _ ↦ by change F 0 ≤ F y; simp [F]
  have hvar : HasBoundedVarianceOracle id gradf D 1 := by
    refine ⟨zero_le_one, (continuous_fst.add (continuous_snd.smul continuous_const)).measurable,
      fun x ↦ ⟨TauCeti.Probability.integrable_rademacherMeasure _, ?_⟩,
      fun x ↦ ⟨TauCeti.Probability.integrable_rademacherMeasure _, ?_⟩⟩
    · rw [TauCeti.Probability.integral_rademacherMeasure]
      ext i; simp [gradf]; ring
    · rw [TauCeti.Probability.integral_rademacherMeasure]
      simp [gradf, he₀_norm]; norm_num
  have hmeas : ∀ j, Measurable (ξ j) := fun j ↦ measurable_pi_apply j
  have hind : iIndepFun ξ μ := ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hlaw : ∀ j, μ.map (ξ j) = D := fun j ↦
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ D) j
  have hτ : ∀ k, τ k ≤ 1 := fun k ↦ Nat.le_of_lt_succ (Nat.mod_lt k (by norm_num))
  have hτ_le : ∀ k, τ k ≤ k := fun k ↦ Nat.mod_le k 2
  let w : ℕ → Fin 2 := fun k ↦ ⟨k % 2, Nat.mod_lt k (by norm_num)⟩
  have hsep : ∀ ⦃k₁ k₂ : ℕ⦄, k₁ < k₂ → w k₁ = w k₂ → k₁ < k₂ - τ k₂ := fun k₁ k₂ hlt hw ↦ by
    have hmod : k₁ % 2 = k₂ % 2 := congrArg Fin.val hw
    dsimp only [τ]; omega
  have hmin_τ : ∀ K, min (2 * avgDelay τ K) ((1 : ℕ) : ℝ) ≤ 1 := fun _ ↦ by simp
  exact ⟨hx₀, hsc, hconv, hsmooth, hmin, hvar, hind,
    fun K ↦ avgDelay_le_sub_one_of_workers (w := w) hτ_le hsep K,
    fun K ↦ asyncSGD_convex_rate (xStar := 0) (x₀ := x₀) zero_lt_one hconv hsmooth hmin hvar
      hind hmeas hlaw hτ zero_le_one (hmin_τ K) (by positivity) (le_of_eq (by ring)),
    fun K hK ↦ asyncSGD_stronglyConvex_rate (xStar := 0) (x₀ := x₀) zero_lt_one zero_lt_one hsc
      hsmooth hmin hvar hind hmeas hlaw hτ zero_le_one hK (hmin_τ K) (by norm_num) (by norm_num),
    fun K hK ↦ asyncSGD_convex_complexity (xStar := 0) (x₀ := x₀) zero_lt_one zero_lt_one
      (by norm_num) hconv hsmooth hmin hvar hind hmeas hlaw hτ zero_le_one (hmin_τ K) hK,
    fun K hK_bd ↦ asyncSGD_stronglyConvex_complexity (xStar := 0) (x₀ := x₀) zero_lt_one
      zero_lt_one zero_lt_one (by norm_num) hsc hsmooth hmin hvar hind hmeas hlaw hτ zero_le_one
      (hmin_τ K) hK_bd,
    asyncSGD_convex_fixed_horizon (xStar := 0) (x₀ := x₀) zero_lt_one zero_lt_one hx₀ hconv
      hsmooth hmin hvar hind hmeas hlaw hτ zero_le_one (hmin_τ 4),
    asyncSGD_stronglyConvex_fixed_horizon (xStar := 0) (x₀ := x₀) zero_lt_one zero_lt_one
      zero_lt_one (by norm_num) hsc hsmooth hmin hvar hind hmeas hlaw hτ zero_le_one (hmin_τ 4),
    fun K ↦ asyncSGD_nonconvex_rate (FStar := F 0) (x₀ := x₀) zero_lt_one hsmooth
      (fun y ↦ hmin (mem_univ y)) hvar hind hmeas hlaw hτ zero_le_one (hmin_τ K)
      (by norm_num) (by norm_num)⟩

end Witness

end Papers.arxiv_2109_04522
