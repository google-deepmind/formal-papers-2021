module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Gopalan, Venkatesh Saligrama,
   Braghadeesh Lakshminarayanan, "Bandit Quickest Changepoint Detection", arXiv:2107.10492 (v3),
   https://arxiv.org/abs/2107.10492. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2107_10492.Algorithm
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Bandit Quickest Changepoint Detection: Suffix Maximal Bounds, Parameter Gaps, and Trajectory Shift

This module formalizes the pathwise partial-sum decomposition of CUSUM exploration queues, the
sub-Gaussian Doob maximal inequality for suffix sums, positivity of parameter elimination gaps, and
clock-rewinding and pre-change decoupling of post-change trajectories at changepoint $\nu$ for
Gopalan, Saligrama, and Lakshminarayanan, *Bandit Quickest Changepoint Detection*
(`arXiv:2107.10492v3`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_10492.sup'_sum_Ico_le_add_sup'_sum_Ico`, `max_sup'_sum_Ico_zero_eq`,
  `exploreQueue_le_add_postChange_sup'`, `sum_Ico_le_exploreQueue`: suffix partial-sum splitting
  inequality and exploration queue decomposition.
- `Papers.arxiv_2107_10492.measureReal_sup'_sum_Ico_ge_le_exp`,
  `measureReal_sup'_sum_Ico_gt_le_exp`: sub-Gaussian Doob maximal inequality for suffix sums.
- `Papers.arxiv_2107_10492.marginalKL_ne_top_of_hasBoundedMarginalKL`,
  `marginalKLReal_le_of_hasBoundedMarginalKL`, `avgExploreKL_pos_of_pos_on_optAction`,
  `paramGap_pos`, `paramGap_pos_of_fullSupport`: bounded marginal KL consequences and positivity of
  average exploration divergence and parameter elimination gaps.
- `Papers.arxiv_2107_10492.shiftTraj`, `map_shiftTraj_infinitePi`, `map_shiftTraj_changeMeasure`,
  `indepFun_pastPairs_shiftTraj`, `map_pastPairs_changeMeasure_eq_noChangeMeasure`,
  `measureReal_pastPairs_shiftTraj_eq_integral_noChangeMeasure`: trajectory shift operator,
  clock rewinding, and pre-change/post-change Tonelli decoupling.

## Source correspondence

- `bqcd_arxiv.tex:637`, `1099-1107`: average exploration divergence $\bar{D}_{\theta^*, \theta}$
  and parameter elimination gap $\Delta_\theta$.
- `bqcd_arxiv.tex:1075-1094`, `1130-1140` (`\label{app:detectiondelay}` Step 1): queue suffix
  decomposition, clock rewinding, and suffix sub-Gaussian maximal bounds.
- `bqcd_arxiv.tex:1257-1265`: Lemma 4 (partial-sum maximum splitting
  inequality).

## Formalization notes

See `Papers/arxiv_2107_10492/README.md#formalization-notes` (exploration distribution support
condition for strict positivity of $\Delta_\theta$).
-/

namespace Papers.arxiv_2107_10492

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal
universe u v

public section

/-! ### Partial-sum maximum splitting and exploration queue decomposition -/

section PartialSums

/-- Suffix partial-sum maximum splitting inequality: for `k ≤ n`,
$\max_{0 \le i \le n} \sum_{l=i}^{n-1} x_l \le \max_{0 \le i \le k} \sum_{l=i}^{k-1} x_l +
\max_{k \le i \le n} \sum_{l=i}^{n-1} x_l$. -/
theorem sup'_sum_Ico_le_add_sup'_sum_Ico (x : ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n) :
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ ∑ l ∈ Finset.Ico i n, x l) ≤
      (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
        (fun i ↦ ∑ l ∈ Finset.Ico i k, x l) +
      (Finset.Icc k n).sup' ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hkn⟩⟩
        (fun i ↦ ∑ l ∈ Finset.Ico i n, x l) := by
  refine Finset.sup'_le Finset.nonempty_range_add_one _ fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rcases lt_or_ge i k with hik | hki
  · rw [← Finset.sum_Ico_consecutive x hik.le hkn]
    exact add_le_add
      (Finset.le_sup' (fun j ↦ ∑ l ∈ Finset.Ico j k, x l)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hik)))
      (Finset.le_sup' (fun j ↦ ∑ l ∈ Finset.Ico j n, x l) (Finset.mem_Icc.mpr ⟨le_rfl, hkn⟩))
  · have h0 := Finset.le_sup' (fun j ↦ ∑ l ∈ Finset.Ico j k, x l)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
    rw [Finset.Ico_self, Finset.sum_empty] at h0
    linarith [Finset.le_sup' (fun j ↦ ∑ l ∈ Finset.Ico j n, x l)
      (Finset.mem_Icc.mpr ⟨hki, hin⟩)]

/-- Positive-part identity $(\max_{0 \le i < k} \sum_{l=i}^{k-1} x_l)^+ =
\max_{0 \le i \le k} \sum_{l=i}^{k-1} x_l$ for `1 ≤ k`. -/
theorem max_sup'_sum_Ico_zero_eq (x : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    max ((Finset.range k).sup' ⟨0, Finset.mem_range.mpr hk⟩
      (fun i ↦ ∑ l ∈ Finset.Ico i k, x l)) 0 =
    (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
      (fun i ↦ ∑ l ∈ Finset.Ico i k, x l) := by
  simpa only [Finset.range_add_one, Finset.Ico_self, Finset.sum_empty, max_comm] using
    (Finset.sup'_insert ⟨0, Finset.mem_range.mpr hk⟩
      (fun i ↦ ∑ l ∈ Finset.Ico i k, x l) (b := k)).symm

/-- Pathwise decomposition bounding `exploreQueue G θ t ω` at `k ≤ t` by the queue at `k` plus
the maximum suffix sum of `exploreIncrement` over `[k, t]`. -/
theorem exploreQueue_le_add_postChange_sup' {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [MeasurableSpace X] (G : EpsGreedyDetector Θ A X) (θ : Θ) (ω : TrajSpace (Bool × A) A X)
    {k t : ℕ} (h : k ≤ t) :
    exploreQueue G θ t ω ≤ exploreQueue G θ k ω +
      (Finset.Icc k t).sup' ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩
        (fun i ↦ ∑ l ∈ Finset.Ico i t, exploreIncrement G θ l ω) := by
  rw [exploreQueue_eq_sup'_sum_Ico, exploreQueue_eq_sup'_sum_Ico]
  exact sup'_sum_Ico_le_add_sup'_sum_Ico (fun l ↦ exploreIncrement G θ l ω) h

/-- Lower bound on `exploreQueue G θ t ω` by the suffix sum starting at `k ≤ t`. -/
theorem sum_Ico_le_exploreQueue {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [MeasurableSpace X] (G : EpsGreedyDetector Θ A X) (θ : Θ) (ω : TrajSpace (Bool × A) A X)
    {k t : ℕ} (h : k ≤ t) :
    ∑ l ∈ Finset.Ico k t, exploreIncrement G θ l ω ≤ exploreQueue G θ t ω := by
  rw [exploreQueue_eq_sup'_sum_Ico]
  exact Finset.le_sup' (fun i ↦ ∑ l ∈ Finset.Ico i t, exploreIncrement G θ l ω)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
end PartialSums

/-! ### Sub-Gaussian Doob maximal inequality for suffix sums -/
section SubgaussianMaximal

private lemma reverseIdx_injective (n : ℕ) :
    Function.Injective (fun j : ℕ ↦ if j < n then n - 1 - j else j) := by
  intro i j hij; dsimp only at hij
  by_cases hi : i < n <;> by_cases hj : j < n <;> simp only [hi, hj, ↓reduceIte] at hij <;> omega

private lemma sup'_sum_Ico_eq_sup'_sum_range_reverse {n : ℕ} (x : ℕ → ℝ) :
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ ∑ l ∈ Finset.Ico i n, x l) =
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun m ↦ ∑ j ∈ Finset.range m, (if j < n then x (n - 1 - j) else 0)) := by
  have hsum : ∀ i ≤ n, ∑ l ∈ Finset.Ico i n, x l =
      ∑ j ∈ Finset.range (n - i), (if j < n then x (n - 1 - j) else 0) := fun i hi ↦ by
    symm; refine Finset.sum_bij (fun j _ ↦ n - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ _; rw [Finset.mem_range] at hj₁ hj₂; omega
    · intro l hl; rw [Finset.mem_Ico] at hl
      exact ⟨n - 1 - l, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj; rw [Finset.mem_range] at hj; simp [show j < n by omega]
  refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) (Finset.sup'_le _ _ fun m hm ↦ ?_)
  · rw [hsum i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    exact Finset.le_sup' (fun m ↦ ∑ j ∈ Finset.range m, (if j < n then x (n - 1 - j) else 0))
      (Finset.mem_range.mpr (by omega))
  · have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← show n - (n - m) = m by omega, ← hsum (n - m) (by omega)]
    exact Finset.le_sup' (fun i ↦ ∑ l ∈ Finset.Ico i n, x l) (Finset.mem_range.mpr (by omega))

private lemma measurable_finset_sup'_real {Ω ι : Type*} [MeasurableSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
      rw [show (fun ω ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun i ↦ f i ω)) =
        fun ω ↦ f a ω ⊔ t.sup' hne (fun i ↦ f i ω) from funext fun _ ↦ Finset.sup'_cons hne _]
      exact (hf a (Finset.mem_cons_self a t)).sup
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma measureReal_sup'_sum_range_ge_le_exp_of_measurable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} {c : ℝ≥0} (hc : 0 < c) (hmeas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun Y μ) {n : ℕ} (hn : 1 ≤ n)
    (hmean : ∀ k, ∫ ω, Y k ω ∂μ = 0) (hsubG : ∀ k, HasSubgaussianMGF (Y k) c μ)
    {u : ℝ} (hu : 0 < u) :
    μ.real {ω | u ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun m ↦ ∑ j ∈ Finset.range m, Y j ω)} ≤
    Real.exp (- u ^ 2 / (2 * (n : ℝ) * (c : ℝ))) := by
  have hc_real : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let lam : ℝ := u / ((n : ℝ) * (c : ℝ))
  have hlam : 0 < lam := div_pos hu (mul_pos hn_real hc_real)
  let pref : (m : ℕ) → Ω → Fin m → ℝ := fun m ω j ↦ Y j.1 ω
  have hpref_meas : ∀ m, Measurable (pref m) := fun m ↦ measurable_pi_iff.mpr fun j ↦ hmeas j.1
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› :=
    { seq := fun m ↦ MeasurableSpace.comap (pref m) inferInstance
      mono' := monotone_nat_of_le_succ fun m ↦ by
        have hcomp : pref m = Fin.init ∘ pref (m + 1) := by ext ω j; simp [pref, Fin.init]
        have hinit : Measurable (Fin.init : (Fin (m + 1) → ℝ) → Fin m → ℝ) :=
          measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castSucc j)
        rw [hcomp]
        exact MeasurableSpace.comap_comp.symm.trans_le (MeasurableSpace.comap_mono hinit.comap_le)
      le' := fun m ↦ (hpref_meas m).comap_le }
  let M : ℕ → Ω → ℝ := fun m ω ↦ Real.exp (lam * ∑ j ∈ Finset.range m, Y j ω)
  have hM_adap : StronglyAdapted ℱ M := fun m ↦ by
    have heq : M m = (fun v : Fin m → ℝ ↦ Real.exp (lam * ∑ j : Fin m, v j)) ∘ pref m := by
      ext ω; dsimp [M, pref]; rw [← Fin.sum_univ_eq_sum_range (fun j ↦ Y j ω) m]
    rw [heq]
    exact (Real.measurable_exp.comp (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j))).stronglyMeasurable
      |>.comp_measurable (comap_measurable (pref m))
  have hS_subG : ∀ m, HasSubgaussianMGF (fun ω ↦ ∑ j ∈ Finset.range m, Y j ω) (m • c) μ :=
    fun m ↦ by
      simpa using HasSubgaussianMGF.sum_of_iIndepFun hindep (s := Finset.range m)
        (c := fun _ ↦ c) (fun j _ ↦ hsubG j)
  have hM_int : ∀ m, Integrable (M m) μ := fun m ↦ (hS_subG m).integrable_exp_mul lam
  have hM_nonneg : 0 ≤ M := fun _ _ ↦ (Real.exp_pos _).le
  have hsub : Submartingale M ℱ μ := by
    refine submartingale_of_setIntegral_le_succ hM_adap hM_int fun m s hs ↦ ?_
    have hs_m0 : MeasurableSet s := ℱ.le m s hs
    have hind_fun : IndepFun (s.indicator (M m)) (fun ω ↦ Real.exp (lam * Y m ω)) μ := by
      have hm1 : Measurable[ℱ m] (s.indicator (M m)) := (hM_adap m).measurable.indicator hs
      have hm2 : Measurable[MeasurableSpace.comap (Y m) inferInstance]
          (fun ω ↦ Real.exp (lam * Y m ω)) :=
        (Real.measurable_exp.comp (measurable_const.mul measurable_id)).comp (comap_measurable _)
      exact indep_of_indep_of_le_left
        (indep_of_indep_of_le_right (hindep.indepFun_prefix hmeas m) hm2.comap_le) hm1.comap_le
    have hprod_eq : s.indicator (M (m + 1)) =
        fun ω ↦ s.indicator (M m) ω * Real.exp (lam * Y m ω) := by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω, M, Finset.sum_range_succ, mul_add, Real.exp_add]
    have h1_le : 1 ≤ ∫ ω, Real.exp (lam * Y m ω) ∂μ := by
      have hlin : Integrable (fun ω ↦ lam * Y m ω + 1) μ :=
        ((hsubG m).integrable.const_mul lam).add (integrable_const 1)
      have hle := integral_mono hlin ((hsubG m).integrable_exp_mul lam)
        fun ω ↦ Real.add_one_le_exp (lam * Y m ω)
      rwa [integral_add ((hsubG m).integrable.const_mul lam) (integrable_const 1),
        integral_const_mul, hmean m, mul_zero, zero_add, integral_const, probReal_univ,
        one_smul] at hle
    have h_int_nonneg : 0 ≤ ∫ ω in s, M m ω ∂μ :=
      setIntegral_nonneg hs_m0 fun ω _ ↦ hM_nonneg m ω
    rw [← integral_indicator hs_m0, ← integral_indicator hs_m0, hprod_eq]
    have hmul : (∫ ω, s.indicator (M m) ω * Real.exp (lam * Y m ω) ∂μ) =
        (∫ ω, s.indicator (M m) ω ∂μ) * ∫ ω, Real.exp (lam * Y m ω) ∂μ :=
      hind_fun.integral_mul_eq_mul_integral ((hM_int m).indicator hs_m0).aestronglyMeasurable
        ((hsubG m).integrable_exp_mul lam).aestronglyMeasurable
    change (∫ ω, s.indicator (M m) ω ∂μ) ≤ ∫ ω, s.indicator (M m) ω * Real.exp (lam * Y m ω) ∂μ
    rw [hmul]; rw [integral_indicator hs_m0] at *; nlinarith
  let εnn : ℝ≥0 := ⟨Real.exp (lam * u), (Real.exp_pos _).le⟩
  have hset_eq : {ω | u ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun m ↦ ∑ j ∈ Finset.range m, Y j ω)} =
      {ω | (εnn : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun m ↦ M m ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff]
    exact ⟨fun ⟨m, hm, hle⟩ ↦
        ⟨m, hm, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hlam.le)⟩,
      fun ⟨m, hm, hle⟩ ↦ ⟨m, hm, le_of_mul_le_mul_left (Real.exp_le_exp.mp hle) hlam⟩⟩
  rw [hset_eq]
  set E := {ω | (εnn : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    (fun m ↦ M m ω)}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const
    (measurable_finset_sup'_real _ fun m _ ↦ (hM_adap m).measurable.mono (ℱ.le m) le_rfl)
  have hdoob_real : Real.exp (lam * u) * μ.real E ≤ ∫ ω in E, M n ω ∂μ := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (maximal_ineq hsub hM_nonneg (ε := εnn) n)
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def,
      ENNReal.toReal_ofReal (setIntegral_nonneg hE_meas fun ω _ ↦ hM_nonneg n ω)] at htr
  have hint_le : ∫ ω in E, M n ω ∂μ ≤ Real.exp ((n : ℝ) * (c : ℝ) * lam ^ 2 / 2) :=
    (setIntegral_le_integral (hM_int n) (ae_of_all μ fun ω ↦ hM_nonneg n ω)).trans
      (by simpa [M, mgf, nsmul_eq_mul, mul_assoc] using (hS_subG n).mgf_le lam)
  have hbound : μ.real E ≤ Real.exp ((n : ℝ) * (c : ℝ) * lam ^ 2 / 2 - lam * u) := by
    rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos (lam * u))]; exact hdoob_real.trans hint_le
  refine hbound.trans_eq ?_
  congr 1; dsimp [lam]; field_simp; ring

/-- Sub-Gaussian Doob maximal inequality for suffix sums: for mutually independent mean-zero
`c`-sub-Gaussian increments `D 0, …, D (n - 1)` and `0 < u`,
$\mathbb{P}[\max_{0 \le i \le n} \sum_{l=i}^{n-1} D_l \ge u] \le \exp(-u^2 / (2 n c))$ for
`1 ≤ n` (and `0` for `n = 0`). -/
theorem measureReal_sup'_sum_Ico_ge_le_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : ℕ → Ω → ℝ} {c : ℝ≥0} (hc : 0 < c)
    (hindep : iIndepFun D μ) {n : ℕ} (hmean : ∀ l < n, ∫ ω, D l ω ∂μ = 0)
    (hsubG : ∀ l < n, HasSubgaussianMGF (D l) c μ) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | u ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun i ↦ ∑ l ∈ Finset.Ico i n, D l ω)} ≤
    if n = 0 then 0 else Real.exp (- u ^ 2 / (2 * (n : ℝ) * (c : ℝ))) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [show {ω : Ω | u ≤ (Finset.range (0 + 1)).sup' Finset.nonempty_range_add_one
      (fun i ↦ ∑ l ∈ Finset.Ico i 0, D l ω)} = ∅ by ext ω; simp [hu.not_ge]]; simp
  · simp only [hn0, ↓reduceIte]
    let D' : ℕ → Ω → ℝ := fun l ↦
      if hl : l < n then (hsubG l hl).aemeasurable.mk (D l) else fun _ ↦ 0
    have hD'_pos : ∀ {l : ℕ} (hl : l < n), D' l = (hsubG l hl).aemeasurable.mk (D l) :=
      fun hl ↦ by simp [D', hl]
    have hD'_neg : ∀ {l : ℕ}, ¬ l < n → D' l = fun _ ↦ 0 := fun hl ↦ by simp [D', hl]
    have hD'_meas : ∀ l, Measurable (D' l) := fun l ↦ by
      by_cases hl : l < n
      · rw [hD'_pos hl]; exact (hsubG l hl).aemeasurable.measurable_mk
      · rw [hD'_neg hl]; exact measurable_const
    have hD'_indep : iIndepFun D' μ := by
      let φ : ℕ → ℝ → ℝ := fun l x ↦ if l < n then x else 0
      refine (hindep.comp φ fun l ↦ by dsimp only [φ]; split_ifs <;> fun_prop).congr fun l ↦ ?_
      by_cases hl : l < n
      · rw [show φ l ∘ D l = D l by ext ω; simp [φ, hl], hD'_pos hl]
        exact (hsubG l hl).aemeasurable.ae_eq_mk
      · rw [show φ l ∘ D l = fun _ ↦ 0 by ext ω; simp [φ, hl], hD'_neg hl]
    let σ : ℕ → ℕ := fun j ↦ if j < n then n - 1 - j else j
    let Y : ℕ → Ω → ℝ := fun j ↦ D' (σ j)
    have hY_mean : ∀ j, ∫ ω, Y j ω ∂μ = 0 := fun j ↦ by
      by_cases hj : j < n
      · have hlt : n - 1 - j < n := by omega
        rw [show Y j = D' (n - 1 - j) by simp [Y, σ, hj], hD'_pos hlt,
          integral_congr_ae (hsubG _ hlt).aemeasurable.ae_eq_mk.symm, hmean _ hlt]
      · rw [show Y j = fun _ ↦ 0 by simp [Y, σ, hj, hD'_neg hj]]; simp
    have hY_subG : ∀ j, HasSubgaussianMGF (Y j) c μ := fun j ↦ by
      by_cases hj : j < n
      · have hlt : n - 1 - j < n := by omega
        rw [show Y j = D' (n - 1 - j) by simp [Y, σ, hj], hD'_pos hlt]
        exact (hsubG _ hlt).congr (hsubG _ hlt).aemeasurable.ae_eq_mk
      · rw [show Y j = fun _ ↦ 0 by simp [Y, σ, hj, hD'_neg hj]]
        exact ⟨fun _ ↦ by simp, fun t ↦ by
          rw [show mgf (fun _ : Ω ↦ (0 : ℝ)) μ t = 1 by simp [mgf]]
          exact Real.one_le_exp (div_nonneg (mul_nonneg c.2 (sq_nonneg t)) (by norm_num))⟩
    have hae_eq : ∀ᵐ ω ∂μ,
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun i ↦ ∑ l ∈ Finset.Ico i n, D l ω) =
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun m ↦ ∑ j ∈ Finset.range m, Y j ω) := by
      have hall : ∀ᵐ ω ∂μ, ∀ l ∈ (Finset.range n : Set ℕ), D l ω = D' l ω := by
        rw [ae_ball_iff (Finset.countable_toSet _)]
        intro l hl; have hlt := Finset.mem_range.mp hl
        rw [hD'_pos hlt]; exact (hsubG l hlt).aemeasurable.ae_eq_mk
      filter_upwards [hall] with ω hω
      rw [Finset.sup'_congr _ rfl fun i _ ↦ Finset.sum_congr rfl fun l hl ↦
          hω l (Finset.mem_range.mpr (Finset.mem_Ico.mp hl).2),
        sup'_sum_Ico_eq_sup'_sum_range_reverse (fun l ↦ D' l ω)]
      refine Finset.sup'_congr _ rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j < n <;> simp [Y, σ, hj, hD'_neg]
    have hprob_eq : μ.real {ω | u ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun i ↦ ∑ l ∈ Finset.Ico i n, D l ω)} =
      μ.real {ω | u ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun m ↦ ∑ j ∈ Finset.range m, Y j ω)} := by
      rw [measureReal_def, measureReal_def]; congr 1
      refine measure_congr ?_; filter_upwards [hae_eq] with ω hω; simp [hω]
    rw [hprob_eq]
    exact measureReal_sup'_sum_range_ge_le_exp_of_measurable hc (fun j ↦ hD'_meas (σ j))
      (hD'_indep.precomp (reverseIdx_injective n)) (Nat.one_le_iff_ne_zero.mpr hn0)
      hY_mean hY_subG hu

/-- Strict-tail variant of `measureReal_sup'_sum_Ico_ge_le_exp`. -/
theorem measureReal_sup'_sum_Ico_gt_le_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : ℕ → Ω → ℝ} {c : ℝ≥0} (hc : 0 < c)
    (hindep : iIndepFun D μ) {n : ℕ} (hmean : ∀ l < n, ∫ ω, D l ω ∂μ = 0)
    (hsubG : ∀ l < n, HasSubgaussianMGF (D l) c μ) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | u < (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun i ↦ ∑ l ∈ Finset.Ico i n, D l ω)} ≤
    if n = 0 then 0 else Real.exp (- u ^ 2 / (2 * (n : ℝ) * (c : ℝ))) := by
  refine (measureReal_mono fun _ hω ↦ ?_).trans
    (measureReal_sup'_sum_Ico_ge_le_exp hc hindep hmean hsubG hu)
  rw [Set.mem_ofPred_eq] at hω ⊢
  exact le_of_lt hω

end SubgaussianMaximal

/-! ### Positivity of parameter gaps and sub-Gaussianity of exploration increments -/

section ExploreIncrementSubgaussian

/-- Finiteness of `marginalKL` under `HasBoundedMarginalKL`. -/
theorem marginalKL_ne_top_of_hasBoundedMarginalKL {Θ : Type v} {A X : Type u} [MeasurableSpace X]
    {Pobs : Θ → A → Measure X} {θ₀ θ₁ θ₂ : Θ} {Θ₁ : Finset Θ} {Dmax : ℝ}
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax)
    (h₁ : θ₁ ∈ insert θ₀ (Θ₁ : Set Θ)) (h₂ : θ₂ ∈ insert θ₀ (Θ₁ : Set Θ)) (a : A) :
    marginalKL Pobs θ₁ θ₂ a ≠ ⊤ :=
  ne_of_lt (lt_of_le_of_lt ((hasBoundedMarginalKL_iff.mp hKL).2 θ₁ h₁ θ₂ h₂ a)
    ENNReal.ofReal_lt_top)

/-- Real-valued bound `marginalKLReal Pobs θ₁ θ₂ a ≤ Dmax` under `HasBoundedMarginalKL`. -/
theorem marginalKLReal_le_of_hasBoundedMarginalKL {Θ : Type v} {A X : Type u} [MeasurableSpace X]
    {Pobs : Θ → A → Measure X} {θ₀ θ₁ θ₂ : Θ} {Θ₁ : Finset Θ} {Dmax : ℝ}
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax)
    (h₁ : θ₁ ∈ insert θ₀ (Θ₁ : Set Θ)) (h₂ : θ₂ ∈ insert θ₀ (Θ₁ : Set Θ)) (a : A) :
    marginalKLReal Pobs θ₁ θ₂ a ≤ Dmax := by
  obtain ⟨hD0, hbound⟩ := hasBoundedMarginalKL_iff.mp hKL
  rw [marginalKLReal_def, ← marginalKL_def]
  exact ENNReal.toReal_le_of_le_ofReal hD0 (hbound θ₁ h₁ θ₂ h₂ a)

private lemma avgExploreKL_pos_of_exists_pos {Θ : Type v} {A X : Type u} [MeasurableSpace X]
    [Fintype A] {Pobs : Θ → A → Measure X} {θ₁ θ₂ : Θ} {π : PMF A} {a : A}
    (hπ : π a ≠ 0) (hpos : 0 < marginalKL Pobs θ₁ θ₂ a) (hfin : marginalKL Pobs θ₁ θ₂ a ≠ ⊤) :
    0 < avgExploreKL Pobs π θ₁ θ₂ := by
  rw [avgExploreKL_def]
  have hkl : 0 < marginalKLReal Pobs θ₁ θ₂ a := by
    rw [marginalKLReal_def, ← marginalKL_def]; exact ENNReal.toReal_pos hpos.ne' hfin
  exact lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos hπ (π.apply_ne_top a)) hkl)
    (Finset.single_le_sum (fun b _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (marginalKLReal_nonneg Pobs θ₁ θ₂ b)) (Finset.mem_univ a))

/-- Strict positivity of $\bar{D}_{\theta^*, \theta_0}$ whenever $\pi(a^*) \ne 0$. -/
theorem avgExploreKL_pos_of_pos_on_optAction {Θ : Type v} {A X : Type u} [MeasurableSpace X]
    [Fintype A] {Pobs : Θ → A → Measure X} {θ₀ θStar : Θ} {Θ₁ : Finset Θ} {Dmax : ℝ}
    {π : PMF A} {aStar : A} (hSep : IsSeparableChangeSet Pobs θ₀ Θ₁)
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) (hStar : θStar ∈ Θ₁)
    (haStar : IsMostInformativeAction Pobs θ₀ θStar aStar) (hπ : π aStar ≠ 0) :
    0 < avgExploreKL Pobs π θStar θ₀ := by
  obtain ⟨b, hb⟩ := (isSeparableChangeSet_iff.mp hSep).1 θStar hStar
  exact avgExploreKL_pos_of_exists_pos hπ
    (lt_of_lt_of_le hb (isMostInformativeAction_iff.mp haStar b))
    (marginalKL_ne_top_of_hasBoundedMarginalKL hKL
      (Set.mem_insert_of_mem _ hStar) (Set.mem_insert θ₀ _) aStar)

/-- Strict positivity of the elimination gap $\Delta_\theta$ when $\pi(a^*) \ne 0$ and
$\bar{D}_{\theta^*, \theta} > 0$. -/
theorem paramGap_pos {Θ : Type v} {A X : Type u} [MeasurableSpace X] [Fintype A]
    {Pobs : Θ → A → Measure X} {θ₀ θStar θ : Θ} {Θ₁ : Finset Θ} {Dmax : ℝ}
    {π : PMF A} {aStar : A} (hSep : IsSeparableChangeSet Pobs θ₀ Θ₁)
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) (hStar : θStar ∈ Θ₁)
    (haStar : IsMostInformativeAction Pobs θ₀ θStar aStar) (hπ : π aStar ≠ 0)
    (hExp : 0 < avgExploreKL Pobs π θStar θ) :
    0 < paramGap Pobs π θ₀ θStar θ := by
  rw [paramGap_eq_half_min]
  exact half_pos (lt_min (avgExploreKL_pos_of_pos_on_optAction hSep hKL hStar haStar hπ) hExp)

/-- Under full-support exploration (`∀ a, π a ≠ 0`), every $\theta \in \Theta^{(1)}$ distinct from
$\theta^*$ has strictly positive elimination gap $\Delta_\theta > 0$. -/
theorem paramGap_pos_of_fullSupport {Θ : Type v} {A X : Type u} [MeasurableSpace X] [Fintype A]
    {Pobs : Θ → A → Measure X} {θ₀ θStar θ : Θ} {Θ₁ : Finset Θ} {Dmax : ℝ} {π : PMF A}
    (hSep : IsSeparableChangeSet Pobs θ₀ Θ₁) (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax)
    (hπ : ∀ a : A, π a ≠ 0) (hStar : θStar ∈ Θ₁) (hθ : θ ∈ Θ₁) (hne : θ ≠ θStar) :
    0 < paramGap Pobs π θ₀ θStar θ := by
  obtain ⟨hdet, hpair⟩ := isSeparableChangeSet_iff.mp hSep
  obtain ⟨a₀, ha₀⟩ := hdet θStar hStar
  obtain ⟨a₁, ha₁⟩ := hpair θStar hStar θ hθ hne.symm
  rw [paramGap_eq_half_min]
  exact half_pos (lt_min
    (avgExploreKL_pos_of_exists_pos (hπ a₀) ha₀ (marginalKL_ne_top_of_hasBoundedMarginalKL hKL
      (Set.mem_insert_of_mem _ hStar) (Set.mem_insert θ₀ _) a₀))
    (avgExploreKL_pos_of_exists_pos (hπ a₁) ha₁ (marginalKL_ne_top_of_hasBoundedMarginalKL hKL
      (Set.mem_insert_of_mem _ hStar) (Set.mem_insert_of_mem _ hθ) a₁)))

/-- Trajectory shift operator advancing the round clock by `d` steps. -/
def shiftTraj {V A X : Type u} (d : ℕ) (ω : TrajSpace V A X) : TrajSpace V A X
  | Sum.inl k => ω (Sum.inl (d + k))
  | Sum.inr k => ω (Sum.inr (d + k))

@[simp] theorem randAt_shiftTraj {V A X : Type u} (d k : ℕ) (ω : TrajSpace V A X) :
    randAt k (shiftTraj d ω) = randAt (d + k) ω := by rw [randAt_def, randAt_def]; rfl

@[simp] theorem armObsAt_shiftTraj {V A X : Type u} (d k : ℕ) (ω : TrajSpace V A X) :
    armObsAt k (shiftTraj d ω) = armObsAt (d + k) ω := by rw [armObsAt_def, armObsAt_def]; rfl

@[simp] theorem exploreCoin_shiftTraj {A X : Type u} (d k : ℕ) (ω : TrajSpace (Bool × A) A X) :
    exploreCoin k (shiftTraj d ω) = exploreCoin (d + k) ω := by
  rw [exploreCoin_def, exploreCoin_def, randAt_shiftTraj]

@[simp] theorem exploreAction_shiftTraj {A X : Type u} (d k : ℕ) (ω : TrajSpace (Bool × A) A X) :
    exploreAction k (shiftTraj d ω) = exploreAction (d + k) ω := by
  rw [exploreAction_def, exploreAction_def, randAt_shiftTraj]

@[simp] theorem exploreIncrement_shiftTraj {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [MeasurableSpace X] (G : EpsGreedyDetector Θ A X) (θ : Θ) (d k : ℕ)
    (ω : TrajSpace (Bool × A) A X) :
    exploreIncrement G θ k (shiftTraj d ω) = exploreIncrement G θ (d + k) ω := by
  rw [exploreIncrement_def, exploreIncrement_def, exploreCoin_shiftTraj, exploreAction_shiftTraj,
    armObsAt_shiftTraj]

theorem measurable_shiftTraj {V A X : Type u} [MeasurableSpace V] [MeasurableSpace X] (d : ℕ) :
    Measurable (shiftTraj (V := V) (A := A) (X := X) d) :=
  measurable_pi_iff.mpr fun p ↦ Sum.casesOn p (fun k ↦ measurable_pi_apply (Sum.inl (d + k)))
    (fun k ↦ measurable_pi_apply (Sum.inr (d + k)))

/-- Pushing a trajectory product measure forward along `shiftTraj d` shifts the parameter sequence
by `d` rounds. -/
theorem map_shiftTraj_infinitePi {Θ : Type v} {V A X : Type u} [MeasurableSpace V]
    [MeasurableSpace A] [MeasurableSpace X] [Fintype A] (Pobs : Θ → A → Measure X)
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (D : BanditChangeDetector V A X)
    (θseq : ℕ → Θ) (d : ℕ) :
    (Measure.infinitePi (coordMeasureFamily Pobs D θseq)).map (shiftTraj d) =
      Measure.infinitePi (coordMeasureFamily Pobs D fun k ↦ θseq (d + k)) := by
  have coord_inl : ∀ (θs : ℕ → Θ) (k : ℕ), coordMeasureFamily Pobs D θs (Sum.inl k) = D.randLaw :=
    fun θs k ↦ by
      rw [← Measure.infinitePi_map_eval (coordMeasureFamily Pobs D θs) (Sum.inl k),
        ← funext (randAt_def k)]
      exact map_randAt_infinitePi Pobs D θs k
  have coord_inr : ∀ (θs : ℕ → Θ) (k : ℕ),
      coordMeasureFamily Pobs D θs (Sum.inr k) = Measure.pi fun a : A ↦ Pobs (θs k) a :=
    fun θs k ↦ by
      rw [← Measure.infinitePi_map_eval (coordMeasureFamily Pobs D θs) (Sum.inr k),
        ← funext (armObsAt_def k)]
      exact map_armObsAt_infinitePi Pobs D θs k
  refine Measure.eq_infinitePi (μ := coordMeasureFamily Pobs D fun k ↦ θseq (d + k))
    fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_shiftTraj d)
    (MeasurableSet.pi s.countable_toSet fun p _ ↦ ht p)]
  let emb : (ℕ ⊕ ℕ) ↪ (ℕ ⊕ ℕ) :=
    ⟨Sum.map (d + ·) (d + ·),
      Sum.map_injective.mpr ⟨add_right_injective d, add_right_injective d⟩⟩
  let tL : ℕ → Set V := fun k ↦ t (Sum.inl k)
  let tR : ℕ → Set (A → X) := fun k ↦ t (Sum.inr k)
  let t' : (q : ℕ ⊕ ℕ) → Set (TrajCoord V A X q)
    | Sum.inl m => if d ≤ m then tL (m - d) else Set.univ
    | Sum.inr m => if d ≤ m then tR (m - d) else Set.univ
  have ht' : ∀ q ∈ s.map emb, MeasurableSet (t' q) := by
    rintro (m | m) _
    · change MeasurableSet (if d ≤ m then tL (m - d) else Set.univ)
      split_ifs <;> [exact ht _; exact MeasurableSet.univ]
    · change MeasurableSet (if d ≤ m then tR (m - d) else Set.univ)
      split_ifs <;> [exact ht _; exact MeasurableSet.univ]
  have hpre : shiftTraj d ⁻¹' Set.pi s t = Set.pi (s.map emb) t' := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩ <;>
    · specialize h p hp; rcases p with k | k
      · simp only [shiftTraj, Function.Embedding.coeFn_mk, Sum.map_inl, le_add_iff_nonneg_right,
          zero_le, ↓reduceIte, add_tsub_cancel_left, emb, t'] at h ⊢
        exact h
      · simp only [shiftTraj, Function.Embedding.coeFn_mk, Sum.map_inr, le_add_iff_nonneg_right,
          zero_le, ↓reduceIte, add_tsub_cancel_left, emb, t'] at h ⊢
        exact h
  rw [hpre, Measure.infinitePi_pi _ ht', Finset.prod_map]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rcases p with k | k
  · have h1 : coordMeasureFamily Pobs D θseq (emb (Sum.inl k)) (t' (emb (Sum.inl k))) =
        D.randLaw (tL k) := by
      dsimp only [emb, Function.Embedding.coeFn_mk, Sum.map_inl]; rw [coord_inl]
      simp only [le_add_iff_nonneg_right, zero_le, ↓reduceIte, add_tsub_cancel_left, t']; rfl
    have h2 : coordMeasureFamily Pobs D (fun j ↦ θseq (d + j)) (Sum.inl k) (t (Sum.inl k)) =
        D.randLaw (tL k) := by rw [coord_inl]; rfl
    exact h1.trans h2.symm
  · have h1 : coordMeasureFamily Pobs D θseq (emb (Sum.inr k)) (t' (emb (Sum.inr k))) =
        (Measure.pi fun a : A ↦ Pobs (θseq (d + k)) a) (tR k) := by
      dsimp only [emb, Function.Embedding.coeFn_mk, Sum.map_inr]; rw [coord_inr]
      simp only [le_add_iff_nonneg_right, zero_le, ↓reduceIte, add_tsub_cancel_left, t']; rfl
    have h2 : coordMeasureFamily Pobs D (fun j ↦ θseq (d + j)) (Sum.inr k) (t (Sum.inr k)) =
        (Measure.pi fun a : A ↦ Pobs (θseq (d + k)) a) (tR k) := by rw [coord_inr]; rfl
    exact h1.trans h2.symm

/-- Clock-rewinding identity: shifting trajectories by `ν - 1` rounds pushes
$\mathbb{P}^{(\nu, \theta^*)}$ forward to $\mathbb{P}^{(1, \theta^*)}$. -/
theorem map_shiftTraj_changeMeasure {Θ : Type v} {V A X : Type u} [MeasurableSpace V]
    [MeasurableSpace A] [MeasurableSpace X] [Fintype A] (Pobs : Θ → A → Measure X)
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (θ₀ : Θ) (D : BanditChangeDetector V A X)
    (ν : ℕ) (θStar : Θ) :
    (changeMeasure Pobs θ₀ D ν θStar).map (shiftTraj (ν - 1)) =
      changeMeasure Pobs θ₀ D 1 θStar := by
  have hseq : (fun k ↦ changeParam θ₀ ν θStar (ν - 1 + k)) = changeParam θ₀ 1 θStar := by
    ext k; rw [changeParam_of_ge (by omega), changeParam_one]
  rw [changeMeasure_def, changeMeasure_def, map_shiftTraj_infinitePi, hseq]

private def preCoordSet (d : ℕ) : Set (ℕ ⊕ ℕ) :=
  {p | Sum.casesOn p (fun k ↦ k < d) (fun k ↦ k < d)}

private def postCoordSet (d : ℕ) : Set (ℕ ⊕ ℕ) :=
  {p | Sum.casesOn p (fun k ↦ d ≤ k) (fun k ↦ d ≤ k)}

private lemma measurable_pastPairs_blockSigma {V A X : Type u} [MeasurableSpace V]
    [MeasurableSpace A] [MeasurableSpace X] [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) (d : ℕ) :
    Measurable[TauCeti.Probability.blockSigma
      (fun (p : ℕ ⊕ ℕ) (ω : TrajSpace V A X) ↦ ω p) (preCoordSet d)] (pastPairs D d) := by
  let Z : (p : ℕ ⊕ ℕ) → TrajSpace V A X → TrajCoord V A X p := fun p ω ↦ ω p
  induction d with
  | zero =>
      rw [funext (pastPairs_zero D)]
      let _ : MeasurableSpace (TrajSpace V A X) :=
        TauCeti.Probability.blockSigma Z (preCoordSet 0)
      exact measurable_pi_iff.mpr fun i ↦ Fin.elim0 i
  | succ k ih =>
      have hsub : preCoordSet k ⊆ preCoordSet (k + 1) := fun p hp ↦ by
        rcases p with m | m <;> simp only [preCoordSet, Set.mem_ofPred_eq] at hp ⊢ <;> omega
      have ih' := ih.mono (TauCeti.Probability.blockSigma_mono hsub) le_rfl
      have h_rand : Measurable[TauCeti.Probability.blockSigma Z (preCoordSet (k + 1))]
          (randAt k) := by
        rw [funext (randAt_def k)]
        exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (by simp [preCoordSet])
      have h_arm : Measurable[TauCeti.Probability.blockSigma Z (preCoordSet (k + 1))]
          (armObsAt k) := by
        rw [funext (armObsAt_def k)]
        exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (by simp [preCoordSet])
      let _ : MeasurableSpace (TrajSpace V A X) :=
        TauCeti.Probability.blockSigma Z (preCoordSet (k + 1))
      refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ ?_ i
      · simp only [pastPairs_last]
        rw [show obsAt D k =
            fun ω ↦ armObsAt k ω (D.actionRule k (pastPairs D k ω, randAt k ω)) from
          funext fun ω ↦ by rw [obsAt_def, actionAt_def, stepHist_def]]
        exact h_rand.prodMk (measurable_eval_action (A := A) (Y := X) h_arm
          ((D.measurable_actionRule k).comp (ih'.prodMk h_rand)))
      · intro j
        rw [show (fun ω ↦ pastPairs D (k + 1) ω (Fin.castSucc j)) =
            (fun f : Fin k → V × X ↦ f j) ∘ pastPairs D k from
          funext fun ω ↦ pastPairs_castSucc D k ω j]
        exact (measurable_pi_apply j).comp ih'

/-- Independence between pre-round-`d` realized history `pastPairs D d` and `shiftTraj d`. -/
theorem indepFun_pastPairs_shiftTraj {Θ : Type v} {V A X : Type u} [MeasurableSpace V]
    [MeasurableSpace A] [MeasurableSpace X] [Fintype A] [MeasurableSingletonClass A]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (D : BanditChangeDetector V A X) (θseq : ℕ → Θ) (d : ℕ) :
    IndepFun (pastPairs D d) (shiftTraj d)
      (Measure.infinitePi (coordMeasureFamily Pobs D θseq)) := by
  let Z : (p : ℕ ⊕ ℕ) → TrajSpace V A X → TrajCoord V A X p := fun p ω ↦ ω p
  have hdisj : Disjoint (preCoordSet d) (postCoordSet d) :=
    Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      rcases p with k | k <;>
        simp only [preCoordSet, postCoordSet, Set.mem_ofPred_eq] at hp₁ hp₂ <;> omega
  have hb := TauCeti.Probability.indep_blockSigma_of_disjoint
    (iIndepFun_coord_infinitePi Pobs D θseq) (fun p ↦ measurable_pi_apply p) hdisj
  have h2 : MeasurableSpace.comap (shiftTraj (V := V) (A := A) (X := X) d) inferInstance ≤
      TauCeti.Probability.blockSigma Z (postCoordSet d) := by
    let _ : MeasurableSpace (TrajSpace V A X) := TauCeti.Probability.blockSigma Z (postCoordSet d)
    refine Measurable.comap_le (measurable_pi_iff.mpr fun p ↦ ?_)
    rcases p with k | k <;>
      exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (by simp [postCoordSet])
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hb h2)
    (measurable_pastPairs_blockSigma D d).comap_le

/-- Pre-change distribution agreement of `pastPairs D (ν - 1)` under
$\mathbb{P}^{(\nu, \theta^*)}$ and $\mathbb{P}^{(\infty)}$. -/
theorem map_pastPairs_changeMeasure_eq_noChangeMeasure {Θ : Type v} {V A X : Type u}
    [MeasurableSpace V] [MeasurableSpace A] [MeasurableSpace X] [Fintype A]
    [MeasurableSingletonClass A] (Pobs : Θ → A → Measure X)
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (θ₀ : Θ) (D : BanditChangeDetector V A X)
    (ν : ℕ) (θStar : Θ) :
    (changeMeasure Pobs θ₀ D ν θStar).map (pastPairs D (ν - 1)) =
      (noChangeMeasure Pobs θ₀ D).map (pastPairs D (ν - 1)) := by
  rcases eq_or_ne ν 0 with rfl | hν0
  · simp only [funext (pastPairs_zero D)]
    rw [Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  · rw [show pastPairs D (ν - 1) = Prod.fst ∘ stepHist D (ν - 1) from
        funext fun ω ↦ (stepHist_fst D (ν - 1) ω).symm,
      ← Measure.map_map measurable_fst (measurable_stepHist D (ν - 1)),
      ← Measure.map_map measurable_fst (measurable_stepHist D (ν - 1)),
      map_stepHist_changeMeasure_eq_noChangeMeasure Pobs θ₀ D
        (Nat.one_le_iff_ne_zero.mpr hν0) θStar]

/-- Tonelli decoupling identity at changepoint `ν` between `pastPairs D (ν - 1)` and
`shiftTraj (ν - 1)`. -/
theorem measureReal_pastPairs_shiftTraj_eq_integral_noChangeMeasure {Θ : Type v} {V A X : Type u}
    [MeasurableSpace V] [MeasurableSpace A] [MeasurableSpace X] [Fintype A]
    [MeasurableSingletonClass A] (Pobs : Θ → A → Measure X)
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (θ₀ : Θ) (D : BanditChangeDetector V A X)
    (ν : ℕ) (θStar : Θ) {S : Set ((Fin (ν - 1) → V × X) × TrajSpace V A X)}
    (hS : MeasurableSet S) :
    (changeMeasure Pobs θ₀ D ν θStar).real
        {ω | (pastPairs D (ν - 1) ω, shiftTraj (ν - 1) ω) ∈ S} =
      ∫ ω, (changeMeasure Pobs θ₀ D 1 θStar).real
        {ω' | (pastPairs D (ν - 1) ω, ω') ∈ S} ∂(noChangeMeasure Pobs θ₀ D) := by
  let μν := changeMeasure Pobs θ₀ D ν θStar
  let μ₁ := changeMeasure Pobs θ₀ D 1 θStar
  let μ0 := noChangeMeasure Pobs θ₀ D
  have hpast := measurable_pastPairs D (ν - 1)
  have hshift := measurable_shiftTraj (V := V) (A := A) (X := X) (ν - 1)
  have hind : IndepFun (pastPairs D (ν - 1)) (shiftTraj (ν - 1)) μν := by
    dsimp only [μν]; rw [changeMeasure_def]; exact indepFun_pastPairs_shiftTraj Pobs D _ (ν - 1)
  have hprod : μν.map (fun ω ↦ (pastPairs D (ν - 1) ω, shiftTraj (ν - 1) ω)) =
      (μ0.map (pastPairs D (ν - 1))).prod μ₁ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hpast.aemeasurable hshift.aemeasurable).mp hind]
    dsimp only [μν, μ0, μ₁]
    rw [map_pastPairs_changeMeasure_eq_noChangeMeasure, map_shiftTraj_changeMeasure]
  have heval : μν {ω | (pastPairs D (ν - 1) ω, shiftTraj (ν - 1) ω) ∈ S} =
      ∫⁻ ω, μ₁ {ω' | (pastPairs D (ν - 1) ω, ω') ∈ S} ∂μ0 := by
    change μν ((fun ω ↦ (pastPairs D (ν - 1) ω, shiftTraj (ν - 1) ω)) ⁻¹' S) = _
    rw [← Measure.map_apply (hpast.prodMk hshift) hS, hprod, Measure.prod_apply hS,
      lintegral_map (measurable_measure_prodMk_left hS) hpast]; rfl
  have hfib_meas : Measurable (fun ω ↦ μ₁.real {ω' | (pastPairs D (ν - 1) ω, ω') ∈ S}) :=
    ENNReal.measurable_toReal.comp ((measurable_measure_prodMk_left hS).comp hpast)
  have hfib_int : Integrable (fun ω ↦ μ₁.real {ω' | (pastPairs D (ν - 1) ω, ω') ∈ S}) μ0 :=
    Integrable.of_bound hfib_meas.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hlint : ∫⁻ ω, ENNReal.ofReal (μ₁.real {ω' | (pastPairs D (ν - 1) ω, ω') ∈ S}) ∂μ0 =
      ∫⁻ ω, μ₁ {ω' | (pastPairs D (ν - 1) ω, ω') ∈ S} ∂μ0 :=
    lintegral_congr fun _ ↦ ENNReal.ofReal_toReal (measure_ne_top μ₁ _)
  change μν.real {ω | (pastPairs D (ν - 1) ω, shiftTraj (ν - 1) ω) ∈ S} =
    ∫ ω, μ₁.real {ω' | (pastPairs D (ν - 1) ω, ω') ∈ S} ∂μ0
  rw [measureReal_def, heval, ← hlint,
    ← ofReal_integral_eq_lintegral_ofReal hfib_int (ae_of_all _ fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

end ExploreIncrementSubgaussian

end

end Papers.arxiv_2107_10492
