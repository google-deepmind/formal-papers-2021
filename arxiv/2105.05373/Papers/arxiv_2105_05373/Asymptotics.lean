module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yue You, Mark van der Laan, Philip Collender, Qu Cheng, Alan Hubbard, Nicholas P Jewell,
Zhiyue Tom Hu, Robin Mejia, Justin Remais, "Estimation of population size based on capture
recapture designs and evaluation of the estimation reliability", arXiv:2105.05373 (v1),
https://arxiv.org/abs/2105.05373. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2105_05373.LogLinearModel
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Empirical Cell Process, $o_P$ Calculus, and Asymptotic Normality

This module establishes the empirical-measure, convergence-in-probability, and central-limit
foundations for capture–recapture estimators in Section 3 and Appendix A.6 of
`main.tex` (`arXiv:2105.05373v1`):

- The empirical cell-frequency distribution `empiricalCellDist B n ω` for an i.i.d. sample
  $B_0, \dots, B_{n-1} : \Omega \to \mathrm{ObservedHistory}\,K$, its exact expectation
  identity `observedExpectation_empiricalCellDist`, and bridges to
  `TauCeti.Probability.empiricalMeasure` (`empiricalCellDist_succ_eq_empiricalMeasure`,
  `observedExpectation_empiricalCellDist_succ`).
- Standard convergence in measure predicates (`IsLittleOPInvSqrt`, `IsLittleOPInvFourthRoot`)
  stated directly on Mathlib's `MeasureTheory.TendstoInMeasure`, together with closure rules,
  tightness under convergence in measure, Chebyshev tightness `tight_sqrt_mul_empirical_sub`, and
  cellwise consistency `isLittleOPInvFourthRoot_empiricalCellDist_sub`.
- Asymptotic normality of any asymptotically linear capture–recapture estimator on an i.i.d.
  sample `tendstoInDistribution_sqrt_mul_of_asymptotically_linear`.

## Main declarations

- `Papers.arxiv_2105_05373.empiricalCellDist`: empirical distribution
  $P_n(b) = n^{-1} \sum_{i < n} \mathbf{1}\{B_i = b\}$ on `ObservedHistory K`.
- `Papers.arxiv_2105_05373.empiricalCellDist_succ_eq_empiricalMeasure`,
  `Papers.arxiv_2105_05373.observedExpectation_empiricalCellDist_succ`:
  bridges between `empiricalCellDist B (n + 1) ω` and `TauCeti.Probability.empiricalMeasure`.
- `Papers.arxiv_2105_05373.IsLittleOPInvSqrt`,
  `Papers.arxiv_2105_05373.IsLittleOPInvFourthRoot`: $o_P(n^{-1/2})$ and $o_P(n^{-1/4})$
  rates defined via `MeasureTheory.TendstoInMeasure`.
- `Papers.arxiv_2105_05373.tendstoInDistribution_sqrt_mul_of_asymptotically_linear`:
  $\sqrt{n}(\hat{\psi}_n - \psi_0) \xrightarrow{d} \mathcal{N}(0, E_{P_0}[D_0^2])$ for
  asymptotically linear estimators (Section 3 lines 404–420).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.05373v1`):
- Section 3 (lines 404–420): `empiricalCellDist`,
  `tendstoInDistribution_sqrt_mul_of_asymptotically_linear`.
- Appendix A.6 (lines 1500–1548): `IsLittleOPInvSqrt`, `IsLittleOPInvFourthRoot`,
  `tight_sqrt_mul_empirical_sub`, `isLittleOPInvFourthRoot_empiricalCellDist_sub`.
-/

public section

namespace Papers.arxiv_2105_05373

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory

section EmpiricalCellDistribution

/-- Empirical cell-frequency distribution $P_n(b) = \frac{1}{n} \sum_{i < n}
\mathbf{1}\{B_i = b\}$ on `ObservedHistory K`. -/
noncomputable def empiricalCellDist {K : ℕ} {Ω : Type*} (B : ℕ → Ω → ObservedHistory K)
    (n : ℕ) (ω : Ω) : ObservedHistory K → ℝ :=
  fun b ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if B i ω = b then (1 : ℝ) else 0

/-- Definitional unfolding of `empiricalCellDist`. -/
lemma empiricalCellDist_def {K : ℕ} {Ω : Type*} (B : ℕ → Ω → ObservedHistory K)
    (n : ℕ) (ω : Ω) (b : ObservedHistory K) :
    empiricalCellDist B n ω b =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if B i ω = b then (1 : ℝ) else 0 := by rfl

/-- For every $n \ge 1$, `empiricalCellDist B n ω` is a valid observed probability distribution. -/
theorem isObservedDist_empiricalCellDist {K : ℕ} {Ω : Type*} (B : ℕ → Ω → ObservedHistory K)
    {n : ℕ} (hn : 0 < n) (ω : Ω) :
    IsObservedDist (empiricalCellDist B n ω) := by
  refine ⟨fun b ↦ ?_, ?_⟩
  · rw [empiricalCellDist_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num)
  · simp_rw [empiricalCellDist_def, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ i ∈ Finset.range n,
        ∑ b : ObservedHistory K, (if B i ω = b then (1 : ℝ) else 0) = 1 := fun i _ ↦ by
      simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Exact expectation identity: integrating $g$ against `empiricalCellDist B n ω` equals the
sample average $\frac{1}{n} \sum_{i < n} g(B_i(\omega))$. -/
theorem observedExpectation_empiricalCellDist {K : ℕ} {Ω : Type*}
    (B : ℕ → Ω → ObservedHistory K) (n : ℕ) (ω : Ω) (g : ObservedHistory K → ℝ) :
    observedExpectation (empiricalCellDist B n ω) g =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (B i ω) := by
  rw [observedExpectation_def]
  simp_rw [empiricalCellDist_def]
  have h1 :
      ∑ b : ObservedHistory K,
        g b * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if B i ω = b then 1 else 0) =
        (n : ℝ)⁻¹ * ∑ b : ObservedHistory K, ∑ i ∈ Finset.range n,
          if B i ω = b then g b else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [h1, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- For sample size $n + 1$, `empiricalCellDist B (n + 1) ω b` equals the probability mass assigned
to `{b}` by `TauCeti.Probability.empiricalMeasure (fun i ↦ B i ω) n`. -/
theorem empiricalCellDist_succ_eq_empiricalMeasure {K : ℕ} {Ω : Type*}
    (B : ℕ → Ω → ObservedHistory K) (n : ℕ) (ω : Ω) (b : ObservedHistory K) :
    empiricalCellDist B (n + 1) ω b =
      ((TauCeti.Probability.empiricalMeasure (fun i ↦ B i ω) n :
        Measure (ObservedHistory K)) {b}).toReal := by
  rw [empiricalCellDist_def,
    TauCeti.Probability.empiricalMeasure_process_apply_toReal (MeasurableSet.singleton b)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : B i ω = b <;> simp [h]

/-- For sample size $n + 1$, `observedExpectation (empiricalCellDist B (n + 1) ω) g` equals the
Bochner integral of `g` against `TauCeti.Probability.empiricalMeasure (fun i ↦ B i ω) n`. -/
theorem observedExpectation_empiricalCellDist_succ {K : ℕ} {Ω : Type*}
    (B : ℕ → Ω → ObservedHistory K) (n : ℕ) (ω : Ω) (g : ObservedHistory K → ℝ) :
    observedExpectation (empiricalCellDist B (n + 1) ω) g =
      ∫ b, g b ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ B i ω) n :
        Measure (ObservedHistory K)) := by
  rw [observedExpectation_empiricalCellDist,
    TauCeti.Probability.integral_empiricalMeasure (measurable_of_finite g).stronglyMeasurable,
    smul_eq_mul]

end EmpiricalCellDistribution

section ConvergenceInMeasureHelpers

/-- $X_n = o_P(n^{-1/2})$, i.e. $\sqrt{n} X_n \xrightarrow{P} 0$ under `TendstoInMeasure`. -/
@[expose] def IsLittleOPInvSqrt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) : Prop :=
  TendstoInMeasure μ (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * X n ω) atTop 0

/-- Definitional unfolding of `IsLittleOPInvSqrt`. -/
lemma isLittleOPInvSqrt_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) :
    IsLittleOPInvSqrt μ X =
      TendstoInMeasure μ (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * X n ω) atTop 0 := by rfl

/-- $X_n = o_P(n^{-1/4})$, i.e. $n^{1/4} X_n \xrightarrow{P} 0$ under `TendstoInMeasure`. -/
@[expose] def IsLittleOPInvFourthRoot {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) : Prop :=
  TendstoInMeasure μ (fun (n : ℕ) ω ↦ Real.sqrt (Real.sqrt (n : ℝ)) * X n ω) atTop 0

/-- Definitional unfolding of `IsLittleOPInvFourthRoot`. -/
lemma isLittleOPInvFourthRoot_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) :
    IsLittleOPInvFourthRoot μ X =
      TendstoInMeasure μ (fun (n : ℕ) ω ↦ Real.sqrt (Real.sqrt (n : ℝ)) * X n ω) atTop 0 := by rfl

/-- Monotonicity of convergence in measure to $0$: if eventually $|Y_n(\omega)| \le |X_n(\omega)|$
for all $\omega$, then `TendstoInMeasure μ X atTop 0` implies `TendstoInMeasure μ Y atTop 0`. -/
theorem tendstoInMeasure_zero_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} (hX : TendstoInMeasure μ X atTop 0)
    (hle : ∀ᶠ (n : ℕ) in atTop, ∀ ω, |Y n ω| ≤ |X n ω|) :
    TendstoInMeasure μ Y atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hX ⊢
  intro ε hε
  have hXε := hX ε hε
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hXε ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hXε
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hle] with n hn
  exact measure_mono fun ω hω ↦ hω.trans (hn ω)

/-- Sum closure of convergence in measure to $0$. -/
theorem tendstoInMeasure_zero_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} (hX : TendstoInMeasure μ X atTop 0)
    (hY : TendstoInMeasure μ Y atTop 0) :
    TendstoInMeasure μ (fun n ω ↦ X n ω + Y n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  have hXε := hX (ε / 2) (half_pos hε)
  have hYε := hY (ε / 2) (half_pos hε)
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hXε hYε ⊢
  have hsum :
      Tendsto (fun n : ℕ ↦ μ {ω | ε / 2 ≤ |X n ω|} + μ {ω | ε / 2 ≤ |Y n ω|})
        atTop (𝓝 (0 + 0)) := hXε.add hYε
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun n ↦ ?_)
  calc
    μ {ω | ε ≤ |X n ω + Y n ω|}
      ≤ μ ({ω | ε / 2 ≤ |X n ω|} ∪ {ω | ε / 2 ≤ |Y n ω|}) := by
        refine measure_mono fun ω hω ↦ ?_
        by_contra h
        rw [Set.mem_union, not_or] at h
        have h1 : |X n ω| < ε / 2 := lt_of_not_ge h.1
        have h2 : |Y n ω| < ε / 2 := lt_of_not_ge h.2
        have htri := abs_add_le (X n ω) (Y n ω)
        have hmem : ε ≤ |X n ω + Y n ω| := hω
        linarith
    _ ≤ μ {ω | ε / 2 ≤ |X n ω|} + μ {ω | ε / 2 ≤ |Y n ω|} := measure_union_le _ _

/-- Subtraction closure of convergence in measure to $0$. -/
theorem tendstoInMeasure_zero_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} (hX : TendstoInMeasure μ X atTop 0)
    (hY : TendstoInMeasure μ Y atTop 0) :
    TendstoInMeasure μ (fun n ω ↦ X n ω - Y n ω) atTop 0 := by
  have hneg : TendstoInMeasure μ (fun n ω ↦ -Y n ω) atTop 0 :=
    tendstoInMeasure_zero_of_abs_le hY (Eventually.of_forall fun n ω ↦ by simp)
  simpa only [sub_eq_add_neg] using tendstoInMeasure_zero_add hX hneg

/-- Constant scalar multiplication closure of convergence in measure to $0$. -/
theorem tendstoInMeasure_zero_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (c : ℝ) (hX : TendstoInMeasure μ X atTop 0) :
    TendstoInMeasure μ (fun n ω ↦ c * X n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hX ⊢
  intro ε hε
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hX ⊢
  by_cases hc : c = 0
  · subst hc
    have hempty : ∀ n : ℕ, {ω : Ω | ε ≤ |0 * X n ω|} = ∅ := fun n ↦ by
      ext ω; simp [not_le.mpr hε]
    simp_rw [hempty, measure_empty]
    exact tendsto_const_nhds
  · have hpos : 0 < ε / |c| := div_pos hε (abs_pos.mpr hc)
    refine (hX (ε / |c|) hpos).congr fun n ↦ ?_
    congr 1; ext ω
    change ε / |c| ≤ |X n ω| ↔ ε ≤ |c * X n ω|
    rw [abs_mul, div_le_iff₀ (abs_pos.mpr hc), mul_comm]

/-- Finite sum closure of convergence in measure to $0$. -/
theorem tendstoInMeasure_zero_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {X : ι → ℕ → Ω → ℝ} (hX : ∀ i ∈ s, TendstoInMeasure μ (X i) atTop 0) :
    TendstoInMeasure μ (fun n ω ↦ ∑ i ∈ s, X i n ω) atTop 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs]
    have hempty : ∀ n : ℕ, {ω : Ω | ε ≤ |∑ i ∈ (∅ : Finset ι), X i n ω|} = ∅ := fun n ↦ by
      ext ω; simp [not_le.mpr hε]
    simp_rw [hempty, measure_empty]
    exact tendsto_const_nhds
  | @insert a s ha ih =>
    have h1 := hX a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)
    have hadd := tendstoInMeasure_zero_add h1 h2
    refine tendstoInMeasure_zero_of_abs_le hadd (Eventually.of_forall fun n ω ↦ ?_)
    rw [Finset.sum_insert ha]

/-- $o_P(1) \cdot O_P(1) = o_P(1)$: if $Y_n \xrightarrow{P} 0$ and $Z_n$ is tight in measure,
then $Y_n Z_n \xrightarrow{P} 0$. -/
theorem tendstoInMeasure_zero_mul_of_tight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y Z : ℕ → Ω → ℝ} (hY : TendstoInMeasure μ Y atTop 0)
    (hZ : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ (n : ℕ) in atTop, μ {ω | M ≤ |Z n ω|} ≤ η) :
    TendstoInMeasure μ (fun n ω ↦ Y n ω * Z n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hY ⊢
  intro ε hε
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hY ⊢
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  have hhalf : (0 : ℝ≥0∞) < δ / 2 := ENNReal.div_pos hδ.ne' (by simp)
  obtain ⟨M, hM, hZM⟩ := hZ (δ / 2) hhalf
  have hYlim : ∀ᶠ n : ℕ in atTop, μ {ω | ε / M ≤ |Y n ω|} ≤ δ / 2 := by
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp (hY (ε / M) (div_pos hε hM))) (δ / 2) hhalf
    exact Filter.eventually_atTop.mpr ⟨N, hN⟩
  have hboth : ∀ᶠ n : ℕ in atTop,
      μ {ω | M ≤ |Z n ω|} ≤ δ / 2 ∧ μ {ω | ε / M ≤ |Y n ω|} ≤ δ / 2 := hZM.and hYlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hboth
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hZn, hYn⟩ := hN n hn
  calc
    μ {ω | ε ≤ |Y n ω * Z n ω|}
      ≤ μ ({ω | ε / M ≤ |Y n ω|} ∪ {ω | M ≤ |Z n ω|}) := by
        refine measure_mono fun ω hω ↦ ?_
        by_contra h
        rw [Set.mem_union, not_or] at h
        have h1 : |Y n ω| < ε / M := lt_of_not_ge h.1
        have h2 : |Z n ω| < M := lt_of_not_ge h.2
        have hmem : ε ≤ |Y n ω * Z n ω| := hω
        rw [abs_mul] at hmem
        have hlt : |Y n ω| * |Z n ω| < (ε / M) * M := by
          have ha : |Y n ω| * |Z n ω| ≤ |Y n ω| * M :=
            mul_le_mul_of_nonneg_left h2.le (abs_nonneg _)
          have hb : |Y n ω| * M < (ε / M) * M := mul_lt_mul_of_pos_right h1 hM
          exact lt_of_le_of_lt ha hb
        rw [div_mul_cancel₀ _ hM.ne'] at hlt
        linarith
    _ ≤ μ {ω | ε / M ≤ |Y n ω|} + μ {ω | M ≤ |Z n ω|} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hYn hZn
    _ = δ := ENNReal.add_halves δ

/-- Any sequence converging in measure to a constant $c \in \mathbb{R}$ is tight in measure. -/
theorem tight_of_tendstoInMeasure_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {c : ℝ} (hX : TendstoInMeasure μ X atTop (fun _ ↦ c)) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ (n : ℕ) in atTop, μ {ω | M ≤ |X n ω|} ≤ η := by
  rw [tendstoInMeasure_iff_norm] at hX
  intro η hη
  refine ⟨|c| + 1, by positivity, ?_⟩
  have h1 := (ENNReal.tendsto_atTop_zero.mp (hX 1 one_pos)) η hη
  refine Filter.eventually_atTop.mpr ?_
  obtain ⟨N, hN⟩ := h1
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsub : {ω : Ω | |c| + 1 ≤ |X n ω|} ⊆ {ω : Ω | 1 ≤ ‖X n ω - c‖} := fun ω hω ↦ by
    have hmem : |c| + 1 ≤ |X n ω| := hω
    have htri : |X n ω| ≤ |X n ω - c| + |c| := by
      have hs : X n ω = (X n ω - c) + c := by ring
      have hle := abs_add_le (X n ω - c) c
      rwa [← hs] at hle
    change 1 ≤ ‖X n ω - c‖
    rw [Real.norm_eq_abs]
    linarith
  exact (measure_mono hsub).trans (hN n hn)

/-- Squaring rule: $X_n = o_P(n^{-1/4}) \implies X_n^2 = o_P(n^{-1/2})$. -/
theorem isLittleOPInvSqrt_sq_of_invFourthRoot {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsLittleOPInvFourthRoot μ X) :
    IsLittleOPInvSqrt μ (fun n ω ↦ X n ω ^ 2) := by
  rw [isLittleOPInvSqrt_def, tendstoInMeasure_iff_norm]
  rw [isLittleOPInvFourthRoot_def, tendstoInMeasure_iff_norm] at hX
  intro ε hε
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hX ⊢
  have hsqrtε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  refine (hX (Real.sqrt ε) hsqrtε).congr fun n ↦ ?_
  congr 1; ext ω
  change Real.sqrt ε ≤ |Real.sqrt (Real.sqrt (n : ℝ)) * X n ω| ↔
    ε ≤ |Real.sqrt (n : ℝ) * X n ω ^ 2|
  have hnn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (n : ℝ) * X n ω ^ 2 = (Real.sqrt (Real.sqrt (n : ℝ)) * X n ω) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnn]
  rw [hsq, abs_of_nonneg (sq_nonneg (Real.sqrt (Real.sqrt (n : ℝ)) * X n ω))]
  constructor
  · intro h
    rw [← Real.sq_sqrt hε.le, ← sq_abs (Real.sqrt (Real.sqrt (n : ℝ)) * X n ω)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  · intro h
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h

/-- $X_n = o_P(n^{-1/4})$ implies $X_n \xrightarrow{P} 0$. -/
theorem IsLittleOPInvFourthRoot.tendstoInMeasure_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsLittleOPInvFourthRoot μ X) :
    TendstoInMeasure μ X atTop 0 := by
  refine tendstoInMeasure_zero_of_abs_le hX ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn ω
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1' : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      simpa using Real.sqrt_le_sqrt hn'
    simpa using Real.sqrt_le_sqrt h1'
  exact le_mul_of_one_le_left (abs_nonneg _) h1

end ConvergenceInMeasureHelpers

section EmpiricalProcessAndCLT

private lemma integral_comp_finite_eq_observedExpectation {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ObservedHistory K} {P₀ : ObservedHistory K → ℝ}
    (hX_meas : Measurable X)
    (hX_law : ∀ b : ObservedHistory K, (μ {ω | X ω = b}).toReal = P₀ b)
    (f : ObservedHistory K → ℝ) :
    ∫ ω, f (X ω) ∂μ = observedExpectation P₀ f := by
  have hdecomp : (fun ω ↦ f (X ω)) =
      fun ω ↦ ∑ b : ObservedHistory K, Set.indicator {ω' | X ω' = b} (fun _ ↦ f b) ω := by
    ext ω
    rw [Finset.sum_eq_single (X ω)]
    · simp
    · intro b _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdecomp, integral_finsetSum]
  · rw [observedExpectation_def]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hms : MeasurableSet {ω' | X ω' = b} := hX_meas (MeasurableSet.singleton b)
    rw [integral_indicator_const _ hms, smul_eq_mul, mul_comm, Measure.real_def, hX_law b]
  · intro b _
    exact (integrable_const (f b)).indicator (hX_meas (MeasurableSet.singleton b))

private lemma exists_bound_observed {K : ℕ} (f : ObservedHistory K → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ObservedHistory K, |f b| ≤ C := by
  rcases (Finset.univ : Finset (ObservedHistory K)).eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, le_refl 0, fun b ↦ absurd (Finset.mem_univ b) (by rw [hemp]; simp)⟩
  · obtain ⟨b₀, _, hb₀⟩ := Finset.exists_max_image Finset.univ (fun b ↦ |f b|) hne
    exact ⟨|f b₀|, abs_nonneg _, fun b ↦ hb₀ b (Finset.mem_univ b)⟩

/-- Chebyshev bound for i.i.d. sample averages of a bounded measurable function $g$ on
`ObservedHistory K`: the centered empirical process $\sqrt{n} (P_n - P_0) g$ is uniformly
bounded in $L^2(\mu)$, hence tight in measure. -/
theorem tight_sqrt_mul_empirical_sub {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ObservedHistory K} {P₀ : ObservedHistory K → ℝ}
    (hB_meas : ∀ i, Measurable (B i))
    (hB_indep : iIndepFun B μ)
    (hB_law : ∀ i (b : ObservedHistory K), (μ {ω | B i ω = b}).toReal = P₀ b)
    (g : ObservedHistory K → ℝ) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ (n : ℕ) in atTop,
        μ {ω | M ≤ |Real.sqrt (n : ℝ) *
          (observedExpectation (empiricalCellDist B n ω) g - observedExpectation P₀ g)|} ≤ η := by
  let v : ℝ := ∑ b : ObservedHistory K, (g b - observedExpectation P₀ g) ^ 2 * P₀ b
  have hv_nonneg : 0 ≤ v := by
    refine Finset.sum_nonneg fun b _ ↦ mul_nonneg (sq_nonneg _) ?_
    rw [← hB_law 0 b]; exact ENNReal.toReal_nonneg
  have hmean_i : ∀ i, ∫ ω, (g (B i ω) - observedExpectation P₀ g) ∂μ = 0 := by
    intro i
    have hint_g := integral_comp_finite_eq_observedExpectation (hB_meas i) (hB_law i) g
    obtain ⟨C, _, hC⟩ := exists_bound_observed g
    have hint_sub : Integrable (fun ω ↦ g (B i ω)) μ :=
      Integrable.of_bound ((measurable_of_finite g).comp (hB_meas i)).aestronglyMeasurable C
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC (B i ω))
    rw [integral_sub hint_sub (integrable_const _), hint_g, integral_const, probReal_univ,
      one_smul, sub_self]
  have hsq_i : ∀ i, ∫ ω, (g (B i ω) - observedExpectation P₀ g) ^ 2 ∂μ = v := by
    intro i
    simpa only [v, observedExpectation_def] using
      integral_comp_finite_eq_observedExpectation (hB_meas i) (hB_law i)
        (fun b ↦ (g b - observedExpectation P₀ g) ^ 2)
  have hvar_sum : ∀ (n : ℕ), 0 < n →
      ∫ ω, (Real.sqrt (n : ℝ) *
        (observedExpectation (empiricalCellDist B n ω) g - observedExpectation P₀ g)) ^ 2 ∂μ =
      v := by
    intro n hn
    let Y : ℕ → Ω → ℝ := fun i ω ↦ g (B i ω) - observedExpectation P₀ g
    have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
      ((measurable_of_finite g).comp (hB_meas i)).sub measurable_const
    have hY_indep : iIndepFun Y μ :=
      hB_indep.comp (fun _ b ↦ g b - observedExpectation P₀ g) (fun _ ↦ measurable_of_finite _)
    have hrew : ∀ ω,
        (Real.sqrt (n : ℝ) *
          (observedExpectation (empiricalCellDist B n ω) g - observedExpectation P₀ g)) ^ 2 =
        (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, Y i ω) ^ 2 := by
      intro ω
      rw [observedExpectation_empiricalCellDist]
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have havg : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (B i ω) - observedExpectation P₀ g =
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω := by
        simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_sub]
        rw [← mul_assoc, inv_mul_cancel₀ hn', one_mul]
      rw [havg, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_pow]
      field_simp [hn']
    simp_rw [hrew, integral_const_mul, sq, Finset.sum_mul, Finset.mul_sum]
    obtain ⟨C, hC_nn, hC⟩ := exists_bound_observed (fun b ↦ g b - observedExpectation P₀ g)
    have hpair_int : ∀ i j, Integrable (fun ω ↦ Y i ω * Y j ω) μ := fun i j ↦
      Integrable.of_bound ((hY_meas i).mul (hY_meas j)).aestronglyMeasurable (C * C)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hC (B i ω)) (hC (B j ω)) (abs_nonneg _) hC_nn)
    rw [integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ hpair_int i j]
    have hinner : ∀ i ∈ Finset.range n,
        ∫ ω, ∑ j ∈ Finset.range n, Y i ω * Y j ω ∂μ = v := by
      intro i hi
      rw [integral_finsetSum _ fun j _ ↦ hpair_int i j, Finset.sum_eq_single i]
      · simpa only [sq] using hsq_i i
      · intro j _ hji
        have hind : IndepFun (Y i) (Y j) μ := hY_indep.indepFun hji.symm
        rw [hind.integral_fun_mul_eq_mul_integral (hY_meas i).aestronglyMeasurable
          (hY_meas j).aestronglyMeasurable, hmean_i i, zero_mul]
      · intro h; exact absurd hi h
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  intro η hη
  by_cases hηtop : η = ⊤
  · subst hηtop
    exact ⟨1, one_pos, Eventually.of_forall fun _ ↦ le_top⟩
  · have hηpos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
    let M : ℝ := Real.sqrt ((v + 1) / η.toReal)
    have hMpos : 0 < M := Real.sqrt_pos.mpr (div_pos (by linarith) hηpos)
    refine ⟨M, hMpos, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hpos : 0 < n := hn
    let Z : Ω → ℝ := fun ω ↦
      Real.sqrt (n : ℝ) *
        (observedExpectation (empiricalCellDist B n ω) g - observedExpectation P₀ g)
    have hZ_meas : Measurable Z := by
      have hsum_meas : Measurable (fun ω ↦ ∑ i ∈ Finset.range n, g (B i ω)) :=
        Finset.measurable_sum _ fun i _ ↦ (measurable_of_finite g).comp (hB_meas i)
      have heq : Z = fun ω ↦ Real.sqrt (n : ℝ) *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (B i ω) - observedExpectation P₀ g) := by
        ext ω; simp only [Z, observedExpectation_empiricalCellDist]
      rw [heq]
      exact measurable_const.mul ((measurable_const.mul hsum_meas).sub measurable_const)
    obtain ⟨C, _, hC⟩ := exists_bound_observed (fun b ↦ g b - observedExpectation P₀ g)
    have hZ_sq_int : Integrable (fun ω ↦ Z ω ^ 2) μ := by
      refine Integrable.of_bound (hZ_meas.pow_const 2).aestronglyMeasurable
        ((Real.sqrt (n : ℝ) * C) ^ 2) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (Z ω)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      simp only [Z, observedExpectation_empiricalCellDist, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      have havg : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (B i ω) - observedExpectation P₀ g =
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (g (B i ω) - observedExpectation P₀ g) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_sub]
        rw [← mul_assoc, inv_mul_cancel₀ hn', one_mul]
      rw [havg, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      calc
        (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n, (g (B i ω) - observedExpectation P₀ g)|
          ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |g (B i ω) - observedExpectation P₀ g| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ ≤ (n : ℝ)⁻¹ * ∑ _i ∈ Finset.range n, C :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hC (B i ω))
              (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = C := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hn', one_mul]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (Z ω))
      hZ_sq_int (M ^ 2)
    have hsub : {ω | M ≤ |Z ω|} ⊆ {ω | M ^ 2 ≤ Z ω ^ 2} := fun ω hω ↦ by
      have hmem : M ≤ |Z ω| := hω
      change M ^ 2 ≤ Z ω ^ 2
      rw [← sq_abs (Z ω)]
      exact pow_le_pow_left₀ hMpos.le hmem 2
    have hle_real : μ.real {ω | M ≤ |Z ω|} ≤ v / M ^ 2 := by
      have h1 : M ^ 2 * μ.real {ω | M ≤ |Z ω|} ≤ v := by
        calc
          M ^ 2 * μ.real {ω | M ≤ |Z ω|}
            ≤ M ^ 2 * μ.real {ω | M ^ 2 ≤ Z ω ^ 2} :=
              mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg M)
          _ ≤ ∫ ω, Z ω ^ 2 ∂μ := hmarkov
          _ = v := hvar_sum n hpos
      rw [le_div_iff₀ (sq_pos_of_pos hMpos)]
      linarith
    have hMsq : M ^ 2 = (v + 1) / η.toReal := Real.sq_sqrt (div_pos (by linarith) hηpos).le
    have hle_eta : μ.real {ω | M ≤ |Z ω|} ≤ η.toReal := by
      calc
        μ.real {ω | M ≤ |Z ω|} ≤ v / ((v + 1) / η.toReal) := by rw [← hMsq]; exact hle_real
        _ = (v / (v + 1)) * η.toReal := by field_simp [hηpos.ne', (by linarith : v + 1 ≠ 0)]
        _ ≤ 1 * η.toReal := mul_le_mul_of_nonneg_right
            ((div_le_one (by linarith)).mpr (by linarith)) hηpos.le
        _ = η.toReal := one_mul _
    change μ {ω | M ≤ |Z ω|} ≤ η
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← ENNReal.ofReal_toReal hηtop]
    exact ENNReal.ofReal_le_ofReal (by rw [← Measure.real_def]; exact hle_eta)

/-- Cellwise empirical frequency consistency: for an i.i.d. sample $B_i \sim P_0$ on
`ObservedHistory K`, $|P_n(b_0) - P_0(b_0)| = o_P(n^{-1/4})$ (in fact $O_P(n^{-1/2})$). -/
theorem isLittleOPInvFourthRoot_empiricalCellDist_sub {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ObservedHistory K} {P₀ : ObservedHistory K → ℝ}
    (hB_meas : ∀ i, Measurable (B i))
    (hB_indep : iIndepFun B μ)
    (hB_law : ∀ i (b : ObservedHistory K), (μ {ω | B i ω = b}).toReal = P₀ b)
    (b₀ : ObservedHistory K) :
    IsLittleOPInvFourthRoot μ (fun n ω ↦ empiricalCellDist B n ω b₀ - P₀ b₀) := by
  let g : ObservedHistory K → ℝ := fun b ↦ if b = b₀ then 1 else 0
  have htight := tight_sqrt_mul_empirical_sub hB_meas hB_indep hB_law g
  have hY :
      TendstoInMeasure μ (fun (n : ℕ) (_ : Ω) ↦ (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs]
    have hgt : ∀ᶠ (n : ℕ) in atTop, (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ < ε := by
      have hlim : Tendsto (fun n : ℕ ↦ (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹) atTop (𝓝 0) :=
        Tendsto.inv_tendsto_atTop
          ((Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).comp tendsto_natCast_atTop_atTop)
      exact hlim.eventually (Iio_mem_nhds hε)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hgt] with n hn
    have hempty : {ω : Ω | ε ≤ |(Real.sqrt (Real.sqrt (n : ℝ)))⁻¹|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rwa [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    rw [hempty, measure_empty]
  have hprod := tendstoInMeasure_zero_mul_of_tight hY htight
  refine tendstoInMeasure_zero_of_abs_le hprod ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn ω
  have hobs_emp : observedExpectation (empiricalCellDist B n ω) g = empiricalCellDist B n ω b₀ := by
    rw [observedExpectation_def]; simp [g]
  have hobs_p0 : observedExpectation P₀ g = P₀ b₀ := by
    rw [observedExpectation_def]; simp [g]
  rw [hobs_emp, hobs_p0]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq_pos : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  set r := Real.sqrt (Real.sqrt (n : ℝ))
  have hr_sq : Real.sqrt (n : ℝ) = r * r := (Real.mul_self_sqrt (Real.sqrt_nonneg (n : ℝ))).symm
  have hfac : r⁻¹ * Real.sqrt (n : ℝ) = r := by
    rw [hr_sq, ← mul_assoc, inv_mul_cancel₀ hsq_pos.ne', one_mul]
  rw [← mul_assoc, hfac]

/-- Asymptotic normality of any asymptotically linear estimator $\hat{\psi}_n$ on an i.i.d.
capture–recapture sample $B_i \sim P_0$: if $\hat{\psi}_n - \psi_0 = (P_n - P_0) D_0 +
o_P(n^{-1/2})$ with $E_{P_0}[D_0] = 0$, then
$\sqrt{n} (\hat{\psi}_n - \psi_0) \xrightarrow{d} \mathcal{N}(0, \sigma_0^2)$ where
$\sigma_0^2 = E_{P_0}[D_0^2]$. -/
theorem tendstoInDistribution_sqrt_mul_of_asymptotically_linear {K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ObservedHistory K} {P₀ : ObservedHistory K → ℝ}
    (hB_meas : ∀ i, Measurable (B i))
    (hB_indep : iIndepFun B μ)
    (hB_ident : ∀ i, IdentDistrib (B i) (B 0) μ μ)
    (hB_law : ∀ (b : ObservedHistory K), (μ {ω | B 0 ω = b}).toReal = P₀ b)
    (D₀ : ObservedHistory K → ℝ) (hD₀_zero : observedExpectation P₀ D₀ = 0)
    (psiHat : ℕ → Ω → ℝ) (hpsiHat_meas : ∀ n, AEMeasurable (psiHat n) μ)
    (psi₀ : ℝ)
    (hal : IsLittleOPInvSqrt μ (fun n ω ↦
      (psiHat n ω - psi₀) - observedExpectation (empiricalCellDist B n ω) D₀)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (psiHat n ω - psi₀)) atTop
      (fun x : ℝ ↦ x) (fun _ ↦ μ)
      (gaussianReal 0 (observedExpectation P₀ (fun b ↦ D₀ b ^ 2)).toNNReal) := by
  let Y : ℕ → Ω → ℝ := fun i ω ↦ D₀ (B i ω)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (measurable_of_finite D₀).comp (hB_meas i)
  have hY_indep : iIndepFun Y μ := hB_indep.comp (fun _ ↦ D₀) (fun _ ↦ measurable_of_finite D₀)
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i ↦
    (hB_ident i).comp (measurable_of_finite D₀)
  have hY_memLp : MemLp (Y 0) 2 μ := by
    obtain ⟨C, _, hC⟩ := exists_bound_observed D₀
    exact MemLp.of_bound (hY_meas 0).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC (B 0 ω))
  have hY_mean : μ[Y 0] = 0 := by
    simpa only [Y, hD₀_zero] using
      integral_comp_finite_eq_observedExpectation (hB_meas 0) hB_law D₀
  have hY_var : variance (Y 0) μ = observedExpectation P₀ (fun b ↦ D₀ b ^ 2) := by
    rw [variance_eq_integral (hY_meas 0).aemeasurable, hY_mean]
    simp only [sub_zero]
    simpa only [Y] using
      integral_comp_finite_eq_observedExpectation (hB_meas 0) hB_law (fun b ↦ D₀ b ^ 2)
  set v : ℝ≥0 := (observedExpectation P₀ (fun b ↦ D₀ b ^ 2)).toNNReal
  have hv_eq : (variance (Y 0) μ).toNNReal = v := by
    simp only [v, hY_var]
  have hlaw : HasLaw (fun x : ℝ ↦ x) (gaussianReal 0 (variance (Y 0) μ).toNNReal)
      (gaussianReal 0 v) := by
    rw [hv_eq]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hclt_base :
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, Y i ω - n * μ[Y 0]))
        atTop (fun x : ℝ ↦ x) (fun _ ↦ μ) (gaussianReal 0 v) :=
    ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub hlaw hY_memLp hY_indep hY_ident
  have hclt_dist :
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * observedExpectation (empiricalCellDist B n ω) D₀)
        atTop (fun x : ℝ ↦ x) (fun _ ↦ μ) (gaussianReal 0 v) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge' hclt_base ?_ ?_
    · intro n
      have hmeas : Measurable (fun ω ↦ Real.sqrt (n : ℝ) *
          observedExpectation (empiricalCellDist B n ω) D₀) := by
        simp_rw [observedExpectation_empiricalCellDist]
        exact measurable_const.mul
          (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hY_meas i))
      exact hmeas.aemeasurable
    · intro ε hε
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      have hempty :
          {ω : Ω | ε ≤ dist
            (Real.sqrt (n : ℝ) * observedExpectation (empiricalCellDist B n ω) D₀)
            ((Real.sqrt (n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, Y i ω - n * μ[Y 0]))} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
          observedExpectation_empiricalCellDist, hY_mean, mul_zero, sub_zero, Real.dist_eq]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        set s := Real.sqrt (n : ℝ)
        have hsq : (n : ℝ) = s * s := (Real.mul_self_sqrt hn_pos.le).symm
        have hfac : s * (n : ℝ)⁻¹ = s⁻¹ := by
          rw [hsq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hsq_ne, one_mul]
        have heq : s * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω) =
            s⁻¹ * ∑ i ∈ Finset.range n, Y i ω := by
          rw [← mul_assoc, hfac]
        rw [heq, sub_self, abs_zero]
        exact hε
      rw [hempty, measure_empty]
  refine tendstoInDistribution_of_tendsto_measure_dist_ge' hclt_dist ?_ ?_
  · intro n
    exact aemeasurable_const.mul ((hpsiHat_meas n).sub aemeasurable_const)
  · intro ε hε
    rw [isLittleOPInvSqrt_def, tendstoInMeasure_iff_norm] at hal
    have halε := hal ε hε
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at halε
    refine halε.congr fun n ↦ ?_
    congr 1; ext ω
    change ε ≤ |Real.sqrt (n : ℝ) *
        ((psiHat n ω - psi₀) - observedExpectation (empiricalCellDist B n ω) D₀)| ↔
      ε ≤ dist (Real.sqrt (n : ℝ) * (psiHat n ω - psi₀))
        (Real.sqrt (n : ℝ) * observedExpectation (empiricalCellDist B n ω) D₀)
    rw [Real.dist_eq, ← mul_sub]

end EmpiricalProcessAndCLT

end Papers.arxiv_2105_05373
