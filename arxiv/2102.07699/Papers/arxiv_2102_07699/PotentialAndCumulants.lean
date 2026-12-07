module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Julian Sahasrabudhe,
   "Anti-concentration of random variables from zero-free regions", arXiv:2102.07699,
   https://arxiv.org/abs/2102.07699. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2102_07699.CumulantDomination
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Measure.Basic
public import PaperLib.Probability.Moments.Cumulant
public import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Logarithmic Potentials, Companion Differences, Cumulant Decay, and Sector CLT

Analytic properties of $f_X(z)$ and $u_X(z) = \log \|f_X(z)\|$, companion differences
$\varphi_\gamma(z) = u(z) - u(e^{i\gamma} z)$, the cumulant bridge, Rogosinski's cumulant tail
decay, the variance lower bound $\mathrm{Var}(X) \geq c \gamma^{-2} \varphi_\gamma(1)$, and the
Berry--Esseen CLT under rotational decrease on $S(\delta / 2)$.

## Source correspondence
Formalizes Section 2 (Observation 5) and Section 3 (Eq. (5), Lemma 8, and conditional Lemma 6)
of Michelen and Sahasrabudhe, *Anti-concentration of random variables from zero-free regions*,
`arXiv:2102.07699` (*Discrete Analysis* 2022:13, `DOI: 10.19086/da.38590`), and the sector CLT
from `arXiv:1908.09020`.
## Formalization notes
See also `README.md` (`## Formalization Notes`): Equation (5)
(`michelen2022.tex:410`, repeated at `:460`) prints
$\mathrm{Var}(X) = a_2 / 2$, whereas from $u_X(e^w) = \sum_{j \geq 1} a_j \Re(w^j)$ the true
relation is $a_2 = \mathrm{Var}(X) / 2$ ($\mathrm{Var}(X) = 2 a_2$, proved in
`normalizedCumulant_logPotential_two` and witnessed by `eq_var_is_2nd_cumulant_counterexample`).
-/

public section
noncomputable section
open Complex Filter MeasureTheory Metric Polynomial ProbabilityTheory Set
open scoped Real Topology
namespace Papers.arxiv_2102_07699

/-! ### Basic Properties of the Probability Generating Polynomial -/

private lemma sum_over_fibers_eq_integral {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : Ω → ℕ} {n : ℕ} (hX : Measurable X) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) (F : Ω → E) (c : ℕ → E)
    (hF : ∀ ω : Ω, X ω ≤ n → F ω = c (X ω)) :
    (∑ k ∈ Finset.range (n + 1), μ.real {ω : Ω | X ω = k} • c k) = ∫ ω : Ω, F ω ∂μ := by
  have hmeas : ∀ k ∈ Finset.range (n + 1), MeasurableSet {ω : Ω | X ω = k} :=
    fun k _ ↦ hX (measurableSet_singleton k)
  have hF_const : ∀ k ∈ Finset.range (n + 1), Set.EqOn F (fun _ ↦ c k) {ω : Ω | X ω = k} :=
    fun k hk ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω
      rw [hF ω (hω ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), hω]
  have hunion : (⋃ k ∈ Finset.range (n + 1), {ω : Ω | X ω = k}) =ᵐ[μ] (Set.univ : Set Ω) := by
    filter_upwards [hsupp] with ω hω
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨X ω, Nat.lt_succ_of_le hω, rfl⟩⟩
  calc (∑ k ∈ Finset.range (n + 1), μ.real {ω : Ω | X ω = k} • c k)
      = ∑ k ∈ Finset.range (n + 1), ∫ ω in {ω : Ω | X ω = k}, F ω ∂μ := Finset.sum_congr rfl
          fun k hk ↦ by rw [MeasureTheory.setIntegral_congr_fun (hmeas k hk) (hF_const k hk),
            MeasureTheory.setIntegral_const]
    _ = ∫ ω in (⋃ k ∈ Finset.range (n + 1), {ω : Ω | X ω = k}), F ω ∂μ :=
          (MeasureTheory.integral_biUnion_finset (Finset.range (n + 1)) hmeas
            (fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.symm.trans hj))
            fun k hk ↦ (integrableOn_const (hs := measure_ne_top μ _) (hC := by simp)).congr_fun
              (hF_const k hk).symm (hmeas k hk)).symm
    _ = ∫ ω : Ω, F ω ∂μ := by
          rw [MeasureTheory.setIntegral_congr_set hunion, MeasureTheory.setIntegral_univ]

private lemma eval_pgfPoly_real {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℕ) (μ : Measure Ω)
    (n : ℕ) (t : ℝ) : Polynomial.eval t (pgfPoly X μ n) =
      ∑ k ∈ Finset.range (n + 1), μ.real {ω : Ω | X ω = k} * t ^ k := by
  rw [pgfPoly_def, ← Polynomial.coe_evalRingHom t, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]

private lemma eval_pgfPoly_complex {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℕ) (μ : Measure Ω)
    (n : ℕ) (z : ℂ) : Polynomial.eval z ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) =
      ∑ k ∈ Finset.range (n + 1), (μ.real {ω : Ω | X ω = k} : ℂ) * z ^ k := by
  rw [pgfPoly_def, Polynomial.map_sum, ← Polynomial.coe_evalRingHom z, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.coe_evalRingHom, Polynomial.map_monomial, Polynomial.eval_monomial]; rfl

/-- Every coefficient of `pgfPoly` is non-negative. -/
theorem coeff_pgfPoly_nonneg {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℕ) (μ : Measure Ω)
    (n k : ℕ) : 0 ≤ (pgfPoly X μ n).coeff k := by
  by_cases hk : k ≤ n
  · rw [coeff_pgfPoly_of_le X μ hk]; exact MeasureTheory.measureReal_nonneg
  · rw [coeff_pgfPoly_of_gt X μ (Nat.lt_of_not_ge hk)]

/-- For a measurable random variable $X$ supported almost everywhere on $\{0, \ldots, n\}$ under
a probability measure $\mu$, the coefficients of `pgfPoly` sum to $1$. -/
theorem sum_coeff_pgfPoly_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} {n : ℕ}
    (hX : Measurable X) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) :
    (∑ k ∈ Finset.range (n + 1), (pgfPoly X μ n).coeff k) = 1 := by
  have hsum := sum_over_fibers_eq_integral hX hsupp (fun _ : Ω ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ rfl)
  simp only [smul_eq_mul, mul_one, MeasureTheory.integral_const, MeasureTheory.probReal_univ]
    at hsum
  exact (Finset.sum_congr rfl fun k hk ↦ coeff_pgfPoly_of_le X μ
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans hsum

/-- Evaluation of `pgfPoly` at $1$ equals $1$ for any probability law supported on
$\{0, \ldots, n\}$. -/
theorem eval_pgfPoly_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} {n : ℕ}
    (hX : Measurable X) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) :
    Polynomial.eval (1 : ℝ) (pgfPoly X μ n) = 1 := by
  rw [eval_pgfPoly_real]; simp only [one_pow, mul_one]
  exact (Finset.sum_congr rfl fun k hk ↦ (coeff_pgfPoly_of_le X μ
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm).trans
    (sum_coeff_pgfPoly_eq_one hX hsupp)

/-- Evaluation of `pgfPoly` at a real number $t$ agrees with `TauCeti.Probability.pgf`. -/
theorem eval_pgfPoly_real_eq_pgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} {n : ℕ}
    (hX : Measurable X) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) (t : ℝ) :
    Polynomial.eval t (pgfPoly X μ n) = TauCeti.Probability.pgf X μ t := by
  rw [TauCeti.Probability.pgf_def, eval_pgfPoly_real]
  exact sum_over_fibers_eq_integral hX hsupp (fun ω ↦ t ^ X ω) (fun k ↦ t ^ k) (fun _ _ ↦ rfl)

/-- Normalization $u_X(1) = 0$ of the logarithmic potential. -/
theorem logPotential_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} {n : ℕ}
    (hX : Measurable X) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) : logPotential X μ n 1 = 0 := by
  rw [logPotential_def]
  have h1 : Polynomial.eval (1 : ℂ) ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 1 := by
    simpa [eval_pgfPoly_one hX hsupp] using
      Polynomial.eval_map_apply (algebraMap ℝ ℂ) (1 : ℝ) (p := pgfPoly X μ n)
  simp [h1]

/-- When $\mathbb{P}(X = n) > 0$, the generating polynomial `pgfPoly` has exact degree $n$. -/
theorem natDegree_pgfPoly_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} (hn : 0 < μ.real {ω : Ω | X ω = n}) :
    (pgfPoly X μ n).natDegree = n := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦
    coeff_pgfPoly_of_gt X μ hk) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_pgfPoly_of_le X μ le_rfl]; exact hn.ne'

/-! ### Symmetry, Weak Positivity, Harmonicity, and Logarithmic Growth of $u_X$ -/

/-- The logarithmic potential $u_X$ of any integer-valued random variable is conjugate-symmetric
on every sector. -/
theorem isSymmetricOnSector_logPotential {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ) (μ : Measure Ω) (n : ℕ) (α β : ℝ) :
    IsSymmetricOnSector (logPotential X μ n) α β := by
  rw [isSymmetricOnSector_iff]; intro z _ _
  simp only [logPotential_def]
  rw [show Polynomial.eval (starRingEnd ℂ z) ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) =
      starRingEnd ℂ (Polynomial.eval z ((pgfPoly X μ n).map (algebraMap ℝ ℂ))) from by
    rw [eval_pgfPoly_complex, eval_pgfPoly_complex, map_sum]; simp, Complex.norm_conj]

/-- Triangle inequality for the generating polynomial: $\|f_X(z)\| \leq f_X(\|z\|)$ for all
$z \in \mathbb{C}$, since every coefficient of $f_X$ is non-negative. -/
theorem norm_eval_pgfPoly_le_eval_norm {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ) (μ : Measure Ω) (n : ℕ) (z : ℂ) :
    ‖Polynomial.eval z ((pgfPoly X μ n).map (algebraMap ℝ ℂ))‖ ≤
      Polynomial.eval ‖z‖ (pgfPoly X μ n) := by
  rw [eval_pgfPoly_complex, eval_pgfPoly_real]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg MeasureTheory.measureReal_nonneg,
      norm_pow])

/-- Weak positivity of $u_X$ on any sector where $f_X$ has no zeros. -/
theorem isWeaklyPositiveOnSector_logPotential {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ) (μ : Measure Ω) (n : ℕ) (α β : ℝ)
    (hzero : ∀ z : ℂ, z ∈ sector α β →
      Polynomial.eval z ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) ≠ 0) :
    IsWeaklyPositiveOnSector (logPotential X μ n) α β := by
  rw [isWeaklyPositiveOnSector_iff]; intro z hz
  have hreal_eq : Polynomial.eval (‖z‖ : ℂ) ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) =
      ((Polynomial.eval ‖z‖ (pgfPoly X μ n) : ℝ) : ℂ) := by
    rw [eval_pgfPoly_complex, eval_pgfPoly_real]; simp
  have hle := norm_eval_pgfPoly_le_eval_norm X μ n z
  rw [logPotential_def, logPotential_def, hreal_eq, Complex.norm_real,
    Real.norm_of_nonneg (le_trans (norm_nonneg _) hle)]
  exact Real.log_le_log (norm_pos_iff.mpr (hzero z hz)) hle

/-- The logarithmic potential $u_X$ is harmonic on any open set $U \subseteq \mathbb{C}$ where
the generating polynomial $f_X$ does not vanish. -/
theorem harmonicOnNhd_logPotential {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ) (μ : Measure Ω) (n : ℕ) {U : Set ℂ}
    (hzero : ∀ z ∈ U, Polynomial.eval z ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) ≠ 0) :
    InnerProductSpace.HarmonicOnNhd (logPotential X μ n) U := by
  rw [show logPotential X μ n = fun w : ℂ ↦
    Real.log ‖Polynomial.eval w ((pgfPoly X μ n).map (algebraMap ℝ ℂ))‖ from
    funext (logPotential_def X μ n)]
  exact fun z hz ↦ ((Polynomial.differentiable _).analyticAt z).harmonicAt_log_norm (hzero z hz)

/-- Logarithmic growth of $u_X$ on any sector for every random variable $X$ supported almost
everywhere on $\{0, \ldots, n\}$ under a probability measure $\mu$. -/
theorem hasLogGrowthOnSector_logPotential {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} {n : ℕ}
    (hX : Measurable X) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) (α β : ℝ) :
    HasLogGrowthOnSector (logPotential X μ n) α β := by
  rw [hasLogGrowthOnSector_def]
  have hsum_one := sum_coeff_pgfPoly_eq_one hX hsupp
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun k ↦ 0 < (pgfPoly X μ n).coeff k
  have hS_ne : S.Nonempty := by
    by_contra! hS_empty
    linarith [Finset.sum_eq_zero fun k hk ↦ le_antisymm
      (not_lt.mp (Finset.filter_eq_empty_iff.mp hS_empty hk)) (coeff_pgfPoly_nonneg X μ n k)]
  set k_min := S.min' hS_ne; set k_max := S.max' hS_ne
  have hk_min_mem := Finset.min'_mem S hS_ne; have hk_max_mem := Finset.max'_mem S hS_ne
  have hk_min_pos : 0 < (pgfPoly X μ n).coeff k_min := (Finset.mem_filter.mp hk_min_mem).2
  have hk_max_pos : 0 < (pgfPoly X μ n).coeff k_max := (Finset.mem_filter.mp hk_max_mem).2
  have hS_sum : (∑ k ∈ S, (pgfPoly X μ n).coeff k) = 1 :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkS ↦ le_antisymm
      (not_lt.mp fun hp ↦ hkS (Finset.mem_filter.mpr ⟨hk, hp⟩))
      (coeff_pgfPoly_nonneg X μ n k)).trans hsum_one
  have heval_S : ∀ z : ℂ, Polynomial.eval z ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) =
      ∑ k ∈ S, ((pgfPoly X μ n).coeff k : ℂ) * z ^ k := fun z ↦ by
    rw [eval_pgfPoly_complex, Finset.sum_congr rfl fun k hk ↦ by
      rw [← coeff_pgfPoly_of_le X μ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkS ↦ by
      rw [le_antisymm (not_lt.mp fun hp ↦ hkS (Finset.mem_filter.mpr ⟨hk, hp⟩))
        (coeff_pgfPoly_nonneg X μ n k), Complex.ofReal_zero, zero_mul]).symm
  have hsub_norm : ∀ T ⊆ S, ∀ (z : ℂ) (b : ℕ), (∀ k ∈ T, ‖z‖ ^ k ≤ ‖z‖ ^ b) →
      ‖∑ k ∈ T, ((pgfPoly X μ n).coeff k : ℂ) * z ^ k‖ ≤ ‖z‖ ^ b := fun T hT z b hb ↦
    calc ‖∑ k ∈ T, ((pgfPoly X μ n).coeff k : ℂ) * z ^ k‖
        ≤ ∑ k ∈ T, (pgfPoly X μ n).coeff k * ‖z‖ ^ k := (norm_sum_le _ _).trans_eq
          (Finset.sum_congr rfl fun k _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (coeff_pgfPoly_nonneg X μ n k),
              norm_pow])
      _ ≤ ∑ k ∈ T, (pgfPoly X μ n).coeff k * ‖z‖ ^ b := Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_left (hb k hk) (coeff_pgfPoly_nonneg X μ n k)
      _ ≤ (∑ k ∈ S, (pgfPoly X μ n).coeff k) * ‖z‖ ^ b :=
          (Finset.sum_mul S (fun k ↦ (pgfPoly X μ n).coeff k) (‖z‖ ^ b)).symm ▸
            Finset.sum_le_sum_of_subset_of_nonneg hT
              fun k _ _ ↦ mul_nonneg (coeff_pgfPoly_nonneg X μ n k) (pow_nonneg (norm_nonneg z) _)
      _ = ‖z‖ ^ b := by rw [hS_sum, one_mul]
  have htri_main : ∀ k₀ ∈ S, ∀ z : ℂ, (pgfPoly X μ n).coeff k₀ * ‖z‖ ^ k₀ -
      ‖∑ k ∈ S.erase k₀, ((pgfPoly X μ n).coeff k : ℂ) * z ^ k‖ ≤
        ‖Polynomial.eval z ((pgfPoly X μ n).map (algebraMap ℝ ℂ))‖ := fun k₀ hk₀ z ↦ by
    rw [heval_S, ← Finset.add_sum_erase S _ hk₀]
    simpa [sub_neg_eq_add, Real.norm_of_nonneg (coeff_pgfPoly_nonneg X μ n k₀)] using
      norm_sub_norm_le (((pgfPoly X μ n).coeff k₀ : ℂ) * z ^ k₀)
        (-(∑ k ∈ S.erase k₀, ((pgfPoly X μ n).coeff k : ℂ) * z ^ k))
  constructor
  · by_cases hk_eq : k_min = k_max
    · have hsub : S = {k_max} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hk_max_mem, fun k hk ↦
        le_antisymm (Finset.le_max' S k hk) (hk_eq ▸ Finset.min'_le S k hk)⟩
      have hp_eq : (pgfPoly X μ n).coeff k_max = 1 := by simpa [hsub] using hS_sum
      refine ⟨max (k_max : ℝ) 1, 2, by positivity, by norm_num, fun z _ hzR ↦ ?_⟩
      have hlog_nn := Real.log_nonneg (le_trans (by norm_num) hzR)
      rw [logPotential_def, show Polynomial.eval z ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) =
        z ^ k_max by rw [heval_S, hsub, Finset.sum_singleton, hp_eq, Complex.ofReal_one, one_mul],
        norm_pow, Real.log_pow, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog_nn)]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn
    · have hk_lt_max := lt_of_le_of_ne (Finset.min'_le S k_max hk_max_mem) hk_eq
      set p_max := (pgfPoly X μ n).coeff k_max; set R₀ := max 2 (2 / p_max)
      have hR₀_gt : 1 < R₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      refine ⟨(k_max : ℝ), R₀, Nat.cast_pos.mpr (by omega), hR₀_gt, fun z _ hzR ↦ ?_⟩
      have hz1 : 1 ≤ ‖z‖ := (hR₀_gt.trans_le hzR).le
      have hupper : ‖Polynomial.eval z ((pgfPoly X μ n).map (algebraMap ℝ ℂ))‖ ≤ ‖z‖ ^ k_max :=
        heval_S z ▸ hsub_norm S Subset.rfl z k_max
          fun k hk ↦ pow_le_pow_right₀ hz1 (Finset.le_max' S k hk)
      have hrest_le := hsub_norm (S.erase k_max) (Finset.erase_subset _ _) z (k_max - 1)
        fun k hk ↦ pow_le_pow_right₀ hz1 (by
          have := lt_of_le_of_ne (Finset.le_max' S k (Finset.erase_subset _ _ hk))
            (Finset.ne_of_mem_erase hk); omega)
      have hlow : 1 ≤ ‖Polynomial.eval z ((pgfPoly X μ n).map (algebraMap ℝ ℂ))‖ := by
        have htri := htri_main k_max hk_max_mem z
        have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀' hk_max_pos).mp
          ((le_max_right 2 (2 / p_max)).trans hzR)) (pow_nonneg (norm_nonneg z) (k_max - 1))
        rw [show ‖z‖ ^ k_max = ‖z‖ * ‖z‖ ^ (k_max - 1) by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k_max), pow_succ']] at htri
        linarith [one_le_pow₀ hz1 (n := k_max - 1)]
      rw [logPotential_def, abs_of_nonneg (Real.log_nonneg hlow)]
      exact (Real.log_le_log (zero_lt_one.trans_le hlow) hupper).trans_eq (Real.log_pow _ _)
  · set p_min := (pgfPoly X μ n).coeff k_min; set r₀ := min (1 / 2) (p_min / 2)
    have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (half_pos hk_min_pos)
    have hr₀_lt_one : r₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hp_min_le_one : p_min ≤ 1 := by
      simpa [p_min, hS_sum] using Finset.single_le_sum (fun k _ ↦ coeff_pgfPoly_nonneg X μ n k)
        hk_min_mem
    set C := (k_min : ℝ) + (Real.log (2 / p_min) + 1) / Real.log (r₀⁻¹)
    have hlog_r₀_pos : 0 < Real.log (r₀⁻¹) := Real.log_pos ((one_lt_inv₀ hr₀_pos).mpr hr₀_lt_one)
    have hnum_pos : 0 < Real.log (2 / p_min) + 1 := add_pos_of_nonneg_of_pos
      (Real.log_nonneg ((one_le_div hk_min_pos).mpr (by linarith))) zero_lt_one
    refine ⟨C, r₀, by positivity, hr₀_pos, hr₀_lt_one, fun z hz hzr₀ ↦ ?_⟩
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (mem_sector_iff.mp hz).1
    have hz_le_one : ‖z‖ ≤ 1 := (hzr₀.trans_lt hr₀_lt_one).le
    have hupper : ‖Polynomial.eval z ((pgfPoly X μ n).map (algebraMap ℝ ℂ))‖ ≤ 1 := by
      rw [heval_S]; simpa using hsub_norm S Subset.rfl z 0 fun k _ ↦ pow_le_one₀ (norm_nonneg z)
        hz_le_one
    have htail_min := hsub_norm (S.erase k_min) (Finset.erase_subset _ _) z (k_min + 1)
      fun k hk ↦ pow_le_pow_of_le_one (norm_nonneg z) hz_le_one (lt_of_le_of_ne
        (Finset.min'_le S k (Finset.erase_subset _ _ hk)) (Finset.ne_of_mem_erase hk).symm)
    have hlow_min : (p_min / 2) * ‖z‖ ^ k_min ≤
        ‖Polynomial.eval z ((pgfPoly X μ n).map (algebraMap ℝ ℂ))‖ := by
      have htri := htri_main k_min hk_min_mem z
      have h1 : ‖z‖ ^ (k_min + 1) ≤ (p_min / 2) * ‖z‖ ^ k_min :=
        (pow_succ' ‖z‖ k_min).symm ▸ mul_le_mul_of_nonneg_right (hzr₀.trans (min_le_right _ _))
          (pow_nonneg (norm_nonneg z) k_min)
      linarith
    have hlow_pos : 0 < (p_min / 2) * ‖z‖ ^ k_min := by positivity
    rw [logPotential_def, abs_of_nonpos (Real.log_nonpos (norm_nonneg _) hupper), ← Real.log_inv]
    have h1 : Real.log (2 / p_min) + 1 ≤
        ((Real.log (2 / p_min) + 1) / Real.log (r₀⁻¹)) * Real.log (‖z‖⁻¹) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos ((one_lt_inv₀ hr₀_pos).mpr hr₀_lt_one))]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (inv_pos.mpr hr₀_pos)
        (inv_anti₀ hz_pos hzr₀)) hnum_pos.le
    calc Real.log (‖Polynomial.eval z ((pgfPoly X μ n).map (algebraMap ℝ ℂ))‖⁻¹)
        ≤ Real.log ((2 / p_min) * (‖z‖⁻¹) ^ k_min) := Real.log_le_log
          (inv_pos.mpr (hlow_pos.trans_le hlow_min))
          ((inv_anti₀ hlow_pos hlow_min).trans_eq (by rw [mul_inv, inv_pow]; ring))
      _ = Real.log (2 / p_min) + (k_min : ℝ) * Real.log (‖z‖⁻¹) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ C * Real.log (‖z‖⁻¹) := by simp only [C]; linarith

/-! ### Companion Function $\varphi_\gamma$ -/

/-- Observation 5 (Section 2): harmonicity and non-negativity of
$\varphi_\gamma(z) = u(z) - u(e^{i\gamma} z)$ for any $\delta > 0$ and $\gamma \in (0, \delta)$. -/
theorem obs_basic_vp_facts {δ γ : ℝ} {u : ℂ → ℝ} (hγ0 : 0 < γ) (hγδ : γ < δ) :
    (InnerProductSpace.HarmonicOnNhd u (interior (symmSector δ)) →
      InnerProductSpace.HarmonicOnNhd (phiGamma u γ) (interior (sector (-δ) (δ - γ)))) ∧
    (IsSymmetricOnSector u (-δ) δ →
      IsRotationallyDecreasingOn u δ →
      ∀ z : ℂ, z ∈ sector (-γ / 2) (δ - γ) → 0 ≤ phiGamma u γ z) := by
  constructor
  · intro hu z hz
    have hz_sub : interior (sector (-δ) (δ - γ)) ⊆ interior (symmSector δ) :=
      interior_mono fun w hw ↦ by
        obtain ⟨hw_ne, hlo, hhi⟩ := mem_sector_iff.mp hw
        exact mem_symmSector_iff.mpr ⟨hw_ne, abs_le.mpr ⟨hlo, by linarith⟩⟩
    set rot := Complex.exp (Complex.I * (γ : ℂ)); have hrot_ne : rot ≠ 0 := Complex.exp_ne_zero _
    have hrot_map : rot * z ∈ interior (symmSector δ) := by
      refine interior_maximal (fun x hx ↦ ?_)
        ((Homeomorph.mulLeft₀ rot hrot_ne).isOpenMap _ isOpen_interior) ⟨z, hz, rfl⟩
      rcases hx with ⟨w, hw, rfl⟩
      obtain ⟨hw_ne, hlo, hhi⟩ := mem_sector_iff.mp (interior_subset hw)
      by_cases hδpi : δ < Real.pi
      · have harg_exp : Complex.arg (Complex.exp ((γ : ℂ) * Complex.I)) = γ := by
          rw [Complex.arg_exp_mul_I]
          exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [Real.pi_pos], by linarith⟩
        have harg_rot : Complex.arg (rot * w) = Complex.arg w + γ := by
          rw [show rot * w = w * Complex.exp ((γ : ℂ) * Complex.I) by
              simp only [rot]; rw [mul_comm, mul_comm Complex.I (γ : ℂ)],
            Complex.arg_mul hw_ne (Complex.exp_ne_zero _) (by
              rw [harg_exp]; exact ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩),
            harg_exp]
        exact mem_symmSector_iff.mpr ⟨mul_ne_zero hrot_ne hw_ne,
          harg_rot ▸ abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · exact mem_symmSector_iff.mpr
          ⟨mul_ne_zero hrot_ne hw_ne, (Complex.abs_arg_le_pi _).trans (not_lt.mp hδpi)⟩
    obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (rot * z) hrot_map
    obtain ⟨F, hF_ana, hF_re⟩ :=
      InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq fun w hw ↦ hu w (hr_sub hw)
    rw [show phiGamma u γ = fun w : ℂ ↦ u w - u (rot * w) from funext (phiGamma_def u γ)]
    exact (hu z (hz_sub hz)).sub ((InnerProductSpace.harmonicAt_congr_nhds
      (Filter.Eventually.mono ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds (rot * z) hr0)) fun w hw ↦ (hF_re hw).symm)).mpr
      ((hF_ana (rot * z) (Metric.mem_ball_self hr0)).comp
        (analyticAt_const.mul analyticAt_id)).harmonicAt_re)
  · intro hsym hdec z hz
    obtain ⟨hz_ne, harg_lo, harg_hi⟩ := mem_sector_iff.mp hz
    set ρ := ‖z‖; set θ := Complex.arg z; have hρ0 : 0 < ρ := norm_pos_iff.mpr hz_ne
    have hz_polar : z = (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
      simpa [ρ, θ, mul_comm] using (Complex.norm_mul_exp_arg_mul_I z).symm
    rw [phiGamma_def, sub_nonneg, hz_polar, show Complex.exp (Complex.I * (γ : ℂ)) *
        ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        (ρ : ℂ) * Complex.exp (Complex.I * ((θ + γ : ℝ) : ℂ)) by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add]; ring]
    by_cases hθ0 : 0 ≤ θ
    · exact isRotationallyDecreasingOn_iff.mp hdec ρ hρ0 ⟨hθ0, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)
    · push Not at hθ0
      have hconj : starRingEnd ℂ ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          (ρ : ℂ) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) := by
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
          Complex.conj_ofReal, Complex.ofReal_neg, neg_mul, mul_neg]
      have hneg_pi : -Real.pi < θ := Complex.neg_pi_lt_arg z
      have harg_neg : Complex.arg ((ρ : ℂ) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) = -θ := by
        rw [Complex.arg_real_mul _ hρ0, mul_comm, Complex.arg_exp_mul_I]
        exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [Real.pi_pos], by linarith⟩
      rw [show u ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          u ((ρ : ℂ) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) from by
        rw [← hconj]
        refine isSymmetricOnSector_iff.mp hsym _ (hz_polar ▸
          mem_sector_iff.mpr ⟨hz_ne, by linarith, by linarith⟩) ?_
        rw [hconj, mem_sector_iff, harg_neg]
        exact ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne') (Complex.exp_ne_zero _),
          by linarith, by linarith⟩]
      exact isRotationallyDecreasingOn_iff.mp hdec ρ hρ0 ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)

/-! ### Normalized Cumulant Bridge to Classical Cumulants and Variance -/

private lemma ae_exp_mul_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} {n : ℕ}
    (hX : Measurable X) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) (t : ℝ) :
    Integrable (fun ω : Ω ↦ Real.exp (t * (X ω : ℝ))) μ := by
  refine (integrable_const (Real.exp (|t| * (n : ℝ)))).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
      ((Measurable.of_discrete (α := ℕ)).comp hX)).aestronglyMeasurable) ?_
  filter_upwards [hsupp] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self t)
    (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hω) (abs_nonneg _)))

private lemma zero_mem_interior_integrableExpSet_of_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℕ} {n : ℕ}
    (hX : Measurable X) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) :
    (0 : ℝ) ∈ interior (integrableExpSet (fun ω : Ω ↦ (X ω : ℝ)) μ) := by
  rw [show integrableExpSet (fun ω : Ω ↦ (X ω : ℝ)) μ = Set.univ from
    Set.eq_univ_iff_forall.mpr fun t ↦ ae_exp_mul_integrable hX hsupp t, interior_univ]
  trivial

private lemma logPotential_real_exp_eq_cgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} {n : ℕ}
    (hX : Measurable X) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) (t : ℝ) :
    logPotential X μ n (Real.exp t : ℂ) = ProbabilityTheory.cgf (fun ω : Ω ↦ (X ω : ℝ)) μ t := by
  have heval_pos : 0 < Polynomial.eval (Real.exp t) (pgfPoly X μ n) := by
    rw [eval_pgfPoly_real_eq_pgf hX hsupp, TauCeti.Probability.pgf_exp]
    exact ProbabilityTheory.mgf_pos (ae_exp_mul_integrable hX hsupp t)
  rw [logPotential_def, show Polynomial.eval (Real.exp t : ℂ) ((pgfPoly X μ n).map
      (algebraMap ℝ ℂ)) = ((Polynomial.eval (Real.exp t) (pgfPoly X μ n) : ℝ) : ℂ) from by
      simpa using Polynomial.eval_map_apply (algebraMap ℝ ℂ) (Real.exp t),
    Complex.norm_real, Real.norm_of_nonneg heval_pos.le,
    eval_pgfPoly_real_eq_pgf hX hsupp, TauCeti.Probability.pgf_exp, ProbabilityTheory.cgf]

/-- For a bounded random variable $X \in \{0, \ldots, n\}$, the $j$-th normalized cumulant of
$u_X$ equals $\kappa_j(X; \mu) / j!$. -/
theorem normalizedCumulant_logPotential_eq_cumulant_div_factorial {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℕ} {n : ℕ}
    (hX : Measurable X) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) (j : ℕ) :
    normalizedCumulant (logPotential X μ n) j =
      ProbabilityTheory.cumulant (fun ω : Ω ↦ (X ω : ℝ)) j μ / (j.factorial : ℝ) := by
  rw [normalizedCumulant_def, ProbabilityTheory.cumulant_def,
    show (fun t : ℝ ↦ logPotential X μ n (Real.exp t : ℂ)) =
      ProbabilityTheory.cgf (fun ω : Ω ↦ (X ω : ℝ)) μ from
      funext (logPotential_real_exp_eq_cgf hX hsupp)]

/-- The first normalized cumulant $a_1(u_X)$ equals $\mathbb{E}[X]$ for bounded $X$. -/
theorem normalizedCumulant_logPotential_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} {n : ℕ}
    (hX : Measurable X) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) :
    normalizedCumulant (logPotential X μ n) 1 = ∫ ω : Ω, (X ω : ℝ) ∂μ := by
  rw [normalizedCumulant_logPotential_eq_cumulant_div_factorial hX hsupp 1,
    ProbabilityTheory.cumulant_one_eq_integral
      (zero_mem_interior_integrableExpSet_of_le hX hsupp)]
  simp

/-- The second normalized cumulant $a_2(u_X)$ equals $\mathrm{Var}(X) / 2$ for bounded $X$. -/
theorem normalizedCumulant_logPotential_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} {n : ℕ}
    (hX : Measurable X) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) :
    normalizedCumulant (logPotential X μ n) 2 =
      ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ / 2 := by
  rw [normalizedCumulant_logPotential_eq_cumulant_div_factorial hX hsupp 2,
    ProbabilityTheory.cumulant_two_eq_variance
      (zero_mem_interior_integrableExpSet_of_le hX hsupp), Nat.factorial_two, Nat.cast_ofNat]

/-- Fair-Bernoulli counterexample to the literal Equation (5) display
(`michelen2022.tex:410`, repeated at `:460`), which prints $\mathrm{Var}(X) = a_2 / 2$: for a
fair coin $X \in \{0, 1\}$, $\mathrm{Var}(X) = 1/4$ whereas $a_2(u_X) = \mathrm{Var}(X)/2 = 1/8$,
so $\mathrm{Var}(X) \neq a_2(u_X)/2$. -/
theorem eq_var_is_2nd_cumulant_counterexample :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (X : Bool → ℕ),
      Measurable X ∧ (∀ᵐ ω ∂μ, X ω ≤ 1) ∧
      0 < μ.real {ω | X ω = 0} ∧ 0 < μ.real {ω | X ω = 1} ∧
      ProbabilityTheory.variance (fun ω : Bool ↦ (X ω : ℝ)) μ = 1 / 4 ∧
      normalizedCumulant (logPotential X μ 1) 2 = 1 / 8 ∧
      ProbabilityTheory.variance (fun ω : Bool ↦ (X ω : ℝ)) μ ≠
        normalizedCumulant (logPotential X μ 1) 2 / 2 := by
  let μ : Measure Bool :=
    (2 : ENNReal)⁻¹ • Measure.dirac false + (2 : ENNReal)⁻¹ • Measure.dirac true
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  let X : Bool → ℕ := Bool.toNat
  have hX : Measurable X := Measurable.of_discrete
  have hsupp : ∀ᵐ ω ∂μ, X ω ≤ 1 := Filter.Eventually.of_forall fun b ↦ by cases b <;> decide
  have hp0 : μ.real {ω | X ω = 0} = 1 / 2 := by
    rw [show {ω : Bool | X ω = 0} = {false} by ext b; cases b <;> simp [X]]
    simp [μ, Measure.real_def]
  have hp1 : μ.real {ω | X ω = 1} = 1 / 2 := by
    rw [show {ω : Bool | X ω = 1} = {true} by ext b; cases b <;> simp [X]]
    simp [μ, Measure.real_def]
  have hmean : ∫ ω : Bool, (X ω : ℝ) ∂μ = 1 / 2 := by
    rw [← sum_over_fibers_eq_integral hX hsupp _ (fun k : ℕ ↦ (k : ℝ)) (fun _ _ ↦ rfl)]
    simp [Finset.sum_range_succ, hp0, hp1]
  have hsq : ∫ ω : Bool, (X ω : ℝ) ^ 2 ∂μ = 1 / 2 := by
    rw [← sum_over_fibers_eq_integral hX hsupp _ (fun k : ℕ ↦ (k : ℝ) ^ 2) (fun _ _ ↦ rfl)]
    simp [Finset.sum_range_succ, hp0, hp1]
  have hmem : MemLp (fun ω : Bool ↦ (X ω : ℝ)) 2 μ :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun b ↦ by cases b <;> simp [X])
  have hvar : ProbabilityTheory.variance (fun ω : Bool ↦ (X ω : ℝ)) μ = 1 / 4 := by
    rw [ProbabilityTheory.variance_eq_sub hmem]
    simp only [Pi.pow_apply, hsq, hmean]; norm_num
  have ha2 : normalizedCumulant (logPotential X μ 1) 2 = 1 / 8 := by
    rw [normalizedCumulant_logPotential_two hX hsupp, hvar]; norm_num
  refine ⟨μ, hprob, X, hX, hsupp, by linarith, by linarith, hvar, ha2, ?_⟩
  rw [hvar, ha2]; norm_num

/-! ### Exponential Cumulant Decay via Rogosinski's Inequality -/

private lemma abs_sin_nat_mul_le (m : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    |Real.sin ((m : ℝ) * θ)| ≤ (m : ℝ) * Real.sin θ := by
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
      calc |Real.sin ((m : ℝ) * θ) * Real.cos θ + Real.cos ((m : ℝ) * θ) * Real.sin θ|
          ≤ |Real.sin ((m : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((m : ℝ) * θ)| * Real.sin θ :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hsin_nn])
        _ ≤ ((m : ℝ) * Real.sin θ) * 1 + 1 * Real.sin θ := add_le_add (mul_le_mul ih
            (Real.abs_cos_le_one θ) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hsin_nn))
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hsin_nn)
        _ = ((m : ℝ) + 1) * Real.sin θ := by ring

private lemma integral_sin_mul_sin_zero_pi (j m : ℕ) (hm : 1 ≤ m) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin ((j : ℝ) * θ) * Real.sin ((m : ℝ) * θ) =
      if j = m then Real.pi / 2 else 0 := by
  have hhalf : (fun θ : ℝ ↦ Real.sin ((j : ℝ) * θ) * Real.sin ((m : ℝ) * θ)) = fun θ ↦
      (1 / 2) * Real.cos (((j : ℝ) - (m : ℝ)) * θ) -
        (1 / 2) * Real.cos (((j : ℝ) + (m : ℝ)) * θ) := by
    ext θ; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  rw [hhalf, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hint_cos : ∀ c : ℤ,
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((c : ℝ) * θ) = if c = 0 then Real.pi else 0 := fun c ↦ by
    by_cases hc : c = 0
    · subst hc; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hc h)]
      have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt
          (fun x : ℝ ↦ Real.sin ((c : ℝ) * x) / (c : ℝ)) (Real.cos ((c : ℝ) * θ)) θ :=
        fun θ _ ↦ by
          have h2 := ((Real.hasDerivAt_sin ((c : ℝ) * θ)).comp θ
            (by simpa using (hasDerivAt_id θ).const_mul (c : ℝ))).div_const (c : ℝ)
          rwa [mul_div_cancel_right₀ _ (Int.cast_ne_zero.mpr hc)] at h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      simp [show Real.sin ((c : ℝ) * Real.pi) = 0 by simpa [mul_comm] using Real.sin_int_mul_pi c]
  rw [show (fun θ : ℝ ↦ Real.cos (((j : ℝ) - (m : ℝ)) * θ)) =
      fun θ ↦ Real.cos ((((j : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ) by ext θ; push_cast; rfl,
    show (fun θ : ℝ ↦ Real.cos (((j : ℝ) + (m : ℝ)) * θ)) =
      fun θ ↦ Real.cos ((((j : ℤ) + (m : ℤ) : ℤ) : ℝ) * θ) by ext θ; push_cast; rfl,
    hint_cos ((j : ℤ) - (m : ℤ)), hint_cos ((j : ℤ) + (m : ℤ))]
  simp only [show (j : ℤ) + (m : ℤ) ≠ 0 by omega, ↓reduceIte,
    show ((j : ℤ) - (m : ℤ) = 0) ↔ j = m by omega]
  split_ifs <;> ring

private lemma summable_succ_mul_pow_of_summable {a : ℕ → ℝ} {r r' : ℝ}
    (hr0 : 0 ≤ r) (hrr' : r < r') (hsumm' : Summable (fun k : ℕ ↦ |a (k + 1)| * r' ^ (k + 1))) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * |a (k + 1)| * r ^ k) := by
  have hr'0 : 0 < r' := hr0.trans_lt hrr'
  set q := r / r'; have hq0 : 0 ≤ q := div_nonneg hr0 hr'0.le
  have hq1 : q < 1 := (div_lt_one hr'0).mpr hrr'
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - q))
  have hle_N : ∀ k : ℕ, N ≤ k → ((k + 1 : ℕ) : ℝ) * q ^ k ≤ ((N + 1 : ℕ) : ℝ) * q ^ N :=
    fun k hk ↦ by
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
          refine le_trans ?_ ih
          have h1 : ((k + 2 : ℕ) : ℝ) * q ≤ ((k + 1 : ℕ) : ℝ) := by
            push_cast
            nlinarith [(div_lt_iff₀ (sub_pos.mpr hq1)).mp
              (lt_of_lt_of_le hN (Nat.cast_le.mpr hk))]
          calc ((k + 1 + 1 : ℕ) : ℝ) * q ^ (k + 1) = (((k + 2 : ℕ) : ℝ) * q) * q ^ k := by
                rw [pow_succ']; push_cast; ring
            _ ≤ ((k + 1 : ℕ) : ℝ) * q ^ k := mul_le_mul_of_nonneg_right h1 (pow_nonneg hq0 _)
  set C₀ := max ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    fun k ↦ ((k + 1 : ℕ) : ℝ) * q ^ k) (((N + 1 : ℕ) : ℝ) * q ^ N)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hsumm'.mul_left (C₀ / r'))
  have hC₀ : ((k + 1 : ℕ) : ℝ) * q ^ k ≤ C₀ := by
    by_cases hkN : k < N + 1
    · exact (Finset.le_sup' (fun j ↦ ((j + 1 : ℕ) : ℝ) * q ^ j)
        (Finset.mem_range.mpr hkN)).trans (le_max_left _ _)
    · exact (hle_N k (by omega)).trans (le_max_right _ _)
  rw [show ((k + 1 : ℕ) : ℝ) * |a (k + 1)| * r ^ k =
    (((k + 1 : ℕ) : ℝ) * q ^ k) * (|a (k + 1)| * r' ^ (k + 1)) / r' by
      simp only [q, div_pow, pow_succ']; field_simp [hr'0.ne'], div_le_iff₀ hr'0]
  calc (((k + 1 : ℕ) : ℝ) * q ^ k) * (|a (k + 1)| * r' ^ (k + 1))
      ≤ C₀ * (|a (k + 1)| * r' ^ (k + 1)) := mul_le_mul_of_nonneg_right hC₀ (by positivity)
    _ = C₀ / r' * (|a (k + 1)| * r' ^ (k + 1)) * r' := by field_simp [hr'0.ne']

private lemma harmonic_cumulant_series_of_ball {u : ℂ → ℝ} {r R : ℝ}
    (hr0 : 0 < r) (hrR : r * Real.exp r ≤ R)
    (hharm : InnerProductSpace.HarmonicOnNhd u (Metric.ball (1 : ℂ) R))
    (hsym : IsSymmetricOnSet u (Metric.ball (1 : ℂ) R)) :
    (∀ w ∈ Metric.ball (0 : ℂ) r, Complex.exp w ∈ Metric.ball (1 : ℂ) R) ∧
    (∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball 0 r) ∧ G 0 = 0 ∧
      (∀ w : ℂ, G (starRingEnd ℂ w) = starRingEnd ℂ (G w)) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) r, (G w).re = u (Complex.exp w) - u 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) r,
        HasSum (fun j : ℕ ↦ ((normalizedCumulant u (j + 1) : ℝ) : ℂ) * w ^ (j + 1)) (G w)) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) r, HasSum
        (fun j : ℕ ↦ normalizedCumulant u (j + 1) * (w ^ (j + 1)).re) (u (Complex.exp w) - u 1)) ∧
      (∀ ρ : ℝ, 0 ≤ ρ → ρ < r →
        Summable (fun j : ℕ ↦ |normalizedCumulant u (j + 1)| * ρ ^ (j + 1)))) := by
  have hexp_ball : ∀ w ∈ Metric.ball (0 : ℂ) r, Complex.exp w ∈ Metric.ball (1 : ℂ) R :=
    fun w hw ↦ by
      have hw_lt : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
      rw [Metric.mem_ball, dist_eq_norm]
      exact (by simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp w 1 :
        ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖).trans_lt
        ((mul_lt_mul hw_lt (Real.exp_le_exp.mpr hw_lt.le) (Real.exp_pos _) hr0.le).trans_le hrR)
  have hharm_exp : InnerProductSpace.HarmonicOnNhd
      (fun w : ℂ ↦ u (Complex.exp w)) (Metric.ball 0 r) := by
    obtain ⟨F, hF_ana, hF_re⟩ :=
      InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hharm
    refine fun w hw ↦ (InnerProductSpace.harmonicAt_congr_nhds
      (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hw) fun ζ hζ ↦
        (hF_re (hexp_ball ζ hζ)).symm)).mpr
      ((hF_ana _ (hexp_ball w hw)).comp (Complex.differentiable_exp.analyticAt w)).harmonicAt_re
  have hsym_exp : ∀ w ∈ Metric.ball (0 : ℂ) r,
      u (Complex.exp (starRingEnd ℂ w)) = u (Complex.exp w) := fun w hw ↦ by
    have hw' : starRingEnd ℂ w ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hw
    rw [Complex.exp_conj]
    exact (isSymmetricOnSet_iff.mp hsym (Complex.exp w) (hexp_ball w hw)
      (by rw [← Complex.exp_conj]; exact hexp_ball _ hw')).symm
  obtain ⟨G, hG_ana, hG_zero, hG_conj, hG_re, _, hG_hasSum, hre_hasSum, habs_summ⟩ :=
    exists_analytic_cumulant_series hr0 hharm_exp hsym_exp
  exact ⟨hexp_ball, G, hG_ana, hG_zero, hG_conj, hG_re, hG_hasSum, hre_hasSum, habs_summ⟩

private lemma rogosinski_coeff_bound {ε : ℝ} {u : ℂ → ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hdec : IsRotationallyDecreasingOnSet u (Metric.ball (1 : ℂ) (16 * ε)))
    (hsym : IsSymmetricOnSet u (Metric.ball (1 : ℂ) (16 * ε)))
    (hharm : InnerProductSpace.HarmonicOnNhd u (Metric.ball (1 : ℂ) (16 * ε))) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball 0 (3 * ε)) ∧ G 0 = 0 ∧
      (∀ w : ℂ, G (starRingEnd ℂ w) = starRingEnd ℂ (G w)) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) (3 * ε), (G w).re = u (Complex.exp w) - u 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) (3 * ε),
        HasSum (fun j : ℕ ↦ ((normalizedCumulant u (j + 1) : ℝ) : ℂ) * w ^ (j + 1)) (G w)) ∧
      (∀ r : ℝ, 0 ≤ r → r < 3 * ε →
        Summable (fun j : ℕ ↦ |normalizedCumulant u (j + 1)| * r ^ (j + 1))) ∧
      0 ≤ normalizedCumulant u 2 ∧ ∀ j : ℕ, 2 ≤ j →
        |normalizedCumulant u j| ≤ 2 * (3 * ε) ^ (-(j - 2 : ℤ)) * normalizedCumulant u 2 := by
  set a := normalizedCumulant u
  have hexp_3ε : (3 * ε) * Real.exp (3 * ε) ≤ 16 * ε := by
    have h1 := Real.exp_le_exp.mpr (by linarith : 3 * ε ≤ 3 / 2)
    have hsq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    have hlt : Real.exp (3 / 2 : ℝ) < 16 / 3 := by
      by_contra! hge
      have hle := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16 / 3) hge 2
      linarith [(pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le
        (by norm_num)).trans (by norm_num : (3 : ℝ) ^ 3 < (16 / 3 : ℝ) ^ 2)]
    nlinarith
  obtain ⟨hexp_ball_8, G, hG_ana, hG_zero, hG_conj, hG_re, hG_hasSum, _, habs_summ⟩ :=
    harmonic_cumulant_series_of_ball (by positivity : 0 < 3 * ε) hexp_3ε hharm hsym
  have hderiv_im_nn : ∀ {r θ : ℝ}, 0 < r → r < 3 * ε → 0 ≤ θ → θ ≤ Real.pi →
      0 ≤ (deriv G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im :=
    fun {r θ} hr0 hr3 hθ0 hθpi ↦ by
    set w := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hw_norm_lt : ‖w‖ < 3 * ε := by
      simpa [w, abs_of_pos hr0, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I] using hr3
    have hw_ball : w ∈ Metric.ball (0 : ℂ) (3 * ε) := by
      simpa [Metric.mem_ball, dist_zero_right] using hw_norm_lt
    have hw_im_nn : 0 ≤ w.im := by
      have him : w.im = r * Real.sin θ := by
        simp [w, mul_comm Complex.I, Complex.exp_ofReal_mul_I, Complex.cos_ofReal_re,
          Complex.sin_ofReal_re, Complex.sin_ofReal_im]
      exact him ▸ mul_nonneg hr0.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi)
    rcases hw_im_nn.eq_or_lt with him0 | him_pos
    · have him_eq : (w.re : ℂ) + (w.im : ℂ) * Complex.I = (w.re : ℂ) := by
        rw [← him0, Complex.ofReal_zero, zero_mul, add_zero]
      have hre_ball : (w.re : ℂ) ∈ Metric.ball (0 : ℂ) (3 * ε) := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real]
        exact (Complex.abs_re_le_norm w).trans_lt hw_norm_lt
      have h_im_d := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt w.re
        ((hG_ana _ hre_ball).differentiableAt.hasDerivAt.comp_ofReal)).deriv
      have him_fn : (Complex.imCLM ∘ fun y : ℝ ↦ G (y : ℂ)) = fun _ ↦ 0 := funext fun y ↦
        Complex.conj_eq_iff_im.mp (by simpa [Complex.conj_ofReal] using (hG_conj (y : ℂ)).symm)
      change deriv (Complex.imCLM ∘ fun y : ℝ ↦ G (y : ℂ)) w.re =
        (deriv G (w.re : ℂ)).im at h_im_d
      rw [him_fn, deriv_const] at h_im_d; rw [Complex.re_add_im w] at him_eq
      rw [him_eq, ← h_im_d]
    · have hd_G : HasDerivAt G (deriv G w) ((w.re : ℂ) + (w.im : ℂ) * Complex.I) := by
        rw [Complex.re_add_im w]; exact (hG_ana w hw_ball).differentiableAt.hasDerivAt
      have hd_in : HasDerivAt (fun y : ℝ ↦ (w.re : ℂ) + (y : ℂ) * Complex.I) Complex.I w.im := by
        simpa using (hasDerivAt_const w.im (w.re : ℂ)).fun_add
          ((Complex.ofRealCLM.hasDerivAt).mul_const Complex.I)
      have hd_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt w.im (hd_G.comp w.im hd_in)
      change HasDerivAt (fun y : ℝ ↦ (G ((w.re : ℂ) + (y : ℂ) * Complex.I)).re)
        (Complex.reCLM (deriv G w * Complex.I)) w.im at hd_re
      have hG_re_hd : HasDerivAt (fun y : ℝ ↦ (G ((w.re : ℂ) + (y : ℂ) * Complex.I)).re)
          (-(deriv G w).im) w.im := by simpa [Complex.mul_I_re] using hd_re
      have hanti : AntitoneOn (fun y : ℝ ↦ (G ((w.re : ℂ) + (y : ℂ) * Complex.I)).re)
          (Set.Icc 0 w.im) := fun y₁ hy₁ y₂ hy₂ hy12 ↦ by
        have hmem_ball : ∀ y ∈ Set.Icc 0 w.im, (w.re : ℂ) + (y : ℂ) * Complex.I ∈
            Metric.ball (0 : ℂ) (3 * ε) := fun y hy ↦ by
          rw [Metric.mem_ball, dist_zero_right]
          have hsq : ‖(w.re : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 ≤ ‖w‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
              Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
              Complex.add_im, Complex.mul_im, zero_add]
            nlinarith [hy.1, hy.2]
          exact lt_of_pow_lt_pow_left₀ 2 (by positivity : (0 : ℝ) ≤ 3 * ε)
            (hsq.trans_lt (pow_lt_pow_left₀ hw_norm_lt (norm_nonneg _) two_ne_zero))
        have hre_eq : ∀ y ∈ Set.Icc 0 w.im, (G ((w.re : ℂ) + (y : ℂ) * Complex.I)).re =
            u ((Real.exp w.re : ℂ) * Complex.exp (Complex.I * (y : ℂ))) - u 1 := fun y hy ↦ by
          rw [hG_re _ (hmem_ball y hy), Complex.ofReal_exp, ← Complex.exp_add,
            show (w.re : ℂ) + Complex.I * (y : ℂ) = (w.re : ℂ) + (y : ℂ) * Complex.I by ring]
        dsimp only; rw [hre_eq y₁ hy₁, hre_eq y₂ hy₂, sub_le_sub_iff_right]
        have hy_pi : ∀ y ∈ Set.Icc 0 w.im, y ∈ Set.Icc 0 Real.pi ∧
            (Real.exp w.re : ℂ) * Complex.exp (Complex.I * (y : ℂ)) ∈
              Metric.ball (1 : ℂ) (16 * ε) := fun y hy ↦ by
          have hw_im_lt : w.im < Real.pi := by
            linarith [Real.pi_gt_three, (le_abs_self w.im).trans (Complex.abs_im_le_norm w)]
          refine ⟨⟨hy.1, hy.2.trans hw_im_lt.le⟩, ?_⟩
          rw [Complex.ofReal_exp, ← Complex.exp_add,
            show (w.re : ℂ) + Complex.I * (y : ℂ) = (w.re : ℂ) + (y : ℂ) * Complex.I by ring]
          exact hexp_ball_8 _ (hmem_ball y hy)
        exact isRotationallyDecreasingOnSet_iff.mp hdec (Real.exp w.re) (Real.exp_pos _)
          (hy_pi y₁ hy₁) (hy_pi y₂ hy₂) hy12
      have hlim : Filter.Tendsto (fun y : ℝ ↦ ((G ((w.re : ℂ) + (y : ℂ) * Complex.I)).re -
          (G ((w.re : ℂ) + (w.im : ℂ) * Complex.I)).re) / (y - w.im))
          (𝓝[<] w.im) (𝓝 (-(deriv G w).im)) :=
        ((hasDerivAt_iff_tendsto_slope.mp hG_re_hd).mono_left
          (nhdsLT_le_nhdsNE (a := w.im))).congr'
          (Filter.Eventually.of_forall fun y ↦ by simp [slope_def_field])
      linarith [le_of_tendsto hlim (Filter.Eventually.mono (Ioo_mem_nhdsLT him_pos) fun y hy ↦
        div_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hanti ⟨hy.1.le, hy.2.le⟩ ⟨him_pos.le, le_rfl⟩ hy.2.le))
          (sub_nonpos.mpr hy.2.le))]
  have hderiv_series : ∀ {r : ℝ}, 0 < r → r < 3 * ε → ∀ θ : ℝ,
      HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * a (k + 1) * r ^ k * Real.sin ((k : ℝ) * θ))
        (deriv G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im := fun {r} hr0 hr3 θ ↦ by
    set r' := (r + 3 * ε) / 2; set r_mid := (r + r') / 2
    have hr_lt : r < r_mid ∧ r_mid < r' ∧ r' < 3 * ε := by
      simp only [r_mid, r']; exact ⟨by linarith, by linarith, by linarith⟩
    have hs_summ := summable_succ_mul_pow_of_summable hr0.le (by linarith)
      (habs_summ r' (by linarith) hr_lt.2.2)
    have hs_mid := summable_succ_mul_pow_of_summable (by linarith) hr_lt.2.1
      (habs_summ r' (by linarith) hr_lt.2.2)
    set g : ℕ → ℂ → ℂ := fun k w ↦ ((a (k + 1) : ℝ) : ℂ) * w ^ (k + 1)
    set g' : ℕ → ℂ → ℂ := fun k w ↦ ((k + 1 : ℕ) : ℂ) * ((a (k + 1) : ℝ) : ℂ) * w ^ k
    have hderiv_ball : ∀ z ∈ Metric.ball (0 : ℂ) r_mid,
        HasDerivAt (fun w : ℂ ↦ ∑' k : ℕ, g k w) (∑' k : ℕ, g' k z) z := fun z hz ↦
      hasDerivAt_tsum_of_isPreconnected hs_mid Metric.isOpen_ball
        (convex_ball 0 r_mid).isPreconnected
        (fun k y _ ↦ ((hasDerivAt_pow (k + 1) y).const_mul ((a (k + 1) : ℝ) : ℂ)).congr_deriv
          (by simp only [g', Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]; ring))
        (fun k y hy ↦ by
          have hy_lt : ‖y‖ < r_mid := by simpa [Metric.mem_ball, dist_zero_right] using hy
          simp only [g', norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
            norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy_lt.le k)
            (by positivity))
        (Metric.mem_ball_self (by positivity : 0 < r_mid))
        (hG_hasSum 0 (Metric.mem_ball_self (by positivity))).summable hz
    set w := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hw_ball : w ∈ Metric.ball (0 : ℂ) r_mid := by
      simpa [Metric.mem_ball, dist_zero_right, w, abs_of_pos hr0, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I] using hr_lt.1
    have hG_deriv : HasDerivAt G (∑' k : ℕ, g' k w) w :=
      (hderiv_ball w hw_ball).congr_of_eventuallyEq (Filter.Eventually.mono
        (Metric.isOpen_ball.mem_nhds hw_ball) fun z hz ↦ (hG_hasSum z
          (Metric.ball_subset_ball (hr_lt.2.1.le.trans hr_lt.2.2.le) hz)).tsum_eq.symm)
    have hsumm_g' : Summable (fun k : ℕ ↦ g' k w) := Summable.of_norm_bounded hs_summ fun k ↦ by
      simp only [g', w, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        norm_pow, abs_of_pos hr0, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; rfl
    have hsum_im := Complex.imCLM.hasSum hsumm_g'.hasSum
    rw [Complex.imCLM_apply, ← hG_deriv.deriv] at hsum_im
    refine hsum_im.congr_fun fun k ↦ ?_
    simp only [g', w, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    rw [show (k : ℂ) * (Complex.I * (θ : ℂ)) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I]
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.natCast_im,
      Complex.natCast_re, mul_zero, zero_mul, add_zero, sub_zero, mul_one]; ring
  have hrog : ∀ {r : ℝ}, 0 < r → r < 3 * ε → ∀ m : ℕ, 1 ≤ m →
      0 ≤ a 2 ∧ ((m + 1 : ℕ) : ℝ) * |a (m + 1)| * r ^ m ≤ ((m : ℝ) * 2) * a 2 * r :=
    fun {r} hr0 hr3 m hm1 ↦ by
      set r' := (r + 3 * ε) / 2
      have hs_summ := summable_succ_mul_pow_of_summable hr0.le (by simp only [r']; linarith)
        (habs_summ r' (by simp only [r']; linarith) (by simp only [r']; linarith))
      have hcoeff_int : ∀ n : ℕ, 1 ≤ n → ∫ θ in (0 : ℝ)..Real.pi, (deriv G ((r : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ)))).im * Real.sin ((n : ℝ) * θ) =
          ((n + 1 : ℕ) : ℝ) * a (n + 1) * r ^ n * (Real.pi / 2) := fun n hn1 ↦ by
        set H_k : ℕ → C(ℝ, ℝ) := fun k ↦ ⟨fun θ : ℝ ↦
          ((k + 1 : ℕ) : ℝ) * a (k + 1) * r ^ k * Real.sin ((k : ℝ) * θ) * Real.sin ((n : ℝ) * θ),
          by fun_prop⟩
        let K : TopologicalSpace.Compacts ℝ := ⟨Set.uIcc 0 Real.pi, isCompact_uIcc⟩
        have hsumm_H : Summable (fun k : ℕ ↦ ‖(H_k k).restrict K‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦
            (ContinuousMap.norm_le _ (by positivity)).mpr fun θ ↦ by
              simp only [ContinuousMap.restrict_apply, H_k, ContinuousMap.coe_mk,
                Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0.le k),
                abs_of_nonneg (Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ _)]
              calc ((k + 1 : ℕ) : ℝ) * |a (k + 1)| * r ^ k * |Real.sin ((k : ℝ) * (θ : ℝ))| *
                    |Real.sin ((n : ℝ) * (θ : ℝ))|
                  ≤ ((k + 1 : ℕ) : ℝ) * |a (k + 1)| * r ^ k * 1 * 1 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity))
                      (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
                _ = ((k + 1 : ℕ) : ℝ) * |a (k + 1)| * r ^ k := by ring) hs_summ
        rw [← intervalIntegral.integral_congr fun θ _ ↦
            show ∑' k : ℕ, H_k k θ = _ from ((hderiv_series hr0 hr3 θ).mul_right _).tsum_eq,
          ← (intervalIntegral.hasSum_intervalIntegral_of_summable_norm hsumm_H).tsum_eq]
        have hterm : ∀ k : ℕ, (∫ θ in (0 : ℝ)..Real.pi, H_k k θ) =
            if k = n then ((n + 1 : ℕ) : ℝ) * a (n + 1) * r ^ n * (Real.pi / 2) else 0 :=
          fun k ↦ by
            simp only [H_k, ContinuousMap.coe_mk,
              show (fun θ : ℝ ↦ ((k + 1 : ℕ) : ℝ) * a (k + 1) * r ^ k *
                Real.sin ((k : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) = fun θ ↦
                (((k + 1 : ℕ) : ℝ) * a (k + 1) * r ^ k) *
                  (Real.sin ((k : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) by ext θ; ring,
              intervalIntegral.integral_const_mul, integral_sin_mul_sin_zero_pi k n hn1]
            by_cases hkn : k = n <;> simp [hkn]
        simp [hterm]
      have ha2_nn : 0 ≤ a 2 := by
        have hint_nn := intervalIntegral.integral_nonneg (μ := volume) Real.pi_pos.le fun θ hθ ↦
          mul_nonneg (hderiv_im_nn hr0 hr3 hθ.1 hθ.2)
            (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
        have hc1 := hcoeff_int 1 le_rfl; simp only [Nat.cast_one, one_mul] at hc1
        rw [hc1] at hint_nn
        exact nonneg_of_mul_nonneg_left (by linarith :
          0 ≤ a 2 * (((1 + 1 : ℕ) : ℝ) * r ^ 1 * (Real.pi / 2))) (by positivity)
      refine ⟨ha2_nn, ?_⟩
      have hcont_im : Continuous (fun θ : ℝ ↦
          (deriv G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) :=
        Complex.continuous_im.comp (continuousOn_univ.mp
          (ContinuousOn.comp hG_ana.deriv.continuousOn (continuous_const.mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
            ).continuousOn fun θ _ ↦ by
            simpa [Metric.mem_ball, dist_zero_right, abs_of_pos hr0, mul_comm Complex.I,
              Complex.norm_exp_ofReal_mul_I] using hr3))
      have hbd_int : |∫ θ in (0 : ℝ)..Real.pi, (deriv G ((r : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ)))).im * Real.sin ((m : ℝ) * θ)| ≤ (m : ℝ) *
          ∫ θ in (0 : ℝ)..Real.pi, (deriv G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im *
            Real.sin ((1 : ℝ) * θ) :=
        calc |∫ θ in (0 : ℝ)..Real.pi, (deriv G ((r : ℂ) *
              Complex.exp (Complex.I * (θ : ℂ)))).im * Real.sin ((m : ℝ) * θ)|
            ≤ ∫ θ in (0 : ℝ)..Real.pi, ‖(deriv G ((r : ℂ) *
                Complex.exp (Complex.I * (θ : ℂ)))).im * Real.sin ((m : ℝ) * θ)‖ :=
              Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_integral_norm Real.pi_pos.le
          _ ≤ ∫ θ in (0 : ℝ)..Real.pi, (m : ℝ) * ((deriv G ((r : ℂ) *
                Complex.exp (Complex.I * (θ : ℂ)))).im * Real.sin ((1 : ℝ) * θ)) := by
              refine intervalIntegral.integral_mono_on Real.pi_pos.le
                (((hcont_im.mul (Real.continuous_sin.comp
                  (continuous_const.mul continuous_id))).norm).intervalIntegrable _ _)
                ((continuous_const.mul (hcont_im.mul (Real.continuous_sin.comp
                  (continuous_const.mul continuous_id)))).intervalIntegrable _ _) fun θ hθ ↦ ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hderiv_im_nn hr0 hr3 hθ.1 hθ.2)]
              simpa [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left
                (abs_sin_nat_mul_le m hθ.1 hθ.2) (hderiv_im_nn hr0 hr3 hθ.1 hθ.2)
          _ = (m : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, (deriv G ((r : ℂ) *
                Complex.exp (Complex.I * (θ : ℂ)))).im * Real.sin ((1 : ℝ) * θ) :=
              intervalIntegral.integral_const_mul _ _
      have hc1 := hcoeff_int 1 le_rfl; rw [Nat.cast_one] at hc1
      rw [hcoeff_int m hm1, hc1, abs_mul, abs_mul, abs_mul,
        abs_of_pos (half_pos Real.pi_pos), abs_of_pos (pow_pos hr0 m),
        abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos m))] at hbd_int
      simpa [Nat.cast_ofNat] using le_of_mul_le_mul_right (by linarith :
        (((m + 1 : ℕ) : ℝ) * |a (m + 1)| * r ^ m) * (Real.pi / 2) ≤
          (((m : ℝ) * 2) * a 2 * r) * (Real.pi / 2)) (half_pos Real.pi_pos)
  have ha2_nn : 0 ≤ a 2 := (hrog hε0 (by linarith) 1 le_rfl).1
  refine ⟨G, hG_ana, hG_zero, hG_conj, hG_re, hG_hasSum, habs_summ, ha2_nn, fun j hj2 ↦ ?_⟩
  rcases eq_or_lt_of_le hj2 with rfl | hj3
  · simp [abs_of_nonneg ha2_nn]; linarith
  · set m := j - 1; have hjm : m + 1 = j := by omega
    have hr_tend : ∀ r : ℝ, 0 < r → r < 3 * ε → |a j| ≤ 2 * r ^ (-(j - 2 : ℤ)) * a 2 :=
      fun r hr0 hr3 ↦ by
        have hbd := (hrog hr0 hr3 m (by omega)).2; rw [hjm] at hbd
        have h1 : |a j| * r ^ (j - 1) ≤ 2 * a 2 * r := le_of_mul_le_mul_left ((by ring :
            (j : ℝ) * (|a j| * r ^ (j - 1)) = (j : ℝ) * |a j| * r ^ (j - 1)).trans_le
              (hbd.trans (by
                simpa [mul_assoc] using mul_le_mul_of_nonneg_right
                  (Nat.cast_le (α := ℝ).mpr (by omega : m ≤ j))
                  (mul_nonneg (mul_nonneg zero_le_two ha2_nn) hr0.le))))
            (Nat.cast_pos.mpr (by omega))
        rw [show r ^ (j - 1) = r * r ^ (j - 2) by
          rw [← pow_succ', show j - 2 + 1 = j - 1 by omega]] at h1
        have h2 := le_of_mul_le_mul_left (by linarith : r * (|a j| * r ^ (j - 2)) ≤ r * (2 * a 2))
          hr0
        rw [show -(j - 2 : ℤ) = -(((j - 2 : ℕ) : ℤ)) by omega, zpow_neg, zpow_natCast]
        exact ((le_mul_inv_iff₀ (pow_pos hr0 _)).mpr h2).trans_eq (by ring)
    exact ge_of_tendsto
      (((tendsto_const_nhds.mul (tendsto_id.zpow₀ (-(j - 2 : ℤ)) (Or.inl (by positivity)))).mul
        tendsto_const_nhds).mono_left nhdsWithin_le_nhds)
      (Filter.Eventually.mono (Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < 3 * ε))
        fun r hr ↦ hr_tend r hr.1 hr.2)

/-- Lemma 8 (Section 3): exponential cumulant decay. If
$\varepsilon \in (0, 1/2)$ and $u$ is rotationally decreasing, conjugate-symmetric, and harmonic
on $B(1, 16\varepsilon)$ with at least one nonzero cumulant $a_j$ ($j \geq 2$), then
$\sum_{j \geq L} |a_j|\varepsilon^j / \sum_{j \geq 2} |a_j|\varepsilon^j \leq C \cdot 2^{-L}$
for all $L \geq 2$ with an absolute constant $C > 0$. -/
theorem lem_CumulantDecay :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {u : ℂ → ℝ}, 0 < ε → ε < 1 / 2 →
      IsRotationallyDecreasingOnSet u (Metric.ball (1 : ℂ) (16 * ε)) →
      IsSymmetricOnSet u (Metric.ball (1 : ℂ) (16 * ε)) →
      InnerProductSpace.HarmonicOnNhd u (Metric.ball (1 : ℂ) (16 * ε)) →
      (∃ j : ℕ, 2 ≤ j ∧ normalizedCumulant u j ≠ 0) → ∀ L : ℕ, 2 ≤ L →
        (∑' j : ℕ, |normalizedCumulant u (j + L)| * ε ^ (j + L)) /
          (∑' j : ℕ, |normalizedCumulant u (j + 2)| * ε ^ (j + 2)) ≤
          C * (2 : ℝ) ^ (-(L : ℝ)) := by
  refine ⟨27, by norm_num, fun {ε u} hε0 hε_half hdec hsym hharm ⟨j₀, hj₀2, hj₀_ne⟩ L hL2 ↦ ?_⟩
  set a := normalizedCumulant u
  obtain ⟨_, _, _, _, _, _, habs_summ, ha2_nn, haj_bd⟩ :=
    rogosinski_coeff_bound hε0 hε_half hdec hsym hharm
  have ha2_pos : 0 < a 2 := by
    by_contra! ha2_le
    have haj0 := haj_bd j₀ hj₀2; change |a j₀| ≤ 2 * (3 * ε) ^ (-(j₀ - 2 : ℤ)) * a 2 at haj0
    rw [le_antisymm ha2_le ha2_nn, mul_zero] at haj0
    exact hj₀_ne (abs_eq_zero.mp (le_antisymm haj0 (abs_nonneg _)))
  have hsumm2 : Summable (fun j : ℕ ↦ |a (j + 2)| * ε ^ (j + 2)) := by
    simpa [a, Nat.add_assoc] using (summable_nat_add_iff 1).mpr (habs_summ ε hε0.le (by linarith))
  have hsummL : Summable (fun j : ℕ ↦ |a (j + L)| * ε ^ (j + L)) := by
    have hidx : ∀ j : ℕ, j + (L - 2) + 2 = j + L := fun j ↦ by omega
    simpa [hidx] using (summable_nat_add_iff (L - 2)).mpr hsumm2
  have hden_ge : a 2 * ε ^ 2 ≤ ∑' j : ℕ, |a (j + 2)| * ε ^ (j + 2) := by
    simpa [abs_of_pos ha2_pos] using hsumm2.le_tsum 0 fun _ _ ↦ by positivity
  have hden_pos := lt_of_lt_of_le (mul_pos ha2_pos (sq_pos_of_pos hε0)) hden_ge
  have hsumm_geom := ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num)).comp_injective (add_left_injective (L - 2))).mul_left (2 * a 2 * ε ^ 2)
  have hterm_le : ∀ j : ℕ, |a (j + L)| * ε ^ (j + L) ≤
      (2 * a 2 * ε ^ 2) * ((1 / 3 : ℝ) ^ (j + (L - 2))) := fun j ↦ by
    have hzpow : (3 * ε) ^ (-((j + L : ℕ) - 2 : ℤ)) =
        ((3 : ℝ) ^ (j + (L - 2)))⁻¹ * (ε ^ (j + (L - 2)))⁻¹ := by
      rw [show -((j + L : ℕ) - 2 : ℤ) = -(((j + (L - 2) : ℕ) : ℤ)) by omega,
        zpow_neg, zpow_natCast, mul_pow, mul_inv]
    calc |a (j + L)| * ε ^ (j + L)
        ≤ (2 * (3 * ε) ^ (-((j + L : ℕ) - 2 : ℤ)) * a 2) * ε ^ (j + L) :=
          mul_le_mul_of_nonneg_right (haj_bd (j + L) (by omega)) (pow_nonneg hε0.le _)
      _ = (2 * a 2 * ε ^ 2) * ((1 / 3 : ℝ) ^ (j + (L - 2))) := by
          rw [hzpow, show ε ^ (j + L) = ε ^ 2 * ε ^ (j + (L - 2)) by
            rw [← pow_add, show 2 + (j + (L - 2)) = j + L by omega], one_div, inv_pow]
          field_simp [(pow_pos hε0 _).ne']
  have hgeom_val : (∑' j : ℕ, (2 * a 2 * ε ^ 2) * ((1 / 3 : ℝ) ^ (j + (L - 2)))) =
      (3 * (1 / 3 : ℝ) ^ (L - 2)) * (a 2 * ε ^ 2) := by
    rw [tsum_mul_left, show (fun j : ℕ ↦ (1 / 3 : ℝ) ^ (j + (L - 2))) =
      fun j ↦ (1 / 3 : ℝ) ^ (L - 2) * (1 / 3 : ℝ) ^ j by ext j; rw [pow_add, mul_comm],
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have h3_to_2 : (3 : ℝ) * (1 / 3 : ℝ) ^ (L - 2) ≤ 27 * (2 : ℝ) ^ (-(L : ℝ)) := by
    have hinv : (1 / 3 : ℝ) ^ (L - 2) ≤ (1 / 2 : ℝ) ^ (L - 2) := by
      rw [one_div, one_div, inv_pow, inv_pow]
      exact inv_anti₀ (pow_pos zero_lt_two _) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    have h2eq : (2 : ℝ) ^ (-(L : ℝ)) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (L - 2) := by
      rw [show -(L : ℝ) = -((2 + (L - 2) : ℕ) : ℝ) by rw [show 2 + (L - 2) = L by omega],
        Real.rpow_neg zero_le_two, Real.rpow_natCast, pow_add, mul_inv, one_div]
      norm_num [← inv_pow]
    calc (3 : ℝ) * (1 / 3 : ℝ) ^ (L - 2) ≤ (3 : ℝ) * (1 / 2 : ℝ) ^ (L - 2) :=
          mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ ≤ (27 : ℝ) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (L - 2)) := by
          linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (L - 2) by positivity]
      _ = 27 * (2 : ℝ) ^ (-(L : ℝ)) := by rw [← h2eq]
  exact (div_le_iff₀ hden_pos).mpr (((hsummL.tsum_le_tsum hterm_le hsumm_geom).trans
    (hgeom_val.trans_le (mul_le_mul_of_nonneg_right h3_to_2 (by positivity)))).trans
      (mul_le_mul_of_nonneg_left hden_ge (by positivity)))

/-! ### Conditional Variance Bound and Zero-Free Sector CLT under Rotational Decrease -/

private lemma sector_ball_subset_interior {δ r : ℝ} (hδ0 : 0 < δ) (hδπ : δ < Real.pi)
    (hr_pos : 0 < r) (hr_lt : 4 * r ≤ δ) : Metric.ball (1 : ℂ) r ⊆ interior (symmSector δ) := by
  refine interior_maximal (fun w hw ↦ ?_) Metric.isOpen_ball
  have hdist : ‖w - 1‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
  have hr1 : r < 1 := by linarith [Real.pi_lt_four]
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, zero_sub, norm_neg, norm_one] at hdist; linarith
  refine mem_symmSector_iff.mpr ⟨hw_ne, ?_⟩
  have hw_re_pos : 0 < w.re := by
    have h1 := Complex.re_le_norm (1 - w)
    rw [norm_sub_rev] at h1; simp only [Complex.sub_re, Complex.one_re] at h1; linarith
  have hsin_lt : |w.im / ‖w‖| < r := by
    have hsq : (w.re - 1) ^ 2 + w.im ^ 2 < r ^ 2 := by
      have h := pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero
      rw [Complex.sq_norm, Complex.normSq_apply] at h; simpa [sq] using h
    have hnw2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hre2 : (‖w‖ ^ 2 + (1 - r ^ 2)) ^ 2 < (2 * w.re) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by nlinarith [sq_nonneg ‖w‖]) two_ne_zero
    have him2 : 4 * w.im ^ 2 < 4 * r ^ 2 * ‖w‖ ^ 2 := by
      have hid : 4 * ‖w‖ ^ 2 - (‖w‖ ^ 2 + (1 - r ^ 2)) ^ 2 =
          4 * r ^ 2 * ‖w‖ ^ 2 - (‖w‖ ^ 2 - (1 - r ^ 2)) ^ 2 := by ring
      linarith [sq_nonneg (‖w‖ ^ 2 - (1 - r ^ 2))]
    rw [abs_div, abs_of_pos (norm_pos_iff.mpr hw_ne), div_lt_iff₀ (norm_pos_iff.mpr hw_ne)]
    nlinarith [sq_abs w.im, abs_nonneg w.im, mul_nonneg hr_pos.le (norm_nonneg w)]
  rw [Complex.arg_of_re_nonneg hw_re_pos.le]
  have hle_one : |w.im / ‖w‖| ≤ 1 := by
    rw [abs_div, abs_of_pos (norm_pos_iff.mpr hw_ne), div_le_one (norm_pos_iff.mpr hw_ne)]
    exact Complex.abs_im_le_norm w
  have hsin_abs : Real.sin |Real.arcsin (w.im / ‖w‖)| = |w.im / ‖w‖| := by
    rcases le_or_gt 0 (Real.arcsin (w.im / ‖w‖)) with h | h
    · rw [abs_of_nonneg h, Real.sin_arcsin (abs_le.mp hle_one).1 (abs_le.mp hle_one).2,
        abs_of_nonneg (Real.arcsin_nonneg.mp h)]
    · rw [abs_of_neg h, Real.sin_neg, Real.sin_arcsin (abs_le.mp hle_one).1 (abs_le.mp hle_one).2,
        abs_of_neg (Real.arcsin_lt_zero.mp h)]
  have hmul : (2 : ℝ) / Real.pi * |Real.arcsin (w.im / ‖w‖)| ≤ |w.im / ‖w‖| :=
    hsin_abs ▸ Real.mul_le_sin (abs_nonneg _)
      (abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩)
  have h_le : |Real.arcsin (w.im / ‖w‖)| < Real.pi / 2 * r := by
    rw [show |Real.arcsin (w.im / ‖w‖)| = (Real.pi / 2) * ((2 / Real.pi) *
      |Real.arcsin (w.im / ‖w‖)|) by field_simp [Real.pi_pos.ne']]
    exact mul_lt_mul_of_pos_left (hmul.trans_lt hsin_lt) (half_pos Real.pi_pos)
  nlinarith [Real.pi_lt_four]

private lemma isRotationallyDecreasingOnSet_ball_of_half {u : ℂ → ℝ} {δ r : ℝ}
    (hδπ : δ < Real.pi) (hdec_half : IsRotationallyDecreasingOn u (δ / 2)) (hr_δ : 4 * r ≤ δ) :
    IsRotationallyDecreasingOnSet u (Metric.ball (1 : ℂ) r) := by
  rw [isRotationallyDecreasingOnSet_iff]; intro ρ hρ0
  refine (isRotationallyDecreasingOn_iff.mp hdec_half ρ hρ0).mono fun θ hθ ↦ ?_
  have hdist : ‖(ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - 1‖ < r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hθ.2
  have hre_eq : ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re = ρ * Real.cos θ := by
    simp [mul_comm Complex.I, Complex.exp_ofReal_mul_I, Complex.cos_ofReal_re,
      Complex.sin_ofReal_im]
  have him_eq : ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).im = ρ * Real.sin θ := by
    simp [mul_comm Complex.I, Complex.exp_ofReal_mul_I, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re]
  have hsq : (ρ * Real.cos θ - 1) ^ 2 + (ρ * Real.sin θ) ^ 2 < r ^ 2 := by
    have h1 := pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero, hre_eq, him_eq] at h1; simpa [sq] using h1
  have hcos_pos : 0 < Real.cos θ := by
    have hre1 : (1 - (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re ≤
        ‖(ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - 1‖ :=
      norm_sub_rev ((ρ : ℂ) * _) 1 ▸ Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.one_re, hre_eq] at hre1
    have hmul_pos : 0 < ρ * Real.cos θ := by linarith [Real.pi_lt_four, lt_of_le_of_lt hr_δ hδπ]
    exact (mul_pos_iff.mp hmul_pos).elim (fun h ↦ h.2) fun h ↦ False.elim (by linarith)
  have hθ_lt_half_pi : θ < Real.pi / 2 := by
    by_contra! hge
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge
      (hθ.1.2.trans (by linarith [Real.pi_pos]))]
  have hsin_lt : Real.sin θ < r := by
    have hid : (ρ * Real.cos θ - 1) ^ 2 + (ρ * Real.sin θ) ^ 2 =
        (ρ - Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      calc (ρ * Real.cos θ - 1) ^ 2 + (ρ * Real.sin θ) ^ 2
          = ρ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) - 2 * ρ * Real.cos θ + 1 := by ring
        _ = ρ ^ 2 * 1 - 2 * ρ * Real.cos θ + (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by rw [hsc]
        _ = (ρ - Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by ring
    have hsin_sq : Real.sin θ ^ 2 < r ^ 2 := by nlinarith [sq_nonneg (ρ - Real.cos θ)]
    nlinarith [sq_nonneg (Real.sin θ - r), Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.1 hθ.1.2,
      lt_of_le_of_lt (norm_nonneg _) hdist]
  have h_le : θ < Real.pi / 2 * r :=
    calc θ = (Real.pi / 2) * ((2 / Real.pi) * θ) := by field_simp [Real.pi_pos.ne']
      _ ≤ (Real.pi / 2) * Real.sin θ := mul_le_mul_of_nonneg_left
          (Real.mul_le_sin hθ.1.1 hθ_lt_half_pi.le) (half_pos Real.pi_pos).le
      _ < (Real.pi / 2) * r := mul_lt_mul_of_pos_left hsin_lt (half_pos Real.pi_pos)
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hdist
  exact ⟨hθ.1.1, (h_le.trans_le (by nlinarith [Real.pi_lt_four, hr_δ])).le⟩

private lemma sector_ball_facts {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {δ r : ℝ} (hδ0 : 0 < δ) (hδπ : δ < Real.pi) (hr_pos : 0 < r)
    (hr_lt : 4 * r ≤ δ) (hzero : ∀ ζ : ℂ, Polynomial.eval ζ ((pgfPoly X μ n).map
      (algebraMap ℝ ℂ)) = 0 → ζ ∉ symmSector δ)
    (hdec_half : IsRotationallyDecreasingOn (logPotential X μ n) (δ / 2)) :
    Metric.ball (1 : ℂ) r ⊆ interior (symmSector δ) ∧
    IsWeaklyPositiveOnSet (logPotential X μ n) (Metric.ball (1 : ℂ) r) ∧
    IsRotationallyDecreasingOnSet (logPotential X μ n) (Metric.ball (1 : ℂ) r) ∧
    IsSymmetricOnSet (logPotential X μ n) (Metric.ball (1 : ℂ) r) ∧
    InnerProductSpace.HarmonicOnNhd (logPotential X μ n) (Metric.ball (1 : ℂ) r) := by
  have hsub := sector_ball_subset_interior hδ0 hδπ hr_pos hr_lt
  have hwp := isWeaklyPositiveOnSector_logPotential X μ n (-δ) δ fun z hz h0 ↦
    hzero z h0 (by rw [symmSector_def]; exact hz)
  refine ⟨hsub, (isWeaklyPositiveOnSector_iff_isWeaklyPositiveOnSet.mp hwp).mono fun w hw ↦ by
      rw [← symmSector_def]; exact interior_subset (hsub hw),
    isRotationallyDecreasingOnSet_ball_of_half hδπ hdec_half hr_lt,
    (isSymmetricOnSector_iff_isSymmetricOnSet.mp
      (isSymmetricOnSector_logPotential X μ n (-δ) δ)).mono fun w hw ↦ by
        rw [← symmSector_def]; exact interior_subset (hsub hw),
    fun w hw ↦ harmonicOnNhd_logPotential X μ n (fun z hz h0 ↦ hzero z h0 (interior_subset hz))
      w (hsub hw)⟩

/-- Conditional variance bound: for $\delta \in (0, \pi)$ and $\gamma \in (0, \delta / 2^6)$, if
$X \in \{0, \ldots, n\}$ has $\mathrm{Var}(X) > 0$, $f_X(z)$ has no zeros in $S(\delta)$,
and $u_X$ is rotationally decreasing on $[0, \delta/2]$, then
$\mathrm{Var}(X) \geq c \gamma^{-2} \varphi_\gamma(1)$ for an absolute constant $c > 0$. -/
theorem lem_Var_and_phi_of_decreasing :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {X : Ω → ℕ} {n : ℕ} {δ γ : ℝ}, Measurable X → (∀ᵐ ω ∂μ, X ω ≤ n) →
      0 < δ → δ < Real.pi → 0 < γ → γ < δ / 64 →
      0 < ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ →
      (∀ ζ : ℂ, Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
        ζ ∉ symmSector δ) →
      IsRotationallyDecreasingOn (logPotential X μ n) (δ / 2) →
      c * γ ^ (-2 : ℤ) * phiGamma (logPotential X μ n) γ 1 ≤
        ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ := by
  obtain ⟨C, _, hdecay⟩ := lem_CumulantDecay
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (Real.log (2 * C) / Real.log 2 + 3)
  set L := max L₀ 3; have hL3 : 3 ≤ L := le_max_right _ _; have hL2 : 2 ≤ L := by omega
  have hC_two_pow : C * (2 : ℝ) ^ (-(L : ℝ)) ≤ 1 / 2 := by
    have hlog_le : Real.log (2 * C) ≤ (L : ℝ) * Real.log 2 :=
      (div_le_iff₀ (Real.log_pos one_lt_two)).mp
        (by linarith [lt_of_lt_of_le hL₀ (Nat.cast_le.mpr (le_max_left L₀ 3))])
    have h2C_le : 2 * C ≤ (2 : ℝ) ^ (L : ℝ) := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      exact (Real.exp_log (by linarith)).symm.le.trans (Real.exp_le_exp.mpr (by linarith))
    rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two _) (by norm_num)]; linarith
  set c₀ := (2 : ℝ) ^ (-(6 * ((L + 1 : ℕ) : ℝ)))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos zero_lt_two _
  have hc₀_le_one : c₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    (by linarith [show (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) from Nat.cast_nonneg _])
  set c := c₀ ^ (L - 2) / (2 * (L : ℝ)); have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun {Ω _ μ _ X n δ γ} hX hsupp hδ0 hδπ hγ0 hγδ hvar hzero hdec_half ↦ ?_⟩
  set u := logPotential X μ n; set a := normalizedCumulant u
  by_cases hφ_pos : phiGamma u γ 1 ≤ 0
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hc_pos.le (zpow_nonneg hγ0.le _)) hφ_pos) hvar.le
  push Not at hφ_pos
  obtain ⟨_, hwp_16, hdec_16, hsym_16, hharm_16⟩ :=
    sector_ball_facts hδ0 hδπ (by positivity : 0 < 16 * γ) (by linarith) hzero hdec_half
  have hexp_2γ : (2 * γ) * Real.exp (2 * γ) ≤ 16 * γ := by
    have h1 := Real.exp_le_exp.mpr (by linarith [Real.pi_lt_four] : 2 * γ ≤ 1)
    nlinarith [Real.exp_one_lt_three]
  obtain ⟨_, _, _, _, _, _, _, hre_hasSum, habs_summ⟩ :=
    harmonic_cumulant_series_of_ball (by positivity : 0 < 2 * γ) hexp_2γ hharm_16 hsym_16
  have hu1 : u 1 = 0 := logPotential_one hX hsupp
  have ha2 : a 2 = ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ / 2 :=
    normalizedCumulant_logPotential_two hX hsupp
  have hseries_tail2 : HasSum (fun j : ℕ ↦ a (j + 2) * ((Complex.I * (γ : ℂ)) ^ (j + 2)).re)
      (u (Complex.exp (Complex.I * (γ : ℂ)))) := by
    have hmem : Complex.I * (γ : ℂ) ∈ Metric.ball (0 : ℂ) (2 * γ) := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hγ0.le]; linarith
    have hshift := (hasSum_nat_add_iff' 1).mpr (by
      simpa [u, hu1] using hre_hasSum (Complex.I * (γ : ℂ)) hmem)
    simp only [Finset.sum_range_one, pow_one, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, mul_zero, zero_add] at hshift
    simpa [Nat.add_assoc] using hshift
  have hsumm : Summable (fun j : ℕ ↦ |a (j + 2)| * γ ^ (j + 2)) := by
    simpa [a, Nat.add_assoc] using (summable_nat_add_iff 1).mpr (habs_summ γ hγ0.le (by linarith))
  have htail_bound := hdecay hγ0 (by linarith [Real.pi_lt_four]) hdec_16 hsym_16 hharm_16
    ⟨2, le_rfl, show normalizedCumulant u 2 ≠ 0 by change a 2 ≠ 0; rw [ha2]; linarith⟩ L hL2
  have hterm_le : ∀ j : ℕ,
      |a (j + 2) * ((Complex.I * (γ : ℂ)) ^ (j + 2)).re| ≤ |a (j + 2)| * γ ^ (j + 2) := fun j ↦ by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans_eq ?_) (abs_nonneg _)
    rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hγ0.le]
  have hsumm_term : Summable (fun j : ℕ ↦ a (j + 2) * ((Complex.I * (γ : ℂ)) ^ (j + 2)).re) :=
    Summable.of_norm_bounded hsumm fun j ↦ by simpa [Real.norm_eq_abs] using hterm_le j
  have hφ_le_sum : phiGamma u γ 1 ≤ ∑' j : ℕ, |a (j + 2)| * γ ^ (j + 2) := by
    rw [phiGamma_def, mul_one, hu1, zero_sub]
    calc -u (Complex.exp (Complex.I * (γ : ℂ))) ≤ |u (Complex.exp (Complex.I * (γ : ℂ)))| :=
          neg_le_abs _
      _ = ‖∑' j : ℕ, a (j + 2) * ((Complex.I * (γ : ℂ)) ^ (j + 2)).re‖ := by
          rw [hseries_tail2.tsum_eq, Real.norm_eq_abs]
      _ ≤ ∑' j : ℕ, ‖a (j + 2) * ((Complex.I * (γ : ℂ)) ^ (j + 2)).re‖ :=
          norm_tsum_le_tsum_norm hsumm_term.norm
      _ ≤ ∑' j : ℕ, |a (j + 2)| * γ ^ (j + 2) := hsumm_term.norm.tsum_le_tsum
          (fun j ↦ by simpa [Real.norm_eq_abs] using hterm_le j) hsumm
  have hsplit_L : (∑ j ∈ Finset.range (L - 2), |a (j + 2)| * γ ^ (j + 2)) +
      (∑' j : ℕ, |a (j + L)| * γ ^ (j + L)) = ∑' j : ℕ, |a (j + 2)| * γ ^ (j + 2) := by
    simpa [show ∀ j : ℕ, j + (L - 2) + 2 = j + L from fun j ↦ by omega] using
      hsumm.sum_add_tsum_nat_add (L - 2)
  have hhead_ge_half : (1 / 2) * (∑' j : ℕ, |a (j + 2)| * γ ^ (j + 2)) ≤
      ∑ j ∈ Finset.range (L - 2), |a (j + 2)| * γ ^ (j + 2) := by
    have h0 := hsumm.le_tsum 0 fun _ _ ↦ by positivity
    simp only [zero_add, abs_of_pos (by rw [ha2]; linarith : 0 < a 2)] at h0
    linarith [(div_le_iff₀ (show 0 < ∑' j : ℕ, |a (j + 2)| * γ ^ (j + 2) by
      linarith [mul_pos (by rw [ha2]; linarith : 0 < a 2) (sq_pos_of_pos hγ0)])).mp
        (htail_bound.trans hC_two_pow)]
  have htail_succ_le : (∑' j : ℕ, |a (j + (L + 1))| * γ ^ (j + (L + 1))) ≤
      ∑ j ∈ Finset.Icc 2 L, |a j| * γ ^ j := by
    have hsumm_L : Summable (fun j : ℕ ↦ |a (j + L)| * γ ^ (j + L)) := by
      simpa [show ∀ j : ℕ, j + (L - 2) + 2 = j + L from fun j ↦ by omega] using
        (summable_nat_add_iff (L - 2)).mpr hsumm
    have hstep1 : (∑' j : ℕ, |a (j + (L + 1))| * γ ^ (j + (L + 1))) ≤
        ∑' j : ℕ, |a (j + L)| * γ ^ (j + L) := by
      have h1 := hsumm_L.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, zero_add,
        show ∀ j : ℕ, j + 1 + L = j + (L + 1) from fun j ↦ by omega] at h1
      linarith [mul_nonneg (abs_nonneg (a L)) (pow_nonneg hγ0.le L)]
    have hsub_icc : (∑ j ∈ Finset.range (L - 2), |a (j + 2)| * γ ^ (j + 2)) ≤
        ∑ j ∈ Finset.Icc 2 L, |a j| * γ ^ j := by
      rw [show (∑ j ∈ Finset.range (L - 2), |a (j + 2)| * γ ^ (j + 2)) =
          ∑ k ∈ Finset.Ico 2 L, |a k| * γ ^ k from by
            rw [Finset.sum_Ico_eq_sum_range]; simp [add_comm]]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self
        fun _ _ _ ↦ by positivity
    linarith
  have hsub_2 := Metric.ball_subset_ball (by linarith : 2 * γ ≤ 16 * γ) (x := (1 : ℂ))
  obtain ⟨sStar, hsStar_gt, hsStar_dom⟩ := lem_BES_of_summable hγ0 hL3 (hwp_16.mono hsub_2)
    (hsym_16.mono hsub_2) (hharm_16.mono hsub_2) hsumm htail_succ_le
  have hhead_ge_phi := le_trans (mul_le_mul_of_nonneg_left hφ_le_sum (by norm_num)) hhead_ge_half
  have hne_range : (Finset.range (L - 2)).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨m, hm_mem, hm_ge⟩ : ∃ m ∈ Finset.range (L - 2),
      ((1 / 2) * phiGamma u γ 1) / ((Finset.range (L - 2)).card : ℝ) ≤
        |a (m + 2)| * γ ^ (m + 2) := by
    by_contra! hall
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hne_range hall
    rw [Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_pos.mpr hne_range.card_pos).ne'] at hsum_lt
    linarith
  have hm_lt := Finset.mem_range.mp hm_mem
  have hm_term_ge : phiGamma u γ 1 / (2 * (L : ℝ)) ≤ |a (m + 2)| * γ ^ (m + 2) :=
    (by ring : (1 / 2 : ℝ) * phiGamma u γ 1 / (L : ℝ) = phiGamma u γ 1 / (2 * (L : ℝ))) ▸
      (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hφ_pos.le)
        (by rw [Finset.card_range]; exact Nat.cast_pos.mpr (by omega))
        (by rw [Finset.card_range]; exact Nat.cast_le.mpr (by omega))).trans hm_ge
  have hdom_m := hsStar_dom (m + 2) (by omega); simp only [Nat.add_sub_cancel] at hdom_m
  have hγ_pow : γ ^ (-2 : ℤ) * γ ^ (m + 2) = γ ^ m := by
    rw [← zpow_natCast γ (m + 2), ← zpow_add₀ hγ0.ne',
      show (-2 : ℤ) + ((m + 2 : ℕ) : ℤ) = (m : ℤ) by omega, zpow_natCast]
  have hfinal_chain : c * γ ^ (-2 : ℤ) * phiGamma u γ 1 ≤ |a 2| :=
    calc c * γ ^ (-2 : ℤ) * phiGamma u γ 1
        = c₀ ^ (L - 2) * (γ ^ (-2 : ℤ) * (phiGamma u γ 1 / (2 * (L : ℝ)))) := by
          simp only [c]; ring
      _ ≤ c₀ ^ m * (γ ^ (-2 : ℤ) * (|a (m + 2)| * γ ^ (m + 2))) :=
          mul_le_mul (pow_le_pow_of_le_one hc₀_pos.le hc₀_le_one (by omega))
            (mul_le_mul_of_nonneg_left hm_term_ge (zpow_nonneg hγ0.le _))
            (mul_nonneg (zpow_nonneg hγ0.le _) (div_nonneg hφ_pos.le (by positivity)))
            (pow_nonneg hc₀_pos.le _)
      _ = (c₀ * γ) ^ m * |a (m + 2)| := by rw [mul_left_comm (γ ^ (-2 : ℤ)), hγ_pow]; ring
      _ ≤ sStar ^ m * |a (m + 2)| := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (mul_nonneg hc₀_pos.le hγ0.le) (by rw [mul_comm]; exact hsStar_gt.le) m) (abs_nonneg _)
      _ ≤ |a 2| := hdom_m
  rw [ha2, abs_of_pos (half_pos hvar)] at hfinal_chain; linarith

private lemma zero_free_sector_clt_charFun_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} {n : ℕ} {δ : ℝ} (hX : Measurable X)
    (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) (hδ0 : 0 < δ) {G : ℂ → ℂ}
    (hG_ana : AnalyticOnNhd ℂ G (Metric.ball 0 (δ / 32)))
    (hG_conj : ∀ w : ℂ, G (starRingEnd ℂ w) = starRingEnd ℂ (G w))
    (hG_re : ∀ w ∈ Metric.ball (0 : ℂ) (δ / 32),
      (G w).re = logPotential X μ n (Complex.exp w) - logPotential X μ n 1) :
    ∀ w ∈ Metric.ball (0 : ℂ) (δ / 32),
      Polynomial.eval (Complex.exp w) ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) =
        Complex.exp (G w) := by
  set fℂ := (pgfPoly X μ n).map (algebraMap ℝ ℂ)
  have hf_ana : AnalyticOnNhd ℂ (fun w : ℂ ↦ Polynomial.eval (Complex.exp w) fℂ)
      (Metric.ball 0 (δ / 32)) := fun w _ ↦
    ((Polynomial.differentiable fℂ).analyticAt (Complex.exp w)).comp
      (Complex.differentiable_exp.analyticAt w)
  have hcexp_ana : AnalyticOnNhd ℂ (fun w : ℂ ↦ Complex.exp (G w)) (Metric.ball 0 (δ / 32)) :=
    fun w hw ↦ (Complex.differentiable_exp.analyticAt (G w)).comp (hG_ana w hw)
  have heq_real : ∀ t : ℝ, |t| < δ / 32 →
      Polynomial.eval (Complex.exp (t : ℂ)) fℂ = Complex.exp (G (t : ℂ)) := fun t ht ↦ by
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) (δ / 32) := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using ht
    have hGt_im : (G (t : ℂ)).im = 0 :=
      Complex.conj_eq_iff_im.mp (by simpa [Complex.conj_ofReal] using (hG_conj (t : ℂ)).symm)
    have hGt_eq : G (t : ℂ) = (((G (t : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hGt_im])
    have heval_pos : 0 < Polynomial.eval (Real.exp t) (pgfPoly X μ n) := by
      rw [eval_pgfPoly_real_eq_pgf hX hsupp, TauCeti.Probability.pgf_exp]
      exact ProbabilityTheory.mgf_pos (ae_exp_mul_integrable hX hsupp t)
    have hmap : Polynomial.eval (Real.exp t : ℂ) fℂ =
        ((Polynomial.eval (Real.exp t) (pgfPoly X μ n) : ℝ) : ℂ) := by
      simpa [fℂ] using Polynomial.eval_map_apply (algebraMap ℝ ℂ) (Real.exp t)
    have hre_val : (G (t : ℂ)).re = Real.log (Polynomial.eval (Real.exp t) (pgfPoly X μ n)) := by
      rw [hG_re _ ht_ball, logPotential_one hX hsupp, sub_zero, logPotential_def,
        ← Complex.ofReal_exp]
      change Real.log ‖Polynomial.eval (Real.exp t : ℂ) fℂ‖ = _
      rw [hmap, Complex.norm_real, Real.norm_of_nonneg heval_pos.le]
    rw [← Complex.ofReal_exp, hmap, hGt_eq, hre_val, ← Complex.ofReal_exp, Real.exp_log heval_pos]
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
      Polynomial.eval (Complex.exp z) fℂ = Complex.exp (G z) := by
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff]; intro U hU
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    set t := min (r / 2) (δ / 64); have ht_pos : 0 < t := lt_min (half_pos hr) (by positivity)
    refine ⟨(t : ℂ), hrU ?_, heq_real t ?_, Complex.ofReal_ne_zero.mpr ht_pos.ne'⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    · rw [abs_of_pos ht_pos]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  exact fun w hw ↦ hf_ana.eqOn_of_preconnected_of_frequently_eq hcexp_ana
    (convex_ball 0 (δ / 32)).isPreconnected (Metric.mem_ball_self (by positivity)) hfreq hw

private lemma integrableOn_sq_mul_exp_neg {T : ℝ} :
    ∫ s in Set.Ioc 0 T, s ^ 2 * Real.exp (-(1 / 4 : ℝ) * s ^ 2) ≤ 8 := by
  have hint_pos : IntegrableOn (fun s : ℝ ↦ s ^ 2 * Real.exp (-(1 / 4 : ℝ) * s ^ 2))
      (Set.Ioi 0) := (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num) (s := 2)
      (by norm_num)).congr_fun (fun s _ ↦ by dsimp only; rw [Real.rpow_two]) measurableSet_Ioi
  refine (setIntegral_mono_set hint_pos (ae_of_all _ fun s ↦ by positivity)
    (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)).trans ?_
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ),
      s ^ 2 * Real.exp (-(1 / 4 : ℝ) * s ^ 2) ≤ 2 * (s * Real.exp (-(3 / 16 : ℝ) * s ^ 2)) :=
    fun s hs ↦ by
    have hs_exp : s * Real.exp (-(1 / 16 : ℝ) * s ^ 2) ≤ 2 := by
      have h1 := Real.add_one_le_exp ((1 / 16 : ℝ) * s ^ 2)
      rw [show -(1 / 16 : ℝ) * s ^ 2 = -((1 / 16 : ℝ) * s ^ 2) by ring, Real.exp_neg,
        ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      nlinarith [sq_nonneg (s - 4)]
    rw [show -(1 / 4 : ℝ) * s ^ 2 = -(1 / 16 : ℝ) * s ^ 2 + -(3 / 16 : ℝ) * s ^ 2 by ring,
      Real.exp_add]
    exact (by ring : s ^ 2 * (Real.exp (-(1 / 16 : ℝ) * s ^ 2) * Real.exp (-(3 / 16 : ℝ) * s ^ 2))
      = (s * Real.exp (-(1 / 16 : ℝ) * s ^ 2)) * (s * Real.exp (-(3 / 16 : ℝ) * s ^ 2))) ▸
      mul_le_mul_of_nonneg_right hs_exp (mul_nonneg hs.le (Real.exp_pos _).le)
  have hint1 : IntegrableOn (fun s : ℝ ↦ s * Real.exp (-(3 / 16 : ℝ) * s ^ 2)) (Set.Ioi 0) :=
    (integrable_mul_exp_neg_mul_sq (b := 3 / 16) (by norm_num)).integrableOn
  have hval : ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(3 / 16 : ℝ) * s ^ 2) = 8 / 3 := by
    have hd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x : ℝ ↦ -(8 / 3 : ℝ) *
        Real.exp (-(3 / 16 : ℝ) * x ^ 2)) (s * Real.exp (-(3 / 16 : ℝ) * s ^ 2)) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(3 / 16 : ℝ) * x ^ 2) (-(3 / 8 : ℝ) * s) s := by
        simpa using ((hasDerivAt_pow 2 s).const_mul (-(3 / 16 : ℝ))).congr_deriv (by ring)
      exact ((h1.exp).const_mul (-(8 / 3 : ℝ))).congr_deriv (by ring)
    have htend : Filter.Tendsto (fun x : ℝ ↦ -(8 / 3 : ℝ) * Real.exp (-(3 / 16 : ℝ) * x ^ 2))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (-(8 / 3 : ℝ)))).mul (Real.tendsto_exp_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
          (by norm_num : -(3 / 16 : ℝ) < 0)))
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd hint1 htend
  exact (setIntegral_mono_on hint_pos (hint1.const_mul 2) measurableSet_Ioi hpt).trans
    (by rw [integral_const_mul, hval]; norm_num)

/-- Quantitative Berry--Esseen CLT conditional on rotational decrease on $S(\delta/2)$: if
$X \in \{0, \ldots, n\}$ has $\mathrm{Var}(X) > 0$, $f_X$ has no zeros in $S(\delta)$
($\delta \in (0, \pi)$), and $u_X$ is rotationally decreasing on $[0, \delta/2]$, then
$|\mathbb{P}((X - \mu)\sigma^{-1} \leq t) - \Phi(t)| \leq C \delta^{-1} \sigma^{-1}$ for all
$t \in \mathbb{R}$, where $C > 0$ is an absolute constant. -/
theorem zero_free_sector_clt_of_decreasing :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {X : Ω → ℕ} {n : ℕ} {δ : ℝ}, Measurable X → (∀ᵐ ω ∂μ, X ω ≤ n) →
      0 < δ → δ < Real.pi → 0 < ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ →
      (∀ ζ : ℂ, Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
        ζ ∉ symmSector δ) →
      IsRotationallyDecreasingOn (logPotential X μ n) (δ / 2) → ∀ t : ℝ,
        let m : ℝ := ∫ ω : Ω, (X ω : ℝ) ∂μ
        let σ : ℝ := Real.sqrt (ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ)
        |μ.real {ω : Ω | ((X ω : ℝ) - m) / σ ≤ t} -
          (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic t)| ≤ C * δ⁻¹ * σ⁻¹ := by
  refine ⟨4096, by norm_num, fun {Ω _ μ _ X n δ} hX hsupp hδ0 hδπ hvar hzero hdec_half t ↦ ?_⟩
  set m := ∫ ω : Ω, (X ω : ℝ) ∂μ
  set σ := Real.sqrt (ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  set Y : Ω → ℝ := fun ω ↦ ((X ω : ℝ) - m) / σ
  have hY_meas : Measurable Y :=
    ((Measurable.of_discrete.comp hX).sub measurable_const).div_const σ
  set ν := μ.map Y; have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hcdf_ν : ProbabilityTheory.cdf ν t = μ.real {ω : Ω | ((X ω : ℝ) - m) / σ ≤ t} := by
    rw [ProbabilityTheory.cdf_eq_real,
      MeasureTheory.map_measureReal_apply hY_meas measurableSet_Iic]; rfl
  dsimp only
  rw [← hcdf_ν, ← ProbabilityTheory.cdf_eq_real (ProbabilityTheory.gaussianReal 0 1) t]
  set T := δ * σ / 128; have hT_pos : 0 < T := by positivity
  set ε := δ / 64; have hε0 : 0 < ε := by positivity
  have hε_half : ε < 1 / 2 := by have := Real.pi_lt_four; simp only [ε]; linarith
  set u := logPotential X μ n; set a := normalizedCumulant u
  obtain ⟨_, _, hdec_16, hsym_16, hharm_16⟩ := sector_ball_facts hδ0 hδπ
    (by positivity : 0 < 16 * ε) (by simp only [ε]; linarith) hzero hdec_half
  obtain ⟨G, hG_ana, _, hG_conj, hG_re, hG_hasSum, _, _, hrog_bound⟩ :=
    rogosinski_coeff_bound hε0 hε_half hdec_16 hsym_16 hharm_16
  have heval_exp := zero_free_sector_clt_charFun_eq hX hsupp hδ0
    (hG_ana.mono (Metric.ball_subset_ball (by simp only [ε]; linarith))) hG_conj
    fun w hw ↦ hG_re w (Metric.ball_subset_ball (by simp only [ε]; linarith) hw)
  have ha1 : a 1 = m := normalizedCumulant_logPotential_one hX hsupp
  have ha2 : a 2 = σ ^ 2 / 2 :=
    Real.sq_sqrt hvar.le ▸ normalizedCumulant_logPotential_two hX hsupp
  set R_err : ℝ → ℂ := fun s ↦
    ∑' j : ℕ, ((a (j + 3) : ℝ) : ℂ) * (Complex.I * ((s / σ : ℝ) : ℂ)) ^ (j + 3)
  have hcharFun_eq : ∀ s ∈ Set.Ioc 0 T,
      charFun ν s = Complex.exp (-(s ^ 2 / 2 : ℂ) + R_err s) := fun s hs ↦ by
    set θ := s / σ; have hθ_pos : 0 < θ := div_pos hs.1 hσ_pos
    have hθ_le : θ ≤ δ / 128 :=
      (div_le_iff₀ hσ_pos).mpr (by have := hs.2; simp only [T] at this; linarith)
    have hθ_mem : Complex.I * (θ : ℂ) ∈ Metric.ball (0 : ℂ) (δ / 32) := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hθ_pos.le]; linarith
    have hθs : (θ : ℂ) = (s : ℂ) / (σ : ℂ) := by simp [θ]
    have hcf_exp : charFun ν s = Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) *
        Polynomial.eval (Complex.exp (Complex.I * (θ : ℂ)))
          ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) := by
      rw [charFun_apply_real, integral_map hY_meas.aemeasurable (by fun_prop),
        ← sum_over_fibers_eq_integral hX hsupp
          (fun ω ↦ Complex.exp ((s : ℂ) * (Y ω : ℂ) * Complex.I))
          (fun k ↦ Complex.exp ((s : ℂ) * ((((k : ℝ) - m) / σ : ℝ) : ℂ) * Complex.I))
          (fun _ _ ↦ rfl),
        eval_pgfPoly_complex, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.real_smul, ← Complex.exp_nat_mul,
        mul_left_comm (Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))), ← Complex.exp_add]
      congr 2; rw [hθs]; push_cast; field_simp [hσ_pos.ne']; ring
    rw [hcf_exp, heval_exp _ hθ_mem, ← Complex.exp_add]; congr 1
    have hshift := (hasSum_nat_add_iff' 2).mpr (hG_hasSum (Complex.I * (θ : ℂ))
      (Metric.ball_subset_ball (by simp only [ε]; linarith) hθ_mem))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hshift
    rw [show -Complex.I * (m : ℂ) * (θ : ℂ) + G (Complex.I * (θ : ℂ)) = -(s ^ 2 / 2 : ℂ) +
      (G (Complex.I * (θ : ℂ)) - (((a 1 : ℝ) : ℂ) * (Complex.I * (θ : ℂ)) ^ 1 +
        ((a 2 : ℝ) : ℂ) * (Complex.I * (θ : ℂ)) ^ 2)) by
      rw [ha1, ha2]; push_cast; rw [hθs, pow_one, mul_pow, Complex.I_sq]; field_simp [hσ_pos.ne']
      ring, show G (Complex.I * (θ : ℂ)) - (((a 1 : ℝ) : ℂ) * (Complex.I * (θ : ℂ)) ^ 1 +
        ((a 2 : ℝ) : ℂ) * (Complex.I * (θ : ℂ)) ^ 2) = R_err s by
      simpa [R_err, Nat.add_assoc, θ] using hshift.tsum_eq.symm]
  have hR_bound : ∀ s ∈ Set.Ioc 0 T, ‖R_err s‖ ≤ (32 / (δ * σ)) * s ^ 3 := fun s hs ↦ by
    set θ := s / σ; have hθ_pos : 0 < θ := div_pos hs.1 hσ_pos
    have hθ_le : θ ≤ δ / 128 :=
      (div_le_iff₀ hσ_pos).mpr (by have := hs.2; simp only [T] at this; linarith)
    set q := θ / (3 * ε); have hq_nn : 0 ≤ q := div_nonneg hθ_pos.le (by positivity)
    have hq_le : q ≤ 1 / 6 := by simp only [q, ε]; rw [div_le_iff₀ (by positivity)]; linarith
    have hgeom : Summable (fun j : ℕ ↦ (s ^ 2 * q) * q ^ j) :=
      (summable_geometric_of_lt_one hq_nn (by linarith)).mul_left _
    have htm : ∀ j : ℕ, ‖((a (j + 3) : ℝ) : ℂ) * (Complex.I * (θ : ℂ)) ^ (j + 3)‖ ≤
        (s ^ 2 * q) * q ^ j := fun j ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_of_nonneg hθ_pos.le]
      have hrog := hrog_bound (j + 3) (by omega)
      change |a (j + 3)| ≤ 2 * (3 * ε) ^ (-((j + 3 : ℕ) - 2 : ℤ)) * a 2 at hrog
      rw [show (3 * ε) ^ (-((j + 3 : ℕ) - 2 : ℤ)) = ((3 * ε) ^ (j + 1))⁻¹ by
        rw [show -((j + 3 : ℕ) - 2 : ℤ) = -(((j + 1 : ℕ) : ℤ)) by omega,
          zpow_neg, zpow_natCast], ha2] at hrog
      calc |a (j + 3)| * θ ^ (j + 3)
          ≤ (2 * ((3 * ε) ^ (j + 1))⁻¹ * (σ ^ 2 / 2)) * θ ^ (j + 3) :=
            mul_le_mul_of_nonneg_right hrog (pow_nonneg hθ_pos.le _)
        _ = (s ^ 2 * q) * q ^ j := by
            simp only [q, θ, show j + 3 = 2 + (j + 1) by omega, pow_add, pow_succ', div_pow]
            field_simp [hσ_pos.ne', hε0.ne']
    have hsn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htm hgeom
    calc ‖R_err s‖
        ≤ ∑' j : ℕ, ‖((a (j + 3) : ℝ) : ℂ) * (Complex.I * (θ : ℂ)) ^ (j + 3)‖ :=
          norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' j : ℕ, (s ^ 2 * q) * q ^ j := hsn.tsum_le_tsum htm hgeom
      _ = (s ^ 2 * q) * (1 - q)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn (by linarith)]
      _ ≤ (s ^ 2 * q) * (6 / 5) := mul_le_mul_of_nonneg_left (by
          rw [show (6 / 5 : ℝ) = (5 / 6 : ℝ)⁻¹ by norm_num]
          exact inv_anti₀ (by norm_num) (by linarith)) (by positivity)
      _ = (128 / (5 * δ * σ)) * s ^ 3 := by
          simp only [q, θ, ε]; field_simp [hδ0.ne', hσ_pos.ne']; ring
      _ ≤ (32 / (δ * σ)) * s ^ 3 := by
          have h3_nn : 0 ≤ s ^ 3 / (δ * σ) := div_nonneg (pow_nonneg hs.1.le _) (by positivity)
          linarith [show (128 / (5 * δ * σ)) * s ^ 3 = (128 / 5 : ℝ) * (s ^ 3 / (δ * σ)) by ring,
            show (32 / (δ * σ)) * s ^ 3 = (32 : ℝ) * (s ^ 3 / (δ * σ)) by ring]
  have hcf_diff_le : ∀ s ∈ Set.Ioc 0 T, ‖charFun ν s - Complex.exp (-(s ^ 2 / 2 : ℂ))‖ ≤
      (32 / (δ * σ)) * s ^ 3 * Real.exp (-(1 / 4 : ℝ) * s ^ 2) := fun s hs ↦ by
    rw [hcharFun_eq s hs, show Complex.exp (-(s ^ 2 / 2 : ℂ) + R_err s) -
      Complex.exp (-(s ^ 2 / 2 : ℂ)) = Complex.exp (-(s ^ 2 / 2 : ℂ)) *
        (Complex.exp (R_err s) - 1) by rw [Complex.exp_add]; ring,
      norm_mul, Complex.norm_exp, show (-(s ^ 2 / 2 : ℂ)).re = -(s ^ 2 / 2) by
        rw [show (-(s ^ 2 / 2 : ℂ)) = ((-(s ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re]]
    have hRs := hR_bound s hs; have hsT : s ≤ δ * σ / 128 := hs.2
    have h2 : (32 / (δ * σ)) * s ≤ 1 / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    have hRs_sq : ‖R_err s‖ ≤ (1 / 4 : ℝ) * s ^ 2 := hRs.trans
      ((by ring : (32 / (δ * σ)) * s ^ 3 = ((32 / (δ * σ)) * s) * s ^ 2) ▸
        mul_le_mul_of_nonneg_right h2 (sq_nonneg s))
    have hexp_sub : ‖Complex.exp (R_err s) - 1‖ ≤ ‖R_err s‖ * Real.exp ‖R_err s‖ := by
      simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (R_err s) 1
    calc Real.exp (-(s ^ 2 / 2)) * ‖Complex.exp (R_err s) - 1‖
        ≤ Real.exp (-(s ^ 2 / 2)) * (‖R_err s‖ * Real.exp ((1 / 4 : ℝ) * s ^ 2)) :=
          mul_le_mul_of_nonneg_left (hexp_sub.trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hRs_sq) (norm_nonneg _)))
            (Real.exp_pos _).le
      _ = ‖R_err s‖ * Real.exp (-(1 / 4 : ℝ) * s ^ 2) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ (32 / (δ * σ)) * s ^ 3 * Real.exp (-(1 / 4 : ℝ) * s ^ 2) :=
          mul_le_mul_of_nonneg_right hRs (Real.exp_pos _).le
  have hdom_int : IntegrableOn
      (fun s : ℝ ↦ (32 / (δ * σ)) * (s ^ 2 * Real.exp (-(1 / 4 : ℝ) * s ^ 2))) (Set.Ioc 0 T) :=
    ((continuous_const.mul ((continuous_pow 2).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2))))).continuousOn).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hint_essen : IntegrableOn
      (fun s : ℝ ↦ ‖charFun ν s - Complex.exp (-(s ^ 2 / 2 : ℂ))‖ / s) (Set.Ioc 0 T) := by
    refine hdom_int.mono' ((((measurable_charFun (μ := ν)).sub (by fun_prop)).norm).div
      measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hs.1.le), div_le_iff₀ hs.1]
    exact (hcf_diff_le s hs).trans_eq (by ring)
  have hint_le : (∫ s in Set.Ioc 0 T, ‖charFun ν s - Complex.exp (-(s ^ 2 / 2 : ℂ))‖ / s) ≤
      (32 / (δ * σ)) * 8 := by
    refine (setIntegral_mono_on hint_essen hdom_int measurableSet_Ioc fun s hs ↦ by
      rw [div_le_iff₀ hs.1]; exact (hcf_diff_le s hs).trans_eq (by ring)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left integrableOn_sq_mul_exp_neg (by positivity)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt_ge : (2 : ℝ) < Real.sqrt (2 * Real.pi) :=
    (Real.sqrt_sq zero_le_two).symm.trans_lt (Real.sqrt_lt_sqrt (by norm_num) (by linarith))
  have hterm1 : 2 / Real.pi * (∫ s in Set.Ioc 0 T,
      ‖charFun ν s - Complex.exp (-(s ^ 2 / 2 : ℂ))‖ / s) ≤ 256 * δ⁻¹ * σ⁻¹ :=
    (mul_le_mul (div_le_div_of_nonneg_left zero_le_two (by norm_num) hpi3.le) hint_le
      (setIntegral_nonneg measurableSet_Ioc fun _ hs ↦ div_nonneg (norm_nonneg _) hs.1.le)
      (by positivity)).trans (by
        rw [show (2 / 3 : ℝ) * ((32 / (δ * σ)) * 8) = (512 / 3 : ℝ) * (δ⁻¹ * σ⁻¹) by ring]
        linarith [show 0 ≤ δ⁻¹ * σ⁻¹ by positivity])
  have hterm2 : 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * T) ≤ 1024 * δ⁻¹ * σ⁻¹ :=
    calc 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * T)
        = 24 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.pi⁻¹ * T⁻¹ := by ring
      _ ≤ 24 * (1 / 2) * (1 / 3) * (128 * δ⁻¹ * σ⁻¹) := mul_le_mul (mul_le_mul
          (mul_le_mul_of_nonneg_left (by rw [one_div]; exact inv_anti₀ (by norm_num) hsqrt_ge.le)
            (by norm_num)) (by rw [one_div]; exact inv_anti₀ (by norm_num) hpi3.le)
          (by positivity) (by positivity))
          (le_of_eq (by simp only [T, inv_div]; ring)) (by positivity) (by positivity)
      _ ≤ 1024 * δ⁻¹ * σ⁻¹ := by linarith [show 0 ≤ δ⁻¹ * σ⁻¹ by positivity]
  exact (ProbabilityTheory.abs_cdf_sub_cdf_gaussianReal_zero_one_le ν hT_pos hint_essen t).trans
    (by linarith [show 0 ≤ δ⁻¹ * σ⁻¹ by positivity])

end Papers.arxiv_2102_07699

end
