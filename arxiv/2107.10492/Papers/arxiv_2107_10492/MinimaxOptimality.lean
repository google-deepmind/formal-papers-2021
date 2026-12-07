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
public import Papers.arxiv_2107_10492.LowerBound
public import Papers.arxiv_2107_10492.QueueStability
public import Papers.arxiv_2107_10492.GaussianSensing

/-!
# Bandit Quickest Changepoint Detection: Minimax Optimality and Concrete Gaussian Instantiation

This module combines the universal information-theoretic lower bounds (`LowerBound.lean`),
non-asymptotic detection delay upper bounds (`DetectionDelay.lean`), uniform pre-change queue
stability and polynomial gap scaling (`QueueStability.lean`), and linear Gaussian sparse-change
sensing (`GaussianSensing.lean`) of Gopalan, Saligrama, and Lakshminarayanan,
*Bandit Quickest Changepoint Detection* (`arXiv:2107.10492v3`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_10492.exploreQueueUniformBound`, `paramLearnOverheadTerm`,
  `paramLearnPolyOverheadTerm`: explicit $\nu$-independent and polynomial-in-$1/\epsilon$
  parameter-learning overhead terms.
- `Papers.arxiv_2107_10492.EpsGreedyDetector.integral_excessDelay_le_uniform_of_fullSupport`,
  `epsGreedy_theorem3_uniform_of_fullSupport`: complete $\nu$-independent Theorem 3 false-alarm
  and non-asymptotic expected detection delay guarantees for $\epsilon$-GCD.
- `Papers.arxiv_2107_10492.theorem1_universal_lower_bound_lintegral`,
  `theorem1_universal_lower_bound`, `theorem1_epsGreedy_minimax_sandwich`,
  `theorem1_epsGreedy_minimax_sandwich_of_fullSupport`, `theorem1_minimax_optimality_logSqWindow`,
  `theorem1_minimax_optimality_logSqWindow_of_fullSupport`: full Theorem 1 asymptotic minimax
  optimality sandwich for general admissible windows $m(\alpha) = \omega(\log(1/\alpha))$,
  $\log m(\alpha) = o(\log(1/\alpha))$ and for the concrete window $m(\alpha) = \max(1, \lceil
  \log^2(1/\alpha) \rceil)$.
- `Papers.arxiv_2107_10492.sparseGaussianOverheadTerm`,
  `sparseGaussian_theorem1_and_theorem3_witness`: joint non-vacuity and explicit
  $O(d^5 / (\epsilon^4 \delta^8))$-scaling instantiation on the sparse coordinate Gaussian model.

## Source correspondence

- `bqcd_arxiv.tex:222-225`: Theorem 1 (informal asymptotic minimax optimality sandwich).
- `bqcd_arxiv.tex:251`: concrete window $m(\alpha) = \log^2(1/\alpha)$.
- `bqcd_arxiv.tex:616-632`, `637-645`: $\nu$-independent
  Theorem 3 false-alarm and detection delay bounds with $O(\epsilon^{-4} \Delta_\theta^{-4})$
  learning overhead.
- `bqcd_arxiv.tex:648`: concrete sparse coordinate Gaussian sensing instantiation with parameter
  gap $\delta^2 / (4 d)$, factor-$d$ adaptivity gain, and $O(d^5 / (\epsilon^4 \delta^8))$
  parameter-learning overhead.
-/

namespace Papers.arxiv_2107_10492

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal Topology

universe u v

public section

/-! ### Uniform-in-`ν` non-asymptotic Theorem 3 bounds and polynomial overhead scaling -/

section UniformTheorem3

/-- Uniform-in-changepoint pre-change exploration queue expectation bound
`((r + Dmax^2) / (ε * D₀)) / (1 - exp(-(ε * D₀)^2 / (2 * (r + Dmax^2))))`. -/
noncomputable def exploreQueueUniformBound {Θ : Type v} {A X : Type u} [Fintype A]
    [MeasurableSpace X] (Pobs : Θ → A → Measure X) (π : PMF A) (θ₀ θ : Θ)
    (ε Dmax r : ℝ) : ℝ :=
  ((r + Dmax ^ 2) / (ε * avgExploreKL Pobs π θ₀ θ)) /
    (1 - Real.exp (-(ε * avgExploreKL Pobs π θ₀ θ) ^ 2 / (2 * (r + Dmax ^ 2))))

theorem exploreQueueUniformBound_def {Θ : Type v} {A X : Type u} [Fintype A]
    [MeasurableSpace X] (Pobs : Θ → A → Measure X) (π : PMF A) (θ₀ θ : Θ)
    (ε Dmax r : ℝ) :
    exploreQueueUniformBound Pobs π θ₀ θ ε Dmax r =
      ((r + Dmax ^ 2) / (ε * avgExploreKL Pobs π θ₀ θ)) /
        (1 - Real.exp (-(ε * avgExploreKL Pobs π θ₀ θ) ^ 2 / (2 * (r + Dmax ^ 2)))) := by
  rw [exploreQueueUniformBound]

/-- Per-parameter $\nu$-independent parameter-learning overhead term for $\epsilon$-GCD. -/
noncomputable def paramLearnOverheadTerm {Θ : Type v} {A X : Type u} [Fintype A]
    [MeasurableSpace X] (Pobs : Θ → A → Measure X) (π : PMF A) (θ₀ θStar θ : Θ)
    (ε Dmax r : ℝ) : ℝ :=
  4 * exploreQueueUniformBound Pobs π θ₀ θ ε Dmax r / (ε * paramGap Pobs π θ₀ θStar θ) + 1 +
    4 / (1 - Real.exp (-ε ^ 2 * (paramGap Pobs π θ₀ θStar θ) ^ 2 /
      (8 * (r + 2 * Dmax ^ 2)))) ^ 2

theorem paramLearnOverheadTerm_def {Θ : Type v} {A X : Type u} [Fintype A]
    [MeasurableSpace X] (Pobs : Θ → A → Measure X) (π : PMF A) (θ₀ θStar θ : Θ)
    (ε Dmax r : ℝ) :
    paramLearnOverheadTerm Pobs π θ₀ θStar θ ε Dmax r =
      4 * exploreQueueUniformBound Pobs π θ₀ θ ε Dmax r / (ε * paramGap Pobs π θ₀ θStar θ) + 1 +
        4 / (1 - Real.exp (-ε ^ 2 * (paramGap Pobs π θ₀ θStar θ) ^ 2 /
          (8 * (r + 2 * Dmax ^ 2)))) ^ 2 := by
  rw [paramLearnOverheadTerm]

/-- Explicit polynomial-in-`(1 / ε, 1 / Δ_θ, 1 / D₀)` upper bound on the per-parameter
learning overhead term (`bqcd_arxiv.tex:637`). -/
noncomputable def paramLearnPolyOverheadTerm {Θ : Type v} {A X : Type u} [Fintype A]
    [MeasurableSpace X] (Pobs : Θ → A → Measure X) (π : PMF A) (θ₀ θStar θ : Θ)
    (ε Dmax r : ℝ) : ℝ :=
  8 * (r + Dmax ^ 2) * (2 * (r + Dmax ^ 2) / (ε ^ 2 * (avgExploreKL Pobs π θ₀ θ) ^ 2) + 1) /
      (ε ^ 2 * avgExploreKL Pobs π θ₀ θ * paramGap Pobs π θ₀ θStar θ) +
    1 +
    16 * (16 * (r + 2 * Dmax ^ 2) / (ε ^ 2 * (paramGap Pobs π θ₀ θStar θ) ^ 2) + 1) ^ 2

theorem paramLearnPolyOverheadTerm_def {Θ : Type v} {A X : Type u} [Fintype A]
    [MeasurableSpace X] (Pobs : Θ → A → Measure X) (π : PMF A) (θ₀ θStar θ : Θ)
    (ε Dmax r : ℝ) :
    paramLearnPolyOverheadTerm Pobs π θ₀ θStar θ ε Dmax r =
      8 * (r + Dmax ^ 2) * (2 * (r + Dmax ^ 2) / (ε ^ 2 * (avgExploreKL Pobs π θ₀ θ) ^ 2) + 1) /
          (ε ^ 2 * avgExploreKL Pobs π θ₀ θ * paramGap Pobs π θ₀ θStar θ) +
        1 +
        16 * (16 * (r + 2 * Dmax ^ 2) / (ε ^ 2 * (paramGap Pobs π θ₀ θStar θ) ^ 2) + 1) ^ 2 := by
  rw [paramLearnPolyOverheadTerm]

/-- Pointwise domination `paramLearnOverheadTerm ≤ paramLearnPolyOverheadTerm` whenever
`0 < ε`, `0 < r`, `0 < avgExploreKL Pobs π θ₀ θ`, and `0 < paramGap Pobs π θ₀ θStar θ`. -/
theorem paramLearnOverheadTerm_le_poly {Θ : Type v} {A X : Type u} [Fintype A]
    [MeasurableSpace X] {Pobs : Θ → A → Measure X} {π : PMF A} {θ₀ θStar θ : Θ}
    {ε Dmax r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hD₀ : 0 < avgExploreKL Pobs π θ₀ θ) (hΔ : 0 < paramGap Pobs π θ₀ θStar θ) :
    paramLearnOverheadTerm Pobs π θ₀ θStar θ ε Dmax r ≤
      paramLearnPolyOverheadTerm Pobs π θ₀ θStar θ ε Dmax r := by
  let D₀ : ℝ := avgExploreKL Pobs π θ₀ θ
  let Δ : ℝ := paramGap Pobs π θ₀ θStar θ
  let γ₀ : ℝ := r + Dmax ^ 2
  let γ : ℝ := r + 2 * Dmax ^ 2
  have hγ₀ : 0 < γ₀ := by dsimp [γ₀]; positivity
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let x₀ : ℝ := (ε * D₀) ^ 2 / (2 * γ₀)
  have hx₀ : 0 < x₀ := by dsimp [x₀]; positivity
  have hinv := inv_one_sub_exp_neg_le hx₀
  have hinv' : (1 - Real.exp (-(ε * D₀) ^ 2 / (2 * γ₀)))⁻¹ ≤
      2 * (2 * γ₀ / (ε ^ 2 * D₀ ^ 2) + 1) := by
    rw [show -(ε * D₀) ^ 2 / (2 * γ₀) = -x₀ by dsimp [x₀]; ring]
    refine hinv.trans_eq ?_
    dsimp [x₀]; field_simp
  have hq : exploreQueueUniformBound Pobs π θ₀ θ ε Dmax r ≤
      2 * γ₀ * (2 * γ₀ / (ε ^ 2 * D₀ ^ 2) + 1) / (ε * D₀) := by
    rw [exploreQueueUniformBound_def, div_eq_mul_inv]
    change (γ₀ / (ε * D₀)) * (1 - Real.exp (-(ε * D₀) ^ 2 / (2 * γ₀)))⁻¹ ≤ _
    refine (mul_le_mul_of_nonneg_left hinv' (by positivity)).trans_eq ?_
    ring
  have hq_div : 4 * exploreQueueUniformBound Pobs π θ₀ θ ε Dmax r / (ε * Δ) ≤
      8 * γ₀ * (2 * γ₀ / (ε ^ 2 * D₀ ^ 2) + 1) / (ε ^ 2 * D₀ * Δ) := by
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq (by norm_num)) (by positivity)).trans_eq ?_
    ring
  have hpoly := paramLearningTerm_le_polynomial (ε := ε) (Δ := Δ) (γ := γ) hε hΔ hγ
  rw [paramLearnOverheadTerm_def, paramLearnPolyOverheadTerm_def]
  change 4 * exploreQueueUniformBound Pobs π θ₀ θ ε Dmax r / (ε * Δ) + 1 +
      4 / (1 - Real.exp (-ε ^ 2 * Δ ^ 2 / (8 * γ))) ^ 2 ≤
    8 * γ₀ * (2 * γ₀ / (ε ^ 2 * D₀ ^ 2) + 1) / (ε ^ 2 * D₀ * Δ) + 1 +
      16 * (16 * γ / (ε ^ 2 * Δ ^ 2) + 1) ^ 2
  linarith

private lemma learnTerm_le_paramLearnOverheadTerm {Θ : Type v} {A X : Type u}
    [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] [MeasurableSpace X]
    {Pobs : Θ → A → Measure X} [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (G : EpsGreedyDetector Θ A X) {θ₀ θStar θ : Θ} {Dmax r : ℝ}
    (hSep : IsSeparableChangeSet Pobs θ₀ G.Θ₁) (hKL : HasBoundedMarginalKL Pobs θ₀ G.Θ₁ Dmax)
    (hLLR : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r) (hStar : θStar ∈ G.Θ₁)
    (hπ : ∀ a : A, G.π a ≠ 0) (hθ : θ ∈ G.Θ₁) (hne : G.optAction θ ≠ G.optAction θStar)
    (hobs : ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x)
    (hε0 : 0 < G.ε) (ν : ℕ) :
    4 * (∫ ω, exploreQueue G θ (ν - 1) ω ∂noChangeMeasure Pobs θ₀ G.toDetector) /
        (G.ε * paramGap Pobs G.π θ₀ θStar θ) +
      (noChangeMeasure Pobs θ₀ G.toDetector).real {ω | 0 < exploreQueue G θ (ν - 1) ω} +
      4 / (1 - Real.exp (-G.ε ^ 2 * (paramGap Pobs G.π θ₀ θStar θ) ^ 2 /
        (8 * (r + 2 * Dmax ^ 2)))) ^ 2 ≤
      paramLearnOverheadTerm Pobs G.π θ₀ θStar θ G.ε Dmax r := by
  have hΔ := paramGap_pos_of_fullSupport hSep hKL hπ hStar hθ (fun heq ↦ hne (heq ▸ rfl))
  have hq := (integral_exploreQueue_noChangeMeasure_le_of_fullSupport G hSep hKL hLLR hπ hθ hobs
    hε0 (ν - 1)).trans_eq (exploreQueueUniformBound_def Pobs G.π θ₀ θ G.ε Dmax r).symm
  have hp1 : (noChangeMeasure Pobs θ₀ G.toDetector).real
      {ω | 0 < exploreQueue G θ (ν - 1) ω} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  have hdiv := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 4)) (mul_pos hε0 hΔ).le
  rw [paramLearnOverheadTerm_def]
  linarith

/-- Uniform-in-`ν` non-asymptotic expected excess detection delay bound for any full-support
`EpsGreedyDetector`. -/
theorem EpsGreedyDetector.integral_excessDelay_le_uniform_of_fullSupport {Θ : Type v}
    {A X : Type u} [MeasurableSpace A] [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]
    [Nonempty A] [MeasurableSpace X] {Pobs : Θ → A → Measure X}
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (G : EpsGreedyDetector Θ A X) {θ₀ θStar : Θ}
    {Dmax r : ℝ} (hSep : IsSeparableChangeSet Pobs θ₀ G.Θ₁)
    (hKL : HasBoundedMarginalKL Pobs θ₀ G.Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r)
    (hStar : θStar ∈ G.Θ₁) (haStar : IsMostInformativeAction Pobs θ₀ θStar (G.optAction θStar))
    (hπ : ∀ a : A, G.π a ≠ 0)
    (hobs : ∀ θ ∈ G.Θ₁, ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x)
    (hε0 : 0 < G.ε) (hε1 : G.ε < 1) {ν : ℕ} (hν : 1 ≤ ν) :
    (∫ ω, ((excessDelay G.toDetector ν ω).untopA : ℝ)
        ∂(changeMeasure Pobs θ₀ G.toDetector ν θStar)) ≤
      8 * Real.log G.β / ((1 - G.ε) * maxMarginalKLReal Pobs θStar θ₀) + 2 +
        1 / (1 - Real.exp (-(1 - G.ε) ^ 2 / 4)) +
        1 / (1 - Real.exp (-(1 - G.ε) * (maxMarginalKLReal Pobs θStar θ₀) ^ 2 / (32 * r))) +
        ∑ θ ∈ G.Θ₁ with G.optAction θ ≠ G.optAction θStar,
          paramLearnOverheadTerm Pobs G.π θ₀ θStar θ G.ε Dmax r := by
  refine (G.integral_excessDelay_le_of_fullSupport hSep hKL hLLR hStar haStar hπ hobs hε0 hε1
    hν).trans (add_le_add le_rfl (Finset.sum_le_sum fun θ hθf ↦ ?_))
  obtain ⟨hθ, hne⟩ := Finset.mem_filter.mp hθf
  exact learnTerm_le_paramLearnOverheadTerm G hSep hKL hLLR hStar hπ hθ hne (hobs θ hθ) hε0 ν

/-- Simultaneous `(m, α)` false-alarm admissibility, uniform-in-`ν` non-asymptotic detection
delay upper bound, and explicit $O(\epsilon^{-4} \Delta_\theta^{-4})$ polynomial
learning-overhead guarantee for `mkEpsGreedyLLR` under full-support exploration. -/
theorem epsGreedy_theorem3_uniform_of_fullSupport {Θ : Type v} {A X : Type u}
    [MeasurableSpace A] [Fintype A] [DecidableEq A] [MeasurableSingletonClass A] [Nonempty A]
    [MeasurableSpace X] (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    {θ₀ θStar : Θ} {Θ₁ : Finset Θ} (hΘ₁ : Θ₁.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {β : ℝ} (hβ : 1 ≤ β) (π : PMF A) (hπ : ∀ a : A, π a ≠ 0) {Dmax r : ℝ}
    (hSep : IsSeparableChangeSet Pobs θ₀ Θ₁) (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax)
    (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r) (hStar : θStar ∈ Θ₁) :
    let G := mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π
    (∀ {m : ℕ} {α : ℝ}, 0 < α → ((m : ℝ) * (Θ₁.card : ℝ)) / α ≤ β →
      IsFalseAlarmAdmissible Pobs θ₀ G.toDetector m α) ∧
    (∀ {ν : ℕ}, 1 ≤ ν →
      (∫ ω, ((excessDelay G.toDetector ν ω).untopA : ℝ)
          ∂(changeMeasure Pobs θ₀ G.toDetector ν θStar)) ≤
        8 * Real.log β / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) + 2 +
          1 / (1 - Real.exp (-(1 - ε) ^ 2 / 4)) +
          1 / (1 - Real.exp (-(1 - ε) * (maxMarginalKLReal Pobs θStar θ₀) ^ 2 / (32 * r))) +
          ∑ θ ∈ Θ₁ with G.optAction θ ≠ G.optAction θStar,
            paramLearnOverheadTerm Pobs π θ₀ θStar θ ε Dmax r) ∧
    (∀ {ν : ℕ}, 1 ≤ ν →
      (∫ ω, ((excessDelay G.toDetector ν ω).untopA : ℝ)
          ∂(changeMeasure Pobs θ₀ G.toDetector ν θStar)) ≤
        8 * Real.log β / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) + 2 +
          1 / (1 - Real.exp (-(1 - ε) ^ 2 / 4)) +
          1 / (1 - Real.exp (-(1 - ε) * (maxMarginalKLReal Pobs θStar θ₀) ^ 2 / (32 * r))) +
          ∑ θ ∈ Θ₁ with G.optAction θ ≠ G.optAction θStar,
            paramLearnPolyOverheadTerm Pobs π θ₀ θStar θ ε Dmax r) := by
  let G := mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π
  have haStar := mkEpsGreedyLLR_isMostInformativeAction Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π θStar
  have hobs : ∀ θ ∈ G.Θ₁, ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x :=
    fun θ _ x a ↦ mkEpsGreedyLLR_obsFun Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π θ x a
  have hr : 0 < r := (hasSubgaussianLLR_iff.mp hLLR).1
  have hSepG : IsSeparableChangeSet Pobs θ₀ G.Θ₁ := by rw [mkEpsGreedyLLR_Θ₁]; exact hSep
  have hKLG : HasBoundedMarginalKL Pobs θ₀ G.Θ₁ Dmax := by rw [mkEpsGreedyLLR_Θ₁]; exact hKL
  have hLLRG : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r := by rw [mkEpsGreedyLLR_Θ₁]; exact hLLR
  have hStarG : θStar ∈ G.Θ₁ := by rw [mkEpsGreedyLLR_Θ₁]; exact hStar
  have hπG : ∀ a : A, G.π a ≠ 0 := by rw [mkEpsGreedyLLR_π]; exact hπ
  have hε0G : 0 < G.ε := by rw [mkEpsGreedyLLR_ε]; exact hε0
  have hε1G : G.ε < 1 := by rw [mkEpsGreedyLLR_ε]; exact hε1
  have huni : ∀ {ν : ℕ}, 1 ≤ ν →
      (∫ ω, ((excessDelay G.toDetector ν ω).untopA : ℝ)
          ∂(changeMeasure Pobs θ₀ G.toDetector ν θStar)) ≤
        8 * Real.log β / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) + 2 +
          1 / (1 - Real.exp (-(1 - ε) ^ 2 / 4)) +
          1 / (1 - Real.exp (-(1 - ε) * (maxMarginalKLReal Pobs θStar θ₀) ^ 2 / (32 * r))) +
          ∑ θ ∈ Θ₁ with G.optAction θ ≠ G.optAction θStar,
            paramLearnOverheadTerm Pobs π θ₀ θStar θ ε Dmax r := fun hν ↦ by
    have h := G.integral_excessDelay_le_uniform_of_fullSupport hSepG hKLG hLLRG hStarG haStar
      hπG hobs hε0G hε1G hν
    rw [mkEpsGreedyLLR_ε, mkEpsGreedyLLR_β, mkEpsGreedyLLR_Θ₁, mkEpsGreedyLLR_π] at h
    exact h
  refine ⟨fun {m α} hα hβ_ge ↦ ?_, huni, fun hν ↦ ?_⟩
  · refine G.isFalseAlarmAdmissible hLLRG hobs hα ?_
    rw [mkEpsGreedyLLR_Θ₁, mkEpsGreedyLLR_β]
    exact hβ_ge
  refine (huni hν).trans (add_le_add le_rfl (Finset.sum_le_sum fun θ hθf ↦ ?_))
  obtain ⟨hθ, hne⟩ := Finset.mem_filter.mp hθf
  exact paramLearnOverheadTerm_le_poly hε0 hr
    (avgExploreKL_noChange_pos_of_fullSupport hSep hKL hπ hθ)
    (paramGap_pos_of_fullSupport hSep hKL hπ hStar hθ (fun heq ↦ hne (heq ▸ rfl)))

end UniformTheorem3

/-! ### Theorem 1 asymptotic minimax optimality sandwich (`bqcd_arxiv.tex:222-225`) -/

section Theorem1Minimax

/-- Universal asymptotic excess detection delay lower bound (Lebesgue `ℝ≥0∞` form) for any
causal detector family eventually in `𝒟_{m(α), α}` whenever `m(α) / log(1 / α) → ∞` as
`α → 0⁺`. -/
theorem theorem1_universal_lower_bound_lintegral {Θ : Type v} {V A X : Type u}
    [MeasurableSpace V] [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace X] (Pobs : Θ → A → Measure X)
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (θ₀ : Θ) {ν : ℕ} (hν : 1 ≤ ν) (θStar : Θ)
    {m : ℝ → ℕ} (hm : Tendsto (fun α : ℝ ↦ (m α : ℝ) / Real.log (1 / α)) (𝓝[>] 0) atTop)
    {D : ℝ → BanditChangeDetector V A X}
    (hfa : ∀ᶠ α : ℝ in 𝓝[>] 0, IsFalseAlarmAdmissible Pobs θ₀ (D α) (m α) α) :
    (maxMarginalKL Pobs θStar θ₀)⁻¹ ≤
      Filter.liminf
        (fun α : ℝ ↦
          (∫⁻ ω, ENat.toENNReal (excessDelay (D α) ν ω)
            ∂(changeMeasure Pobs θ₀ (D α) ν θStar)) /
            ENNReal.ofReal (Real.log (1 / α)))
        (𝓝[>] 0) :=
  asymptotic_detection_delay_lower_bound_lintegral Pobs θ₀ hν θStar hm hfa

/-- Universal asymptotic excess detection delay lower bound (real-valued Bochner expectation
form) under finite positive `maxMarginalKLReal Pobs θStar θ₀`. -/
theorem theorem1_universal_lower_bound {Θ : Type v} {V A X : Type u}
    [MeasurableSpace V] [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace X] (Pobs : Θ → A → Measure X)
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (θ₀ : Θ) {ν : ℕ} (hν : 1 ≤ ν) (θStar : Θ)
    (hkl_pos : 0 < maxMarginalKLReal Pobs θStar θ₀)
    (hkl_fin : maxMarginalKL Pobs θStar θ₀ ≠ ⊤)
    {m : ℝ → ℕ} (hm : Tendsto (fun α : ℝ ↦ (m α : ℝ) / Real.log (1 / α)) (𝓝[>] 0) atTop)
    {D : ℝ → BanditChangeDetector V A X}
    (hfa : ∀ᶠ α : ℝ in 𝓝[>] 0, IsFalseAlarmAdmissible Pobs θ₀ (D α) (m α) α)
    (hfin : ∀ᶠ α : ℝ in 𝓝[>] 0,
      changeMeasure Pobs θ₀ (D α) ν θStar {ω | stoppingTime (D α) ω = ⊤} = 0)
    (hint : ∀ᶠ α : ℝ in 𝓝[>] 0,
      Integrable (fun ω ↦ ((excessDelay (D α) ν ω).untopA : ℝ))
        (changeMeasure Pobs θ₀ (D α) ν θStar))
    (hcobdd : IsCoboundedUnder (· ≥ ·) (𝓝[>] 0)
      (fun α : ℝ ↦
        (∫ ω, ((excessDelay (D α) ν ω).untopA : ℝ)
          ∂(changeMeasure Pobs θ₀ (D α) ν θStar)) / Real.log (1 / α))) :
    1 / maxMarginalKLReal Pobs θStar θ₀ ≤
      Filter.liminf
        (fun α : ℝ ↦
          (∫ ω, ((excessDelay (D α) ν ω).untopA : ℝ)
            ∂(changeMeasure Pobs θ₀ (D α) ν θStar)) / Real.log (1 / α))
        (𝓝[>] 0) :=
  asymptotic_detection_delay_lower_bound Pobs θ₀ hν θStar hkl_pos hkl_fin hm hfa hfin hint hcobdd

/-- Asymptotic minimax optimality sandwich for `mkEpsGreedyLLR` over general admissible window
sequences `m : ℝ → ℕ` satisfying `1 ≤ᶠ m`, `m(α) / log(1 / α) → ∞`, and
`log m(α) / log(1 / α) → 0` as `α → 0⁺`: combines eventual `(m(α), α)` admissibility, a.s.
finiteness and integrability, the universal lower bound over all admissible families, and the
two-sided `1 / max_a D ≤ liminf ≤ limsup ≤ 8 / ((1 - ε) * max_a D)` sandwich (in both
real-valued Bochner form and `ℝ≥0∞` Lebesgue form). -/
theorem theorem1_epsGreedy_minimax_sandwich {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace X]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    {θ₀ θStar : Θ} {Θ₁ : Finset Θ} (hΘ₁ : Θ₁.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (π : PMF A) {Dmax r : ℝ} (hSep : IsSeparableChangeSet Pobs θ₀ Θ₁)
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    (hStar : θStar ∈ Θ₁)
    (hπStar :
      π ((mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le 1 le_rfl π).optAction θStar) ≠ 0)
    (hExp : ∀ θ ∈ Θ₁,
      (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le 1 le_rfl π).optAction θ ≠
        (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le 1 le_rfl π).optAction θStar →
      0 < avgExploreKL Pobs π θStar θ)
    {ν : ℕ} (hν : 1 ≤ ν)
    {m : ℝ → ℕ} (hm1 : ∀ᶠ α : ℝ in 𝓝[>] 0, 1 ≤ m α)
    (hm_div : Tendsto (fun α : ℝ ↦ (m α : ℝ) / Real.log (1 / α)) (𝓝[>] 0) atTop)
    (hm_log : Tendsto (fun α : ℝ ↦ Real.log (m α : ℝ) / Real.log (1 / α)) (𝓝[>] 0) (𝓝 0)) :
    let G : ℝ → EpsGreedyDetector Θ A X := fun α ↦
      mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le
        (max 1 (((m α : ℝ) * (Θ₁.card : ℝ)) / α)) (le_max_left _ _) π
    let f : ℝ → ℝ := fun α ↦
      (∫ ω, ((excessDelay (G α).toDetector ν ω).untopA : ℝ)
        ∂(changeMeasure Pobs θ₀ (G α).toDetector ν θStar)) / Real.log (1 / α)
    let g : ℝ → ℝ≥0∞ := fun α ↦
      (∫⁻ ω, ENat.toENNReal (excessDelay (G α).toDetector ν ω)
        ∂(changeMeasure Pobs θ₀ (G α).toDetector ν θStar)) / ENNReal.ofReal (Real.log (1 / α))
    (∀ᶠ α : ℝ in 𝓝[>] 0, IsFalseAlarmAdmissible Pobs θ₀ (G α).toDetector (m α) α) ∧
    (∀ α : ℝ,
      changeMeasure Pobs θ₀ (G α).toDetector ν θStar {ω | stoppingTime (G α).toDetector ω = ⊤} =
          0 ∧
        Integrable (fun ω ↦ ((excessDelay (G α).toDetector ν ω).untopA : ℝ))
          (changeMeasure Pobs θ₀ (G α).toDetector ν θStar)) ∧
    1 / maxMarginalKLReal Pobs θStar θ₀ ≤ Filter.liminf f (𝓝[>] 0) ∧
    Filter.liminf f (𝓝[>] 0) ≤ Filter.limsup f (𝓝[>] 0) ∧
    Filter.limsup f (𝓝[>] 0) ≤ 8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) ∧
    (maxMarginalKL Pobs θStar θ₀)⁻¹ ≤ Filter.liminf g (𝓝[>] 0) ∧
    Filter.liminf g (𝓝[>] 0) ≤ Filter.limsup g (𝓝[>] 0) ∧
    Filter.limsup g (𝓝[>] 0) ≤
      ENNReal.ofReal (8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀)) := by
  intro G f g
  have hfin_max := hLLR.maxMarginalKL_ne_top (Set.mem_insert_of_mem _ hStar) (Set.mem_insert θ₀ _)
  have hkl_pos : 0 < maxMarginalKLReal Pobs θStar θ₀ :=
    maxMarginalKLReal_pos_of_isSeparableChangeSet hSep hfin_max hStar
  have hfa :=
    epsGreedy_isFalseAlarmAdmissible_eventually Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le π hLLR m
  have hfi : ∀ α : ℝ,
      changeMeasure Pobs θ₀ (G α).toDetector ν θStar {ω | stoppingTime (G α).toDetector ω = ⊤} =
          0 ∧
        Integrable (fun ω ↦ ((excessDelay (G α).toDetector ν ω).untopA : ℝ))
          (changeMeasure Pobs θ₀ (G α).toDetector ν θStar) := fun α ↦ by
    let β := max 1 (((m α : ℝ) * (Θ₁.card : ℝ)) / α)
    let hβ : 1 ≤ β := le_max_left _ _
    have hπStar' :
        π ((mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π).optAction θStar) ≠ 0 := by
      simpa only [mkEpsGreedyLLR_optAction] using hπStar
    have hExp' : ∀ θ ∈ Θ₁,
        (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π).optAction θ ≠
          (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π).optAction θStar →
        0 < avgExploreKL Pobs π θStar θ := fun θ hθ hne ↦ by
      refine hExp θ hθ ?_
      simpa only [mkEpsGreedyLLR_optAction] using hne
    exact mkEpsGreedyLLR_stoppingTime_eq_top_and_integrable Pobs hΘ₁ hε0 hε1
      hβ π hSep hKL hLLR hStar hπStar' hExp' hν
  have hlog_top : Tendsto (fun α : ℝ ↦ Real.log (1 / α)) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, one_div] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) f :=
    Filter.isBoundedUnder_of_eventually_le
      (epsGreedy_delay_div_log_eventually_le Pobs hΘ₁ hε0 hε1 π hSep hKL hLLR hStar hπStar hExp
        hν hm1 hm_log zero_lt_one)
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] 0) f := by
    refine Filter.isBoundedUnder_of_eventually_ge (a := (0 : ℝ)) ?_
    filter_upwards [hlog_top.eventually_ge_atTop 1] with α hlog1
    exact div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (by linarith)
  have hlow := asymptotic_detection_delay_lower_bound Pobs θ₀ hν θStar hkl_pos hfin_max hm_div
    hfa (Filter.Eventually.of_forall fun α ↦ (hfi α).1)
    (Filter.Eventually.of_forall fun α ↦ (hfi α).2) hbdd_le.isCoboundedUnder_ge
  have hup := epsGreedy_limsup_delay_div_log_le Pobs hΘ₁ hε0 hε1 π hSep hKL hLLR hStar hπStar hExp
    hν hm1 hm_log
  have hmid : Filter.liminf f (𝓝[>] 0) ≤ Filter.limsup f (𝓝[>] 0) :=
    Filter.liminf_le_limsup hbdd_le hbdd_ge
  have hglow := asymptotic_detection_delay_lower_bound_lintegral Pobs θ₀ hν θStar hm_div hfa
  have hgmid : Filter.liminf g (𝓝[>] 0) ≤ Filter.limsup g (𝓝[>] 0) :=
    Filter.liminf_le_limsup
  have hgup : Filter.limsup g (𝓝[>] 0) ≤
      ENNReal.ofReal (8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀)) := by
    have hstep : ∀ n : ℕ, Filter.limsup g (𝓝[>] 0) ≤
        ENNReal.ofReal (8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) + 1 / ((n : ℝ) + 1)) := by
      intro n
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      have hev := epsGreedy_delay_div_log_eventually_le Pobs hΘ₁ hε0 hε1 π hSep hKL hLLR hStar
        hπStar hExp hν hm1 hm_log (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
      filter_upwards [hev, hlog_top.eventually_gt_atTop 0] with α hα hlog_pos
      dsimp only [g]
      rw [lintegral_toENNReal_excessDelay_eq_ofReal_integral (hfi α).1 (hfi α).2,
        ← ENNReal.ofReal_div_of_pos hlog_pos]
      exact ENNReal.ofReal_le_ofReal hα
    have hlim : Tendsto
        (fun n : ℕ ↦
          ENNReal.ofReal (8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) + 1 / ((n : ℝ) + 1)))
        atTop (𝓝 (ENNReal.ofReal (8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) + 0))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa only [add_zero] using ge_of_tendsto hlim (Filter.Eventually.of_forall hstep)
  exact ⟨hfa, hfi, hlow, hmid, hup, hglow, hgmid, hgup⟩

/-- Full-support exploration specialization of `theorem1_epsGreedy_minimax_sandwich`. -/
theorem theorem1_epsGreedy_minimax_sandwich_of_fullSupport {Θ : Type v} {A X : Type u}
    [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace X]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    {θ₀ θStar : Θ} {Θ₁ : Finset Θ} (hΘ₁ : Θ₁.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (π : PMF A) {Dmax r : ℝ} (hSep : IsSeparableChangeSet Pobs θ₀ Θ₁)
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    (hStar : θStar ∈ Θ₁) (hπ : ∀ a : A, π a ≠ 0) {ν : ℕ} (hν : 1 ≤ ν)
    {m : ℝ → ℕ} (hm1 : ∀ᶠ α : ℝ in 𝓝[>] 0, 1 ≤ m α)
    (hm_div : Tendsto (fun α : ℝ ↦ (m α : ℝ) / Real.log (1 / α)) (𝓝[>] 0) atTop)
    (hm_log : Tendsto (fun α : ℝ ↦ Real.log (m α : ℝ) / Real.log (1 / α)) (𝓝[>] 0) (𝓝 0)) :
    let G : ℝ → EpsGreedyDetector Θ A X := fun α ↦
      mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le
        (max 1 (((m α : ℝ) * (Θ₁.card : ℝ)) / α)) (le_max_left _ _) π
    let f : ℝ → ℝ := fun α ↦
      (∫ ω, ((excessDelay (G α).toDetector ν ω).untopA : ℝ)
        ∂(changeMeasure Pobs θ₀ (G α).toDetector ν θStar)) / Real.log (1 / α)
    let g : ℝ → ℝ≥0∞ := fun α ↦
      (∫⁻ ω, ENat.toENNReal (excessDelay (G α).toDetector ν ω)
        ∂(changeMeasure Pobs θ₀ (G α).toDetector ν θStar)) / ENNReal.ofReal (Real.log (1 / α))
    (∀ᶠ α : ℝ in 𝓝[>] 0, IsFalseAlarmAdmissible Pobs θ₀ (G α).toDetector (m α) α) ∧
    (∀ α : ℝ,
      changeMeasure Pobs θ₀ (G α).toDetector ν θStar {ω | stoppingTime (G α).toDetector ω = ⊤} =
          0 ∧
        Integrable (fun ω ↦ ((excessDelay (G α).toDetector ν ω).untopA : ℝ))
          (changeMeasure Pobs θ₀ (G α).toDetector ν θStar)) ∧
    1 / maxMarginalKLReal Pobs θStar θ₀ ≤ Filter.liminf f (𝓝[>] 0) ∧
    Filter.liminf f (𝓝[>] 0) ≤ Filter.limsup f (𝓝[>] 0) ∧
    Filter.limsup f (𝓝[>] 0) ≤ 8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) ∧
    (maxMarginalKL Pobs θStar θ₀)⁻¹ ≤ Filter.liminf g (𝓝[>] 0) ∧
    Filter.liminf g (𝓝[>] 0) ≤ Filter.limsup g (𝓝[>] 0) ∧
    Filter.limsup g (𝓝[>] 0) ≤
      ENNReal.ofReal (8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀)) := by
  refine theorem1_epsGreedy_minimax_sandwich Pobs hΘ₁ hε0 hε1 π hSep hKL hLLR hStar (hπ _)
    (fun θ hθ hne ↦ ?_) hν hm1 hm_div hm_log
  have hgap := paramGap_pos_of_fullSupport hSep hKL hπ hStar hθ (fun heq ↦ hne (heq ▸ rfl))
  rw [paramGap_eq_half_min] at hgap
  exact lt_of_lt_of_le (by linarith) (min_le_right _ _)

/-- Concrete `logSqWindow` specialization of asymptotic minimax optimality, where
`m(α) = max(1, ⌈(log(1 / α))^2⌉)` automatically satisfies `m(α) / log(1 / α) → ∞` and
`log m(α) / log(1 / α) → 0`. -/
theorem theorem1_minimax_optimality_logSqWindow {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace X]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    {θ₀ θStar : Θ} {Θ₁ : Finset Θ} (hΘ₁ : Θ₁.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (π : PMF A) {Dmax r : ℝ} (hSep : IsSeparableChangeSet Pobs θ₀ Θ₁)
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    (hStar : θStar ∈ Θ₁)
    (hπStar :
      π ((mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le 1 le_rfl π).optAction θStar) ≠ 0)
    (hExp : ∀ θ ∈ Θ₁,
      (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le 1 le_rfl π).optAction θ ≠
        (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le 1 le_rfl π).optAction θStar →
      0 < avgExploreKL Pobs π θStar θ)
    {ν : ℕ} (hν : 1 ≤ ν) :
    let G : ℝ → EpsGreedyDetector Θ A X := fun α ↦
      mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le
        (max 1 (((logSqWindow α : ℝ) * (Θ₁.card : ℝ)) / α)) (le_max_left _ _) π
    let f : ℝ → ℝ := fun α ↦
      (∫ ω, ((excessDelay (G α).toDetector ν ω).untopA : ℝ)
        ∂(changeMeasure Pobs θ₀ (G α).toDetector ν θStar)) / Real.log (1 / α)
    (∀ᶠ α : ℝ in 𝓝[>] 0, IsFalseAlarmAdmissible Pobs θ₀ (G α).toDetector (logSqWindow α) α) ∧
    (∀ α : ℝ,
      changeMeasure Pobs θ₀ (G α).toDetector ν θStar
          {ω | stoppingTime (G α).toDetector ω = ⊤} = 0 ∧
        Integrable (fun ω ↦ ((excessDelay (G α).toDetector ν ω).untopA : ℝ))
          (changeMeasure Pobs θ₀ (G α).toDetector ν θStar)) ∧
    1 / maxMarginalKLReal Pobs θStar θ₀ ≤ Filter.liminf f (𝓝[>] 0) ∧
    Filter.liminf f (𝓝[>] 0) ≤ Filter.limsup f (𝓝[>] 0) ∧
    Filter.limsup f (𝓝[>] 0) ≤ 8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) := by
  have h := theorem1_epsGreedy_minimax_sandwich Pobs hΘ₁ hε0 hε1 π hSep hKL hLLR hStar hπStar
    hExp hν (Filter.Eventually.of_forall one_le_logSqWindow) tendsto_logSqWindow_div_log_atTop
    tendsto_log_logSqWindow_div_log_zero
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- Full-support exploration specialization of `theorem1_minimax_optimality_logSqWindow`. -/
theorem theorem1_minimax_optimality_logSqWindow_of_fullSupport {Θ : Type v} {A X : Type u}
    [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace X]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    {θ₀ θStar : Θ} {Θ₁ : Finset Θ} (hΘ₁ : Θ₁.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (π : PMF A) {Dmax r : ℝ} (hSep : IsSeparableChangeSet Pobs θ₀ Θ₁)
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    (hStar : θStar ∈ Θ₁) (hπ : ∀ a : A, π a ≠ 0) {ν : ℕ} (hν : 1 ≤ ν) :
    let G : ℝ → EpsGreedyDetector Θ A X := fun α ↦
      mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le
        (max 1 (((logSqWindow α : ℝ) * (Θ₁.card : ℝ)) / α)) (le_max_left _ _) π
    let f : ℝ → ℝ := fun α ↦
      (∫ ω, ((excessDelay (G α).toDetector ν ω).untopA : ℝ)
        ∂(changeMeasure Pobs θ₀ (G α).toDetector ν θStar)) / Real.log (1 / α)
    (∀ᶠ α : ℝ in 𝓝[>] 0, IsFalseAlarmAdmissible Pobs θ₀ (G α).toDetector (logSqWindow α) α) ∧
    (∀ α : ℝ,
      changeMeasure Pobs θ₀ (G α).toDetector ν θStar
          {ω | stoppingTime (G α).toDetector ω = ⊤} = 0 ∧
        Integrable (fun ω ↦ ((excessDelay (G α).toDetector ν ω).untopA : ℝ))
          (changeMeasure Pobs θ₀ (G α).toDetector ν θStar)) ∧
    1 / maxMarginalKLReal Pobs θStar θ₀ ≤ Filter.liminf f (𝓝[>] 0) ∧
    Filter.liminf f (𝓝[>] 0) ≤ Filter.limsup f (𝓝[>] 0) ∧
    Filter.limsup f (𝓝[>] 0) ≤ 8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) := by
  refine theorem1_minimax_optimality_logSqWindow Pobs hΘ₁ hε0 hε1 π hSep hKL hLLR hStar (hπ _)
    (fun θ hθ hne ↦ ?_) hν
  have hgap := paramGap_pos_of_fullSupport hSep hKL hπ hStar hθ (fun heq ↦ hne (heq ▸ rfl))
  rw [paramGap_eq_half_min] at hgap
  exact lt_of_lt_of_le (by linarith) (min_le_right _ _)

end Theorem1Minimax

/-! ### Joint non-vacuity and explicit sparse Gaussian scaling (`bqcd_arxiv.tex:648`) -/

section SparseGaussianJointWitness

/-- Pre-change average exploration KL divergence `avgExploreKL` between `0` and
`sparseParam d δ j` under `uniformExplorePMF d` equals `δ ^ 2 / (2 * d)`. -/
theorem avgExploreKL_zero_sparseGaussianObs {d : ℕ} [NeZero d] (δ : ℝ) (j : Fin d) :
    avgExploreKL (sparseGaussianObs d) (uniformExplorePMF d) 0 (sparseParam d δ j) =
      δ ^ 2 / (2 * (d : ℝ)) := by
  rw [avgExploreKL_def]
  simp_rw [toReal_uniformExplorePMF_apply, marginalKLReal_def, sparseGaussianObs_def,
    ← marginalKLReal_def, marginalKLReal_gaussianActionObs one_ne_zero, zero_sub, inner_neg_right,
    neg_sq, inner_coordActVec, sparseParam_ofLp]
  have hpt : ∀ a : Fin d, (d : ℝ)⁻¹ * ((if a = j then δ else 0) ^ 2 / (2 * (1 : ℝ≥0) : ℝ)) =
      if a = j then (d : ℝ)⁻¹ * (δ ^ 2 / 2) else 0 := fun a ↦ by
    by_cases ha : a = j <;> simp [ha]
  simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ]; simp; ring

/-- Explicit closed-form per-competitor polynomial learning overhead term on the sparse coordinate
Gaussian sensing model (`bqcd_arxiv.tex:648`). -/
noncomputable def sparseGaussianOverheadTerm (d : ℕ) (δ ε : ℝ) : ℝ :=
  8 * (δ ^ 2 + δ ^ 4 / 4) *
        (2 * (δ ^ 2 + δ ^ 4 / 4) / (ε ^ 2 * (δ ^ 2 / (2 * (d : ℝ))) ^ 2) + 1) /
      (ε ^ 2 * (δ ^ 2 / (2 * (d : ℝ))) * (δ ^ 2 / (4 * (d : ℝ)))) +
    1 +
    16 * (16 * (δ ^ 2 + δ ^ 4 / 2) / (ε ^ 2 * (δ ^ 2 / (4 * (d : ℝ))) ^ 2) + 1) ^ 2

theorem sparseGaussianOverheadTerm_def (d : ℕ) (δ ε : ℝ) :
    sparseGaussianOverheadTerm d δ ε =
      8 * (δ ^ 2 + δ ^ 4 / 4) *
            (2 * (δ ^ 2 + δ ^ 4 / 4) / (ε ^ 2 * (δ ^ 2 / (2 * (d : ℝ))) ^ 2) + 1) /
          (ε ^ 2 * (δ ^ 2 / (2 * (d : ℝ))) * (δ ^ 2 / (4 * (d : ℝ)))) +
        1 +
        16 * (16 * (δ ^ 2 + δ ^ 4 / 2) / (ε ^ 2 * (δ ^ 2 / (4 * (d : ℝ))) ^ 2) + 1) ^ 2 := by
  rw [sparseGaussianOverheadTerm]

theorem sparseGaussianOverheadTerm_nonneg {d : ℕ} (δ ε : ℝ) :
    0 ≤ sparseGaussianOverheadTerm d δ ε := by
  rw [sparseGaussianOverheadTerm_def]
  positivity

/-- Joint non-vacuity and explicit sparse linear Gaussian witness verifying all standing
assumptions, simultaneous false-alarm admissibility and uniform-in-`ν` detection delay with
explicit `O(d^5 / (ε^4 δ^8))` overhead, the full asymptotic minimax sandwich on `logSqWindow`,
and the factor-`d` adaptivity gain over `nonAdaptiveUniformObs` for every `d ≥ 2`, `δ ≠ 0`,
`iStar : Fin d`, `ε ∈ (0, 1)`, `β ≥ 1`, and `ν ≥ 1`. -/
theorem sparseGaussian_theorem1_and_theorem3_witness {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : δ ≠ 0)
    (iStar : Fin d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {ν : ℕ} (hν : 1 ≤ ν) :
    let instNeZero : NeZero d := ⟨by omega⟩
    let Pobs := sparseGaussianObs d
    let θ₀ : EuclideanSpace ℝ (Fin d) := 0
    let Θ₁ := sparseChangeSet d δ
    let hΘ₁ := sparseChangeSet_nonempty (d := d) δ
    let θStar := sparseParam d δ iStar
    let π := uniformExplorePMF d
    let G_beta : ℝ → EpsGreedyDetector (EuclideanSpace ℝ (Fin d)) (Fin d) ℝ := fun β ↦
      mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le (max 1 β) (le_max_left _ _) π
    let G_asym : ℝ → EpsGreedyDetector (EuclideanSpace ℝ (Fin d)) (Fin d) ℝ := fun α ↦
      mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le
        (max 1 (((logSqWindow α : ℝ) * (Θ₁.card : ℝ)) / α)) (le_max_left _ _) π
    let f : ℝ → ℝ := fun α ↦
      (∫ ω, ((excessDelay (G_asym α).toDetector ν ω).untopA : ℝ)
        ∂(changeMeasure Pobs θ₀ (G_asym α).toDetector ν θStar)) / Real.log (1 / α)
    IsSeparableChangeSet Pobs θ₀ Θ₁ ∧
    HasBoundedMarginalKL Pobs θ₀ Θ₁ (δ ^ 2 / 2) ∧
    HasSubgaussianLLR Pobs θ₀ Θ₁ (δ ^ 2) ∧
    (∀ a : Fin d, π a ≠ 0) ∧
    maxMarginalKLReal Pobs θStar θ₀ = δ ^ 2 / 2 ∧
    maxMarginalKLReal Pobs θStar θ₀ =
      (d : ℝ) * maxMarginalKLReal (nonAdaptiveUniformObs d) θStar 0 ∧
    (∀ {β : ℝ}, 1 ≤ β → ∀ {m : ℕ} {α : ℝ}, 0 < α → ((m : ℝ) * (d : ℝ)) / α ≤ β →
      IsFalseAlarmAdmissible Pobs θ₀ (G_beta β).toDetector m α) ∧
    (∀ {β : ℝ}, 1 ≤ β →
      (∫ ω, ((excessDelay (G_beta β).toDetector ν ω).untopA : ℝ)
          ∂(changeMeasure Pobs θ₀ (G_beta β).toDetector ν θStar)) ≤
        16 * Real.log β / ((1 - ε) * δ ^ 2) + 2 +
          1 / (1 - Real.exp (-(1 - ε) ^ 2 / 4)) +
          1 / (1 - Real.exp (-(1 - ε) * δ ^ 2 / 128)) +
          ((d - 1 : ℕ) : ℝ) * sparseGaussianOverheadTerm d δ ε) ∧
    (∀ᶠ α : ℝ in 𝓝[>] 0,
      IsFalseAlarmAdmissible Pobs θ₀ (G_asym α).toDetector (logSqWindow α) α) ∧
    2 / δ ^ 2 ≤ Filter.liminf f (𝓝[>] 0) ∧
    Filter.liminf f (𝓝[>] 0) ≤ Filter.limsup f (𝓝[>] 0) ∧
    Filter.limsup f (𝓝[>] 0) ≤ 16 / ((1 - ε) * δ ^ 2) := by
  let instNeZero : NeZero d := ⟨by omega⟩
  obtain ⟨hSep, hKL, hLLR⟩ := sparseGaussianObs_assumptions (d := d) hδ
  have hStar : sparseParam d δ iStar ∈ sparseChangeSet d δ :=
    mem_sparseChangeSet_iff.mpr ⟨iStar, rfl⟩
  have hπ : ∀ a : Fin d, uniformExplorePMF d a ≠ 0 := fun a ↦ by
    rw [uniformExplorePMF_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top d)
  have hμ : maxMarginalKLReal (sparseGaussianObs d) (sparseParam d δ iStar) 0 = δ ^ 2 / 2 :=
    maxMarginalKLReal_sparseGaussianObs δ iStar
  have hgain := (adaptive_vs_nonAdaptive_sparseGaussianObs hd hδ iStar).1
  have hcard : ((sparseChangeSet d δ).card : ℝ) = (d : ℝ) := by
    rw [card_sparseChangeSet hδ]
  have hth1 := theorem1_minimax_optimality_logSqWindow_of_fullSupport (sparseGaussianObs d)
    (sparseChangeSet_nonempty (d := d) δ) hε0 hε1 (uniformExplorePMF d) hSep hKL hLLR hStar hπ hν
  rw [hμ] at hth1
  have hdiv2 : 1 / (δ ^ 2 / 2) = 2 / δ ^ 2 := by ring
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.mpr hε1.ne'
  have hdiv16 : 8 / ((1 - ε) * (δ ^ 2 / 2)) = 16 / ((1 - ε) * δ ^ 2) := by
    field_simp [h1ε, hδ]; ring
  refine ⟨hSep, hKL, hLLR, hπ, hμ, hgain, ?_, ?_, hth1.1,
    hdiv2 ▸ hth1.2.2.1, hth1.2.2.2.1, hdiv16 ▸ hth1.2.2.2.2⟩
  · intro β _ m α hα hmα
    have hth3 := epsGreedy_theorem3_uniform_of_fullSupport (sparseGaussianObs d)
      (sparseChangeSet_nonempty (d := d) δ) hε0 hε1 (le_max_left 1 β) (uniformExplorePMF d) hπ
      hSep hKL hLLR hStar
    exact hth3.1 hα (by rw [hcard]; exact hmα.trans (le_max_right 1 β))
  · intro β hβ
    have hth3 := epsGreedy_theorem3_uniform_of_fullSupport (sparseGaussianObs d)
      (sparseChangeSet_nonempty (d := d) δ) hε0 hε1 (le_max_left 1 β) (uniformExplorePMF d) hπ
      hSep hKL hLLR hStar
    have hbound := hth3.2.2 hν
    have hlog_eq : Real.log (max 1 β) = Real.log β := by rw [max_eq_right hβ]
    rw [hlog_eq, hμ] at hbound
    have h1 : 8 * Real.log β / ((1 - ε) * (δ ^ 2 / 2)) = 16 * Real.log β / ((1 - ε) * δ ^ 2) := by
      field_simp [h1ε, hδ]; ring
    have h2 : -(1 - ε) * (δ ^ 2 / 2) ^ 2 / (32 * δ ^ 2) = -(1 - ε) * δ ^ 2 / 128 := by
      field_simp [hδ]; ring
    rw [h1, h2] at hbound
    let G := mkEpsGreedyLLR (sparseGaussianObs d) 0 (sparseChangeSet d δ)
      (sparseChangeSet_nonempty (d := d) δ) ε hε0.le hε1.le (max 1 β) (le_max_left _ _)
      (uniformExplorePMF d)
    let F := (sparseChangeSet d δ).filter
      (fun θ ↦ G.optAction θ ≠ G.optAction (sparseParam d δ iStar))
    have hF_sub : F ⊆ (sparseChangeSet d δ).erase (sparseParam d δ iStar) := by
      intro θ hθ; obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hθ
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hne (heq ▸ rfl), hmem⟩
    have hsum_le : (∑ θ ∈ F, paramLearnPolyOverheadTerm (sparseGaussianObs d) (uniformExplorePMF d)
          0 (sparseParam d δ iStar) θ ε (δ ^ 2 / 2) (δ ^ 2)) ≤
        ((d - 1 : ℕ) : ℝ) * sparseGaussianOverheadTerm d δ ε := by
      have hterm_eq : ∀ θ ∈ F,
          paramLearnPolyOverheadTerm (sparseGaussianObs d) (uniformExplorePMF d)
            0 (sparseParam d δ iStar) θ ε (δ ^ 2 / 2) (δ ^ 2) =
          sparseGaussianOverheadTerm d δ ε := fun θ hθ ↦ by
        obtain ⟨j, rfl⟩ := mem_sparseChangeSet_iff.mp (Finset.mem_filter.mp hθ).1
        have hj : j ≠ iStar := fun heq ↦ (Finset.mem_filter.mp hθ).2 (heq ▸ rfl)
        rw [paramLearnPolyOverheadTerm_def, sparseGaussianOverheadTerm_def,
          avgExploreKL_zero_sparseGaussianObs δ j, paramGap_sparseGaussianObs δ hj]
        ring
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sparseGaussianOverheadTerm_nonneg δ ε)
      have hcard_le : F.card ≤ d - 1 := by
        calc F.card ≤ ((sparseChangeSet d δ).erase (sparseParam d δ iStar)).card :=
              Finset.card_le_card hF_sub
          _ = (sparseChangeSet d δ).card - 1 := Finset.card_erase_of_mem hStar
          _ = d - 1 := by rw [card_sparseChangeSet hδ]
      exact_mod_cast hcard_le
    change (∫ ω, ((excessDelay G.toDetector ν ω).untopA : ℝ)
        ∂(changeMeasure (sparseGaussianObs d) 0 G.toDetector ν (sparseParam d δ iStar))) ≤ _
    linarith

end SparseGaussianJointWitness

end

end Papers.arxiv_2107_10492
