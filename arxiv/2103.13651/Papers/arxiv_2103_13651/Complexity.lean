module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natasa Krejic, Natasa Krklec Jerinkic, Tijana Ostojic, "An inexact restoration-nonsmooth algorithm
with variable accuracy for stochastic nonsmooth convex optimization problems in machine learning
and stochastic linear complementarity problems", arXiv:2103.13651 (v6),
https://arxiv.org/abs/2103.13651. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_13651.Convergence

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Strong
import Mathlib.Order.Lattice.Nat

/-!
# Worst-Case Complexity and Finite-Sum Convergence of IR-NS

Formalizes Theorem 3.4 and Corollary 3.1 (finite-sum regime) from Section 3
(`Convergence analysis`) of Krejic, Krklec Jerinkic, and Ostojic (`arXiv:2103.13651v6`),
including:

1. **Pathwise stopping-time complexity
   (`Papers.arxiv_2103_13651.exists_stopping_iter_le_complexityBound`)**: proves that an
   iteration `kStop ≤ complexityBound R tBar (f (run.x 0)) (f xStar) (run.γ * run.m ^ 2) αBar ε`
   satisfies `‖gBar kStop‖ ≤ ε / R` and
   `f_{N_{kStop+1}}(x_{kStop}) - f_{N_{kStop+1}}(x^*) ≤ ε`.
2. **Unconditional true-objective `O(ε⁻²)` complexity
   (`Papers.arxiv_2103_13651.exists_true_suboptimality_iter_le_complexityBound`,
   `Papers.arxiv_2103_13651.ae_true_suboptimality_complexity`)**: proves pathwise and in
   expectation (with no optional-stopping unbiasedness hypothesis) that within
   `⌊4 * tBar / ε⌋ + ⌊4 * R^2 * (tBar + f₀ - f^*) / (η * αBar * ε^2)⌋` iterations there
   exists `kGood` with `‖gBar kGood‖ ≤ ε / (2 * R)`, `t_{kGood} ≤ ε / 4`, and
   `f(x_{kGood}) - f^* ≤ ε` (hence `E[f(x_{kGood}) - f^*] ≤ ε`).
3. **Expected stopping-time suboptimality and first-hitting complexity
   (`Papers.arxiv_2103_13651.expected_stopping_suboptimality_le`,
   `Papers.arxiv_2103_13651.ae_first_hitting_complexity_and_expected_suboptimality`)**:
   explicitly defines the random first hitting time `kStop ω := Nat.find ...` (line 455 of
   `oktobar_NKNKJTO_clean.tex`), proves the unconditional pathwise worst-case bounds, and derives
   `E[f(x_{kStop}) - f^*] ≤ ε` under stopping-sample unbiasedness.
4. **Deterministic fixed-index counterexample to Theorem 3.4
   (`Papers.arxiv_2103_13651.literal_fixed_kBar_theorem34_counterexample`)**: constructs a valid
   `IsIRNSTrajectory` on `E = EuclideanSpace ℝ (Fin 1)` with `f(x) = (1/2) x_0^2`, `x^* = 0`,
   `x_0 = 0`, `x_k ∈ D`, `∑' k, t_k ≤ tBar`, and `ε = 1/16`, yet `f(x_{kBar}) - f^* = 1/8 > ε`
   at the fixed index `kBar`. Full stochastic i.i.d. SAA counterexamples satisfying Assumptions
   A1–A5, Steps S0–S4, and conditional unbiasedness (eq. (2.6))—refuting both fixed-index
   `E[f(x_{kBar}) - f^*] ≤ ε` and optional-stopping `E[f(x_{kStop}) - f^*] ≤ ε`—are formalized in
   `Papers/arxiv_2103_13651/StochasticCounterexamples.lean`.
5. **Finite-sum specialization (`Papers.arxiv_2103_13651.eventually_eq_Nmax_of_finiteSum`,
   `Papers.arxiv_2103_13651.exists_uniform_lowerBound_of_strongConvexOn`,
   `Papers.arxiv_2103_13651.finiteSum_convergence_and_complexity`)**: Corollary 3.1, deriving
   Assumption A1 from strong convexity for arbitrary finite-sum subsamples, showing that the full
   sample `Nmax` is reached in finitely many steps, proving subsequence convergence when
   `∑ α_k = ∞`, and establishing exact `ε`-suboptimality `f(x_k) - f^* ≤ ε` for all
   `k ≥ k₀ + O(ε⁻²)` with arbitrary pre-`Nmax` subsampling when `α_k ≥ αBar > 0`.

## Main declarations

* `Papers.arxiv_2103_13651.exists_stopping_iter_le_complexityBound`,
  `Papers.arxiv_2103_13651.exists_true_suboptimality_iter_le_complexityBound`,
  `Papers.arxiv_2103_13651.ae_true_suboptimality_complexity`,
  `Papers.arxiv_2103_13651.expected_stopping_suboptimality_le`,
  `Papers.arxiv_2103_13651.ae_first_hitting_complexity_and_expected_suboptimality`,
  `Papers.arxiv_2103_13651.literal_fixed_kBar_theorem34_counterexample`.
* `Papers.arxiv_2103_13651.eventually_eq_Nmax_of_finiteSum`,
  `Papers.arxiv_2103_13651.exists_uniform_lowerBound_of_strongConvexOn`,
  `Papers.arxiv_2103_13651.finiteSum_convergence_and_complexity`.

## Source correspondence

* `oktobar_NKNKJTO_clean.tex` (`arXiv:2103.13651v6`):
  - `Theorem 3.4` (lines 443–473):
    `Papers.arxiv_2103_13651.exists_stopping_iter_le_complexityBound`,
    `Papers.arxiv_2103_13651.exists_true_suboptimality_iter_le_complexityBound`,
    `Papers.arxiv_2103_13651.ae_true_suboptimality_complexity`,
    `Papers.arxiv_2103_13651.expected_stopping_suboptimality_le`,
    `Papers.arxiv_2103_13651.ae_first_hitting_complexity_and_expected_suboptimality`,
    `Papers.arxiv_2103_13651.literal_fixed_kBar_theorem34_counterexample` (and full stochastic
    i.i.d. SAA counterexamples in `Papers/arxiv_2103_13651/StochasticCounterexamples.lean`).
  - `Corollary 3.1` (lines 475–480):
    `Papers.arxiv_2103_13651.eventually_eq_Nmax_of_finiteSum`,
    `Papers.arxiv_2103_13651.exists_uniform_lowerBound_of_strongConvexOn`,
    `Papers.arxiv_2103_13651.finiteSum_convergence_and_complexity`.
-/

public section

open Filter MeasureTheory Optimization Set Topology
open scoped InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2103_13651

section ComplexityBounds

private lemma suboptimality_of_norm_gBar_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : ℕ → ℝ} {f : E → ℝ} {run : IRNSRun E}
    (hrun : IsIRNSTrajectory h f run) {D Dtilde : Set E}
    (hD_comp : IsCompact D) (hDtilde_comp : IsCompact Dtilde)
    (hD_sub : D ⊆ interior Dtilde) (hx_in_D : ∀ k : ℕ, run.x k ∈ D)
    {xStar : E} (hxStar_mem : xStar ∈ D)
    {R ε : ℝ} (hR_pos : 0 < R) (hR_diam : Metric.diam D ≤ R) (hε : 0 < ε)
    {k : ℕ} (hg_le : ‖run.gBar k‖ ≤ ε / R) :
    run.fIter (k + 1) (run.x k) - run.fIter (k + 1) xStar ≤ ε ∧
    f (run.x k) - f xStar ≤ ε + 2 * sublevelError f run.fIter run.fTilde Dtilde k := by
  have hx_Dt : run.x k ∈ Dtilde := interior_subset (hD_sub (hx_in_D k))
  have hxStar_Dt : xStar ∈ Dtilde := interior_subset (hD_sub hxStar_mem)
  have hsub_emp : run.fIter (k + 1) (run.x k) - run.fIter (k + 1) xStar ≤ ε := by
    have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ E)
      (run.fIter (k + 1))).1 (hrun.gBar_mem k) xStar
    simp only [innerₗ_apply_apply] at hsub
    have hcs : -‖run.gBar k‖ * ‖xStar - run.x k‖ ≤
        inner ℝ (xStar - run.x k) (run.gBar k) := by
      have h1 := abs_real_inner_le_norm (xStar - run.x k) (run.gBar k)
      have h2 := (abs_le.1 h1).1
      linarith [mul_comm ‖xStar - run.x k‖ ‖run.gBar k‖]
    have hdist : ‖xStar - run.x k‖ ≤ R := by
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem hD_comp.isBounded hxStar_mem (hx_in_D k)).trans hR_diam
    have hprod : ‖run.gBar k‖ * ‖xStar - run.x k‖ ≤ ε := by
      calc ‖run.gBar k‖ * ‖xStar - run.x k‖
          ≤ (ε / R) * R := mul_le_mul hg_le hdist (norm_nonneg _) (div_pos hε hR_pos).le
        _ = ε := div_mul_cancel₀ ε hR_pos.ne'
    linarith
  have hcont_f : ContinuousOn f Dtilde :=
    (continuousOn_univ.1 (hrun.convex_f.continuousOn isOpen_univ)).continuousOn
  have hcont_fi : ContinuousOn (run.fIter (k + 1)) Dtilde :=
    (continuousOn_univ.1 ((hrun.convex_fIter (k + 1)).continuousOn isOpen_univ)).continuousOn
  have hcont_ft : ContinuousOn (run.fTilde k) Dtilde :=
    (continuousOn_univ.1 ((hrun.convex_fTilde k).continuousOn isOpen_univ)).continuousOn
  have herr1 : f (run.x k) - run.fIter (k + 1) (run.x k) ≤
      sublevelError f run.fIter run.fTilde Dtilde k :=
    (le_abs_self _).trans
      (abs_sub_fIter_le_sublevelError hDtilde_comp hcont_f hcont_fi hcont_ft hx_Dt)
  have herr2 : run.fIter (k + 1) xStar - f xStar ≤
      sublevelError f run.fIter run.fTilde Dtilde k := by
    have h2 := abs_sub_fIter_le_sublevelError hDtilde_comp hcont_f hcont_fi hcont_ft hxStar_Dt
    rw [abs_sub_comm] at h2
    exact (le_abs_self _).trans h2
  exact ⟨hsub_emp, by linarith⟩

/-- **Theorem 3.4 (pathwise stopping-time complexity)**:
Under Assumptions A1–A5, if `run.x k ∈ D` for all `k` (`D` compact with `Metric.diam D ≤ R`,
`R > 0`), `α_k ≥ αBar > 0`, `∑' k, t_k ≤ tBar`, and `xStar ∈ D` is a global minimizer of `f`,
then for every `ε > 0` there exists an iteration index
`kStop ≤ complexityBound R tBar (f (run.x 0)) (f xStar) (run.γ * run.m ^ 2) αBar ε` such that
`‖run.gBar kStop‖ ≤ ε / R`,
`run.fIter (kStop + 1) (run.x kStop) - run.fIter (kStop + 1) xStar ≤ ε`, and
`f (run.x kStop) - f xStar ≤ ε + 2 * sublevelError f run.fIter run.fTilde Dtilde kStop`. -/
theorem exists_stopping_iter_le_complexityBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : ℕ → ℝ} {f : E → ℝ} {run : IRNSRun E}
    (hrun : IsIRNSTrajectory h f run) {D Dtilde : Set E}
    (hD_comp : IsCompact D) (hDtilde_comp : IsCompact Dtilde)
    (hD_sub : D ⊆ interior Dtilde) (hx_in_D : ∀ k : ℕ, run.x k ∈ D)
    {xStar : E} (hxStar_mem : xStar ∈ D) (hmin : IsMinOn f Set.univ xStar)
    {R tBar αBar ε : ℝ} (hR_pos : 0 < R) (hR_diam : Metric.diam D ≤ R)
    (hαBar : 0 < αBar) (hα_ge : ∀ k : ℕ, αBar ≤ run.α k)
    (ht_summ : Summable fun k ↦ sublevelError f run.fIter run.fTilde Dtilde k)
    (ht_le : ∑' k, sublevelError f run.fIter run.fTilde Dtilde k ≤ tBar)
    (hε : 0 < ε) :
    let η : ℝ := run.γ * run.m ^ 2
    ∃ kStop ≤ complexityBound R tBar (f (run.x 0)) (f xStar) η αBar ε,
      ‖run.gBar kStop‖ ≤ ε / R ∧
      run.fIter (kStop + 1) (run.x kStop) - run.fIter (kStop + 1) xStar ≤ ε ∧
      f (run.x kStop) - f xStar ≤
        ε + 2 * sublevelError f run.fIter run.fTilde Dtilde kStop := by
  intro η
  let K : ℕ := complexityBound R tBar (f (run.x 0)) (f xStar) η αBar ε
  let ε₁ : ℝ := ε / R
  have hε₁_pos : 0 < ε₁ := div_pos hε hR_pos
  have hx_Dt : ∀ k : ℕ, run.x k ∈ Dtilde := fun k ↦ interior_subset (hD_sub (hx_in_D k))
  have hη_pos : 0 < η := mul_pos hrun.gamma_pos (sq_pos_of_pos hrun.m_pos)
  by_cases hex : ∃ k ≤ K, ‖run.gBar k‖ ≤ ε₁
  · obtain ⟨kStop, hkStop_le, hg_le⟩ := hex
    obtain ⟨hsub_emp, hsub_f⟩ := suboptimality_of_norm_gBar_le hrun hD_comp hDtilde_comp
      hD_sub hx_in_D hxStar_mem hR_pos hR_diam hε hg_le
    exact ⟨kStop, hkStop_le, hg_le, hsub_emp, hsub_f⟩
  · push Not at hex
    exfalso
    have hstep : ∀ k ∈ Finset.range (K + 1),
        η * αBar * ε₁ ^ 2 ≤
          f (run.x k) - f (run.x (k + 1)) +
            sublevelError f run.fIter run.fTilde Dtilde k := by
      intro k hk
      have hk_le : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hg_gt : ε₁ < ‖run.gBar k‖ := hex k hk_le
      have hg_sq : ε₁ ^ 2 ≤ ‖run.gBar k‖ ^ 2 := by
        have := mul_self_le_mul_self hε₁_pos.le hg_gt.le
        simpa only [sq] using this
      have hdesc := objective_descent_with_error hrun hDtilde_comp hx_Dt k
      have ha : αBar ≤ run.α k := hα_ge k
      have hmul : η * αBar * ε₁ ^ 2 ≤ η * run.α k * ‖run.gBar k‖ ^ 2 := by
        calc η * αBar * ε₁ ^ 2
            ≤ η * run.α k * ε₁ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hη_pos.le) (sq_nonneg _)
          _ ≤ η * run.α k * ‖run.gBar k‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hg_sq (mul_nonneg hη_pos.le (hαBar.le.trans ha))
      linarith
    have hsum_step :
        ∑ k ∈ Finset.range (K + 1), η * αBar * ε₁ ^ 2 ≤
          ∑ k ∈ Finset.range (K + 1),
            (f (run.x k) - f (run.x (k + 1)) +
              sublevelError f run.fIter run.fTilde Dtilde k) :=
      Finset.sum_le_sum hstep
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun k ↦ f (run.x k)) (K + 1)] at hsum_step
    have htnn : ∀ k : ℕ, 0 ≤ sublevelError f run.fIter run.fTilde Dtilde k :=
      sublevelError_nonneg_of_isIRNSTrajectory hrun hDtilde_comp (hx_Dt 0)
    have hsum_t : ∑ k ∈ Finset.range (K + 1), sublevelError f run.fIter run.fTilde Dtilde k ≤
        tBar :=
      (ht_summ.sum_le_tsum (Finset.range (K + 1)) fun k _ ↦ htnn k).trans ht_le
    have hmin_le : f xStar ≤ f (run.x (K + 1)) := hmin (mem_univ (run.x (K + 1)))
    have hprod_pos : 0 < η * αBar * ε₁ ^ 2 := by positivity
    have hdiv : ((K + 1 : ℕ) : ℝ) ≤ (tBar + f (run.x 0) - f xStar) / (η * αBar * ε₁ ^ 2) := by
      rw [le_div_iff₀ hprod_pos]
      linarith
    have hrew : (tBar + f (run.x 0) - f xStar) / (η * αBar * ε₁ ^ 2) =
        R ^ 2 * (tBar + f (run.x 0) - f xStar) / (η * αBar) * (ε ^ 2)⁻¹ := by
      dsimp [ε₁]
      field_simp [hR_pos.ne', hη_pos.ne', hαBar.ne', hε.ne']
    rw [hrew, Nat.cast_add, Nat.cast_one] at hdiv
    have hceil : R ^ 2 * (tBar + f (run.x 0) - f xStar) / (η * αBar) * (ε ^ 2)⁻¹ ≤
        (K : ℝ) := by
      dsimp [K]
      rw [complexityBound_apply]
      exact Nat.le_ceil _
    linarith

/-- **Theorem 3.4 (unconditional true-objective `O(ε⁻²)` complexity)**:
Under the exact hypotheses of Theorem 3.4 (Assumptions A1–A5, `α_k ≥ αBar > 0`,
`∑' k, t_k ≤ tBar`), with no optional-stopping unbiasedness assumption, for every `ε > 0` there
exists an iteration index
`kGood ≤ ⌊4 * tBar / ε⌋ + ⌊4 * R^2 * (tBar + f(x_0) - f^*) / (η * αBar * ε^2)⌋` such that
`‖run.gBar kGood‖ ≤ ε / (2 * R)`, `t_{kGood} ≤ ε / 4`, and the true population objective satisfies
`f (run.x kGood) - f xStar ≤ ε`. -/
theorem exists_true_suboptimality_iter_le_complexityBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : ℕ → ℝ} {f : E → ℝ} {run : IRNSRun E}
    (hrun : IsIRNSTrajectory h f run) {D Dtilde : Set E}
    (hD_comp : IsCompact D) (hDtilde_comp : IsCompact Dtilde)
    (hD_sub : D ⊆ interior Dtilde) (hx_in_D : ∀ k : ℕ, run.x k ∈ D)
    {xStar : E} (hxStar_mem : xStar ∈ D) (hmin : IsMinOn f Set.univ xStar)
    {R tBar αBar ε : ℝ} (hR_pos : 0 < R) (hR_diam : Metric.diam D ≤ R)
    (hαBar : 0 < αBar) (hα_ge : ∀ k : ℕ, αBar ≤ run.α k)
    (ht_summ : Summable fun k ↦ sublevelError f run.fIter run.fTilde Dtilde k)
    (ht_le : ∑' k, sublevelError f run.fIter run.fTilde Dtilde k ≤ tBar)
    (hε : 0 < ε) :
    let η : ℝ := run.γ * run.m ^ 2
    let K : ℕ :=
      Nat.floor (4 * tBar / ε) +
        Nat.floor (4 * R ^ 2 * (tBar + f (run.x 0) - f xStar) / (η * αBar * ε ^ 2))
    ∃ kGood ≤ K,
      ‖run.gBar kGood‖ ≤ ε / (2 * R) ∧
      sublevelError f run.fIter run.fTilde Dtilde kGood ≤ ε / 4 ∧
      f (run.x kGood) - f xStar ≤ ε := by
  classical
  intro η K
  have hη_pos : 0 < η := mul_pos hrun.gamma_pos (sq_pos_of_pos hrun.m_pos)
  have hx_Dt : ∀ k : ℕ, run.x k ∈ Dtilde := fun k ↦ interior_subset (hD_sub (hx_in_D k))
  let t : ℕ → ℝ := fun k ↦ sublevelError f run.fIter run.fTilde Dtilde k
  have htnn : ∀ k : ℕ, 0 ≤ t k :=
    sublevelError_nonneg_of_isIRNSTrajectory hrun hDtilde_comp (hx_Dt 0)
  let S : Finset ℕ := Finset.range (K + 1)
  let S₁ : Finset ℕ := S.filter fun k ↦ ε / 4 < t k
  let S₂ : Finset ℕ := S.filter fun k ↦ ε / (2 * R) < ‖run.gBar k‖
  have hle_floor_of_lt : ∀ (n : ℕ) (x : ℝ), (n : ℝ) < x → n ≤ Nat.floor x := by
    intro n x hlt
    by_contra hgt
    push Not at hgt
    have h1 : (Nat.floor x + 1 : ℕ) ≤ n := hgt
    have h2 : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
    have h3 : (Nat.floor x : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hsum_t : ∑ k ∈ S, t k ≤ tBar :=
    (ht_summ.sum_le_tsum S fun k _ ↦ htnn k).trans ht_le
  have hcard1 : S₁.card ≤ Nat.floor (4 * tBar / ε) := by
    by_cases hne : S₁.Nonempty
    · have hlt : ∑ _k ∈ S₁, (ε / 4) < ∑ k ∈ S₁, t k :=
        Finset.sum_lt_sum_of_nonempty hne fun k hk ↦ (Finset.mem_filter.1 hk).2
      have hsub : ∑ k ∈ S₁, t k ≤ ∑ k ∈ S, t k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦ htnn k
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      have hbound : (S₁.card : ℝ) * (ε / 4) < tBar := hlt.trans_le (hsub.trans hsum_t)
      have hdiv : (S₁.card : ℝ) < 4 * tBar / ε := by
        rw [lt_div_iff₀ hε]
        linarith
      exact hle_floor_of_lt S₁.card _ hdiv
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
      exact Nat.zero_le _
  have hcard2 : S₂.card ≤
      Nat.floor (4 * R ^ 2 * (tBar + f (run.x 0) - f xStar) / (η * αBar * ε ^ 2)) := by
    by_cases hne : S₂.Nonempty
    · have hstep_sum : ∑ k ∈ S, η * run.α k * ‖run.gBar k‖ ^ 2 ≤
          tBar + f (run.x 0) - f xStar := by
        have hstep : ∀ k ∈ S, η * run.α k * ‖run.gBar k‖ ^ 2 ≤
            f (run.x k) - f (run.x (k + 1)) + t k := fun k _ ↦ by
          have hdesc := objective_descent_with_error hrun hDtilde_comp hx_Dt k
          linarith
        have hsum := Finset.sum_le_sum hstep
        rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun k ↦ f (run.x k)) (K + 1)] at hsum
        have hmin_le : f xStar ≤ f (run.x (K + 1)) := hmin (mem_univ (run.x (K + 1)))
        linarith
      have hc_pos : 0 < ε / (2 * R) := by positivity
      have hlt : ∑ _k ∈ S₂, (η * αBar * (ε / (2 * R)) ^ 2) <
          ∑ k ∈ S₂, η * run.α k * ‖run.gBar k‖ ^ 2 := by
        refine Finset.sum_lt_sum_of_nonempty hne fun k hk ↦ ?_
        have hg_gt : ε / (2 * R) < ‖run.gBar k‖ := (Finset.mem_filter.1 hk).2
        have hsq : (ε / (2 * R)) ^ 2 < ‖run.gBar k‖ ^ 2 := by
          nlinarith [norm_nonneg (run.gBar k)]
        have ha : αBar ≤ run.α k := hα_ge k
        calc η * αBar * (ε / (2 * R)) ^ 2
            ≤ η * run.α k * (ε / (2 * R)) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hη_pos.le) (sq_nonneg _)
          _ < η * run.α k * ‖run.gBar k‖ ^ 2 :=
              mul_lt_mul_of_pos_left hsq (mul_pos hη_pos (hαBar.trans_le ha))
      have hsub : ∑ k ∈ S₂, η * run.α k * ‖run.gBar k‖ ^ 2 ≤
          ∑ k ∈ S, η * run.α k * ‖run.gBar k‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
          mul_nonneg (mul_nonneg hη_pos.le (hαBar.le.trans (hα_ge k))) (sq_nonneg _)
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      have hbound : (S₂.card : ℝ) * (η * αBar * (ε / (2 * R)) ^ 2) <
          tBar + f (run.x 0) - f xStar := hlt.trans_le (hsub.trans hstep_sum)
      have hden_pos : 0 < η * αBar * ε ^ 2 := by positivity
      have hdiv : (S₂.card : ℝ) <
          4 * R ^ 2 * (tBar + f (run.x 0) - f xStar) / (η * αBar * ε ^ 2) := by
        rw [lt_div_iff₀ hden_pos]
        have hrew : (S₂.card : ℝ) * (η * αBar * ε ^ 2) =
            4 * R ^ 2 * ((S₂.card : ℝ) * (η * αBar * (ε / (2 * R)) ^ 2)) := by
          field_simp [hR_pos.ne']
          ring
        rw [hrew]
        exact mul_lt_mul_of_pos_left hbound (by positivity)
      exact hle_floor_of_lt S₂.card _ hdiv
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
      exact Nat.zero_le _
  have hunion_lt : (S₁ ∪ S₂).card < S.card := by
    have h1 : (S₁ ∪ S₂).card ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    have h2 : S.card = K + 1 := Finset.card_range (K + 1)
    omega
  have hnot_sub : ¬ S ⊆ S₁ ∪ S₂ := fun hsub ↦
    not_le.2 hunion_lt (Finset.card_le_card hsub)
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨kGood, hkGood_mem, hkGood_not⟩ := hnot_sub
  have hkGood_le : kGood ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hkGood_mem)
  have hkGood_not1 : kGood ∉ S₁ := fun h1 ↦ hkGood_not (Finset.mem_union_left S₂ h1)
  have hkGood_not2 : kGood ∉ S₂ := fun h2 ↦ hkGood_not (Finset.mem_union_right S₁ h2)
  have ht_le_quarter : t kGood ≤ ε / 4 := by
    by_contra hgt
    push Not at hgt
    exact hkGood_not1 (Finset.mem_filter.2 ⟨hkGood_mem, hgt⟩)
  have hg_le_half : ‖run.gBar kGood‖ ≤ ε / (2 * R) := by
    by_contra hgt
    push Not at hgt
    exact hkGood_not2 (Finset.mem_filter.2 ⟨hkGood_mem, hgt⟩)
  have hg_le' : ‖run.gBar kGood‖ ≤ (ε / 2) / R := by
    rwa [div_div]
  have hsub := (suboptimality_of_norm_gBar_le hrun hD_comp hDtilde_comp hD_sub hx_in_D hxStar_mem
    hR_pos hR_diam (half_pos hε) hg_le').2
  exact ⟨kGood, hkGood_le, hg_le_half, ht_le_quarter, by linarith⟩

/-- **Theorem 3.4 (unconditional stochastic true-objective `O(ε⁻²)` complexity)**:
Under the exact hypotheses of Theorem 3.4 on a probability space `(Ω, μ)`—with no optional-stopping
unbiasedness assumption—defining the first iteration `kGood ω` where both
`‖(run ω).gBar k‖ ≤ ε / (2 * R)` and `t_k(ω) ≤ ε / 4`:
1. Unconditionally for every `ω : Ω`,
   `kGood ω ≤ ⌊4 * tBar / ε⌋ + ⌊4 * R^2 * (tBar + f₀ - f xStar) / (γ * m^2 * αBar * ε^2)⌋`,
   `‖(run ω).gBar (kGood ω)‖ ≤ ε / (2 * R)`,
   `sublevelError f (run ω).fIter (run ω).fTilde Dtilde (kGood ω) ≤ ε / 4`, and
   `f ((run ω).x (kGood ω)) - f xStar ≤ ε`.
2. Whenever `fun ω ↦ f ((run ω).x (kGood ω)) - f xStar` is integrable under `μ`,
   `∫ ω, (f ((run ω).x (kGood ω)) - f xStar) ∂μ ≤ ε`. -/
theorem ae_true_suboptimality_complexity
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h : ℕ → ℝ} {f : E → ℝ} {run : Ω → IRNSRun E}
    (hrun : ∀ ω : Ω, IsIRNSTrajectory h f (run ω))
    {D Dtilde : Set E} (hD_comp : IsCompact D) (hDtilde_comp : IsCompact Dtilde)
    (hD_sub : D ⊆ interior Dtilde) (hx_in_D : ∀ (ω : Ω) (k : ℕ), (run ω).x k ∈ D)
    {xStar : E} (hxStar_mem : xStar ∈ D) (hmin : IsMinOn f Set.univ xStar)
    {R tBar f₀ γ m αBar ε : ℝ} (hR_pos : 0 < R) (hR_diam : Metric.diam D ≤ R)
    (hf0 : ∀ ω : Ω, f ((run ω).x 0) ≤ f₀)
    (hγ : ∀ ω : Ω, (run ω).γ = γ) (hm : ∀ ω : Ω, (run ω).m = m)
    (hαBar : 0 < αBar) (hα_ge : ∀ (ω : Ω) (k : ℕ), αBar ≤ (run ω).α k)
    (ht_summ : ∀ ω : Ω, Summable fun k ↦ sublevelError f (run ω).fIter (run ω).fTilde Dtilde k)
    (ht_le : ∀ ω : Ω, ∑' k, sublevelError f (run ω).fIter (run ω).fTilde Dtilde k ≤ tBar)
    (hε : 0 < ε) :
    let K : ℕ :=
      Nat.floor (4 * tBar / ε) +
        Nat.floor (4 * R ^ 2 * (tBar + f₀ - f xStar) / (γ * m ^ 2 * αBar * ε ^ 2))
    let kGood : Ω → ℕ := fun ω ↦
      @Nat.find (fun k ↦ ‖(run ω).gBar k‖ ≤ ε / (2 * R) ∧
        sublevelError f (run ω).fIter (run ω).fTilde Dtilde k ≤ ε / 4) (Classical.decPred _) (by
        obtain ⟨k, _, hg, ht, _⟩ := exists_true_suboptimality_iter_le_complexityBound (hrun ω)
          hD_comp hDtilde_comp hD_sub (hx_in_D ω) hxStar_mem hmin hR_pos hR_diam hαBar (hα_ge ω)
          (ht_summ ω) (ht_le ω) hε
        exact ⟨k, hg, ht⟩)
    (∀ ω : Ω,
      kGood ω ≤ K ∧
      ‖(run ω).gBar (kGood ω)‖ ≤ ε / (2 * R) ∧
      sublevelError f (run ω).fIter (run ω).fTilde Dtilde (kGood ω) ≤ ε / 4 ∧
      f ((run ω).x (kGood ω)) - f xStar ≤ ε) ∧
    (Integrable (fun ω ↦ f ((run ω).x (kGood ω)) - f xStar) μ →
      ∫ ω, (f ((run ω).x (kGood ω)) - f xStar) ∂μ ≤ ε) := by
  intro K kGood
  have hpath : ∀ ω : Ω,
      kGood ω ≤ K ∧
      ‖(run ω).gBar (kGood ω)‖ ≤ ε / (2 * R) ∧
      sublevelError f (run ω).fIter (run ω).fTilde Dtilde (kGood ω) ≤ ε / 4 ∧
      f ((run ω).x (kGood ω)) - f xStar ≤ ε := fun ω ↦ by
    obtain ⟨k₀, hk₀_le, hg₀, ht₀, _⟩ := exists_true_suboptimality_iter_le_complexityBound (hrun ω)
      hD_comp hDtilde_comp hD_sub (hx_in_D ω) hxStar_mem hmin hR_pos hR_diam hαBar (hα_ge ω)
      (ht_summ ω) (ht_le ω) hε
    have hkGood_le_k₀ : kGood ω ≤ k₀ :=
      @Nat.find_min' _ (Classical.decPred _) _ k₀ ⟨hg₀, ht₀⟩
    have hγ_pos : 0 < γ := hγ ω ▸ (hrun ω).gamma_pos
    have hm_pos : 0 < m := hm ω ▸ (hrun ω).m_pos
    have hden_pos : 0 < γ * m ^ 2 * αBar * ε ^ 2 := by positivity
    have hfrac_le :
        4 * R ^ 2 * (tBar + f ((run ω).x 0) - f xStar) / (γ * m ^ 2 * αBar * ε ^ 2) ≤
          4 * R ^ 2 * (tBar + f₀ - f xStar) / (γ * m ^ 2 * αBar * ε ^ 2) := by
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      nlinarith [hf0 ω, sq_nonneg R]
    have hk₀_bd : k₀ ≤ K := by
      rw [hγ ω, hm ω] at hk₀_le
      exact hk₀_le.trans (Nat.add_le_add_left (Nat.floor_mono hfrac_le) _)
    obtain ⟨hg_le, ht_le_q⟩ :=
      @Nat.find_spec (fun k ↦ ‖(run ω).gBar k‖ ≤ ε / (2 * R) ∧
        sublevelError f (run ω).fIter (run ω).fTilde Dtilde k ≤ ε / 4) (Classical.decPred _) _
    have hg_le' : ‖(run ω).gBar (kGood ω)‖ ≤ (ε / 2) / R := by rwa [div_div]
    have hsub := (suboptimality_of_norm_gBar_le (hrun ω) hD_comp hDtilde_comp hD_sub (hx_in_D ω)
      hxStar_mem hR_pos hR_diam (half_pos hε) hg_le').2
    exact ⟨hkGood_le_k₀.trans hk₀_bd, hg_le, ht_le_q, by linarith⟩
  refine ⟨hpath, fun hint ↦ ?_⟩
  have hle : ∫ ω, (f ((run ω).x (kGood ω)) - f xStar) ∂μ ≤ ∫ _ω : Ω, ε ∂μ :=
    integral_mono_ae hint (integrable_const ε)
      (Filter.Eventually.of_forall fun ω ↦ (hpath ω).2.2.2)
  simpa using hle

/-- **Theorem 3.4 (expected stopping-time suboptimality)**:
when a random stopping index `kStop : Ω → ℕ` satisfies the empirical suboptimality bound
`f_{N_{kStop+1}}(x_{kStop}) - f_{N_{kStop+1}}(x^*) ≤ ε` almost surely and has conditionally
unbiased stopping sample expectation, the expected objective suboptimality satisfies
`E[f(x_{kStop}) - f(x^*)] ≤ ε`. -/
theorem expected_stopping_suboptimality_le {E Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → ℝ} {run : Ω → IRNSRun E} {kStop : Ω → ℕ} {xStar : E} {ε : ℝ}
    (hint : Integrable (fun ω ↦
      (run ω).fIter (kStop ω + 1) ((run ω).x (kStop ω)) -
        (run ω).fIter (kStop ω + 1) xStar) μ)
    (hae_emp : ∀ᵐ ω ∂μ,
      (run ω).fIter (kStop ω + 1) ((run ω).x (kStop ω)) -
        (run ω).fIter (kStop ω + 1) xStar ≤ ε)
    (hunbiased_stop :
      ∫ ω, ((run ω).fIter (kStop ω + 1) ((run ω).x (kStop ω)) -
        (run ω).fIter (kStop ω + 1) xStar) ∂μ =
        ∫ ω, (f ((run ω).x (kStop ω)) - f xStar) ∂μ) :
    ∫ ω, (f ((run ω).x (kStop ω)) - f xStar) ∂μ ≤ ε := by
  rw [← hunbiased_stop]
  have hle : ∫ ω, ((run ω).fIter (kStop ω + 1) ((run ω).x (kStop ω)) -
      (run ω).fIter (kStop ω + 1) xStar) ∂μ ≤ ∫ _ω : Ω, ε ∂μ :=
    integral_mono_ae hint (integrable_const ε) hae_emp
  simpa using hle

/-- **Theorem 3.4 (end-to-end first-hitting complexity and expected suboptimality)**:
Under Assumptions A1–A5 on a probability space `(Ω, μ)`, if for every `ω : Ω` the trajectory
`run ω` stays inside compact `D ⊆ interior Dtilde` (`Metric.diam D ≤ R`, `0 < R`), has
`f ((run ω).x 0) ≤ f₀`, `(run ω).γ = γ`, `(run ω).m = m`, `αBar ≤ (run ω).α k` (`0 < αBar`),
and `∑' k, sublevelError f (run ω).fIter (run ω).fTilde Dtilde k ≤ tBar`, then for every `ε > 0`,
defining the first hitting time `kStop ω := Nat.find ...` (line 455 of
`oktobar_NKNKJTO_clean.tex`: *"Let `\overline{k}` be the first such iteration"*):
1. Unconditionally for every `ω : Ω`,
   `kStop ω ≤ complexityBound R tBar f₀ (f xStar) (γ * m ^ 2) αBar ε`,
   `‖(run ω).gBar (kStop ω)‖ ≤ ε / R`,
   `(run ω).fIter (kStop ω + 1) ((run ω).x (kStop ω)) - (run ω).fIter (kStop ω + 1) xStar ≤ ε`,
   and
   `f ((run ω).x (kStop ω)) - f xStar ≤`
   `ε + 2 * sublevelError f (run ω).fIter (run ω).fTilde Dtilde (kStop ω)`.
2. Under stopping-sample unbiasedness and integrability,
   `∫ ω, (f ((run ω).x (kStop ω)) - f xStar) ∂μ ≤ ε`. -/
theorem ae_first_hitting_complexity_and_expected_suboptimality
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h : ℕ → ℝ} {f : E → ℝ} {run : Ω → IRNSRun E}
    (hrun : ∀ ω : Ω, IsIRNSTrajectory h f (run ω))
    {D Dtilde : Set E} (hD_comp : IsCompact D) (hDtilde_comp : IsCompact Dtilde)
    (hD_sub : D ⊆ interior Dtilde) (hx_in_D : ∀ (ω : Ω) (k : ℕ), (run ω).x k ∈ D)
    {xStar : E} (hxStar_mem : xStar ∈ D) (hmin : IsMinOn f Set.univ xStar)
    {R tBar f₀ γ m αBar ε : ℝ} (hR_pos : 0 < R) (hR_diam : Metric.diam D ≤ R)
    (hf0 : ∀ ω : Ω, f ((run ω).x 0) ≤ f₀)
    (hγ : ∀ ω : Ω, (run ω).γ = γ) (hm : ∀ ω : Ω, (run ω).m = m)
    (hαBar : 0 < αBar) (hα_ge : ∀ (ω : Ω) (k : ℕ), αBar ≤ (run ω).α k)
    (ht_summ : ∀ ω : Ω, Summable fun k ↦ sublevelError f (run ω).fIter (run ω).fTilde Dtilde k)
    (ht_le : ∀ ω : Ω, ∑' k, sublevelError f (run ω).fIter (run ω).fTilde Dtilde k ≤ tBar)
    (hε : 0 < ε) :
    let kStop : Ω → ℕ := fun ω ↦
      @Nat.find (fun k ↦ ‖(run ω).gBar k‖ ≤ ε / R) (Classical.decPred _) (by
        obtain ⟨k, _, hg, _, _⟩ := exists_stopping_iter_le_complexityBound (hrun ω) hD_comp
          hDtilde_comp hD_sub (hx_in_D ω) hxStar_mem hmin hR_pos hR_diam hαBar (hα_ge ω)
          (ht_summ ω) (ht_le ω) hε
        exact ⟨k, hg⟩)
    (∀ ω : Ω,
      kStop ω ≤ complexityBound R tBar f₀ (f xStar) (γ * m ^ 2) αBar ε ∧
      ‖(run ω).gBar (kStop ω)‖ ≤ ε / R ∧
      (run ω).fIter (kStop ω + 1) ((run ω).x (kStop ω)) -
        (run ω).fIter (kStop ω + 1) xStar ≤ ε ∧
      f ((run ω).x (kStop ω)) - f xStar ≤
        ε + 2 * sublevelError f (run ω).fIter (run ω).fTilde Dtilde (kStop ω)) ∧
    (Integrable (fun ω ↦
        (run ω).fIter (kStop ω + 1) ((run ω).x (kStop ω)) -
          (run ω).fIter (kStop ω + 1) xStar) μ →
      (∫ ω, ((run ω).fIter (kStop ω + 1) ((run ω).x (kStop ω)) -
        (run ω).fIter (kStop ω + 1) xStar) ∂μ =
        ∫ ω, (f ((run ω).x (kStop ω)) - f xStar) ∂μ) →
      ∫ ω, (f ((run ω).x (kStop ω)) - f xStar) ∂μ ≤ ε) := by
  intro kStop
  have hpath : ∀ ω : Ω,
      kStop ω ≤ complexityBound R tBar f₀ (f xStar) (γ * m ^ 2) αBar ε ∧
      ‖(run ω).gBar (kStop ω)‖ ≤ ε / R ∧
      (run ω).fIter (kStop ω + 1) ((run ω).x (kStop ω)) -
        (run ω).fIter (kStop ω + 1) xStar ≤ ε ∧
      f ((run ω).x (kStop ω)) - f xStar ≤
        ε + 2 * sublevelError f (run ω).fIter (run ω).fTilde Dtilde (kStop ω) := by
    intro ω
    obtain ⟨k₀, hk₀_le, hg₀_le, _, _⟩ := exists_stopping_iter_le_complexityBound (hrun ω) hD_comp
      hDtilde_comp hD_sub (hx_in_D ω) hxStar_mem hmin hR_pos hR_diam hαBar (hα_ge ω)
      (ht_summ ω) (ht_le ω) hε
    have hkStop_le_k₀ : kStop ω ≤ k₀ := @Nat.find_min' _ (Classical.decPred _) _ _ hg₀_le
    have hγ_pos : 0 < γ := hγ ω ▸ (hrun ω).gamma_pos
    have hm_pos : 0 < m := hm ω ▸ (hrun ω).m_pos
    have hk₀_bd : k₀ ≤ complexityBound R tBar f₀ (f xStar) (γ * m ^ 2) αBar ε := by
      refine hk₀_le.trans ?_
      rw [hγ ω, hm ω, complexityBound_apply, complexityBound_apply]
      refine Nat.ceil_mono ?_
      have hnum : tBar + f ((run ω).x 0) - f xStar ≤ tBar + f₀ - f xStar := by linarith [hf0 ω]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (sq_nonneg R)) (by positivity))
        (by positivity)
    have hg_le : ‖(run ω).gBar (kStop ω)‖ ≤ ε / R :=
      @Nat.find_spec (fun k ↦ ‖(run ω).gBar k‖ ≤ ε / R) (Classical.decPred _) _
    obtain ⟨hsub_emp, hsub_f⟩ := suboptimality_of_norm_gBar_le (hrun ω) hD_comp hDtilde_comp
      hD_sub (hx_in_D ω) hxStar_mem hR_pos hR_diam hε hg_le
    exact ⟨hkStop_le_k₀.trans hk₀_bd, hg_le, hsub_emp, hsub_f⟩
  refine ⟨hpath, fun hint hunbiased_stop ↦
    expected_stopping_suboptimality_le hint ?_ hunbiased_stop⟩
  exact Filter.Eventually.of_forall fun ω ↦ (hpath ω).2.2.1

private lemma convexOn_half_sq_sub (c : ℝ) :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (z 0 - c) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  change (1 / 2 : ℝ) * (a * x.ofLp 0 + b * y.ofLp 0 - c) ^ 2 ≤
    a * ((1 / 2 : ℝ) * (x.ofLp 0 - c) ^ 2) + b * ((1 / 2 : ℝ) * (y.ofLp 0 - c) ^ 2)
  have hlin : a * x.ofLp 0 + b * y.ofLp 0 - c = a * (x.ofLp 0 - c) + b * (y.ofLp 0 - c) := by
    have : c = (a + b) * c := by rw [hab, one_mul]
    linarith
  rw [hlin]
  have hid : (a * (x.ofLp 0 - c) + b * (y.ofLp 0 - c)) ^ 2 -
      (a * (x.ofLp 0 - c) ^ 2 + b * (y.ofLp 0 - c) ^ 2) =
      -(a * b * ((x.ofLp 0 - c) - (y.ofLp 0 - c)) ^ 2) := by
    have : a * (x.ofLp 0 - c) ^ 2 + b * (y.ofLp 0 - c) ^ 2 =
        (a + b) * (a * (x.ofLp 0 - c) ^ 2 + b * (y.ofLp 0 - c) ^ 2) := by rw [hab, one_mul]
    nlinarith
  nlinarith [mul_nonneg ha hb, sq_nonneg ((x.ofLp 0 - c) - (y.ofLp 0 - c))]

private lemma norm_toLp_fin1 (a : ℝ) :
    ‖(WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1))‖ = |a| := by
  have hsq : ‖(WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = |a| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1)), abs_nonneg a]

/-- **Counterexample to the literal fixed-index formulation of Theorem 3.4
(deterministic `IsIRNSTrajectory` relaxation)**:
on `E = EuclideanSpace ℝ (Fin 1)` with `f(x) = (1/2) x_0^2`, global minimizer `x^* = 0`,
`D = closedBall 0 2`, `Dtilde = closedBall 0 3`, `R = 4`, `tBar = 8`, `α_k = 1 / 2`, `ε = 1 / 16`,
and `kBar = complexityBound R tBar (f 0) (f 0) (γ * m^2) (1 / 2) ε`, there exists a valid
deterministic `IR-NS` trajectory `run` with `run.x 0 = 0`, `run.x k ∈ D` for all `k`, and
`∑' k, t_k ≤ tBar` (using a deterministic shifted `fIter kBar = fShift` rather than an unbiased
i.i.d. SAA sample satisfying eq. (2.6)) such that at the fixed index `kBar`,
`f (run.x kBar) - f 0 = 1 / 8 > 1 / 16 = ε` (whereas at the stopping index `kStop = 0 ≤ kBar`,
`f (run.x 0) - f 0 = 0 ≤ ε`). -/
theorem literal_fixed_kBar_theorem34_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let f : E → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let h : ℕ → ℝ := fun N ↦ (1 / 2 : ℝ) ^ N
    let D : Set E := Metric.closedBall 0 2
    let Dtilde : Set E := Metric.closedBall 0 3
    let ε : ℝ := 1 / 16
    let R : ℝ := 4
    let tBar : ℝ := 8
    let αBar : ℝ := 1 / 2
    let γ : ℝ := 1 / 4
    let m : ℝ := 1
    let kBar : ℕ := complexityBound R tBar (f 0) (f 0) (γ * m ^ 2) αBar ε
    ∃ run : IRNSRun E,
      IsIRNSTrajectory h f run ∧
      run.x 0 = 0 ∧
      run.γ = γ ∧ run.m = m ∧
      (∀ k : ℕ, run.x k ∈ D) ∧
      (∀ k : ℕ, αBar ≤ run.α k) ∧
      Summable (fun k ↦ sublevelError f run.fIter run.fTilde Dtilde k) ∧
      (∑' k, sublevelError f run.fIter run.fTilde Dtilde k ≤ tBar) ∧
      ε < f (run.x kBar) - f 0 := by
  intro E f h D Dtilde ε R tBar αBar γ m kBar
  have hkBar_pos : 1 ≤ kBar := by
    dsimp [kBar, f, R, tBar, γ, m, αBar, ε]; norm_num
  have hkBar_ge2 : 2 ≤ kBar := by
    dsimp [kBar, f, R, tBar, γ, m, αBar, ε]; norm_num
  let x1 : E := WithLp.toLp 2 ![1 / 2]
  let g1 : E := WithLp.toLp 2 ![-1]
  let p1 : E := WithLp.toLp 2 ![1]
  let fShift : E → ℝ := fun z ↦ (1 / 2 : ℝ) * (z 0 - 1) ^ 2
  let xSeq : ℕ → E := fun k ↦ if k < kBar then 0 else ((1 / 2 : ℝ) ^ (k - kBar)) • x1
  let run : IRNSRun E := {
    x := xSeq
    N := fun k ↦ k + 1
    Ntilde := fun k ↦ k + 2
    θ := fun _ ↦ (1 / 2 : ℝ) ^ (kBar + 1)
    α := fun _ ↦ 1 / 2
    p := fun k ↦ if k < kBar - 1 then 0 else if k = kBar - 1 then p1 else -(xSeq k)
    gBar := fun k ↦ if k < kBar - 1 then 0 else if k = kBar - 1 then g1 else xSeq k
    fTilde := fun k ↦ if k = kBar - 1 then fShift else f
    fIter := fun k ↦ if k = kBar then fShift else f
    r := 1 / 2
    β := (2 : ℝ) ^ kBar
    γ := γ
    γBar := 1
    m := m
    M := 1
    lowerBound := 0
  }
  have hf_conv : ConvexOn ℝ Set.univ f := by
    simpa only [f, sub_zero] using convexOn_half_sq_sub 0
  have hfShift_conv : ConvexOn ℝ Set.univ fShift := convexOn_half_sq_sub 1
  have hx1_norm : ‖x1‖ = 1 / 2 := by rw [norm_toLp_fin1]; norm_num
  have hg1_norm : ‖g1‖ = 1 := by rw [norm_toLp_fin1]; norm_num
  have hp1_norm : ‖p1‖ = 1 := by rw [norm_toLp_fin1]; norm_num
  have hinner_1d : ∀ u v : E, inner ℝ u v = u.ofLp 0 * v.ofLp 0 := fun u v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
    ring
  have hsub_f : ∀ x g : E,
      g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x ↔ g = x := by
    intro x g
    rw [TauCeti.mem_subdifferential_coe_iff]
    constructor
    · intro hg
      have h1 := hg (x + (g - x))
      simp only [innerₗ_apply_apply, add_sub_cancel] at h1
      rw [hinner_1d] at h1
      dsimp [f] at h1
      rw [PiLp.sub_apply] at h1
      have hg0 : g.ofLp 0 - x.ofLp 0 = 0 := by nlinarith [sq_nonneg (g.ofLp 0 - x.ofLp 0)]
      ext i; fin_cases i; dsimp; linarith
    · rintro rfl y
      simp only [innerₗ_apply_apply]
      rw [hinner_1d]
      dsimp [f]
      rw [PiLp.sub_apply]
      nlinarith [sq_nonneg (y.ofLp 0 - g.ofLp 0)]
  have hsub_fShift0 : ∀ g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (fShift z : EReal)) 0,
      g = g1 := fun g hg ↦ by
    have h1 := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) fShift).1 hg (g - g1)
    simp only [innerₗ_apply_apply, sub_zero] at h1
    rw [hinner_1d] at h1
    have hg1_0 : g1.ofLp 0 = -1 := rfl
    dsimp [fShift] at h1
    rw [PiLp.sub_apply, hg1_0] at h1
    have hg0 : g.ofLp 0 + 1 = 0 := by nlinarith [sq_nonneg (g.ofLp 0 + 1)]
    ext i; fin_cases i; dsimp; rw [hg1_0]; linarith
  have hpt : (0 : E) + (1 / 2 : ℝ) • p1 = x1 := by
    ext i; fin_cases i
    change (0 : ℝ) + (1 / 2 : ℝ) * 1 = 1 / 2
    norm_num
  have hxSeq_succ : ∀ k ≥ kBar, xSeq (k + 1) = (1 / 2 : ℝ) • xSeq k := fun k hk ↦ by
    have h1 : ¬ k + 1 < kBar := by omega
    have h2 : ¬ k < kBar := by omega
    simp only [xSeq, h1, h2, ↓reduceIte]
    rw [show k + 1 - kBar = (k - kBar) + 1 by omega, pow_succ', mul_smul]
  have hf_half : ∀ z : E, f ((1 / 2 : ℝ) • z) = (1 / 4 : ℝ) * f z := fun z ↦ by
    change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * z.ofLp 0) ^ 2 = (1 / 4 : ℝ) * ((1 / 2 : ℝ) * z.ofLp 0 ^ 2)
    ring
  have hA2_gBar : ∀ k : ℕ, run.gBar k ∈ TauCeti.subdifferential (innerₗ E)
      (fun z ↦ (run.fIter (k + 1) z : EReal)) (run.x k) := by
    intro k
    dsimp [run]
    rcases lt_trichotomy k (kBar - 1) with hlt | heq | hgt
    · have h1 : k + 1 ≠ kBar := by omega
      have h3 : k < kBar := by omega
      simp only [hlt, h1, ↓reduceIte]
      rw [hsub_f]
      simp [xSeq, h3]
    · subst heq
      have h1 : kBar - 1 + 1 = kBar := by omega
      have h2 : ¬ kBar - 1 < kBar - 1 := by omega
      have h3 : kBar - 1 < kBar := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro y
      simp only [xSeq, h3, ↓reduceIte, innerₗ_apply_apply, sub_zero]
      rw [hinner_1d]
      change (1 / 2 : ℝ) * (0 - 1) ^ 2 + y.ofLp 0 * (-1) ≤ (1 / 2 : ℝ) * (y.ofLp 0 - 1) ^ 2
      nlinarith [sq_nonneg (y.ofLp 0)]
    · have h1 : k + 1 ≠ kBar := by omega
      have h2 : ¬ k < kBar - 1 := by omega
      have h3 : k ≠ kBar - 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      exact (hsub_f (xSeq k) (xSeq k)).2 rfl
  have hA2_p_low : ∀ k : ℕ, run.m * ‖run.gBar k‖ ≤ ‖run.p k‖ := fun k ↦ by
    dsimp [run]; split_ifs <;> simp [m, hg1_norm, hp1_norm]
  have hA2_p_high : ∀ k : ℕ, ‖run.p k‖ ≤ run.M * ‖run.gBar k‖ := fun k ↦ by
    dsimp [run]; split_ifs <;> simp [hg1_norm, hp1_norm]
  have hA2_desc : ∀ k : ℕ, ∀ g ∈ TauCeti.subdifferential (innerₗ E)
      (fun z ↦ (run.fIter (k + 1) z : EReal)) (run.x k),
      inner ℝ g (run.p k) ≤ -(run.m / 2) * ‖run.gBar k‖ ^ 2 := by
    intro k g hg
    dsimp [run] at hg ⊢
    rcases lt_trichotomy k (kBar - 1) with hlt | heq | hgt
    · simp only [hlt, ↓reduceIte]; simp
    · subst heq
      have h1 : kBar - 1 + 1 = kBar := by omega
      have h2 : ¬ kBar - 1 < kBar - 1 := by omega
      have h3 : kBar - 1 < kBar := by omega
      simp only [h1, h2, ↓reduceIte] at hg ⊢
      simp only [xSeq, h3, ↓reduceIte] at hg
      rw [hsub_fShift0 g hg, hinner_1d]
      simp only [g1, p1, m, hg1_norm]
      change (-1 : ℝ) * 1 ≤ -(1 / 2) * 1 ^ 2
      norm_num
    · have h1 : k + 1 ≠ kBar := by omega
      have h2 : ¬ k < kBar - 1 := by omega
      have h3 : k ≠ kBar - 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte] at hg ⊢
      rw [(hsub_f (xSeq k) g).1 hg]
      simp only [m, inner_neg_right, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖xSeq k‖]
  have hf0 : f 0 = 0 := by dsimp [f]; norm_num
  have hfx1 : f x1 = 1 / 8 := by dsimp [f, x1]; norm_num
  have hfs0 : fShift 0 = 1 / 2 := by dsimp [fShift]; norm_num
  have hfsx1 : fShift x1 = 1 / 8 := by dsimp [fShift, x1]; norm_num
  have hxkBar : xSeq kBar = x1 := by dsimp [xSeq]; simp
  have hS1_f : ∀ k : ℕ, run.fTilde k (run.x k) - run.fIter k (run.x k) ≤ run.β * h (run.N k) := by
    intro k
    dsimp [run, h]
    by_cases heq : k = kBar - 1
    · subst heq
      have hne : kBar - 1 ≠ kBar := by omega
      have h2 : kBar - 1 < kBar := by omega
      simp only [hne, ↓reduceIte, xSeq, h2, hf0, hfs0]
      have hpow : (2 : ℝ) ^ kBar * (1 / 2 : ℝ) ^ (kBar - 1 + 1) = 1 := by
        rw [show kBar - 1 + 1 = kBar by omega, ← mul_pow]; norm_num
      linarith
    · by_cases hk : k = kBar
      · subst hk
        simp only [heq, ↓reduceIte, hxkBar, hfx1, hfsx1]
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ kBar * (1 / 2 : ℝ) ^ (kBar + 1) by positivity]
      · simp only [heq, hk, ↓reduceIte]
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ kBar * (1 / 2 : ℝ) ^ (k + 1) by positivity]
  have hS3_arm : ∀ k : ℕ, run.fIter (k + 1) (run.x k + run.α k • run.p k) - run.fTilde k (run.x k) ≤
      -run.γ * run.α k * ‖run.p k‖ ^ 2 := by
    intro k
    dsimp [run]
    rcases lt_trichotomy k (kBar - 1) with hlt | heq | hgt
    · have h1 : k + 1 ≠ kBar := by omega
      have h2 : k ≠ kBar - 1 := by omega
      have h3 : k < kBar := by omega
      simp only [hlt, h1, h2, ↓reduceIte]
      simp [xSeq, h3]
    · subst heq
      have h1 : kBar - 1 + 1 = kBar := by omega
      have h3 : kBar - 1 < kBar := by omega
      simp only [h1, ↓reduceIte]
      simp only [xSeq, h3, lt_irrefl, ↓reduceIte]
      rw [hpt]; simp [fShift, x1, γ, hp1_norm]; norm_num
    · have h1 : k + 1 ≠ kBar := by omega
      have h2 : ¬ k < kBar - 1 := by omega
      have h3 : k ≠ kBar - 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      have hstep_pt : xSeq k + (1 / 2 : ℝ) • -xSeq k = (1 / 2 : ℝ) • xSeq k := by module
      rw [hstep_pt, hf_half, norm_neg]
      have hnn : 0 ≤ f (xSeq k) := by dsimp [f]; positivity
      have hnorm_eq : ‖xSeq k‖ ^ 2 = 2 * f (xSeq k) := by
        dsimp [f]; rw [EuclideanSpace.norm_sq_eq]; simp
      dsimp [γ]
      linarith
  set θ₀ : ℝ := (1 / 2 : ℝ) ^ (kBar + 1)
  have hθ₀_pos : 0 < θ₀ := by positivity
  have hθ₀_le : θ₀ ≤ 1 / 4 := by
    have hp : (1 / 2 : ℝ) ^ (kBar + 1) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hdiffH : ∀ j : ℕ, (1 / 2 : ℝ) ^ (j + 2) - (1 / 2 : ℝ) ^ (j + 1) =
      -((1 / 2 : ℝ) ^ (j + 2)) := fun j ↦ by rw [pow_succ]; ring
  have hΦ_tilde_le : ∀ k : ℕ,
      (1 / 2 : ℝ) ^ (kBar + 1) * run.fTilde k (run.x k) +
        (1 - (1 / 2 : ℝ) ^ (kBar + 1)) * h (run.Ntilde k) -
      ((1 / 2 : ℝ) ^ (kBar + 1) * run.fIter k (run.x k) +
        (1 - (1 / 2 : ℝ) ^ (kBar + 1)) * h (run.N k)) ≤
      (1 - 1 / 2) / 2 * (h (run.Ntilde k) - h (run.N k)) := by
    intro k
    dsimp [run, h]
    change θ₀ * (if k = kBar - 1 then fShift else f) (xSeq k) +
        (1 - θ₀) * (1 / 2 : ℝ) ^ (k + 2) -
      (θ₀ * (if k = kBar then fShift else f) (xSeq k) +
        (1 - θ₀) * (1 / 2 : ℝ) ^ (k + 1)) ≤
      (1 - 1 / 2) / 2 * ((1 / 2 : ℝ) ^ (k + 2) - (1 / 2 : ℝ) ^ (k + 1))
    have hH_pos : 0 < (1 / 2 : ℝ) ^ (k + 2) := by positivity
    have hmul_eq : ∀ (v : ℝ) (j : ℕ),
        θ₀ * v + (1 - θ₀) * (1 / 2 : ℝ) ^ (j + 2) -
          (θ₀ * v + (1 - θ₀) * (1 / 2 : ℝ) ^ (j + 1)) =
        -(1 - θ₀) * ((1 / 2 : ℝ) ^ (j + 2)) := fun v j ↦ by
      have : (1 / 2 : ℝ) ^ (j + 1) = 2 * (1 / 2 : ℝ) ^ (j + 2) := by rw [pow_succ]; ring
      rw [this]; ring
    rcases lt_trichotomy k (kBar - 1) with hlt | heq | hgt
    · have h1 : k ≠ kBar := by omega
      have h2 : k ≠ kBar - 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [hmul_eq, hdiffH k]
      nlinarith
    · subst heq
      have h1 : kBar - 1 ≠ kBar := by omega
      have h2 : kBar - 1 < kBar := by omega
      simp only [h1, xSeq, h2, ↓reduceIte]
      have hH_eq : (1 / 2 : ℝ) ^ (kBar - 1 + 2) = θ₀ := by dsimp [θ₀]; congr 1; omega
      have hpow_eq : (1 / 2 : ℝ) ^ (kBar - 1 + 1) = 2 * θ₀ := by
        rw [show kBar - 1 + 1 = kBar by omega]; dsimp [θ₀]; rw [pow_succ]; ring
      rw [hf0, hfs0, hdiffH (kBar - 1), hH_eq, hpow_eq]
      nlinarith
    · have h1 : k ≠ kBar - 1 := by omega
      simp only [h1, ↓reduceIte]
      by_cases hk0 : k = kBar
      · subst hk0
        simp only [↓reduceIte, hxkBar, hfx1, hfsx1]
        rw [hmul_eq, hdiffH kBar]
        nlinarith
      · simp only [hk0, ↓reduceIte]
        rw [hmul_eq, hdiffH k]
        nlinarith
  have hS3_Φ : ∀ k : ℕ,
      let Φ_next := run.θ (k + 1) * run.fIter (k + 1) (run.x k + run.α k • run.p k) +
        (1 - run.θ (k + 1)) * h (run.N (k + 1))
      let Φ_cur := run.θ (k + 1) * run.fIter k (run.x k) + (1 - run.θ (k + 1)) * h (run.N k)
      Φ_next - Φ_cur ≤ (1 - run.r) / 2 * (h (run.Ntilde k) - h (run.N k)) := by
    intro k
    have harm := hS3_arm k
    have hq : 0 ≤ run.γ * run.α k * ‖run.p k‖ ^ 2 := by
      dsimp [run]; positivity
    have hft_le : run.fIter (k + 1) (run.x k + run.α k • run.p k) ≤ run.fTilde k (run.x k) := by
      linarith
    have hbase := hΦ_tilde_le k
    change (1 / 2 : ℝ) ^ (kBar + 1) * run.fIter (k + 1) (run.x k + run.α k • run.p k) +
        (1 - (1 / 2 : ℝ) ^ (kBar + 1)) * h (run.Ntilde k) -
      ((1 / 2 : ℝ) ^ (kBar + 1) * run.fIter k (run.x k) +
        (1 - (1 / 2 : ℝ) ^ (kBar + 1)) * h (run.N k)) ≤
      (1 - 1 / 2) / 2 * (h (run.Ntilde k) - h (run.N k))
    have hθ_nn : 0 ≤ (1 / 2 : ℝ) ^ (kBar + 1) := by positivity
    nlinarith
  have hS4 : ∀ k : ℕ, run.x (k + 1) = run.x k + run.α k • run.p k := by
    intro k
    dsimp [run]
    rcases lt_trichotomy k (kBar - 1) with hlt | heq | hgt
    · have h1 : k + 1 < kBar := by omega
      have h2 : k < kBar := by omega
      simp only [hlt, ↓reduceIte]
      simp only [xSeq, h1, h2, ↓reduceIte]
      simp
    · subst heq
      have h1 : ¬ kBar - 1 + 1 < kBar := by omega
      have h2 : kBar - 1 < kBar := by omega
      have h3 : ¬ kBar - 1 < kBar - 1 := by omega
      simp only [h3, ↓reduceIte]
      simp only [xSeq, h1, h2, ↓reduceIte, show kBar - 1 + 1 - kBar = 0 by omega, pow_zero,
        one_smul]
      exact hpt.symm
    · have h1 : ¬ k < kBar - 1 := by omega
      have h2 : k ≠ kBar - 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [hxSeq_succ k (by omega)]
      module
  have htraj : IsIRNSTrajectory h f run :=
    ⟨⟨by dsimp [run]; positivity,
        by dsimp [run]; exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩,
      ⟨by norm_num, by norm_num⟩,
      by dsimp [run]; positivity,
      by norm_num [γ], by norm_num [γ],
      by norm_num [m], by norm_num [m],
      fun N ↦ by dsimp [h]; positivity,
      fun a b hab ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) hab,
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      hf_conv, fun z ↦ by dsimp [f]; positivity,
      fun k ↦ by dsimp [run]; split_ifs <;> assumption,
      fun k z ↦ by dsimp [run]; split_ifs <;> (dsimp [f, fShift]; positivity),
      fun k ↦ by dsimp [run]; split_ifs <;> assumption,
      fun k z ↦ by dsimp [run]; split_ifs <;> (dsimp [f, fShift]; positivity),
      hA2_gBar, hA2_p_low, hA2_p_high, hA2_desc,
      fun _ ↦ by dsimp [run]; omega,
      fun k ↦ by
        dsimp [run, h]
        rw [pow_succ]
        linarith [show (0 : ℝ) ≤ (1 / 2) ^ (k + 2) by positivity],
      hS1_f,
      fun k ↦ by
        have hcond := hΦ_tilde_le k
        dsimp [run] at hcond ⊢
        simp only [hcond, ↓reduceIte],
      fun _ ↦ by dsimp [run]; omega,
      fun _ ↦ ⟨by norm_num, by norm_num⟩,
      hS3_arm,
      fun k ↦ by
        dsimp [run, h]
        have hstep : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ (k + 2) := le_rfl
        have hnn : 0 ≤ 1 * (1 / 2 : ℝ) ^ 2 * ‖run.p k‖ ^ 2 := by positivity
        linarith,
      hS3_Φ,
      hS4⟩
  have hx_in_D : ∀ k : ℕ, run.x k ∈ D := fun k ↦ by
    dsimp [run, xSeq, D]
    rw [Metric.mem_closedBall, dist_zero_right]
    split_ifs
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), hx1_norm]
      have hpow : (1 / 2 : ℝ) ^ (k - kBar) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      linarith
  have ht_eq_zero : ∀ k : ℕ, k ≠ kBar - 1 →
      sublevelError f run.fIter run.fTilde Dtilde k = 0 := fun k hk ↦ by
    have hk1 : k + 1 ≠ kBar := by omega
    rw [sublevelError_apply]
    have hset : {r : ℝ | ∃ x ∈ Dtilde, ∃ y ∈ Dtilde,
        |f x - run.fIter (k + 1) x| + |f y - run.fTilde k y| = r} = {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, run, hk1, hk, ↓reduceIte, sub_self,
        abs_zero, add_zero]
      exact ⟨fun ⟨_, _, _, _, hr⟩ ↦ hr.symm,
        fun hr ↦ ⟨0, by simp [Dtilde], 0, by simp [Dtilde], hr.symm⟩⟩
    rw [hset, csSup_singleton]
  have ht_bdd : sublevelError f run.fIter run.fTilde Dtilde (kBar - 1) ≤ tBar := by
    rw [sublevelError_apply]
    have hk1 : kBar - 1 + 1 = kBar := Nat.sub_add_cancel hkBar_pos
    refine csSup_le ⟨1, 0, by simp [Dtilde], 0, by simp [Dtilde], ?_⟩ ?_
    · simp only [run, hk1, ↓reduceIte]
      simp [f, fShift]
      norm_num
    rintro r ⟨x, hx, y, hy, rfl⟩
    simp only [run, hk1, ↓reduceIte]
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    have hbound_pt : ∀ z : E, ‖z‖ ≤ 3 → |f z - fShift z| ≤ 4 := fun z hz ↦ by
      have hz0 : |z 0| ≤ 3 := by
        have h1 : |z 0| ≤ ‖z‖ := by
          simpa using PiLp.norm_apply_le z (0 : Fin 1)
        linarith
      have hdiff : f z - fShift z = z 0 - 1 / 2 := by dsimp [f, fShift]; ring
      rw [hdiff]
      calc |z 0 - 1 / 2| ≤ |z 0| + |1 / 2| := abs_sub _ _
        _ ≤ 3 + 1 / 2 := by linarith [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        _ ≤ 4 := by norm_num
    have hbx := hbound_pt x hx
    have hby := hbound_pt y hy
    dsimp [tBar]
    linarith
  have ht_summ : Summable fun k ↦ sublevelError f run.fIter run.fTilde Dtilde k := by
    refine summable_of_ne_finset_zero (s := {kBar - 1}) fun k hk ↦ ?_
    exact ht_eq_zero k (Finset.notMem_singleton.1 hk)
  have ht_sum_le : ∑' k, sublevelError f run.fIter run.fTilde Dtilde k ≤ tBar := by
    rw [tsum_eq_single (kBar - 1) fun k hk ↦ ht_eq_zero k hk]
    exact ht_bdd
  have hval_kBar : ε < f (run.x kBar) - f 0 := by
    simp only [run, xSeq, lt_irrefl, ↓reduceIte, tsub_self, pow_zero, one_smul, f, x1,
      PiLp.zero_apply, ε]
    norm_num
  have hx0 : run.x 0 = 0 := by
    simp [run, xSeq, show 0 < kBar by omega]
  exact ⟨run, htraj, hx0, rfl, rfl, hx_in_D, fun _ ↦ le_rfl, ht_summ, ht_sum_le, hval_kBar⟩

end ComplexityBounds

section FiniteSumCorollary

/-- **Finite-sample attainment (Corollary 3.1 preamble)**: when `h = finiteSumInfeasibility Nmax`
(`0 < Nmax`) and `run.N k ≤ run.Ntilde k ≤ Nmax` along an `IR-NS` trajectory, `h(N_k) → 0`
implies that `run.N k = Nmax` and `run.Ntilde k = Nmax` for all sufficiently large `k`. -/
theorem eventually_eq_Nmax_of_finiteSum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nmax : ℕ} (hNmax : 0 < Nmax) {f : E → ℝ} {run : IRNSRun E}
    (hrun : IsIRNSTrajectory (finiteSumInfeasibility Nmax) f run)
    (hNt_le : ∀ k : ℕ, run.Ntilde k ≤ Nmax) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, run.N k = Nmax ∧ run.Ntilde k = Nmax := by
  obtain ⟨_, _, _, _, htend_h⟩ := summable_and_tendsto_zero_h hrun
  have hNmax_pos : (0 : ℝ) < Nmax := Nat.cast_pos.2 hNmax
  have hev : ∀ᶠ k in atTop, finiteSumInfeasibility Nmax (run.N k) < (Nmax : ℝ)⁻¹ :=
    htend_h.eventually (gt_mem_nhds (inv_pos.2 hNmax_pos))
  rw [eventually_atTop] at hev
  obtain ⟨k₀, hk₀⟩ := hev
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hNk_le : run.N k ≤ Nmax := (hrun.N_le_Ntilde k).trans (hNt_le k)
  have hNk_eq : run.N k = Nmax := by
    by_contra hne
    have hlt : run.N k < Nmax := lt_of_le_of_ne hNk_le hne
    have hpos : 1 ≤ Nmax - run.N k := Nat.sub_pos_of_lt hlt
    have hval : finiteSumInfeasibility Nmax (run.N k) =
        ((Nmax - run.N k : ℕ) : ℝ) / (Nmax : ℝ) := by
      simp [finiteSumInfeasibility_apply, hNk_le]
    have hge : (Nmax : ℝ)⁻¹ ≤ finiteSumInfeasibility Nmax (run.N k) := by
      rw [hval, inv_eq_one_div]
      refine div_le_div_of_nonneg_right ?_ hNmax_pos.le
      exact_mod_cast hpos
    linarith [hk₀ k hk]
  have hNt_eq : run.Ntilde k = Nmax :=
    le_antisymm (hNt_le k) (hNk_eq ▸ hrun.N_le_Ntilde k)
  exact ⟨hNk_eq, hNt_eq⟩

/-- **Strong convexity implies Assumption A1 for arbitrary finite-sum subsamples
(Corollary 3.1 preamble, line 476)**:
if `f_i : E → ℝ` (`i < Nmax`, `0 < Nmax`) are `μ_i`-strongly convex (`μ_i > 0`) on a
finite-dimensional real inner product space `E`, then there exists a uniform lower bound `C : ℝ`
such that every `f_i` is continuous, convex, and bounded below by `C`, and every arbitrary
nonempty finite-sum subsample average `saaObjective (fun x i ↦ fItem i x) idx N`
(`0 < N`, `∀ j < N, idx j < Nmax`) is convex and bounded below by `C`. -/
theorem exists_uniform_lowerBound_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Nmax : ℕ} (hNmax : 0 < Nmax) {fItem : ℕ → E → ℝ} {μ : ℕ → ℝ}
    (hμ_pos : ∀ i ∈ Finset.range Nmax, 0 < μ i)
    (hfItem_sc : ∀ i ∈ Finset.range Nmax, StrongConvexOn Set.univ (μ i) (fItem i)) :
    ∃ C : ℝ,
      (∀ i ∈ Finset.range Nmax, Continuous (fItem i) ∧ ConvexOn ℝ Set.univ (fItem i) ∧
        ∀ x : E, C ≤ fItem i x) ∧
      (∀ (N : ℕ) (idx : ℕ → ℕ), 0 < N → (∀ j < N, idx j < Nmax) →
        ConvexOn ℝ Set.univ (saaObjective (fun x i ↦ fItem i x) idx N) ∧
        ∀ x : E, C ≤ saaObjective (fun x i ↦ fItem i x) idx N x) := by
  have hconv_i : ∀ i ∈ Finset.range Nmax, ConvexOn ℝ Set.univ (fItem i) := fun i hi ↦
    strongConvexOn_zero.1 ((hfItem_sc i hi).mono (hμ_pos i hi).le)
  have hbdd_i : ∀ i ∈ Finset.range Nmax, ∃ c : ℝ, ∀ x : E, c ≤ fItem i x := fun i hi ↦ by
    obtain ⟨c, hc⟩ := bddBelow_of_strongConvexOn (hfItem_sc i hi) (hμ_pos i hi)
    exact ⟨c, fun x ↦ hc ⟨x, rfl⟩⟩
  choose cItem hcItem using hbdd_i
  let C : ℝ := (Finset.range Nmax).inf' (Finset.nonempty_range_iff.2 hNmax.ne')
    fun i ↦ if hi : i ∈ Finset.range Nmax then cItem i hi else 0
  have hC_le : ∀ i ∈ Finset.range Nmax, ∀ x : E, C ≤ fItem i x := fun i hi x ↦ by
    have h1 : C ≤ if h : i ∈ Finset.range Nmax then cItem i h else 0 :=
      Finset.inf'_le (f := fun i ↦ if hi : i ∈ Finset.range Nmax then cItem i hi else 0) hi
    simp only [hi, ↓reduceDIte] at h1
    exact h1.trans (hcItem i hi x)
  refine ⟨C, fun i hi ↦ ⟨continuousOn_univ.1 ((hconv_i i hi).continuousOn isOpen_univ),
    hconv_i i hi, hC_le i hi⟩, fun N idx hN hidx ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun x ↦ ?_⟩
  · simp only [saaObjective_apply, smul_eq_mul]
    have hsum : ∑ j ∈ Finset.range N, fItem (idx j) (a • x + b • y) ≤
        ∑ j ∈ Finset.range N, (a * fItem (idx j) x + b * fItem (idx j) y) :=
      Finset.sum_le_sum fun j hj ↦ by
        have hmem : idx j ∈ Finset.range Nmax := Finset.mem_range.2 (hidx j (Finset.mem_range.1 hj))
        simpa only [smul_eq_mul] using (hconv_i (idx j) hmem).2 (mem_univ x) (mem_univ y) ha hb hab
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_pos.2 hN_pos).le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add] at hmul
    linarith
  · rw [saaObjective_apply]
    have hsum : (N : ℝ) * C ≤ ∑ j ∈ Finset.range N, fItem (idx j) x := by
      have := Finset.sum_le_sum fun j (hj : j ∈ Finset.range N) ↦
        hC_le (idx j) (Finset.mem_range.2 (hidx j (Finset.mem_range.1 hj))) x
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    calc C = (N : ℝ)⁻¹ * ((N : ℝ) * C) := by field_simp [hN_pos.ne']
      _ ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, fItem (idx j) x :=
        mul_le_mul_of_nonneg_left hsum (inv_pos.2 hN_pos).le

/-- **Corollary 3.1 (lines 477–480, finite-sum convergence and complexity)**:
Suppose `f = (Nmax : ℝ)⁻¹ * ∑ i ∈ Finset.range Nmax, f_i` (`0 < Nmax`), where each `f_i : E → ℝ`
is `μ_i`-strongly convex (`μ_i > 0`) on a finite-dimensional real inner product space `E`. Along
any valid `IR-NS` trajectory with `h = finiteSumInfeasibility Nmax`, `run.Ntilde k ≤ Nmax`, and
arbitrary pre-`Nmax` subsampling that agrees with the full finite sum `f` whenever `N_k = Nmax`
or `\tilde{N}_{k+1} = Nmax`:
1. If `¬ Summable run.α`, then there exists an accumulation point `xStar` of `run.x` which is a
   global minimizer of `f`.
2. There exist a global minimizer `xStar` of `f`, a finite full-sample attainment index `k₀`, and
   a diameter bound `R > 0`—all independent of `αBar` and `ε`—such that `run.N k = Nmax` and
   `run.Ntilde k = Nmax` for all `k ≥ k₀`, and whenever `αBar ≤ run.α k` for all `k` (`0 < αBar`)
   and `0 < ε`, letting
   `kBar := k₀ + complexityBound R 0 (f (run.x k₀)) (f xStar) (run.γ * run.m ^ 2) αBar ε`:
   - there exists `kStop` with `k₀ ≤ kStop ≤ kBar`, `‖run.gBar kStop‖ ≤ ε / R`, and exact
     `ε`-suboptimality `f (run.x kStop) - f xStar ≤ ε`;
   - by monotone full-sample descent for `k ≥ k₀`, every `k ≥ kBar` satisfies
     `f (run.x k) - f xStar ≤ ε`. -/
theorem finiteSum_convergence_and_complexity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Nmax : ℕ} (hNmax : 0 < Nmax) {fItem : ℕ → E → ℝ} {μ : ℕ → ℝ}
    (hμ_pos : ∀ i ∈ Finset.range Nmax, 0 < μ i)
    (hfItem_sc : ∀ i ∈ Finset.range Nmax, StrongConvexOn Set.univ (μ i) (fItem i))
    {run : IRNSRun E}
    (hrun : IsIRNSTrajectory (finiteSumInfeasibility Nmax)
      (saaObjective (fun x i ↦ fItem i x) id Nmax) run)
    (hNt_le : ∀ k : ℕ, run.Ntilde k ≤ Nmax)
    (hfIter_full : ∀ k : ℕ, run.N k = Nmax →
      run.fIter k = saaObjective (fun x i ↦ fItem i x) id Nmax)
    (hfTilde_full : ∀ k : ℕ, run.Ntilde k = Nmax →
      run.fTilde k = saaObjective (fun x i ↦ fItem i x) id Nmax)
    (hα_div : ¬ Summable run.α) :
    let f := saaObjective (fun x i ↦ fItem i x) id Nmax
    (∃ xStar : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i ↦ run.x (φ i)) atTop (𝓝 xStar) ∧ IsMinOn f Set.univ xStar) ∧
    (∃ (xStar : E) (k₀ : ℕ) (R : ℝ),
      IsMinOn f Set.univ xStar ∧
      (∀ k ≥ k₀, run.N k = Nmax ∧ run.Ntilde k = Nmax) ∧
      0 < R ∧
      ∀ {αBar ε : ℝ}, 0 < αBar → (∀ k : ℕ, αBar ≤ run.α k) → 0 < ε →
        let kBar : ℕ :=
          k₀ + complexityBound R 0 (f (run.x k₀)) (f xStar) (run.γ * run.m ^ 2) αBar ε
        (∃ kStop, k₀ ≤ kStop ∧ kStop ≤ kBar ∧
          ‖run.gBar kStop‖ ≤ ε / R ∧
          f (run.x kStop) - f xStar ≤ ε) ∧
        (∀ k ≥ kBar, f (run.x k) - f xStar ≤ ε)) := by
  intro f
  have hNmax_pos : (0 : ℝ) < Nmax := Nat.cast_pos.2 hNmax
  let μAvg : ℝ := (Nmax : ℝ)⁻¹ * ∑ i ∈ Finset.range Nmax, μ i
  have hμAvg_pos : 0 < μAvg :=
    mul_pos (inv_pos.2 hNmax_pos)
      (Finset.sum_pos hμ_pos (Finset.nonempty_range_iff.2 hNmax.ne'))
  have hf_sc : StrongConvexOn Set.univ μAvg f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, saaObjective_apply, id_eq, smul_eq_mul]
    have hsum : ∑ i ∈ Finset.range Nmax, fItem i (a • x + b • y) ≤
        ∑ i ∈ Finset.range Nmax,
          (a * fItem i x + b * fItem i y - a * b * (μ i / 2 * ‖x - y‖ ^ 2)) :=
      Finset.sum_le_sum fun i hi ↦ by
        simpa only [smul_eq_mul] using
          (hfItem_sc i hi).2 (mem_univ x) (mem_univ y) ha hb hab
    have hsum_rhs : ∑ i ∈ Finset.range Nmax,
          (a * fItem i x + b * fItem i y - a * b * (μ i / 2 * ‖x - y‖ ^ 2)) =
        a * ∑ i ∈ Finset.range Nmax, fItem i x +
          b * ∑ i ∈ Finset.range Nmax, fItem i y -
          a * b * ((∑ i ∈ Finset.range Nmax, μ i) / 2 * ‖x - y‖ ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    have hmul := mul_le_mul_of_nonneg_left (hsum.trans_eq hsum_rhs) (inv_pos.2 hNmax_pos).le
    calc (Nmax : ℝ)⁻¹ * ∑ i ∈ Finset.range Nmax, fItem i (a • x + b • y)
        ≤ (Nmax : ℝ)⁻¹ *
            (a * ∑ i ∈ Finset.range Nmax, fItem i x +
              b * ∑ i ∈ Finset.range Nmax, fItem i y -
              a * b * ((∑ i ∈ Finset.range Nmax, μ i) / 2 * ‖x - y‖ ^ 2)) := hmul
      _ = a * ((Nmax : ℝ)⁻¹ * ∑ i ∈ Finset.range Nmax, fItem i x) +
            b * ((Nmax : ℝ)⁻¹ * ∑ i ∈ Finset.range Nmax, fItem i y) -
            a * b * (μAvg / 2 * ‖x - y‖ ^ 2) := by
          dsimp [μAvg]; ring
  obtain ⟨k₀, hk₀⟩ := eventually_eq_Nmax_of_finiteSum hNmax hrun hNt_le
  have hf_tail_iter : ∀ k ≥ k₀, run.fIter k = f := fun k hk ↦ hfIter_full k (hk₀ k hk).1
  have hf_tail_tilde : ∀ k ≥ k₀, run.fTilde k = f := fun k hk ↦ hfTilde_full k (hk₀ k hk).2
  have htail_desc : ∀ k ≥ k₀,
      f (run.x (k + 1)) ≤ f (run.x k) - (run.γ * run.m ^ 2) * run.α k * ‖run.gBar k‖ ^ 2 := by
    intro k hk
    have hs := hrun.armijo_step k
    rw [← hrun.x_succ_eq k, hf_tail_iter (k + 1) (Nat.le_succ_of_le hk), hf_tail_tilde k hk] at hs
    have hlow : run.m * ‖run.gBar k‖ ≤ ‖run.p k‖ := hrun.m_norm_gBar_le k
    have hsq : run.m ^ 2 * ‖run.gBar k‖ ^ 2 ≤ ‖run.p k‖ ^ 2 := by
      have h := mul_self_le_mul_self (mul_nonneg hrun.m_pos.le (norm_nonneg _)) hlow
      simpa only [sq, mul_pow] using by nlinarith [h]
    have hmul : (run.γ * run.m ^ 2) * run.α k * ‖run.gBar k‖ ^ 2 ≤
        run.γ * run.α k * ‖run.p k‖ ^ 2 := by
      have hc : 0 ≤ run.γ * run.α k := mul_nonneg hrun.gamma_pos.le (hrun.alpha_mem k).1.le
      nlinarith
    linarith
  have htail_mono : ∀ {a b : ℕ}, k₀ ≤ a → a ≤ b → f (run.x b) ≤ f (run.x a) := by
    intro a b ha hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep := htail_desc (a + d) (by omega)
      have hquad : 0 ≤ (run.γ * run.m ^ 2) * run.α (a + d) * ‖run.gBar (a + d)‖ ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg hrun.gamma_pos.le (sq_nonneg _))
          (hrun.alpha_mem (a + d)).1.le) (sq_nonneg _)
      rw [← add_assoc]
      linarith [ih (by omega)]
  let C₂ : ℝ := (Finset.range (k₀ + 1)).sup' Finset.nonempty_range_add_one fun k ↦ f (run.x k)
  let D : Set E := {x : E | f x ≤ C₂}
  have hx_in_D : ∀ k : ℕ, run.x k ∈ D := fun k ↦ by
    dsimp [D]
    by_cases hk : k ≤ k₀
    · exact Finset.le_sup' (fun j ↦ f (run.x j)) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    · push Not at hk
      exact (htail_mono le_rfl hk.le).trans
        (Finset.le_sup' (fun j ↦ f (run.x j)) (Finset.mem_range.2 (Nat.lt_succ_self k₀)))
  let Dtilde : Set E := Metric.cthickening 1 D
  have hD_comp : IsCompact D := isCompact_sublevel_of_strongConvexOn hf_sc hμAvg_pos C₂
  have hDtilde_comp : IsCompact Dtilde := hD_comp.cthickening
  have hD_sub : D ⊆ interior Dtilde := fun x hx ↦
    mem_interior.2 ⟨Metric.ball x 1, fun y hy ↦
      Metric.mem_cthickening_of_dist_le y x 1 D hx (Metric.mem_ball.1 hy).le,
      Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  have ht_zero_tail : ∀ k ≥ k₀, sublevelError f run.fIter run.fTilde Dtilde k = 0 := fun k hk ↦ by
    rw [sublevelError_apply]
    have hset : {r : ℝ | ∃ x ∈ Dtilde, ∃ y ∈ Dtilde,
        |f x - run.fIter (k + 1) x| + |f y - run.fTilde k y| = r} = {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
        hf_tail_iter (k + 1) (Nat.le_succ_of_le hk), hf_tail_tilde k hk, sub_self, abs_zero,
        add_zero]
      exact ⟨fun ⟨_, _, _, _, hr⟩ ↦ hr.symm,
        fun hr ↦ ⟨run.x 0, interior_subset (hD_sub (hx_in_D 0)),
          run.x 0, interior_subset (hD_sub (hx_in_D 0)), hr.symm⟩⟩
    rw [hset, csSup_singleton]
  have ht_summ : Summable fun k ↦ sublevelError f run.fIter run.fTilde Dtilde k :=
    summable_of_ne_finset_zero (s := Finset.range k₀) fun k hk ↦
      ht_zero_tail k (not_lt.1 (Finset.mem_range.not.1 hk))
  obtain ⟨xStar, hxStar_mem, φ, hφ_mono, hx_tend, hmin⟩ :=
    exists_cluster_point_isMinOn_of_summable hrun hD_comp hDtilde_comp hD_sub hx_in_D hα_div ht_summ
  let R : ℝ := max 1 (Metric.diam D)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_diam : Metric.diam D ≤ R := le_max_right _ _
  refine ⟨⟨xStar, φ, hφ_mono, hx_tend, hmin⟩, xStar, k₀, R, hmin, hk₀, hR_pos,
    fun {αBar ε} hαBar hα_ge hε ↦ ?_⟩
  intro kBar
  let η : ℝ := run.γ * run.m ^ 2
  have hη_pos : 0 < η := mul_pos hrun.gamma_pos (sq_pos_of_pos hrun.m_pos)
  let K : ℕ := complexityBound R 0 (f (run.x k₀)) (f xStar) η αBar ε
  have hhex : ∃ j ≤ K, ‖run.gBar (k₀ + j)‖ ≤ ε / R := by
    by_contra hno
    push Not at hno
    have hε₁_pos : 0 < ε / R := div_pos hε hR_pos
    have hstep : ∀ j ∈ Finset.range (K + 1),
        η * αBar * (ε / R) ^ 2 ≤ f (run.x (k₀ + j)) - f (run.x (k₀ + (j + 1))) := fun j hj ↦ by
      have hj_le : j ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hg_gt : ε / R < ‖run.gBar (k₀ + j)‖ := hno j hj_le
      have hg_sq : (ε / R) ^ 2 ≤ ‖run.gBar (k₀ + j)‖ ^ 2 := by
        have := mul_self_le_mul_self hε₁_pos.le hg_gt.le
        simpa only [sq] using this
      have ha : αBar ≤ run.α (k₀ + j) := hα_ge (k₀ + j)
      have hdesc := htail_desc (k₀ + j) (Nat.le_add_right k₀ j)
      have hmul : η * αBar * (ε / R) ^ 2 ≤ η * run.α (k₀ + j) * ‖run.gBar (k₀ + j)‖ ^ 2 := by
        calc η * αBar * (ε / R) ^ 2
            ≤ η * run.α (k₀ + j) * (ε / R) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hη_pos.le) (sq_nonneg _)
          _ ≤ η * run.α (k₀ + j) * ‖run.gBar (k₀ + j)‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hg_sq (mul_nonneg hη_pos.le (hαBar.le.trans ha))
      rw [← add_assoc]
      linarith
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub' (fun j ↦ f (run.x (k₀ + j))) (K + 1), add_zero] at hsum
    have hmin_le : f xStar ≤ f (run.x (k₀ + (K + 1))) := hmin (mem_univ _)
    have hprod_pos : 0 < η * αBar * (ε / R) ^ 2 := by positivity
    have hdiv : ((K + 1 : ℕ) : ℝ) ≤ (f (run.x k₀) - f xStar) / (η * αBar * (ε / R) ^ 2) := by
      rw [le_div_iff₀ hprod_pos]
      linarith
    have hrew : (f (run.x k₀) - f xStar) / (η * αBar * (ε / R) ^ 2) =
        R ^ 2 * (0 + f (run.x k₀) - f xStar) / (η * αBar) * (ε ^ 2)⁻¹ := by
      field_simp [hR_pos.ne', hη_pos.ne', hαBar.ne', hε.ne']
      ring
    rw [hrew, Nat.cast_add, Nat.cast_one] at hdiv
    have hceil : R ^ 2 * (0 + f (run.x k₀) - f xStar) / (η * αBar) * (ε ^ 2)⁻¹ ≤ (K : ℝ) := by
      dsimp [K]
      rw [complexityBound_apply]
      exact Nat.le_ceil _
    linarith
  obtain ⟨j, hj_le, hg_le⟩ := hhex
  have hsub := (suboptimality_of_norm_gBar_le hrun hD_comp hDtilde_comp hD_sub hx_in_D
    hxStar_mem hR_pos hR_diam hε hg_le).2
  rw [ht_zero_tail (k₀ + j) (Nat.le_add_right k₀ j), mul_zero, add_zero] at hsub
  have hkStop_le : k₀ + j ≤ kBar := Nat.add_le_add_left hj_le k₀
  refine ⟨⟨k₀ + j, Nat.le_add_right k₀ j, hkStop_le, hg_le, hsub⟩, fun k hk ↦ ?_⟩
  exact (sub_le_sub_right (htail_mono (Nat.le_add_right k₀ j) (hkStop_le.trans hk)) (f xStar)).trans
    hsub

end FiniteSumCorollary

end Papers.arxiv_2103_13651
