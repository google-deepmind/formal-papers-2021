module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinpeng Li, Gaofeng Zong, "On the necessary
   and sufficient conditions for Peng's law of large numbers under sublinear expectations",
   arXiv:2106.00902, https://arxiv.org/abs/2106.00902. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00902.CanonicalTruncMean
public import Papers.arxiv_2106_00902.CanonicalMartingaleChebyshev

/-!
# Canonical Weak Law of Large Numbers (`Theorem 3.1`)

This module formalizes Theorem 3.1 (equations `(3.1)` and `(3.2)`) of Li and Zong
(`arXiv:2106.00902`), establishing the weak law of large numbers
on the canonical sample space `CanonicalSpace := ℕ → ℝ` under a kernel-generated i.i.d. credal law
family `canonicalIIDLawSet 𝓟₀` assuming only the first-moment tail vanishing condition
`n * V(|X₀| ≥ n) → 0`.

## Main declarations

* `Papers.arxiv_2106_00902.tendsto_lowerProb_canonicalPartialSum_div_mem_Icc`: Theorem 3.1,
  part 1 (equation `(3.1)`), proving convergence in lower capacity `v` of
  `Sₙ / n` to the moving interval `[underline{μ}ₙ - ε, overline{μ}ₙ + ε]`.
* `Papers.arxiv_2106_00902.tendsto_upperExpectation_canonicalPartialSum_div_sub_max`:
  Theorem 3.1, part 2 (equation `(3.2)`), proving uniform convergence of
  `𝔼^𝓟[φ(Sₙ / n)]` to `max_{underline{μ}ₙ ≤ μ ≤ overline{μ}ₙ} φ(μ)` for every `φ ∈ C_b(ℝ)`.

## Source correspondence

Reference: `main.tex` (Section 3, lines 235–249 and 446–505).

* `Theorem 3.1` (eq. `(3.1)`):
  `tendsto_lowerProb_canonicalPartialSum_div_mem_Icc`.
* `Theorem 3.1` (eq. `(3.2)`):
  `tendsto_upperExpectation_canonicalPartialSum_div_sub_max`.

## Formalization Notes

None.
-/

public section

open Finset Function MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2106_00902

/-! ### Canonical Weak Law of Large Numbers (`Theorem 3.1`) -/

section CanonicalWLLNSection

/-- **Theorem 3.1, part 1 (equation `(3.1)`)**:
If `n * V(|X₀| ≥ n) → 0` under `𝓟 = canonicalIIDLawSet 𝓟₀`, then for every `ε > 0`,
`v(underline{μ}_n - ε ≤ S_n / n ≤ overline{μ}_n + ε) → 1` as `n → ∞`. -/
theorem tendsto_lowerProb_canonicalPartialSum_div_mem_Icc
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν)
    (htail : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) *
      ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀)
        {ω | (n : ℝ) ≤ |canonicalRV 0 ω|}) Filter.atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      ProbabilityTheory.lowerProb (canonicalIIDLawSet 𝓟₀)
        {ω | lowerTruncMean (canonicalIIDLawSet 𝓟₀) n - ε ≤
              canonicalPartialSum n ω / (n : ℝ) ∧
            canonicalPartialSum n ω / (n : ℝ) ≤
              upperTruncMean (canonicalIIDLawSet 𝓟₀) n + ε})
      Filter.atTop (𝓝 1) := by
  let 𝓟 := canonicalIIDLawSet 𝓟₀
  have h𝓟_ne : 𝓟.Nonempty := by
    dsimp only [𝓟]; rw [canonicalIIDLawSet_def]
    exact nonempty_canonicalLawSet (fun _ ↦ hne) (fun _ ↦ hprob)
  have h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P := fun P hP ↦ by
    dsimp only [𝓟] at hP; rw [canonicalIIDLawSet_def] at hP
    exact isProbabilityMeasure_of_mem_canonicalLawSet hP
  have hsq_lim := tendsto_div_mul_upperExpectation_truncRV_sq hne hprob htail
  have h_rate_lim : Filter.Tendsto (fun n : ℕ ↦
      (n : ℝ) * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} +
      (4 / ε ^ 2) * ((1 / (n : ℝ)) *
        ProbabilityTheory.upperExpectation 𝓟
          (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2))) Filter.atTop (𝓝 0) := by
    simpa using htail.add (hsq_lim.const_mul (4 / ε ^ 2))
  have h_upper_tail : Filter.Tendsto (fun n : ℕ ↦
      ProbabilityTheory.upperProb 𝓟
        {ω | upperTruncMean 𝓟 n + ε < canonicalPartialSum n ω / (n : ℝ)}) Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h_rate_lim
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
    rw [Real.norm_eq_abs, abs_of_nonneg (upperProb_nonneg h𝓟_ne h𝓟_prob _),
      ProbabilityTheory.upperProb_apply]
    refine csSup_le (h𝓟_ne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    dsimp only
    have := h𝓟_prob P hP
    let E1 : Set CanonicalSpace := {ω | canonicalPartialSum n ω ≠
      ∑ i ∈ Finset.range n, truncRV n (canonicalRV i ω)}
    let E2 : Set CanonicalSpace := {ω | ε / 2 ≤
      |(∑ i ∈ Finset.range n, truncMartingaleDiff P n i ω) / (n : ℝ)|}
    let E3 : Set CanonicalSpace := {ω | upperTruncMean 𝓟 n + ε / 2 <
      (∑ i ∈ Finset.range n,
        MeasureTheory.condExp (canonicalFiltration i) P
          (fun ω' ↦ truncRV n (canonicalRV i ω')) ω) / (n : ℝ)}
    have hsub : {ω | upperTruncMean 𝓟 n + ε < canonicalPartialSum n ω / (n : ℝ)} ⊆
        E1 ∪ E2 ∪ E3 := by
      intro ω hω
      by_cases h1 : ω ∈ E1
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : ω ∈ E2
        · exact Or.inl (Or.inr h2)
        · refine Or.inr ?_
          simp only [E1, E2, E3, Set.mem_ofPred_eq, ne_eq, not_not, not_le] at h1 h2 hω ⊢
          have hdecomp : canonicalPartialSum n ω / (n : ℝ) =
              (∑ i ∈ Finset.range n, truncMartingaleDiff P n i ω) / (n : ℝ) +
              (∑ i ∈ Finset.range n,
                MeasureTheory.condExp (canonicalFiltration i) P
                  (fun ω' ↦ truncRV n (canonicalRV i ω')) ω) / (n : ℝ) := by
            rw [h1, ← add_div, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [truncMartingaleDiff_apply]; ring
          have h2' : (∑ i ∈ Finset.range n, truncMartingaleDiff P n i ω) / (n : ℝ) < ε / 2 :=
            (le_abs_self _).trans_lt h2
          linarith
    have hE3_zero : P.real E3 = 0 := by
      rw [Measure.real_def, ENNReal.toReal_eq_zero_iff]
      left
      rw [measure_eq_zero_iff_ae_notMem]
      have hP_law : P ∈ canonicalLawSet (fun _ ↦ 𝓟₀) := by
        dsimp only [𝓟] at hP; rwa [canonicalIIDLawSet_def] at hP
      have hae_all : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range n,
          MeasureTheory.condExp (canonicalFiltration i) P
            (fun ω' ↦ truncRV n (canonicalRV i ω')) ω ≤ upperTruncMean 𝓟 n := by
        refine ae_ball_iff (Finset.countable_toSet _) |>.mpr fun i _ ↦ ?_
        have hprop21 := condExp_canonicalRV_le_upperExpectation (𝓟_seq := fun _ ↦ 𝓟₀)
          (fun _ ↦ hne) (fun _ ↦ hprob) hP_law (truncRVBCF n) i
        have hmean_eq : ProbabilityTheory.upperExpectation (canonicalLawSet (fun _ ↦ 𝓟₀))
            (fun ω ↦ (truncRVBCF n) (canonicalRV i ω)) = upperTruncMean 𝓟 n := by
          dsimp only [𝓟]
          rw [← canonicalIIDLawSet_def]
          exact upperExpectation_canonicalIIDLawSet_truncRV hne hprob n i
        filter_upwards [hprop21] with ω hω
        exact hω.trans_eq hmean_eq
      filter_upwards [hae_all] with ω hω
      simp only [E3, Set.mem_ofPred_eq, not_lt]
      have hsum_le : ∑ i ∈ Finset.range n,
          MeasureTheory.condExp (canonicalFiltration i) P
            (fun ω' ↦ truncRV n (canonicalRV i ω')) ω ≤ (n : ℝ) * upperTruncMean 𝓟 n := by
        calc ∑ i ∈ Finset.range n,
              MeasureTheory.condExp (canonicalFiltration i) P
                (fun ω' ↦ truncRV n (canonicalRV i ω')) ω
          _ ≤ ∑ _ ∈ Finset.range n, upperTruncMean 𝓟 n := Finset.sum_le_sum hω
          _ = (n : ℝ) * upperTruncMean 𝓟 n := by simp
      calc (∑ i ∈ Finset.range n,
            MeasureTheory.condExp (canonicalFiltration i) P
              (fun ω' ↦ truncRV n (canonicalRV i ω')) ω) / (n : ℝ)
        _ ≤ ((n : ℝ) * upperTruncMean 𝓟 n) / (n : ℝ) :=
            div_le_div_of_nonneg_right hsum_le hn_pos.le
        _ = upperTruncMean 𝓟 n := by field_simp [hn_pos.ne']
        _ ≤ upperTruncMean 𝓟 n + ε / 2 := by linarith
    have hE1_fin : P E1 ≠ ∞ := measure_ne_top P E1
    have hE2_fin : P E2 ≠ ∞ := measure_ne_top P E2
    calc P.real {ω | upperTruncMean 𝓟 n + ε < canonicalPartialSum n ω / (n : ℝ)}
      _ ≤ P.real (E1 ∪ E2 ∪ E3) := measureReal_mono hsub
      _ ≤ P.real (E1 ∪ E2) + P.real E3 := measureReal_union_le _ _
      _ ≤ P.real E1 + P.real E2 + P.real E3 :=
          add_le_add_left (measureReal_union_le E1 E2) (P.real E3)
      _ ≤ (n : ℝ) * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} +
            (1 / ((n : ℝ) * (ε / 2) ^ 2)) *
              ProbabilityTheory.upperExpectation 𝓟
                (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) + 0 := by
          rw [hE3_zero]
          refine add_le_add_left (add_le_add
            (measureReal_canonicalPartialSum_ne_trunc_le hne hprob hP n)
            (measureReal_abs_sum_truncMartingaleDiff_div_ge_le hne hprob hP
              (Nat.cast_pos.mp hn_pos) (half_pos hε))) _
      _ = (n : ℝ) * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} +
            (4 / ε ^ 2) * ((1 / (n : ℝ)) *
              ProbabilityTheory.upperExpectation 𝓟
                (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2)) := by
          ring
  have h_lower_tail : Filter.Tendsto (fun n : ℕ ↦
      ProbabilityTheory.upperProb 𝓟
        {ω | canonicalPartialSum n ω / (n : ℝ) < lowerTruncMean 𝓟 n - ε}) Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h_rate_lim
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
    rw [Real.norm_eq_abs, abs_of_nonneg (upperProb_nonneg h𝓟_ne h𝓟_prob _),
      ProbabilityTheory.upperProb_apply]
    refine csSup_le (h𝓟_ne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    dsimp only
    have := h𝓟_prob P hP
    let E1 : Set CanonicalSpace := {ω | canonicalPartialSum n ω ≠
      ∑ i ∈ Finset.range n, truncRV n (canonicalRV i ω)}
    let E2 : Set CanonicalSpace := {ω | ε / 2 ≤
      |(∑ i ∈ Finset.range n, truncMartingaleDiff P n i ω) / (n : ℝ)|}
    let E3 : Set CanonicalSpace := {ω |
      (∑ i ∈ Finset.range n,
        MeasureTheory.condExp (canonicalFiltration i) P
          (fun ω' ↦ truncRV n (canonicalRV i ω')) ω) / (n : ℝ) < lowerTruncMean 𝓟 n - ε / 2}
    have hsub : {ω | canonicalPartialSum n ω / (n : ℝ) < lowerTruncMean 𝓟 n - ε} ⊆
        E1 ∪ E2 ∪ E3 := by
      intro ω hω
      by_cases h1 : ω ∈ E1
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : ω ∈ E2
        · exact Or.inl (Or.inr h2)
        · refine Or.inr ?_
          simp only [E1, E2, E3, Set.mem_ofPred_eq, ne_eq, not_not, not_le] at h1 h2 hω ⊢
          have hdecomp : canonicalPartialSum n ω / (n : ℝ) =
              (∑ i ∈ Finset.range n, truncMartingaleDiff P n i ω) / (n : ℝ) +
              (∑ i ∈ Finset.range n,
                MeasureTheory.condExp (canonicalFiltration i) P
                  (fun ω' ↦ truncRV n (canonicalRV i ω')) ω) / (n : ℝ) := by
            rw [h1, ← add_div, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [truncMartingaleDiff_apply]; ring
          have h2' : -(ε / 2) < (∑ i ∈ Finset.range n, truncMartingaleDiff P n i ω) / (n : ℝ) :=
            (abs_lt.mp h2).1
          linarith
    have hE3_zero : P.real E3 = 0 := by
      rw [Measure.real_def, ENNReal.toReal_eq_zero_iff]
      left
      rw [measure_eq_zero_iff_ae_notMem]
      have hP_law : P ∈ canonicalLawSet (fun _ ↦ 𝓟₀) := by
        dsimp only [𝓟] at hP; rwa [canonicalIIDLawSet_def] at hP
      have hae_all : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range n,
          lowerTruncMean 𝓟 n ≤
            MeasureTheory.condExp (canonicalFiltration i) P
              (fun ω' ↦ truncRV n (canonicalRV i ω')) ω := by
        refine ae_ball_iff (Finset.countable_toSet _) |>.mpr fun i _ ↦ ?_
        have hprop21 := neg_upperExpectation_neg_le_condExp_canonicalRV (𝓟_seq := fun _ ↦ 𝓟₀)
          (fun _ ↦ hne) (fun _ ↦ hprob) hP_law (truncRVBCF n) i
        have hmean_eq : -ProbabilityTheory.upperExpectation (canonicalLawSet (fun _ ↦ 𝓟₀))
            (fun ω' ↦ truncRV n (-canonicalRV i ω')) = lowerTruncMean 𝓟 n := by
          dsimp only [𝓟]
          rw [← canonicalIIDLawSet_def]
          exact neg_upperExpectation_canonicalIIDLawSet_truncRV_neg hne hprob n i
        have hneg_fn : (fun ω' ↦ -(truncRVBCF n) (canonicalRV i ω')) =
            fun ω' ↦ truncRV n (-canonicalRV i ω') := by
          ext ω'; exact (truncRV_neg n (canonicalRV i ω')).symm
        rw [hneg_fn] at hprop21
        filter_upwards [hprop21] with ω hω
        exact hmean_eq.symm.trans_le hω
      filter_upwards [hae_all] with ω hω
      simp only [E3, Set.mem_ofPred_eq, not_lt]
      have hsum_ge : (n : ℝ) * lowerTruncMean 𝓟 n ≤
          ∑ i ∈ Finset.range n,
            MeasureTheory.condExp (canonicalFiltration i) P
              (fun ω' ↦ truncRV n (canonicalRV i ω')) ω := by
        calc (n : ℝ) * lowerTruncMean 𝓟 n
          _ = ∑ _ ∈ Finset.range n, lowerTruncMean 𝓟 n := by simp
          _ ≤ ∑ i ∈ Finset.range n,
                MeasureTheory.condExp (canonicalFiltration i) P
                  (fun ω' ↦ truncRV n (canonicalRV i ω')) ω := Finset.sum_le_sum hω
      calc lowerTruncMean 𝓟 n - ε / 2
        _ ≤ lowerTruncMean 𝓟 n := by linarith
        _ = ((n : ℝ) * lowerTruncMean 𝓟 n) / (n : ℝ) := by field_simp [hn_pos.ne']
        _ ≤ (∑ i ∈ Finset.range n,
              MeasureTheory.condExp (canonicalFiltration i) P
                (fun ω' ↦ truncRV n (canonicalRV i ω')) ω) / (n : ℝ) :=
            div_le_div_of_nonneg_right hsum_ge hn_pos.le
    have hE1_fin : P E1 ≠ ∞ := measure_ne_top P E1
    have hE2_fin : P E2 ≠ ∞ := measure_ne_top P E2
    calc P.real {ω | canonicalPartialSum n ω / (n : ℝ) < lowerTruncMean 𝓟 n - ε}
      _ ≤ P.real (E1 ∪ E2 ∪ E3) := measureReal_mono hsub
      _ ≤ P.real (E1 ∪ E2) + P.real E3 := measureReal_union_le _ _
      _ ≤ P.real E1 + P.real E2 + P.real E3 :=
          add_le_add_left (measureReal_union_le E1 E2) (P.real E3)
      _ ≤ (n : ℝ) * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} +
            (1 / ((n : ℝ) * (ε / 2) ^ 2)) *
              ProbabilityTheory.upperExpectation 𝓟
                (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) + 0 := by
          rw [hE3_zero]
          refine add_le_add_left (add_le_add
            (measureReal_canonicalPartialSum_ne_trunc_le hne hprob hP n)
            (measureReal_abs_sum_truncMartingaleDiff_div_ge_le hne hprob hP
              (Nat.cast_pos.mp hn_pos) (half_pos hε))) _
      _ = (n : ℝ) * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} +
            (4 / ε ^ 2) * ((1 / (n : ℝ)) *
              ProbabilityTheory.upperExpectation 𝓟
                (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2)) := by
          ring
  have h_compl_lim : Filter.Tendsto (fun n : ℕ ↦
      ProbabilityTheory.upperProb 𝓟
        {ω | lowerTruncMean 𝓟 n - ε ≤ canonicalPartialSum n ω / (n : ℝ) ∧
          canonicalPartialSum n ω / (n : ℝ) ≤ upperTruncMean 𝓟 n + ε}ᶜ) Filter.atTop (𝓝 0) := by
    have hzero : Filter.Tendsto (fun n : ℕ ↦
        ProbabilityTheory.upperProb 𝓟
          {ω | canonicalPartialSum n ω / (n : ℝ) < lowerTruncMean 𝓟 n - ε} +
        ProbabilityTheory.upperProb 𝓟
          {ω | upperTruncMean 𝓟 n + ε < canonicalPartialSum n ω / (n : ℝ)}) Filter.atTop (𝓝 0) := by
      simpa using h_lower_tail.add h_upper_tail
    refine squeeze_zero (fun n ↦ upperProb_nonneg h𝓟_ne h𝓟_prob _) (fun n ↦ ?_) hzero
    have hcompl_eq :
        {ω | lowerTruncMean 𝓟 n - ε ≤ canonicalPartialSum n ω / (n : ℝ) ∧
          canonicalPartialSum n ω / (n : ℝ) ≤ upperTruncMean 𝓟 n + ε}ᶜ =
        {ω | canonicalPartialSum n ω / (n : ℝ) < lowerTruncMean 𝓟 n - ε} ∪
        {ω | upperTruncMean 𝓟 n + ε < canonicalPartialSum n ω / (n : ℝ)} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, not_and_or, not_le]
    rw [hcompl_eq]
    exact upperProb_union_le h𝓟_ne h𝓟_prob _ _
  have h_eq : (fun n : ℕ ↦
      ProbabilityTheory.lowerProb 𝓟
        {ω | lowerTruncMean 𝓟 n - ε ≤ canonicalPartialSum n ω / (n : ℝ) ∧
          canonicalPartialSum n ω / (n : ℝ) ≤ upperTruncMean 𝓟 n + ε}) =
      fun n : ℕ ↦ 1 - ProbabilityTheory.upperProb 𝓟
        {ω | lowerTruncMean 𝓟 n - ε ≤ canonicalPartialSum n ω / (n : ℝ) ∧
          canonicalPartialSum n ω / (n : ℝ) ≤ upperTruncMean 𝓟 n + ε}ᶜ := by
    ext n
    have hmeas_evt : MeasurableSet
        {ω | lowerTruncMean 𝓟 n - ε ≤ canonicalPartialSum n ω / (n : ℝ) ∧
          canonicalPartialSum n ω / (n : ℝ) ≤ upperTruncMean 𝓟 n + ε} :=
      (measurableSet_le measurable_const ((measurable_canonicalPartialSum n).div_const _)).inter
        (measurableSet_le ((measurable_canonicalPartialSum n).div_const _) measurable_const)
    exact lowerProb_eq_one_sub_upperProb_compl h𝓟_ne h𝓟_prob hmeas_evt
  rw [h_eq]
  simpa using tendsto_const_nhds.sub h_compl_lim

/-- **Theorem 3.1, part 2 (equation `(3.2)`)**:
Under the hypotheses of Theorem 3.1 together with convexity and narrow compactness of `𝓟₀` and
uniform boundedness of `lowerTruncMean` and `upperTruncMean`,
`|𝔼^𝓟[φ(S_n / n)] - max_{underline{μ}_n ≤ μ ≤ overline{μ}_n} φ(μ)| → 0` for every `φ : ℝ →ᵇ ℝ`. -/
theorem tendsto_upperExpectation_canonicalPartialSum_div_sub_max
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν)
    (hconv : Convex ℝ≥0 𝓟₀)
    (hcomp : IsCompact {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) ∈ 𝓟₀})
    (htail : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) *
      ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀)
        {ω | (n : ℝ) ≤ |canonicalRV 0 ω|}) Filter.atTop (𝓝 0))
    (hbdd_low : Bornology.IsBounded (Set.range (lowerTruncMean (canonicalIIDLawSet 𝓟₀))))
    (hbdd_up : Bornology.IsBounded (Set.range (upperTruncMean (canonicalIIDLawSet 𝓟₀))))
    (φ : ℝ →ᵇ ℝ) :
    Filter.Tendsto (fun n : ℕ ↦
      |ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
        (fun ω ↦ φ (canonicalPartialSum n ω / (n : ℝ))) -
        sSup ((⇑φ) '' Set.Icc (lowerTruncMean (canonicalIIDLawSet 𝓟₀) n)
          (upperTruncMean (canonicalIIDLawSet 𝓟₀) n))|)
      Filter.atTop (𝓝 0) := by
  let 𝓟 := canonicalIIDLawSet 𝓟₀
  have h𝓟_ne : 𝓟.Nonempty := by
    dsimp only [𝓟]; rw [canonicalIIDLawSet_def]
    exact nonempty_canonicalLawSet (fun _ ↦ hne) (fun _ ↦ hprob)
  have h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P := fun P hP ↦ by
    dsimp only [𝓟] at hP; rw [canonicalIIDLawSet_def] at hP
    exact isProbabilityMeasure_of_mem_canonicalLawSet hP
  obtain ⟨R₁, hR₁⟩ := hbdd_low.subset_closedBall (0 : ℝ)
  obtain ⟨R₂, hR₂⟩ := hbdd_up.subset_closedBall (0 : ℝ)
  let R : ℝ := max (max R₁ R₂) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hlow_bdd : ∀ n : ℕ, |lowerTruncMean 𝓟 n| ≤ R := fun n ↦ by
    have hmem : lowerTruncMean 𝓟 n ∈ Metric.closedBall (0 : ℝ) R₁ := hR₁ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact hmem.trans ((le_max_left R₁ R₂).trans (le_max_left _ 1))
  have hup_bdd : ∀ n : ℕ, |upperTruncMean 𝓟 n| ≤ R := fun n ↦ by
    have hmem : upperTruncMean 𝓟 n ∈ Metric.closedBall (0 : ℝ) R₂ := hR₂ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact hmem.trans ((le_max_right R₁ R₂).trans (le_max_left _ 1))
  have hI_nonempty : ∀ n : ℕ, (Set.Icc (lowerTruncMean 𝓟 n) (upperTruncMean 𝓟 n)).Nonempty :=
    fun n ↦ Set.nonempty_Icc.mpr (lowerTruncMean_le_upperTruncMean h𝓟_ne h𝓟_prob n)
  have hφI_comp : ∀ n : ℕ,
      IsCompact ((⇑φ) '' Set.Icc (lowerTruncMean 𝓟 n) (upperTruncMean 𝓟 n)) :=
    fun n ↦ isCompact_Icc.image φ.continuous
  have huc : UniformContinuousOn (⇑φ) (Set.Icc (-(R + 1)) (R + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous φ.continuous.continuousOn
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 2) (half_pos hη)
  let ε : ℝ := min (δ₀ / 2) 1
  have hε_pos : 0 < ε := lt_min (half_pos hδ₀_pos) zero_lt_one
  have hε_le_one : ε ≤ 1 := min_le_right _ 1
  have hε_lt_δ₀ : ε < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  -- Step 1: Upper bound via `tendsto_lowerProb_canonicalPartialSum_div_mem_Icc`
  have hpart1_lim := tendsto_lowerProb_canonicalPartialSum_div_mem_Icc hne hprob htail hε_pos
  rw [Metric.tendsto_atTop] at hpart1_lim
  obtain ⟨N₁, hN₁⟩ := hpart1_lim (η / (8 * (‖φ‖ + 1))) (by positivity)
  -- Step 2: Lower bound via realizing i.i.d. measure `P_*` at the maximizer `μ_n`
  have hsq_lim := tendsto_div_mul_upperExpectation_truncRV_sq hne hprob htail
  have h_rate_lim : Filter.Tendsto (fun n : ℕ ↦
      (n : ℝ) * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} +
      (4 / ε ^ 2) * ((1 / (n : ℝ)) *
        ProbabilityTheory.upperExpectation 𝓟
          (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2))) Filter.atTop (𝓝 0) := by
    simpa using htail.add (hsq_lim.const_mul (4 / ε ^ 2))
  rw [Metric.tendsto_atTop] at h_rate_lim
  obtain ⟨N₂, hN₂⟩ := h_rate_lim (η / (8 * (‖φ‖ + 1))) (by positivity)
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_pos_nat : 1 ≤ n := (le_max_right _ 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
  let I_n : Set ℝ := Set.Icc (lowerTruncMean 𝓟 n) (upperTruncMean 𝓟 n)
  let M_n : ℝ := sSup ((⇑φ) '' I_n)
  have hM_mem : M_n ∈ (⇑φ) '' I_n := (hφI_comp n).sSup_mem ((hI_nonempty n).image _)
  have hM_abs : |M_n| ≤ ‖φ‖ := by
    obtain ⟨μ₀, _, hφμ₀⟩ := hM_mem
    rw [← hφμ₀]
    simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm μ₀
  have hbdd_φSn : BddAbove ((fun P : Measure CanonicalSpace ↦
      ∫ ω, φ (canonicalPartialSum n ω / (n : ℝ)) ∂P) '' 𝓟) := by
    refine ⟨‖φ‖, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    dsimp only
    have := h𝓟_prob P hP
    let ψ : CanonicalSpace →ᵇ ℝ := φ.compContinuous
      ⟨fun ω ↦ canonicalPartialSum n ω / (n : ℝ),
        (continuous_canonicalPartialSum n).div_const _⟩
    have h1 : ∫ ω, φ (canonicalPartialSum n ω / (n : ℝ)) ∂P = ∫ ω, ψ ω ∂P := rfl
    rw [h1]
    exact (le_abs_self _).trans ((abs_integral_bcf_le_norm P ψ).trans
      (BoundedContinuousFunction.norm_compContinuous_le _ _))
  -- Proof of Step 1 bound: `upperExpectation 𝓟 (φ(S_n / n)) - M_n < η`
  have h_step1 : ProbabilityTheory.upperExpectation 𝓟
      (fun ω ↦ φ (canonicalPartialSum n ω / (n : ℝ))) - M_n < η := by
    let A_n : Set CanonicalSpace :=
      {ω | lowerTruncMean 𝓟 n - ε ≤ canonicalPartialSum n ω / (n : ℝ) ∧
        canonicalPartialSum n ω / (n : ℝ) ≤ upperTruncMean 𝓟 n + ε}
    have hA_meas : MeasurableSet A_n :=
      (measurableSet_le measurable_const ((measurable_canonicalPartialSum n).div_const _)).inter
        (measurableSet_le ((measurable_canonicalPartialSum n).div_const _) measurable_const)
    have h_on_A : ∀ ω ∈ A_n, φ (canonicalPartialSum n ω / (n : ℝ)) ≤ M_n + η / 2 := by
      intro ω hω
      let x := canonicalPartialSum n ω / (n : ℝ)
      let y := max (lowerTruncMean 𝓟 n) (min (upperTruncMean 𝓟 n) x)
      have hlu : lowerTruncMean 𝓟 n ≤ upperTruncMean 𝓟 n :=
        lowerTruncMean_le_upperTruncMean h𝓟_ne h𝓟_prob n
      have hy_mem : y ∈ I_n := ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩
      have hx_box : x ∈ Set.Icc (-(R + 1)) (R + 1) := by
        have hl := (abs_le.mp (hlow_bdd n)).1
        have hu := (abs_le.mp (hup_bdd n)).2
        exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
      have hy_box : y ∈ Set.Icc (-(R + 1)) (R + 1) := by
        have hl := (abs_le.mp (hlow_bdd n)).1
        have hu := (abs_le.mp (hup_bdd n)).2
        exact ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩
      have hxy_dist : dist x y < δ₀ := by
        rw [Real.dist_eq]
        have hxy_le : |x - y| ≤ ε := by
          dsimp only [y]
          rcases le_or_gt x (upperTruncMean 𝓟 n) with hxu | hxu
          · rw [min_eq_right hxu]
            rcases le_or_gt (lowerTruncMean 𝓟 n) x with hxl | hxl
            · rw [max_eq_right hxl, sub_self, abs_zero]
              exact hε_pos.le
            · rw [max_eq_left hxl.le, abs_of_nonpos (by linarith)]
              linarith [hω.1]
          · rw [min_eq_left hxu.le, max_eq_right hlu, abs_of_nonneg (by linarith)]
            linarith [hω.2]
        exact lt_of_le_of_lt hxy_le hε_lt_δ₀
      have hφ_close := hδ₀ y hy_box x hx_box (dist_comm x y ▸ hxy_dist)
      rw [Real.dist_eq, abs_sub_comm] at hφ_close
      have hy_le_M : φ y ≤ M_n :=
        le_csSup (hφI_comp n).bddAbove ⟨y, hy_mem, rfl⟩
      linarith [(abs_lt.mp hφ_close).2]
    have hpt_all : ∀ ω : CanonicalSpace,
        φ (canonicalPartialSum n ω / (n : ℝ)) ≤
          (M_n + η / 2) + (2 * (‖φ‖ + 1)) * A_nᶜ.indicator 1 ω := by
      intro ω
      by_cases hω : ω ∈ A_n
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), mul_zero, add_zero]
        exact h_on_A ω hω
      · rw [Set.indicator_of_mem (Set.mem_compl hω), Pi.one_apply, mul_one]
        have h1 : φ (canonicalPartialSum n ω / (n : ℝ)) ≤ ‖φ‖ :=
          (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm _)
        have h2 : -‖φ‖ ≤ M_n := (abs_le.mp hM_abs).1
        linarith
    have hsup_le : ProbabilityTheory.upperExpectation 𝓟
        (fun ω ↦ φ (canonicalPartialSum n ω / (n : ℝ))) ≤
        (M_n + η / 2) + (2 * (‖φ‖ + 1)) * ProbabilityTheory.upperProb 𝓟 A_nᶜ := by
      rw [ProbabilityTheory.upperExpectation_apply]
      refine csSup_le (h𝓟_ne.image _) ?_
      rintro _ ⟨P, hP, rfl⟩
      dsimp only
      have := h𝓟_prob P hP
      have hint1 : Integrable (fun ω ↦ φ (canonicalPartialSum n ω / (n : ℝ))) P :=
        (φ.compContinuous ⟨fun ω ↦ canonicalPartialSum n ω / (n : ℝ),
          (continuous_canonicalPartialSum n).div_const _⟩).integrable P
      have hint_ind1 : Integrable
          (fun ω : CanonicalSpace ↦ (2 * (‖φ‖ + 1)) * A_nᶜ.indicator (1 : CanonicalSpace → ℝ) ω)
          P :=
        ((integrable_const (1 : ℝ)).indicator hA_meas.compl).const_mul (2 * (‖φ‖ + 1))
      have hint2 : Integrable (fun ω ↦
          (M_n + η / 2) + (2 * (‖φ‖ + 1)) * A_nᶜ.indicator 1 ω) P :=
        (integrable_const (M_n + η / 2)).add hint_ind1
      calc ∫ ω, φ (canonicalPartialSum n ω / (n : ℝ)) ∂P
        _ ≤ ∫ ω, ((M_n + η / 2) + (2 * (‖φ‖ + 1)) * A_nᶜ.indicator 1 ω) ∂P :=
            integral_mono hint1 hint2 hpt_all
        _ = (M_n + η / 2) + (2 * (‖φ‖ + 1)) * P.real A_nᶜ := by
            rw [integral_add (integrable_const (M_n + η / 2)) hint_ind1,
              integral_const, integral_const_mul, integral_indicator_one hA_meas.compl]
            simp [probReal_univ]
        _ ≤ (M_n + η / 2) + (2 * (‖φ‖ + 1)) * ProbabilityTheory.upperProb 𝓟 A_nᶜ :=
            add_le_add_right (mul_le_mul_of_nonneg_left
              (le_upperProb_of_mem h𝓟_prob hP A_nᶜ) (by positivity)) (M_n + η / 2)
    have hcompl_lt : ProbabilityTheory.upperProb 𝓟 A_nᶜ < η / (8 * (‖φ‖ + 1)) := by
      have hd := hN₁ n hn1
      rw [Real.dist_eq, lowerProb_eq_one_sub_upperProb_compl h𝓟_ne h𝓟_prob hA_meas] at hd
      have heq : 1 - ProbabilityTheory.upperProb 𝓟 A_nᶜ - 1 =
          -ProbabilityTheory.upperProb 𝓟 A_nᶜ := by ring
      rw [heq, abs_neg, abs_of_nonneg (upperProb_nonneg h𝓟_ne h𝓟_prob _)] at hd
      exact hd
    have hprod_lt : (2 * (‖φ‖ + 1)) * ProbabilityTheory.upperProb 𝓟 A_nᶜ < η / 2 := by
      have hne0 : ‖φ‖ + 1 ≠ 0 := by positivity
      calc (2 * (‖φ‖ + 1)) * ProbabilityTheory.upperProb 𝓟 A_nᶜ
        _ < (2 * (‖φ‖ + 1)) * (η / (8 * (‖φ‖ + 1))) :=
            mul_lt_mul_of_pos_left hcompl_lt (by positivity)
        _ = (2 * η) / 8 := by field_simp [hne0]
        _ < η / 2 := by linarith
    linarith
  -- Proof of Step 2 bound: `M_n - upperExpectation 𝓟 (φ(S_n / n)) < η`
  have h_step2 : M_n - ProbabilityTheory.upperExpectation 𝓟
      (fun ω ↦ φ (canonicalPartialSum n ω / (n : ℝ))) < η := by
    obtain ⟨μ_n, hμ_n_mem, hφμ_n⟩ := hM_mem
    obtain ⟨ν_n, hν_n_mem, hν_n_prob, hν_n_int⟩ :=
      exists_mem_canonicalIIDLawSet_integral_truncRV_eq hne hprob hconv hcomp n hμ_n_mem
    let P_star := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) ν_n
      (fun m ↦ ProbabilityTheory.Kernel.const (Π _ : Finset.Iic m, ℝ) ν_n)
    have hP_star_mem : P_star ∈ 𝓟 := productMeasure_mem_canonicalIIDLawSet hν_n_mem hν_n_prob
    have hP_star_prob : IsProbabilityMeasure P_star := inferInstance
    have hae_cond : ∀ i : ℕ,
        MeasureTheory.condExp (canonicalFiltration i) P_star
          (fun ω' ↦ truncRV n (canonicalRV i ω')) =ᵐ[P_star] fun _ ↦ μ_n := by
      intro i
      cases i with
      | zero =>
        have h0 := condExp_canonicalFiltration_zero_trajMeasure ν_n
          (fun m ↦ ProbabilityTheory.Kernel.const (Π _ : Finset.Iic m, ℝ) ν_n) (truncRVBCF n)
        have hint0 : ∫ ω, truncRV n (canonicalRV 0 ω) ∂P_star = μ_n := by
          have h1 : ∫ ω, truncRV n (canonicalRV 0 ω) ∂P_star =
              ∫ x, truncRV n x ∂(P_star.map (canonicalRV 0)) :=
            (integral_map (measurable_canonicalRV 0).aemeasurable
              (continuous_truncRV n).aestronglyMeasurable).symm
          rw [h1, map_canonicalRV_trajMeasure_const ν_n 0, hν_n_int]
        filter_upwards [h0] with ω hω
        exact hω.trans hint0
      | succ m =>
        have hm := condExp_canonicalFiltration_succ_trajMeasure ν_n
          (fun k ↦ ProbabilityTheory.Kernel.const (Π _ : Finset.Iic k, ℝ) ν_n) (truncRVBCF n) m
        have hk_apply : ∀ x : Π _ : Finset.Iic m, ℝ,
            (ProbabilityTheory.Kernel.const (Π _ : Finset.Iic m, ℝ) ν_n) x = ν_n := fun _ ↦ rfl
        filter_upwards [hm] with ω hω
        dsimp only [P_star]
        simp only [truncRVBCF_apply] at hω
        rw [hω, hk_apply, hν_n_int]
    let B_n : Set CanonicalSpace :=
      {ω | ε ≤ |canonicalPartialSum n ω / (n : ℝ) - μ_n|}
    have hB_meas : MeasurableSet B_n :=
      measurableSet_le measurable_const
        (((measurable_canonicalPartialSum n).div_const _).sub measurable_const).norm
    have hB_le : P_star.real B_n ≤ η / (8 * (‖φ‖ + 1)) := by
      let E1 : Set CanonicalSpace := {ω | canonicalPartialSum n ω ≠
        ∑ i ∈ Finset.range n, truncRV n (canonicalRV i ω)}
      let E2 : Set CanonicalSpace := {ω | ε ≤
        |(∑ i ∈ Finset.range n, truncMartingaleDiff P_star n i ω) / (n : ℝ)|}
      let E3 : Set CanonicalSpace := {ω | ∃ i ∈ Finset.range n,
        MeasureTheory.condExp (canonicalFiltration i) P_star
          (fun ω' ↦ truncRV n (canonicalRV i ω')) ω ≠ μ_n}
      have hsub : B_n ⊆ E1 ∪ E2 ∪ E3 := by
        intro ω hω
        by_cases h1 : ω ∈ E1
        · exact Or.inl (Or.inl h1)
        · by_cases h3 : ω ∈ E3
          · exact Or.inr h3
          · refine Or.inl (Or.inr ?_)
            simp only [B_n, E1, E2, E3, Set.mem_ofPred_eq, ne_eq, not_not, not_exists,
              not_and] at h1 h3 hω ⊢
            have hdecomp : canonicalPartialSum n ω / (n : ℝ) - μ_n =
                (∑ i ∈ Finset.range n, truncMartingaleDiff P_star n i ω) / (n : ℝ) := by
              have hsum_eq : ∑ i ∈ Finset.range n, truncMartingaleDiff P_star n i ω =
                  (∑ i ∈ Finset.range n, truncRV n (canonicalRV i ω)) - (n : ℝ) * μ_n := by
                calc ∑ i ∈ Finset.range n, truncMartingaleDiff P_star n i ω
                  _ = ∑ i ∈ Finset.range n, (truncRV n (canonicalRV i ω) - μ_n) := by
                      refine Finset.sum_congr rfl fun i hi ↦ ?_
                      rw [truncMartingaleDiff_apply, h3 i hi]
                  _ = (∑ i ∈ Finset.range n, truncRV n (canonicalRV i ω)) - (n : ℝ) * μ_n := by
                      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              rw [h1, hsum_eq, sub_div]
              congr 1
              field_simp [hn_pos.ne']
            rwa [← hdecomp]
      have hE3_zero : P_star.real E3 = 0 := by
        rw [Measure.real_def, ENNReal.toReal_eq_zero_iff]
        left
        rw [measure_eq_zero_iff_ae_notMem]
        have hae_all : ∀ᵐ ω ∂P_star, ∀ i ∈ Finset.range n,
            MeasureTheory.condExp (canonicalFiltration i) P_star
              (fun ω' ↦ truncRV n (canonicalRV i ω')) ω = μ_n :=
          ae_ball_iff (Finset.countable_toSet _) |>.mpr fun i _ ↦ hae_cond i
        filter_upwards [hae_all] with ω hω
        simp only [E3, Set.mem_ofPred_eq, not_exists, not_and, ne_eq, not_not]
        exact hω
      have hd := hN₂ n hn2
      have hrate_nonneg : 0 ≤ (n : ℝ) * ProbabilityTheory.upperProb 𝓟
          {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} +
          (4 / ε ^ 2) * ((1 / (n : ℝ)) *
            ProbabilityTheory.upperExpectation 𝓟
              (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2)) := by
        have h1 : 0 ≤ (n : ℝ) * ProbabilityTheory.upperProb 𝓟
            {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} :=
          mul_nonneg hn_pos.le (upperProb_nonneg h𝓟_ne h𝓟_prob _)
        have h2 : 0 ≤ ProbabilityTheory.upperExpectation 𝓟
            (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) := by
          refine upperExpectation_nonneg h𝓟_ne (fun ω ↦ sq_nonneg _) ?_
          let ψ2 : ℝ →ᵇ ℝ := (truncRVBCF n) ^ 2
          refine ⟨‖ψ2‖, ?_⟩
          rintro _ ⟨Q, hQ, rfl⟩
          dsimp only
          have := h𝓟_prob Q hQ
          have hcont0 : Continuous (canonicalRV 0) := by
            rw [canonicalRV_def]; exact continuous_apply 0
          let φQ : CanonicalSpace →ᵇ ℝ := ψ2.compContinuous ⟨canonicalRV 0, hcont0⟩
          have h1' : ∫ ω, (truncRV n (canonicalRV 0 ω)) ^ 2 ∂Q = ∫ ω, φQ ω ∂Q := rfl
          rw [h1']
          exact (le_abs_self _).trans ((abs_integral_bcf_le_norm Q φQ).trans
            (BoundedContinuousFunction.norm_compContinuous_le _ _))
        positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hrate_nonneg] at hd
      have hE1_fin : P_star E1 ≠ ∞ := measure_ne_top P_star E1
      have hE2_fin : P_star E2 ≠ ∞ := measure_ne_top P_star E2
      calc P_star.real B_n
        _ ≤ P_star.real (E1 ∪ E2 ∪ E3) := measureReal_mono hsub
        _ ≤ P_star.real (E1 ∪ E2) + P_star.real E3 := measureReal_union_le _ _
        _ ≤ P_star.real E1 + P_star.real E2 + P_star.real E3 :=
            add_le_add_left (measureReal_union_le E1 E2) (P_star.real E3)
        _ ≤ (n : ℝ) * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} +
              (1 / ((n : ℝ) * ε ^ 2)) *
                ProbabilityTheory.upperExpectation 𝓟
                  (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) + 0 := by
            rw [hE3_zero]
            refine add_le_add_left (add_le_add
              (measureReal_canonicalPartialSum_ne_trunc_le hne hprob hP_star_mem n)
              (measureReal_abs_sum_truncMartingaleDiff_div_ge_le hne hprob hP_star_mem
                (Nat.cast_pos.mp hn_pos) hε_pos)) _
        _ ≤ (n : ℝ) * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} +
              (4 / ε ^ 2) * ((1 / (n : ℝ)) *
                ProbabilityTheory.upperExpectation 𝓟
                  (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2)) := by
            have hsq_nonneg : 0 ≤ ProbabilityTheory.upperExpectation 𝓟
                (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) := by
              refine upperExpectation_nonneg h𝓟_ne (fun ω ↦ sq_nonneg _) ?_
              let ψ2 : ℝ →ᵇ ℝ := (truncRVBCF n) ^ 2
              refine ⟨‖ψ2‖, ?_⟩
              rintro _ ⟨Q, hQ, rfl⟩
              dsimp only
              have := h𝓟_prob Q hQ
              have hcont0 : Continuous (canonicalRV 0) := by
                rw [canonicalRV_def]; exact continuous_apply 0
              let φQ : CanonicalSpace →ᵇ ℝ := ψ2.compContinuous ⟨canonicalRV 0, hcont0⟩
              have h1' : ∫ ω, (truncRV n (canonicalRV 0 ω)) ^ 2 ∂Q = ∫ ω, φQ ω ∂Q := rfl
              rw [h1']
              exact (le_abs_self _).trans ((abs_integral_bcf_le_norm Q φQ).trans
                (BoundedContinuousFunction.norm_compContinuous_le _ _))
            have hcoeff : 1 / ((n : ℝ) * ε ^ 2) ≤ (4 / ε ^ 2) * (1 / (n : ℝ)) := by
              rw [div_mul_div_comm, mul_one, mul_comm (ε ^ 2)]
              exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
            have hterm : (1 / ((n : ℝ) * ε ^ 2)) *
                ProbabilityTheory.upperExpectation 𝓟
                  (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) ≤
                (4 / ε ^ 2) * ((1 / (n : ℝ)) *
                  ProbabilityTheory.upperExpectation 𝓟
                    (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2)) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hcoeff hsq_nonneg
            linarith
        _ ≤ η / (8 * (‖φ‖ + 1)) := hd.le
    have hpt_star : ∀ ω : CanonicalSpace,
        M_n - φ (canonicalPartialSum n ω / (n : ℝ)) ≤
          η / 2 + (2 * (‖φ‖ + 1)) * B_n.indicator 1 ω := by
      intro ω
      rw [← hφμ_n]
      by_cases hω : ω ∈ B_n
      · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
        have h1 : φ μ_n ≤ ‖φ‖ :=
          (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm _)
        have h2 : -‖φ‖ ≤ φ (canonicalPartialSum n ω / (n : ℝ)) :=
          (abs_le.mp (by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm _)).1
        linarith
      · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
        simp only [B_n, Set.mem_ofPred_eq, not_le] at hω
        have hl := (abs_le.mp (hlow_bdd n)).1
        have hu := (abs_le.mp (hup_bdd n)).2
        have hμ_low : -R ≤ μ_n := hl.trans hμ_n_mem.1
        have hμ_high : μ_n ≤ R := hμ_n_mem.2.trans hu
        have hμ_box : μ_n ∈ Set.Icc (-(R + 1)) (R + 1) :=
          ⟨by linarith, by linarith⟩
        have hdiff := abs_lt.mp hω
        have hSn_box : canonicalPartialSum n ω / (n : ℝ) ∈ Set.Icc (-(R + 1)) (R + 1) :=
          ⟨by linarith [hdiff.1], by linarith [hdiff.2]⟩
        have hdist : dist μ_n (canonicalPartialSum n ω / (n : ℝ)) < δ₀ := by
          rw [Real.dist_eq, abs_sub_comm]
          exact lt_trans hω hε_lt_δ₀
        have hclose := hδ₀ μ_n hμ_box (canonicalPartialSum n ω / (n : ℝ)) hSn_box hdist
        rw [Real.dist_eq] at hclose
        linarith [(abs_lt.mp hclose).2]
    have hint_φSn : Integrable (fun ω ↦ φ (canonicalPartialSum n ω / (n : ℝ))) P_star :=
      (φ.compContinuous ⟨fun ω ↦ canonicalPartialSum n ω / (n : ℝ),
        (continuous_canonicalPartialSum n).div_const _⟩).integrable P_star
    have hint_ind : Integrable
        (fun ω : CanonicalSpace ↦ (2 * (‖φ‖ + 1)) * B_n.indicator (1 : CanonicalSpace → ℝ) ω)
        P_star :=
      ((integrable_const (1 : ℝ)).indicator hB_meas).const_mul (2 * (‖φ‖ + 1))
    have hint_rhs : Integrable (fun ω ↦ η / 2 + (2 * (‖φ‖ + 1)) * B_n.indicator 1 ω) P_star :=
      (integrable_const (η / 2)).add hint_ind
    have hdiff_star : M_n - ∫ ω, φ (canonicalPartialSum n ω / (n : ℝ)) ∂P_star < η := by
      have hne0 : ‖φ‖ + 1 ≠ 0 := by positivity
      have hpos_coeff : 0 ≤ 2 * (‖φ‖ + 1) := by positivity
      calc M_n - ∫ ω, φ (canonicalPartialSum n ω / (n : ℝ)) ∂P_star
        _ = ∫ ω, (M_n - φ (canonicalPartialSum n ω / (n : ℝ))) ∂P_star := by
            rw [integral_sub (integrable_const M_n) hint_φSn, integral_const]
            simp [probReal_univ]
        _ ≤ ∫ ω, (η / 2 + (2 * (‖φ‖ + 1)) * B_n.indicator 1 ω) ∂P_star :=
            integral_mono ((integrable_const M_n).sub hint_φSn) hint_rhs hpt_star
        _ = η / 2 + (2 * (‖φ‖ + 1)) * P_star.real B_n := by
            rw [integral_add (integrable_const (η / 2)) hint_ind,
              integral_const, integral_const_mul, integral_indicator_one hB_meas]
            simp [probReal_univ]
        _ ≤ η / 2 + (2 * (‖φ‖ + 1)) * (η / (8 * (‖φ‖ + 1))) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hB_le hpos_coeff) (η / 2)
        _ = η / 2 + (2 * η) / 8 := by
            congr 1
            field_simp [hne0]
        _ < η := by linarith
    have hP_star_le : ∫ ω, φ (canonicalPartialSum n ω / (n : ℝ)) ∂P_star ≤
        ProbabilityTheory.upperExpectation 𝓟
          (fun ω ↦ φ (canonicalPartialSum n ω / (n : ℝ))) :=
      le_upperExpectation_of_mem hbdd_φSn hP_star_mem
    linarith
  rw [Real.dist_eq, sub_zero, abs_abs]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end CanonicalWLLNSection

end Papers.arxiv_2106_00902

end
