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

public import Papers.arxiv_2105_05373.CondIndependenceModel
public import Papers.arxiv_2105_05373.IndependenceModel
public import Papers.arxiv_2105_05373.PlugInNPMLE

/-!
# Plug-In NPMLE Asymptotic Linearity for Pairwise and Conditional Independence

This module proves asymptotic linearity for the pairwise-independence and conditional-independence
empirical plug-in NPMLEs from Section 3 (lines 420–427) of
`main.tex` (`arXiv:2105.05373v1`), reusing the shared quadratic
ratio Taylor-remainder lemmas from `PlugInNPMLE.lean`:

- Asymptotic linearity of the pairwise-independence plug-in NPMLE $\Psi_{II}(P_n)$
  (`npmleIndep_asymptotically_linear`).
- Asymptotic linearity of the conditional-independence plug-in NPMLE $\Psi_{CI}(P_n)$
  (`npmleCondIndep_asymptotically_linear`).

## Main declarations

- `Papers.arxiv_2105_05373.npmleIndep_asymptotically_linear`:
  asymptotic linearity of $\Psi_{II}(P_n)$ whenever $(1 - P_0(B(j_1)=0))(1 - P_0(B(j_2)=0)) \neq 0$.
- `Papers.arxiv_2105_05373.npmleCondIndep_asymptotically_linear`:
  asymptotic linearity of $\Psi_{CI}(P_n)$ whenever $C_0(P_0) \neq 0$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.05373v1`):
- Section 3 (lines 420–427): `npmleIndep_asymptotically_linear`,
  `npmleCondIndep_asymptotically_linear`.
-/

public section

namespace Papers.arxiv_2105_05373

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory

section IndependenceNPMLE

private lemma obsZeroProb_sub_rate {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ObservedHistory K} {P₀ : ObservedHistory K → ℝ}
    (hB_meas : ∀ i, Measurable (B i)) (hB_indep : iIndepFun B μ)
    (hB_law : ∀ i (b : ObservedHistory K), (μ {ω | B i ω = b}).toReal = P₀ b) (j : Fin K) :
    IsLittleOPInvFourthRoot μ (fun n ω ↦
      obsZeroProb j (empiricalCellDist B n ω) - obsZeroProb j P₀) := by
  have hsum := tendstoInMeasure_zero_sum (Finset.univ : Finset (ObservedHistory K)) fun b _ ↦
    tendstoInMeasure_zero_const_mul (if b.1 j = false then (1 : ℝ) else 0)
      (isLittleOPInvFourthRoot_empiricalCellDist_sub hB_meas hB_indep hB_law b)
  refine tendstoInMeasure_zero_of_abs_le hsum (Eventually.of_forall fun n ω ↦ ?_)
  dsimp only
  have heq :
      Real.sqrt (Real.sqrt (n : ℝ)) *
        (obsZeroProb j (empiricalCellDist B n ω) - obsZeroProb j P₀) =
      ∑ b : ObservedHistory K, (if b.1 j = false then (1 : ℝ) else 0) *
        (Real.sqrt (Real.sqrt (n : ℝ)) * (empiricalCellDist B n ω b - P₀ b)) := by
    simp only [obsZeroProb_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> ring
  rw [heq]

private lemma obsZeroPairProb_sub_rate {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ObservedHistory K} {P₀ : ObservedHistory K → ℝ}
    (hB_meas : ∀ i, Measurable (B i)) (hB_indep : iIndepFun B μ)
    (hB_law : ∀ i (b : ObservedHistory K), (μ {ω | B i ω = b}).toReal = P₀ b) (j₁ j₂ : Fin K) :
    IsLittleOPInvFourthRoot μ (fun n ω ↦
      obsZeroPairProb j₁ j₂ (empiricalCellDist B n ω) - obsZeroPairProb j₁ j₂ P₀) := by
  have hsum := tendstoInMeasure_zero_sum (Finset.univ : Finset (ObservedHistory K)) fun b _ ↦
    tendstoInMeasure_zero_const_mul (if b.1 j₁ = false ∧ b.1 j₂ = false then (1 : ℝ) else 0)
      (isLittleOPInvFourthRoot_empiricalCellDist_sub hB_meas hB_indep hB_law b)
  refine tendstoInMeasure_zero_of_abs_le hsum (Eventually.of_forall fun n ω ↦ ?_)
  dsimp only
  have heq :
      Real.sqrt (Real.sqrt (n : ℝ)) *
        (obsZeroPairProb j₁ j₂ (empiricalCellDist B n ω) - obsZeroPairProb j₁ j₂ P₀) =
      ∑ b : ObservedHistory K,
        (if b.1 j₁ = false ∧ b.1 j₂ = false then (1 : ℝ) else 0) *
          (Real.sqrt (Real.sqrt (n : ℝ)) * (empiricalCellDist B n ω b - P₀ b)) := by
    simp only [obsZeroPairProb_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> ring
  rw [heq]

/-- **Asymptotic linearity of the pairwise-independence NPMLE $\Psi_{II}(P_n)$** (Section 3
lines 420–427): whenever $(1 - P_0(B(j_1)=0))(1 - P_0(B(j_2)=0)) \neq 0$,
$\Psi_{II}(P_n) - \Psi_{II}(P_0) = (P_n - P_0) D^*_{\Phi_{II}}(P_0) + o_P(n^{-1/2})$. -/
theorem npmleIndep_asymptotically_linear {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ObservedHistory K} {P₀ : ObservedHistory K → ℝ}
    (hP₀ : IsObservedDist P₀)
    (hB_meas : ∀ i, Measurable (B i))
    (hB_indep : iIndepFun B μ)
    (hB_law : ∀ i (b : ObservedHistory K), (μ {ω | B i ω = b}).toReal = P₀ b)
    (j₁ j₂ : Fin K)
    (hden : indepDenom j₁ j₂ P₀ ≠ 0) :
    IsLittleOPInvSqrt μ (fun n ω ↦
      (psiIndep j₁ j₂ (empiricalCellDist B n ω) - psiIndep j₁ j₂ P₀) -
      (observedExpectation (empiricalCellDist B n ω) (eifIndep j₁ j₂ P₀) -
        observedExpectation P₀ (eifIndep j₁ j₂ P₀))) := by
  set p1 := obsZeroProb j₁ P₀
  set p2 := obsZeroProb j₂ P₀
  set p12 := obsZeroPairProb j₁ j₂ P₀
  set d₀ := indepDenom j₁ j₂ P₀
  have hd₀_ne : d₀ ≠ 0 := hden
  let δ : ℝ := |d₀| / 2
  have hδ_pos : 0 < δ := half_pos (abs_pos.mpr hd₀_ne)
  let M_lin : ℝ := 3 + |p1| + |p2|
  let s : ℝ := min 1 (δ / (2 * M_lin))
  have hs_pos : 0 < s := by positivity
  let hr₁ := obsZeroProb_sub_rate hB_meas hB_indep hB_law j₁
  let hr₂ := obsZeroProb_sub_rate hB_meas hB_indep hB_law j₂
  let hr₃ := obsZeroPairProb_sub_rate hB_meas hB_indep hB_law j₁ j₂
  let N₀ : ℝ := 1 - p1 - p2 + p12
  let M_D : ℝ := |1 - p2| + |1 - p1| + 1
  let K_const : ℝ := (|d₀| * (3 * M_D) + |N₀| * ((|d₀| + 1) * M_D ^ 2)) / (δ * d₀ ^ 2)
  have hK_nn : 0 ≤ K_const := by positivity
  refine isLittleOPInvSqrt_of_quad_bound hK_nn hr₁ hr₂ hr₃ s hs_pos ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn ω hu₁ hu₂ hu₃
  have hn_pos : 0 < n := hn
  set u₁ := obsZeroProb j₁ (empiricalCellDist B n ω) - p1
  set u₂ := obsZeroProb j₂ (empiricalCellDist B n ω) - p2
  set u₃ := obsZeroPairProb j₁ j₂ (empiricalCellDist B n ω) - p12
  have hs_le1 : s ≤ 1 := min_le_left _ _
  have hs_leδ : s ≤ δ / (2 * M_lin) := min_le_right _ _
  have hdn_diff :
      indepDenom j₁ j₂ (empiricalCellDist B n ω) - d₀ =
        -(1 - p2) * u₁ - (1 - p1) * u₂ + u₁ * u₂ := by
    simp only [d₀, indepDenom_def, u₁, u₂]; ring
  have hden_diff_le : |indepDenom j₁ j₂ (empiricalCellDist B n ω) - d₀| ≤ δ := by
    have h1p2 : |1 - p2| ≤ 1 + |p2| := by simpa [abs_one] using abs_sub (1 : ℝ) p2
    have h1p1 : |1 - p1| ≤ 1 + |p1| := by simpa [abs_one] using abs_sub (1 : ℝ) p1
    have htri :
        |-(1 - p2) * u₁ - (1 - p1) * u₂ + u₁ * u₂| ≤
          |1 - p2| * |u₁| + |1 - p1| * |u₂| + |u₁| * |u₂| := by
      have ht1 := abs_add_le (-(1 - p2) * u₁ - (1 - p1) * u₂) (u₁ * u₂)
      have ht2 := abs_sub (-(1 - p2) * u₁) ((1 - p1) * u₂)
      rw [abs_mul, abs_neg] at ht2
      rw [abs_mul] at ht1
      have ht2' : |-(1 - p2) * u₁ - (1 - p1) * u₂| ≤ |1 - p2| * |u₁| + |1 - p1| * |u₂| := by
        simpa only [abs_mul] using ht2
      linarith
    have hu12 : |u₁| * |u₂| ≤ s * 1 :=
      mul_le_mul hu₁.le (hu₂.le.trans hs_le1) (abs_nonneg _) hs_pos.le
    have hbound1 : |1 - p2| * |u₁| ≤ (1 + |p2|) * s :=
      mul_le_mul h1p2 hu₁.le (abs_nonneg _) (by positivity)
    have hbound2 : |1 - p1| * |u₂| ≤ (1 + |p1|) * s :=
      mul_le_mul h1p1 hu₂.le (abs_nonneg _) (by positivity)
    have hmulδ : M_lin * s ≤ δ / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hs_leδ (by positivity : 0 ≤ M_lin)
      have hne : M_lin ≠ 0 := by positivity
      have heq : M_lin * (δ / (2 * M_lin)) = δ / 2 := by field_simp [hne]
      linarith
    have hsum_le : |1 - p2| * |u₁| + |1 - p1| * |u₂| + |u₁| * |u₂| ≤ M_lin * s := by
      have hring : (1 + |p2|) * s + (1 + |p1|) * s + s * 1 = (3 + |p1| + |p2|) * s := by ring
      change |1 - p2| * |u₁| + |1 - p1| * |u₂| + |u₁| * |u₂| ≤ (3 + |p1| + |p2|) * s
      linarith [hbound1, hbound2, hu12, hring]
    rw [hdn_diff]
    linarith [htri, hsum_le, hmulδ]
  have hdn_lb : δ ≤ |indepDenom j₁ j₂ (empiricalCellDist B n ω)| := by
    have htri : |d₀| ≤ |indepDenom j₁ j₂ (empiricalCellDist B n ω)| +
        |indepDenom j₁ j₂ (empiricalCellDist B n ω) - d₀| := by
      have hsp : d₀ = indepDenom j₁ j₂ (empiricalCellDist B n ω) -
          (indepDenom j₁ j₂ (empiricalCellDist B n ω) - d₀) := by ring
      have h := abs_sub (indepDenom j₁ j₂ (empiricalCellDist B n ω))
        (indepDenom j₁ j₂ (empiricalCellDist B n ω) - d₀)
      rwa [← hsp] at h
    have h2δ : 2 * δ = |d₀| := by simp only [δ]; ring
    linarith
  have heif_diff :
      observedExpectation (empiricalCellDist B n ω) (eifIndep j₁ j₂ P₀) -
        observedExpectation P₀ (eifIndep j₁ j₂ P₀) =
      dPsiIndepDp1 j₁ j₂ P₀ * u₁ + dPsiIndepDp2 j₁ j₂ P₀ * u₂ + dPsiIndepDp12 j₁ j₂ P₀ * u₃ := by
    rw [observedExpectation_eifIndep j₁ j₂ hP₀, sub_zero]
    have hPn := isObservedDist_empiricalCellDist B hn_pos ω
    rw [observedExpectation_def]
    simp_rw [eifIndep_def, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
      sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hPn.2, mul_one]
    have s1 :
        ∑ b : ObservedHistory K,
          (if b.1 j₁ = false then (1 : ℝ) else 0) * empiricalCellDist B n ω b =
        obsZeroProb j₁ (empiricalCellDist B n ω) := by
      rw [obsZeroProb_def]; refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
    have s2 :
        ∑ b : ObservedHistory K,
          (if b.1 j₂ = false then (1 : ℝ) else 0) * empiricalCellDist B n ω b =
        obsZeroProb j₂ (empiricalCellDist B n ω) := by
      rw [obsZeroProb_def]; refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
    have s12 :
        ∑ b : ObservedHistory K,
          (if b.1 j₁ = false ∧ b.1 j₂ = false then (1 : ℝ) else 0) * empiricalCellDist B n ω b =
        obsZeroPairProb j₁ j₂ (empiricalCellDist B n ω) := by
      rw [obsZeroPairProb_def]; refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
    rw [s1, s2, s12]
  let ΔN : ℝ := -u₁ - u₂ + u₃
  let D₁ : ℝ := -(1 - p2) * u₁ - (1 - p1) * u₂
  let D₂ : ℝ := u₁ * u₂
  let ΔD : ℝ := D₁ + D₂
  have hN_eq :
      1 - obsZeroProb j₁ (empiricalCellDist B n ω) -
        obsZeroProb j₂ (empiricalCellDist B n ω) +
        obsZeroPairProb j₁ j₂ (empiricalCellDist B n ω) = N₀ + ΔN := by
    simp only [N₀, ΔN, u₁, u₂, u₃]; ring
  have hD_eq : indepDenom j₁ j₂ (empiricalCellDist B n ω) = d₀ + ΔD := by
    simp only [ΔD, D₁, D₂]; linarith [hdn_diff]
  have hlin_eq :
      dPsiIndepDp1 j₁ j₂ P₀ * u₁ + dPsiIndepDp2 j₁ j₂ P₀ * u₂ + dPsiIndepDp12 j₁ j₂ P₀ * u₃ =
        (d₀ * ΔN - N₀ * D₁) / d₀ ^ 2 := by
    rw [dPsiIndepDp1_def, dPsiIndepDp2_def, dPsiIndepDp12_def]
    have hd0_exp : d₀ = (1 - p1) * (1 - p2) := indepDenom_eq_mul j₁ j₂ P₀
    change (1 - p2) * (p12 - p2) / d₀ ^ 2 * u₁ + (1 - p1) * (p12 - p1) / d₀ ^ 2 * u₂ +
        1 / d₀ * u₃ = (d₀ * ΔN - N₀ * D₁) / d₀ ^ 2
    field_simp [hd₀_ne]
    simp only [N₀, ΔN, D₁]
    rw [hd0_exp]
    ring
  let m : ℝ := max (|u₁|) (max (|u₂|) (|u₃|))
  have hm_nonneg : 0 ≤ m := le_trans (abs_nonneg _) (le_max_left _ _)
  have hu₁_m : |u₁| ≤ m := le_max_left _ _
  have hu₂_m : |u₂| ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hu₃_m : |u₃| ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hm_lt1 : m < 1 := (max_lt hu₁ (max_lt hu₂ hu₃)).trans_le hs_le1
  have hmsq : m ^ 2 ≤ u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 := max_three_sq_le u₁ u₂ u₃
  have hΔN_le : |ΔN| ≤ 3 * m := by
    have ht1 := abs_add_le (-u₁ - u₂) u₃
    have ht2 := abs_sub (-u₁) u₂
    rw [abs_neg] at ht2
    change |-u₁ - u₂ + u₃| ≤ 3 * m
    linarith
  have hD₁_le : |D₁| ≤ (|1 - p2| + |1 - p1|) * m := by
    have ht := abs_sub (-(1 - p2) * u₁) ((1 - p1) * u₂)
    rw [abs_mul, abs_neg, abs_mul] at ht
    have h1 : |1 - p2| * |u₁| ≤ |1 - p2| * m := mul_le_mul_of_nonneg_left hu₁_m (abs_nonneg _)
    have h2 : |1 - p1| * |u₂| ≤ |1 - p1| * m := mul_le_mul_of_nonneg_left hu₂_m (abs_nonneg _)
    change |-(1 - p2) * u₁ - (1 - p1) * u₂| ≤ (|1 - p2| + |1 - p1|) * m
    linarith
  have hD₂_le : |D₂| ≤ m ^ 2 := by
    change |u₁ * u₂| ≤ m ^ 2
    rw [abs_mul, sq]
    exact mul_le_mul hu₁_m hu₂_m (abs_nonneg _) hm_nonneg
  have hD₂_lin : |D₂| ≤ 1 * m := by
    have h1 : m ^ 2 ≤ 1 * m := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hm_lt1.le hm_nonneg
    exact hD₂_le.trans h1
  have hΔD_le : |ΔD| ≤ M_D * m := by
    have ht := abs_add_le D₁ D₂
    change |D₁ + D₂| ≤ (|1 - p2| + |1 - p1| + 1) * m
    linarith [ht, hD₁_le, hD₂_lin]
  have hD₁_le' : |D₁| ≤ M_D * m := hD₁_le.trans (by nlinarith [hm_nonneg])
  have hD₂_le' : |D₂| ≤ (M_D * m) ^ 2 := hD₂_le.trans (by
    have h1le : 1 ≤ M_D := by simp only [M_D]; linarith [abs_nonneg (1 - p2), abs_nonneg (1 - p1)]
    have hmle : m ≤ M_D * m := le_mul_of_one_le_left hm_nonneg h1le
    rw [sq, sq]
    exact mul_le_mul hmle hmle hm_nonneg (by positivity))
  have hrem := abs_ratio_taylor_rem_le (N₀ := N₀) hδ_pos hd₀_ne (hD_eq ▸ hdn_lb)
    (by positivity) (by positivity) hΔN_le hΔD_le hD₁_le' hD₂_le' rfl
  have hnum_eq :
      (|d₀| * (3 * m * (M_D * m)) + |N₀| * (|d₀| * (M_D * m) ^ 2 + (M_D * m) ^ 2)) /
          (δ * d₀ ^ 2) =
        K_const * m ^ 2 := by
    simp only [K_const]; ring
  have hgoal_eq :
      (psiIndep j₁ j₂ (empiricalCellDist B n ω) - psiIndep j₁ j₂ P₀) -
          (observedExpectation (empiricalCellDist B n ω) (eifIndep j₁ j₂ P₀) -
            observedExpectation P₀ (eifIndep j₁ j₂ P₀)) =
        (N₀ + ΔN) / (d₀ + ΔD) - N₀ / d₀ - (d₀ * ΔN - N₀ * D₁) / d₀ ^ 2 := by
    rw [heif_diff, hlin_eq, psiIndep_def, psiIndep_def]
    have hden_emp :
        1 - obsZeroProb j₁ (empiricalCellDist B n ω) -
          obsZeroProb j₂ (empiricalCellDist B n ω) +
          obsZeroProb j₁ (empiricalCellDist B n ω) * obsZeroProb j₂ (empiricalCellDist B n ω) =
        d₀ + ΔD := by
      rw [← indepDenom_def]
      exact hD_eq
    have hden_p0 : 1 - p1 - p2 + p1 * p2 = d₀ := by
      rw [← indepDenom_def]
    have hnum_p0 : 1 - p1 - p2 + p12 = N₀ := rfl
    rw [hN_eq, hden_emp, hnum_p0, hden_p0]
  rw [hgoal_eq]
  exact hrem.trans (le_trans hnum_eq.le (mul_le_mul_of_nonneg_left hmsq hK_nn))

/-- **Asymptotic linearity of the conditional-independence NPMLE $\Psi_{CI}(P_n)$** (Section 3
lines 420–427): whenever $C_0(P_0) = P_0(1_{j,m}) + P_0(1_j) P_0(1_m) \neq 0$,
$\Psi_{CI}(P_n) - \Psi_{CI}(P_0) = (P_n - P_0) D^*_{\Phi_{CI}}(P_0) + o_P(n^{-1/2})$. -/
theorem npmleCondIndep_asymptotically_linear {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ObservedHistory K} {P₀ : ObservedHistory K → ℝ}
    (hP₀ : IsObservedDist P₀)
    (hB_meas : ∀ i, Measurable (B i))
    (hB_indep : iIndepFun B μ)
    (hB_law : ∀ i (b : ObservedHistory K), (μ {ω | B i ω = b}).toReal = P₀ b)
    (j m : Fin K)
    (hden : condIndepDenom j m P₀ ≠ 0) :
    IsLittleOPInvSqrt μ (fun n ω ↦
      (psiCondIndep j m (empiricalCellDist B n ω) - psiCondIndep j m P₀) -
      (observedExpectation (empiricalCellDist B n ω) (eifCondIndep j m P₀) -
        observedExpectation P₀ (eifCondIndep j m P₀))) := by
  set p11 := P₀ (pairCell j m)
  set p10 := P₀ (singleCell j)
  set p01 := P₀ (singleCell m)
  set d₀ := condIndepDenom j m P₀
  have hd₀_ne : d₀ ≠ 0 := hden
  let δ : ℝ := |d₀| / 2
  have hδ_pos : 0 < δ := half_pos (abs_pos.mpr hd₀_ne)
  let M_lin : ℝ := 2 + |p10| + |p01|
  let s : ℝ := min 1 (δ / (2 * M_lin))
  have hs_pos : 0 < s := by positivity
  let hr₁ := isLittleOPInvFourthRoot_empiricalCellDist_sub hB_meas hB_indep hB_law (pairCell j m)
  let hr₂ := isLittleOPInvFourthRoot_empiricalCellDist_sub hB_meas hB_indep hB_law (singleCell j)
  let hr₃ := isLittleOPInvFourthRoot_empiricalCellDist_sub hB_meas hB_indep hB_law (singleCell m)
  let M_D : ℝ := 2 + |p10| + |p01|
  let K_const : ℝ := (|d₀| * M_D + |p11| * ((|d₀| + 1) * M_D ^ 2)) / (δ * d₀ ^ 2)
  have hK_nn : 0 ≤ K_const := by positivity
  refine isLittleOPInvSqrt_of_quad_bound hK_nn hr₁ hr₂ hr₃ s hs_pos ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn ω hu₁ hu₂ hu₃
  have hn_pos : 0 < n := hn
  set u₁ := empiricalCellDist B n ω (pairCell j m) - p11
  set u₂ := empiricalCellDist B n ω (singleCell j) - p10
  set u₃ := empiricalCellDist B n ω (singleCell m) - p01
  have hs_le1 : s ≤ 1 := min_le_left _ _
  have hs_leδ : s ≤ δ / (2 * M_lin) := min_le_right _ _
  have hdn_diff :
      condIndepDenom j m (empiricalCellDist B n ω) - d₀ =
        u₁ + p01 * u₂ + p10 * u₃ + u₂ * u₃ := by
    simp only [d₀, condIndepDenom_def, u₁, u₂, u₃]; ring
  have hden_diff_le : |condIndepDenom j m (empiricalCellDist B n ω) - d₀| ≤ δ := by
    have htri :
        |u₁ + p01 * u₂ + p10 * u₃ + u₂ * u₃| ≤
          |u₁| + |p01| * |u₂| + |p10| * |u₃| + |u₂| * |u₃| := by
      have ht1 := abs_add_le (u₁ + p01 * u₂ + p10 * u₃) (u₂ * u₃)
      have ht2 := abs_add_le (u₁ + p01 * u₂) (p10 * u₃)
      have ht3 := abs_add_le u₁ (p01 * u₂)
      rw [abs_mul] at ht1 ht2 ht3
      linarith
    have hu23 : |u₂| * |u₃| ≤ s * 1 :=
      mul_le_mul hu₂.le (hu₃.le.trans hs_le1) (abs_nonneg _) hs_pos.le
    have hbound1 : |p01| * |u₂| ≤ |p01| * s :=
      mul_le_mul_of_nonneg_left hu₂.le (abs_nonneg _)
    have hbound2 : |p10| * |u₃| ≤ |p10| * s :=
      mul_le_mul_of_nonneg_left hu₃.le (abs_nonneg _)
    have hmulδ : M_lin * s ≤ δ / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hs_leδ (by positivity : 0 ≤ M_lin)
      have hne : M_lin ≠ 0 := by positivity
      have heq : M_lin * (δ / (2 * M_lin)) = δ / 2 := by field_simp [hne]
      linarith
    have hsum_le : |u₁| + |p01| * |u₂| + |p10| * |u₃| + |u₂| * |u₃| ≤ M_lin * s := by
      have hring : s + |p01| * s + |p10| * s + s * 1 = (2 + |p10| + |p01|) * s := by ring
      change |u₁| + |p01| * |u₂| + |p10| * |u₃| + |u₂| * |u₃| ≤ (2 + |p10| + |p01|) * s
      linarith [hu₁, hbound1, hbound2, hu23, hring]
    rw [hdn_diff]
    linarith [htri, hsum_le, hmulδ]
  have hdn_lb : δ ≤ |condIndepDenom j m (empiricalCellDist B n ω)| := by
    have htri : |d₀| ≤ |condIndepDenom j m (empiricalCellDist B n ω)| +
        |condIndepDenom j m (empiricalCellDist B n ω) - d₀| := by
      have hsp : d₀ = condIndepDenom j m (empiricalCellDist B n ω) -
          (condIndepDenom j m (empiricalCellDist B n ω) - d₀) := by ring
      have h := abs_sub (condIndepDenom j m (empiricalCellDist B n ω))
        (condIndepDenom j m (empiricalCellDist B n ω) - d₀)
      rwa [← hsp] at h
    have h2δ : 2 * δ = |d₀| := by simp only [δ]; ring
    linarith
  have heif_diff :
      observedExpectation (empiricalCellDist B n ω) (eifCondIndep j m P₀) -
        observedExpectation P₀ (eifCondIndep j m P₀) =
      (d₀ * u₁ - p11 * (u₁ + p01 * u₂ + p10 * u₃)) / d₀ ^ 2 := by
    rw [observedExpectation_eifCondIndep j m hP₀, sub_zero]
    have hPn := isObservedDist_empiricalCellDist B hn_pos ω
    have hsum_cell : ∀ c : ObservedHistory K,
        ∑ b : ObservedHistory K,
          ((if b = c then (1 : ℝ) else 0) - P₀ c) * empiricalCellDist B n ω b =
        empiricalCellDist B n ω c - P₀ c := fun c ↦ by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hPn.2, mul_one,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [observedExpectation_def]
    simp_rw [eifCondIndep_def, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul,
      Finset.sum_sub_distrib]
    have s1 :
        ∑ b : ObservedHistory K, p10 * p01 *
          ((if b = pairCell j m then (1 : ℝ) else 0) - p11) * empiricalCellDist B n ω b =
        p10 * p01 * u₁ := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      change p10 * (p01 * ∑ b : ObservedHistory K,
        ((if b = pairCell j m then (1 : ℝ) else 0) - p11) * empiricalCellDist B n ω b) = _
      rw [hsum_cell (pairCell j m)]
    have s2 :
        ∑ b : ObservedHistory K, p01 * p11 *
          ((if b = singleCell j then (1 : ℝ) else 0) - p10) * empiricalCellDist B n ω b =
        p01 * p11 * u₂ := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      change p01 * (p11 * ∑ b : ObservedHistory K,
        ((if b = singleCell j then (1 : ℝ) else 0) - p10) * empiricalCellDist B n ω b) = _
      rw [hsum_cell (singleCell j)]
    have s3 :
        ∑ b : ObservedHistory K, p10 * p11 *
          ((if b = singleCell m then (1 : ℝ) else 0) - p01) * empiricalCellDist B n ω b =
        p10 * p11 * u₃ := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      change p10 * (p11 * ∑ b : ObservedHistory K,
        ((if b = singleCell m then (1 : ℝ) else 0) - p01) * empiricalCellDist B n ω b) = _
      rw [hsum_cell (singleCell m)]
    change (∑ b : ObservedHistory K, p10 * p01 *
        ((if b = pairCell j m then (1 : ℝ) else 0) - p11) * empiricalCellDist B n ω b -
      ∑ b : ObservedHistory K, p01 * p11 *
        ((if b = singleCell j then (1 : ℝ) else 0) - p10) * empiricalCellDist B n ω b -
      ∑ b : ObservedHistory K, p10 * p11 *
        ((if b = singleCell m then (1 : ℝ) else 0) - p01) * empiricalCellDist B n ω b) / d₀ ^ 2 = _
    rw [s1, s2, s3]
    congr 1
    simp only [d₀, condIndepDenom_def]
    ring
  let D₁ : ℝ := u₁ + p01 * u₂ + p10 * u₃
  let D₂ : ℝ := u₂ * u₃
  let ΔD : ℝ := D₁ + D₂
  have hN_eq : empiricalCellDist B n ω (pairCell j m) = p11 + u₁ := by simp only [u₁]; ring
  have hD_eq : condIndepDenom j m (empiricalCellDist B n ω) = d₀ + ΔD := by
    simp only [ΔD, D₁, D₂]; linarith [hdn_diff]
  let mx : ℝ := max (|u₁|) (max (|u₂|) (|u₃|))
  have hmx_nn : 0 ≤ mx := le_trans (abs_nonneg _) (le_max_left _ _)
  have hu₁_m : |u₁| ≤ mx := le_max_left _ _
  have hu₂_m : |u₂| ≤ mx := le_trans (le_max_left _ _) (le_max_right _ _)
  have hu₃_m : |u₃| ≤ mx := le_trans (le_max_right _ _) (le_max_right _ _)
  have hmx_lt1 : mx < 1 := (max_lt hu₁ (max_lt hu₂ hu₃)).trans_le hs_le1
  have hmsq : mx ^ 2 ≤ u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 := max_three_sq_le u₁ u₂ u₃
  have hD₁_le : |D₁| ≤ (1 + |p01| + |p10|) * mx := by
    have ht1 := abs_add_le (u₁ + p01 * u₂) (p10 * u₃)
    have ht2 := abs_add_le u₁ (p01 * u₂)
    rw [abs_mul] at ht1 ht2
    have h1 : |p01| * |u₂| ≤ |p01| * mx := mul_le_mul_of_nonneg_left hu₂_m (abs_nonneg _)
    have h2 : |p10| * |u₃| ≤ |p10| * mx := mul_le_mul_of_nonneg_left hu₃_m (abs_nonneg _)
    change |u₁ + p01 * u₂ + p10 * u₃| ≤ (1 + |p01| + |p10|) * mx
    linarith
  have hD₂_le : |D₂| ≤ mx ^ 2 := by
    change |u₂ * u₃| ≤ mx ^ 2
    rw [abs_mul, sq]
    exact mul_le_mul hu₂_m hu₃_m (abs_nonneg _) hmx_nn
  have hD₂_lin : |D₂| ≤ 1 * mx := by
    have h1 : mx ^ 2 ≤ 1 * mx := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hmx_lt1.le hmx_nn
    exact hD₂_le.trans h1
  have hΔD_le : |ΔD| ≤ M_D * mx := by
    have ht := abs_add_le D₁ D₂
    change |D₁ + D₂| ≤ (2 + |p10| + |p01|) * mx
    linarith [ht, hD₁_le, hD₂_lin]
  have hD₁_le' : |D₁| ≤ M_D * mx := hD₁_le.trans (by nlinarith [hmx_nn])
  have hD₂_le' : |D₂| ≤ (M_D * mx) ^ 2 := hD₂_le.trans (by
    have h1le : 1 ≤ M_D := by simp only [M_D]; linarith [abs_nonneg p10, abs_nonneg p01]
    have hmle : mx ≤ M_D * mx := le_mul_of_one_le_left hmx_nn h1le
    rw [sq, sq]
    exact mul_le_mul hmle hmle hmx_nn (by positivity))
  have hrem := abs_ratio_taylor_rem_le (N₀ := p11) hδ_pos hd₀_ne (hD_eq ▸ hdn_lb) hmx_nn
    (by positivity) hu₁_m hΔD_le hD₁_le' hD₂_le' rfl
  have hnum_eq :
      (|d₀| * (mx * (M_D * mx)) + |p11| * (|d₀| * (M_D * mx) ^ 2 + (M_D * mx) ^ 2)) /
          (δ * d₀ ^ 2) =
        K_const * mx ^ 2 := by
    simp only [K_const]; ring
  have hgoal_eq :
      (psiCondIndep j m (empiricalCellDist B n ω) - psiCondIndep j m P₀) -
          (observedExpectation (empiricalCellDist B n ω) (eifCondIndep j m P₀) -
            observedExpectation P₀ (eifCondIndep j m P₀)) =
        (p11 + u₁) / (d₀ + ΔD) - p11 / d₀ - (d₀ * u₁ - p11 * D₁) / d₀ ^ 2 := by
    rw [heif_diff, psiCondIndep_def, psiCondIndep_def, ← condIndepDenom_def, ← condIndepDenom_def,
      hN_eq, hD_eq]
  rw [hgoal_eq]
  exact hrem.trans (le_trans hnum_eq.le (mul_le_mul_of_nonneg_left hmsq hK_nn))

end IndependenceNPMLE

end Papers.arxiv_2105_05373
