module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Yaskov, "Marchenko-Pastur law for a
   random tensor model", arXiv:2111.04296, https://arxiv.org/abs/2111.04296, DOI:
   https://doi.org/10.1214/23-ecp527. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04296.ElemSymmSufficiency
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Law of Large Numbers for Elementary Symmetric Polynomials (`arXiv:2111.04296`)

This module proves the necessity direction `(i) → (ii)` via the saddle-point lower bound
(equation (12)), Chebyshev variance bounds on truncated sums, Feige's small-deviation inequality,
and the `L^1` negative-tail argument, and combines `(i) ↔ (ii)` with `theorem_2_4_ii_iff_iii` to
establish Theorem 2.4 of Yaskov (*Electron. Commun. Probab.* **28**, 2023, `arXiv:2111.04296`)
together with a concrete two-point non-vacuity witness.

## Main declarations

* `Papers.arxiv_2111_04296.theorem_2_4_i_iff_ii`: equivalence between `(i)` and `(ii)` of
  Theorem 2.4.
* `Papers.arxiv_2111_04296.theorem_2_4_i_iff_iii`: equivalence between `(i)` and `(iii)` of
  Theorem 2.4.
* `Papers.arxiv_2111_04296.theorem_2_4`: full Theorem 2.4 equivalence `(i) ↔ (ii) ↔ (iii)`.
* `Papers.arxiv_2111_04296.twoPointElemSymmLLN_nonvacuous`: concrete joint non-vacuity witness
  verifying all hypotheses and conclusions of Theorem 2.4 simultaneously.

## Source correspondence

* `main.tex`:
  * Theorem 2.4 (lines 151–160): `theorem_2_4`, `theorem_2_4_i_iff_ii`,
    `theorem_2_4_i_iff_iii`.
  * Proof of Theorem 2.4 (`(i) → (ii)`, equations (11)–(13), lines 333–364).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2111_04296

/-! ### Subsequence saddle-point lower bound and uniform truncated-moment bounds -/

private lemma nat_sqrt_sqrt_sq_div_tendsto_zero :
    Tendsto (fun n : ℕ ↦ ((Nat.sqrt (Nat.sqrt n) + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  have hinv_sqrt : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt n + 2 / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ hinv_sqrt
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  let a := Nat.sqrt (Nat.sqrt n)
  have ha_sq : (a : ℝ) ^ 2 ≤ Real.sqrt n := by
    have h1 : (a : ℝ) ^ 2 ≤ (Nat.sqrt n : ℝ) := by
      have hm : a * a ≤ Nat.sqrt n := Nat.sqrt_le (Nat.sqrt n)
      exact_mod_cast (sq a).symm ▸ hm
    have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      refine Real.le_sqrt_of_sq_le ?_
      have hm : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      exact_mod_cast (sq (Nat.sqrt n)).symm ▸ hm
    exact h1.trans h2
  have hnum : ((a + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * Real.sqrt n + 2 := by
    push_cast; nlinarith [sq_nonneg ((a : ℝ) - 1)]
  have hs_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hdiv_sq : 2 * Real.sqrt n / (n : ℝ) = 2 / Real.sqrt n := by
    rw [div_eq_div_iff hn_pos.ne' hs_pos.ne', mul_assoc, Real.mul_self_sqrt hn_pos.le]
  calc ((a + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)
      ≤ (2 * Real.sqrt n + 2) / (n : ℝ) := div_le_div_of_nonneg_right hnum hn_pos.le
    _ = 2 / Real.sqrt n + 2 / (n : ℝ) := by rw [add_div, hdiv_sq]

private lemma max_neg_le_piecewise {ξ η A K ε M : ℝ}
    (hε_pos : 0 < ε) (hζ : η - A ≤ ξ) (hA : A ≤ K) (hKM : 2 * K ≤ M) (hM_pos : 0 < M) :
    max (-ξ) 0 ≤ ε + M * (if ξ < -ε then 1 else 0) + (4 / M) * η ^ 2 := by
  have htail_nn : 0 ≤ (4 / M) * η ^ 2 := by positivity
  by_cases hlt : ξ < -ε
  · simp only [hlt, ↓reduceIte, mul_one]
    by_cases hM : -M ≤ ξ
    · have : max (-ξ) 0 ≤ M := max_le (by linarith) hM_pos.le
      linarith
    · push Not at hM
      have hneg_pos : 0 < -ξ := by linarith
      have h2η : -ξ ≤ 2 * (-η) := by linarith
      have hsq : (-ξ) ^ 2 ≤ 4 * η ^ 2 := by nlinarith
      have hmul : M * (-ξ) ≤ 4 * η ^ 2 := by nlinarith
      have hdiv : -ξ ≤ (4 / M) * η ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hM_pos]; linarith
      rw [max_eq_left hneg_pos.le]; linarith
  · simp only [hlt, ↓reduceIte, mul_zero, add_zero]
    have : max (-ξ) 0 ≤ ε := max_le (by linarith) hε_pos.le
    linarith

private lemma measureReal_abs_sub_ge_le_variance_div_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) {r : ℝ} (hr : 0 < r) :
    P.real {ω | r ≤ |X ω - ∫ ω', X ω' ∂P|} ≤ Var[X; P] / r ^ 2 := by
  have h := meas_ge_le_variance_div_sq hX hr
  have hnn : 0 ≤ Var[X; P] / r ^ 2 := div_nonneg (variance_nonneg X P) (sq_nonneg r)
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hnn)

private def scaledMeanDev {Ω : Type*} (Z : ℕ → Ω → ℝ) (n d : ℕ) (ω : Ω) : ℝ :=
  (d : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1)

private def scaledTruncAboveSum {Ω : Type*} (Z : ℕ → Ω → ℝ) (n d : ℕ) (ω : Ω) : ℝ :=
  ((d : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n, truncAbove n d (Z k ω)

private def scaledTruncBelowSqSum {Ω : Type*} (Z : ℕ → Ω → ℝ) (n d : ℕ) (ω : Ω) : ℝ :=
  ((d : ℝ) ^ 2 / (n : ℝ) ^ 2) * ∑ k ∈ Finset.range n, truncBelow n d (Z k ω) ^ 2

private def scaledCenteredTruncBelowSum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → ℝ) (n d : ℕ) (ω : Ω) : ℝ :=
  ((d : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n,
    (truncBelow n d (Z k ω) - ∫ ω', truncBelow n d (Z 0 ω') ∂P)

private lemma scaledTruncAboveSum_nonneg {Ω : Type*} {Z : ℕ → Ω → ℝ}
    (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω) (n d : ℕ) (ω : Ω) :
    0 ≤ scaledTruncAboveSum Z n d ω :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by
    simp only [truncAbove_apply]; split_ifs <;> simp [hZ_nonneg k ω])

private lemma scaledTruncBelowSqSum_nonneg {Ω : Type*} (Z : ℕ → Ω → ℝ) (n d : ℕ) (ω : Ω) :
    0 ≤ scaledTruncBelowSqSum Z n d ω :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma scaledMeanDev_decomp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℝ} (hZ_meas0 : Measurable (Z 0)) (hZ_nn0 : ∀ ω, 0 ≤ Z 0 ω)
    (hZ_int : Integrable (Z 0) P) (hZ_mean : ∫ ω, Z 0 ω ∂P = 1)
    {n : ℕ} (hn1 : 1 ≤ n) (d : ℕ) (ω : Ω) :
    scaledMeanDev Z n d ω =
      scaledCenteredTruncBelowSum P Z n d ω + scaledTruncAboveSum Z n d ω -
        (d : ℝ) * ∫ ω', truncAbove n d (Z 0 ω') ∂P := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn1).ne'
  have hY_m := integral_truncBelow_eq_one_sub hZ_meas0 hZ_nn0 hZ_int hZ_mean n d
  rw [← integral_truncAbove_eq hZ_meas0] at hY_m
  have hsumZ : ∑ k ∈ Finset.range n, Z k ω =
      (∑ k ∈ Finset.range n, truncBelow n d (Z k ω)) +
      ∑ k ∈ Finset.range n, truncAbove n d (Z k ω) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ add_truncBelow_truncAbove n d (Z k ω)
  dsimp only [scaledMeanDev, scaledCenteredTruncBelowSum, scaledTruncAboveSum]
  rw [hY_m, hsumZ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hn_ne]; ring

private lemma scaledCenteredTruncBelowSum_memLp_var
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    {n d : ℕ} (hn1 : 1 ≤ n) (hd1 : 1 ≤ d) {K : ℝ}
    (hB_le : ((d : ℝ) ^ 2 / (n : ℝ)) * ∫ ω, truncBelow n d (Z 0 ω) ^ 2 ∂P ≤ K) :
    MemLp (scaledCenteredTruncBelowSum P Z n d) 2 P ∧
      ∫ ω, scaledCenteredTruncBelowSum P Z n d ω ∂P = 0 ∧
      Var[scaledCenteredTruncBelowSum P Z n d; P] ≤ K ∧
      ∫ ω, scaledCenteredTruncBelowSum P Z n d ω ^ 2 ∂P ≤ K := by
  have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  let Yk : ℕ → Ω → ℝ := fun k ω ↦ truncBelow n d (Z k ω) - ∫ ω', truncBelow n d (Z 0 ω') ∂P
  have hYk_indep : iIndepFun Yk P :=
    hZ_indep.comp (fun _ z ↦ truncBelow n d z - ∫ ω', truncBelow n d (Z 0 ω') ∂P)
      (fun _ ↦ (measurable_truncBelow n d).sub measurable_const)
  have hYk_ident : ∀ k, IdentDistrib (Yk k) (Yk 0) P P := fun k ↦
    (hZ_ident k).comp ((measurable_truncBelow n d).sub measurable_const)
  have hY0_Lp := memLp_truncBelow (P := P) (n := n) (hZ_meas 0) (hZ_nonneg 0) hd1
  have hYk_Lp : ∀ k, MemLp (Yk k) 2 P := fun k ↦
    (memLp_truncBelow (P := P) (n := n) (hZ_meas k) (hZ_nonneg k) hd1).sub (memLp_const _)
  have hη_Lp : MemLp (scaledCenteredTruncBelowSum P Z n d) 2 P :=
    (memLp_finsetSum _ fun k _ ↦ hYk_Lp k).const_mul _
  have hYk_mean0 : ∀ k, ∫ ω, Yk k ω ∂P = 0 := fun k ↦ by
    rw [(hYk_ident k).integral_eq]; dsimp only [Yk]
    rw [integral_sub (hY0_Lp.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hη_mean0 : ∫ ω, scaledCenteredTruncBelowSum P Z n d ω ∂P = 0 := by
    dsimp only [scaledCenteredTruncBelowSum]
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ (hYk_Lp k).integrable one_le_two,
      Finset.sum_eq_zero fun k _ ↦ hYk_mean0 k, mul_zero]
  have hSY_var : Var[fun ω ↦ ∑ k ∈ Finset.range n, Yk k ω; P] =
      (n : ℝ) * Var[truncBelow n d ∘ Z 0; P] := by
    have hmem : ∀ k ∈ Finset.range n, MemLp (Yk k) 2 P := fun k _ ↦ hYk_Lp k
    rw [variance_fun_sum' hmem]
    have hc : ∀ i ∈ Finset.range n,
        (∑ j ∈ Finset.range n, cov[Yk i, Yk j; P]) = Var[truncBelow n d ∘ Z 0; P] := fun i hi ↦ by
      rw [Finset.sum_eq_single i]
      · rw [covariance_self (hmem i hi).aestronglyMeasurable.aemeasurable,
          (hYk_ident i).variance_eq]
        dsimp only [Yk]; exact variance_sub_const hY0_Lp.aestronglyMeasurable _
      · intro j hj hji; exact (hYk_indep.indepFun hji.symm).covariance_eq_zero
          (hmem i hi) (hmem j hj)
      · intro hi'; exact absurd hi hi'
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hη_var : Var[scaledCenteredTruncBelowSum P Z n d; P] ≤ K := by
    have hmul_v : Var[scaledCenteredTruncBelowSum P Z n d; P] = ((d : ℝ) / (n : ℝ)) ^ 2 *
        Var[fun ω ↦ ∑ k ∈ Finset.range n, Yk k ω; P] := by
      change Var[fun ω ↦ ((d : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n, Yk k ω; P] = _
      exact variance_const_mul _ _ P
    rw [hmul_v, hSY_var]
    have hle1 : Var[truncBelow n d ∘ Z 0; P] ≤ ∫ ω, truncBelow n d (Z 0 ω) ^ 2 ∂P :=
      variance_le_expectation_sq hY0_Lp.aestronglyMeasurable
    have hle2 : ((d : ℝ) / (n : ℝ)) ^ 2 * ((n : ℝ) * ∫ ω, truncBelow n d (Z 0 ω) ^ 2 ∂P) =
        ((d : ℝ) ^ 2 / (n : ℝ)) * ∫ ω, truncBelow n d (Z 0 ω) ^ 2 ∂P := by
      field_simp [hn_pos_r.ne']
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle1 hn_pos_r.le)
      (sq_nonneg _)).trans (hle2.le.trans hB_le)
  have hη_sq_eq : ∫ ω, scaledCenteredTruncBelowSum P Z n d ω ^ 2 ∂P =
      Var[scaledCenteredTruncBelowSum P Z n d; P] :=
    (variance_of_integral_eq_zero hη_Lp.aestronglyMeasurable.aemeasurable hη_mean0).symm
  exact ⟨hη_Lp, hη_mean0, hη_var, hη_sq_eq ▸ hη_var⟩

/-- Step 1 of `(i) → (ii)`: along a strictly increasing subsequence `m` with `d(m l) → ∞`,
`lemma_2_5` yields a remainder `δ_l → 0` in probability satisfying the lower bound (equation (12))
with constant `1 / 9`. -/
private lemma subseq_exists_saddle_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    (hZ_int : Integrable (Z 0) P) (hZ_mean : ∫ ω, Z 0 ω ∂P = 1)
    {d m : ℕ → ℕ} (hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n)
    (hm_strict : StrictMono m) (hm_pos : ∀ l, 1 ≤ m l)
    (hd_sub_top : Tendsto (fun l ↦ d (m l)) atTop atTop)
    (hd_sq : Tendsto (fun n ↦ (d n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0))
    (hi : TendstoInMeasure P
      (fun n ω ↦ elemSymmRV n (d n) Z ω / (n.choose (d n) : ℝ)) atTop 1) :
    ∃ δl : ℕ → Ω → ℝ, TendstoInMeasure P δl atTop 0 ∧
      ∀ l ω,
        (1 / 9 : ℝ) * (scaledTruncAboveSum Z (m l) (d (m l)) ω +
          scaledTruncBelowSqSum Z (m l) (d (m l)) ω) + δl l ω ≤
        scaledMeanDev Z (m l) (d (m l)) ω := by
  classical
  let d' : ℕ → ℕ := fun n ↦
    if ∃ l, m l = n then d n
    else if 1 ≤ n then min n (Nat.sqrt (Nat.sqrt n) + 1)
    else 1
  have hd'_eq : ∀ l, d' (m l) = d (m l) := fun l ↦ by
    have hex : ∃ l', m l' = m l := ⟨l, rfl⟩
    simp only [d', hex, ↓reduceIte]
  have hd'_bounds : ∀ n, 1 ≤ n → 1 ≤ d' n ∧ d' n ≤ n := fun n hn1 ↦ by
    dsimp only [d']; split_ifs with hex
    · exact hd_bounds n hn1
    · exact ⟨le_min hn1 (by omega), min_le_left _ _⟩
  have hd'_top : Tendsto d' atTop atTop := by
    rw [tendsto_atTop_atTop]; intro K
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (hd_sub_top.eventually (eventually_ge_atTop K))
    let N₁ : ℕ := (K * K) * (K * K) + K + 1
    let N₂ : ℕ := ((Finset.range L₀).sup m) + 1
    refine ⟨max 1 (max N₁ N₂), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hnN₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    dsimp only [d']; split_ifs with hex
    · obtain ⟨l, rfl⟩ := hex
      have hl_ge : L₀ ≤ l := by
        by_contra hlt; push Not at hlt
        have hle_sup := Finset.le_sup (f := m) (Finset.mem_range.2 hlt)
        dsimp only [N₂] at hnN₂; omega
      exact hL₀ l hl_ge
    · refine le_min (by dsimp only [N₁] at hnN₁; omega) ?_
      have h1 : K * K ≤ Nat.sqrt n := Nat.le_sqrt.2 (by dsimp only [N₁] at hnN₁; omega)
      have h2 : K ≤ Nat.sqrt (Nat.sqrt n) := Nat.le_sqrt.2 h1
      omega
  have hd'_sq : Tendsto (fun n ↦ (d' n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa only [add_zero] using hd_sq.add nat_sqrt_sqrt_sq_div_tendsto_zero)
    filter_upwards [eventually_ge_atTop 1] with n hn1
    dsimp only [d']; split_ifs with hex
    · linarith [show (0 : ℝ) ≤ ((Nat.sqrt (Nat.sqrt n) + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) by positivity]
    · have hle_nat : (min n (Nat.sqrt (Nat.sqrt n) + 1)) ^ 2 ≤
          (Nat.sqrt (Nat.sqrt n) + 1) ^ 2 :=
        Nat.pow_le_pow_left (min_le_right _ _) 2
      have hle_r : ((min n (Nat.sqrt (Nat.sqrt n) + 1) : ℕ) : ℝ) ^ 2 ≤
          ((Nat.sqrt (Nat.sqrt n) + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hle_nat
      have hdiv := div_le_div_of_nonneg_right hle_r (Nat.cast_nonneg n)
      linarith [show (0 : ℝ) ≤ (d n : ℝ) ^ 2 / (n : ℝ) by positivity]
  have hd'_div : Tendsto (fun n ↦ (d' n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) (fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn1; · simp
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have : (1 : ℝ) ≤ (d' n : ℝ) := Nat.one_le_cast.2 (hd'_bounds n hn1).1; nlinarith) hd'_sq
  have hm_top : Tendsto m atTop atTop := hm_strict.tendsto_atTop
  have hsaddle_m : TendstoInMeasure P
      (fun l ω ↦ Real.log (elemSymmRV (m l) (d (m l)) Z ω / ((m l).choose (d (m l)) : ℝ)) -
        saddleMainTerm (m l) (d (m l)) (fun k ↦ Z k ω)) atTop 0 := by
    have hs_base := lemma_2_5 hZ_meas hZ_indep hZ_ident hZ_nonneg hZ_int hZ_mean hd'_bounds
      hd'_sq hd'_top
    have hs := tendstoInMeasure_comp_tendsto (m := m) hs_base hm_top
    refine hs.congr_left fun l ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    simp only [hd'_eq, saddleMainTerm_apply]
  have hr_m : TendstoInMeasure P
      (fun l ω ↦ saddlePointRadius (m l) (d (m l)) (fun k ↦ Z k ω) * (d (m l) : ℝ) / (m l : ℝ))
      atTop 1 := by
    have hr_base := saddlePointRadius_mul_div_tendstoInMeasure hZ_meas hZ_indep hZ_ident hZ_nonneg
      hZ_int hZ_mean hd'_bounds hd'_div
    have hr := tendstoInMeasure_comp_tendsto (m := m) hr_base hm_top
    refine hr.congr_left fun l ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    simp only [hd'_eq]
  have hbad_m : Tendsto (fun l ↦ P.real {ω | ¬ (0 < d (m l) ∧ d (m l) < m l ∧
      (Finset.filter (fun k ↦ Z k ω = 0) (Finset.range (m l))).card < m l - d (m l))})
      atTop (𝓝 0) := by
    have hb := (tendsto_prob_bad_saddle hZ_meas hZ_indep hZ_ident hZ_mean
      hd'_bounds hd'_div).comp hm_top
    refine hb.congr fun l ↦ ?_
    simp only [Function.comp_apply, hd'_eq]
  have hi_m := tendstoInMeasure_comp_tendsto
    (f := fun n ω ↦ elemSymmRV n (d n) Z ω / (n.choose (d n) : ℝ)) (m := m) hi hm_top
  have hlog_m : TendstoInMeasure P
      (fun l ω ↦ Real.log (elemSymmRV (m l) (d (m l)) Z ω / ((m l).choose (d (m l)) : ℝ)))
      atTop 0 :=
    tendstoInMeasure_log_of_tendstoInMeasure_one hi_m
  have hΨ_m : TendstoInMeasure P
      (fun l ω ↦ saddleMainTerm (m l) (d (m l)) (fun k ↦ Z k ω)) atTop 0 := by
    have hsub := tendstoInMeasure_zero_sub hlog_m hsaddle_m
    refine hsub.congr_left fun l ↦ Filter.Eventually.of_forall fun ω ↦ by ring
  let Gl : ℕ → Set Ω := fun l ↦
    {ω | (0 < d (m l) ∧ d (m l) < m l ∧
        (Finset.filter (fun k ↦ Z k ω = 0) (Finset.range (m l))).card < m l - d (m l)) ∧
      (3 / 4 : ℝ) ≤
        saddlePointRadius (m l) (d (m l)) (fun k ↦ Z k ω) * (d (m l) : ℝ) / (m l : ℝ) ∧
      saddlePointRadius (m l) (d (m l)) (fun k ↦ Z k ω) * (d (m l) : ℝ) / (m l : ℝ) ≤ 2}
  have hGl_compl : Tendsto (fun l ↦ P.real (Gl l)ᶜ) atTop (𝓝 0) := by
    have hr_tail := tendstoInMeasure_zero_iff_measureReal.1
      (tendstoInMeasure_one_iff.1 hr_m) (1 / 4) (by norm_num)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun l ↦ ?_)
      (by simpa only [add_zero] using hbad_m.add hr_tail)
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    by_cases h1 : 0 < d (m l) ∧ d (m l) < m l ∧
        (Finset.filter (fun k ↦ Z k ω = 0) (Finset.range (m l))).card < m l - d (m l)
    · right
      simp only [mem_ofPred_eq]
      by_contra hlt; push Not at hlt
      have habs := abs_lt.1 hlt
      exact hω ⟨h1, by linarith [habs.1], by linarith [habs.2]⟩
    · left; exact h1
  let δl : ℕ → Ω → ℝ := fun l ω ↦
    if ω ∈ Gl l then saddleMainTerm (m l) (d (m l)) (fun k ↦ Z k ω)
    else min 0 (scaledMeanDev Z (m l) (d (m l)) ω -
      (1 / 9 : ℝ) * (scaledTruncAboveSum Z (m l) (d (m l)) ω +
        scaledTruncBelowSqSum Z (m l) (d (m l)) ω))
  have hδl_zero : TendstoInMeasure P δl atTop 0 :=
    tendstoInMeasure_zero_of_congr_prob hΨ_m <|
      squeeze_zero (fun _ ↦ measureReal_nonneg) (fun l ↦ measureReal_mono fun ω hω ↦ by
        simp only [δl, mem_ofPred_eq] at hω ⊢
        intro hmem; simp [hmem] at hω) hGl_compl
  refine ⟨δl, hδl_zero, fun l ω ↦ ?_⟩
  dsimp only [δl]; split_ifs with hmem
  · obtain ⟨hgood, hr_low, hr_high⟩ := hmem
    have hm1 := hm_pos l
    have hd1 := (hd_bounds (m l) hm1).1
    have hm_pos_r : (0 : ℝ) < m l := Nat.cast_pos.2 hm1
    have hd_pos_r : (0 : ℝ) < d (m l) := Nat.cast_pos.2 hd1
    have hb := (saddleMainTerm_bounds hm1 hd1 (fun k _ ↦ hZ_nonneg k ω)
      (saddlePointRadius_spec hgood.1 hgood.2.1 (fun k _ ↦ hZ_nonneg k ω) hgood.2.2)).2
    let ρ := saddlePointRadius (m l) (d (m l)) (fun k ↦ Z k ω)
    have hρ_pos : 0 < ρ := saddlePointRadius_pos (m l) (d (m l)) _
    let r := ρ * (d (m l) : ℝ) / (m l : ℝ)
    have h13 : (1 / 3 : ℝ) ≤ 1 - 1 / (2 * r) := by
      have h2r : (3 / 2 : ℝ) ≤ 2 * r := by dsimp only [r, ρ]; linarith
      have hinv : 1 / (2 * r) ≤ 2 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hρ_le : ρ ≤ 2 * ((m l : ℝ) / (d (m l) : ℝ)) := by
      have hm2 := (div_le_iff₀ hm_pos_r).1 hr_high
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hd_pos_r).2 (by dsimp only [ρ]; linarith)
    have hQ_ge : (1 / 3 : ℝ) * (scaledTruncAboveSum Z (m l) (d (m l)) ω +
        scaledTruncBelowSqSum Z (m l) (d (m l)) ω) ≤
        saddleQuadSum (m l) (d (m l)) (fun k ↦ Z k ω) := by
      rw [saddleQuadSum_apply]; dsimp only [scaledTruncAboveSum, scaledTruncBelowSqSum]
      have hrew : (1 / 3 : ℝ) *
          (((d (m l) : ℝ) / (m l : ℝ)) *
            (∑ k ∈ Finset.range (m l), truncAbove (m l) (d (m l)) (Z k ω)) +
          ((d (m l) : ℝ) ^ 2 / (m l : ℝ) ^ 2) *
            ∑ k ∈ Finset.range (m l), truncBelow (m l) (d (m l)) (Z k ω) ^ 2) =
          ((d (m l) : ℝ) / (m l : ℝ)) * ∑ k ∈ Finset.range (m l),
            (truncAbove (m l) (d (m l)) (Z k ω) / 3 +
              ((d (m l) : ℝ) / (3 * (m l : ℝ))) *
                truncBelow (m l) (d (m l)) (Z k ω) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
        field_simp [hm_pos_r.ne']
      rw [hrew]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
      have hz := hZ_nonneg k ω
      by_cases hle : (d (m l) : ℝ) * Z k ω ≤ (m l : ℝ)
      · simp only [truncAbove_apply, not_lt.2 hle, ↓reduceIte, zero_div, zero_add,
          truncBelow_apply, hle]
        have hz_le : Z k ω ≤ (m l : ℝ) / (d (m l) : ℝ) := (le_div_iff₀' hd_pos_r).2 hle
        have hden : Z k ω + ρ ≤ 3 * ((m l : ℝ) / (d (m l) : ℝ)) := by linarith
        have h1 : Z k ω ^ 2 / (3 * ((m l : ℝ) / (d (m l) : ℝ))) ≤ Z k ω ^ 2 / (Z k ω + ρ) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
        refine le_trans ?_ h1
        field_simp [hm_pos_r.ne', hd_pos_r.ne']
        exact le_rfl
      · simp only [truncAbove_apply, not_le.1 hle, ↓reduceIte, truncBelow_apply, hle,
          zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
        have hz_gt : (m l : ℝ) / (d (m l) : ℝ) < Z k ω :=
          (div_lt_iff₀' hd_pos_r).2 (not_le.1 hle)
        have hden : Z k ω + ρ ≤ 3 * Z k ω := by linarith
        exact (div_le_div_iff₀ (by norm_num) (by positivity)).2 (by nlinarith)
    have hQ_nn : 0 ≤ saddleQuadSum (m l) (d (m l)) (fun k ↦ Z k ω) := by
      rw [saddleQuadSum_apply]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
        div_nonneg (sq_nonneg _) (by linarith [hZ_nonneg k ω]))
    have hm13 := mul_le_mul h13 hQ_ge
      (by linarith [scaledTruncAboveSum_nonneg hZ_nonneg (m l) (d (m l)) ω,
        scaledTruncBelowSqSum_nonneg Z (m l) (d (m l)) ω]) (by linarith)
    dsimp only [scaledMeanDev, r, ρ] at hb hm13 ⊢; linarith
  · linarith [min_le_right 0 (scaledMeanDev Z (m l) (d (m l)) ω -
      (1 / 9 : ℝ) * (scaledTruncAboveSum Z (m l) (d (m l)) ω +
        scaledTruncBelowSqSum Z (m l) (d (m l)) ω))]

/-- Step 2 of `(i) → (ii)`: uniform `O(1)` bounds on `(d^2/m) 𝔼[(truncBelow Z)^2]` and
`d 𝔼[truncAbove Z]` from Chebyshev's inequality and Feige's small-deviation inequality. -/
private lemma subseq_trunc_moments_bdd
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    (hZ_int : Integrable (Z 0) P) (hZ_mean : ∫ ω, Z 0 ω ∂P = 1)
    {d m : ℕ → ℕ} (hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n)
    (hm_pos : ∀ l, 1 ≤ m l)
    {δl : ℕ → Ω → ℝ} (hδl_zero : TendstoInMeasure P δl atTop 0)
    (hξ_lower : ∀ l ω,
      (1 / 9 : ℝ) * (scaledTruncAboveSum Z (m l) (d (m l)) ω +
        scaledTruncBelowSqSum Z (m l) (d (m l)) ω) + δl l ω ≤
      scaledMeanDev Z (m l) (d (m l)) ω) :
    ∃ K : ℝ, 0 < K ∧
      (∀ l, ((d (m l) : ℝ) ^ 2 / (m l : ℝ)) *
        (∫ ω, truncBelow (m l) (d (m l)) (Z 0 ω) ^ 2 ∂P) ≤ K) ∧
      (∀ l, (d (m l) : ℝ) * (∫ ω, truncAbove (m l) (d (m l)) (Z 0 ω) ∂P) ≤ K) := by
  let Bl : ℕ → ℝ := fun l ↦
    ((d (m l) : ℝ) ^ 2 / (m l : ℝ)) * ∫ ω, truncBelow (m l) (d (m l)) (Z 0 ω) ^ 2 ∂P
  have hBl_bdd : ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ l, Bl l ≤ K₁ := by
    by_contra hnot; push Not at hnot
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.1
      ((tendstoInMeasure_zero_iff_measureReal.1 hδl_zero 1 zero_lt_one).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 52)))
    let M₀ : ℝ := ∑ j ∈ Finset.range L₀, Bl j
    have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ sq_nonneg _)
    obtain ⟨l, hl_gt⟩ := hnot (max M₀ 208) (by positivity)
    have hl_ge : L₀ ≤ l := by
      by_contra hlt; push Not at hlt
      have hle_sum : Bl l ≤ M₀ := Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
        (Finset.mem_range.2 hlt)
      linarith [le_max_left M₀ 208]
    have hBl_gt : 208 < Bl l := lt_of_le_of_lt (le_max_right M₀ 208) hl_gt
    have hδ_small : P.real {ω | 1 ≤ |δl l ω|} < 1 / 52 := hL₀ l hl_ge
    have hm1 := hm_pos l
    have hd1 := (hd_bounds (m l) hm1).1
    have hdn := (hd_bounds (m l) hm1).2
    have hm_pos_r : (0 : ℝ) < m l := Nat.cast_pos.2 hm1
    have hd_pos_r : (0 : ℝ) < d (m l) := Nat.cast_pos.2 hd1
    let W : ℕ → Ω → ℝ := fun k ω ↦ truncBelow (m l) (d (m l)) (Z k ω) ^ 2
    have hW_meas : ∀ k, Measurable (W k) := fun k ↦
      ((measurable_truncBelow (m l) (d (m l))).comp (hZ_meas k)).pow_const 2
    have hW_indep : iIndepFun W P :=
      hZ_indep.comp (fun _ z ↦ truncBelow (m l) (d (m l)) z ^ 2)
        (fun _ ↦ (measurable_truncBelow (m l) (d (m l))).pow_const 2)
    have hW_ident : ∀ k, IdentDistrib (W k) (W 0) P P := fun k ↦
      (hZ_ident k).comp ((measurable_truncBelow (m l) (d (m l))).pow_const 2)
    have hW_Lp : ∀ k, MemLp (W k) 2 P := fun k ↦
      MemLp.of_bound (hW_meas k).aestronglyMeasurable (((m l : ℝ) / (d (m l) : ℝ)) ^ 2)
        (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [W]; rw [Real.norm_of_nonneg (sq_nonneg _)]
          simp only [truncBelow_apply]; split_ifs with h
          · exact pow_le_pow_left₀ (hZ_nonneg k ω) ((le_div_iff₀' hd_pos_r).2 h) 2
          · rw [zero_pow (by norm_num : 2 ≠ 0)]; positivity)
    let SW : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range (m l), W k ω
    have hSW_Lp : MemLp SW 2 P := memLp_finsetSum _ fun k _ ↦ hW_Lp k
    have hSW_mean : ∫ ω, SW ω ∂P = (m l : ℝ) * ∫ ω, W 0 ω ∂P := by
      rw [integral_finsetSum _ fun k _ ↦ (hW_Lp k).integrable one_le_two,
        Finset.sum_congr rfl fun k _ ↦ (hW_ident k).integral_eq, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    have hSW_var : Var[SW; P] ≤ ((m l : ℝ) ^ 3 / (d (m l) : ℝ) ^ 2) * ∫ ω, W 0 ω ∂P := by
      have hmem : ∀ k ∈ Finset.range (m l), MemLp (W k) 2 P := fun k _ ↦ hW_Lp k
      rw [variance_fun_sum' hmem]
      have hc : ∀ i ∈ Finset.range (m l),
          (∑ j ∈ Finset.range (m l), cov[W i, W j; P]) = Var[W 0; P] := fun i hi ↦ by
        rw [Finset.sum_eq_single i]
        · rw [covariance_self (hmem i hi).aestronglyMeasurable.aemeasurable,
            (hW_ident i).variance_eq]
        · intro j hj hji; exact (hW_indep.indepFun hji.symm).covariance_eq_zero
            (hmem i hi) (hmem j hj)
        · intro hi'; exact absurd hi hi'
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hvar0 : Var[W 0; P] ≤ ((m l : ℝ) / (d (m l) : ℝ)) ^ 2 * ∫ ω, W 0 ω ∂P := by
        refine (variance_le_expectation_sq (hW_Lp 0).aestronglyMeasurable).trans ?_
        rw [← integral_const_mul]
        refine integral_mono (hW_Lp 0).integrable_sq
          (((hW_Lp 0).integrable one_le_two).const_mul _) fun ω ↦ ?_
        have hW_le : W 0 ω ≤ ((m l : ℝ) / (d (m l) : ℝ)) ^ 2 := by
          dsimp only [W]; simp only [truncBelow_apply]; split_ifs with h
          · exact pow_le_pow_left₀ (hZ_nonneg 0 ω) ((le_div_iff₀' hd_pos_r).2 h) 2
          · rw [zero_pow (by norm_num : 2 ≠ 0)]; positivity
        have hW_nn : 0 ≤ W 0 ω := sq_nonneg _
        change W 0 ω ^ 2 ≤ ((m l : ℝ) / (d (m l) : ℝ)) ^ 2 * W 0 ω
        nlinarith
      refine (mul_le_mul_of_nonneg_left hvar0 hm_pos_r.le).trans_eq ?_
      field_simp [hd_pos_r.ne']
    have hV_cheb : P.real {ω | Bl l / 2 ≤
        |scaledTruncBelowSqSum Z (m l) (d (m l)) ω - Bl l|} ≤ 1 / 52 := by
      let r : ℝ := (Bl l / 2) * ((m l : ℝ) ^ 2 / (d (m l) : ℝ) ^ 2)
      have hr_pos : 0 < r := by dsimp only [r]; positivity
      have heq_set : {ω | Bl l / 2 ≤ |scaledTruncBelowSqSum Z (m l) (d (m l)) ω - Bl l|} =
          {ω | r ≤ |SW ω - ∫ ω', SW ω' ∂P|} := by
        ext ω; simp only [mem_ofPred_eq, scaledTruncBelowSqSum, Bl, SW, W, hSW_mean]
        have hid : ((d (m l) : ℝ) ^ 2 / (m l : ℝ) ^ 2) * ∑ k ∈ Finset.range (m l),
            truncBelow (m l) (d (m l)) (Z k ω) ^ 2 -
            ((d (m l) : ℝ) ^ 2 / (m l : ℝ)) *
              ∫ ω', truncBelow (m l) (d (m l)) (Z 0 ω') ^ 2 ∂P =
            ((d (m l) : ℝ) ^ 2 / (m l : ℝ) ^ 2) *
              ((∑ k ∈ Finset.range (m l), truncBelow (m l) (d (m l)) (Z k ω) ^ 2) -
                (m l : ℝ) * ∫ ω', truncBelow (m l) (d (m l)) (Z 0 ω') ^ 2 ∂P) := by
          field_simp [hm_pos_r.ne']
        rw [hid, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (d (m l) : ℝ) ^ 2 / (m l : ℝ) ^ 2)]
        dsimp only [r]
        constructor <;> intro h
        · have hm := mul_le_mul_of_nonneg_right h
            (show (0 : ℝ) ≤ (m l : ℝ) ^ 2 / (d (m l) : ℝ) ^ 2 by positivity)
          refine hm.trans_eq ?_; field_simp [hm_pos_r.ne', hd_pos_r.ne']
        · have hm := mul_le_mul_of_nonneg_left h
            (show (0 : ℝ) ≤ (d (m l) : ℝ) ^ 2 / (m l : ℝ) ^ 2 by positivity)
          refine le_trans ?_ hm
          dsimp only [Bl]; field_simp [hm_pos_r.ne', hd_pos_r.ne']; exact le_rfl
      rw [heq_set]
      refine (measureReal_abs_sub_ge_le_variance_div_sq hSW_Lp hr_pos).trans ?_
      have hdiv_le : Var[SW; P] / r ^ 2 ≤ 4 / Bl l := by
        refine (div_le_div_of_nonneg_right hSW_var (sq_nonneg r)).trans ?_
        dsimp only [r, Bl, W]
        have hBl_ne : (((d (m l) : ℝ) ^ 2 / (m l : ℝ)) *
            ∫ ω, truncBelow (m l) (d (m l)) (Z 0 ω) ^ 2 ∂P) ≠ 0 := by
          dsimp only [Bl] at hBl_gt; linarith
        field_simp [hm_pos_r.ne', hd_pos_r.ne', hBl_ne]; linarith
      exact hdiv_le.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    have hfeige := ProbabilityTheory.feige_sum_nonneg_le_mean_add_one (m l) hZ_indep
      (fun k _ ↦ hZ_meas k) (fun k _ ↦ Filter.Eventually.of_forall (hZ_nonneg k))
      (fun k _ ↦ (hZ_ident k).symm.integrable_iff.1 hZ_int)
      (fun k _ ↦ by rw [(hZ_ident k).integral_eq, hZ_mean])
    simp_rw [fun k ↦ (hZ_ident k).integral_eq, hZ_mean, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at hfeige
    have hsub_univ : (univ : Set Ω) ⊆
        {ω | ∑ k ∈ Finset.range (m l), Z k ω ≤ (m l : ℝ) + 1}ᶜ ∪
        {ω | Bl l / 2 ≤ |scaledTruncBelowSqSum Z (m l) (d (m l)) ω - Bl l|} ∪
        {ω | 1 ≤ |δl l ω|} := by
      intro ω _; by_contra hnot
      simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_le] at hnot
      obtain ⟨⟨hsum_le, hV_close⟩, hδ_lt⟩ := hnot
      have hξ_le1 : scaledMeanDev Z (m l) (d (m l)) ω ≤ 1 := by
        dsimp only [scaledMeanDev]
        have h1 : (∑ k ∈ Finset.range (m l), Z k ω) / (m l : ℝ) - 1 ≤ 1 / (m l : ℝ) := by
          rw [div_sub_one hm_pos_r.ne', div_le_div_iff_of_pos_right hm_pos_r]; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hd_pos_r.le
        have h3 : (d (m l) : ℝ) * (1 / (m l : ℝ)) ≤ 1 := by
          rw [mul_one_div, div_le_one hm_pos_r]; exact Nat.cast_le.2 hdn
        linarith
      have hV_gt : Bl l / 2 < scaledTruncBelowSqSum Z (m l) (d (m l)) ω := by
        linarith [(abs_lt.1 hV_close).1]
      have hδ_gt : -1 < δl l ω := (abs_lt.1 hδ_lt).1
      have hζ_nn := scaledTruncAboveSum_nonneg hZ_nonneg (m l) (d (m l)) ω
      have hlow := hξ_lower l ω
      linarith
    have hmeas_sum : MeasurableSet {ω | ∑ k ∈ Finset.range (m l), Z k ω ≤ (m l : ℝ) + 1} :=
      measurableSet_le (Finset.measurable_sum _ fun k _ ↦ hZ_meas k) measurable_const
    have h1 := (measureReal_mono (μ := P) hsub_univ).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
    rw [probReal_univ, measureReal_compl hmeas_sum, probReal_univ] at h1
    linarith
  obtain ⟨K₁, hK₁_pos, hK₁_le⟩ := hBl_bdd
  let Al : ℕ → ℝ := fun l ↦ (d (m l) : ℝ) * ∫ ω, truncAbove (m l) (d (m l)) (Z 0 ω) ∂P
  have hAl_bdd : ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ l, Al l ≤ K₂ := by
    by_contra hnot; push Not at hnot
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.1
      ((tendstoInMeasure_zero_iff_measureReal.1 hδl_zero 1 zero_lt_one).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 52)))
    let R : ℝ := Real.sqrt (52 * K₁)
    have hR_pos : 0 < R := Real.sqrt_pos.2 (by positivity)
    let M₀ : ℝ := ∑ j ∈ Finset.range L₀, Al j
    have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity)
      (integral_nonneg fun ω ↦ by simp only [truncAbove_apply]; split_ifs <;>
        simp [hZ_nonneg 0 ω])
    obtain ⟨l, hl_gt⟩ := hnot (max M₀ (9 * (R + 3))) (by positivity)
    have hl_ge : L₀ ≤ l := by
      by_contra hlt; push Not at hlt
      have hle_sum : Al l ≤ M₀ := Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (by positivity) (integral_nonneg fun ω ↦ by
          simp only [truncAbove_apply]; split_ifs <;> simp [hZ_nonneg 0 ω]))
        (Finset.mem_range.2 hlt)
      linarith [le_max_left M₀ (9 * (R + 3))]
    have hAl_gt : 9 * (R + 3) < Al l := lt_of_le_of_lt (le_max_right M₀ (9 * (R + 3))) hl_gt
    have hδ_small : P.real {ω | 1 ≤ |δl l ω|} < 1 / 52 := hL₀ l hl_ge
    have hm1 := hm_pos l
    have hd1 := (hd_bounds (m l) hm1).1
    have hdn := (hd_bounds (m l) hm1).2
    have hm_pos_r : (0 : ℝ) < m l := Nat.cast_pos.2 hm1
    obtain ⟨hη_Lp, hη_mean0, hη_var, _⟩ := scaledCenteredTruncBelowSum_memLp_var hZ_meas hZ_indep
      hZ_ident hZ_nonneg hm1 hd1 (hK₁_le l)
    have hη_cheb : P.real {ω | R ≤ |scaledCenteredTruncBelowSum P Z (m l) (d (m l)) ω|} ≤
        1 / 52 := by
      have hc := measureReal_abs_sub_ge_le_variance_div_sq hη_Lp hR_pos
      simp only [hη_mean0, sub_zero] at hc
      refine hc.trans ((div_le_div_of_nonneg_right hη_var (sq_nonneg R)).trans_eq ?_)
      dsimp only [R]; rw [Real.sq_sqrt (by positivity)]
      field_simp [hK₁_pos.ne']
    let Tk : ℕ → Ω → ℝ := fun k ω ↦ truncAbove (m l) (d (m l)) (Z k ω)
    have hTk_meas : ∀ k, Measurable (Tk k) := fun k ↦
      (measurable_truncAbove (m l) (d (m l))).comp (hZ_meas k)
    have hTk_indep : iIndepFun Tk P :=
      hZ_indep.comp (fun _ ↦ truncAbove (m l) (d (m l)))
        (fun _ ↦ measurable_truncAbove (m l) (d (m l)))
    have hTk_ident : ∀ k, IdentDistrib (Tk k) (Tk 0) P P := fun k ↦
      (hZ_ident k).comp (measurable_truncAbove (m l) (d (m l)))
    have hTk_mean_le : ∫ ω, Tk 0 ω ∂P ≤ 1 := by
      refine (integral_mono (integrable_truncAbove (hZ_meas 0) (hZ_nonneg 0) hZ_int
        (m l) (d (m l))) hZ_int fun ω ↦ ?_).trans_eq hZ_mean
      dsimp only [Tk]; simp only [truncAbove_apply]; split_ifs <;> linarith [hZ_nonneg 0 ω]
    have hfeige := ProbabilityTheory.feige_sum_nonneg_le_mean_add_one (m l) hTk_indep
      (fun k _ ↦ hTk_meas k)
      (fun k _ ↦ Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [Tk]; simp only [truncAbove_apply]; split_ifs <;> simp [hZ_nonneg k ω])
      (fun k _ ↦ (hTk_ident k).symm.integrable_iff.1
        (integrable_truncAbove (hZ_meas 0) (hZ_nonneg 0) hZ_int (m l) (d (m l))))
      (fun k _ ↦ by rw [(hTk_ident k).integral_eq]; exact hTk_mean_le)
    simp_rw [fun k ↦ (hTk_ident k).integral_eq, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hfeige
    have hsub_univ : (univ : Set Ω) ⊆
        {ω | ∑ k ∈ Finset.range (m l), Tk k ω ≤ (m l : ℝ) * (∫ x, Tk 0 x ∂P) + 1}ᶜ ∪
        {ω | R ≤ |scaledCenteredTruncBelowSum P Z (m l) (d (m l)) ω|} ∪
        {ω | 1 ≤ |δl l ω|} := by
      intro ω _; by_contra hnot
      simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_le] at hnot
      obtain ⟨⟨hsum_le, hη_lt⟩, hδ_lt⟩ := hnot
      have hζ_sub_le : scaledTruncAboveSum Z (m l) (d (m l)) ω - Al l ≤ 1 := by
        dsimp only [scaledTruncAboveSum, Al, Tk] at hsum_le ⊢
        have h1 : ((d (m l) : ℝ) / (m l : ℝ)) *
            ∑ k ∈ Finset.range (m l), truncAbove (m l) (d (m l)) (Z k ω) ≤
            ((d (m l) : ℝ) / (m l : ℝ)) *
              ((m l : ℝ) * (∫ x, truncAbove (m l) (d (m l)) (Z 0 x) ∂P) + 1) :=
          mul_le_mul_of_nonneg_left (not_lt.1 hsum_le) (by positivity)
        have h2 : ((d (m l) : ℝ) / (m l : ℝ)) *
            ((m l : ℝ) * (∫ x, truncAbove (m l) (d (m l)) (Z 0 x) ∂P) + 1) =
            (d (m l) : ℝ) * (∫ x, truncAbove (m l) (d (m l)) (Z 0 x) ∂P) +
              (d (m l) : ℝ) / (m l : ℝ) := by field_simp [hm_pos_r.ne']
        have h3 : (d (m l) : ℝ) / (m l : ℝ) ≤ 1 :=
          (div_le_one hm_pos_r).2 (Nat.cast_le.2 hdn)
        linarith
      have hlow := hξ_lower l ω
      rw [scaledMeanDev_decomp (hZ_meas 0) (hZ_nonneg 0) hZ_int hZ_mean hm1 (d (m l)) ω] at hlow
      have hV_nn := scaledTruncBelowSqSum_nonneg Z (m l) (d (m l)) ω
      have hη_le : scaledCenteredTruncBelowSum P Z (m l) (d (m l)) ω < R := (abs_lt.1 hη_lt).2
      have hδ_gt : -1 < δl l ω := (abs_lt.1 hδ_lt).1
      dsimp only [Al] at hAl_gt hζ_sub_le; linarith
    have hmeas_sum : MeasurableSet
        {ω | ∑ k ∈ Finset.range (m l), Tk k ω ≤ (m l : ℝ) * (∫ x, Tk 0 x ∂P) + 1} :=
      measurableSet_le (Finset.measurable_sum _ fun k _ ↦ hTk_meas k) measurable_const
    have h1 := (measureReal_mono (μ := P) hsub_univ).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
    rw [probReal_univ, measureReal_compl hmeas_sum, probReal_univ] at h1
    linarith
  obtain ⟨K₂, hK₂_pos, hK₂_le⟩ := hAl_bdd
  exact ⟨max K₁ K₂ + 1, by positivity,
    fun l ↦ (hK₁_le l).trans (by linarith [le_max_left K₁ K₂]),
    fun l ↦ (hK₂_le l).trans (by linarith [le_max_right K₁ K₂])⟩

/-- Step 3 of `(i) → (ii)`: combining Steps 1 and 2 with `(iv)` yields `ξ_{m l} → 0` in
probability. -/
private lemma subseq_ii_of_i_of_tendsto_atTop
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    (hZ_int : Integrable (Z 0) P) (hZ_mean : ∫ ω, Z 0 ω ∂P = 1)
    {d m : ℕ → ℕ} (hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n)
    (hm_strict : StrictMono m) (hm_pos : ∀ l, 1 ≤ m l)
    (hd_sub_top : Tendsto (fun l ↦ d (m l)) atTop atTop)
    (hd_sq : Tendsto (fun n ↦ (d n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0))
    (hiv : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω |
      (d n : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1) < -ε}) atTop (𝓝 0))
    (hi : TendstoInMeasure P
      (fun n ω ↦ elemSymmRV n (d n) Z ω / (n.choose (d n) : ℝ)) atTop 1) :
    TendstoInMeasure P
      (fun l ω ↦ (d (m l) : ℝ) * ((∑ k ∈ Finset.range (m l), Z k ω) / (m l : ℝ) - 1))
      atTop 0 := by
  obtain ⟨δl, hδl_zero, hξ_lower⟩ := subseq_exists_saddle_lower_bound hZ_meas hZ_indep hZ_ident
    hZ_nonneg hZ_int hZ_mean hd_bounds hm_strict hm_pos hd_sub_top hd_sq hi
  obtain ⟨K, hK_pos, hB_le, hA_le⟩ := subseq_trunc_moments_bdd hZ_meas hZ_indep hZ_ident
    hZ_nonneg hZ_int hZ_mean hd_bounds hm_pos hδl_zero hξ_lower
  let Al : ℕ → ℝ := fun l ↦ (d (m l) : ℝ) * ∫ ω, truncAbove (m l) (d (m l)) (Z 0 ω) ∂P
  let ηl : ℕ → Ω → ℝ := fun l ↦ scaledCenteredTruncBelowSum P Z (m l) (d (m l))
  let ξl : ℕ → Ω → ℝ := fun l ↦ scaledMeanDev Z (m l) (d (m l))
  have hη_Lp_sq : ∀ l, MemLp (ηl l) 2 P ∧ ∫ ω, ηl l ω ^ 2 ∂P ≤ K := fun l ↦ by
    obtain ⟨h1, _, _, h4⟩ := scaledCenteredTruncBelowSum_memLp_var hZ_meas hZ_indep hZ_ident
      hZ_nonneg (hm_pos l) (hd_bounds (m l) (hm_pos l)).1 (hB_le l)
    exact ⟨h1, h4⟩
  have hL1_zero : Tendsto (fun l ↦ ∫ ω, |ξl l ω| ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    let ε : ℝ := δ / 6
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    let M : ℝ := max (2 * K) (4 * K / ε)
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hiv_m : Tendsto (fun l ↦ P.real {ω | ξl l ω < -ε}) atTop (𝓝 0) :=
      (hiv ε hε_pos).comp hm_strict.tendsto_atTop
    filter_upwards [hiv_m.eventually
      (gt_mem_nhds (show (0 : ℝ) < ε / M from div_pos hε_pos hM_pos))] with l hl_prob
    have hm1 := hm_pos l
    have hm_pos_r : (m l : ℝ) ≠ 0 := (Nat.cast_pos.2 hm1).ne'
    have hsum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range (m l), Z k ω) P :=
      integrable_finsetSum' _ fun k _ ↦ (hZ_ident k).symm.integrable_iff.1 hZ_int
    have hsum_mean : ∫ ω, (∑ k ∈ Finset.range (m l), Z k ω) ∂P = (m l : ℝ) := by
      rw [integral_finsetSum _ fun k _ ↦ (hZ_ident k).symm.integrable_iff.1 hZ_int,
        Finset.sum_congr rfl fun k _ ↦ (hZ_ident k).integral_eq, hZ_mean, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
    have hξ_int : Integrable (ξl l) P :=
      ((hsum_int.div_const (m l : ℝ)).sub (integrable_const 1)).const_mul _
    have hξ_mean0 : ∫ ω, ξl l ω ∂P = 0 := by
      dsimp only [ξl, scaledMeanDev]
      rw [integral_const_mul, integral_sub (hsum_int.div_const _) (integrable_const 1),
        integral_div, hsum_mean, div_self hm_pos_r, integral_const, probReal_univ, one_smul,
        sub_self, mul_zero]
    have hpos_int : Integrable (fun ω ↦ max (ξl l ω) 0) P := hξ_int.sup (integrable_const 0)
    have hneg_int : Integrable (fun ω ↦ max (-ξl l ω) 0) P :=
      hξ_int.neg.sup (integrable_const 0)
    have hdiff_eq : (fun ω ↦ max (ξl l ω) 0 - max (-ξl l ω) 0) = ξl l := by
      ext ω; rcases le_total 0 (ξl l ω) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
    have hsum_abs : (fun ω ↦ max (ξl l ω) 0 + max (-ξl l ω) 0) = fun ω ↦ |ξl l ω| := by
      ext ω; rcases le_total 0 (ξl l ω) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
      · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]
    have hpos_eq_neg : ∫ ω, max (ξl l ω) 0 ∂P = ∫ ω, max (-ξl l ω) 0 ∂P := by
      have := integral_sub hpos_int hneg_int
      change ∫ ω, (max (ξl l ω) 0 - max (-ξl l ω) 0) ∂P = _ at this
      rw [hdiff_eq, hξ_mean0] at this; linarith
    have habs_eq : ∫ ω, |ξl l ω| ∂P = 2 * ∫ ω, max (-ξl l ω) 0 ∂P := by
      rw [← hsum_abs, integral_add hpos_int hneg_int, hpos_eq_neg]; ring
    obtain ⟨hη_Lp, hη_sq_le⟩ := hη_Lp_sq l
    have hmeas_lt : MeasurableSet {ω | ξl l ω < -ε} :=
      measurableSet_lt (((Finset.measurable_sum _ fun k _ ↦ hZ_meas k).div_const _ |>.sub
        measurable_const).const_mul _) measurable_const
    let ind : Ω → ℝ := Set.indicator {ω | ξl l ω < -ε} 1
    have hind_int : Integrable ind P := (integrable_const (1 : ℝ)).indicator hmeas_lt
    have hind_int_eq : ∫ ω, ind ω ∂P = P.real {ω | ξl l ω < -ε} :=
      integral_indicator_one hmeas_lt
    have hrhs_int : Integrable (fun ω ↦ ε + M * ind ω + (4 / M) * ηl l ω ^ 2) P :=
      ((integrable_const ε).add (hind_int.const_mul M)).add (hη_Lp.integrable_sq.const_mul _)
    have hpwise : ∀ ω, max (-ξl l ω) 0 ≤ ε + M * ind ω + (4 / M) * ηl l ω ^ 2 := fun ω ↦ by
      have hζ_nn := scaledTruncAboveSum_nonneg hZ_nonneg (m l) (d (m l)) ω
      have hdec := scaledMeanDev_decomp (hZ_meas 0) (hZ_nonneg 0) hZ_int hZ_mean hm1 (d (m l)) ω
      have hζ_ge : ηl l ω - Al l ≤ ξl l ω := by dsimp only [ξl, ηl, Al]; linarith
      have hpw := max_neg_le_piecewise hε_pos hζ_ge (hA_le l) (le_max_left _ _) hM_pos
      have hind_eq : (if ξl l ω < -ε then (1 : ℝ) else 0) = ind ω := by
        dsimp only [ind]; by_cases h : ξl l ω < -ε <;> simp [h]
      rwa [hind_eq] at hpw
    have hrhs_val : ∫ ω, (ε + M * ind ω + (4 / M) * ηl l ω ^ 2) ∂P =
        ε + M * P.real {ω | ξl l ω < -ε} + (4 / M) * ∫ ω, ηl l ω ^ 2 ∂P := by
      have h1 : ∫ ω, (ε + M * ind ω + (4 / M) * ηl l ω ^ 2) ∂P =
          (∫ ω, (ε + M * ind ω) ∂P) + ∫ ω, (4 / M) * ηl l ω ^ 2 ∂P :=
        integral_add ((integrable_const ε).add (hind_int.const_mul M))
          (hη_Lp.integrable_sq.const_mul (4 / M))
      have h2 : ∫ ω, (ε + M * ind ω) ∂P = (∫ _ω, ε ∂P) + ∫ ω, M * ind ω ∂P :=
        integral_add (integrable_const ε) (hind_int.const_mul M)
      rw [h1, h2, integral_const, probReal_univ, one_smul, integral_const_mul, hind_int_eq,
        integral_const_mul]
    have hint_le : ∫ ω, max (-ξl l ω) 0 ∂P ≤
        ε + M * P.real {ω | ξl l ω < -ε} + (4 / M) * ∫ ω, ηl l ω ^ 2 ∂P :=
      (integral_mono hneg_int hrhs_int hpwise).trans_eq hrhs_val
    have hη_term : (4 / M) * ∫ ω, ηl l ω ^ 2 ∂P ≤ ε := by
      have h1 : (4 / M) * ∫ ω, ηl l ω ^ 2 ∂P ≤ (4 / M) * K :=
        mul_le_mul_of_nonneg_left hη_sq_le (by positivity)
      have h2 : 4 * K / ε ≤ M := le_max_right _ _
      have h3 : (4 / M) * K ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
        have := (div_le_iff₀ hε_pos).1 h2; linarith
      exact h1.trans h3
    have hM_term : M * P.real {ω | ξl l ω < -ε} < ε := by
      have := mul_lt_mul_of_pos_left (show P.real {ω | ξl l ω < -ε} < ε / M from hl_prob) hM_pos
      rwa [mul_div_cancel₀ _ hM_pos.ne'] at this
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _), habs_eq]
    dsimp only [ε] at hint_le hη_term hM_term; linarith
  rw [tendstoInMeasure_zero_iff_measureReal]; intro r hr
  refine squeeze_zero (fun l ↦ measureReal_nonneg) (fun l ↦ ?_)
    (by simpa only [zero_div] using hL1_zero.div_const r)
  have hξ_int : Integrable (fun ω ↦ |ξl l ω|) P :=
    ((((integrable_finsetSum' _ fun k _ ↦
      (hZ_ident k).symm.integrable_iff.1 hZ_int).div_const (m l : ℝ)).sub
      (integrable_const 1)).const_mul _).abs
  have hm_set : MeasurableSet {ω | r ≤ |ξl l ω|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((((Finset.measurable_sum _ fun k _ ↦ hZ_meas k).div_const _).sub
        measurable_const).const_mul _))
  have hmarkov := setIntegral_ge_of_const_le hm_set (measure_ne_top P _)
    (fun ω (hω : r ≤ |ξl l ω|) ↦ hω) hξ_int.integrableOn
  rw [smul_eq_mul] at hmarkov
  exact (le_div_iff₀ hr).2 (hmarkov.trans
    (setIntegral_le_integral hξ_int (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)))

private lemma ii_of_i
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    (hZ_nondeg : ∀ c : ℝ, 0 < P {ω | Z 0 ω ≠ c})
    (hZ_int : Integrable (Z 0) P) (hZ_mean : ∫ ω, Z 0 ω ∂P = 1)
    {d : ℕ → ℕ} (hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n)
    (hi : TendstoInMeasure P (fun n ω ↦ elemSymmRV n (d n) Z ω / (n.choose (d n) : ℝ)) atTop 1) :
    TendstoInMeasure P
      (fun n ω ↦ (d n : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1)) atTop 0 := by
  have hi_shift := tendstoInMeasure_comp_tendsto
    (f := fun n ω ↦ elemSymmRV n (d n) Z ω / (n.choose (d n) : ℝ))
    (m := fun l ↦ l + 1) hi (tendsto_add_atTop_nat 1)
  have hiv_shift := subseq_iv_of_i hZ_nonneg (m := fun l ↦ l + 1)
    (fun l ↦ hd_bounds (l + 1) (by omega)) hi_shift
  have hiv : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω |
      (d n : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1) < -ε}) atTop (𝓝 0) :=
    fun ε hε ↦ (tendsto_add_atTop_iff_nat 1).1 (hiv_shift ε hε)
  have hd_sq : Tendsto (fun n ↦ (d n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 <|
      subseq_d_sq_div_tendsto_zero_of_iv hZ_meas hZ_indep hZ_ident hZ_nonneg hZ_int hZ_mean
        hZ_nondeg (tendsto_add_atTop_nat 1) (fun l ↦ by omega) hiv_shift
  let ξ : ℕ → Ω → ℝ := fun n ω ↦ (d n : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1)
  by_contra hnot
  rw [tendstoInMeasure_zero_iff_measureReal] at hnot; push Not at hnot
  obtain ⟨ε₀, hε₀_pos, hnot_lim⟩ := hnot
  rw [Metric.tendsto_nhds] at hnot_lim; push Not at hnot_lim
  obtain ⟨δ₀, hδ₀_pos, hfreq⟩ := hnot_lim
  have hfreq' : ∃ᶠ n in atTop, δ₀ ≤ P.real {ω | ε₀ ≤ |ξ n ω|} :=
    hfreq.mono fun n hn ↦ by rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn
  by_cases hbdd : ∃ D : ℕ, ∀ᶠ n in atTop, δ₀ ≤ P.real {ω | ε₀ ≤ |ξ n ω|} → d n ≤ D
  · obtain ⟨D, hD_ev⟩ := hbdd
    have hslln : ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ (∑ k ∈ Finset.range n, Z k ω) / (n : ℝ)) atTop (𝓝 1) := by
      simpa [hZ_mean] using ProbabilityTheory.strong_law_ae_real Z hZ_int
        (fun _ _ hij ↦ hZ_indep.indepFun hij) hZ_ident
    have hprob_one : TendstoInMeasure P
        (fun n ω ↦ ((D + 1 : ℕ) : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1))
        atTop 0 := by
      refine tendstoInMeasure_zero_const_mul ((D + 1 : ℕ) : ℝ) <|
        MeasureTheory.tendstoInMeasure_of_tendsto_ae
          (fun n ↦ (((Finset.measurable_sum _ fun k _ ↦ hZ_meas k).div_const _).sub
            measurable_const).aestronglyMeasurable) ?_
      filter_upwards [hslln] with ω hω; simpa using hω.sub_const 1
    have hlt_δ := (tendstoInMeasure_zero_iff_measureReal.1 hprob_one ε₀ hε₀_pos).eventually
      (gt_mem_nhds hδ₀_pos)
    obtain ⟨n, hδ_le, hdD, hprob_lt⟩ := (hfreq'.and_eventually (hD_ev.and hlt_δ)).exists
    have hle_prob : P.real {ω | ε₀ ≤ |ξ n ω|} ≤ P.real {ω | ε₀ ≤
        |((D + 1 : ℕ) : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1)|} := by
      refine measureReal_mono fun ω hω ↦ ?_
      simp only [mem_ofPred_eq, ξ] at hω ⊢
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hω ⊢
      exact hω.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_succ_of_le (hdD hδ_le)) (abs_nonneg _))
    linarith [show P.real {ω | ε₀ ≤
      |((D + 1 : ℕ) : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1)|} < δ₀ from hprob_lt]
  · push Not at hbdd
    have hstep : ∀ N K : ℕ, ∃ n : ℕ, N < n ∧ δ₀ ≤ P.real {ω | ε₀ ≤ |ξ n ω|} ∧ K ≤ d n :=
      fun N K ↦ ((hbdd K).and_eventually (eventually_gt_atTop N)).exists.imp fun n hn ↦
        ⟨hn.2, hn.1.1, hn.1.2.le⟩
    choose next hnext_gt hnext_prob hnext_d using hstep
    let m : ℕ → ℕ := fun l ↦ Nat.recOn l (next 0 1) (fun k prev ↦ next prev (k + 2))
    have hm_strict : StrictMono m := strictMono_nat_of_lt_succ fun l ↦ hnext_gt (m l) (l + 2)
    have hm_pos : ∀ l, 1 ≤ m l := fun l ↦ by
      cases l with
      | zero => exact hnext_gt 0 1
      | succ k => exact lt_of_le_of_lt (Nat.zero_le _) (hnext_gt (m k) (k + 2))
    have hm_prob : ∀ l, δ₀ ≤ P.real {ω | ε₀ ≤ |ξ (m l) ω|} := fun l ↦ by
      cases l with
      | zero => exact hnext_prob 0 1
      | succ k => exact hnext_prob (m k) (k + 2)
    have hd_sub_top : Tendsto (fun l ↦ d (m l)) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro K
      refine ⟨K, fun l hl ↦ ?_⟩
      cases l with
      | zero =>
        have : K = 0 := by omega
        subst this; exact Nat.zero_le _
      | succ k => exact (by omega : K ≤ k + 2).trans (hnext_d (m k) (k + 2))
    have hii_m := subseq_ii_of_i_of_tendsto_atTop hZ_meas hZ_indep hZ_ident hZ_nonneg hZ_int
      hZ_mean hd_bounds hm_strict hm_pos hd_sub_top hd_sq hiv hi
    obtain ⟨l, hl_lt⟩ := ((tendstoInMeasure_zero_iff_measureReal.1 hii_m ε₀ hε₀_pos).eventually
      (gt_mem_nhds hδ₀_pos)).exists
    linarith [hm_prob l, show P.real {ω | ε₀ ≤ |ξ (m l) ω|} < δ₀ from hl_lt]

/-! ### Main exported Theorem 2.4 equivalences and non-vacuity witness -/

/-- For i.i.d. nonnegative nondegenerate unit-mean random variables `Z_k` and `1 ≤ d(n) ≤ n`,
`S_n^{(d)} / n.choose d → 1` in probability if and only if `d(n) (S_n / n - 1) → 0` in
probability. -/
theorem theorem_2_4_i_iff_ii
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    (hZ_nondeg : ∀ c : ℝ, 0 < P {ω | Z 0 ω ≠ c})
    (hZ_int : Integrable (Z 0) P) (hZ_mean : ∫ ω, Z 0 ω ∂P = 1)
    {d : ℕ → ℕ} (hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n) :
    TendstoInMeasure P (fun n ω ↦ elemSymmRV n (d n) Z ω / (n.choose (d n) : ℝ)) atTop 1 ↔
    TendstoInMeasure P
      (fun n ω ↦ (d n : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1)) atTop 0 :=
  ⟨ii_of_i hZ_meas hZ_indep hZ_ident hZ_nonneg hZ_nondeg hZ_int hZ_mean hd_bounds,
   i_of_ii hZ_meas hZ_indep hZ_ident hZ_nonneg hZ_nondeg hZ_int hZ_mean hd_bounds⟩

/-- For i.i.d. nonnegative nondegenerate unit-mean random variables `Z_k` and `1 ≤ d(n) ≤ n`,
`S_n^{(d)} / n.choose d → 1` in probability if and only if `d(n) 𝔼[Z 1_{d Z > n}] → 0` and
`(d(n)^2 / n) 𝔼[Z^2 1_{d Z ≤ n}] → 0`. -/
theorem theorem_2_4_i_iff_iii
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    (hZ_nondeg : ∀ c : ℝ, 0 < P {ω | Z 0 ω ≠ c})
    (hZ_int : Integrable (Z 0) P) (hZ_mean : ∫ ω, Z 0 ω ∂P = 1)
    {d : ℕ → ℕ} (hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n) :
    TendstoInMeasure P (fun n ω ↦ elemSymmRV n (d n) Z ω / (n.choose (d n) : ℝ)) atTop 1 ↔
    (Tendsto (fun n ↦ (d n : ℝ) * ∫ ω in {ω | (n : ℝ) < (d n : ℝ) * Z 0 ω}, Z 0 ω ∂P)
      atTop (𝓝 0) ∧
    Tendsto (fun n ↦
        ((d n : ℝ) ^ 2 / (n : ℝ)) * ∫ ω in {ω | (d n : ℝ) * Z 0 ω ≤ (n : ℝ)}, Z 0 ω ^ 2 ∂P)
      atTop (𝓝 0)) :=
  (theorem_2_4_i_iff_ii hZ_meas hZ_indep hZ_ident hZ_nonneg hZ_nondeg hZ_int hZ_mean
    hd_bounds).trans
    (theorem_2_4_ii_iff_iii hZ_meas hZ_indep hZ_ident hZ_nonneg hZ_nondeg hZ_int hZ_mean
      hd_bounds)

/-- For i.i.d. nonnegative nondegenerate random variables `Z_0, Z_1, …` with `𝔼[Z_0] = 1` and any
degree sequence `d : ℕ → ℕ` satisfying `1 ≤ d(n) ≤ n` for all `1 ≤ n`, the three asymptotic
conditions
* `(i)` `S_n^{(d)} / \binom{n}{d} → 1` in probability,
* `(ii)` `d(n) (S_n^{(1)} / n - 1) → 0` in probability, and
* `(iii)` `d(n) 𝔼[Z_0 1_{d(n) Z_0 > n}] → 0` and `(d(n)^2 / n) 𝔼[Z_0^2 1_{d(n) Z_0 ≤ n}] → 0`
are mutually equivalent as `n → ∞`. -/
theorem theorem_2_4
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    (hZ_nondeg : ∀ c : ℝ, 0 < P {ω | Z 0 ω ≠ c})
    (hZ_int : Integrable (Z 0) P) (hZ_mean : ∫ ω, Z 0 ω ∂P = 1)
    {d : ℕ → ℕ} (hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n) :
    (TendstoInMeasure P (fun n ω ↦ elemSymmRV n (d n) Z ω / (n.choose (d n) : ℝ)) atTop 1 ↔
      TendstoInMeasure P
        (fun n ω ↦ (d n : ℝ) * (elemSymmRV n 1 Z ω / (n : ℝ) - 1)) atTop 0) ∧
    (TendstoInMeasure P
        (fun n ω ↦ (d n : ℝ) * (elemSymmRV n 1 Z ω / (n : ℝ) - 1)) atTop 0 ↔
      (Tendsto (fun n ↦ (d n : ℝ) * ∫ ω in {ω | (n : ℝ) < (d n : ℝ) * Z 0 ω}, Z 0 ω ∂P)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦
          ((d n : ℝ) ^ 2 / (n : ℝ)) * ∫ ω in {ω | (d n : ℝ) * Z 0 ω ≤ (n : ℝ)}, Z 0 ω ^ 2 ∂P)
        atTop (𝓝 0))) := by
  simp_rw [elemSymmRV_one]
  exact ⟨theorem_2_4_i_iff_ii hZ_meas hZ_indep hZ_ident hZ_nonneg hZ_nondeg hZ_int hZ_mean
      hd_bounds,
    theorem_2_4_ii_iff_iii hZ_meas hZ_indep hZ_ident hZ_nonneg hZ_nondeg hZ_int hZ_mean
      hd_bounds⟩

/-- Concrete joint non-vacuity witness: i.i.d. `{0, 2}`-valued random variables on `ℕ → Bool` under
the infinite fair-coin product measure with `d(n) = 1` satisfy all hypotheses and all three
equivalent asymptotic conditions `(i)`, `(ii)`, `(iii)` simultaneously. -/
theorem twoPointElemSymmLLN_nonvacuous :
    ∃ (P : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P) (Z : ℕ → (ℕ → Bool) → ℝ)
      (d : ℕ → ℕ),
      (∀ k, Measurable (Z k)) ∧
      iIndepFun Z P ∧
      (∀ k, IdentDistrib (Z k) (Z 0) P P) ∧
      (∀ k ω, 0 ≤ Z k ω) ∧
      (∀ c : ℝ, 0 < P {ω | Z 0 ω ≠ c}) ∧
      Integrable (Z 0) P ∧
      ∫ ω, Z 0 ω ∂P = 1 ∧
      (∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n) ∧
      TendstoInMeasure P (fun n ω ↦ elemSymmRV n (d n) Z ω / (n.choose (d n) : ℝ)) atTop 1 ∧
      TendstoInMeasure P
        (fun n ω ↦ (d n : ℝ) * (elemSymmRV n 1 Z ω / (n : ℝ) - 1)) atTop 0 ∧
      Tendsto (fun n ↦ (d n : ℝ) * ∫ ω in {ω | (n : ℝ) < (d n : ℝ) * Z 0 ω}, Z 0 ω ∂P)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦
          ((d n : ℝ) ^ 2 / (n : ℝ)) * ∫ ω in {ω | (d n : ℝ) * Z 0 ω ≤ (n : ℝ)}, Z 0 ω ^ 2 ∂P)
        atTop (𝓝 0) := by
  let μ₁ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true
  let μ₂ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
  have : IsFiniteMeasure μ₂ := ⟨by simp [μ₂]⟩
  let μ₀ : Measure Bool := μ₁ + μ₂
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, μ₁, μ₂, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let g : Bool → ℝ := fun b ↦ if b then 2 else 0
  let Z : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ g (ω k)
  let d : ℕ → ℕ := fun _ ↦ 1
  have hg_meas : Measurable g := measurable_of_finite g
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ hg_meas.comp (measurable_pi_apply k)
  have hZ_indep : iIndepFun Z P :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₀) (X := fun _ ↦ g)
      (fun _ ↦ hg_meas)
  have hmap : ∀ k, Measure.map (fun ω : ℕ → Bool ↦ ω k) P = μ₀ := fun k ↦
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) k
  have hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P := fun k ↦
    { aemeasurable_fst := (hZ_meas k).aemeasurable
      aemeasurable_snd := (hZ_meas 0).aemeasurable
      map_eq := by
        change Measure.map (g ∘ fun ω : ℕ → Bool ↦ ω k) P =
          Measure.map (g ∘ fun ω : ℕ → Bool ↦ ω 0) P
        rw [← Measure.map_map hg_meas (measurable_pi_apply k),
          ← Measure.map_map hg_meas (measurable_pi_apply 0), hmap k, hmap 0] }
  have hZ_nonneg : ∀ k ω, 0 ≤ Z k ω := fun k ω ↦ by dsimp only [Z, g]; split_ifs <;> norm_num
  have hZ_int : Integrable (Z 0) P :=
    (integrable_const (2 : ℝ)).mono' (hZ_meas 0).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [Z, g]; split_ifs <;> norm_num)
  have hZ_mean : ∫ ω, Z 0 ω ∂P = 1 := by
    change ∫ ω, g (ω 0) ∂P = 1
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hg_meas.aestronglyMeasurable, hmap 0]
    simp only [μ₀]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
    simp [μ₁, μ₂, g]
  have hZ_lt1 : P {ω | Z 0 ω = 1} < 1 := by
    have hempty : {ω : ℕ → Bool | Z 0 ω = 1} = ∅ := by
      ext ω; simp only [Z, g, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      cases ω 0 <;> norm_num
    rw [hempty, measure_empty]; exact zero_lt_one
  have hZ_nondeg := nondegenerate_of_mean_eq_one_of_prob_lt_one (hZ_meas 0) hZ_mean hZ_lt1
  have hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n := fun n hn1 ↦ ⟨le_rfl, hn1⟩
  have hiii1 : Tendsto (fun n ↦ (d n : ℝ) * ∫ ω in {ω | (n : ℝ) < (d n : ℝ) * Z 0 ω}, Z 0 ω ∂P)
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hempty : {ω : ℕ → Bool | (n : ℝ) < (d n : ℝ) * Z 0 ω} = ∅ := by
      ext ω; simp only [d, Z, g, Nat.cast_one, one_mul, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_lt]
      cases ω 0
      · simp only [Bool.false_eq_true, ↓reduceIte]; positivity
      · simp only [↓reduceIte]; exact_mod_cast hn2
    simp [hempty]
  have hiii2 : Tendsto (fun n ↦
      ((d n : ℝ) ^ 2 / (n : ℝ)) * ∫ ω in {ω | (d n : ℝ) * Z 0 ω ≤ (n : ℝ)}, Z 0 ω ^ 2 ∂P)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
      (fun n ↦ ?_) (show Tendsto (fun n : ℕ ↦ 4 / (n : ℝ)) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hZ2_int : Integrable (fun ω ↦ Z 0 ω ^ 2) P :=
      (integrable_const (4 : ℝ)).mono' ((hZ_meas 0).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by dsimp only [Z, g]; split_ifs <;> norm_num)
    have hint4 : ∫ ω in {ω | (d n : ℝ) * Z 0 ω ≤ (n : ℝ)}, Z 0 ω ^ 2 ∂P ≤ 4 := by
      refine (setIntegral_le_integral hZ2_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).trans ?_
      refine (integral_mono hZ2_int (integrable_const (4 : ℝ)) fun ω ↦ ?_).trans_eq (by simp)
      dsimp only [Z, g]; split_ifs <;> norm_num
    dsimp only [d] at hint4 ⊢; rw [Nat.cast_one] at hint4 ⊢; rw [one_pow]
    calc (1 / (n : ℝ)) * ∫ ω in {ω | 1 * Z 0 ω ≤ (n : ℝ)}, Z 0 ω ^ 2 ∂P
        ≤ (1 / (n : ℝ)) * 4 := mul_le_mul_of_nonneg_left hint4 (by positivity)
      _ = 4 / (n : ℝ) := by ring
  obtain ⟨hi_ii, hii_iii⟩ := theorem_2_4 hZ_meas hZ_indep hZ_ident hZ_nonneg hZ_nondeg hZ_int
    hZ_mean hd_bounds
  have hii := hii_iii.2 ⟨hiii1, hiii2⟩
  have hi := hi_ii.2 hii
  exact ⟨P, inferInstance, Z, d, hZ_meas, hZ_indep, hZ_ident, hZ_nonneg, hZ_nondeg, hZ_int,
    hZ_mean, hd_bounds, hi, hii, hiii1, hiii2⟩

end Papers.arxiv_2111_04296
