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

public import Papers.arxiv_2106_00902.TruncationCutoff
public import Papers.arxiv_2106_00902.CanonicalSpace
public import Papers.arxiv_2106_00902.CanonicalTruncMean
public import PaperLib.Probability.SublinearExpectation.Capacity

/-!
# Counterexamples and Separating Examples (`Examples 4.7` and `4.8`)

This module formalizes Examples 4.7 and 4.8 (`main.tex` lines 362–388) of Li
and Zong (`arXiv:2106.00902`), together with a counterexample showing why
Definition 4.1 alone does not ensure `φ(S_n / n) ∈ ℋ` for general `φ ∈ C_b(ℝ)`:

1. **Example 4.7 (Repaired)**: On $\Omega = \mathbb{N}$ with $X(j) = j$, the credal
   set $\mathcal{P} = \{P_m : m \in \mathbb{N}\}$ placing weights $1 / (2 M \cdot 2^k)$ at $2^k$
   ($k = 1, \dots, M$, $M = m + 1 \geq 2$) and the remaining mass at $1$ satisfies
   $\lim_{n \to \infty} \mathbb{E}^{\mathcal{P}}[\psi_n(X)] = 0$ while
   $\lim_{\lambda \to \infty} \mathbb{E}^{\mathcal{P}}[(|X| - \lambda)^+] = 1/2 \neq 0$
   (`tendsto_example47_upperExpectation_psiCutoff`,
   `tendsto_example47_upperExpectation_tailExcess`).
2. **Example 4.7 (Original literal exponents)**: With the literal weights $1/M^3$ at atoms $k M$
   ($k = 1, \dots, M$) in `main.tex` lines 365–371,
   $\mathbb{E}^{\mathcal{P}}[\psi_{m^2}(X)] \geq 1/16$ for all $m \geq 2$
   (`example47Orig_upperExpectation_psiCutoff_sq_ge`, `not_tendsto_example47Orig_psiCutoff`).
3. **Example 4.8**: On $\mathbb{R}^{\mathbb{N}}$ with i.i.d. marginal credal set
   $\{ (1 - 1/(m+1))\delta_0 + (1/(m+1))\delta_{m+1} : m \in \mathbb{N} \}$, $X_0$ is
   mean-certain ($\overline{\mu} = \underline{\mu} = 1$), yet for
   $\varphi(x) = \max(0, \min(1, 1 - x)) \in C_{b,\mathrm{Lip}}(\mathbb{R})$,
   $\mathbb{E}^{\mathcal{P}}[\varphi(S_n / n)] = 1$ for all $n \geq 1$
   (`example48_upperExpectation_testFun_partialSum`, `not_tendsto_example48_pengLLN`).
4. **Well-posedness counterexample for Theorem 4.6 over `C_b(ℝ)`**: Under Definition 4.1 alone,
   there exist a sublinear expectation space `(ℝ, ℋ, 𝔼)`, an i.i.d. sequence `X` satisfying
   conditions `(i)`–`(iii)` of Theorem 4.6 with `μ_lo = μ_hi = 0`, and `φ ∈ C_b(ℝ)` such that
   `φ(S_n / n) ∉ ℋ` for all `n ≥ 1`
   (`exists_sublinearSpace_not_mem_vars_comp_boundedContinuous`).
-/

public section

open Filter Finset Function MeasureTheory Preorder ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2106_00902

private lemma integrable_of_nonneg_le {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {f : α → ℝ} (hf : Measurable f) {C : ℝ}
    (h0 : ∀ x, 0 ≤ f x) (hC : ∀ x, f x ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [h0 x, hC x], hC x⟩)

private lemma bddAbove_image_integral_of_nonneg_le {α : Type*} [MeasurableSpace α]
    {P_set : Set (Measure α)} (hprob : ∀ P ∈ P_set, IsProbabilityMeasure P)
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (h0 : ∀ x, 0 ≤ f x) (hC : ∀ x, f x ≤ C) :
    BddAbove ((fun P : Measure α ↦ ∫ x, f x ∂P) '' P_set) := by
  refine ⟨C, ?_⟩; rintro _ ⟨P, hP, rfl⟩; have := hprob P hP
  calc ∫ x, f x ∂P
    _ ≤ ∫ _ : α, C ∂P := integral_mono (integrable_of_nonneg_le P hf h0 hC) (integrable_const C) hC
    _ = C := by simp [probReal_univ]

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ j ∈ s, μ j) A = ∑ j ∈ s, μ j A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, add_apply, ih]

private lemma isProbabilityMeasure_dirac_add_sum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {w : ι → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k)
    (hsum : w₀ + ∑ k ∈ s, w k = 1) (a₀ : α) (a : ι → α) :
    IsProbabilityMeasure
      (ENNReal.ofReal w₀ • Measure.dirac a₀ +
        ∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac (a k)) := by
  refine ⟨?_⟩
  rw [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, finset_sum_measure_apply]
  simp_rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hw, ← ENNReal.ofReal_add hw₀ (Finset.sum_nonneg hw),
    hsum, ENNReal.ofReal_one]

private lemma integral_dirac_add_sum {α ι : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (s : Finset ι) {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {w : ι → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k)
    (a₀ : α) (a : ι → α) (f : α → ℝ) :
    ∫ x, f x ∂(ENNReal.ofReal w₀ • Measure.dirac a₀ +
      ∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac (a k)) =
      w₀ * f a₀ + ∑ k ∈ s, w k * f (a k) := by
  have hint : ∀ k ∈ s, Integrable f (ENNReal.ofReal (w k) • Measure.dirac (a k)) :=
    fun _ _ ↦ (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
      (integrable_finsetSum_measure.mpr hint),
    integral_finsetSum_measure hint, integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal hw₀]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw k hk)]

private lemma integral_two_dirac_ofReal {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (a₁ a₂ : α) (f : α → ℝ) :
    ∫ x, f x ∂(ENNReal.ofReal w₁ • Measure.dirac a₁ + ENNReal.ofReal w₂ • Measure.dirac a₂) =
      w₁ * f a₁ + w₂ * f a₂ := by
  rw [integral_add_measure
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂]

private lemma psiCutoff_nonneg (n : ℕ) (z : ℝ) : 0 ≤ psiCutoff n z := by
  rw [psiCutoff_apply]; exact le_max_left 0 _

private lemma psiCutoff_le_nat (n : ℕ) (z : ℝ) : psiCutoff n z ≤ (n : ℝ) := by
  rw [psiCutoff_apply]; exact max_le (Nat.cast_nonneg n) (min_le_left _ _)

private lemma psiCutoff_eq_zero_of_abs_lt {n : ℕ} (hn : 1 ≤ n) {z : ℝ}
    (hz : |z| < (n : ℝ) - 1) : psiCutoff n z = 0 := by
  have hup := (indicator_le_psiCutoff_le_indicator hn z).2
  have hnot : z ∉ {w : ℝ | (n : ℝ) - 1 ≤ |w|} := by simp only [Set.mem_ofPred_eq, not_le]; exact hz
  rw [Set.indicator_of_notMem hnot, mul_zero] at hup; linarith [psiCutoff_nonneg n z]

/-! ### 1. Example 4.7 (Repaired) -/

/-- The identity random variable `X(j) = (j : ℝ)` on `Ω = ℕ` in Example 4.7. -/
@[expose] def example47RV (j : ℕ) : ℝ := (j : ℝ)

theorem example47RV_def : example47RV = fun j : ℕ ↦ (j : ℝ) := rfl

@[simp, grind =] theorem example47RV_apply (j : ℕ) : example47RV j = (j : ℝ) := rfl

/-- Probability measure `P_m` on `ℕ` in the repaired Example 4.7: `δ_1` at `m = 0`, and for
`m = r + 1` (`M = r + 2 ≥ 2`), mass `1 / (2 * M * 2 ^ k)` at `2 ^ k` for `k ∈ {1, ..., M}` and
the remaining mass at `1`. -/
@[expose] noncomputable def example47Measure (m : ℕ) : Measure ℕ :=
  match m with
  | 0 => Measure.dirac 1
  | r + 1 =>
      let M : ℕ := r + 2
      ENNReal.ofReal (1 - ∑ k ∈ Finset.Icc 1 M, 1 / (2 * (M : ℝ) * (2 : ℝ) ^ k)) •
        Measure.dirac 1 +
        ∑ k ∈ Finset.Icc 1 M,
          ENNReal.ofReal (1 / (2 * (M : ℝ) * (2 : ℝ) ^ k)) • Measure.dirac (2 ^ k)

@[simp, grind =] theorem example47Measure_zero : example47Measure 0 = Measure.dirac 1 := rfl

@[simp, grind =] theorem example47Measure_succ (r : ℕ) :
    example47Measure (r + 1) =
      ENNReal.ofReal (1 - ∑ k ∈ Finset.Icc 1 (r + 2), 1 / (2 * ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ k)) •
        Measure.dirac 1 +
        ∑ k ∈ Finset.Icc 1 (r + 2),
          ENNReal.ofReal (1 / (2 * ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ k)) • Measure.dirac (2 ^ k) :=
  rfl

private lemma sum_two_pow_range_le (b : ℕ) : ∑ j ∈ Finset.range b, (2 : ℝ) ^ j ≤ (2 : ℝ) ^ b := by
  induction b with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith

private lemma sum_inv_two_pow_Icc_le {a M : ℕ} (ha : 1 ≤ a) (haM : a ≤ M) :
    ∑ k ∈ Finset.Icc a M, 1 / (2 : ℝ) ^ k ≤ 2 / (2 : ℝ) ^ a := by
  have hmul : ((2 : ℝ) ^ M) * ∑ k ∈ Finset.Icc a M, 1 / (2 : ℝ) ^ k ≤
      ((2 : ℝ) ^ M) * (2 / (2 : ℝ) ^ a) := by
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.Icc a M, ((2 : ℝ) ^ M) * (1 / (2 : ℝ) ^ k) = (2 : ℝ) ^ (M - k) := by
      intro k hk; rw [Finset.mem_Icc] at hk
      have hsplit : (2 : ℝ) ^ M = (2 : ℝ) ^ (M - k) * (2 : ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk.2]
      have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
      rw [hsplit]; field_simp
    rw [Finset.sum_congr rfl hterm]
    have hbij : ∑ k ∈ Finset.Icc a M, (2 : ℝ) ^ (M - k) =
        ∑ j ∈ Finset.range (M - a + 1), (2 : ℝ) ^ j := by
      refine Finset.sum_bij (fun k _ ↦ M - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨M - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    have hsplitM : (2 : ℝ) ^ M = (2 : ℝ) ^ (M - a) * (2 : ℝ) ^ a := by
      rw [← pow_add, Nat.sub_add_cancel haM]
    have hne_a : (2 : ℝ) ^ a ≠ 0 := by positivity
    calc ∑ j ∈ Finset.range (M - a + 1), (2 : ℝ) ^ j
      _ ≤ (2 : ℝ) ^ (M - a + 1) := sum_two_pow_range_le (M - a + 1)
      _ = ((2 : ℝ) ^ M) * (2 / (2 : ℝ) ^ a) := by rw [hsplitM, pow_succ]; field_simp
  exact le_of_mul_le_mul_left hmul (by positivity)

private lemma example47_atom_nonneg (M k : ℕ) : 0 ≤ 1 / (2 * (M : ℝ) * (2 : ℝ) ^ k) := by positivity

private lemma example47_base_nonneg (r : ℕ) :
    0 ≤ 1 - ∑ k ∈ Finset.Icc 1 (r + 2), 1 / (2 * ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ k) := by
  have hfactor : ∑ k ∈ Finset.Icc 1 (r + 2), 1 / (2 * ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ k) =
      (1 / (2 * ((r + 2 : ℕ) : ℝ))) * ∑ k ∈ Finset.Icc 1 (r + 2), 1 / (2 : ℝ) ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hgeom : ∑ k ∈ Finset.Icc 1 (r + 2), 1 / (2 : ℝ) ^ k ≤ 1 := by
    have h := sum_inv_two_pow_Icc_le (by omega : 1 ≤ 1) (by omega : 1 ≤ r + 2)
    linarith [show (2 : ℝ) / (2 : ℝ) ^ 1 = 1 by norm_num]
  have hM1 : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + 2 by omega)
  have hpref : 1 / (2 * ((r + 2 : ℕ) : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hprod : (1 / (2 * ((r + 2 : ℕ) : ℝ))) * ∑ k ∈ Finset.Icc 1 (r + 2), 1 / (2 : ℝ) ^ k ≤ 1 := by
    simpa only [one_mul] using
      mul_le_mul hpref hgeom (Finset.sum_nonneg fun k _ ↦ by positivity) zero_le_one
  rw [hfactor]; linarith

/-- Every `example47Measure m` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_example47Measure (m : ℕ) :
    IsProbabilityMeasure (example47Measure m) := by
  cases m with
  | zero => rw [example47Measure_zero]; infer_instance
  | succ r =>
    rw [example47Measure_succ]
    exact isProbabilityMeasure_dirac_add_sum (Finset.Icc 1 (r + 2))
      (example47_base_nonneg r) (fun k _ ↦ example47_atom_nonneg (r + 2) k)
      (sub_add_cancel _ _) 1 (fun k ↦ 2 ^ k)

/-- The repaired credal set `𝓟 = {example47Measure m : m ∈ ℕ}` in Example 4.7. -/
@[expose] noncomputable def example47CredalSet : Set (Measure ℕ) := Set.range example47Measure

theorem example47CredalSet_def : example47CredalSet = Set.range example47Measure := rfl

@[simp, grind =] theorem mem_example47CredalSet_iff {P : Measure ℕ} :
    P ∈ example47CredalSet ↔ ∃ m : ℕ, example47Measure m = P := Iff.rfl

theorem nonempty_example47CredalSet : example47CredalSet.Nonempty := ⟨example47Measure 0, 0, rfl⟩

theorem isProbabilityMeasure_of_mem_example47CredalSet {P : Measure ℕ}
    (hP : P ∈ example47CredalSet) : IsProbabilityMeasure P := by
  obtain ⟨m, rfl⟩ := hP; exact isProbabilityMeasure_example47Measure m

theorem integral_example47Measure_zero (f : ℕ → ℝ) : ∫ j, f j ∂(example47Measure 0) = f 1 := by
  rw [example47Measure_zero, integral_dirac]

theorem integral_example47Measure_succ (r : ℕ) (f : ℕ → ℝ) :
    ∫ j, f j ∂(example47Measure (r + 1)) =
      (1 - ∑ k ∈ Finset.Icc 1 (r + 2), 1 / (2 * ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ k)) * f 1 +
        ∑ k ∈ Finset.Icc 1 (r + 2), (1 / (2 * ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ k)) * f (2 ^ k) := by
  rw [example47Measure_succ]
  exact integral_dirac_add_sum (Finset.Icc 1 (r + 2))
    (example47_base_nonneg r) (fun k _ ↦ example47_atom_nonneg (r + 2) k) 1 (fun k ↦ 2 ^ k) f

private lemma integral_example47Measure_psiCutoff_le {n K : ℕ} (hK : 1 ≤ K)
    (hn : 2 ^ K + 2 ≤ n) (m : ℕ) :
    ∫ j, psiCutoff n (example47RV j) ∂(example47Measure m) ≤ 2 / (K : ℝ) := by
  have h2K : 2 ≤ 2 ^ K := by simpa only [pow_one] using Nat.pow_le_pow_right (by norm_num) hK
  have hn3 : 3 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have h1_lt : |example47RV 1| < (n : ℝ) - 1 := by
    simp only [example47RV_apply, Nat.cast_one, abs_one]
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hex : ∃ j : ℕ, 1 ≤ j ∧ n - 1 ≤ 2 ^ j := ⟨n, hn1, le_trans (by omega) Nat.lt_two_pow_self.le⟩
  classical
  let J : ℕ := Nat.find hex
  have hJ_spec : 1 ≤ J ∧ n - 1 ≤ 2 ^ J := Nat.find_spec hex
  have hKJ : K < J := by
    by_contra hle; push Not at hle
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hle; omega
  have hlt_J : ∀ k : ℕ, 1 ≤ k → k < J → |example47RV (2 ^ k)| < (n : ℝ) - 1 := by
    intro k hk1 hkJ
    have hlt2 : 2 ^ k < n - 1 := by
      by_contra hge; push Not at hge; exact Nat.find_min hex hkJ ⟨hk1, hge⟩
    have hlt : ((2 ^ k : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hlt2
    rw [Nat.cast_sub hn1, Nat.cast_one] at hlt
    simpa only [example47RV_apply, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hlt
  cases m with
  | zero => rw [integral_example47Measure_zero, psiCutoff_eq_zero_of_abs_lt hn1 h1_lt]; positivity
  | succ r =>
    rw [integral_example47Measure_succ, psiCutoff_eq_zero_of_abs_lt hn1 h1_lt, mul_zero, zero_add]
    set M : ℕ := r + 2
    by_cases hM_lt : M < J
    · rw [Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [psiCutoff_eq_zero_of_abs_lt hn1 (hlt_J k hk.1 (by omega)), mul_zero]]; positivity
    · push Not at hM_lt
      have hterm_le : ∀ k ∈ Finset.Icc 1 M,
          (1 / (2 * (M : ℝ) * (2 : ℝ) ^ k)) * psiCutoff n (example47RV (2 ^ k)) ≤
            if J ≤ k then (1 / (2 * (M : ℝ) * (2 : ℝ) ^ k)) * (n : ℝ) else 0 := by
        intro k hk; rw [Finset.mem_Icc] at hk
        split_ifs with hle_k
        · exact mul_le_mul_of_nonneg_left (psiCutoff_le_nat n _) (example47_atom_nonneg M k)
        · push Not at hle_k
          rw [psiCutoff_eq_zero_of_abs_lt hn1 (hlt_J k hk.1 hle_k), mul_zero]
      have hsum_split :
          ∑ k ∈ Finset.Icc 1 M,
            (if J ≤ k then (1 / (2 * (M : ℝ) * (2 : ℝ) ^ k)) * (n : ℝ) else 0) =
          ∑ k ∈ Finset.Icc J M, (1 / (2 * (M : ℝ) * (2 : ℝ) ^ k)) * (n : ℝ) := by
        rw [← Finset.sum_filter]; congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      have hgeom := sum_inv_two_pow_Icc_le hJ_spec.1 hM_lt
      have hn_le_2powJ : (n : ℝ) ≤ 2 * (2 : ℝ) ^ J := by
        exact_mod_cast (show n ≤ 2 * 2 ^ J by omega)
      have hM_ge_K : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show K ≤ M by omega)
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      calc ∑ k ∈ Finset.Icc 1 M,
            (1 / (2 * (M : ℝ) * (2 : ℝ) ^ k)) * psiCutoff n (example47RV (2 ^ k))
        _ ≤ ∑ k ∈ Finset.Icc J M, (1 / (2 * (M : ℝ) * (2 : ℝ) ^ k)) * (n : ℝ) :=
            (Finset.sum_le_sum hterm_le).trans_eq hsum_split
        _ = ((n : ℝ) / (2 * (M : ℝ))) * ∑ k ∈ Finset.Icc J M, 1 / (2 : ℝ) ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ ((2 * (2 : ℝ) ^ J) / (2 * (M : ℝ))) * (2 / (2 : ℝ) ^ J) := by gcongr
        _ = 2 / (M : ℝ) := by
            have h2J_ne : (2 : ℝ) ^ J ≠ 0 := by positivity
            have hM_ne : (M : ℝ) ≠ 0 := by positivity
            field_simp
        _ ≤ 2 / (K : ℝ) := by gcongr

/-- **Example 4.7 (condition `(i)` of Theorem 4.6)**:
`lim_{n → ∞} 𝔼^𝓟[ψ_n(X)] = 0` for the repaired Example 4.7 credal set. -/
theorem tendsto_example47_upperExpectation_psiCutoff :
    Tendsto (fun n : ℕ ↦
      ProbabilityTheory.upperExpectation example47CredalSet (psiCutoff n ∘ example47RV))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 / ε)
  let K : ℕ := max 1 K₀; have hK1 : 1 ≤ K := le_max_left 1 K₀
  have hK_bound : 2 / (K : ℝ) < ε := by
    have h1 : 2 / ε < (K : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast le_max_right 1 K₀)
    rw [div_lt_iff₀ (by positivity)] at h1 ⊢; linarith
  refine ⟨2 ^ K + 2, fun n hn ↦ ?_⟩; rw [Real.dist_eq, sub_zero]
  have hnonneg : 0 ≤ ProbabilityTheory.upperExpectation example47CredalSet
      (psiCutoff n ∘ example47RV) :=
    upperExpectation_nonneg nonempty_example47CredalSet (fun j ↦ psiCutoff_nonneg n _)
      (bddAbove_image_integral_of_nonneg_le
        (fun _ hP ↦ isProbabilityMeasure_of_mem_example47CredalSet hP)
        (measurable_of_countable (psiCutoff n ∘ example47RV))
        (fun _ ↦ psiCutoff_nonneg n _) (fun _ ↦ psiCutoff_le_nat n _))
  have hle : ProbabilityTheory.upperExpectation example47CredalSet
      (psiCutoff n ∘ example47RV) ≤ 2 / (K : ℝ) := by
    rw [upperExpectation_apply]; refine csSup_le (nonempty_example47CredalSet.image _) ?_
    rintro _ ⟨P, ⟨m, rfl⟩, rfl⟩; exact integral_example47Measure_psiCutoff_le hK1 hn m
  rw [abs_of_nonneg hnonneg]; linarith

/-- **Example 4.7 (failure of Peng's uniform integrability condition `(1.1)`)**:
`lim_{λ → ∞} 𝔼^𝓟[(|X| - λ)^+] = 1/2`. -/
theorem tendsto_example47_upperExpectation_tailExcess :
    Tendsto (fun lam : ℝ ↦ ProbabilityTheory.upperExpectation example47CredalSet
      (fun j ↦ max (|example47RV j| - lam) 0)) atTop (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_atTop]; intro ε hε; refine ⟨1, fun lam hlam ↦ ?_⟩; rw [Real.dist_eq]
  have h1_zero : max (|example47RV 1| - lam) 0 = 0 := by
    simp only [example47RV_apply, Nat.cast_one, abs_one, max_eq_right_iff]; linarith
  have hbdd_mem : ∀ P ∈ example47CredalSet, ∫ j, max (|example47RV j| - lam) 0 ∂P ≤ 1 / 2 := by
    rintro _ ⟨m, rfl⟩; cases m with
    | zero => rw [integral_example47Measure_zero, h1_zero]; norm_num
    | succ r =>
      rw [integral_example47Measure_succ, h1_zero, mul_zero, zero_add]
      set M : ℕ := r + 2; have hM_ne : (M : ℝ) ≠ 0 := by positivity
      calc ∑ k ∈ Finset.Icc 1 M,
            (1 / (2 * (M : ℝ) * (2 : ℝ) ^ k)) * max (|example47RV (2 ^ k)| - lam) 0
        _ ≤ ∑ k ∈ Finset.Icc 1 M, (1 / (2 * (M : ℝ) * (2 : ℝ) ^ k)) * (2 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_
              (example47_atom_nonneg M k)
            simp only [example47RV_apply, Nat.cast_pow, Nat.cast_ofNat,
              abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _), max_le_iff]
            exact ⟨by linarith, pow_nonneg (by norm_num) _⟩
        _ = ∑ _k ∈ Finset.Icc 1 M, 1 / (2 * (M : ℝ)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp
        _ = 1 / 2 := by
            rw [Finset.sum_const, Nat.card_Icc, show M + 1 - 1 = M by omega, nsmul_eq_mul]
            field_simp
  have hbdd : BddAbove ((fun P : Measure ℕ ↦
      ∫ j, max (|example47RV j| - lam) 0 ∂P) '' example47CredalSet) :=
    ⟨1 / 2, by rintro _ ⟨P, hP, rfl⟩; exact hbdd_mem P hP⟩
  have hub : ProbabilityTheory.upperExpectation example47CredalSet
      (fun j ↦ max (|example47RV j| - lam) 0) ≤ 1 / 2 := by
    rw [upperExpectation_apply]; refine csSup_le (nonempty_example47CredalSet.image _) ?_
    rintro _ ⟨P, hP, rfl⟩; exact hbdd_mem P hP
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt lam
  let K : ℕ := max 1 K₁; have hK1 : 1 ≤ K := le_max_left 1 K₁
  have hlam_lt_2K : lam < (2 : ℝ) ^ K := by
    have hK_real : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
    have h1 : lam < (K : ℝ) := lt_of_lt_of_le hK₁ (by exact_mod_cast le_max_right 1 K₁); linarith
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (2 * ((K : ℝ) - 1) / ε) (2 * lam / ε))
  let M : ℕ := max (K + 1) M₀; have hKM : K + 1 ≤ M := le_max_left (K + 1) M₀
  let r : ℕ := M - 2; have hr_eq : r + 2 = M := by omega
  have hlow_mem := le_upperExpectation_of_mem hbdd
    (show example47Measure (r + 1) ∈ example47CredalSet from ⟨r + 1, rfl⟩)
  have hsum_eq_ge :
      ∑ k ∈ Finset.Icc K M, (1 / (2 * (M : ℝ) * (2 : ℝ) ^ k)) * ((2 : ℝ) ^ k - lam) ≤
        ∑ k ∈ Finset.Icc K M,
          (1 / (2 * (M : ℝ) * (2 : ℝ) ^ k)) * max (|example47RV (2 ^ k)| - lam) 0 := by
    refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (example47_atom_nonneg M k)
    rw [Finset.mem_Icc] at hk
    have h2k_ge : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk.1
    simp only [example47RV_apply, Nat.cast_pow, Nat.cast_ofNat,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
    rw [max_eq_left (by linarith)]
  have hsum_ge :
      ∑ k ∈ Finset.Icc K M,
        (1 / (2 * (M : ℝ) * (2 : ℝ) ^ k)) * max (|example47RV (2 ^ k)| - lam) 0 ≤
      ∫ j, max (|example47RV j| - lam) 0 ∂(example47Measure (r + 1)) := by
    rw [integral_example47Measure_succ, hr_eq, h1_zero, mul_zero, zero_add]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hK1 le_rfl) fun k _ _ ↦
      mul_nonneg (example47_atom_nonneg M k) (le_max_right _ 0)
  have hgeom_le1 : ∑ k ∈ Finset.Icc K M, 1 / (2 : ℝ) ^ k ≤ 1 := by
    have hgeomK := sum_inv_two_pow_Icc_le hK1 (by omega : K ≤ M)
    have h2K : (2 : ℝ) ≤ (2 : ℝ) ^ K := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num) hK1
    have hdiv : 2 / (2 : ℝ) ^ K ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  have hsplit_sum :
      ∑ k ∈ Finset.Icc K M, (1 / (2 * (M : ℝ) * (2 : ℝ) ^ k)) * ((2 : ℝ) ^ k - lam) =
      ((M - K + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) -
        (lam / (2 * (M : ℝ))) * ∑ k ∈ Finset.Icc K M, 1 / (2 : ℝ) ^ k := by
    have hterm : ∀ k ∈ Finset.Icc K M,
        (1 / (2 * (M : ℝ) * (2 : ℝ) ^ k)) * ((2 : ℝ) ^ k - lam) =
          1 / (2 * (M : ℝ)) - (lam / (2 * (M : ℝ))) * (1 / (2 : ℝ) ^ k) := by
      intro k _; have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
      show (Finset.Icc K M).card = M - K + 1 by rw [Nat.card_Icc]; omega,
      nsmul_eq_mul, ← Finset.mul_sum]; ring
  have hcard_cast : ((M - K + 1 : ℕ) : ℝ) = (M : ℝ) - (K : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
  have hM_gt : max (2 * ((K : ℝ) - 1) / ε) (2 * lam / ε) < (M : ℝ) :=
    lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_right (K + 1) M₀)
  have hlower_eps : 1 / 2 - ε <
      ∑ k ∈ Finset.Icc K M, (1 / (2 * (M : ℝ) * (2 : ℝ) ^ k)) * ((2 : ℝ) ^ k - lam) := by
    rw [hsplit_sum, hcard_cast]
    have h1 : (lam / (2 * (M : ℝ))) * ∑ k ∈ Finset.Icc K M, 1 / (2 : ℝ) ^ k ≤
        lam / (2 * (M : ℝ)) := by
      nlinarith [div_nonneg (by linarith : 0 ≤ lam) (by positivity : 0 ≤ 2 * (M : ℝ))]
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hM_eps : ε / 2 * (2 * (M : ℝ)) = (M : ℝ) * ε := by ring
    have hK_half : ((K : ℝ) - 1) / (2 * (M : ℝ)) < ε / 2 := by
      have hdiv : 2 * ((K : ℝ) - 1) / ε < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
      rw [div_lt_iff₀ hε] at hdiv; rw [div_lt_iff₀ (by positivity), hM_eps]; linarith
    have hlam_half : lam / (2 * (M : ℝ)) < ε / 2 := by
      have hdiv : 2 * lam / ε < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_gt
      rw [div_lt_iff₀ hε] at hdiv; rw [div_lt_iff₀ (by positivity), hM_eps]; linarith
    have hfrac : ((M : ℝ) - (K : ℝ) + 1) / (2 * (M : ℝ)) =
        1 / 2 - ((K : ℝ) - 1) / (2 * (M : ℝ)) := by field_simp; ring
    linarith
  rw [abs_lt]; constructor <;> linarith

/-- **Example 4.7**: Peng's uniform integrability condition fails (`≠ 0`). -/
theorem not_tendsto_example47_upperExpectation_tailExcess_zero :
    ¬ Tendsto (fun lam : ℝ ↦ ProbabilityTheory.upperExpectation example47CredalSet
      (fun j ↦ max (|example47RV j| - lam) 0)) atTop (𝓝 0) := by
  intro h; have huniq := tendsto_nhds_unique h tendsto_example47_upperExpectation_tailExcess
  norm_num at huniq

/-! ### 2. Example 4.7 Original (Literal exponents in `main.tex` lines 365–371) -/

/-- Probability measure `P_m` on `ℕ` with the literal exponents from `main.tex` lines 365–371. -/
@[expose] noncomputable def example47OrigMeasure (m : ℕ) : Measure ℕ :=
  match m with
  | 0 => Measure.dirac 1
  | k + 1 =>
      let M : ℕ := k + 2
      ENNReal.ofReal (1 - 1 / (M : ℝ) ^ 2) • Measure.dirac 1 +
        ∑ j ∈ Finset.Icc 1 M, ENNReal.ofReal (1 / (M : ℝ) ^ 3) • Measure.dirac (j * M)

@[simp, grind =] theorem example47OrigMeasure_zero :
    example47OrigMeasure 0 = Measure.dirac 1 := rfl

@[simp, grind =] theorem example47OrigMeasure_succ (k : ℕ) :
    example47OrigMeasure (k + 1) =
      ENNReal.ofReal (1 - 1 / ((k + 2 : ℕ) : ℝ) ^ 2) • Measure.dirac 1 +
        ∑ j ∈ Finset.Icc 1 (k + 2),
          ENNReal.ofReal (1 / ((k + 2 : ℕ) : ℝ) ^ 3) • Measure.dirac (j * (k + 2)) := rfl

private lemma example47Orig_atom_nonneg (M : ℕ) : 0 ≤ 1 / (M : ℝ) ^ 3 := by positivity

private lemma example47Orig_base_nonneg (k : ℕ) : 0 ≤ 1 - 1 / ((k + 2 : ℕ) : ℝ) ^ 2 := by
  have hM : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 2 by omega)
  have hdiv : 1 / ((k + 2 : ℕ) : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ hM
  linarith

/-- Every `example47OrigMeasure m` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_example47OrigMeasure (m : ℕ) :
    IsProbabilityMeasure (example47OrigMeasure m) := by
  cases m with
  | zero => rw [example47OrigMeasure_zero]; infer_instance
  | succ k =>
    rw [example47OrigMeasure_succ]
    refine isProbabilityMeasure_dirac_add_sum (Finset.Icc 1 (k + 2))
      (example47Orig_base_nonneg k) (fun _ _ ↦ example47Orig_atom_nonneg (k + 2))
      ?_ 1 (fun j ↦ j * (k + 2))
    rw [Finset.sum_const, Nat.card_Icc, show k + 2 + 1 - 1 = k + 2 by omega, nsmul_eq_mul]
    have hM_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp; ring

/-- The credal set `𝓟_orig = {example47OrigMeasure m : m ∈ ℕ}` from `main.tex` lines 365–371. -/
@[expose] noncomputable def example47OrigCredalSet : Set (Measure ℕ) :=
  Set.range example47OrigMeasure

theorem example47OrigCredalSet_def :
    example47OrigCredalSet = Set.range example47OrigMeasure := rfl

@[simp, grind =] theorem mem_example47OrigCredalSet_iff {P : Measure ℕ} :
    P ∈ example47OrigCredalSet ↔ ∃ m : ℕ, example47OrigMeasure m = P := Iff.rfl

theorem nonempty_example47OrigCredalSet : example47OrigCredalSet.Nonempty :=
  ⟨example47OrigMeasure 0, 0, rfl⟩

theorem isProbabilityMeasure_of_mem_example47OrigCredalSet {P : Measure ℕ}
    (hP : P ∈ example47OrigCredalSet) : IsProbabilityMeasure P := by
  obtain ⟨m, rfl⟩ := hP; exact isProbabilityMeasure_example47OrigMeasure m

theorem integral_example47OrigMeasure_zero (f : ℕ → ℝ) :
    ∫ j, f j ∂(example47OrigMeasure 0) = f 1 := by rw [example47OrigMeasure_zero, integral_dirac]

theorem integral_example47OrigMeasure_succ (k : ℕ) (f : ℕ → ℝ) :
    ∫ j, f j ∂(example47OrigMeasure (k + 1)) =
      (1 - 1 / ((k + 2 : ℕ) : ℝ) ^ 2) * f 1 +
        ∑ j ∈ Finset.Icc 1 (k + 2), (1 / ((k + 2 : ℕ) : ℝ) ^ 3) * f (j * (k + 2)) := by
  rw [example47OrigMeasure_succ]
  exact integral_dirac_add_sum (Finset.Icc 1 (k + 2))
    (example47Orig_base_nonneg k) (fun _ _ ↦ example47Orig_atom_nonneg (k + 2))
    1 (fun j ↦ j * (k + 2)) f

/-- **Counterexample to literal exponents in Example 4.7 (`main.tex` lines 365–371)**:
for every `m ≥ 2`, `1/16 ≤ 𝔼^{𝓟_orig}[ψ_{m^2}(X)]` (witnessed by `example47OrigMeasure (2 * m - 1)`,
corresponding to `P_{2m}` in the 1-indexed paper). -/
theorem example47Orig_upperExpectation_psiCutoff_sq_ge {m : ℕ} (hm : 2 ≤ m) :
    (1 / 16 : ℝ) ≤ ProbabilityTheory.upperExpectation example47OrigCredalSet
      (psiCutoff (m ^ 2) ∘ example47RV) := by
  have hbdd := bddAbove_image_integral_of_nonneg_le
    (P_set := example47OrigCredalSet)
    (fun _ hP ↦ isProbabilityMeasure_of_mem_example47OrigCredalSet hP)
    (measurable_of_countable (psiCutoff (m ^ 2) ∘ example47RV))
    (fun _ ↦ psiCutoff_nonneg (m ^ 2) _) (fun _ ↦ psiCutoff_le_nat (m ^ 2) _)
  let k : ℕ := 2 * m - 2; have hk_eq : k + 2 = 2 * m := by omega
  have hle_sup := le_upperExpectation_of_mem hbdd
    (show example47OrigMeasure (k + 1) ∈ example47OrigCredalSet from ⟨k + 1, rfl⟩)
  have hbase_nonneg : 0 ≤ (1 - 1 / ((k + 2 : ℕ) : ℝ) ^ 2) * psiCutoff (m ^ 2) (example47RV 1) :=
    mul_nonneg (example47Orig_base_nonneg k) (psiCutoff_nonneg _ _)
  have hsum_sub :
      ∑ j ∈ Finset.Icc m (2 * m),
        (1 / ((k + 2 : ℕ) : ℝ) ^ 3) * psiCutoff (m ^ 2) (example47RV (j * (k + 2))) ≤
      ∑ j ∈ Finset.Icc 1 (k + 2),
        (1 / ((k + 2 : ℕ) : ℝ) ^ 3) * psiCutoff (m ^ 2) (example47RV (j * (k + 2))) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) (by omega))
      fun _ _ _ ↦ mul_nonneg (example47Orig_atom_nonneg _) (psiCutoff_nonneg _ _)
  have hsum_ge :
      ∑ j ∈ Finset.Icc m (2 * m), (1 / ((2 * m : ℕ) : ℝ) ^ 3) * ((m ^ 2 : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.Icc m (2 * m),
        (1 / ((k + 2 : ℕ) : ℝ) ^ 3) * psiCutoff (m ^ 2) (example47RV (j * (k + 2))) := by
    rw [hk_eq]; refine Finset.sum_le_sum fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
    refine mul_le_mul_of_nonneg_left ?_ (example47Orig_atom_nonneg (2 * m))
    have hlow := (indicator_le_psiCutoff_le_indicator (by nlinarith : 1 ≤ m ^ 2)
      (example47RV (j * (2 * m)))).1
    have hmem_z : example47RV (j * (2 * m)) ∈ {z : ℝ | ((m ^ 2 : ℕ) : ℝ) ≤ |z|} := by
      simp only [Set.mem_ofPred_eq, example47RV_apply,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      exact_mod_cast (show m ^ 2 ≤ j * (2 * m) by nlinarith)
    rw [Set.indicator_of_mem hmem_z, Pi.one_apply, mul_one] at hlow; exact hlow
  rw [Finset.sum_const, Nat.card_Icc, show 2 * m + 1 - m = m + 1 by omega, nsmul_eq_mul] at hsum_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hcast : ((m + 1 : ℕ) : ℝ) * ((1 / ((2 * m : ℕ) : ℝ) ^ 3) * ((m ^ 2 : ℕ) : ℝ)) =
      ((m : ℝ) + 1) / (8 * (m : ℝ)) := by push_cast; field_simp; ring
  have hlower : (1 / 16 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) *
      ((1 / ((2 * m : ℕ) : ℝ) ^ 3) * ((m ^ 2 : ℕ) : ℝ)) := by
    rw [hcast, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hint_eq := integral_example47OrigMeasure_succ k (psiCutoff (m ^ 2) ∘ example47RV)
  rw [hint_eq] at hle_sup; dsimp only [Function.comp_apply] at hle_sup; linarith

/-- **Counterexample to literal exponents in Example 4.7 (`main.tex` lines 365–371)**:
`lim_{n → ∞} 𝔼^{𝓟_orig}[ψ_n(X)] = 0` is false. -/
theorem not_tendsto_example47Orig_psiCutoff :
    ¬ Tendsto (fun n : ℕ ↦
      ProbabilityTheory.upperExpectation example47OrigCredalSet (psiCutoff n ∘ example47RV))
      atTop (𝓝 0) := by
  intro h
  have hsq_tendsto : Tendsto (fun m : ℕ ↦ m ^ 2) atTop atTop := by
    rw [tendsto_atTop_atTop]; refine fun b ↦ ⟨max 1 b, fun m hm ↦ ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_left 1 b) hm
    have hmb : b ≤ m := le_trans (le_max_right 1 b) hm; nlinarith
  have hle : (1 / 16 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (h.comp hsq_tendsto)
      (eventually_atTop.mpr ⟨2, fun m hm ↦ example47Orig_upperExpectation_psiCutoff_sq_ge hm⟩)
  linarith

/-! ### 3. Example 4.8 (`main.tex` lines 376–388) -/

/-- Marginal probability measure `P_m = (1 - 1/(m+1)) δ_0 + (1/(m+1)) δ_{m+1}` on `ℝ` in
Example 4.8 (`main.tex` line 377). -/
@[expose] noncomputable def example48Marginal (m : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - 1 / ((m + 1 : ℕ) : ℝ)) • Measure.dirac 0 +
    ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) • Measure.dirac ((m + 1 : ℕ) : ℝ)

theorem example48Marginal_def (m : ℕ) :
    example48Marginal m =
      ENNReal.ofReal (1 - 1 / ((m + 1 : ℕ) : ℝ)) • Measure.dirac 0 +
        ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) • Measure.dirac ((m + 1 : ℕ) : ℝ) := rfl

private lemma example48_weight_nonneg (m : ℕ) : 0 ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity

private lemma example48_one_sub_weight_nonneg (m : ℕ) : 0 ≤ 1 - 1 / ((m + 1 : ℕ) : ℝ) := by
  have hM : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
  have hdiv : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hM
  linarith

/-- Every `example48Marginal m` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_example48Marginal (m : ℕ) :
    IsProbabilityMeasure (example48Marginal m) := by
  refine ⟨?_⟩
  rw [example48Marginal_def, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (example48_one_sub_weight_nonneg m) (example48_weight_nonneg m)]
  have hsum : (1 - 1 / ((m + 1 : ℕ) : ℝ)) + 1 / ((m + 1 : ℕ) : ℝ) = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

/-- Marginal credal set `𝓟_0 = {example48Marginal m : m ∈ ℕ}` in Example 4.8. -/
@[expose] noncomputable def example48MarginalCredal : Set (Measure ℝ) :=
  Set.range example48Marginal

theorem example48MarginalCredal_def :
    example48MarginalCredal = Set.range example48Marginal := rfl

@[simp, grind =] theorem mem_example48MarginalCredal_iff {μ : Measure ℝ} :
    μ ∈ example48MarginalCredal ↔ ∃ m : ℕ, example48Marginal m = μ := Iff.rfl

theorem nonempty_example48MarginalCredal : example48MarginalCredal.Nonempty :=
  ⟨example48Marginal 0, 0, rfl⟩

theorem isProbabilityMeasure_of_mem_example48MarginalCredal {μ : Measure ℝ}
    (hμ : μ ∈ example48MarginalCredal) : IsProbabilityMeasure μ := by
  obtain ⟨m, rfl⟩ := hμ; exact isProbabilityMeasure_example48Marginal m

theorem integral_example48Marginal (m : ℕ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(example48Marginal m) =
      (1 - 1 / ((m + 1 : ℕ) : ℝ)) * g 0 +
        (1 / ((m + 1 : ℕ) : ℝ)) * g ((m + 1 : ℕ) : ℝ) :=
  integral_two_dirac_ofReal (example48_one_sub_weight_nonneg m)
    (example48_weight_nonneg m) 0 ((m + 1 : ℕ) : ℝ) g

private lemma integral_canonicalRV_zero_eq_one {P : Measure CanonicalSpace}
    (hP : P ∈ canonicalIIDLawSet example48MarginalCredal) : ∫ ω, canonicalRV 0 ω ∂P = 1 := by
  rw [mem_canonicalIIDLawSet_iff, mem_canonicalLawSet_iff] at hP
  obtain ⟨μ₀, hμ₀_prob, κ, hκ_markov, ⟨m, rfl⟩, _, rfl⟩ := hP
  have h1 :
      ((ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) (example48Marginal m) κ).map
        (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) 0)).map
        (fun x : Π _ : Finset.Iic 0, ℝ ↦ x ⟨0, Finset.mem_Iic.mpr le_rfl⟩) =
      (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) (example48Marginal m) κ).map
        (canonicalRV 0) := by
    rw [canonicalRV_def]
    exact Measure.map_map (measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 0))
      (Preorder.measurable_frestrictLe 0)
  have hmap0 :
      (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) (example48Marginal m) κ).map
        (canonicalRV 0) = example48Marginal m := by
    rw [← h1, map_frestrictLe_trajMeasure_eq (example48Marginal m) κ 0,
      ProbabilityTheory.Kernel.partialTraj_self, Measure.id_comp,
      Measure.map_map
        (measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 0))
        (MeasurableEquiv.measurable _)]
    exact Measure.map_id'
  have hid : ∫ ω, canonicalRV 0 ω
      ∂(ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) (example48Marginal m) κ) =
      ∫ ω, id (canonicalRV 0 ω)
      ∂(ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) (example48Marginal m) κ) := rfl
  rw [hid,
    ← integral_map (measurable_canonicalRV 0).aemeasurable measurable_id.aestronglyMeasurable,
    hmap0, integral_example48Marginal]
  simp only [id_eq, mul_zero, zero_add]
  have hM_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Example 4.8 (`main.tex` line 377)**: the upper first moment equals `1`: `𝔼^𝓟[X_0] = 1`. -/
theorem example48_upperExpectation_eq_one :
    ProbabilityTheory.upperExpectation
      (canonicalIIDLawSet example48MarginalCredal) (canonicalRV 0) = 1 := by
  have hne : (canonicalIIDLawSet example48MarginalCredal).Nonempty := by
    rw [canonicalIIDLawSet_def]
    exact nonempty_canonicalLawSet (fun _ ↦ nonempty_example48MarginalCredal)
      (fun _ _ hμ ↦ isProbabilityMeasure_of_mem_example48MarginalCredal hμ)
  rw [upperExpectation_apply]
  have himg : ((fun P : Measure CanonicalSpace ↦ ∫ ω, canonicalRV 0 ω ∂P) ''
      canonicalIIDLawSet example48MarginalCredal) = {1} := by
    ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨P, hP, hr⟩ ↦ hr ▸ integral_canonicalRV_zero_eq_one hP,
      fun hr ↦ let ⟨P, hP⟩ := hne; ⟨P, hP, hr ▸ integral_canonicalRV_zero_eq_one hP⟩⟩
  rw [himg, csSup_singleton]

/-- **Example 4.8 (`main.tex` line 377)**: the lower first moment equals `1`: `-𝔼^𝓟[-X_0] = 1`. -/
theorem example48_lowerExpectation_eq_one :
    -ProbabilityTheory.upperExpectation
      (canonicalIIDLawSet example48MarginalCredal) (fun ω ↦ -canonicalRV 0 ω) = 1 := by
  have hne : (canonicalIIDLawSet example48MarginalCredal).Nonempty := by
    rw [canonicalIIDLawSet_def]
    exact nonempty_canonicalLawSet (fun _ ↦ nonempty_example48MarginalCredal)
      (fun _ _ hμ ↦ isProbabilityMeasure_of_mem_example48MarginalCredal hμ)
  rw [upperExpectation_apply]
  have himg : ((fun P : Measure CanonicalSpace ↦ ∫ ω, -canonicalRV 0 ω ∂P) ''
      canonicalIIDLawSet example48MarginalCredal) = {-1} := by
    ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨P, hP, rfl⟩; rw [integral_neg, integral_canonicalRV_zero_eq_one hP]
    · rintro rfl; obtain ⟨P, hP⟩ := hne
      exact ⟨P, hP, by rw [integral_neg, integral_canonicalRV_zero_eq_one hP]⟩
  rw [himg, csSup_singleton, neg_neg]

/-- Separating test function `φ(x) = max 0 (min 1 (1 - x))` in Example 4.8 (`main.tex` line 380). -/
@[expose] def example48TestFun (x : ℝ) : ℝ := max 0 (min 1 (1 - x))

theorem example48TestFun_def : example48TestFun = fun x : ℝ ↦ max 0 (min 1 (1 - x)) := rfl

@[simp, grind =] theorem example48TestFun_apply (x : ℝ) :
    example48TestFun x = max 0 (min 1 (1 - x)) := rfl

theorem example48TestFun_nonneg (x : ℝ) : 0 ≤ example48TestFun x := le_max_left 0 _

theorem example48TestFun_le_one (x : ℝ) : example48TestFun x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem example48TestFun_zero : example48TestFun 0 = 1 := by simp [example48TestFun_apply]

theorem example48TestFun_one : example48TestFun 1 = 0 := by simp [example48TestFun_apply]

theorem antitone_example48TestFun : Antitone example48TestFun := by
  intro x y hxy; rw [example48TestFun_apply, example48TestFun_apply]
  exact max_le_max_left 0 (min_le_min_left 1 (by linarith))

/-- `example48TestFun` is bounded and `1`-Lipschitz (`φ ∈ C_{b,Lip}(ℝ)`). -/
theorem isBoundedLip_example48TestFun : IsBoundedLip example48TestFun := by
  rw [isBoundedLip_iff]
  refine ⟨⟨1, fun x ↦ abs_le.mpr ⟨by linarith [example48TestFun_nonneg x],
    example48TestFun_le_one x⟩⟩, ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩⟩
  have hsub : LipschitzWith 1 (fun z : ℝ ↦ 1 - z) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
        show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg]
  have hcomp := (LipschitzWith.id.const_max (0 : ℝ)).comp
    ((LipschitzWith.id.const_min (1 : ℝ)).comp hsub)
  simpa [example48TestFun_apply] using hcomp.dist_le_mul x y

/-- **One-step invariance (`main.tex` line 380)**: for every `n ≥ 1` and `x : ℝ`,
`sup_{μ ∈ 𝓟_0} ∫ y, φ((x + y)/n) dμ = φ(x/n)`. -/
theorem example48_oneStep_upperExpectation {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ProbabilityTheory.upperExpectation example48MarginalCredal
      (fun y ↦ example48TestFun ((x + y) / (n : ℝ))) = example48TestFun (x / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hbdd_mem : ∀ μ ∈ example48MarginalCredal,
      ∫ y, example48TestFun ((x + y) / (n : ℝ)) ∂μ ≤ example48TestFun (x / (n : ℝ)) := by
    rintro _ ⟨m, rfl⟩; rw [integral_example48Marginal, add_zero]
    have hle_arg : x / (n : ℝ) ≤ (x + ((m + 1 : ℕ) : ℝ)) / (n : ℝ) := by
      gcongr; linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
    have hanti := antitone_example48TestFun hle_arg
    calc (1 - 1 / ((m + 1 : ℕ) : ℝ)) * example48TestFun (x / (n : ℝ)) +
          (1 / ((m + 1 : ℕ) : ℝ)) * example48TestFun ((x + ((m + 1 : ℕ) : ℝ)) / (n : ℝ))
      _ ≤ (1 - 1 / ((m + 1 : ℕ) : ℝ)) * example48TestFun (x / (n : ℝ)) +
            (1 / ((m + 1 : ℕ) : ℝ)) * example48TestFun (x / (n : ℝ)) := by gcongr
      _ = example48TestFun (x / (n : ℝ)) := by ring
  have hbdd : BddAbove ((fun μ : Measure ℝ ↦
      ∫ y, example48TestFun ((x + y) / (n : ℝ)) ∂μ) '' example48MarginalCredal) :=
    ⟨example48TestFun (x / (n : ℝ)), by rintro _ ⟨μ, hμ, rfl⟩; exact hbdd_mem μ hμ⟩
  rw [upperExpectation_apply]; apply le_antisymm
  · refine csSup_le (nonempty_example48MarginalCredal.image _) ?_
    rintro _ ⟨μ, hμ, rfl⟩; exact hbdd_mem μ hμ
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (max ((n : ℝ) - x) (1 / ε))
    have hm1_gt : ∀ c, c < (m : ℝ) → c < ((m + 1 : ℕ) : ℝ) := fun c hc ↦ by
      have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ m + 1 by omega)
      linarith
    have hm_gt_nx := hm1_gt ((n : ℝ) - x) (lt_of_le_of_lt (le_max_left _ _) hm)
    have hm_gt_eps := hm1_gt (1 / ε) (lt_of_le_of_lt (le_max_right _ _) hm)
    have hzero : example48TestFun ((x + ((m + 1 : ℕ) : ℝ)) / (n : ℝ)) = 0 := by
      rw [example48TestFun_apply, max_eq_left_iff]; refine (min_le_right _ _).trans ?_
      have hge1 : 1 ≤ (x + ((m + 1 : ℕ) : ℝ)) / (n : ℝ) := by rw [le_div_iff₀ hn_pos]; linarith
      linarith
    have hle_m := le_csSup hbdd ⟨example48Marginal m, ⟨m, rfl⟩, rfl⟩; dsimp only at hle_m
    rw [integral_example48Marginal, add_zero, hzero, mul_zero, add_zero] at hle_m
    have hinv_lt : 1 / ((m + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)] at hm_gt_eps ⊢; linarith
    have hphi_le1 := example48TestFun_le_one (x / (n : ℝ))
    have hphi_nonneg := example48TestFun_nonneg (x / (n : ℝ))
    have hdiff : example48TestFun (x / (n : ℝ)) ≤
        (1 - 1 / ((m + 1 : ℕ) : ℝ)) * example48TestFun (x / (n : ℝ)) + ε := by nlinarith
    linarith

/-- **Example 4.8 (`main.tex` lines 381–385)**: for every `n ≥ 1`, `𝔼^𝓟[φ(S_n / n)] = 1`. -/
theorem example48_upperExpectation_testFun_partialSum {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.upperExpectation (canonicalIIDLawSet example48MarginalCredal)
      (fun ω ↦ example48TestFun (canonicalPartialSum n ω / (n : ℝ))) = 1 := by
  have hne : (canonicalIIDLawSet example48MarginalCredal).Nonempty := by
    rw [canonicalIIDLawSet_def]
    exact nonempty_canonicalLawSet (fun _ ↦ nonempty_example48MarginalCredal)
      (fun _ _ hμ ↦ isProbabilityMeasure_of_mem_example48MarginalCredal hμ)
  have hmeas_fn : Measurable (fun ω : CanonicalSpace ↦
      example48TestFun (canonicalPartialSum n ω / (n : ℝ))) :=
    isBoundedLip_example48TestFun.continuous.measurable.comp
      ((measurable_canonicalPartialSum n).div_const _)
  have hbdd := bddAbove_image_integral_of_nonneg_le
    (P_set := canonicalIIDLawSet example48MarginalCredal)
    (fun _ hP ↦ by
      rw [canonicalIIDLawSet_def] at hP
      exact isProbabilityMeasure_of_mem_canonicalLawSet hP) hmeas_fn
    (fun _ ↦ example48TestFun_nonneg _) (fun _ ↦ example48TestFun_le_one _)
  apply le_antisymm
  · rw [upperExpectation_apply]; refine csSup_le (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have := isProbabilityMeasure_of_mem_canonicalLawSet (by rwa [canonicalIIDLawSet_def] at hP)
    calc ∫ ω, example48TestFun (canonicalPartialSum n ω / (n : ℝ)) ∂P
      _ ≤ ∫ _ : CanonicalSpace, (1 : ℝ) ∂P :=
          integral_mono (integrable_of_nonneg_le P hmeas_fn
            (fun _ ↦ example48TestFun_nonneg _) (fun _ ↦ example48TestFun_le_one _))
            (integrable_const 1) (fun _ ↦ example48TestFun_le_one _)
      _ = 1 := by simp [probReal_univ]
  · have htend : Tendsto (fun m : ℕ ↦ (1 - 1 / ((m + 1 : ℕ) : ℝ)) ^ n) atTop (𝓝 1) := by
      have hsub : Tendsto (fun m : ℕ ↦ 1 - 1 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using hsub.pow n
    refine le_of_tendsto_of_tendsto htend tendsto_const_nhds (Eventually.of_forall fun m ↦ ?_)
    let ν := example48Marginal m
    have : IsProbabilityMeasure ν := isProbabilityMeasure_example48Marginal m
    let P := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) ν
      (fun k ↦ ProbabilityTheory.Kernel.const (Π _ : Finset.Iic k, ℝ) ν)
    have hP_mem : P ∈ canonicalIIDLawSet example48MarginalCredal :=
      productMeasure_mem_canonicalIIDLawSet
        (show ν ∈ example48MarginalCredal from ⟨m, rfl⟩) inferInstance
    let E : Set CanonicalSpace :=
      Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) (n - 1) ⁻¹' {0}
    have hE_meas : MeasurableSet E :=
      (measurableSet_singleton 0).preimage (Preorder.measurable_frestrictLe (n - 1))
    have hE_le : E.indicator (1 : CanonicalSpace → ℝ) ≤
        fun ω ↦ example48TestFun (canonicalPartialSum n ω / (n : ℝ)) := by
      intro ω; by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        have hsum0 : canonicalPartialSum n ω = 0 := by
          rw [canonicalPartialSum_def]; refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          simpa using congrFun hω ⟨i, Finset.mem_Iic.mpr (by omega)⟩
        dsimp only; rw [hsum0, zero_div, example48TestFun_zero]
      · rw [Set.indicator_of_notMem hω]; exact example48TestFun_nonneg _
    have hE_prob : P.real E = (1 - 1 / ((m + 1 : ℕ) : ℝ)) ^ n := by
      rw [Measure.real_def,
        ← Measure.map_apply (Preorder.measurable_frestrictLe (n - 1)) (measurableSet_singleton 0),
        map_frestrictLe_trajMeasure_const ν (n - 1), Measure.pi_singleton]
      simp_rw [Pi.zero_apply]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Nat.card_Iic,
        show n - 1 + 1 = n by omega, ENNReal.toReal_pow]
      congr 1
      have hν0 : ν {0} = ENNReal.ofReal (1 - 1 / ((m + 1 : ℕ) : ℝ)) := by
        dsimp only [ν]
        have hind0 : ({0} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) ((m + 1 : ℕ) : ℝ) = 0 :=
          Set.indicator_of_notMem (by simp only [Set.mem_singleton_iff]; positivity) _
        rw [example48Marginal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℝ)),
          Measure.dirac_apply' ((m + 1 : ℕ) : ℝ) (measurableSet_singleton (0 : ℝ)),
          hind0, mul_one, mul_zero, add_zero]
      rw [hν0, ENNReal.toReal_ofReal (example48_one_sub_weight_nonneg m)]
    calc (1 - 1 / ((m + 1 : ℕ) : ℝ)) ^ n
      _ = P.real E := hE_prob.symm
      _ = ∫ ω, E.indicator (1 : CanonicalSpace → ℝ) ω ∂P := (integral_indicator_one hE_meas).symm
      _ ≤ ∫ ω, example48TestFun (canonicalPartialSum n ω / (n : ℝ)) ∂P :=
          integral_mono ((integrable_const (1 : ℝ)).indicator hE_meas)
            (integrable_of_nonneg_le P hmeas_fn
              (fun _ ↦ example48TestFun_nonneg _) (fun _ ↦ example48TestFun_le_one _)) hE_le
      _ ≤ ProbabilityTheory.upperExpectation (canonicalIIDLawSet example48MarginalCredal)
            (fun ω ↦ example48TestFun (canonicalPartialSum n ω / (n : ℝ))) :=
          le_upperExpectation_of_mem hbdd hP_mem

/-- **Example 4.8 (`main.tex` line 387)**: `lim_{n → ∞} 𝔼^𝓟[φ(S_n / n)] = 1`. -/
theorem tendsto_example48_upperExpectation_testFun_partialSum :
    Tendsto (fun n : ℕ ↦
      ProbabilityTheory.upperExpectation (canonicalIIDLawSet example48MarginalCredal)
        (fun ω ↦ example48TestFun (canonicalPartialSum n ω / (n : ℝ)))) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (example48_upperExpectation_testFun_partialSum hn).symm

/-- On `[1, 1]`, the target Peng LLN limit `sup_{1 ≤ μ ≤ 1} φ(μ)` equals `φ(1) = 0`. -/
theorem example48_sSup_limit_eq_zero : sSup (example48TestFun '' Set.Icc 1 1) = 0 := by
  have himg : example48TestFun '' Set.Icc 1 1 = {0} := by ext r; simp [Set.Icc_self]
  rw [himg, csSup_singleton]

/-- **Example 4.8 (`main.tex` line 387)**: Peng's LLN fails when only the mean-certainty
condition `𝔼^𝓟[X_0] = -𝔼^𝓟[-X_0] = 1` holds without condition `(i)` of Theorem 4.6:
`lim_{n → ∞} 𝔼^𝓟[φ(S_n / n)] ≠ sup_{1 ≤ μ ≤ 1} φ(μ)`. -/
theorem not_tendsto_example48_pengLLN :
    ¬ Tendsto (fun n : ℕ ↦
      ProbabilityTheory.upperExpectation (canonicalIIDLawSet example48MarginalCredal)
        (fun ω ↦ example48TestFun (canonicalPartialSum n ω / (n : ℝ))))
      atTop (𝓝 (sSup (example48TestFun '' Set.Icc 1 1))) := by
  intro h; rw [example48_sSup_limit_eq_zero] at h
  have huniq := tendsto_nhds_unique h tendsto_example48_upperExpectation_testFun_partialSum
  norm_num at huniq

/-! ### Well-posedness counterexample for Theorem 4.6 over `C_b(ℝ)` -/

/-- **Counterexample to implicit `C_b(ℝ)` closure under Definition 4.1 (`main.tex` line 352)**:
Under Definition 4.1 alone (where `ℋ` is only required to be closed under `C_{b,Lip}(ℝ^n)`),
there exist a sublinear expectation space `(ℝ, ℋ, 𝔼)`, an i.i.d. sequence `X` in `ℋ` satisfying
all three conditions `(i)`–`(iii)` of Theorem 4.6 with `μ_lo = μ_hi = 0`, and a bounded continuous
function `φ ∈ C_b(ℝ)` (`φ(x) = min 1 √|x|`) such that `φ(S_n / n) ∉ ℋ` for every `n ≥ 1`.
Thus Theorem 4.6 over all `φ ∈ C_b(ℝ)` requires an explicit domain-closure condition such as
`φ(S_n / n) ∈ ℋ`, whereas over `C_{b,Lip}(ℝ)` it holds unconditionally. -/
theorem exists_sublinearSpace_not_mem_vars_comp_boundedContinuous :
    ∃ (S : SublinearExpectationSpace ℝ) (X : ℕ → ℝ → ℝ) (φ : ℝ →ᵇ ℝ),
      (∀ i, X i ∈ S.vars) ∧
      IsIIDSeq S X ∧
      Tendsto (fun n : ℕ ↦ S.exp (psiCutoff n ∘ X 0)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ S.exp (truncRV n ∘ X 0)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ -S.exp (truncRV n ∘ fun ω ↦ -X 0 ω)) atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n →
        (fun ω : ℝ ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) ∉ S.vars := by
  let S : SublinearExpectationSpace ℝ :=
    { vars :=
        { carrier := {f : ℝ → ℝ | ∃ K : ℝ≥0, LipschitzWith K f}
          zero_mem' := ⟨0, LipschitzWith.const 0⟩
          add_mem' := fun {f g} ⟨Kf, hKf⟩ ⟨Kg, hKg⟩ ↦ ⟨Kf + Kg, hKf.add hKg⟩
          smul_mem' := fun c {f} ⟨Kf, hKf⟩ ↦
            ⟨‖c‖₊ * Kf, LipschitzWith.of_dist_le_mul fun x y ↦ by
              calc dist (c * f x) (c * f y) = |c| * dist (f x) (f y) := by
                    simp [Real.dist_eq, ← mul_sub, abs_mul]
                _ ≤ |c| * ((Kf : ℝ) * dist x y) :=
                    mul_le_mul_of_nonneg_left (hKf.dist_le_mul x y) (abs_nonneg c)
                _ = ↑(‖c‖₊ * Kf) * dist x y := by
                    rw [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]; ring⟩ }
      const_mem := fun c ↦ ⟨0, LipschitzWith.const c⟩
      abs_mem := fun f ⟨Kf, hKf⟩ ↦
        ⟨Kf, LipschitzWith.of_dist_le_mul fun x y ↦ by
          calc dist |f x| |f y| = abs (|f x| - |f y|) := Real.dist_eq _ _
            _ ≤ |f x - f y| := abs_abs_sub_abs_le _ _
            _ = dist (f x) (f y) := (Real.dist_eq _ _).symm
            _ ≤ (Kf : ℝ) * dist x y := hKf.dist_le_mul x y⟩
      comp_lip_mem := fun {n} ψ hψ Y hY ↦ by
        obtain ⟨L, hL⟩ := (isBoundedLip_iff.mp hψ).2
        choose K hK using hY
        let supK : ℝ≥0 := Finset.univ.sup K
        refine ⟨L * supK, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
        have hcoord : dist (fun j ↦ Y j x) (fun j ↦ Y j y) ≤ (supK : ℝ) * dist x y := by
          rw [dist_pi_le_iff (by positivity)]
          intro j
          calc dist (Y j x) (Y j y)
            _ ≤ (K j : ℝ) * dist x y := (hK j).dist_le_mul x y
            _ ≤ (supK : ℝ) * dist x y := by
                gcongr
                exact_mod_cast Finset.le_sup (Finset.mem_univ j)
        calc dist (ψ (fun j ↦ Y j x)) (ψ (fun j ↦ Y j y))
          _ ≤ (L : ℝ) * dist (fun j ↦ Y j x) (fun j ↦ Y j y) := hL.dist_le_mul _ _
          _ ≤ (L : ℝ) * ((supK : ℝ) * dist x y) :=
              mul_le_mul_of_nonneg_left hcoord L.coe_nonneg
          _ = ↑(L * supK) * dist x y := by push_cast; ring
      exp := fun f ↦ f 0
      mono := fun _ _ hle ↦ hle 0
      const_preserving := fun _ ↦ rfl
      subadditive := fun _ _ ↦ le_rfl
      pos_hom := fun _ _ _ ↦ rfl }
  let X : ℕ → ℝ → ℝ := fun _ ω ↦ ω
  let φ : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ min 1 (Real.sqrt |x|))
    (continuous_const.min (Real.continuous_sqrt.comp continuous_abs)) 1
    (fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (Real.sqrt_nonneg _))]
      exact min_le_left _ _)
  refine ⟨S, X, φ, fun _ ↦ ⟨1, LipschitzWith.id⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine isIIDSeq_iff.mpr ⟨isIndepSeq_iff.mpr fun n ↦ isIndepNext_iff.mpr fun ψ _ ↦ ?_,
      fun _ ↦ isIdenticallyDistributed_iff.mpr fun _ _ ↦ rfl⟩
    change ψ (fun _ ↦ 0) = ψ (Fin.snoc (fun _ : Fin (n + 1) ↦ (0 : ℝ)) 0)
    congr 1
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  · have h0 : (fun n : ℕ ↦ S.exp (psiCutoff n ∘ X 0)) = fun _ ↦ 0 := by
      ext n
      change psiCutoff n 0 = 0
      rw [psiCutoff_apply]
      cases n with
      | zero => simp
      | succ m =>
        have hneg : ((m + 1 : ℕ) : ℝ) * (|(0 : ℝ)| - (((m + 1 : ℕ) : ℝ) - 1)) ≤ 0 := by
          simp only [abs_zero, zero_sub]
          have h1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
          nlinarith
        exact max_eq_left ((min_le_right _ _).trans hneg)
    rw [h0]
    exact tendsto_const_nhds
  · have h0 : (fun n : ℕ ↦ S.exp (truncRV n ∘ X 0)) = fun _ ↦ 0 := by
      ext n
      change truncRV n 0 = 0
      rw [truncRV_apply, min_eq_right (Nat.cast_nonneg n),
        max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    rw [h0]
    exact tendsto_const_nhds
  · have h0 : (fun n : ℕ ↦ -S.exp (truncRV n ∘ fun ω ↦ -X 0 ω)) = fun _ ↦ 0 := by
      ext n
      change -truncRV n (-0) = 0
      rw [neg_zero, truncRV_apply, min_eq_right (Nat.cast_nonneg n),
        max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) n]), neg_zero]
    rw [h0]
    exact tendsto_const_nhds
  · intro n hn hmem
    have hfun : (fun ω : ℝ ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) = ⇑φ := by
      ext ω
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [X, mul_div_cancel_left₀ _ hn_ne]
    rw [hfun] at hmem
    obtain ⟨K, hK⟩ := hmem
    let t : ℝ := min 1 (1 / ((K : ℝ) + 1) ^ 2)
    have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le_inv : t ≤ 1 / ((K : ℝ) + 1) ^ 2 := min_le_right _ _
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hsqrt_le1 : Real.sqrt t ≤ 1 := by
      rw [Real.sqrt_le_one]; exact ht_le1
    have hsqrt_le : Real.sqrt t ≤ 1 / ((K : ℝ) + 1) := by
      calc Real.sqrt t ≤ Real.sqrt (1 / ((K : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt ht_le_inv
        _ = 1 / ((K : ℝ) + 1) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hK1_pos.le]
    have hlip := hK.dist_le_mul t 0
    have hφt : φ t = Real.sqrt t := by
      change min 1 (Real.sqrt |t|) = Real.sqrt t
      rw [abs_of_pos ht_pos, min_eq_right hsqrt_le1]
    have hφ0 : φ 0 = 0 := by
      change min 1 (Real.sqrt |(0 : ℝ)|) = 0
      simp
    rw [hφt, hφ0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos hsqrt_pos,
      abs_of_pos ht_pos] at hlip
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
    have h1_le : 1 ≤ (K : ℝ) * Real.sqrt t := by nlinarith
    have hlt1 : (K : ℝ) * Real.sqrt t < 1 := by
      calc (K : ℝ) * Real.sqrt t ≤ (K : ℝ) * (1 / ((K : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hsqrt_le K.coe_nonneg
        _ = (K : ℝ) / ((K : ℝ) + 1) := by ring
        _ < 1 := (div_lt_one hK1_pos).mpr (by linarith)
    linarith

end Papers.arxiv_2106_00902
