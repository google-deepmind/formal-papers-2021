module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Long twins in random words", arXiv:2112.14197, https://arxiv.org/abs/2112.14197.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14197.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Binomial

/-!
# Equivalence of Random Word Models and Binomial Ratio Estimate

Formalization of Section 3.2 (Propositions 3.2 `\label{M2p}` and 3.3 `\label{p2M}`), Fact 3.5,
and Appendix B of Dudek–Grytczuk–Ruciński,
*Long twins in random words* (`arXiv:2112.14197v3`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2112_14197

open Finset Filter MeasureTheory
open scoped Asymptotics ENNReal Nat NNReal ProbabilityTheory Topology

/-! ### 1. Proposition 3.2: Fixed-Count to Uniform Equivalence -/

section PropM2p

private lemma integral_indicator_forall {n k : ℕ} (hk : 1 ≤ k)
    (S : Finset (Fin n)) (c : Fin k) :
    ∫ w, (if ∀ i ∈ S, w i = c then (1 : ℝ) else 0) ∂(uniformWordMeasure n k hk) =
      ((k : ℝ) ^ S.card)⁻¹ := by
  have hμ := isProbabilityMeasure_uniformWordMeasure (n := n) hk
  let F : Finset (Fin n → Fin k) := Finset.univ.filter fun w ↦ ∀ i ∈ S, w i = c
  have hcard : F.card = k ^ (n - S.card) := by
    let e : {w : Fin n → Fin k // ∀ i ∈ S, w i = c} ≃ (↥Sᶜ → Fin k) :=
      { toFun := fun w j ↦ w.1 j.1
        invFun := fun f ↦ ⟨fun i ↦ if hi : i ∈ S then c else f ⟨i, Finset.mem_compl.mpr hi⟩,
          fun i hi ↦ by simp [hi]⟩
        left_inv := fun ⟨w, hw⟩ ↦ by ext i; by_cases hi : i ∈ S <;> simp [hi, hw]
        right_inv := fun f ↦ by ext ⟨i, hi⟩; simp [Finset.mem_compl.mp hi] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
      Finset.card_compl, Fintype.card_fin, Fintype.card_fin]
  have hS_le : S.card ≤ n := by simpa using Finset.card_le_univ S
  rw [show (fun w : Fin n → Fin k ↦ if ∀ i ∈ S, w i = c then (1 : ℝ) else 0) =
        Set.indicator (F : Set _) 1 by ext; simp [F, Set.indicator],
    integral_indicator_one MeasurableSet.of_discrete, ← sum_measureReal_singleton F]
  simp only [uniformWordMeasure_real_singleton hk, Finset.sum_const, nsmul_eq_mul, hcard]
  push_cast
  rw [← div_eq_mul_inv, show (k : ℝ) ^ n = (k : ℝ) ^ (n - S.card) * (k : ℝ) ^ S.card by
      rw [← pow_add, Nat.sub_add_cancel hS_le],
    div_mul_eq_div_div, div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))), one_div]

private lemma integral_letterInd_uniformWordMeasure {n k : ℕ} (hk : 1 ≤ k)
    (c : Fin k) (i : Fin n) :
    ∫ w, (if w i = c then (1 : ℝ) else 0) ∂(uniformWordMeasure n k hk) = (k : ℝ)⁻¹ := by
  simpa [Finset.card_singleton] using integral_indicator_forall hk {i} c

/-- Expectation of `letterCount w c` under `uniformWordMeasure n k hk` is `n / k`. -/
theorem integral_letterCount_uniformWordMeasure {n k : ℕ} (hk : 1 ≤ k) (c : Fin k) :
    ∫ w, (letterCount w c : ℝ) ∂(uniformWordMeasure n k hk) = (n : ℝ) / k := by
  have hμ := isProbabilityMeasure_uniformWordMeasure (n := n) hk
  rw [show (fun w : Fin n → Fin k ↦ (letterCount w c : ℝ)) =
        fun w ↦ ∑ i : Fin n, if w i = c then (1 : ℝ) else 0 by
      ext w; simp [letterCount_def, Finset.sum_boole],
    integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
  simp [integral_letterInd_uniformWordMeasure hk c, div_eq_mul_inv]

/-- Exact variance of `letterCount w c` under `uniformWordMeasure n k hk`:
`(n / k) * (1 - 1 / k)`. -/
theorem variance_letterCount_uniformWordMeasure {n k : ℕ} (hk : 1 ≤ k) (c : Fin k) :
    Var[fun w ↦ (letterCount w c : ℝ); uniformWordMeasure n k hk] =
      (n : ℝ) / k * (1 - (k : ℝ)⁻¹) := by
  have hμ := isProbabilityMeasure_uniformWordMeasure (n := n) hk
  let μ := uniformWordMeasure n k hk
  let X : Fin n → (Fin n → Fin k) → ℝ := fun i w ↦ if w i = c then 1 else 0
  have hX_lp : ∀ i : Fin n, MemLp (X i) 2 μ := fun i ↦
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Eventually.of_forall fun w ↦ by dsimp [X]; split_ifs <;> norm_num)
  rw [show (fun w : Fin n → Fin k ↦ (letterCount w c : ℝ)) = fun w ↦ ∑ i : Fin n, X i w by
      ext w; simp [X, letterCount_def, Finset.sum_boole],
    ProbabilityTheory.variance_fun_sum hX_lp]
  have hcov : ∀ i j : Fin n,
      cov[X i, X j; μ] = if i = j then (k : ℝ)⁻¹ * (1 - (k : ℝ)⁻¹) else 0 := fun i j ↦ by
    rw [ProbabilityTheory.covariance_eq_sub (hX_lp i) (hX_lp j)]
    by_cases hij : i = j
    · subst hij
      have hsq : X i * X i = X i := by ext w; simp only [Pi.mul_apply, X]; split_ifs <;> norm_num
      rw [hsq, integral_letterInd_uniformWordMeasure hk c,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; ring
    · have hmul : ∫ w, (X i * X j) w ∂μ = (k : ℝ)⁻¹ * (k : ℝ)⁻¹ := by
        rw [show (fun w ↦ (X i * X j) w) =
            fun w ↦ if ∀ x ∈ ({i, j} : Finset (Fin n)), w x = c then (1 : ℝ) else 0 by
            ext w; dsimp [X]; by_cases hi : w i = c <;> by_cases hj : w j = c <;> simp [hi, hj],
          integral_indicator_forall hk {i, j} c, Finset.card_pair hij, pow_two, mul_inv]
      rw [hmul, integral_letterInd_uniformWordMeasure hk c i,
        integral_letterInd_uniformWordMeasure hk c j,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]; ring
  simp only [hcov, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]; ring

/-- Upper bound `Var[letterCount w c; W_k(n)] ≤ n / k`. -/
theorem variance_letterCount_uniformWordMeasure_le {n k : ℕ} (hk : 1 ≤ k) (c : Fin k) :
    Var[fun w ↦ (letterCount w c : ℝ); uniformWordMeasure n k hk] ≤ (n : ℝ) / k := by
  rw [variance_letterCount_uniformWordMeasure hk c]
  exact mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg k))
    (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg k)))

/-- Chebyshev deviation tail for a single letter count under `uniformWordMeasure n k hk`. -/
theorem uniformWordMeasure_letterCount_chebyshev {n k : ℕ} (hk : 1 ≤ k) (c : Fin k)
    {C : ℝ} (hC : 0 < C) :
    (uniformWordMeasure n k hk).real
        {w | C * Real.sqrt n < |(letterCount w c : ℝ) - (n : ℝ) / k|} ≤
      1 / ((k : ℝ) * C ^ 2) := by
  have hμ := isProbabilityMeasure_uniformWordMeasure (n := n) hk
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show {w : Fin 0 → Fin k | C * Real.sqrt (0 : ℕ) <
        |(letterCount w c : ℝ) - (0 : ℕ) / k|} = ∅ by ext w; simp [letterCount_def],
      measureReal_empty]; positivity
  · have hlp : MemLp (fun w : Fin n → Fin k ↦ (letterCount w c : ℝ)) 2
        (uniformWordMeasure n k hk) :=
      MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable n
        (Eventually.of_forall fun w ↦ by
          simpa [Real.norm_eq_abs, letterCount_def] using (Nat.cast_le.mpr
            ((Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ w i = c)).trans_eq
              (Fintype.card_fin n)) : ((Finset.univ.filter fun i ↦ w i = c).card : ℝ) ≤ n))
    have hsub :
        {w : Fin n → Fin k | C * Real.sqrt n < |(letterCount w c : ℝ) - (n : ℝ) / k|} ⊆
        {w | C * Real.sqrt n ≤ |(letterCount w c : ℝ) -
          ∫ u, (letterCount u c : ℝ) ∂(uniformWordMeasure n k hk)|} :=
      fun _ hw ↦ by simpa [integral_letterCount_uniformWordMeasure hk c] using hw.le
    have hreal := ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _))
      (ProbabilityTheory.meas_ge_le_variance_div_sq hlp
        (mul_pos hC (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))))
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hreal
    refine (measureReal_mono hsub).trans (hreal.trans ?_)
    calc Var[fun w ↦ (letterCount w c : ℝ); uniformWordMeasure n k hk] / (C ^ 2 * n)
        ≤ ((n : ℝ) / k) / (C ^ 2 * n) := div_le_div_of_nonneg_right
          (variance_letterCount_uniformWordMeasure_le hk c) (by positivity)
      _ = 1 / ((k : ℝ) * C ^ 2) := by
          rw [div_div, div_eq_div_iff (by positivity) (by positivity)]; ring

/-- Union bound over `Fin k` for the Chebyshev deviation event in `uniformWordMeasure`. -/
theorem uniformWordMeasure_exists_letterCount_chebyshev {n k : ℕ} (hk : 1 ≤ k)
    {C : ℝ} (hC : 0 < C) :
    (uniformWordMeasure n k hk).real
        {w | ∃ c : Fin k, C * Real.sqrt n < |(letterCount w c : ℝ) - (n : ℝ) / k|} ≤
      C⁻¹ ^ 2 := by
  have hμ := isProbabilityMeasure_uniformWordMeasure (n := n) hk
  rw [show {w : Fin n → Fin k | ∃ c : Fin k,
      C * Real.sqrt n < |(letterCount w c : ℝ) - (n : ℝ) / k|} =
      ⋃ c : Fin k, {w | C * Real.sqrt n < |(letterCount w c : ℝ) - (n : ℝ) / k|} by ext; simp]
  refine (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun c _ ↦ uniformWordMeasure_letterCount_chebyshev hk c hC).trans_eq ?_)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hk0, hC.ne']

/-- The finite set of all letter count vectors `M : Fin k → ℕ` summing to `n`. -/
def countsFinset (n k : ℕ) : Finset (Fin k → ℕ) :=
  (Finset.univ : Finset (Fin n → Fin k)).image letterCount

@[simp]
lemma mem_countsFinset {n k : ℕ} {M : Fin k → ℕ} :
    M ∈ countsFinset n k ↔ ∑ c : Fin k, M c = n := by
  constructor
  · rintro hM; rcases Finset.mem_image.mp hM with ⟨w, _, rfl⟩; exact sum_letterCount w
  · intro hsum; obtain ⟨w, hw⟩ := fixedCountWords_nonempty hsum
    exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, mem_fixedCountWords.mp hw⟩

/-- Probability of the fiber `{w | letterCount w = M}` under `uniformWordMeasure n k hk`. -/
theorem uniformWordMeasure_real_letterCount_eq {n k : ℕ} (hk : 1 ≤ k) (M : Fin k → ℕ)
    (hsum : ∑ c : Fin k, M c = n) :
    (uniformWordMeasure n k hk).real {w | letterCount w = M} =
      (Nat.multinomial Finset.univ M : ℝ) / (k : ℝ) ^ n := by
  have hμ := isProbabilityMeasure_uniformWordMeasure (n := n) hk
  rw [show {w : Fin n → Fin k | letterCount w = M} = (fixedCountWords n k M : Set _) by
      ext w; simp, ← sum_measureReal_singleton (fixedCountWords n k M)]
  simp [uniformWordMeasure_real_singleton hk, card_fixedCountWords hsum, div_eq_mul_inv]

/-- Law of total probability decomposing `uniformWordMeasure n k hk S` over fixed-count fibers. -/
theorem uniformWordMeasure_eq_sum_fixedCount {n k : ℕ} (hk : 1 ≤ k)
    (S : Set (Fin n → Fin k)) :
    uniformWordMeasure n k hk S =
      ∑ M ∈ (countsFinset n k).attach,
        fixedCountWordMeasure M.1 (mem_countsFinset.mp M.2) S *
          uniformWordMeasure n k hk {w | letterCount w = M.1} := by
  classical
  have hμ := isProbabilityMeasure_uniformWordMeasure (n := n) hk
  have hU : S = ⋃ M ∈ (countsFinset n k).attach, ({w | letterCount w = M.1} ∩ S) := by
    ext w; simp only [Set.mem_iUnion, Finset.mem_attach, Set.mem_inter_iff, Set.mem_ofPred_eq,
      exists_true_left]
    exact ⟨fun hw ↦ ⟨⟨letterCount w, mem_countsFinset.mpr (sum_letterCount w)⟩, rfl, hw⟩,
      fun ⟨_, _, hw⟩ ↦ hw⟩
  conv_lhs => rw [hU]
  rw [measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun M _ ↦ ?_
    have hcond := congrArg (fun μ : Measure (Fin n → Fin k) ↦ μ S)
      (cond_letterCount_uniformWordMeasure hk M.1 (mem_countsFinset.mp M.2))
    rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete] at hcond
    have hne0 : uniformWordMeasure n k hk {w | letterCount w = M.1} ≠ 0 :=
      (ENNReal.toReal_pos_iff.mp (by
        rw [← measureReal_def, uniformWordMeasure_real_letterCount_eq hk M.1
          (mem_countsFinset.mp M.2)]
        have := Nat.multinomial_pos Finset.univ M.1; positivity)).1.ne'
    rw [← hcond, mul_comm _ (uniformWordMeasure n k hk {w | letterCount w = M.1}),
      ← mul_assoc, ENNReal.mul_inv_cancel hne0 (measure_ne_top _ _), one_mul]
  · exact fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne (Subtype.ext (h₁.1.symm.trans h₂.1))
  · exact fun _ _ ↦ MeasurableSet.of_discrete

/-- Real-valued law of total probability decomposing `(uniformWordMeasure n k hk).real S`. -/
theorem uniformWordMeasure_real_eq_sum_fixedCount {n k : ℕ} (hk : 1 ≤ k)
    (S : Set (Fin n → Fin k)) :
    (uniformWordMeasure n k hk).real S =
      ∑ M ∈ (countsFinset n k).attach,
        (fixedCountWordMeasure M.1 (mem_countsFinset.mp M.2)).real S *
          (uniformWordMeasure n k hk).real {w | letterCount w = M.1} := by
  have hμ := isProbabilityMeasure_uniformWordMeasure (n := n) hk
  simp only [measureReal_def, uniformWordMeasure_eq_sum_fixedCount hk S]
  rw [ENNReal.toReal_sum fun M _ ↦ by
    have hμM := isProbabilityMeasure_fixedCountWordMeasure M.1 (mem_countsFinset.mp M.2)
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [ENNReal.toReal_mul]

private def remCount {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (c : Fin k) : ℕ :=
  n / k + if c = ⟨0, hk⟩ then n % k else 0

private lemma sum_remCount {n k : ℕ} (hk : 1 ≤ k) : ∑ c : Fin k, remCount hk n c = n := by
  simp only [remCount, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.div_add_mod]

private lemma abs_remCount_sub_le {n k : ℕ} (hk : 1 ≤ k) (c : Fin k) :
    |(remCount hk n c : ℝ) - (n : ℝ) / k| ≤ k := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (n : ℝ) / k = ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) / k := by
    rw [show (n : ℝ) = (k : ℝ) * ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) by
      exact_mod_cast (Nat.div_add_mod n k).symm, add_div, mul_div_cancel_left₀ _ hk0]
  have hrem : ((n % k : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.mod_lt n hk).le
  have hr : ((n % k : ℕ) : ℝ) / k ≤ 1 := (div_le_one (Nat.cast_pos.mpr hk)).mpr hrem
  have haux : (1 : ℝ) ≤ k ∧ 0 ≤ ((n % k : ℕ) : ℝ) / k := ⟨by exact_mod_cast hk, by positivity⟩
  simp only [remCount, Nat.cast_add, hdiv]; rw [abs_le]
  split_ifs <;> simp <;> constructor <;> linarith

/-- Explicit uniform-over-`M_C(n)` form of Proposition 3.2. -/
theorem uniformWordMeasure_tendsto_of_fixedCount_uniform {k : ℕ} (hk : 1 ≤ k)
    (Q : ∀ n, Set (Fin n → Fin k))
    (hQ : ∀ C > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ (M : Fin k → ℕ) (hsum : ∑ c : Fin k, M c = n),
      (∀ c : Fin k, |(M c : ℝ) - (n : ℝ) / k| ≤ C * Real.sqrt n) →
      1 - ε ≤ (fixedCountWordMeasure M hsum).real (Q n)) :
    Tendsto (fun n ↦ (uniformWordMeasure n k hk).real (Q n)) atTop (𝓝 1) := by
  have : ∀ n, IsProbabilityMeasure (uniformWordMeasure n k hk) :=
    fun _ ↦ isProbabilityMeasure_uniformWordMeasure hk
  rw [Metric.tendsto_atTop]; intro ε hε
  let C : ℝ := Real.sqrt (2 / ε) + 1
  have hC : 0 < C := by positivity
  have hC2 : C⁻¹ ^ 2 < ε / 2 := by
    have h2 := pow_lt_pow_left₀ (by linarith : Real.sqrt (2 / ε) < C)
      (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by positivity)] at h2
    simpa [inv_pow, inv_div] using inv_strictAnti₀ (by positivity) h2
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hQ C hC δ hδ)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  let P (M : Fin k → ℕ) : Prop := ∀ c : Fin k, |(M c : ℝ) - (n : ℝ) / k| ≤ C * Real.sqrt n
  let G := (countsFinset n k).attach.filter (fun M ↦ P M.1)
  have hsum_prob : ∑ M ∈ G, (uniformWordMeasure n k hk).real {w | letterCount w = M.1} =
      (uniformWordMeasure n k hk).real {w | P (letterCount w)} := by
    rw [show {w : Fin n → Fin k | P (letterCount w)} = ⋃ M ∈ G, {w | letterCount w = M.1} by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
          Finset.mem_attach, true_and, G]
        exact ⟨fun hw ↦ ⟨⟨letterCount w, mem_countsFinset.mpr (sum_letterCount w)⟩, hw, rfl⟩,
          fun ⟨_, hPM, hEq⟩ ↦ hEq ▸ hPM⟩,
      measureReal_biUnion_finset (h := fun _ _ ↦ measure_ne_top _ _)]
    · exact fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
        hne (Subtype.ext (h₁.symm.trans h₂))
    · exact fun _ _ ↦ MeasurableSet.of_discrete
  have hgood_ge : 1 - C⁻¹ ^ 2 ≤ (uniformWordMeasure n k hk).real {w | P (letterCount w)} := by
    have hsum1 := probReal_add_probReal_compl (μ := uniformWordMeasure n k hk)
      (MeasurableSet.of_discrete (s := {w | P (letterCount w)}))
    rw [show {w : Fin n → Fin k | P (letterCount w)}ᶜ =
        {w | ∃ c : Fin k, C * Real.sqrt n < |(letterCount w c : ℝ) - (n : ℝ) / k|} by
      ext w; simp [P]] at hsum1
    linarith [uniformWordMeasure_exists_letterCount_chebyshev (n := n) hk hC]
  have hlower : (1 - δ) * (1 - C⁻¹ ^ 2) ≤ (uniformWordMeasure n k hk).real (Q n) := by
    have h1 := mul_le_mul_of_nonneg_left hgood_ge
      (show 0 ≤ 1 - δ by linarith [min_le_right (ε / 2) (1 / 2)])
    rw [← hsum_prob, Finset.mul_sum] at h1
    refine h1.trans ((Finset.sum_le_sum fun M hM ↦ mul_le_mul_of_nonneg_right
      (hN₀ n hn M.1 (mem_countsFinset.mp M.2) (Finset.mem_filter.mp hM).2)
      measureReal_nonneg).trans ?_)
    rw [uniformWordMeasure_real_eq_sum_fixedCount hk (Q n)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg
  rw [Real.dist_eq, abs_lt]
  exact ⟨by nlinarith [min_le_left (ε / 2) (1 / 2), mul_nonneg hδ.le (sq_nonneg C⁻¹)],
    by linarith [measureReal_le_one (μ := uniformWordMeasure n k hk) (s := Q n)]⟩

/-- Proposition 3.2: if `fixedCountWordMeasure (M n)` puts probability tending to
`1` on `Q n` for every sequence `M` with `M n c - n / k = O(√n)`, then
`(uniformWordMeasure n k hk).real (Q n) → 1`. -/
theorem uniformWordMeasure_tendsto_of_fixedCount {k : ℕ} (hk : 1 ≤ k)
    (Q : ∀ n, Set (Fin n → Fin k))
    (hQ : ∀ (M : ℕ → Fin k → ℕ) (hsum : ∀ n, ∑ c : Fin k, M n c = n),
      (∀ c : Fin k, (fun n ↦ (M n c : ℝ) - (n : ℝ) / k) =O[atTop] (fun n ↦ Real.sqrt n)) →
      Tendsto (fun n ↦ (fixedCountWordMeasure (M n) (hsum n)).real (Q n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (uniformWordMeasure n k hk).real (Q n)) atTop (𝓝 1) := by
  classical
  refine uniformWordMeasure_tendsto_of_fixedCount_uniform hk Q fun C hC ε hε ↦ ?_
  let M_C (n : ℕ) : Finset (Fin k → ℕ) :=
    (countsFinset n k).filter fun M ↦ ∀ c : Fin k, |(M c : ℝ) - (n : ℝ) / k| ≤ C * Real.sqrt n
  let val (n : ℕ) (M : Fin k → ℕ) : ℝ :=
    if hm : ∑ c : Fin k, M c = n then (fixedCountWordMeasure M hm).real (Q n) else 2
  let choice (n : ℕ) : {M : Fin k → ℕ // ∑ c : Fin k, M c = n} :=
    if hne : (M_C n).Nonempty then
      let Mstar := (M_C n).exists_min_image (val n) hne
      ⟨Mstar.choose, mem_countsFinset.mp (Finset.filter_subset _ _ Mstar.choose_spec.1)⟩
    else ⟨remCount hk n, sum_remCount hk⟩
  have hsqrt_ev : ∀ᶠ n : ℕ in atTop, (k : ℝ) ≤ C * Real.sqrt n :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hC).eventually_ge_atTop k
  have hne_fn : ∀ {n : ℕ}, (k : ℝ) ≤ C * Real.sqrt n → (M_C n).Nonempty := fun {n} hn ↦
    ⟨remCount hk n, Finset.mem_filter.mpr
      ⟨mem_countsFinset.mpr (sum_remCount hk), fun d ↦ (abs_remCount_sub_le hk d).trans hn⟩⟩
  have hdev : ∀ c : Fin k,
      (fun n ↦ ((choice n).1 c : ℝ) - (n : ℝ) / k) =O[atTop] (fun n ↦ Real.sqrt n) := fun c ↦
    Asymptotics.isBigO_iff.mpr ⟨C, hsqrt_ev.mono fun n hn ↦ by
      have hmem := (Finset.exists_min_image (M_C n) (val n) (hne_fn hn)).choose_spec.1
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), choice,
        dite_eq_left (hne_fn hn)] using (Finset.mem_filter.mp hmem).2 c⟩
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (hQ (fun n ↦ (choice n).1) (fun n ↦ (choice n).2) hdev) ε hε
  filter_upwards [eventually_ge_atTop N₀, hsqrt_ev] with n hn hsq M hsum hM
  have hdist := abs_lt.mp (Real.dist_eq _ _ ▸ hN₀ n hn)
  have hmin : val n (choice n).1 ≤ val n M := by
    simpa [choice, dite_eq_left (hne_fn hsq)] using
      (Finset.exists_min_image (M_C n) (val n) (hne_fn hsq)).choose_spec.2 M
        (Finset.mem_filter.mpr ⟨mem_countsFinset.mpr hsum, hM⟩)
  simp only [val, dite_eq_left (choice n).2, dite_eq_left hsum] at hmin; linarith

end PropM2p

/-! ### 2. Proposition 3.3: Uniform to Fixed-Count Equivalence -/

section Propp2M

private lemma log_le_half {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h := add_le_add (Real.log_le_sub_one_of_pos (half_pos hx))
    (Real.log_le_sub_one_of_pos zero_lt_two)
  rw [← Real.log_mul (half_pos hx).ne' two_ne_zero, div_mul_cancel₀ _ two_ne_zero] at h
  linarith

private lemma factorial_le_stirling_upper {m : ℕ} (hm : 1 ≤ m) :
    (m ! : ℝ) ≤ Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m := by
  have hst : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq 1 :=
    (Nat.sub_add_cancel hm) ▸ Stirling.stirlingSeq'_antitone (Nat.zero_le (m - 1))
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one, div_le_iff₀ (by positivity)] at hst
  refine hst.trans_eq ?_; rw [Real.sqrt_mul zero_le_two]
  field_simp [show Real.sqrt 2 ≠ 0 by positivity]

private lemma prod_ratio_le_rpow {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (M : Fin k → ℕ)
    (hsum : ∑ c : Fin k, M c = n)
    (hdev : ∀ c : Fin k, |(M c : ℝ) - (n : ℝ) / k| ≤ Real.sqrt ((n * Real.log n) / (3 * k ^ 2))) :
    ∏ c : Fin k, ((k : ℝ) * (M c : ℝ) / (n : ℝ)) ^ (M c) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let ω : Fin k → ℝ := fun c ↦ (M c : ℝ) - (n : ℝ) / k
  have hsum_ω : ∑ c : Fin k, ω c = 0 := by
    simp only [ω, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, show ∑ c : Fin k, (M c : ℝ) = n from by exact_mod_cast hsum]
    field_simp [hk_pos.ne']; ring
  have hexp_sum_le : ∑ c : Fin k, (M c : ℝ) * ((k : ℝ) * ω c / (n : ℝ)) ≤ Real.log n / 3 := by
    calc ∑ c : Fin k, (M c : ℝ) * ((k : ℝ) * ω c / (n : ℝ))
        = ∑ c : Fin k, (ω c + (k : ℝ) * (ω c) ^ 2 / (n : ℝ)) := Finset.sum_congr rfl fun c _ ↦ by
          rw [show (M c : ℝ) = (n : ℝ) / k + ω c by simp [ω]]; field_simp [hk_pos.ne', hn_pos.ne']
      _ = ∑ c : Fin k, (k : ℝ) * (ω c) ^ 2 / (n : ℝ) := by
          rw [Finset.sum_add_distrib, hsum_ω, zero_add]
      _ ≤ ∑ _c : Fin k, Real.log n / (3 * k) := Finset.sum_le_sum fun c _ ↦ by
          have hω2 : (ω c) ^ 2 ≤ ((n : ℝ) * Real.log n) / (3 * (k : ℝ) ^ 2) :=
            (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) (hdev c) 2).trans_eq
              (Real.sq_sqrt (by positivity)))
          exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hω2 hk_pos.le)
            hn_pos.le).trans_eq (by
            rw [mul_div_assoc', div_div, div_eq_div_iff (by positivity) (by positivity)]; ring)
      _ = Real.log n / 3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]; ring
  calc ∏ c : Fin k, ((k : ℝ) * (M c : ℝ) / (n : ℝ)) ^ (M c)
      ≤ ∏ c : Fin k, Real.exp ((M c : ℝ) * ((k : ℝ) * ω c / (n : ℝ))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun c _ ↦ by
          have h1 : (k : ℝ) * (M c : ℝ) / (n : ℝ) = (k : ℝ) * ω c / (n : ℝ) + 1 := by
            simp only [ω]; field_simp [hk_pos.ne', hn_pos.ne']; ring
          exact (pow_le_pow_left₀ (by positivity) (h1 ▸ Real.add_one_le_exp _) _).trans_eq
            (Real.exp_nat_mul _ _).symm
    _ = Real.exp (∑ c : Fin k, (M c : ℝ) * ((k : ℝ) * ω c / (n : ℝ))) :=
        (Real.exp_sum Finset.univ _).symm
    _ ≤ Real.exp (Real.log n / 3) := Real.exp_le_exp.mpr hexp_sum_le
    _ = (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [Real.rpow_def_of_pos hn_pos, div_eq_mul_inv, one_div, mul_comm]

/-- Stirling multinomial ratio bound (`\label{p2M}` helper): on the moderate deviation band
`|M c - n / k| ≤ √((n * log n) / (3 * k ^ 2))`,
`k ^ n / multinomial Finset.univ M ≤ C * n ^ (k / 2 - 1 / 6)`. -/
theorem pow_div_multinomial_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0, ∀ᶠ n in atTop, ∀ (M : Fin k → ℕ), ∑ c : Fin k, M c = n →
      (∀ c : Fin k, |(M c : ℝ) - (n : ℝ) / k| ≤ Real.sqrt ((n * Real.log n) / (3 * k ^ 2))) →
      (k : ℝ) ^ n / (Nat.multinomial Finset.univ M : ℝ) ≤
        C * (n : ℝ) ^ ((k : ℝ) / 2 - 1 / 6) := by
  refine ⟨(Real.exp 1) ^ k / Real.sqrt (2 * Real.pi), by positivity,
    eventually_atTop.mpr ⟨2 * k, fun n hn M hsum hdev ↦ ?_⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_le : Real.sqrt (((n : ℝ) * Real.log n) / (3 * (k : ℝ) ^ 2)) ≤ (n : ℝ) / (2 * k) :=
    (Real.sqrt_le_sqrt (calc ((n : ℝ) * Real.log n) / (3 * (k : ℝ) ^ 2)
        ≤ ((n : ℝ) * ((n : ℝ) / 2)) / (3 * (k : ℝ) ^ 2) := by gcongr; exact log_le_half hn_pos
      _ ≤ (n : ℝ) ^ 2 / (4 * (k : ℝ) ^ 2) := by
          rw [show (n : ℝ) * ((n : ℝ) / 2) / (3 * (k : ℝ) ^ 2) =
            (n : ℝ) ^ 2 / (6 * (k : ℝ) ^ 2) by ring]; gcongr; norm_num
      _ = ((n : ℝ) / (2 * k)) ^ 2 := by ring)).trans_eq (Real.sqrt_sq (by positivity))
  have hM_ge : ∀ c : Fin k, 1 ≤ M c := fun c ↦ by
    have h1 := (abs_le.mp ((hdev c).trans hsqrt_le)).1
    have h2 : (n : ℝ) / (2 * k) ≤ (M c : ℝ) := by
      linarith [show (n : ℝ) / k - (n : ℝ) / (2 * k) = (n : ℝ) / (2 * k) by ring]
    exact_mod_cast ((le_div_iff₀ (by positivity)).mpr (by
      rw [one_mul]; exact_mod_cast hn) : (1 : ℝ) ≤ (n : ℝ) / (2 * k)).trans h2
  have hratio_le : (k : ℝ) ^ n / (Nat.multinomial Finset.univ M : ℝ) ≤
      ((Real.exp 1) ^ k / Real.sqrt (2 * Real.pi)) *
        (((∏ c : Fin k, Real.sqrt (M c)) / Real.sqrt n) *
        ∏ c : Fin k, ((k : ℝ) * (M c : ℝ) / (n : ℝ)) ^ (M c)) := by
    have hspec : (∏ c : Fin k, ((M c)! : ℝ)) * (Nat.multinomial Finset.univ M : ℝ) =
        (n ! : ℝ) := by exact_mod_cast (hsum ▸ Nat.multinomial_spec Finset.univ M)
    have hnum_le : ∏ c : Fin k, ((M c)! : ℝ) ≤
        (Real.exp 1) ^ k * (∏ c : Fin k, Real.sqrt (M c)) *
          ((∏ c : Fin k, (M c : ℝ) ^ (M c)) / (Real.exp 1) ^ n) :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun c _ ↦
        factorial_le_stirling_upper (hM_ge c)).trans_eq (by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsum])
    have hden_ge := Stirling.le_factorial_stirling n
    have hprod_eq : ∏ c : Fin k, ((k : ℝ) * (M c : ℝ) / (n : ℝ)) ^ (M c) =
        (k : ℝ) ^ n * (∏ c : Fin k, (M c : ℝ) ^ (M c)) / (n : ℝ) ^ n := by
      simp only [mul_pow, div_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, hsum]
    calc (k : ℝ) ^ n / (Nat.multinomial Finset.univ M : ℝ)
        = (k : ℝ) ^ n * (∏ c : Fin k, ((M c)! : ℝ)) / (n ! : ℝ) := by
          have := (Nat.cast_pos.mpr (Nat.multinomial_pos Finset.univ M) :
            (0 : ℝ) < Nat.multinomial Finset.univ M)
          rw [← hspec, div_eq_div_iff this.ne' (by positivity)]; ring
      _ ≤ (k : ℝ) ^ n * ((Real.exp 1) ^ k * (∏ c : Fin k, Real.sqrt (M c)) *
            ((∏ c : Fin k, (M c : ℝ) ^ (M c)) / (Real.exp 1) ^ n)) /
            (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) := by gcongr
      _ = ((Real.exp 1) ^ k / Real.sqrt (2 * Real.pi)) *
            (((∏ c : Fin k, Real.sqrt (M c)) / Real.sqrt n) *
            ∏ c : Fin k, ((k : ℝ) * (M c : ℝ) / (n : ℝ)) ^ (M c)) := by
          rw [hprod_eq, Real.sqrt_mul (by positivity), div_pow]; field_simp
  have hsqrt_prod_le : (∏ c : Fin k, Real.sqrt (M c)) / Real.sqrt n ≤
      (n : ℝ) ^ (((k : ℝ) - 1) / 2) := by
    have hprod_le : ∏ c : Fin k, Real.sqrt (M c) ≤ (Real.sqrt n) ^ k :=
      (Finset.prod_le_prod₀ (g := fun _ ↦ Real.sqrt n) (fun _ _ ↦ Real.sqrt_nonneg _)
        fun c _ ↦ Real.sqrt_le_sqrt (Nat.cast_le.mpr (hsum ▸ Finset.single_le_sum
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)))).trans_eq (by simp)
    refine (div_le_div_of_nonneg_right hprod_le (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) k,
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_sub hn_pos]; congr 1; ring
  have hprod_exp_le := prod_ratio_le_rpow hk (by omega : 2 ≤ n) M hsum hdev
  refine (hratio_le.trans (mul_le_mul_of_nonneg_left (mul_le_mul hsqrt_prod_le hprod_exp_le
    (by positivity) (by positivity)) (by positivity))).trans_eq ?_
  rw [← Real.rpow_add hn_pos, show ((k : ℝ) - 1) / 2 + 1 / 3 = (k : ℝ) / 2 - 1 / 6 by ring]

/-- Uniform-in-`M` form of Proposition 3.3. -/
theorem fixedCountWordMeasure_compl_tendsto_zero_of_uniform {k : ℕ} (hk : 1 ≤ k)
    (Q : ∀ n, Set (Fin n → Fin k))
    (hQ : (fun n ↦ (uniformWordMeasure n k hk).real (Q n)ᶜ) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / 2))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ (M : Fin k → ℕ) (hsum : ∑ c : Fin k, M c = n),
      (∀ c : Fin k, |(M c : ℝ) - (n : ℝ) / k| ≤ Real.sqrt ((n * Real.log n) / (3 * k ^ 2))) →
      (fixedCountWordMeasure M hsum).real (Q n)ᶜ ≤ ε := by
  intro ε hε
  obtain ⟨C, hC, hmult⟩ := pow_div_multinomial_le hk
  filter_upwards [hmult, hQ.bound (div_pos hε hC), eventually_ge_atTop 1] with
    n hn_mult hn_o hn1 M hsum hdev
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hfiber : (fixedCountWordMeasure M hsum).real (Q n)ᶜ *
      ((Nat.multinomial Finset.univ M : ℝ) / (k : ℝ) ^ n) ≤
      (uniformWordMeasure n k hk).real (Q n)ᶜ := by
    rw [← uniformWordMeasure_real_letterCount_eq hk M hsum,
      uniformWordMeasure_real_eq_sum_fixedCount hk (Q n)ᶜ]
    let f (N : ↥(countsFinset n k)) : ℝ :=
      (fixedCountWordMeasure N.1 (mem_countsFinset.mp N.2)).real (Q n)ᶜ *
        (uniformWordMeasure n k hk).real {w | letterCount w = N.1}
    exact Finset.single_le_sum (f := f)
      (fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
      (Finset.mem_attach _ ⟨M, mem_countsFinset.mpr hsum⟩)
  have hmk : 0 < (Nat.multinomial Finset.univ M : ℝ) / (k : ℝ) ^ n :=
    div_pos (Nat.cast_pos.mpr (Nat.multinomial_pos _ _)) (pow_pos (Nat.cast_pos.mpr hk) _)
  simp only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
    abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hn_o
  have hrpow : (n : ℝ) ^ ((k : ℝ) / 2 - 1 / 6) ≤ (n : ℝ) ^ ((k : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by linarith)
  calc (fixedCountWordMeasure M hsum).real (Q n)ᶜ
      ≤ (uniformWordMeasure n k hk).real (Q n)ᶜ /
          ((Nat.multinomial Finset.univ M : ℝ) / (k : ℝ) ^ n) := (le_div_iff₀ hmk).mpr hfiber
    _ = ((k : ℝ) ^ n / (Nat.multinomial Finset.univ M : ℝ)) *
          (uniformWordMeasure n k hk).real (Q n)ᶜ := by rw [div_div_eq_mul_div]; ring
    _ ≤ (C * (n : ℝ) ^ ((k : ℝ) / 2 - 1 / 6)) * (ε / C * (n : ℝ) ^ (-(k : ℝ) / 2)) := by
        gcongr; exact hn_mult M hsum hdev
    _ ≤ (C * (n : ℝ) ^ ((k : ℝ) / 2)) * (ε / C * (n : ℝ) ^ (-(k : ℝ) / 2)) := by gcongr
    _ = ε := by
        rw [mul_mul_mul_comm, ← Real.rpow_add hn_pos,
          show (k : ℝ) / 2 + -(k : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one,
          mul_div_cancel₀ _ hC.ne']

/-- Sequence form of Proposition 3.3. -/
theorem fixedCountWordMeasure_tendsto_of_uniform {k : ℕ} (hk : 1 ≤ k)
    (Q : ∀ n, Set (Fin n → Fin k))
    (hQ : (fun n ↦ (uniformWordMeasure n k hk).real (Q n)ᶜ) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / 2)))
    (M : ℕ → Fin k → ℕ) (hsum : ∀ n, ∑ c : Fin k, M n c = n)
    (hM : ∀ᶠ n in atTop, ∀ c : Fin k,
      |(M n c : ℝ) - (n : ℝ) / k| ≤ Real.sqrt ((n * Real.log n) / (3 * k ^ 2))) :
    Tendsto (fun n ↦ (fixedCountWordMeasure (M n) (hsum n)).real (Q n)) atTop (𝓝 1) := by
  have : ∀ n, IsProbabilityMeasure (fixedCountWordMeasure (M n) (hsum n)) :=
    fun n ↦ isProbabilityMeasure_fixedCountWordMeasure (M n) (hsum n)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((fixedCountWordMeasure_compl_tendsto_zero_of_uniform hk Q hQ (ε / 2) (half_pos hε)).and hM)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hsum1 := probReal_add_probReal_compl (μ := fixedCountWordMeasure (M n) (hsum n))
    (MeasurableSet.of_discrete (s := Q n))
  have hle' := (hN₀ n hn).1 (M n) (hsum n) (hN₀ n hn).2
  have hnn : 0 ≤ (fixedCountWordMeasure (M n) (hsum n)).real (Q n)ᶜ := measureReal_nonneg
  rw [Real.dist_eq, abs_sub_comm, abs_lt]; constructor <;> linarith

end Propp2M

/-! ### 3. Fact 3.5: Binomial Ratio Estimate -/

section FactRatio

/-- Exact finite product identity for `\binom{N - \ell}{M - \ell} / \binom{N}{M}`. -/
theorem choose_sub_div_choose_eq_prod {N M : ℕ} :
    ∀ {ℓ : ℕ}, ℓ ≤ M → M ≤ N →
      ((N - ℓ).choose (M - ℓ) : ℝ) / (N.choose M : ℝ) =
        ∏ i ∈ Finset.range ℓ, ((M : ℝ) - i) / ((N : ℝ) - i)
  | 0, _, hMN => by simp [(Nat.choose_pos hMN).ne']
  | ℓ + 1, hℓM, hMN => by
    have hℓM' : ℓ ≤ M := Nat.le_of_succ_le hℓM
    have hsucc := Nat.add_one_mul_choose_eq (N - ℓ - 1) (M - ℓ - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N - ℓ),
      Nat.sub_add_cancel (by omega : 1 ≤ M - ℓ)] at hsucc
    have hsuccR : ((N - ℓ : ℕ) : ℝ) * ((N - (ℓ + 1)).choose (M - (ℓ + 1)) : ℝ) =
        ((N - ℓ).choose (M - ℓ) : ℝ) * ((M - ℓ : ℕ) : ℝ) := by
      exact_mod_cast (by simpa [Nat.sub_sub] using hsucc)
    have hch_ne : ((N - ℓ).choose (M - ℓ) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
    have hstep : ((N - (ℓ + 1)).choose (M - (ℓ + 1)) : ℝ) / ((N - ℓ).choose (M - ℓ) : ℝ) =
        ((M : ℝ) - ℓ) / ((N : ℝ) - ℓ) := by
      rw [← Nat.cast_sub hℓM', ← Nat.cast_sub (hℓM'.trans hMN)]
      field_simp [Nat.cast_ne_zero.mpr (by omega : N - ℓ ≠ 0), hch_ne]; linarith
    rw [Finset.prod_range_succ, ← choose_sub_div_choose_eq_prod hℓM' hMN (ℓ := ℓ), ← hstep]
    field_simp [hch_ne, (Nat.cast_pos.mpr (Nat.choose_pos hMN)).ne']

/-- Non-asymptotic upper bound `\binom{N - \ell}{M - \ell} / \binom{N}{M} \le (M / N)^\ell`. -/
theorem choose_sub_div_choose_le_pow {N M ℓ : ℕ} (hℓM : ℓ ≤ M) (hMN : M ≤ N) :
    ((N - ℓ).choose (M - ℓ) : ℝ) / (N.choose M : ℝ) ≤ ((M : ℝ) / N) ^ ℓ := by
  rw [choose_sub_div_choose_eq_prod hℓM hMN]
  calc ∏ i ∈ Finset.range ℓ, ((M : ℝ) - i) / ((N : ℝ) - i)
      ≤ ∏ _i ∈ Finset.range ℓ, (M : ℝ) / N := Finset.prod_le_prod₀
        (fun i hi ↦ div_nonneg
          (sub_nonneg.mpr (Nat.cast_le.mpr ((Finset.mem_range.mp hi).le.trans hℓM)))
          (sub_nonneg.mpr (Nat.cast_le.mpr ((Finset.mem_range.mp hi).le.trans (hℓM.trans hMN)))))
        (fun i hi ↦ by
          have hi' := (Finset.mem_range.mp hi).trans_le (hℓM.trans hMN)
          have hMN_R : (M : ℝ) ≤ N := Nat.cast_le.mpr hMN
          rw [div_le_div_iff₀ (sub_pos.mpr (Nat.cast_lt.mpr hi')) (Nat.cast_pos.mpr (by omega))]
          nlinarith [Nat.cast_nonneg (α := ℝ) i])
    _ = ((M : ℝ) / N) ^ ℓ := by simp [div_pow]

private lemma one_sub_sum_le_prod_one_sub {a : ℕ → ℝ} :
    ∀ {ℓ : ℕ}, (∀ i ∈ Finset.range ℓ, 0 ≤ a i) → (∀ i ∈ Finset.range ℓ, a i ≤ 1) →
      1 - ∑ i ∈ Finset.range ℓ, a i ≤ ∏ i ∈ Finset.range ℓ, (1 - a i)
  | 0, _, _ => by simp
  | ℓ + 1, ha0, ha1 => by
    have hlt {i} (hi : i ∈ Finset.range ℓ) : i ∈ Finset.range (ℓ + 1) :=
      Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self ℓ))
    have ih := one_sub_sum_le_prod_one_sub (fun i hi ↦ ha0 i (hlt hi))
      (fun i hi ↦ ha1 i (hlt hi)) (ℓ := ℓ)
    have hS0 : 0 ≤ ∑ i ∈ Finset.range ℓ, a i := Finset.sum_nonneg fun i hi ↦ ha0 i (hlt hi)
    have hℓ := Finset.mem_range.mpr (Nat.lt_succ_self ℓ)
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith [ha0 ℓ hℓ, ha1 ℓ hℓ,
      mul_le_mul_of_nonneg_right ih (by linarith [ha1 ℓ hℓ] : 0 ≤ 1 - a ℓ)]

/-- Non-asymptotic lower bound
`(M / N)^\ell (1 - \ell^2 / (2M)) \le \binom{N - \ell}{M - \ell} / \binom{N}{M}`. -/
theorem pow_mul_one_sub_le_choose_sub_div_choose {N M ℓ : ℕ} (hM : 0 < M)
    (hℓM : ℓ ≤ M) (hMN : M ≤ N) :
    ((M : ℝ) / N) ^ ℓ * (1 - (ℓ : ℝ) ^ 2 / (2 * M)) ≤
      ((N - ℓ).choose (M - ℓ) : ℝ) / (N.choose M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le hM hMN)
  have hsum_le : ∑ i ∈ Finset.range ℓ, (i : ℝ) / M ≤ (ℓ : ℝ) ^ 2 / (2 * M) := by
    have hreal2 : (2 : ℝ) * (∑ i ∈ Finset.range ℓ, (i : ℝ)) ≤ (ℓ : ℝ) ^ 2 := by
      rw [← Nat.cast_sum]; exact_mod_cast (by
        rw [Finset.sum_range_id, sq]
        exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left ℓ (Nat.sub_le ℓ 1)) :
        2 * (∑ i ∈ Finset.range ℓ, i) ≤ ℓ ^ 2)
    have hsum_i : ∑ i ∈ Finset.range ℓ, (i : ℝ) ≤ (ℓ : ℝ) ^ 2 / 2 := by linarith
    rw [← Finset.sum_div]
    exact (div_le_div_of_nonneg_right hsum_i hM_pos.le).trans_eq (by ring)
  have hweier := one_sub_sum_le_prod_one_sub (a := fun i : ℕ ↦ (i : ℝ) / M) (ℓ := ℓ)
    (fun i _ ↦ div_nonneg (Nat.cast_nonneg i) hM_pos.le)
    (fun i hi ↦ by rw [div_le_one hM_pos]; exact_mod_cast (Finset.mem_range.mp hi).le.trans hℓM)
  rw [choose_sub_div_choose_eq_prod hℓM hMN]
  calc ((M : ℝ) / N) ^ ℓ * (1 - (ℓ : ℝ) ^ 2 / (2 * M))
      ≤ ((M : ℝ) / N) ^ ℓ * ∏ i ∈ Finset.range ℓ, (1 - (i : ℝ) / M) :=
        mul_le_mul_of_nonneg_left ((sub_le_sub_left hsum_le 1).trans hweier) (by positivity)
    _ = ∏ i ∈ Finset.range ℓ, ((M : ℝ) / N) * (1 - (i : ℝ) / M) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range ℓ, ((M : ℝ) - i) / ((N : ℝ) - i) := Finset.prod_le_prod₀
        (fun i hi ↦ mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hM_pos).mpr
          (Nat.cast_le.mpr ((Finset.mem_range.mp hi).le.trans hℓM)))))
        (fun i hi ↦ by
          have hi' := Finset.mem_range.mp hi
          have h1 : (i : ℝ) ≤ M ∧ (i : ℝ) < N :=
            ⟨Nat.cast_le.mpr (hi'.le.trans hℓM), Nat.cast_lt.mpr (hi'.trans_le (hℓM.trans hMN))⟩
          rw [show ((M : ℝ) / N) * (1 - (i : ℝ) / M) = ((M : ℝ) - i) / N by
            field_simp [hM_pos.ne', hN_pos.ne']]
          exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith))

/-- Fact 3.5, relative-error form:
`\binom{N - \ell}{M - \ell} / \binom{N}{M} / (M / N)^\ell - 1 = O(\ell^2 / N)`. -/
theorem choose_sub_div_choose_div_pow_sub_one_isBigO {M ℓ : ℕ → ℕ}
    (hM : ∃ c₁ > (0 : ℝ), ∀ᶠ (N : ℕ) in atTop, c₁ * (N : ℝ) ≤ (M N : ℝ) ∧ M N ≤ N)
    (hℓ : (fun N ↦ ((ℓ N : ℝ) ^ 2)) =o[atTop] (fun N : ℕ ↦ (N : ℝ))) :
    (fun N ↦ (((N - ℓ N).choose (M N - ℓ N) : ℝ) / (N.choose (M N) : ℝ)) /
        ((M N : ℝ) / N) ^ (ℓ N) - 1) =O[atTop]
      (fun N ↦ (ℓ N : ℝ) ^ 2 / N) := by
  obtain ⟨c₁, hc₁, hM_ev⟩ := hM
  refine Asymptotics.isBigO_iff.mpr ⟨(2 * c₁)⁻¹, ?_⟩
  filter_upwards [hM_ev, hℓ.bound (sq_pos_of_pos hc₁), eventually_ge_atTop 1] with N hMN hℓN hN1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hM_pos : (0 : ℝ) < M N := lt_of_lt_of_le (mul_pos hc₁ hN_pos) hMN.1
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (ℓ N : ℝ)),
    abs_of_nonneg hN_pos.le] at hℓN
  have hℓ_le_M : ℓ N ≤ M N := by
    have hsq : ((ℓ N : ℝ)) ^ 2 ≤ (M N : ℝ) ^ 2 := hℓN.trans <|
      (mul_le_mul_of_nonneg_left (le_self_pow₀ (Nat.one_le_cast.mpr hN1) two_ne_zero)
        (sq_nonneg c₁)).trans ((mul_pow _ _ 2).symm.trans_le
        (pow_le_pow_left₀ (by positivity) hMN.1 2))
    exact_mod_cast le_of_sq_le_sq hsq hM_pos.le
  have hp_pos : 0 < ((M N : ℝ) / N) ^ (ℓ N) := by positivity
  have hdiv_up : (((N - ℓ N).choose (M N - ℓ N) : ℝ) / (N.choose (M N) : ℝ)) /
      ((M N : ℝ) / N) ^ (ℓ N) - 1 ≤ 0 :=
    sub_nonpos.mpr ((div_le_one hp_pos).mpr (choose_sub_div_choose_le_pow hℓ_le_M hMN.2))
  have hdiv_lo : -((ℓ N : ℝ) ^ 2 / (2 * (M N : ℝ))) ≤
      (((N - ℓ N).choose (M N - ℓ N) : ℝ) / (N.choose (M N) : ℝ)) /
        ((M N : ℝ) / N) ^ (ℓ N) - 1 := by
    have hlo := pow_mul_one_sub_le_choose_sub_div_choose (by exact_mod_cast hM_pos) hℓ_le_M hMN.2
    rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hp_pos]
    linarith [mul_comm (((M N : ℝ) / N) ^ (ℓ N)) (1 - (ℓ N : ℝ) ^ 2 / (2 * (M N : ℝ)))]
  have habs := abs_le.mpr ⟨hdiv_lo, hdiv_up.trans (div_nonneg (sq_nonneg _) (by positivity))⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hN_pos.le)]
  exact habs.trans ((div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left hMN.1 zero_le_two)).trans_eq (by ring))

/-- Fact 3.5:
`\binom{N - \ell}{M - \ell} / \binom{N}{M} - (M / N)^\ell = O((M / N)^\ell \cdot \ell^2 / N)`. -/
theorem choose_sub_div_choose_isBigO {M ℓ : ℕ → ℕ}
    (hM : ∃ c₁ > (0 : ℝ), ∀ᶠ (N : ℕ) in atTop, c₁ * (N : ℝ) ≤ (M N : ℝ) ∧ M N ≤ N)
    (hℓ : (fun N ↦ ((ℓ N : ℝ) ^ 2)) =o[atTop] (fun N : ℕ ↦ (N : ℝ))) :
    (fun N ↦ (((N - ℓ N).choose (M N - ℓ N) : ℝ) / (N.choose (M N) : ℝ)) -
        ((M N : ℝ) / N) ^ (ℓ N)) =O[atTop]
      (fun N ↦ ((M N : ℝ) / N) ^ (ℓ N) * ((ℓ N : ℝ) ^ 2 / N)) := by
  have hmul := (Asymptotics.isBigO_refl (fun N : ℕ ↦ ((M N : ℝ) / N) ^ (ℓ N)) atTop).mul
    (choose_sub_div_choose_div_pow_sub_one_isBigO hM hℓ)
  obtain ⟨c₁, hc₁, hM_ev⟩ := hM
  refine hmul.congr' ?_ EventuallyEq.rfl
  filter_upwards [hM_ev, eventually_ge_atTop 1] with N hMN hN1
  have := lt_of_lt_of_le (mul_pos hc₁ (Nat.cast_pos.mpr hN1)) hMN.1
  field_simp [(pow_pos (div_pos this (Nat.cast_pos.mpr hN1)) (ℓ N)).ne']

end FactRatio

end Papers.arxiv_2112_14197
