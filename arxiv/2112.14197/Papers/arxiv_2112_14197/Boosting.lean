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
public import Papers.arxiv_2112_14197.StarsAndBars
public import Papers.arxiv_2112_14197.Equivalence
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Moments.Variance

/-!
# Boosting Lemma and Single-Variable Variant

Formalization of Section 3.3 (Lemma 3.4 `\label{k2k+1}` and Remark 3.6 `\label{simpler}`) of
Dudek–Grytczuk–Ruciński, *Long twins in random words* (`arXiv:2112.14197v3`), under standard Lean
axioms.

In the Round-2 Chebyshev concentration (`boosting_round2_uniform`), `s`-providers are summed over
`1 ≤ s ≤ ⌊√(log n)⌋`, ensuring `κ ^ s ≥ n ^ (-o(1))` and `Var(X_s) = o((γ E X_s)^2 / log n)`
uniformly across `1 ≤ s ≤ ⌊√(log n)⌋`, `sum_mul_pow_eq` uses the repaired `(1 - κ)` factor, and
`sum_castSucc_of_sum_add` / `sum_add_of_sum_castSucc` convert between `(k + 1)`-letter count sums
and Phase-1 `k`-letter prefix sums.
-/

public section

namespace Papers.arxiv_2112_14197

open Finset Filter MeasureTheory
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Geometric Series Sum Identity -/

section SeriesIdentity

/-- Exact partial sum identity `\sum_{s=1}^p s \kappa^s = \frac{\kappa}{(1-\kappa)^2} -
\frac{(1 + (1-\kappa) p) \kappa^{p+1}}{(1-\kappa)^2}` for `\kappa \ne 1`. -/
theorem sum_mul_pow_eq {κ : ℝ} (hκ : κ ≠ 1) :
    ∀ p : ℕ, ∑ s ∈ Finset.Icc 1 p, (s : ℝ) * κ ^ s =
      κ / (1 - κ) ^ 2 - (1 + (1 - κ) * (p : ℝ)) * κ ^ (p + 1) / (1 - κ) ^ 2
  | 0 => by simp
  | p + 1 => by
    have h1 : 1 - κ ≠ 0 := sub_ne_zero.mpr hκ.symm
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos p), sum_mul_pow_eq hκ p]
    push_cast; field_simp [h1]; ring

private lemma nat_succ_le_two_pow : ∀ p : ℕ, p + 1 ≤ 2 ^ p
  | 0 => by decide
  | p + 1 => by
    have := nat_succ_le_two_pow p; have := Nat.one_le_two_pow (n := p)
    rw [pow_succ']; omega

/-- Weighted geometric tail bound: for `0 < κ ≤ 1 / 4`,
`(1 - κ) * ∑ s ∈ Icc 1 p, s * κ ^ s ≥ (κ / (1 - κ)) * (1 - 1 / (p + 1))`. -/
theorem one_sub_mul_sum_mul_pow_ge {κ : ℝ} (hκ0 : 0 < κ) (hκ4 : κ ≤ 1 / 4) (p : ℕ) :
    κ / (1 - κ) * (1 - 1 / ((p : ℝ) + 1)) ≤
      (1 - κ) * ∑ s ∈ Finset.Icc 1 p, (s : ℝ) * κ ^ s := by
  have h1 : 1 - κ ≠ 0 := by linarith
  have h1pos : 0 < 1 - κ := by linarith
  have hs := sum_mul_pow_eq (by linarith : κ ≠ 1) p
  have h1s : (1 - κ) * (κ / (1 - κ) ^ 2) = κ / (1 - κ) := by field_simp [h1]
  have h2s : (1 - κ) * ((1 + (1 - κ) * (p : ℝ)) * κ ^ (p + 1) / (1 - κ) ^ 2) =
      (1 + (1 - κ) * (p : ℝ)) * κ ^ (p + 1) / (1 - κ) := by field_simp [h1]
  conv_rhs => rw [hs, mul_sub, h1s, h2s]
  have hp2 : (p : ℝ) + 1 ≤ (2 : ℝ) ^ p := by exact_mod_cast nat_succ_le_two_pow p
  have hpow : κ ^ p ≤ (1 / 4 : ℝ) ^ p := pow_le_pow_left₀ hκ0.le hκ4 p
  have hnum1 : 1 + (1 - κ) * (p : ℝ) ≤ (2 : ℝ) ^ p :=
    le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) p]) hp2
  have hnum2 : (1 + (1 - κ) * (p : ℝ)) * κ ^ (p + 1) ≤ κ / ((p : ℝ) + 1) := by
    calc (1 + (1 - κ) * (p : ℝ)) * κ ^ (p + 1)
        = (1 + (1 - κ) * (p : ℝ)) * κ ^ p * κ := by rw [pow_succ]; ring
      _ ≤ (2 : ℝ) ^ p * (1 / 4 : ℝ) ^ p * κ := by gcongr
      _ = κ * (1 / 2 : ℝ) ^ p := by
          rw [← mul_pow, show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num]; ring
      _ ≤ κ * (1 / ((p : ℝ) + 1)) := by
          gcongr; simpa only [one_div, inv_pow] using inv_anti₀ (by positivity) hp2
      _ = κ / ((p : ℝ) + 1) := mul_one_div _ _
  have htail := div_le_div_of_nonneg_right hnum2 h1pos.le
  rw [div_div, mul_comm ((p : ℝ) + 1) (1 - κ), ← div_div] at htail
  linarith only [htail, show (1 + (1 - κ) * (p : ℝ)) * κ ^ (p + 1) / (1 - κ) =
    (1 + (p : ℝ) * (1 - κ)) * κ ^ (p + 1) / (1 - κ) by ring,
    show κ / (1 - κ) * (1 - 1 / ((p : ℝ) + 1)) =
      κ / (1 - κ) - κ / (1 - κ) / ((p : ℝ) + 1) by ring]

end SeriesIdentity

/-! ### 2. Tail Bounds, Symmetric Chebyshev Concentration, and Two-Round Transfer -/

section ConcentrationHelpers

/-- Extract the Phase-1 `k`-letter prefix sum `∑ c : Fin k, M c.castSucc = n` from the
`(k + 1)`-letter count sum `∑ c : Fin (k + 1), M c = n + M (Fin.last k)`. -/
lemma sum_castSucc_of_sum_add {n k : ℕ} (M : Fin (k + 1) → ℕ)
    (hsum : ∑ c : Fin (k + 1), M c = n + M (Fin.last k)) :
    ∑ c : Fin k, M c.castSucc = n := by
  have hsp := Fin.sum_univ_castSucc M; rw [hsum] at hsp; omega

/-- Recover the `(k + 1)`-letter count sum `∑ c : Fin (k + 1), M c = n + M (Fin.last k)` from
the Phase-1 `k`-letter prefix sum `∑ c : Fin k, M c.castSucc = n`. -/
lemma sum_add_of_sum_castSucc {n k : ℕ} (M : Fin (k + 1) → ℕ)
    (hsum : ∑ c : Fin k, M c.castSucc = n) :
    ∑ c : Fin (k + 1), M c = n + M (Fin.last k) := by
  rw [Fin.sum_univ_castSucc, hsum]

private lemma abs_binTailProb_sub_pow_le {N M l : ℕ} (hM : 0 < M) (hlM : l ≤ M)
    (hMN : M ≤ N) :
    |binTailProb N M l - ((M : ℝ) / N) ^ l| ≤ ((M : ℝ) / N) ^ l * ((l : ℝ) ^ 2 / (2 * M)) := by
  rw [binTailProb_of_le hlM]
  have hlo := pow_mul_one_sub_le_choose_sub_div_choose hM hlM hMN
  have hhi := choose_sub_div_choose_le_pow hlM hMN
  rw [abs_le]; constructor <;> linarith

private noncomputable def countRV {N m₀ : ℕ} (E : Fin m₀ → Set (Finset (Fin N)))
    (A : Finset (Fin N)) : ℝ :=
  ∑ ℓ : Fin m₀, Set.indicator (E ℓ) 1 A

private lemma countRV_chebyshev {N n m₀ : ℕ} (hn : n ≤ N) (hm₀ : 0 < m₀)
    (E : Fin m₀ → Set (Finset (Fin N))) {p₁ p₂ γ : ℝ} (hp₁ : 0 < p₁) (hγ : 0 < γ)
    (h1 : ∀ ℓ : Fin m₀,
      (Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)).real (E ℓ) =
        p₁)
    (h2 : ∀ ℓ₁ ℓ₂ : Fin m₀, ℓ₁ ≠ ℓ₂ →
      (Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)).real
        (E ℓ₁ ∩ E ℓ₂) = p₂) :
    (Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)).real
        {A | countRV E A < (1 - γ) * ((m₀ : ℝ) * p₁)} ≤
      (1 / ((m₀ : ℝ) * p₁) + |p₂ - p₁ ^ 2| / p₁ ^ 2) / γ ^ 2 := by
  let μ := Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOfFinset_powersetCard hn
  let ind (ℓ : Fin m₀) : Finset (Fin N) → ℝ := Set.indicator (E ℓ) 1
  have hind_lp : ∀ ℓ : Fin m₀, MemLp (ind ℓ) 2 μ := fun ℓ ↦
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (Eventually.of_forall fun A ↦
      by dsimp only [ind]; by_cases hA : A ∈ E ℓ <;> simp [hA])
  have hX_lp : MemLp (countRV E) 2 μ :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable m₀ (Eventually.of_forall fun A ↦ by
      dsimp only [countRV]; rw [Real.norm_eq_abs]; refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun ℓ _ ↦ ?_).trans_eq (by simp)
      by_cases hA : A ∈ E ℓ <;> simp [hA])
  have hind_int : ∀ ℓ : Fin m₀, ∫ A, ind ℓ A ∂μ = p₁ := fun ℓ ↦ by
    rw [integral_indicator_one MeasurableSet.of_discrete]; exact h1 ℓ
  have hX_int : ∫ A, countRV E A ∂μ = (m₀ : ℝ) * p₁ := by
    change ∫ A, ∑ ℓ : Fin m₀, ind ℓ A ∂μ = (m₀ : ℝ) * p₁
    rw [integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]; simp [hind_int]
  have hvar_le : Var[countRV E; μ] ≤ (m₀ : ℝ) * p₁ + (m₀ : ℝ) ^ 2 * |p₂ - p₁ ^ 2| := by
    have hfun : countRV E = fun A ↦ ∑ ℓ : Fin m₀, ind ℓ A := rfl
    rw [hfun, ProbabilityTheory.variance_fun_sum hind_lp]
    have hcov_le : ∀ ℓ₁ ℓ₂ : Fin m₀,
        cov[ind ℓ₁, ind ℓ₂; μ] ≤ (if ℓ₁ = ℓ₂ then p₁ else 0) + |p₂ - p₁ ^ 2| := fun ℓ₁ ℓ₂ ↦ by
      rw [ProbabilityTheory.covariance_eq_sub (hind_lp ℓ₁) (hind_lp ℓ₂),
        hind_int ℓ₁, hind_int ℓ₂]
      by_cases hℓ : ℓ₁ = ℓ₂
      · subst hℓ
        have hsq : ind ℓ₁ * ind ℓ₁ = ind ℓ₁ := by
          ext A; dsimp only [Pi.mul_apply, ind]; by_cases hA : A ∈ E ℓ₁ <;> simp [hA]
        rw [hsq, hind_int ℓ₁, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        linarith only [sq_nonneg p₁, abs_nonneg (p₂ - p₁ ^ 2)]
      · have hinter : ind ℓ₁ * ind ℓ₂ = Set.indicator (E ℓ₁ ∩ E ℓ₂) 1 := by
          ext A; dsimp only [Pi.mul_apply, ind]
          by_cases hA1 : A ∈ E ℓ₁ <;> by_cases hA2 : A ∈ E ℓ₂ <;> simp [hA1, hA2]
        rw [hinter, integral_indicator_one MeasurableSet.of_discrete, h2 ℓ₁ ℓ₂ hℓ,
          ite_eq_right_iff.mpr fun h ↦ absurd h hℓ, zero_add, ← pow_two]
        exact le_abs_self _
    refine (Finset.sum_le_sum fun ℓ₁ _ ↦ Finset.sum_le_sum fun ℓ₂ _ ↦ hcov_le ℓ₁ ℓ₂).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀
  have hsub : {A : Finset (Fin N) | countRV E A < (1 - γ) * ((m₀ : ℝ) * p₁)} ⊆
      {A | γ * ((m₀ : ℝ) * p₁) ≤ |countRV E A - ∫ B, countRV E B ∂μ|} := fun A hA ↦ by
    rw [Set.mem_ofPred_eq] at hA ⊢; rw [hX_int]
    exact (by linarith : γ * ((m₀ : ℝ) * p₁) < (m₀ : ℝ) * p₁ - countRV E A).le.trans
      (neg_sub (countRV E A) ((m₀ : ℝ) * p₁) ▸ neg_le_abs _)
  have hcheb : μ.real {A | γ * ((m₀ : ℝ) * p₁) ≤ |countRV E A - ∫ B, countRV E B ∂μ|} ≤
      Var[countRV E; μ] / (γ * ((m₀ : ℝ) * p₁)) ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _))
      (ProbabilityTheory.meas_ge_le_variance_div_sq hX_lp (c := γ * ((m₀ : ℝ) * p₁))
        (by positivity))
  refine (measureReal_mono hsub).trans (hcheb.trans ?_)
  calc Var[countRV E; μ] / (γ * ((m₀ : ℝ) * p₁)) ^ 2
      ≤ ((m₀ : ℝ) * p₁ + (m₀ : ℝ) ^ 2 * |p₂ - p₁ ^ 2|) / (γ * ((m₀ : ℝ) * p₁)) ^ 2 :=
        div_le_div_of_nonneg_right hvar_le (sq_nonneg _)
    _ = (1 / ((m₀ : ℝ) * p₁) + |p₂ - p₁ ^ 2| / p₁ ^ 2) / γ ^ 2 := by
        field_simp [hγ.ne', hm₀_pos.ne', hp₁.ne']

private lemma uniformOfFinset_powersetCard_compl_zero {N n : ℕ} (hn : n ≤ N) :
    (Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)).real
      (((Finset.univ : Finset (Fin N)).powersetCard n : Set _)ᶜ) = 0 := by
  let S := (Finset.univ : Finset (Fin N)).powersetCard n
  let μ := Measure.uniformOfFinset S
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOfFinset_powersetCard hn
  have hfull : μ (S : Set _) = 1 := by
    rw [show μ = Measure.uniformOfFinset S from rfl, Measure.uniformOfFinset_apply]
    have hne : (S.card : ℝ≥0∞) ≠ 0 := by
      rw [show S = Finset.univ.powersetCard n from rfl, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
    have hcard : S.filter (fun x ↦ x ∈ (S : Set _)) = S := by ext x; simp
    refine (congrArg (fun k : ℕ ↦ (k : ℝ≥0∞) / S.card) ?_).trans
      (ENNReal.div_self hne (ENNReal.natCast_ne_top _))
    convert congrArg Finset.card hcard
  have hsum1 := probReal_add_probReal_compl (μ := μ)
    (MeasurableSet.of_discrete (s := (S : Set _)))
  have hfullR : μ.real (S : Set _) = 1 := by rw [measureReal_def, hfull, ENNReal.toReal_one]
  linarith only [hsum1, hfullR]

private lemma twoRound_lower_bound {N n k : ℕ} (M : Fin (k + 1) → ℕ)
    (hsum : ∑ c : Fin (k + 1), M c = N) (hm : n = N - M (Fin.last k))
    (hsum' : ∑ c : Fin k, M c.castSucc = n)
    (E : Set (Fin N → Fin (k + 1))) (E' : Set (Fin n → Fin k)) {δ₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (hE' : 1 - δ₁ ≤ (fixedCountWordMeasure (fun c ↦ M c.castSucc) hsum').real E')
    (hstep : ∀ v ∈ E', 1 - δ₂ ≤
      (Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)).real
        {A : Finset (Fin N) | insertLastLetterWord A v ∈ E}) :
    1 - (δ₁ + δ₂) ≤ (fixedCountWordMeasure M hsum).real E := by
  subst hm
  let m := N - M (Fin.last k)
  let μA := Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard m)
  let μV := fixedCountWordMeasure (fun c ↦ M c.castSucc) hsum'
  have hprobA := isProbabilityMeasure_uniformOfFinset_powersetCard (Nat.sub_le N (M (Fin.last k)))
  have hprobV := isProbabilityMeasure_fixedCountWordMeasure (fun c ↦ M c.castSucc) hsum'
  have hprobM := isProbabilityMeasure_fixedCountWordMeasure M hsum
  have htwo := fixedCountWordMeasure_eq_twoRound M hsum
  change fixedCountWordMeasure M hsum = (μA.prod μV).map (fun p ↦ insertLastLetterWord p.1 p.2)
    at htwo
  let B₁ : Set (Finset (Fin N) × (Fin m → Fin k)) := Set.univ ×ˢ E'ᶜ
  let B₂ : Set (Finset (Fin N) × (Fin m → Fin k)) :=
    {p | p.2 ∈ E' ∧ insertLastLetterWord p.1 p.2 ∉ E}
  have hcompl_sub : (fun p : Finset (Fin N) × (Fin m → Fin k) ↦
      insertLastLetterWord p.1 p.2) ⁻¹' Eᶜ ⊆ B₁ ∪ B₂ := by
    rintro ⟨A, v⟩ hAv
    by_cases hv : v ∈ E'
    · exact Or.inr ⟨hv, hAv⟩
    · exact Or.inl ⟨Set.mem_univ A, hv⟩
  have hB₁_le : (μA.prod μV).real B₁ ≤ δ₁ := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]
    linarith only [hE',
      probReal_add_probReal_compl (μ := μV) (MeasurableSet.of_discrete (s := E'))]
  have hB₂_le : (μA.prod μV).real B₂ ≤ δ₂ := by
    rw [measureReal_def, Measure.prod_apply_symm (MeasurableSet.of_discrete (s := B₂))]
    refine ENNReal.toReal_le_of_le_ofReal hδ₂ (le_trans
      (lintegral_mono (g := fun _ ↦ ENNReal.ofReal δ₂) fun v ↦ ?_) (by simp))
    by_cases hv : v ∈ E'
    · have hpre : (fun A ↦ (A, v)) ⁻¹' B₂ = {A | insertLastLetterWord A v ∈ E}ᶜ := by
        ext A; simp [B₂, hv]
      rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top μA _), ← measureReal_def]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith only [hstep v hv, probReal_add_probReal_compl (μ := μA)
        (MeasurableSet.of_discrete (s := {A | insertLastLetterWord A v ∈ E}))]
    · have hpre : (fun A ↦ (A, v)) ⁻¹' B₂ = ∅ := by ext A; simp [B₂, hv]
      simp [hpre]
  have hcompl_le : (fixedCountWordMeasure M hsum).real Eᶜ ≤ δ₁ + δ₂ := by
    rw [measureReal_def, htwo, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      ← measureReal_def]
    exact (measureReal_mono hcompl_sub).trans
      ((measureReal_union_le B₁ B₂).trans (add_le_add hB₁_le hB₂_le))
  linarith only [hcompl_le, probReal_add_probReal_compl (μ := fixedCountWordMeasure M hsum)
    (MeasurableSet.of_discrete (s := E))]

private lemma seq_boosting_from_uniform {r k : ℕ} (c : ℝ)
    (M : ℕ → Fin (k + 1) → ℕ) (hsum : ∀ n, ∑ c : Fin k, M n c.castSucc = n)
    (hM : (fun n ↦ (M n (Fin.last k) : ℝ) - (n : ℝ) / k) =O[atTop] (fun n ↦ Real.sqrt n))
    (lam : ℕ → ℝ) (hlam : ∀ᶠ n in atTop, 0 < lam n)
    (hW' : Tendsto (fun n ↦ (fixedCountWordMeasure (fun c ↦ M n c.castSucc) (hsum n)).real
      {W' | lam n * n ≤ (maxTwinLen r W' : ℝ)}) atTop (𝓝 1))
    (h_unif : ∀ {C₁ ε δ : ℝ}, 0 < C₁ → 0 < ε → 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (M₀ : Fin (k + 1) → ℕ) (hsum₀ : ∑ c : Fin (k + 1), M₀ c = n + M₀ (Fin.last k)),
        |(M₀ (Fin.last k) : ℝ) - (n : ℝ) / k| ≤ C₁ * Real.sqrt n →
        ∀ lam₀ : ℝ, 0 < lam₀ →
          1 - δ / 2 ≤ (fixedCountWordMeasure (fun c ↦ M₀ c.castSucc)
            (sum_castSucc_of_sum_add M₀ hsum₀)).real
              {W' | lam₀ * n ≤ (maxTwinLen r W' : ℝ)} →
          1 - δ ≤ (fixedCountWordMeasure M₀ hsum₀).real
            {W | c * (lam₀ * k / (k + 1)) * ((n + M₀ (Fin.last k) : ℕ) : ℝ) * (1 - ε) ≤
              (maxTwinLen r W : ℝ)}) :
    ∃ η : ℕ → ℝ, η =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      Tendsto (fun n ↦ (fixedCountWordMeasure (M n)
        (sum_add_of_sum_castSucc (M n) (hsum n))).real
          {W | c * (lam n * k / (k + 1)) * ((n + M n (Fin.last k) : ℕ) : ℝ) * (1 - η n) ≤
            (maxTwinLen r W : ℝ)}) atTop (𝓝 1) := by
  classical
  obtain ⟨C₀, hM_ev⟩ := hM.bound
  let C₁ : ℝ := max C₀ 1
  have hM_dev : ∀ᶠ n in atTop, |(M n (Fin.last k) : ℝ) - (n : ℝ) / k| ≤ C₁ * Real.sqrt n := by
    filter_upwards [hM_ev] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg n)] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg n))
  have h_ev : ∀ ε > 0, ∀ δ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      1 - δ ≤ (fixedCountWordMeasure (M n) (sum_add_of_sum_castSucc (M n) (hsum n))).real
        {W | c * (lam n * k / (k + 1)) * ((n + M n (Fin.last k) : ℕ) : ℝ) * (1 - ε) ≤
          (maxTwinLen r W : ℝ)} := fun ε hε δ hδ ↦ by
    obtain ⟨n₀, hn₀⟩ := h_unif (lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)) hε hδ
    obtain ⟨N_w, hN_w⟩ := Metric.tendsto_atTop.mp hW' (δ / 2) (half_pos hδ)
    refine eventually_atTop.mp ?_
    filter_upwards [eventually_ge_atTop n₀, hM_dev, hlam, eventually_ge_atTop N_w] with
      n hn hdev hln hnw
    have := (abs_lt.mp (Real.dist_eq _ _ ▸ hN_w n hnw)).1
    exact hn₀ n hn (M n) (sum_add_of_sum_castSucc (M n) (hsum n)) hdev (lam n) hln (by linarith)
  let thr (m : ℕ) : ℕ :=
    (h_ev (1 / ((m : ℝ) + 1)) (by positivity) (1 / ((m : ℝ) + 1)) (by positivity)).choose
  have hthr : ∀ m n, thr m ≤ n →
      1 - 1 / ((m : ℝ) + 1) ≤ (fixedCountWordMeasure (M n)
        (sum_add_of_sum_castSucc (M n) (hsum n))).real
          {W | c * (lam n * k / (k + 1)) * ((n + M n (Fin.last k) : ℕ) : ℝ) *
            (1 - 1 / ((m : ℝ) + 1)) ≤ (maxTwinLen r W : ℝ)} :=
    fun m ↦ (h_ev (1 / ((m : ℝ) + 1)) (by positivity) (1 / ((m : ℝ) + 1))
      (by positivity)).choose_spec
  let T : ℕ → ℕ := Nat.rec (thr 0) fun m prev ↦ max (prev + 1) (thr (m + 1))
  have hT_succ : ∀ m, T m < T (m + 1) :=
    fun m ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hT_mono : Monotone T := monotone_nat_of_le_succ fun m ↦ (hT_succ m).le
  have hm_le_T : ∀ m, m ≤ T m := by
    intro m; induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hT_succ m))
  have hthr_le_T : ∀ m, thr m ≤ T m :=
    fun m ↦ by cases m with | zero => exact le_rfl | succ _ => exact le_max_right _ _
  let idx (n : ℕ) : ℕ := @Nat.findGreatest (fun m ↦ T m ≤ n) (fun m ↦ Nat.decLe (T m) n) n
  let η (n : ℕ) : ℝ := @ite ℝ (T 0 ≤ n) (Nat.decLe (T 0) n) (1 / ((idx n : ℝ) + 1)) 1
  have hη_spec : ∀ m n, T m ≤ n → 0 < η n ∧ η n ≤ 1 / ((m : ℝ) + 1) ∧
      1 - 1 / ((m : ℝ) + 1) ≤ (fixedCountWordMeasure (M n)
        (sum_add_of_sum_castSucc (M n) (hsum n))).real
          {W | c * (lam n * k / (k + 1)) * ((n + M n (Fin.last k) : ℕ) : ℝ) * (1 - η n) ≤
            (maxTwinLen r W : ℝ)} := fun m n hn ↦ by
    have hT0 : T 0 ≤ n := (hT_mono (Nat.zero_le m)).trans hn
    have hidx_ge : m ≤ idx n :=
      Nat.le_findGreatest (P := fun j ↦ T j ≤ n) ((hm_le_T m).trans hn) hn
    have hT_idx : T (idx n) ≤ n :=
      Nat.findGreatest_spec (P := fun j ↦ T j ≤ n) (Nat.zero_le n) hT0
    have hη_eq : η n = 1 / ((idx n : ℝ) + 1) := by
      dsimp only [η]; split_ifs; rfl
    have hprob_idx := hthr (idx n) n ((hthr_le_T (idx n)).trans hT_idx)
    rw [← hη_eq] at hprob_idx
    exact ⟨by rw [hη_eq]; positivity, by rw [hη_eq]; gcongr,
      by linarith [show 1 / ((idx n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) by gcongr]⟩
  have hprob : ∀ n, IsProbabilityMeasure
      (fixedCountWordMeasure (M n) (sum_add_of_sum_castSucc (M n) (hsum n))) :=
    fun n ↦ isProbabilityMeasure_fixedCountWordMeasure _ _
  refine ⟨η, Asymptotics.isLittleO_iff.mpr fun s hs ↦ ?_, Metric.tendsto_atTop.mpr fun s hs ↦ ?_⟩
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hs
    refine eventually_atTop.mpr ⟨T m, fun n hn ↦ ?_⟩
    obtain ⟨hη0, hηm, _⟩ := hη_spec m n hn
    rw [Real.norm_eq_abs, abs_of_pos hη0, norm_one, mul_one]; exact hηm.trans hm.le
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hs
    refine ⟨T m, fun n hn ↦ ?_⟩
    obtain ⟨_, _, hprob_ge⟩ := hη_spec m n hn
    have hle1 : (fixedCountWordMeasure (M n) (sum_add_of_sum_castSucc (M n) (hsum n))).real
        {W | c * (lam n * k / (k + 1)) * ((n + M n (Fin.last k) : ℕ) : ℝ) * (1 - η n) ≤
          (maxTwinLen r W : ℝ)} ≤ 1 := measureReal_le_one
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hprob_ge, hle1, hm]

end ConcentrationHelpers

/-! ### 3. Asymptotics, Fixed-Count Bounds, and Shared Two-Round Transfer -/

section SharedBounds

private noncomputable def sCap (n : ℕ) : ℕ := Nat.floor (Real.sqrt (Real.log n))

private lemma eventually_log_ge (L : ℝ) : ∀ᶠ n : ℕ in atTop, L ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop L

private lemma eventually_mul_log_pow_le_sqrt4 (m : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (Real.log n) ^ m ≤ Real.sqrt (Real.sqrt n) := by
  let M : ℝ := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ho : (fun x : ℝ ↦ (Real.log x) ^ (m : ℝ)) =o[atTop] fun x ↦ x ^ (1 / 4 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop (m : ℝ) (by norm_num)
  filter_upwards [(ho.comp_tendsto tendsto_natCast_atTop_atTop).bound (inv_pos.mpr hM),
    eventually_ge_atTop 1] with n hn hn1
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
  have hrp : (n : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt n) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
  dsimp only [Function.comp_def] at hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.rpow_natCast, hrp] at hn
  calc C * (Real.log n) ^ m ≤ M * (Real.log n) ^ m :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hlog0 m)
    _ ≤ M * (M⁻¹ * Real.sqrt (Real.sqrt n)) := mul_le_mul_of_nonneg_left hn hM.le
    _ = Real.sqrt (Real.sqrt n) := by field_simp [hM.ne']

private lemma sqrt4_le_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (Real.sqrt n) ≤ Real.sqrt n := by
  have h1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
  exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith only [h1])

private lemma sqrt_le_nat {n : ℕ} (hn : 1 ≤ n) : Real.sqrt n ≤ n := by
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith only [hnR])

private lemma one_sub_mul_le_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * t ≤ (1 - t) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := one_sub_mul_le_pow ht0 ht1 m
    have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ht1)
    rw [← pow_succ] at hmul
    exact (by push_cast; nlinarith only [sq_nonneg t,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) ht0] :
      1 - ((m + 1 : ℕ) : ℝ) * t ≤ (1 - (m : ℝ) * t) * (1 - t)).trans hmul

private lemma one_add_pow_le_two {t : ℝ} {m : ℕ} (ht0 : 0 ≤ t) (hm : (m : ℝ) * t ≤ 1 / 2) :
    (1 + t) ^ m ≤ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · norm_num
  · have ht2 : t ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos; nlinarith only [this, ht0, hm]
    have hinv : 1 + t ≤ (1 - t)⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ (by linarith)).mpr (by nlinarith only [sq_nonneg t])
    calc (1 + t) ^ m ≤ ((1 - t)⁻¹) ^ m := pow_le_pow_left₀ (by linarith) hinv m
      _ = ((1 - t) ^ m)⁻¹ := inv_pow _ _
      _ ≤ (1 - (m : ℝ) * t)⁻¹ := inv_anti₀ (by linarith) (one_sub_mul_le_pow ht0 (by linarith) m)
      _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = 2 := by norm_num

private lemma pow_sub_pow_le_mul_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∀ r : ℕ, b ^ r - a ^ r ≤ (r : ℝ) * (b - a)
  | 0 => by simp
  | r + 1 => by
    have ih := pow_sub_pow_le_mul_sub ha hab hb r
    have hbr : b ^ r ≤ 1 := pow_le_one₀ (ha.trans hab) hb
    have hdiff : 0 ≤ b ^ r - a ^ r := sub_nonneg.mpr (pow_le_pow_left₀ ha hab r)
    rw [show b ^ (r + 1) - a ^ (r + 1) = (b - a) * b ^ r + a * (b ^ r - a ^ r) by
      rw [pow_succ, pow_succ]; ring]
    push_cast; nlinarith only [ha, hab, hb, hbr, hdiff, ih, sub_nonneg.mpr hab]

private lemma deterministic_small_lam {r k n M' : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hN_big : 4 * r * (k + 1) ≤ n + M') {c lam ε : ℝ} (_hc0 : 0 ≤ c) (hc : c ≤ 3 / 2)
    (hlam0 : 0 < lam) (hlam_sm : lam ≤ 1 / (2 * (r : ℝ) * k)) (hε0 : 0 ≤ ε) (h1ε : ε < 1)
    (W : Fin (n + M') → Fin (k + 1)) :
    c * (lam * k / (k + 1)) * ((n + M' : ℕ) : ℝ) * (1 - ε) ≤ (maxTwinLen r W : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < r * (k + 1) := by positivity
  have hdet_nat : (n + M') / (r * (k + 1)) ≤ maxTwinLen r W :=
    (minMaxTwinLen_ge_div (n := n + M') (by omega) (by omega)).trans
      (le_maxTwinLen (by omega) ((minMaxTwinLen_le_iff (by omega) (by omega)).mp le_rfl W))
  have hdiv_lt : ((n + M' : ℕ) : ℝ) / (r * (k + 1)) - 1 ≤ (maxTwinLen r W : ℝ) := by
    have hmod : (((n + M') / (r * (k + 1)) : ℕ) : ℝ) * (r * (k + 1)) +
        (((n + M') % (r * (k + 1)) : ℕ) : ℝ) = ((n + M' : ℕ) : ℝ) := by
      exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod (n + M') (r * (k + 1)))
    have hrem : (((n + M') % (r * (k + 1)) : ℕ) : ℝ) < r * (k + 1) := by
      exact_mod_cast Nat.mod_lt (n + M') (by positivity)
    have hnat : ((n + M' : ℕ) : ℝ) / (r * (k + 1)) - 1 <
        (((n + M') / (r * (k + 1)) : ℕ) : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]; linarith
    exact hnat.le.trans (by exact_mod_cast hdet_nat)
  have hfac2 : lam * k / (k + 1) ≤ 1 / (2 * r * (k + 1)) := by
    calc lam * k / (k + 1) ≤ (1 / (2 * r * k)) * k / (k + 1) := by gcongr
      _ = 1 / (2 * r * (k + 1)) := by field_simp [hk_pos.ne']
  have hprod_le : c * (lam * k / (k + 1)) * ((n + M' : ℕ) : ℝ) * (1 - ε) ≤
      (3 / 4) * ((n + M' : ℕ) : ℝ) / (r * (k + 1)) := by
    have : 0 ≤ lam * k / (k + 1) := by positivity
    have : 1 - ε ≤ 1 := by linarith
    have : 0 ≤ 1 - ε := by linarith
    calc c * (lam * k / (k + 1)) * ((n + M' : ℕ) : ℝ) * (1 - ε)
        ≤ (3 / 2) * (1 / (2 * r * (k + 1))) * ((n + M' : ℕ) : ℝ) * 1 := by gcongr
      _ = (3 / 4) * ((n + M' : ℕ) : ℝ) / (r * (k + 1)) := by field_simp; ring
  have hN_R : 4 * ((r : ℝ) * (k + 1)) ≤ ((n + M' : ℕ) : ℝ) := by
    exact_mod_cast (by nlinarith only [hN_big] : 4 * (r * (k + 1)) ≤ n + M')
  have hquarter : (1 : ℝ) ≤ (1 / 4) * ((n + M' : ℕ) : ℝ) / (r * (k + 1)) := by
    rw [le_div_iff₀ hd_pos]; linarith only [hN_R]
  have hsum_q : (3 / 4 : ℝ) * ((n + M' : ℕ) : ℝ) / (r * (k + 1)) +
      (1 / 4 : ℝ) * ((n + M' : ℕ) : ℝ) / (r * (k + 1)) =
      ((n + M' : ℕ) : ℝ) / (r * (k + 1)) := by ring
  linarith only [hprod_le, hdiv_lt, hquarter, hsum_q]

private lemma fixedCount_dev_bounds {k n M' : ℕ} (hk2 : 2 ≤ k) (hn_pos : 0 < n)
    {C₁ ε : ℝ} (hC₁ : 0 < C₁) (hε : 0 < ε) (hC_le : 4 * k * C₁ ≤ Real.sqrt n)
    (hCx_le : 4 * C₁ / ε ≤ Real.sqrt n)
    (hdev : |(M' : ℝ) - (n : ℝ) / k| ≤ C₁ * Real.sqrt n) :
    (n : ℝ) / (2 * k) ≤ M' ∧ 0 < M' ∧ (1 : ℝ) / (4 * k) ≤ (M' : ℝ) / (n + M' : ℕ) ∧
      (M' : ℝ) / (n + M' : ℕ) ≤ 1 / 2 ∧
      ((k : ℝ) / (k + 1)) * (n + M' : ℕ) * (1 - ε / 2) ≤ n ∧
      |(M' : ℝ) / (n + M' : ℕ) - 1 / (k + 1 : ℝ)| ≤ C₁ / Real.sqrt n := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hx_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have hn_sq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnR.le
  have hC1_le : C₁ * Real.sqrt n ≤ (n : ℝ) / (2 * k) :=
    calc C₁ * Real.sqrt n ≤ (Real.sqrt n / (4 * k)) * Real.sqrt n := by
          gcongr; rw [le_div_iff₀ (by positivity)]; linarith
      _ = (n : ℝ) / (4 * k) := by rw [div_mul_eq_mul_div, hn_sq]
      _ ≤ (n : ℝ) / (2 * k) := by gcongr; norm_num
  have hM'_lo : (n : ℝ) / (2 * k) ≤ M' := by
    have hdiff : (n : ℝ) / k - (n : ℝ) / (2 * k) = (n : ℝ) / (2 * k) := by ring
    linarith only [(abs_le.mp hdev).1, hC1_le, hdiff]
  have hM'_hi : (M' : ℝ) ≤ 3 / 4 * n := by
    have hle1 : (n : ℝ) / k + (n : ℝ) / (2 * k) ≤ 3 / 4 * n := by
      rw [show (n : ℝ) / k + (n : ℝ) / (2 * k) = (3 / (2 * k)) * n by ring]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)) hnR.le
    linarith [(abs_le.mp hdev).2]
  have hM'_pos : 0 < M' := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hM'_lo)
  have hN_le : ((n + M' : ℕ) : ℝ) ≤ 2 * n := by push_cast; linarith
  have hq_lo : (1 : ℝ) / (4 * k) ≤ (M' : ℝ) / (n + M' : ℕ) :=
    calc (1 : ℝ) / (4 * k) = ((n : ℝ) / (2 * k)) / (2 * n) := by
          field_simp [hk_pos.ne', hnR.ne']; norm_num
      _ ≤ (M' : ℝ) / (n + M' : ℕ) := div_le_div₀ (by positivity) hM'_lo (by positivity) hN_le
  have hq_hi : (M' : ℝ) / (n + M' : ℕ) ≤ 1 / 2 := by
    rw [Nat.cast_add, div_le_iff₀ (by positivity)]; linarith
  have hN_n_bound : ((k : ℝ) / (k + 1)) * (n + M' : ℕ) * (1 - ε / 2) ≤ n := by
    have hdiff : ((k : ℝ) / (k + 1)) * (n + M' : ℕ) - n ≤ C₁ * Real.sqrt n := by
      rw [show ((k : ℝ) / (k + 1)) * (n + M' : ℕ) - n =
          ((k : ℝ) / (k + 1)) * ((M' : ℝ) - (n : ℝ) / k) by
        push_cast; field_simp [hk_pos.ne']; ring]
      by_cases hsign : 0 ≤ (M' : ℝ) - (n : ℝ) / k
      · exact (mul_le_of_le_one_left hsign ((div_le_one (by positivity)).mpr (by linarith))).trans
          (abs_le.mp hdev).2
      · push Not at hsign
        exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsign.le).trans (by positivity)
    have h1 : C₁ * Real.sqrt n ≤ (ε / 4) * n := by
      rw [div_le_iff₀ hε] at hCx_le
      calc C₁ * Real.sqrt n ≤ (ε / 4 * Real.sqrt n) * Real.sqrt n := by gcongr; linarith
        _ = (ε / 4) * n := by rw [mul_assoc, hn_sq]
    have h2 : (2 / 3 : ℝ) * n ≤ (k : ℝ) / (k + 1) * (n + M' : ℕ) :=
      mul_le_mul (by rw [le_div_iff₀ (by positivity)]; linarith) (by push_cast; linarith)
        hnR.le (by positivity)
    have h3 : (ε / 4) * n ≤ (ε / 2) * ((k : ℝ) / (k + 1) * (n + M' : ℕ)) := by
      nlinarith only [h2, hε]
    linarith only [hdiff, h1, h3, show ((k : ℝ) / (k + 1)) * (n + M' : ℕ) * (1 - ε / 2) =
      ((k : ℝ) / (k + 1)) * (n + M' : ℕ) - (ε / 2) * (((k : ℝ) / (k + 1)) * (n + M' : ℕ)) by
      ring]
  have hq_prox : |(M' : ℝ) / (n + M' : ℕ) - 1 / (k + 1 : ℝ)| ≤ C₁ / Real.sqrt n := by
    have hsub : (M' : ℝ) / (n + M' : ℕ) - 1 / (k + 1 : ℝ) =
        ((k : ℝ) * ((M' : ℝ) - (n : ℝ) / k)) / ((k + 1 : ℝ) * (n + M' : ℕ)) := by
      push_cast; field_simp [hk_pos.ne', (by positivity : (n : ℝ) + M' ≠ 0)]; ring
    rw [hsub, abs_div, abs_mul, abs_of_pos hk_pos,
      abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ) * (n + M' : ℕ))]
    have h1 : (k : ℝ) * |(M' : ℝ) - (n : ℝ) / k| ≤ (k + 1 : ℝ) * (C₁ * Real.sqrt n) := by
      nlinarith only [abs_nonneg ((M' : ℝ) - (n : ℝ) / k), hdev]
    have h2 : (n : ℝ) ≤ (n + M' : ℕ) := by push_cast; linarith
    calc (k : ℝ) * |(M' : ℝ) - (n : ℝ) / k| / ((k + 1 : ℝ) * (n + M' : ℕ))
        ≤ (k + 1 : ℝ) * (C₁ * Real.sqrt n) / ((k + 1 : ℝ) * n) :=
          div_le_div₀ (by positivity) h1 (by positivity) (by gcongr)
      _ = C₁ / Real.sqrt n := by
          rw [mul_div_mul_left _ _ (by positivity), div_eq_div_iff hnR.ne' hx_pos.ne',
            mul_assoc, hn_sq, mul_comm]
  exact ⟨hM'_lo, hM'_pos, hq_lo, hq_hi, hN_n_bound, hq_prox⟩

private lemma scale_twin_lower {c m₀ k n N ε₁ ε maxT : ℝ}
    (hc0 : 0 ≤ c) (hm₀ : 0 ≤ m₀) (hn_pos : 0 < n) (hk_pos : 0 < k)
    (hN0 : 0 ≤ N) (hε₁ : ε₁ ≤ ε) (hε : ε < 1)
    (hN_n : k / (k + 1) * N * (1 - ε₁ / 2) ≤ n) (htot : c * m₀ * (1 - ε₁ / 2) ≤ maxT) :
    c * m₀ * (k / (k + 1)) * N / n * (1 - ε) ≤ maxT := by
  have h1e_le : 1 - ε ≤ (1 - ε₁ / 2) * (1 - ε₁ / 2) := by
    nlinarith only [sq_nonneg ε₁, hε₁]
  have hN_div : k / (k + 1) * N / n * (1 - ε) ≤ 1 - ε₁ / 2 := by
    have hmul : k / (k + 1) * N / n * (1 - ε) ≤
        k / (k + 1) * N / n * ((1 - ε₁ / 2) * (1 - ε₁ / 2)) := by gcongr
    refine hmul.trans ?_
    rw [show k / (k + 1) * N / n * ((1 - ε₁ / 2) * (1 - ε₁ / 2)) =
      (k / (k + 1) * N * (1 - ε₁ / 2) / n) * (1 - ε₁ / 2) by ring]
    have hle1 : k / (k + 1) * N * (1 - ε₁ / 2) / n ≤ 1 := (div_le_one hn_pos).mpr hN_n
    nlinarith only [hle1, show 0 ≤ 1 - ε₁ / 2 by linarith]
  calc c * m₀ * (k / (k + 1)) * N / n * (1 - ε)
      = (c * m₀) * (k / (k + 1) * N / n * (1 - ε)) := by ring
    _ ≤ (c * m₀) * (1 - ε₁ / 2) := mul_le_mul_of_nonneg_left hN_div (by positivity)
    _ ≤ maxT := htot

private lemma twoRound_boosting_core {r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {c C₁ ε δ : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 3 / 2) (_hC₁ : 0 < C₁) (hε : 0 < ε) (hδ : 0 < δ)
    (hconc : ∀ {ε₁ δ₁ : ℝ}, 0 < ε₁ → ε₁ ≤ 1 / 2 → 0 < δ₁ → δ₁ ≤ 1 →
      ∀ᶠ n : ℕ in atTop, ∀ (M' : ℕ), |(M' : ℝ) - (n : ℝ) / k| ≤ C₁ * Real.sqrt n →
        ∀ {m₀ : ℕ} {v : Fin n → Fin k}, (n : ℝ) / (2 * r * k) ≤ m₀ → IsRTwinFamily r m₀ v →
          1 - δ₁ / 2 ≤ (Measure.uniformOfFinset
            ((Finset.univ : Finset (Fin (n + M'))).powersetCard n)).real
            {A | c * (m₀ : ℝ) * ((k : ℝ) / (k + 1)) * ((n + M' : ℕ) : ℝ) / n * (1 - ε₁) ≤
              (maxTwinLen r (insertLastLetterWord A v) : ℝ)}) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (M : Fin (k + 1) → ℕ)
      (hsum : ∑ c : Fin (k + 1), M c = n + M (Fin.last k)),
      |(M (Fin.last k) : ℝ) - (n : ℝ) / k| ≤ C₁ * Real.sqrt n →
      ∀ (lam : ℝ), 0 < lam →
        1 - δ / 2 ≤ (fixedCountWordMeasure (fun c ↦ M c.castSucc)
          (sum_castSucc_of_sum_add M hsum)).real
            {W' | lam * n ≤ (maxTwinLen r W' : ℝ)} →
        1 - δ ≤ (fixedCountWordMeasure M hsum).real
          {W | c * (lam * k / (k + 1)) * ((n + M (Fin.last k) : ℕ) : ℝ) * (1 - ε) ≤
            (maxTwinLen r W : ℝ)} := by
  let ε₁ : ℝ := min ε (1 / 2)
  let δ₁ : ℝ := min δ 1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (max 1 (4 * r * (k + 1)))).and
    (hconc (lt_min hε (by norm_num)) (min_le_right _ _) (lt_min hδ zero_lt_one)
      (min_le_right _ _)))
  refine ⟨n₀, fun n hn M hsum hdev lam hlam hW' ↦ ?_⟩
  have hprobM := isProbabilityMeasure_fixedCountWordMeasure M hsum
  by_cases h1ε : 1 ≤ ε
  · have huniv : {W : Fin (n + M (Fin.last k)) → Fin (k + 1) | c * (lam * k / (k + 1)) *
        ((n + M (Fin.last k) : ℕ) : ℝ) * (1 - ε) ≤ (maxTwinLen r W : ℝ)} = Set.univ := by
      ext W; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans (Nat.cast_nonneg _)
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]; linarith
  · push Not at h1ε
    by_cases hδ2 : 2 ≤ δ
    · exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg
    · push Not at hδ2
      obtain ⟨hn_big, hn_conc⟩ := hn₀ n hn
      by_cases hlam_sm : lam ≤ 1 / (2 * (r : ℝ) * k)
      · have hN_big : 4 * r * (k + 1) ≤ n + M (Fin.last k) :=
          ((le_max_right _ _).trans hn_big).trans (Nat.le_add_right _ _)
        have huniv : {W : Fin (n + M (Fin.last k)) → Fin (k + 1) | c * (lam * k / (k + 1)) *
            ((n + M (Fin.last k) : ℕ) : ℝ) * (1 - ε) ≤ (maxTwinLen r W : ℝ)} = Set.univ := by
          ext W; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact deterministic_small_lam hr hrk hN_big hc0 hc hlam hlam_sm hε.le h1ε W
        rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]; linarith
      · push Not at hlam_sm
        have hn_pos : 0 < n := Nat.lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hn_big)
        set m₀ : ℕ := Nat.ceil (lam * n)
        have hm₀_ge_lam : lam * n ≤ m₀ := Nat.le_ceil _
        have hm₀_lo : (n : ℝ) / (2 * r * k) ≤ m₀ := by
          have : (n : ℝ) / (2 * r * k) < lam * n := by
            rw [show (n : ℝ) / (2 * r * k) = (1 / (2 * r * k)) * n by ring]
            exact mul_lt_mul_of_pos_right hlam_sm (Nat.cast_pos.mpr hn_pos)
          exact this.le.trans hm₀_ge_lam
        let E : Set (Fin (n + M (Fin.last k)) → Fin (k + 1)) := {W | c * (lam * k / (k + 1)) *
          ((n + M (Fin.last k) : ℕ) : ℝ) * (1 - ε) ≤ (maxTwinLen r W : ℝ)}
        let E' : Set (Fin n → Fin k) := {W' | lam * n ≤ (maxTwinLen r W' : ℝ)}
        have hstep : ∀ v ∈ E', 1 - δ / 2 ≤ (Measure.uniformOfFinset ((Finset.univ : Finset
            (Fin (n + M (Fin.last k)))).powersetCard n)).real
            {A : Finset (Fin (n + M (Fin.last k))) | insertLastLetterWord A v ∈ E} := by
          intro v hv
          have hprobA := isProbabilityMeasure_uniformOfFinset_powersetCard
            (Nat.le_add_right n (M (Fin.last k)))
          have htw : HasRTwins r m₀ v := (hasRTwins_maxTwinLen r v).mono_len (Nat.ceil_le.mpr hv)
          rw [hasRTwins_def] at htw; obtain ⟨F⟩ := htw
          refine (by linarith [min_le_left δ 1] : 1 - δ / 2 ≤ 1 - δ₁ / 2).trans
            ((hn_conc (M (Fin.last k)) hdev hm₀_lo F).trans (measureReal_mono fun A hA ↦ ?_))
          simp only [Set.mem_ofPred_eq, E] at hA ⊢
          have h1ε_le : 1 - ε ≤ 1 - ε₁ := sub_le_sub_left (min_le_left _ _) 1
          have h1ε_nn : 0 ≤ 1 - ε := by linarith
          have hlam_m0 : lam ≤ (m₀ : ℝ) / n :=
            (le_div_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr hm₀_ge_lam
          calc c * (lam * k / (k + 1)) * ((n + M (Fin.last k) : ℕ) : ℝ) * (1 - ε)
              ≤ c * (((m₀ : ℝ) / n) * k / (k + 1)) *
                  ((n + M (Fin.last k) : ℕ) : ℝ) * (1 - ε₁) := by gcongr
            _ = c * (m₀ : ℝ) * ((k : ℝ) / (k + 1)) *
                  ((n + M (Fin.last k) : ℕ) : ℝ) / n * (1 - ε₁) := by ring
            _ ≤ (maxTwinLen r (insertLastLetterWord A v) : ℝ) := hA
        have htwo := twoRound_lower_bound M hsum (Nat.add_sub_cancel n _).symm
          (sum_castSucc_of_sum_add M hsum) E E' (by positivity) hW' hstep
        linarith only [htwo]

private lemma four_le_add_one_pow {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    (4 : ℝ) ≤ (k + 1 : ℝ) ^ r :=
  calc (4 : ℝ) = 2 ^ 2 := by norm_num
    _ ≤ (k + 1 : ℝ) ^ 2 := by gcongr; exact_mod_cast (by omega : 2 ≤ k + 1)
    _ ≤ (k + 1 : ℝ) ^ r := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ k + 1)) hr

end SharedBounds

/-! ### 4. Round-2 Concentration and the Boosting Lemma -/

section BoostingLemma

private lemma provider_alg {qrs q2rs P₁ p₁ p₂ e : ℝ} (hP₁ : 0 < P₁) (he : 0 ≤ e)
    (he8 : e ≤ 1 / 8) (hqrs : qrs ≤ (4 / 3) * P₁) (hq2rs : q2rs ≤ (16 / 9) * P₁ ^ 2)
    (hp1 : |p₁ - P₁| ≤ 2 * qrs * e) (hp2 : |p₂ - P₁ ^ 2| ≤ 4 * q2rs * e) :
    (1 / 2) * P₁ ≤ p₁ ∧ |p₂ - p₁ ^ 2| / p₁ ^ 2 ≤ 64 * e := by
  have hp1_P1 : |p₁ - P₁| ≤ 3 * e * P₁ := by
    have : 2 * qrs * e ≤ 2 * ((4 / 3) * P₁) * e := by gcongr
    nlinarith only [hp1, this, mul_nonneg he hP₁.le]
  have hp1_lo : (1 / 2) * P₁ ≤ p₁ := by
    have := (abs_le.mp hp1_P1).1; nlinarith only [this, he8, hP₁]
  have hp1_hi : p₁ ≤ (3 / 2) * P₁ := by
    have := (abs_le.mp hp1_P1).2; nlinarith only [this, he8, hP₁]
  have hp2_P1 : |p₂ - P₁ ^ 2| ≤ 8 * e * P₁ ^ 2 := by
    have : 4 * q2rs * e ≤ 4 * ((16 / 9) * P₁ ^ 2) * e := by gcongr
    nlinarith only [hp2, this, mul_nonneg he (sq_nonneg P₁)]
  have hP1p1 : 0 < P₁ + p₁ := by linarith only [hP₁, hp1_lo]
  have hsq : |P₁ ^ 2 - p₁ ^ 2| ≤ (3 * e * P₁) * ((5 / 2) * P₁) := by
    rw [show P₁ ^ 2 - p₁ ^ 2 = (P₁ - p₁) * (P₁ + p₁) by ring, abs_mul, abs_of_pos hP1p1,
      abs_sub_comm]
    exact mul_le_mul hp1_P1 (by linarith only [hp1_hi]) hP1p1.le (by positivity)
  have htri : |p₂ - p₁ ^ 2| ≤ |p₂ - P₁ ^ 2| + |P₁ ^ 2 - p₁ ^ 2| := by
    rw [show p₂ - p₁ ^ 2 = (p₂ - P₁ ^ 2) + (P₁ ^ 2 - p₁ ^ 2) by ring]; exact abs_add_le _ _
  have hdiff : |p₂ - p₁ ^ 2| ≤ 16 * e * P₁ ^ 2 := by
    nlinarith only [htri, hp2_P1, hsq, mul_nonneg he (sq_nonneg P₁)]
  have hratio : |p₂ - p₁ ^ 2| / p₁ ^ 2 ≤ 64 * e := by
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith only [hP₁, hp1_lo]))]
    have hsq_p : (1 / 4 : ℝ) * P₁ ^ 2 ≤ p₁ ^ 2 := by nlinarith only [hp1_lo, hP₁]
    nlinarith only [hdiff, hsq_p, he]
  exact ⟨hp1_lo, hratio⟩

private lemma binTailProb_provider_bounds {N M' r s : ℕ} (hr : 2 ≤ r) (hM' : 0 < M')
    (hMN : M' ≤ N) (hq2 : (M' : ℝ) / N ≤ 1 / 2) (hbound : 2 * r * (s + 1) ≤ M')
    (herr : ((2 * r * (s + 1) : ℕ) : ℝ) ^ 2 / (2 * M') ≤ 1 / 8) :
    let q : ℝ := (M' : ℝ) / N
    let P₁ : ℝ := q ^ (r * s) * (1 - q ^ r)
    let p₁ : ℝ := binTailProb N M' (r * s) - binTailProb N M' (r * (s + 1))
    let p₂ : ℝ := binTailProb N M' (2 * r * s) - 2 * binTailProb N M' (2 * r * s + r) +
      binTailProb N M' (2 * r * s + 2 * r)
    let e : ℝ := ((2 * r * (s + 1) : ℕ) : ℝ) ^ 2 / (2 * M')
    (1 / 2) * P₁ ≤ p₁ ∧ |p₂ - p₁ ^ 2| / p₁ ^ 2 ≤ 64 * e ∧
      0 < P₁ ∧ (3 / 4) * q ^ (r * s) ≤ P₁ ∧ P₁ - q ^ (r * s) * e ≤ p₁ := by
  dsimp only
  set q : ℝ := (M' : ℝ) / N
  set P₁ : ℝ := q ^ (r * s) * (1 - q ^ r)
  set p₁ : ℝ := binTailProb N M' (r * s) - binTailProb N M' (r * (s + 1))
  set p₂ : ℝ := binTailProb N M' (2 * r * s) - 2 * binTailProb N M' (2 * r * s + r) +
    binTailProb N M' (2 * r * s + 2 * r)
  set e : ℝ := ((2 * r * (s + 1) : ℕ) : ℝ) ^ 2 / (2 * M')
  have hN_pos : 0 < N := lt_of_lt_of_le hM' hMN
  have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr hM') (Nat.cast_pos.mpr hN_pos)
  have hq1 : q ≤ 1 := by linarith only [hq2]
  have hqr_le : q ^ r ≤ 1 / 4 :=
    (pow_le_pow_of_le_one hq_pos.le hq1 hr).trans
      ((pow_le_pow_left₀ hq_pos.le hq2 2).trans_eq (by norm_num))
  have hP₁_ge : (3 / 4) * q ^ (r * s) ≤ P₁ := by
    dsimp only [P₁]; rw [mul_comm (q ^ (r * s))]
    exact mul_le_mul_of_nonneg_right (by linarith only [hqr_le]) (by positivity)
  have hP₁_pos : 0 < P₁ := lt_of_lt_of_le (by positivity) hP₁_ge
  have herr_term : ∀ l : ℕ, l ≤ 2 * r * (s + 1) →
      |binTailProb N M' l - q ^ l| ≤ q ^ l * e := fun l hl ↦
    (abs_binTailProb_sub_pow_le hM' (hl.trans hbound) hMN).trans (by dsimp only [e]; gcongr)
  have hP1_eq : P₁ = q ^ (r * s) - q ^ (r * (s + 1)) := by
    dsimp only [P₁]; rw [mul_sub, mul_one, mul_add, mul_one, pow_add]
  have h1a := herr_term (r * s) (by nlinarith)
  have h1b : binTailProb N M' (r * (s + 1)) ≤ q ^ (r * (s + 1)) := by
    rw [binTailProb_of_le ((by nlinarith : r * (s + 1) ≤ 2 * r * (s + 1)).trans hbound)]
    exact choose_sub_div_choose_le_pow
      ((by nlinarith : r * (s + 1) ≤ 2 * r * (s + 1)).trans hbound) hMN
  have hp1_lo_e : P₁ - q ^ (r * s) * e ≤ p₁ := by
    have h1a' := (abs_le.mp h1a).1; dsimp only [p₁]; linarith only [h1a', h1b, hP1_eq]
  have he_nn : 0 ≤ e := div_nonneg (sq_nonneg _) (by positivity)
  have hp1_sub : |p₁ - P₁| ≤ 2 * q ^ (r * s) * e := by
    have h2 := herr_term (r * (s + 1)) (by nlinarith)
    have hm := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hq_pos.le hq1 (by nlinarith : r * s ≤ r * (s + 1))) he_nn
    have htri : |p₁ - P₁| ≤ |binTailProb N M' (r * s) - q ^ (r * s)| +
        |binTailProb N M' (r * (s + 1)) - q ^ (r * (s + 1))| := by
      rw [show p₁ - P₁ = (binTailProb N M' (r * s) - q ^ (r * s)) -
        (binTailProb N M' (r * (s + 1)) - q ^ (r * (s + 1))) by dsimp only [p₁]; rw [hP1_eq]; ring]
      exact abs_sub _ _
    linarith only [htri, h1a, h2, hm]
  have hp2_sub : |p₂ - P₁ ^ 2| ≤ 4 * q ^ (2 * r * s) * e := by
    have hP2_eq : P₁ ^ 2 = q ^ (2 * r * s) - 2 * q ^ (2 * r * s + r) +
        q ^ (2 * r * s + 2 * r) := by
      have h1 : (q ^ (r * s)) ^ 2 = q ^ (2 * r * s) := by rw [← pow_mul]; ring_nf
      have h2 : q ^ (2 * r * s) * q ^ r = q ^ (2 * r * s + r) := (pow_add _ _ _).symm
      have h3 : q ^ (2 * r * s) * (q ^ r) ^ 2 = q ^ (2 * r * s + 2 * r) := by
        rw [← pow_mul, ← pow_add, mul_comm r 2]
      calc P₁ ^ 2 = q ^ (2 * r * s) * (1 - 2 * q ^ r + (q ^ r) ^ 2) := by
            dsimp only [P₁]; rw [mul_pow, h1, sub_sq, one_pow, mul_one]
        _ = q ^ (2 * r * s) - 2 * (q ^ (2 * r * s) * q ^ r) + q ^ (2 * r * s) * (q ^ r) ^ 2 := by
            ring
        _ = q ^ (2 * r * s) - 2 * q ^ (2 * r * s + r) + q ^ (2 * r * s + 2 * r) := by
            rw [h2, h3]
    have h1 := herr_term (2 * r * s) (by nlinarith)
    have h2 := herr_term (2 * r * s + r) (by nlinarith)
    have h3 := herr_term (2 * r * s + 2 * r) (by nlinarith)
    have hm1 := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hq_pos.le hq1 (by nlinarith : 2 * r * s ≤ 2 * r * s + r)) he_nn
    have hm2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hq_pos.le hq1 (by nlinarith : 2 * r * s ≤ 2 * r * s + 2 * r)) he_nn
    have htri : |p₂ - P₁ ^ 2| ≤ |binTailProb N M' (2 * r * s) - q ^ (2 * r * s)| +
        2 * |binTailProb N M' (2 * r * s + r) - q ^ (2 * r * s + r)| +
        |binTailProb N M' (2 * r * s + 2 * r) - q ^ (2 * r * s + 2 * r)| := by
      rw [show p₂ - P₁ ^ 2 = (binTailProb N M' (2 * r * s) - q ^ (2 * r * s)) -
        2 * (binTailProb N M' (2 * r * s + r) - q ^ (2 * r * s + r)) +
        (binTailProb N M' (2 * r * s + 2 * r) - q ^ (2 * r * s + 2 * r)) by
        dsimp only [p₂]; rw [hP2_eq]; ring]
      have ha1 := abs_add_le ((binTailProb N M' (2 * r * s) - q ^ (2 * r * s)) -
        2 * (binTailProb N M' (2 * r * s + r) - q ^ (2 * r * s + r)))
        (binTailProb N M' (2 * r * s + 2 * r) - q ^ (2 * r * s + 2 * r))
      have ha2 := abs_sub (binTailProb N M' (2 * r * s) - q ^ (2 * r * s))
        (2 * (binTailProb N M' (2 * r * s + r) - q ^ (2 * r * s + r)))
      have hm2r : |2 * (binTailProb N M' (2 * r * s + r) - q ^ (2 * r * s + r))| =
          2 * |binTailProb N M' (2 * r * s + r) - q ^ (2 * r * s + r)| := by
        rw [abs_mul, abs_of_pos zero_lt_two]
      linarith only [ha1, ha2, hm2r]
    linarith only [htri, h1, h2, h3, hm1, hm2]
  have hqrs_le : q ^ (r * s) ≤ (4 / 3) * P₁ := by linarith only [hP₁_ge]
  have hq2rs_le : q ^ (2 * r * s) ≤ (16 / 9) * P₁ ^ 2 := by
    have hsq : (q ^ (r * s)) ^ 2 = q ^ (2 * r * s) := by rw [← pow_mul]; ring_nf
    rw [← hsq]; exact (pow_le_pow_left₀ (by positivity) hqrs_le 2).trans_eq (by ring)
  obtain ⟨hp1_lo, hratio⟩ := provider_alg hP₁_pos he_nn herr hqrs_le hq2rs_le hp1_sub hp2_sub
  exact ⟨hp1_lo, hratio, hP₁_pos, hP₁_ge, hp1_lo_e⟩

private lemma hp1_sCap_lower {r k s cap : ℕ} {q C₁ x₁ ε e κ : ℝ} (hr : 2 ≤ r) (hk2 : 2 ≤ k)
    (hs : s ≤ cap) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hq_prox : |q - 1 / (k + 1 : ℝ)| ≤ C₁ / x₁)
    (hκ : κ = ((k + 1 : ℝ) ^ r)⁻¹) (he : 0 ≤ e) (he_eps : e ≤ ε / 64)
    (hsmall : (r * (cap : ℝ) + 2 * r) * (k + 1 : ℝ) * (C₁ / x₁) ≤ ε / 32) :
    (1 - ε / 8) * ((1 - κ) * κ ^ s) ≤ q ^ (r * s) * (1 - q ^ r) - q ^ (r * s) * e := by
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set u : ℝ := 1 / (k + 1 : ℝ)
  have hu_pos : 0 < u := by positivity
  have hκ_eq : κ = u ^ r := by simp [hκ, u, inv_pow]
  have hκ9 : κ ≤ 1 / 9 := by
    have hkr : (9 : ℝ) ≤ (k + 1 : ℝ) ^ r :=
      calc (9 : ℝ) = 3 ^ 2 := by norm_num
        _ ≤ (k + 1 : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
        _ ≤ (k + 1 : ℝ) ^ r := pow_le_pow_right₀ (by linarith) hr
    rw [hκ, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hkr
  have hC1_nn : 0 ≤ C₁ / x₁ := le_trans (abs_nonneg _) hq_prox
  have hrcap : 1 ≤ r * (cap : ℝ) + 2 * r := by
    nlinarith only [show (2 : ℝ) ≤ r by exact_mod_cast hr, Nat.cast_nonneg (α := ℝ) cap]
  have hη1 : (k + 1 : ℝ) * (C₁ / x₁) ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hrcap (mul_nonneg (by positivity : (0 : ℝ) ≤ k + 1) hC1_nn)
    linarith only [this, hsmall, hε1]
  have h1sub_nn : 0 ≤ 1 - (k + 1 : ℝ) * (C₁ / x₁) := by linarith only [hη1]
  have hq_ge : u * (1 - (k + 1 : ℝ) * (C₁ / x₁)) ≤ q := by
    have h2 : u * (1 - (k + 1 : ℝ) * (C₁ / x₁)) = u - C₁ / x₁ := by
      dsimp only [u]; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
    linarith only [(abs_le.mp hq_prox).1, h2]
  have hs_cap : ((r * s : ℕ) : ℝ) * ((k + 1 : ℝ) * (C₁ / x₁)) ≤ ε / 32 := by
    have h1 : (r : ℝ) * s ≤ r * (cap : ℝ) + 2 * r := by
      nlinarith only [show (s : ℝ) ≤ cap by exact_mod_cast hs, hr_nn]
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (by positivity : (0 : ℝ) ≤ k + 1) hC1_nn)
    rw [show ((r * s : ℕ) : ℝ) = (r : ℝ) * s by push_cast; rfl]; linarith only [h2, hsmall]
  have hqrs_lo : κ ^ s * (1 - ε / 32) ≤ q ^ (r * s) :=
    calc κ ^ s * (1 - ε / 32) = u ^ (r * s) * (1 - ε / 32) := by rw [hκ_eq, pow_mul]
      _ ≤ u ^ (r * s) * (1 - (k + 1 : ℝ) * (C₁ / x₁)) ^ (r * s) := by
          gcongr; exact le_trans (by linarith only [hs_cap])
            (one_sub_mul_le_pow (mul_nonneg (by positivity) hC1_nn) (by linarith only [hη1]) _)
      _ = (u * (1 - (k + 1 : ℝ) * (C₁ / x₁))) ^ (r * s) := (mul_pow _ _ _).symm
      _ ≤ q ^ (r * s) := pow_le_pow_left₀ (mul_nonneg hu_pos.le h1sub_nn) hq_ge _
  have h1qr_lo : (1 - κ) * (1 - ε / 32) ≤ 1 - q ^ r := by
    have hdiff_r : q ^ r - κ ≤ (r : ℝ) * (C₁ / x₁) := by
      by_cases hqu : u ≤ q
      · rw [hκ_eq]
        exact (pow_sub_pow_le_mul_sub hu_pos.le hqu (by
          have : q ≤ u + C₁ / x₁ := by linarith only [(abs_le.mp hq_prox).2]
          nlinarith only [this, hk_ge2, hη1, show u * (k + 1 : ℝ) = 1 by
            dsimp only [u]; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]]) r).trans
          (mul_le_mul_of_nonneg_left (abs_le.mp hq_prox).2 hr_nn)
      · push Not at hqu
        have : q ^ r ≤ κ := by
          rw [hκ_eq]
          exact pow_le_pow_left₀ (le_trans (mul_nonneg hu_pos.le h1sub_nn) hq_ge) hqu.le r
        linarith only [this, mul_nonneg hr_nn hC1_nn]
    have h2r : 2 * (r : ℝ) ≤ (r * (cap : ℝ) + 2 * r) * (k + 1 : ℝ) := by
      have hrc : 0 ≤ (r : ℝ) * cap := mul_nonneg hr_nn (Nat.cast_nonneg _)
      nlinarith only [hrc, hr_nn, hk_ge2]
    have hr_small : (r : ℝ) * (C₁ / x₁) ≤ (1 - κ) * (ε / 32) := by
      have := mul_le_mul_of_nonneg_right h2r hC1_nn
      nlinarith only [this, hsmall, hκ9, mul_nonneg hr_nn hC1_nn]
    linarith only [hdiff_r, hr_small,
      show (1 - κ) * (1 - ε / 32) = (1 - κ) - (1 - κ) * (ε / 32) by ring]
  have hqrs_hi : q ^ (r * s) ≤ 2 * κ ^ s := by
    have hq_le : q ≤ u * (1 + (k + 1 : ℝ) * (C₁ / x₁)) := by
      have h2 : u * (1 + (k + 1 : ℝ) * (C₁ / x₁)) = u + C₁ / x₁ := by
        dsimp only [u]; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
      linarith only [(abs_le.mp hq_prox).2, h2]
    have hpow2 := one_add_pow_le_two (mul_nonneg (by positivity) hC1_nn)
      (by linarith only [hs_cap, hε1] : ((r * s : ℕ) : ℝ) * ((k + 1 : ℝ) * (C₁ / x₁)) ≤ 1 / 2)
    calc q ^ (r * s) ≤ (u * (1 + (k + 1 : ℝ) * (C₁ / x₁))) ^ (r * s) :=
          pow_le_pow_left₀ (le_trans (mul_nonneg hu_pos.le h1sub_nn) hq_ge) hq_le _
      _ = u ^ (r * s) * (1 + (k + 1 : ℝ) * (C₁ / x₁)) ^ (r * s) := mul_pow _ _ _
      _ ≤ κ ^ s * 2 := by
          rw [hκ_eq, pow_mul]; exact mul_le_mul_of_nonneg_left hpow2 (by positivity)
      _ = 2 * κ ^ s := mul_comm _ _
  have hκ_nn : 0 ≤ κ := by rw [hκ]; positivity
  have h1κ_nn : 0 ≤ 1 - κ := by linarith only [hκ9]
  have hmain_prod : (1 - κ) * κ ^ s * (1 - ε / 16) ≤ q ^ (r * s) * (1 - q ^ r) :=
    calc (1 - κ) * κ ^ s * (1 - ε / 16)
        ≤ (1 - κ) * κ ^ s * ((1 - ε / 32) * (1 - ε / 32)) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg ε])
            (mul_nonneg h1κ_nn (pow_nonneg hκ_nn s))
      _ = κ ^ s * (1 - ε / 32) * ((1 - κ) * (1 - ε / 32)) := by ring
      _ ≤ q ^ (r * s) * (1 - q ^ r) := mul_le_mul hqrs_lo h1qr_lo
          (mul_nonneg h1κ_nn (by linarith only [hε1]))
          (pow_nonneg (le_trans (mul_nonneg hu_pos.le h1sub_nn) hq_ge) _)
  have herr_sub : q ^ (r * s) * e ≤ (1 - κ) * κ ^ s * (ε / 16) :=
    calc q ^ (r * s) * e ≤ (2 * κ ^ s) * (ε / 64) :=
          mul_le_mul hqrs_hi he_eps he (mul_nonneg zero_le_two (pow_nonneg hκ_nn s))
      _ ≤ (2 * ((9 / 8 * (1 - κ)) * κ ^ s)) * (ε / 64) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (pow_nonneg hκ_nn s) (by linarith only [hκ9])) zero_le_two)
            (by linarith only [hε])
      _ = (1 - κ) * κ ^ s * (9 / 256 * ε) := by ring
      _ ≤ (1 - κ) * κ ^ s * (ε / 16) :=
          mul_le_mul_of_nonneg_left (by linarith only [hε]) (mul_nonneg h1κ_nn (pow_nonneg hκ_nn s))
  linarith only [hmain_prod, herr_sub, show (1 - ε / 8) * ((1 - κ) * κ ^ s) =
    (1 - κ) * κ ^ s * (1 - ε / 16) - (1 - κ) * κ ^ s * (ε / 16) by ring]

private lemma round2_providers_concentration {r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C₁ ε₁ δ₁ : ℝ} (hC₁ : 0 < C₁) (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 2)
    (hδ₁ : 0 < δ₁) (_hδ₁_le : δ₁ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (M' : ℕ), |(M' : ℝ) - (n : ℝ) / k| ≤ C₁ * Real.sqrt n →
      ∀ {m₀ : ℕ} {v : Fin n → Fin k}, (n : ℝ) / (2 * r * k) ≤ m₀ → IsRTwinFamily r m₀ v →
        1 - δ₁ / 2 ≤ (Measure.uniformOfFinset
          ((Finset.univ : Finset (Fin (n + M'))).powersetCard n)).real
          {A | (1 + 1 / (((k + 1 : ℝ) ^ r) - 1)) * (m₀ : ℝ) * ((k : ℝ) / (k + 1)) *
            ((n + M' : ℕ) : ℝ) / n * (1 - ε₁) ≤
            (maxTwinLen r (insertLastLetterWord A v) : ℝ)} := by
  have hk2 : 2 ≤ k := hr.trans hrk
  have hk_pos : (0 : ℝ) < k := by positivity
  set B : ℝ := (4 * k : ℝ) ^ r
  have hB1 : 1 < B := one_lt_pow₀ (by exact_mod_cast (by omega : 1 < 4 * k)) (by omega)
  let M_big : ℝ := max (max (4 * k * C₁) (4 * C₁ / ε₁))
    (max (max (8 * r * k) (96 * r * (k + 1) * C₁ / ε₁))
      (max (1024 * (r : ℝ) ^ 2 * k / ε₁)
        (max ((64 / 3) * r * k / δ₁) (4096 * (r : ℝ) ^ 2 * k / δ₁))))
  filter_upwards [eventually_ge_atTop 16,
    eventually_log_ge (max 4 (max (8 / ε₁) (max (64 / ε₁ ^ 2) ((4 * Real.log B) ^ 2)))),
    eventually_mul_log_pow_le_sqrt4 5 M_big] with n hn16 hlog hl5 M' hdev m₀ v hm₀_lo F
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hlog4 : (4 : ℝ) ≤ Real.log n := (le_max_left _ _).trans hlog
  have hlog_ge1 : (1 : ℝ) ≤ Real.log n := by linarith only [hlog4]
  have hlog_eps : 8 / ε₁ ≤ Real.log n := ((le_max_left _ _).trans (le_max_right _ _)).trans hlog
  have hlog_eps2 : 64 / ε₁ ^ 2 ≤ Real.log n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlog
  have hlog_B2 : (4 * Real.log B) ^ 2 ≤ Real.log n :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlog
  have hx4_x1 : Real.sqrt (Real.sqrt n) ≤ Real.sqrt n := sqrt4_le_sqrt hn_pos
  have hx1_n : Real.sqrt n ≤ n := sqrt_le_nat hn_pos
  have hpow_le : ∀ {m : ℕ} {C : ℝ}, 0 ≤ C → C ≤ M_big → m ≤ 5 →
      C * (Real.log n) ^ m ≤ Real.sqrt (Real.sqrt n) := fun {m C} hC hCM hm ↦
    (mul_le_mul hCM (pow_le_pow_right₀ hlog_ge1 hm) (pow_nonneg (by positivity) m)
      (hC.trans hCM)).trans hl5
  have hC_sq4 : 4 * k * C₁ ≤ Real.sqrt n := by
    have h1 := hpow_le (m := 0) (by positivity) ((le_max_left _ _).trans (le_max_left _ _))
      (by omega)
    rw [pow_zero, mul_one] at h1; exact h1.trans hx4_x1
  have hCx_sq4 : 4 * C₁ / ε₁ ≤ Real.sqrt n := by
    have h1 := hpow_le (m := 0) (by positivity) ((le_max_right _ _).trans (le_max_left _ _))
      (by omega)
    rw [pow_zero, mul_one] at h1; exact h1.trans hx4_x1
  obtain ⟨hM'_lo, hM'_pos, hq_lo, hq_hi, hN_n_bound, hq_prox⟩ :=
    fixedCount_dev_bounds hk2 hn_pos hC₁ hε₁ hC_sq4 hCx_sq4 hdev
  have hsCap_le_log : (sCap n : ℝ) ≤ Real.log n :=
    (Nat.floor_le (Real.sqrt_nonneg _)).trans
      ((Real.sqrt_le_left (by linarith only [hlog4])).mpr (by nlinarith only [hlog4]))
  have h2M'_lo : (n : ℝ) / k ≤ 2 * M' := by
    rw [show (n : ℝ) / k = 2 * ((n : ℝ) / (2 * k)) by ring]
    exact mul_le_mul_of_nonneg_left hM'_lo zero_le_two
  have h2r_bound : 2 * r * (sCap n + 1) ≤ M' := by
    have h1 : 8 * (r : ℝ) * k * Real.log n ≤ Real.sqrt (Real.sqrt n) := by
      have := hpow_le (m := 1) (by positivity) ((le_max_left _ _).trans
        ((le_max_left _ _).trans (le_max_right _ _))) (by omega)
      rwa [pow_one] at this
    have h2 : 4 * (r : ℝ) * Real.log n ≤ (n : ℝ) / (2 * k) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [h1.trans (hx4_x1.trans hx1_n)]
    exact_mod_cast (show ((2 * r * (sCap n + 1) : ℕ) : ℝ) ≤ 4 * r * Real.log n by
      push_cast; nlinarith only [hsCap_le_log, hlog4, show (0 : ℝ) ≤ r by positivity]).trans
      (h2.trans hM'_lo)
  set N := n + M'
  set eCap : ℝ := ((2 * r * (sCap n + 1) : ℕ) : ℝ) ^ 2 / (2 * M')
  have he_le_bound : eCap ≤ 16 * (r : ℝ) ^ 2 * k * (Real.log n) ^ 2 / n := by
    have hnum : ((2 * r * (sCap n + 1) : ℕ) : ℝ) ^ 2 ≤ 16 * (r : ℝ) ^ 2 * (Real.log n) ^ 2 := by
      have h1 : ((2 * r * (sCap n + 1) : ℕ) : ℝ) ≤ 4 * r * Real.log n := by
        push_cast; nlinarith only [hsCap_le_log, hlog4, show (0 : ℝ) ≤ r by positivity]
      exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by ring)
    exact (div_le_div₀ (by positivity) hnum (by positivity) h2M'_lo).trans_eq
      (by field_simp [hk_pos.ne', hnR.ne'])
  have herr_eps : eCap ≤ ε₁ / 64 := by
    have h1 := (hpow_le (m := 2) (by positivity) ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))) (by omega)).trans (hx4_x1.trans hx1_n)
    rw [div_mul_eq_mul_div, div_le_iff₀ hε₁] at h1
    exact he_le_bound.trans (by rw [div_le_div_iff₀ hnR (by norm_num)]; linarith only [h1])
  have herr_le : eCap ≤ 1 / 8 := herr_eps.trans (by linarith only [hε₁_le])
  have hsmall : (r * (sCap n : ℝ) + 2 * r) * (k + 1 : ℝ) * (C₁ / Real.sqrt n) ≤ ε₁ / 32 := by
    have h1 := hpow_le (m := 1) (by positivity) ((le_max_right _ _).trans
      ((le_max_left _ _).trans (le_max_right _ _))) (by omega)
    rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hε₁] at h1
    have h2 : 96 * (r : ℝ) * (k + 1 : ℝ) * C₁ * Real.log n ≤ Real.sqrt n * ε₁ :=
      h1.trans (mul_le_mul_of_nonneg_right hx4_x1 hε₁.le)
    have h3 : r * (sCap n : ℝ) + 2 * r ≤ 3 * r * Real.log n := by
      nlinarith only [hsCap_le_log, hlog4, show (0 : ℝ) ≤ r by positivity]
    rw [show (r * (sCap n : ℝ) + 2 * r) * (k + 1 : ℝ) * (C₁ / Real.sqrt n) =
      ((r * (sCap n : ℝ) + 2 * r) * (k + 1 : ℝ) * C₁) / Real.sqrt n by ring,
      div_le_iff₀ (Real.sqrt_pos.mpr hnR)]
    have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (k + 1 : ℝ) * C₁)
    linarith only [this, h2, show (3 * (r : ℝ) * Real.log n) * ((k + 1 : ℝ) * C₁) =
      (96 * (r : ℝ) * (k + 1 : ℝ) * C₁ * Real.log n) / 32 by ring]
  have hB_pow : B ^ (sCap n) ≤ Real.sqrt (Real.sqrt n) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
      Real.log_sqrt (Real.sqrt_nonneg n), Real.log_sqrt hnR.le]
    have h2 : Real.sqrt (Real.log n) * Real.log B ≤ Real.log n / 4 := by
      have := mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hlog_B2)
        (Real.sqrt_nonneg (Real.log n))
      rw [Real.mul_self_sqrt (by linarith only [hlog4])] at this; linarith only [this]
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _))
      (Real.log_pos hB1).le).trans (by linarith only [h2])
  have hq_pow : (B ^ (sCap n))⁻¹ ≤ ((M' : ℝ) / N) ^ (r * sCap n) := by
    rw [← inv_pow]; dsimp only [B]; rw [← inv_pow, ← pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [← one_div]; exact hq_lo) _
  have hvar_bound : (sCap n : ℝ) * (Real.log n) ^ 2 *
      (1 / ((n : ℝ) / (2 * r * k) * ((1 / 2) * ((3 / 4) * ((M' : ℝ) / N) ^ (r * sCap n)))) +
        64 * eCap) ≤ δ₁ / 2 := by
    have hterm1 : (sCap n : ℝ) * (Real.log n) ^ 2 *
        (1 / ((n : ℝ) / (2 * r * k) * ((1 / 2) * ((3 / 4) *
          ((M' : ℝ) / N) ^ (r * sCap n))))) ≤ δ₁ / 4 := by
      have hpos_den : 0 < (n : ℝ) / (2 * r * k) * ((1 / 2) * ((3 / 4) *
          ((M' : ℝ) / N) ^ (r * sCap n))) :=
        mul_pos (by positivity) (mul_pos (by norm_num) (mul_pos (by norm_num)
          (pow_pos (lt_of_lt_of_le (by positivity) hq_lo) _)))
      have hinv : 1 / ((n : ℝ) / (2 * r * k) * ((1 / 2) * ((3 / 4) *
          ((M' : ℝ) / N) ^ (r * sCap n)))) ≤ (16 / 3) * r * k * B ^ (sCap n) / n := by
        rw [div_le_div_iff₀ hpos_den hnR, one_mul]
        have h1 : 1 ≤ ((M' : ℝ) / N) ^ (r * sCap n) * B ^ (sCap n) :=
          (inv_le_iff_one_le_mul₀ (by positivity)).mp hq_pow
        calc (n : ℝ) ≤ ((M' : ℝ) / N) ^ (r * sCap n) * B ^ (sCap n) * n := by
              nlinarith only [h1, hnR]
          _ = 16 / 3 * r * k * B ^ (sCap n) * ((n : ℝ) / (2 * r * k) * ((1 / 2) * ((3 / 4) *
              ((M' : ℝ) / N) ^ (r * sCap n)))) := by
              field_simp [hk_pos.ne', (show (r : ℝ) ≠ 0 by positivity)]; ring
      have hl3 := hpow_le (m := 3) (by positivity) ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) (by omega)
      have h1 : (64 / 3 * (r : ℝ) * k / δ₁ * (Real.log n) ^ 3) * B ^ (sCap n) ≤ n :=
        (mul_le_mul hl3 hB_pow (by positivity) (by positivity)).trans
          (by rw [Real.mul_self_sqrt (Real.sqrt_nonneg n)]; exact hx1_n)
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hδ₁] at h1
      calc (sCap n : ℝ) * (Real.log n) ^ 2 * (1 / ((n : ℝ) / (2 * r * k) * ((1 / 2) *
            ((3 / 4) * ((M' : ℝ) / N) ^ (r * sCap n)))))
          ≤ Real.log n * (Real.log n) ^ 2 * ((16 / 3) * r * k * B ^ (sCap n) / n) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hsCap_le_log (sq_nonneg _)) hinv
              (by positivity) (by positivity)
        _ = (64 / 3 * r * k * (Real.log n) ^ 3 * B ^ (sCap n)) / (4 * n) := by ring
        _ ≤ (n * δ₁) / (4 * n) := div_le_div_of_nonneg_right h1 (by positivity)
        _ = δ₁ / 4 := by field_simp [hnR.ne']
    have hterm2 : (sCap n : ℝ) * (Real.log n) ^ 2 * (64 * eCap) ≤ δ₁ / 4 := by
      have h1 := (hpow_le (m := 5) (by positivity) ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
        (by omega)).trans (hx4_x1.trans hx1_n)
      rw [div_mul_eq_mul_div, div_le_iff₀ hδ₁] at h1
      calc (sCap n : ℝ) * (Real.log n) ^ 2 * (64 * eCap)
          ≤ Real.log n * (Real.log n) ^ 2 *
              (64 * (16 * (r : ℝ) ^ 2 * k * (Real.log n) ^ 2 / n)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hsCap_le_log (sq_nonneg _))
              (mul_le_mul_of_nonneg_left he_le_bound (by norm_num)) (by positivity) (by positivity)
        _ = (4096 * (r : ℝ) ^ 2 * k * (Real.log n) ^ 5) / (4 * n) := by ring
        _ ≤ (n * δ₁) / (4 * n) := div_le_div_of_nonneg_right h1 (by positivity)
        _ = δ₁ / 4 := by field_simp [hnR.ne']
    rw [mul_add]; linarith only [hterm1, hterm2]
  have hsCap_add : (1 : ℝ) / ((sCap n : ℝ) + 1) ≤ ε₁ / 8 := by
    have h8 : 8 / ε₁ ≤ (sCap n : ℝ) + 1 := (Real.le_sqrt_of_sq_le (by
      rw [div_pow]; linarith only [hlog_eps2, show (8 : ℝ) ^ 2 = 64 by norm_num])).trans
      (Nat.lt_floor_add_one _).le
    rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ hε₁] at h8; linarith only [h8]
  have hinv_log : (1 : ℝ) / Real.log n ≤ ε₁ / 8 := by
    rw [div_le_iff₀ (by linarith only [hlog4])]; rw [div_le_iff₀ hε₁] at hlog_eps
    linarith only [hlog_eps]
  let μ := Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)
  have hn_le : n ≤ N := Nat.le_add_right n M'
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOfFinset_powersetCard hn_le
  have hm₀_pos : 0 < m₀ := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm₀_lo)
  let γ : ℝ := 1 / Real.log n
  have hγ_pos : 0 < γ := by positivity
  let κ : ℝ := ((k + 1 : ℝ) ^ r)⁻¹
  have hκ0 : 0 < κ := by positivity
  have hκ4 : κ ≤ 1 / 4 := by
    have hkr4 : (4 : ℝ) ≤ (k + 1 : ℝ) ^ r := four_le_add_one_pow hr (by omega)
    dsimp only [κ]; rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hkr4
  let E (s : ℕ) (ℓ : Fin m₀) : Set (Finset (Fin N)) := {A | minBinCount A F ℓ = s}
  let p₁ (s : ℕ) : ℝ := binTailProb N M' (r * s) - binTailProb N M' (r * (s + 1))
  let p₂ (s : ℕ) : ℝ := binTailProb N M' (2 * r * s) - 2 * binTailProb N M' (2 * r * s + r) +
    binTailProb N M' (2 * r * s + 2 * r)
  have hsub_N : N - n = M' := Nat.add_sub_cancel_left n M'
  have h1 : ∀ s ℓ, μ.real (E s ℓ) = p₁ s := fun s ℓ ↦ by
    simpa [E, p₁, μ, hsub_N] using
      uniformOfFinset_powersetCard_minBinCount_eq hn_le (by omega) F ℓ s
  have h2 : ∀ s ℓ₁ ℓ₂, ℓ₁ ≠ ℓ₂ → μ.real (E s ℓ₁ ∩ E s ℓ₂) = p₂ s := fun s ℓ₁ ℓ₂ hℓ ↦ by
    simpa [E, p₂, μ, hsub_N, Set.inter_def] using
      uniformOfFinset_powersetCard_two_minBinCount_eq hn_le (by omega) F hℓ s
  let Bad0 : Set (Finset (Fin N)) :=
    ⋃ s ∈ Finset.Icc 1 (sCap n), {A | countRV (E s) A < (1 - γ) * ((m₀ : ℝ) * p₁ s)}
  let Bad : Set (Finset (Fin N)) :=
    Bad0 ∪ (((Finset.univ : Finset (Fin N)).powersetCard n : Set _)ᶜ)
  have hBad0_le : μ.real Bad0 ≤ δ₁ / 2 := by
    have hterm : ∀ s ∈ Finset.Icc 1 (sCap n),
        μ.real {A | countRV (E s) A < (1 - γ) * ((m₀ : ℝ) * p₁ s)} ≤
          (Real.log n) ^ 2 * (1 / ((n : ℝ) / (2 * r * k) *
            ((1 / 2) * ((3 / 4) * ((M' : ℝ) / N) ^ (r * sCap n)))) + 64 * eCap) := by
      intro s hs
      have hs_le : s ≤ sCap n := (Finset.mem_Icc.mp hs).2
      have hbound_s : 2 * r * (s + 1) ≤ M' :=
        (Nat.mul_le_mul_left (2 * r) (Nat.add_le_add_right hs_le 1)).trans h2r_bound
      have herr_s : ((2 * r * (s + 1) : ℕ) : ℝ) ^ 2 / (2 * M') ≤ eCap := by
        dsimp only [eCap]; gcongr
      obtain ⟨hp1_lo, hratio, _, hP₁_ge, _⟩ := binTailProb_provider_bounds hr hM'_pos
        (Nat.le_add_left M' n) hq_hi hbound_s (herr_s.trans herr_le)
      have hp1_pos : 0 < p₁ s := lt_of_lt_of_le (by positivity) hp1_lo
      have hpow_mono : ((M' : ℝ) / N) ^ (r * sCap n) ≤ ((M' : ℝ) / N) ^ (r * s) :=
        pow_le_pow_of_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (by linarith only [hq_hi]) (Nat.mul_le_mul_left r hs_le)
      have hm₀p1_ge : (n : ℝ) / (2 * r * k) * ((1 / 2) * ((3 / 4) *
          ((M' : ℝ) / N) ^ (r * sCap n))) ≤ (m₀ : ℝ) * p₁ s :=
        mul_le_mul hm₀_lo
          ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_mono (by positivity))
            (by norm_num)).trans ((mul_le_mul_of_nonneg_left hP₁_ge (by norm_num)).trans hp1_lo))
          (by positivity) (Nat.cast_nonneg m₀)
      have h1_div := one_div_le_one_div_of_le (by
        have : 0 < (M' : ℝ) / N := lt_of_lt_of_le (by positivity) hq_lo; positivity) hm₀p1_ge
      refine (countRV_chebyshev hn_le hm₀_pos (E s) hp1_pos hγ_pos (h1 s) (h2 s)).trans ?_
      rw [div_eq_mul_inv, ← one_div, show (1 : ℝ) / γ ^ 2 = (Real.log n) ^ 2 by
        simp only [γ, one_div, inv_pow, inv_inv], mul_comm]
      exact mul_le_mul_of_nonneg_left (add_le_add h1_div (hratio.trans (by gcongr))) (sq_nonneg _)
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_assoc]
    simpa only [mul_assoc] using hvar_bound
  have hBad_le : μ.real Bad ≤ δ₁ / 2 := (measureReal_union_le _ _).trans
    (by rw [uniformOfFinset_powersetCard_compl_zero hn_le, add_zero]; exact hBad0_le)
  have hgood_sub : Badᶜ ⊆ {A : Finset (Fin N) |
      (1 + 1 / (((k + 1 : ℝ) ^ r) - 1)) * (m₀ : ℝ) * ((k : ℝ) / (k + 1)) *
        (N : ℝ) / n * (1 - ε₁) ≤ (maxTwinLen r (insertLastLetterWord A v) : ℝ)} := by
    intro A hA
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hA
    have hA_card : A.card = n := (Finset.mem_powersetCard.mp (not_not.mp hA.2)).2
    have hA_cnt : ∀ s ∈ Finset.Icc 1 (sCap n), (1 - γ) * ((m₀ : ℝ) * p₁ s) ≤ countRV (E s) A := by
      have hnot := hA.1
      simp only [Bad0, Set.mem_iUnion, Finset.mem_Icc, not_exists, Set.mem_ofPred_eq,
        not_lt] at hnot
      exact fun s hs ↦ hnot s (Finset.mem_Icc.mp hs)
    have hcount_eq : ∀ s : ℕ, countRV (E s) A =
        ((Finset.univ.filter fun ℓ : Fin m₀ ↦ minBinCount A F ℓ = s).card : ℝ) := fun s ↦ by
      classical
      simp only [countRV, E, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by by_cases hℓ : minBinCount A F ℓ = s <;> simp [hℓ]
    have hdet : (m₀ : ℝ) + ∑ s ∈ Finset.Icc 1 (sCap n), (s : ℝ) * countRV (E s) A ≤
        (maxTwinLen r (insertLastLetterWord A v) : ℝ) := by
      have h0 : ((m₀ + ∑ s ∈ Finset.Icc 1 (sCap n), s * (Finset.univ.filter fun ℓ : Fin m₀ ↦
          minBinCount A F ℓ = s).card : ℕ) : ℝ) ≤
          (maxTwinLen r (insertLastLetterWord A v) : ℝ) :=
        Nat.cast_le.mpr (le_maxTwinLen_insertLastLetterWord_sum_providers
          (by omega) F hA_card (sCap n))
      push_cast at h0; simpa only [hcount_eq] using h0
    have hp1_low : ∀ s ∈ Finset.Icc 1 (sCap n), (1 - ε₁ / 8) * ((1 - κ) * κ ^ s) ≤ p₁ s := by
      intro s hs
      have hs_le : s ≤ sCap n := (Finset.mem_Icc.mp hs).2
      have hbound_s : 2 * r * (s + 1) ≤ M' :=
        (Nat.mul_le_mul_left (2 * r) (Nat.add_le_add_right hs_le 1)).trans h2r_bound
      have herr_s : ((2 * r * (s + 1) : ℕ) : ℝ) ^ 2 / (2 * M') ≤ eCap := by
        dsimp only [eCap]; gcongr
      obtain ⟨_, _, _, _, hp1_e⟩ := binTailProb_provider_bounds hr hM'_pos
        (Nat.le_add_left M' n) hq_hi hbound_s (herr_s.trans herr_le)
      have hbase := hp1_sCap_lower hr hk2 hs_le hε₁ hε₁_le hq_prox rfl
        (div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (Nat.cast_nonneg _))) herr_eps hsmall
      have hq_pow_le := mul_le_mul_of_nonneg_left herr_s
        (pow_nonneg (div_nonneg (Nat.cast_nonneg M') (Nat.cast_nonneg N)) (r * s))
      linarith only [hbase, hp1_e, hq_pow_le]
    have hsum_lo : (1 - ε₁ / 8) ^ 3 * (m₀ : ℝ) * (κ / (1 - κ)) ≤
        ∑ s ∈ Finset.Icc 1 (sCap n), (s : ℝ) * countRV (E s) A := by
      have h1g : 0 ≤ 1 - γ := by linarith only [hinv_log, hε₁_le]
      have h1 : (1 - γ) * (1 - ε₁ / 8) * (m₀ : ℝ) *
          ((1 - κ) * ∑ s ∈ Finset.Icc 1 (sCap n), (s : ℝ) * κ ^ s) ≤
          ∑ s ∈ Finset.Icc 1 (sCap n), (s : ℝ) * countRV (E s) A := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
        rw [show (1 - γ) * (1 - ε₁ / 8) * (m₀ : ℝ) * ((1 - κ) * ((s : ℝ) * κ ^ s)) =
          (s : ℝ) * ((1 - γ) * ((m₀ : ℝ) * ((1 - ε₁ / 8) * ((1 - κ) * κ ^ s)))) by ring]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hp1_low s hs) (Nat.cast_nonneg m₀)) h1g).trans (hA_cnt s hs)) (Nat.cast_nonneg s)
      have h2 : κ / (1 - κ) * (1 - ε₁ / 8) ≤
          (1 - κ) * ∑ s ∈ Finset.Icc 1 (sCap n), (s : ℝ) * κ ^ s :=
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hsCap_add 1)
          (div_nonneg hκ0.le (by linarith only [hκ4]))).trans
          (one_sub_mul_sum_mul_pow_ge hκ0 hκ4 (sCap n))
      have h3 : (1 - ε₁ / 8) ^ 3 * (m₀ : ℝ) * (κ / (1 - κ)) ≤
          (1 - γ) * (1 - ε₁ / 8) * (m₀ : ℝ) * (κ / (1 - κ) * (1 - ε₁ / 8)) := by
        rw [show (1 - ε₁ / 8) ^ 3 * (m₀ : ℝ) * (κ / (1 - κ)) =
          (1 - ε₁ / 8) * (1 - ε₁ / 8) * (m₀ : ℝ) * (κ / (1 - κ) * (1 - ε₁ / 8)) by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [hinv_log]) (by linarith only [hε₁_le]))
          (Nat.cast_nonneg _))
          (mul_nonneg (div_nonneg hκ0.le (by linarith only [hκ4])) (by linarith only [hε₁_le]))
      exact h3.trans ((mul_le_mul_of_nonneg_left h2
        (mul_nonneg (mul_nonneg h1g (by linarith only [hε₁_le])) (Nat.cast_nonneg _))).trans h1)
    have hkr_pos : 0 < (k + 1 : ℝ) ^ r - 1 := by
      linarith only [four_le_add_one_pow hr (by omega : 1 ≤ k)]
    have hκ_eq : κ / (1 - κ) = 1 / (((k + 1 : ℝ) ^ r) - 1) := by
      dsimp only [κ]; field_simp [(by positivity : (k + 1 : ℝ) ^ r ≠ 0), hkr_pos.ne']
    have htot1 : (1 + 1 / (((k + 1 : ℝ) ^ r) - 1)) * (m₀ : ℝ) * (1 - ε₁ / 2) ≤
        (maxTwinLen r (insertLastLetterWord A v) : ℝ) := by
      have hprod_eps : 1 - ε₁ / 2 ≤ (1 - ε₁ / 8) ^ 3 :=
        (by push_cast; linarith only [hε₁.le] : 1 - ε₁ / 2 ≤ 1 - ((3 : ℕ) : ℝ) * (ε₁ / 8)).trans
          (one_sub_mul_le_pow (by positivity) (by linarith only [hε₁_le]) 3)
      have htail : (1 - ε₁ / 2) * (m₀ : ℝ) * (κ / (1 - κ)) ≤
          ∑ s ∈ Finset.Icc 1 (sCap n), (s : ℝ) * countRV (E s) A :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_eps (Nat.cast_nonneg _))
          (div_nonneg hκ0.le (by linarith only [hκ4]))).trans hsum_lo
      rw [← hκ_eq]
      linarith only [hdet, htail, show (1 + κ / (1 - κ)) * (m₀ : ℝ) * (1 - ε₁ / 2) =
        (m₀ : ℝ) * (1 - ε₁ / 2) + (1 - ε₁ / 2) * (m₀ : ℝ) * (κ / (1 - κ)) by ring,
        show (m₀ : ℝ) * (1 - ε₁ / 2) ≤ m₀ by nlinarith only [hε₁]]
    exact scale_twin_lower (by positivity) (Nat.cast_nonneg m₀) hnR hk_pos (Nat.cast_nonneg N)
      le_rfl (by linarith only [hε₁_le]) hN_n_bound htot1
  linarith only [hBad_le, probReal_add_probReal_compl (μ := μ)
    (MeasurableSet.of_discrete (s := Bad)), measureReal_mono (μ := μ) hgood_sub]

/-- Uniform Round-2 boosting theorem: given `2 ≤ r ≤ k` and a lower bound
`lam * n ≤ maxTwinLen r W'` with probability `≥ 1 - δ / 2` on `W(n; M₁, ..., M_k)`, the two-round
model `W(n + M_{k+1}; M₁, ..., M_{k+1})` with `|M_{k+1} - n / k| ≤ C₁ √n` achieves twins of
length `(1 + 1 / ((k + 1)^r - 1)) * (lam * k / (k + 1)) * (n + M_{k+1}) * (1 - ε)` with
probability `≥ 1 - δ`, uniformly in `M` and `lam > 0` for `n ≥ n₀`. -/
theorem boosting_round2_uniform {r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C₁ ε δ : ℝ} (hC₁ : 0 < C₁) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (M : Fin (k + 1) → ℕ)
      (hsum : ∑ c : Fin (k + 1), M c = n + M (Fin.last k)),
      |(M (Fin.last k) : ℝ) - (n : ℝ) / k| ≤ C₁ * Real.sqrt n →
      ∀ (lam : ℝ), 0 < lam →
        1 - δ / 2 ≤ (fixedCountWordMeasure (fun c ↦ M c.castSucc)
          (sum_castSucc_of_sum_add M hsum)).real
            {W' | lam * n ≤ (maxTwinLen r W' : ℝ)} →
        1 - δ ≤ (fixedCountWordMeasure M hsum).real
          {W | (1 + 1 / (((k + 1 : ℝ) ^ r) - 1)) * (lam * k / (k + 1)) *
            ((n + M (Fin.last k) : ℕ) : ℝ) * (1 - ε) ≤ (maxTwinLen r W : ℝ)} := by
  have hkr4 : (4 : ℝ) ≤ (k + 1 : ℝ) ^ r := four_le_add_one_pow hr (by omega)
  have hkr_sub : 0 < (k + 1 : ℝ) ^ r - 1 := by linarith
  have hc0 : 0 ≤ 1 + 1 / (((k + 1 : ℝ) ^ r) - 1) := by positivity
  have hc : 1 + 1 / (((k + 1 : ℝ) ^ r) - 1) ≤ 3 / 2 := by
    linarith [one_div_le_one_div_of_le (by norm_num) (by linarith : (2 : ℝ) ≤ (k + 1 : ℝ) ^ r - 1)]
  exact twoRound_boosting_core hr hrk hc0 hc hC₁ hε hδ
    fun hε₁ hε₁_le hδ₁ hδ₁_le ↦ round2_providers_concentration hr hrk hC₁ hε₁ hε₁_le hδ₁ hδ₁_le

/-- Lemma 3.4 (`\label{k2k+1}`, Boosting Lemma): sequence form with `η =o[atTop] 1`. -/
theorem boosting_lemma {r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (M : ℕ → Fin (k + 1) → ℕ) (hsum : ∀ n, ∑ c : Fin k, M n c.castSucc = n)
    (hM : (fun n ↦ (M n (Fin.last k) : ℝ) - (n : ℝ) / k) =O[atTop] (fun n ↦ Real.sqrt n))
    (lam : ℕ → ℝ) (hlam : ∀ᶠ n in atTop, 0 < lam n)
    (hW' : Tendsto (fun n ↦ (fixedCountWordMeasure (fun c ↦ M n c.castSucc) (hsum n)).real
      {W' | lam n * n ≤ (maxTwinLen r W' : ℝ)}) atTop (𝓝 1)) :
    ∃ η : ℕ → ℝ, η =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      Tendsto (fun n ↦ (fixedCountWordMeasure (M n)
        (sum_add_of_sum_castSucc (M n) (hsum n))).real
          {W | (1 + 1 / (((k + 1 : ℝ) ^ r) - 1)) * (lam n * k / (k + 1)) *
            ((n + M n (Fin.last k) : ℕ) : ℝ) * (1 - η n) ≤ (maxTwinLen r W : ℝ)})
        atTop (𝓝 1) :=
  seq_boosting_from_uniform _ M hsum hM lam hlam hW'
    (fun hC₁ hε hδ ↦ boosting_round2_uniform hr hrk hC₁ hε hδ)

end BoostingLemma

/-! ### 5. Remark 3.6: Single-Variable Boosting Variant -/

section SimplerVariant

private lemma nonempty_bin_algebra_bounds {N M' r : ℕ} (hM' : 0 < M')
    (hMN : M' ≤ N) (hbound : 2 * r ≤ M') (herr : ((2 * r : ℕ) : ℝ) ^ 2 / (2 * M') ≤ 1 / 4) :
    let q : ℝ := (M' : ℝ) / N
    let p₁ : ℝ := binTailProb N M' r
    let p₂ : ℝ := binTailProb N M' (2 * r)
    let e : ℝ := ((2 * r : ℕ) : ℝ) ^ 2 / (2 * M')
    (3 / 4) * q ^ r ≤ p₁ ∧ |p₂ - p₁ ^ 2| / p₁ ^ 2 ≤ 12 * e ∧ q ^ r * (1 - e) ≤ p₁ := by
  dsimp only
  set q : ℝ := (M' : ℝ) / N
  set p₁ : ℝ := binTailProb N M' r
  set p₂ : ℝ := binTailProb N M' (2 * r)
  set e : ℝ := ((2 * r : ℕ) : ℝ) ^ 2 / (2 * M')
  have hN_pos : 0 < N := lt_of_lt_of_le hM' hMN
  have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr hM') (Nat.cast_pos.mpr hN_pos)
  have hr_le : r ≤ M' := le_trans (by omega) hbound
  have hp1_abs : |p₁ - q ^ r| ≤ q ^ r * e :=
    (abs_binTailProb_sub_pow_le hM' hr_le hMN).trans
      (by dsimp only [e]; gcongr; exact_mod_cast (by omega : r ≤ 2 * r))
  have hp2_abs : |p₂ - q ^ (2 * r)| ≤ q ^ (2 * r) * e := abs_binTailProb_sub_pow_le hM' hbound hMN
  have hp1_e : q ^ r * (1 - e) ≤ p₁ := by
    have := (abs_le.mp hp1_abs).1; linarith
  have hp1_lo : (3 / 4) * q ^ r ≤ p₁ := by
    have := (abs_le.mp hp1_abs).1; nlinarith only [this, herr, pow_nonneg hq_pos.le r]
  have hp1_pos : 0 < p₁ := lt_of_lt_of_le (by positivity) hp1_lo
  have hp1_hi : p₁ ≤ q ^ r := by
    dsimp only [p₁]; rw [binTailProb_of_le hr_le]; exact choose_sub_div_choose_le_pow hr_le hMN
  have hq2r_eq : q ^ (2 * r) = (q ^ r) ^ 2 := by rw [← pow_mul]; ring_nf
  have hdiff : |p₂ - p₁ ^ 2| ≤ 3 * (q ^ r) ^ 2 * e := by
    rw [hq2r_eq] at hp2_abs
    have htri : |p₂ - p₁ ^ 2| ≤ |p₂ - (q ^ r) ^ 2| + |(q ^ r) ^ 2 - p₁ ^ 2| := by
      rw [show p₂ - p₁ ^ 2 = (p₂ - (q ^ r) ^ 2) + ((q ^ r) ^ 2 - p₁ ^ 2) by ring]
      exact abs_add_le _ _
    have hsq : |(q ^ r) ^ 2 - p₁ ^ 2| ≤ (q ^ r * e) * (2 * q ^ r) := by
      rw [show (q ^ r) ^ 2 - p₁ ^ 2 = (q ^ r - p₁) * (q ^ r + p₁) by ring, abs_mul,
        abs_of_pos (add_pos (pow_pos hq_pos r) hp1_pos), abs_sub_comm]
      exact mul_le_mul hp1_abs (by linarith only [hp1_hi]) (by positivity) (by positivity)
    linarith only [htri, hp2_abs, hsq, show (q ^ r * e) * (2 * q ^ r) = 2 * (q ^ r) ^ 2 * e by ring]
  have hratio : |p₂ - p₁ ^ 2| / p₁ ^ 2 ≤ 12 * e := by
    rw [div_le_iff₀ (sq_pos_of_pos hp1_pos)]
    have hsq_p : (9 / 16 : ℝ) * (q ^ r) ^ 2 ≤ p₁ ^ 2 := by
      nlinarith only [hp1_lo, pow_nonneg hq_pos.le r]
    have he_nn : 0 ≤ e := by dsimp only [e]; positivity
    nlinarith only [hdiff, hsq_p, he_nn]
  exact ⟨hp1_lo, hratio, hp1_e⟩

private lemma round2_nonempty_concentration {r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C₁ ε₁ δ₁ : ℝ} (hC₁ : 0 < C₁) (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 2)
    (hδ₁ : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (M' : ℕ), |(M' : ℝ) - (n : ℝ) / k| ≤ C₁ * Real.sqrt n →
      ∀ {m₀ : ℕ} {v : Fin n → Fin k}, (n : ℝ) / (2 * r * k) ≤ m₀ → IsRTwinFamily r m₀ v →
        1 - δ₁ / 2 ≤ (Measure.uniformOfFinset
          ((Finset.univ : Finset (Fin (n + M'))).powersetCard n)).real
          {A | (1 + 1 / (k + 1 : ℝ) ^ r) * (m₀ : ℝ) * ((k : ℝ) / (k + 1)) *
            ((n + M' : ℕ) : ℝ) / n * (1 - ε₁) ≤
            (maxTwinLen r (insertLastLetterWord A v) : ℝ)} := by
  have hk2 : 2 ≤ k := hr.trans hrk
  have hk_pos : (0 : ℝ) < k := by positivity
  let M_big : ℝ := max (max (4 * k * C₁) (max (4 * C₁ / ε₁) (8 * r * (k + 1) * C₁ / ε₁)))
    (max (1024 * (r : ℝ) * k * (4 * k : ℝ) ^ r / (ε₁ ^ 2 * δ₁))
      (12288 * (r : ℝ) ^ 2 * k / (ε₁ ^ 2 * δ₁)))
  filter_upwards [eventually_ge_atTop (4 * r * (k + 1)), eventually_log_ge 1,
    eventually_mul_log_pow_le_sqrt4 0 M_big] with n hn4 hlog1 hl0 M' hdev m₀ v hm₀_lo F
  rw [pow_zero, mul_one] at hl0
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn4
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hx4_x1 : Real.sqrt (Real.sqrt n) ≤ Real.sqrt n := sqrt4_le_sqrt hn_pos
  have hx_n : Real.sqrt (Real.sqrt n) ≤ n := hx4_x1.trans (sqrt_le_nat hn_pos)
  obtain ⟨hM'_lo, hM'_pos, hq_lo, _, hN_n_bound, hq_prox⟩ :=
    fixedCount_dev_bounds hk2 hn_pos hC₁ hε₁
      (((le_max_left _ _).trans (le_max_left _ _)).trans (hl0.trans hx4_x1))
      (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans
        (hl0.trans hx4_x1)) hdev
  have h2r_le_M' : 2 * r ≤ M' := by
    have h1 : 2 * (r : ℝ) ≤ (n : ℝ) / (2 * k) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (by nlinarith only [hn4] : 2 * r * (2 * k) ≤ n)
    exact_mod_cast h1.trans hM'_lo
  set N := n + M'
  have ht1_le : 1024 * (r : ℝ) * k * (4 * k : ℝ) ^ r / (ε₁ ^ 2 * δ₁) ≤ n :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hl0.trans hx_n)
  have he_le : ((2 * r : ℕ) : ℝ) ^ 2 / (2 * M') ≤ (ε₁ ^ 2 * δ₁) / 3072 := by
    have hA : 12288 * (r : ℝ) ^ 2 * k / (ε₁ ^ 2 * δ₁) ≤ n :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (hl0.trans hx_n)
    rw [div_le_iff₀ (by positivity)] at hA
    have hden : (n : ℝ) / k ≤ 2 * M' := by
      rw [show (n : ℝ) / k = 2 * ((n : ℝ) / (2 * k)) by ring]
      exact mul_le_mul_of_nonneg_left hM'_lo zero_le_two
    calc ((2 * r : ℕ) : ℝ) ^ 2 / (2 * M') = 4 * (r : ℝ) ^ 2 / (2 * M') := by push_cast; ring
      _ ≤ 4 * (r : ℝ) ^ 2 / ((n : ℝ) / k) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ (ε₁ ^ 2 * δ₁) / 3072 := by
          rw [div_div_eq_mul_div, div_le_div_iff₀ hnR (by norm_num)]; linarith only [hA]
  have herr_le : ((2 * r : ℕ) : ℝ) ^ 2 / (2 * M') ≤ 1 / 4 :=
    he_le.trans (by nlinarith only [sq_nonneg ε₁, hε₁, hε₁_le, hδ₁, hδ₁_le])
  have hq_r_lo : 1 / (k + 1 : ℝ) ^ r * (1 - ε₁ / 8) ≤ ((M' : ℝ) / N) ^ r := by
    set u : ℝ := 1 / (k + 1 : ℝ)
    have hC_rk := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans
      (hl0.trans hx4_x1)
    rw [div_le_iff₀ hε₁] at hC_rk
    have hrkC : (r : ℝ) * (k + 1 : ℝ) * (C₁ / Real.sqrt n) ≤ ε₁ / 8 := by
      rw [show (r : ℝ) * (k + 1 : ℝ) * (C₁ / Real.sqrt n) =
        ((r : ℝ) * (k + 1 : ℝ) * C₁) / Real.sqrt n by ring, div_le_iff₀ (Real.sqrt_pos.mpr hnR)]
      linarith only [hC_rk]
    have hη1 : (k + 1 : ℝ) * (C₁ / Real.sqrt n) ≤ 1 := by
      have hkC_nn : 0 ≤ (k + 1 : ℝ) * (C₁ / Real.sqrt n) :=
        mul_nonneg (by positivity) (le_trans (abs_nonneg _) hq_prox)
      nlinarith only [show (1 : ℝ) ≤ r by exact_mod_cast (by omega : 1 ≤ r), hkC_nn, hrkC, hε₁_le]
    have hq_ge : u * (1 - (k + 1 : ℝ) * (C₁ / Real.sqrt n)) ≤ (M' : ℝ) / N := by
      have h2 : u * (1 - (k + 1 : ℝ) * (C₁ / Real.sqrt n)) = u - C₁ / Real.sqrt n := by
        dsimp only [u]; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
      linarith only [(abs_le.mp hq_prox).1, h2]
    have hur : 1 / (k + 1 : ℝ) ^ r = u ^ r := by simp [u]
    calc 1 / (k + 1 : ℝ) ^ r * (1 - ε₁ / 8) = u ^ r * (1 - ε₁ / 8) := by rw [hur]
      _ ≤ u ^ r * (1 - (k + 1 : ℝ) * (C₁ / Real.sqrt n)) ^ r := by
          gcongr
          exact le_trans (by linarith only [hrkC]) (one_sub_mul_le_pow (by positivity) hη1 r)
      _ = (u * (1 - (k + 1 : ℝ) * (C₁ / Real.sqrt n))) ^ r := (mul_pow _ _ _).symm
      _ ≤ ((M' : ℝ) / N) ^ r :=
          pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith only [hη1])) hq_ge r
  let μ := Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n)
  have hn_le : n ≤ N := Nat.le_add_right n M'
  have hprobμ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOfFinset_powersetCard hn_le
  have hm₀_pos : 0 < m₀ := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm₀_lo)
  let Ev (ℓ : Fin m₀) : Set (Finset (Fin N)) := {A | 1 ≤ minBinCount A F ℓ}
  let p₁ : ℝ := binTailProb N M' r
  let p₂ : ℝ := binTailProb N M' (2 * r)
  have hsub_N : N - n = M' := Nat.add_sub_cancel_left n M'
  have h1 : ∀ ℓ, μ.real (Ev ℓ) = p₁ := fun ℓ ↦ by
    simpa [Ev, p₁, μ, hsub_N] using
      uniformOfFinset_powersetCard_s_le_minBinCount hn_le (by omega) F ℓ 1
  have h2 : ∀ ℓ₁ ℓ₂, ℓ₁ ≠ ℓ₂ → μ.real (Ev ℓ₁ ∩ Ev ℓ₂) = p₂ := fun ℓ₁ ℓ₂ hℓ ↦ by
    have h := uniformOfFinset_powersetCard_two_s_le_minBinCount hn_le (by omega) F hℓ 1 1
    rw [show r * 1 + r * 1 = 2 * r by ring] at h
    simpa [Ev, p₂, μ, hsub_N, Set.inter_def] using h
  obtain ⟨hp1_lo, hratio, hp1_e⟩ :=
    nonempty_bin_algebra_bounds hM'_pos (Nat.le_add_left M' n) h2r_le_M' herr_le
  have hp1_pos : 0 < p₁ := lt_of_lt_of_le (by positivity) hp1_lo
  have hcheb := countRV_chebyshev hn_le hm₀_pos Ev hp1_pos (show 0 < ε₁ / 8 by positivity) h1 h2
  have hq_r_ge : ((4 * k : ℝ) ^ r)⁻¹ ≤ ((M' : ℝ) / N) ^ r := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) (by rw [← one_div]; exact hq_lo) r
  have ht1_bound : (1 / ((m₀ : ℝ) * p₁)) / (ε₁ / 8) ^ 2 ≤ δ₁ / 4 := by
    have h3 : (n : ℝ) / (2 * r * k) * ((3 / 4) * ((4 * k : ℝ) ^ r)⁻¹) ≤ (m₀ : ℝ) * p₁ :=
      mul_le_mul hm₀_lo (le_trans (mul_le_mul_of_nonneg_left hq_r_ge (by positivity)) hp1_lo)
        (by positivity) (Nat.cast_nonneg m₀)
    have hsimp : 1024 * (r : ℝ) * k * (4 * k : ℝ) ^ r / (ε₁ ^ 2 * δ₁) *
        (1 / (2 * r * k) * (3 / 4) * ((4 * k : ℝ) ^ r)⁻¹) = 384 / (ε₁ ^ 2 * δ₁) := by
      have hB_ne : (4 * (k : ℝ)) ^ r ≠ 0 := by positivity
      field_simp [hk_pos.ne', (show (r : ℝ) ≠ 0 by positivity), hB_ne, hε₁.ne', hδ₁.ne']; norm_num
    have h4 : 384 / (ε₁ ^ 2 * δ₁) ≤ (n : ℝ) / (2 * r * k) * ((3 / 4) * ((4 * k : ℝ) ^ r)⁻¹) := by
      rw [← hsimp, show (n : ℝ) / (2 * r * k) * ((3 / 4) * ((4 * k : ℝ) ^ r)⁻¹) =
        (n : ℝ) * (1 / (2 * r * k) * (3 / 4) * ((4 * k : ℝ) ^ r)⁻¹) by ring]
      exact mul_le_mul_of_nonneg_right ht1_le (by positivity)
    have hm₀p1_ge : 384 ≤ (m₀ : ℝ) * p₁ * (ε₁ ^ 2 * δ₁) :=
      (div_le_iff₀ (by positivity)).mp (h4.trans h3)
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hm₀p1_ge]
  have ht2_bound : (|p₂ - p₁ ^ 2| / p₁ ^ 2) / (ε₁ / 8) ^ 2 ≤ δ₁ / 4 :=
    calc (|p₂ - p₁ ^ 2| / p₁ ^ 2) / (ε₁ / 8) ^ 2
        ≤ (12 * (((2 * r : ℕ) : ℝ) ^ 2 / (2 * M'))) / (ε₁ / 8) ^ 2 := by gcongr
      _ ≤ (12 * ((ε₁ ^ 2 * δ₁) / 3072)) / (ε₁ / 8) ^ 2 := by gcongr
      _ = δ₁ / 4 := by field_simp [hε₁.ne', hδ₁.ne']; norm_num
  let Bad : Set (Finset (Fin N)) :=
    {A | countRV Ev A < (1 - ε₁ / 8) * ((m₀ : ℝ) * p₁)} ∪
      (((Finset.univ : Finset (Fin N)).powersetCard n : Set _)ᶜ)
  have hBad_le : μ.real Bad ≤ δ₁ / 2 :=
    (measureReal_union_le _ _).trans (by
      rw [uniformOfFinset_powersetCard_compl_zero hn_le, add_zero]
      exact hcheb.trans (by rw [add_div]; linarith only [ht1_bound, ht2_bound]))
  have hgood_sub : Badᶜ ⊆ {A : Finset (Fin N) |
      (1 + 1 / (k + 1 : ℝ) ^ r) * (m₀ : ℝ) * ((k : ℝ) / (k + 1)) *
        (N : ℝ) / n * (1 - ε₁) ≤ (maxTwinLen r (insertLastLetterWord A v) : ℝ)} := by
    intro A hA
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hA
    have hA_card : A.card = n := (Finset.mem_powersetCard.mp (not_not.mp hA.2)).2
    have hA_cnt : (1 - ε₁ / 8) * ((m₀ : ℝ) * p₁) ≤ countRV Ev A := not_lt.mp hA.1
    have hcount_eq : countRV Ev A =
        ((Finset.univ.filter fun ℓ : Fin m₀ ↦ 1 ≤ minBinCount A F ℓ).card : ℝ) := by
      classical
      simp only [countRV, Ev, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by by_cases hℓ : 1 ≤ minBinCount A F ℓ <;> simp [hℓ]
    have hdet : (m₀ : ℝ) + countRV Ev A ≤ (maxTwinLen r (insertLastLetterWord A v) : ℝ) := by
      have h0 : ((m₀ + (Finset.univ.filter fun ℓ : Fin m₀ ↦ 1 ≤ minBinCount A F ℓ).card : ℕ) : ℝ) ≤
          (maxTwinLen r (insertLastLetterWord A v) : ℝ) := by
        exact_mod_cast le_maxTwinLen_insertLastLetterWord_nonempty (by omega) F hA_card
      push_cast at h0; simpa only [← hcount_eq] using h0
    have he_le_eps8 : ((2 * r : ℕ) : ℝ) ^ 2 / (2 * M') ≤ ε₁ / 8 :=
      he_le.trans (by nlinarith only [hε₁.le, hε₁_le, hδ₁.le, hδ₁_le])
    have h1_p1 : (1 - ε₁ / 8) * (1 - ε₁ / 8) / (k + 1 : ℝ) ^ r ≤ p₁ :=
      calc (1 - ε₁ / 8) * (1 - ε₁ / 8) / (k + 1 : ℝ) ^ r
          = (1 / (k + 1 : ℝ) ^ r * (1 - ε₁ / 8)) * (1 - ε₁ / 8) := by ring
        _ ≤ ((M' : ℝ) / N) ^ r * (1 - ((2 * r : ℕ) : ℝ) ^ 2 / (2 * M')) :=
            mul_le_mul hq_r_lo (by linarith only [he_le_eps8])
              (by linarith only [hε₁_le]) (by positivity)
        _ ≤ p₁ := hp1_e
    have htot1 : (1 + 1 / (k + 1 : ℝ) ^ r) * (m₀ : ℝ) * (1 - ε₁ / 2) ≤
        (maxTwinLen r (insertLastLetterWord A v) : ℝ) := by
      have hcube : 1 - ε₁ / 2 ≤ (1 - ε₁ / 8) ^ 3 :=
        (by push_cast; linarith only [hε₁.le] : 1 - ε₁ / 2 ≤ 1 - ((3 : ℕ) : ℝ) * (ε₁ / 8)).trans
          (one_sub_mul_le_pow (by positivity) (by linarith only [hε₁_le]) 3)
      have h2_ge : (m₀ : ℝ) * (1 / (k + 1 : ℝ) ^ r) * (1 - ε₁ / 2) ≤ countRV Ev A :=
        (mul_le_mul_of_nonneg_left hcube (by positivity)).trans (by
          rw [show (m₀ : ℝ) * (1 / (k + 1 : ℝ) ^ r) * (1 - ε₁ / 8) ^ 3 =
            (1 - ε₁ / 8) * ((m₀ : ℝ) * ((1 - ε₁ / 8) * (1 - ε₁ / 8) / (k + 1 : ℝ) ^ r)) by ring]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1_p1 (Nat.cast_nonneg m₀))
            (by linarith only [hε₁_le])).trans hA_cnt)
      nlinarith only [hdet, h2_ge, show (m₀ : ℝ) * (1 - ε₁ / 2) ≤ m₀ by nlinarith only [hε₁]]
    exact scale_twin_lower (by positivity) (Nat.cast_nonneg m₀) hnR hk_pos (Nat.cast_nonneg N)
      le_rfl (by linarith only [hε₁_le]) hN_n_bound htot1
  linarith only [hBad_le, probReal_add_probReal_compl (μ := μ)
    (MeasurableSet.of_discrete (s := Bad)), measureReal_mono (μ := μ) hgood_sub]

/-- Uniform single-variable boosting variant (Remark 3.6 `\label{simpler}`), counting nonempty
`r`-tuples via `X = (Finset.univ.filter fun ℓ ↦ 1 ≤ minBinCount A F ℓ).card` and
`le_maxTwinLen_insertLastLetterWord_nonempty`. -/
theorem boosting_simpler_uniform {r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C₁ ε δ : ℝ} (hC₁ : 0 < C₁) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (M : Fin (k + 1) → ℕ)
      (hsum : ∑ c : Fin (k + 1), M c = n + M (Fin.last k)),
      |(M (Fin.last k) : ℝ) - (n : ℝ) / k| ≤ C₁ * Real.sqrt n →
      ∀ (lam : ℝ), 0 < lam →
        1 - δ / 2 ≤ (fixedCountWordMeasure (fun c ↦ M c.castSucc)
          (sum_castSucc_of_sum_add M hsum)).real
            {W' | lam * n ≤ (maxTwinLen r W' : ℝ)} →
        1 - δ ≤ (fixedCountWordMeasure M hsum).real
          {W | (1 + 1 / (k + 1 : ℝ) ^ r) * (lam * k / (k + 1)) *
            ((n + M (Fin.last k) : ℕ) : ℝ) * (1 - ε) ≤ (maxTwinLen r W : ℝ)} := by
  have hc : 1 + 1 / (k + 1 : ℝ) ^ r ≤ 3 / 2 := by
    have hkr4 : (4 : ℝ) ≤ (k + 1 : ℝ) ^ r := four_le_add_one_pow hr (by omega)
    linarith [one_div_le_one_div_of_le (by norm_num) hkr4]
  exact twoRound_boosting_core hr hrk (by positivity) hc hC₁ hε hδ
    fun hε₁ hε₁_le hδ₁ hδ₁_le ↦ round2_nonempty_concentration hr hrk hC₁ hε₁ hε₁_le hδ₁ hδ₁_le

/-- Sequence form of the single-variable boosting variant (Remark 3.6 `\label{simpler}`). -/
theorem boosting_simpler {r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (M : ℕ → Fin (k + 1) → ℕ) (hsum : ∀ n, ∑ c : Fin k, M n c.castSucc = n)
    (hM : (fun n ↦ (M n (Fin.last k) : ℝ) - (n : ℝ) / k) =O[atTop] (fun n ↦ Real.sqrt n))
    (lam : ℕ → ℝ) (hlam : ∀ᶠ n in atTop, 0 < lam n)
    (hW' : Tendsto (fun n ↦ (fixedCountWordMeasure (fun c ↦ M n c.castSucc) (hsum n)).real
      {W' | lam n * n ≤ (maxTwinLen r W' : ℝ)}) atTop (𝓝 1)) :
    ∃ η : ℕ → ℝ, η =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      Tendsto (fun n ↦ (fixedCountWordMeasure (M n)
        (sum_add_of_sum_castSucc (M n) (hsum n))).real
          {W | (1 + 1 / (k + 1 : ℝ) ^ r) * (lam n * k / (k + 1)) *
            ((n + M n (Fin.last k) : ℕ) : ℝ) * (1 - η n) ≤ (maxTwinLen r W : ℝ)})
        atTop (𝓝 1) :=
  seq_boosting_from_uniform _ M hsum hM lam hlam hW'
    (fun hC₁ hε hδ ↦ boosting_simpler_uniform hr hrk hC₁ hε hδ)

end SimplerVariant

end Papers.arxiv_2112_14197
