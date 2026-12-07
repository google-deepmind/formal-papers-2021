module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Günlü, Ueli Maurer, João Ribeiro,
   "Effects of Quantization on the Multiple-Round Secret-Key Capacity", arXiv:2105.01350 (v3),
   https://arxiv.org/abs/2105.01350. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01350.InteractiveMarkov

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Multi-Round Secret-Key Converse and Capacity Upper Bounds

This module proves the multiple-round interactive secret-key (SK) converse bound
`S^q(w, Q) ≤ I(X_q; Y_q | Z_q)` (Maurer 1993, cited in `arXiv:2105.01350v3`, Section III) via
Fano's inequality and the interactive Markov bound from `InteractiveMarkov`, and derives the
supremum upper bounds, nonnegativity, boundedness, singleton evaluation, and unquantized-Eve
monotonicity for `quantizedSKCapacity`, `quantizedSKCapacitySet`, `unquantizedEveSKCapacity`,
and `unquantizedEveSKCapacitySet` under standard Lean axioms.

## Main declarations

- `isAchievableQuantizedRate_le_condMutualInfoBits`, `quantizedSKCapacity_le_condMutualInfoBits`,
  `quantizedSKCapacitySet_le_sSup_condMutualInfoBits`,
  `unquantizedEveSKCapacity_le_quantizedSKCapacity`,
  `unquantizedEveSKCapacitySet_le_quantizedSKCapacitySet`: Fano converse and capacity bounds.

## Source correspondence

- `arXiv:2105.01350v3`, Section II (Definition 1 ``, Eq. (4)
  ``, Remark 1, Corollary 1 ``) and Section III
  (``, lines 403–414, Eq. (5) ``).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2105_01350

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

public section

/-! ### Fano Converse and Secret-Key Capacity Upper Bounds -/

private lemma measurable_fst_sourceZq {n ℓ : ℕ} (P : SKProtocol n ℓ) :
    Measurable (fun ω : ProtocolSpace P ↦ sourceZq ω.1) :=
  measurable_sourceZq.comp measurable_fst

/-- Every achievable quantized secret-key rate `R` at `(w, Q)` is bounded above by the
single-letter conditional mutual information `I(X_q; Y_q | Z_q)` in bits. -/
theorem isAchievableQuantizedRate_le_condMutualInfoBits {w Q R : ℝ}
    (h : IsAchievableQuantizedRate w Q R) :
    R ≤ condMutualInfoBits singleXq singleYq singleZq (satelliteSingleMeasure w Q) := by
  by_cases hR : R ≤ 0
  · exact hR.trans (condMutualInfoBits_nonneg measurable_singleXq.aemeasurable
      measurable_singleYq.aemeasurable measurable_singleZq.aemeasurable)
  push Not at hR
  set I0 := condMutualInfoBits singleXq singleYq singleZq (satelliteSingleMeasure w Q)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : ∀ δ : ℝ, 0 < δ → δ < 2⁻¹ →
      R * (1 - δ) ≤ I0 + 2 * δ + Real.binEntropy δ / Real.log 2 := by
    intro δ hδ_pos hδ_lt
    obtain ⟨n, ℓ, hn, _, P, hrate, hrel, hunif, hsec⟩ :=
      (isAchievableQuantizedRate_iff w Q R).mp h δ hδ_pos
    set μ := protocolMeasure w Q P
    have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_one
    have hcard : 2 ≤ Fintype.card P.Key := by
      by_contra hlt; push Not at hlt
      have hc1 : Fintype.card P.Key = 1 := le_antisymm (Nat.lt_succ_iff.mp hlt) P.card_key_pos
      rw [hrate, P.rate_def, hc1, Nat.cast_one, Real.log_one, zero_div] at hR
      exact lt_irrefl 0 hR
    have hlog_card : Real.log (Fintype.card P.Key) = (n : ℝ) * R * Real.log 2 := by
      have hden : (n : ℝ) * Real.log 2 ≠ 0 := (mul_pos hn_pos hlog2).ne'
      rw [hrate, P.rate_def]; field_simp [hden]
    have hunif' : ((n : ℝ) * R - δ) * Real.log 2 ≤ shannonEntropyRVReal P.outputKeyA μ := by
      rwa [P.keyEntropyBits_def, shannonEntropyBits_def, le_div_iff₀ hlog2] at hunif
    let E : ProtocolSpace P → (Fin (2 * ℓ) → P.Msg) × (Fin n → Bool) :=
      fun ω ↦ (P.transcript ω, sourceZq ω.1)
    have hE : Measurable E := P.measurable_transcript.prodMk (measurable_fst_sourceZq P)
    have hKA := P.measurable_outputKeyA
    have hKB := P.measurable_outputKeyB
    have hsec' : shannonEntropyRVReal P.outputKeyA μ - condEntropyRVReal P.outputKeyA E μ ≤
        δ * Real.log 2 := by
      rw [P.quantizedEveLeakage_def] at hsec
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsec
      rwa [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hKA.aemeasurable hE.aemeasurable,
        ENNReal.toReal_ofReal (mul_nonneg hδ_pos.le hlog2.le)] at htoReal
    have hchain : condEntropyRVReal P.outputKeyA E μ ≤
        condMutualInfoRVReal P.outputKeyA P.outputKeyB E μ +
          condEntropyRVReal P.outputKeyA P.outputKeyB μ := by
      have hsub := condMutualInfoRVReal_eq_cond_sub (P := μ) hKA.aemeasurable hKB.aemeasurable
        hE.aemeasurable
      have hcomp : (Prod.fst ∘ fun ω ↦ (P.outputKeyB ω, E ω)) = P.outputKeyB := by
        funext ω; rfl
      have hdrop := condEntropyRVReal_le_comp_right (P := μ) hKA.aemeasurable
        (hKB.prodMk hE).aemeasurable
        (measurable_fst (α := P.Key) (β := (Fin (2 * ℓ) → P.Msg) × (Fin n → Bool)))
      rw [hcomp] at hdrop
      linarith
    have hfano : condEntropyRVReal P.outputKeyA P.outputKeyB μ ≤
        Real.binEntropy δ + δ * ((n : ℝ) * R * Real.log 2) := by
      have hf0 := condEntropyRVReal_le_binEntropy_add_mul_log (P := μ) hcard hKA.aemeasurable
        hKB.aemeasurable measurable_id
      have herr_eq : μ.real {ω | id (P.outputKeyB ω) ≠ P.outputKeyA ω} =
          P.reliabilityError w Q := by
        rw [P.reliabilityError_def]; congr 1; ext ω; simp [ne_comm]
      rw [herr_eq] at hf0
      let pe := P.reliabilityError w Q
      have hpe_nonneg : 0 ≤ pe := by
        dsimp only [pe]; rw [P.reliabilityError_def]; exact measureReal_nonneg
      have hbin_le : Real.binEntropy pe ≤ Real.binEntropy δ :=
        Real.binEntropy_strictMonoOn.monotoneOn
          ⟨hpe_nonneg, hrel.trans hδ_lt.le⟩ ⟨hδ_pos.le, hδ_lt.le⟩ hrel
      have hc2 : (2 : ℝ) ≤ (Fintype.card P.Key : ℝ) := by exact_mod_cast hcard
      have hlog_sub : Real.log ((Fintype.card P.Key : ℝ) - 1) ≤ (n : ℝ) * R * Real.log 2 := by
        rw [← hlog_card]; exact Real.log_le_log (by linarith) (by linarith)
      have hmul_le : pe * Real.log ((Fintype.card P.Key : ℝ) - 1) ≤
          δ * ((n : ℝ) * R * Real.log 2) :=
        mul_le_mul hrel hlog_sub (Real.log_nonneg (by linarith)) hδ_pos.le
      linarith
    have hmarkov : condMutualInfoRVReal P.outputKeyA P.outputKeyB E μ ≤
        (n : ℝ) * (I0 * Real.log 2) := by
      have hI0 : condMutualInfoRVReal singleXq singleYq singleZq (satelliteSingleMeasure w Q) =
          I0 * Real.log 2 := by
        dsimp [I0]; rw [condMutualInfoBits_def, div_mul_cancel₀ _ hlog2.ne']
      rw [← hI0]; exact P.condMutualInfoRVReal_outputKey_le w Q
    have hrem_le : 2 * δ * Real.log 2 + Real.binEntropy δ ≤
        (n : ℝ) * (2 * δ * Real.log 2 + Real.binEntropy δ) :=
      le_mul_of_one_le_left
        (add_nonneg (by positivity) (Real.binEntropy_nonneg hδ_pos.le (by linarith))) hn_one
    have hmul_n : (n : ℝ) * (R * (1 - δ) * Real.log 2) ≤
        (n : ℝ) * ((I0 + 2 * δ) * Real.log 2 + Real.binEntropy δ) := by linarith
    have hdiv_n : R * (1 - δ) * Real.log 2 ≤ (I0 + 2 * δ) * Real.log 2 + Real.binEntropy δ :=
      le_of_mul_le_mul_left hmul_n hn_pos
    rw [show I0 + 2 * δ + Real.binEntropy δ / Real.log 2 =
        ((I0 + 2 * δ) * Real.log 2 + Real.binEntropy δ) / Real.log 2 by field_simp [hlog2.ne']]
    rwa [le_div_iff₀ hlog2]
  let δseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 3)⁻¹
  have hδ_tendsto : Filter.Tendsto δseq Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop 3 tendsto_natCast_atTop_atTop)
  have hLHS : Filter.Tendsto (fun k ↦ R * (1 - δseq k)) Filter.atTop (nhds (R * (1 - 0))) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto 0).comp hδ_tendsto
  have hRHS : Filter.Tendsto (fun k ↦ I0 + 2 * δseq k + Real.binEntropy (δseq k) / Real.log 2)
      Filter.atTop (nhds (I0 + 2 * 0 + Real.binEntropy 0 / Real.log 2)) :=
    (((continuous_const.add (continuous_const.mul continuous_id)).add
      (Real.binEntropy_continuous.div_const (Real.log 2))).tendsto 0).comp hδ_tendsto
  have hev : ∀ᶠ k in Filter.atTop,
      R * (1 - δseq k) ≤ I0 + 2 * δseq k + Real.binEntropy (δseq k) / Real.log 2 :=
    Filter.Eventually.of_forall fun k ↦ by
      have hk_gt : (2 : ℝ) < (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact hbound (δseq k) (inv_pos.mpr (by positivity)) (inv_strictAnti₀ (by norm_num) hk_gt)
  have hlim := le_of_tendsto_of_tendsto hLHS hRHS hev
  rw [Real.binEntropy_zero, zero_div] at hlim
  linarith

/-- The set of achievable quantized SK rates at `(w, Q)` is bounded above. -/
theorem bddAbove_isAchievableQuantizedRate (w Q : ℝ) :
    BddAbove {R : ℝ | IsAchievableQuantizedRate w Q R} :=
  ⟨condMutualInfoBits singleXq singleYq singleZq (satelliteSingleMeasure w Q),
    fun _ hR ↦ isAchievableQuantizedRate_le_condMutualInfoBits hR⟩

/-- The set of achievable unquantized-Eve SK rates at `(w, Q)` is bounded above. -/
theorem bddAbove_isAchievableUnquantizedEveRate (w Q : ℝ) :
    BddAbove {R : ℝ | IsAchievableUnquantizedEveRate w Q R} :=
  ⟨condMutualInfoBits singleXq singleYq singleZq (satelliteSingleMeasure w Q),
    fun _ hR ↦ isAchievableQuantizedRate_le_condMutualInfoBits
      (isAchievableQuantizedRate_of_unquantizedEve hR)⟩

/-- Nonnegativity of `quantizedSKCapacity w Q`. -/
theorem quantizedSKCapacity_nonneg (w Q : ℝ) : 0 ≤ quantizedSKCapacity w Q := by
  rw [quantizedSKCapacity_def]
  exact le_csSup (bddAbove_isAchievableQuantizedRate w Q) (zero_isAchievableQuantizedRate w Q)

/-- Nonnegativity of `unquantizedEveSKCapacity w Q`. -/
theorem unquantizedEveSKCapacity_nonneg (w Q : ℝ) : 0 ≤ unquantizedEveSKCapacity w Q := by
  rw [unquantizedEveSKCapacity_def]
  exact le_csSup (bddAbove_isAchievableUnquantizedEveRate w Q)
    (zero_isAchievableUnquantizedEveRate w Q)

/-- **Single-amplitude SK capacity converse**: `S^q(w, Q) ≤ I(X_q; Y_q | Z_q)`. -/
theorem quantizedSKCapacity_le_condMutualInfoBits (w Q : ℝ) :
    quantizedSKCapacity w Q ≤
      condMutualInfoBits singleXq singleYq singleZq (satelliteSingleMeasure w Q) := by
  rw [quantizedSKCapacity_def]
  exact csSup_le ⟨0, zero_isAchievableQuantizedRate w Q⟩
    fun _ hR ↦ isAchievableQuantizedRate_le_condMutualInfoBits hR

/-- Allowing Eve to retain her unquantized observations `Z^n` cannot increase the SK capacity. -/
theorem unquantizedEveSKCapacity_le_quantizedSKCapacity (w Q : ℝ) :
    unquantizedEveSKCapacity w Q ≤ quantizedSKCapacity w Q := by
  rw [unquantizedEveSKCapacity_def, quantizedSKCapacity_def]
  exact csSup_le_csSup (bddAbove_isAchievableQuantizedRate w Q)
    ⟨0, zero_isAchievableUnquantizedEveRate w Q⟩
    fun _ hR ↦ isAchievableQuantizedRate_of_unquantizedEve hR

/-- The quantized SK capacity `S^q(w, Q)` is at most `1` bit per symbol. -/
theorem quantizedSKCapacity_le_one (w Q : ℝ) : quantizedSKCapacity w Q ≤ 1 :=
  (quantizedSKCapacity_le_condMutualInfoBits w Q).trans (condMutualInfoBits_single_le_one w Q)

/-- The image of any amplitude set `W` under `w ↦ quantizedSKCapacity w Q` is bounded above. -/
theorem bddAbove_image_quantizedSKCapacity (W : Set ℝ) (Q : ℝ) :
    BddAbove ((fun w ↦ quantizedSKCapacity w Q) '' W) :=
  ⟨1, by rintro _ ⟨w, _, rfl⟩; exact quantizedSKCapacity_le_one w Q⟩

/-- The image of any amplitude set `W` under `w ↦ unquantizedEveSKCapacity w Q` is bounded
above. -/
theorem bddAbove_image_unquantizedEveSKCapacity (W : Set ℝ) (Q : ℝ) :
    BddAbove ((fun w ↦ unquantizedEveSKCapacity w Q) '' W) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  exact (unquantizedEveSKCapacity_le_quantizedSKCapacity w Q).trans
    (quantizedSKCapacity_le_one w Q)

/-- The image of any amplitude set `W` under `w ↦ I(X_q; Y_q | Z_q)` in bits is bounded above. -/
theorem bddAbove_image_condMutualInfoBits (W : Set ℝ) (Q : ℝ) :
    BddAbove ((fun w ↦ condMutualInfoBits singleXq singleYq singleZq
      (satelliteSingleMeasure w Q)) '' W) :=
  ⟨1, by rintro _ ⟨w, _, rfl⟩; exact condMutualInfoBits_single_le_one w Q⟩

/-- Nonnegativity of `quantizedSKCapacitySet W Q` for any amplitude set `W`. -/
theorem quantizedSKCapacitySet_nonneg (W : Set ℝ) (Q : ℝ) : 0 ≤ quantizedSKCapacitySet W Q := by
  rw [quantizedSKCapacitySet_def]
  exact Real.sSup_nonneg (by rintro _ ⟨w, _, rfl⟩; exact quantizedSKCapacity_nonneg w Q)

/-- Nonnegativity of `unquantizedEveSKCapacitySet W Q` for any amplitude set `W`. -/
theorem unquantizedEveSKCapacitySet_nonneg (W : Set ℝ) (Q : ℝ) :
    0 ≤ unquantizedEveSKCapacitySet W Q := by
  rw [unquantizedEveSKCapacitySet_def]
  exact Real.sSup_nonneg (by rintro _ ⟨w, _, rfl⟩; exact unquantizedEveSKCapacity_nonneg w Q)

/-- On a singleton amplitude set `{w}`, `quantizedSKCapacitySet {w} Q` equals
`quantizedSKCapacity w Q`. -/
theorem quantizedSKCapacitySet_singleton (w Q : ℝ) :
    quantizedSKCapacitySet {w} Q = quantizedSKCapacity w Q := by
  rw [quantizedSKCapacitySet_def, Set.image_singleton, csSup_singleton]

/-- Over any amplitude set `W`, the unquantized-Eve SK capacity is bounded above by the quantized
SK capacity `S^q_W(Q)`. -/
theorem unquantizedEveSKCapacitySet_le_quantizedSKCapacitySet (W : Set ℝ) (Q : ℝ) :
    unquantizedEveSKCapacitySet W Q ≤ quantizedSKCapacitySet W Q := by
  rw [unquantizedEveSKCapacitySet_def, quantizedSKCapacitySet_def]
  rcases W.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (unquantizedEveSKCapacity_le_quantizedSKCapacity w Q).trans
      (le_csSup (bddAbove_image_quantizedSKCapacity W Q) ⟨w, hw, rfl⟩)

/-- **Amplitude-set SK capacity converse**: `S^q_W(Q) ≤ sup_{w ∈ W} I(X_q; Y_q | Z_q)` for every
amplitude set `W`. -/
theorem quantizedSKCapacitySet_le_sSup_condMutualInfoBits (W : Set ℝ) (Q : ℝ) :
    quantizedSKCapacitySet W Q ≤
      sSup ((fun w ↦ condMutualInfoBits singleXq singleYq singleZq
        (satelliteSingleMeasure w Q)) '' W) := by
  rw [quantizedSKCapacitySet_def]
  rcases W.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (quantizedSKCapacity_le_condMutualInfoBits w Q).trans
      (le_csSup (bddAbove_image_condMutualInfoBits W Q) ⟨w, hw, rfl⟩)

end

end Papers.arxiv_2105_01350
