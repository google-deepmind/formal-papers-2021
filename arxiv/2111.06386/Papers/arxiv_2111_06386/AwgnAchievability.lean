module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Graves, Allison Beemer, Jorg Kliewer,
   Oliver Kosut, Paul L. Yu, "Keyless Authentication for AWGN Channels", arXiv:2111.06386,
   https://arxiv.org/abs/2111.06386, DOI: https://doi.org/10.1109/tit.2022.3205886. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2111_06386.AwgnPairwiseBound
public import Papers.arxiv_2111_06386.Defs

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Shannon AWGN Channel Coding Theorem: Achievability

Proves `awgn_shannon_achievability`, the random-coding + expurgation direct coding theorem for
the point-to-point additive white Gaussian noise (AWGN) channel at any positive rate below
`awgnChannelCapacity a b`.

## Source correspondence

In `main.tex`:
- Section `sec:opparam`, Remark after `def:cap` (lines 552–557) and Appendix `app:cap`, Proof of
  `thm:cap` (lines 2514–2522): `awgn_shannon_achievability`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Real Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_06386

private def codewordScore (n K : ℕ) (hK : 0 < K) (a a' b η : ℝ)
    (c : Fin K → (Fin n → ℝ)) (m : Fin K) : ℝ :=
  (if (n : ℝ) * a < ∑ i : Fin n, (c m i) ^ 2 then (1 : ℝ) else 0) +
    (iidGaussian n b).real {z : Fin n → ℝ | awgnDecode n K hK a' b η c (c m + z) ≠ m}

private lemma codewordScore_nonneg (n K : ℕ) (hK : 0 < K) (a a' b η : ℝ)
    (c : Fin K → (Fin n → ℝ)) (m : Fin K) :
    0 ≤ codewordScore n K hK a a' b η c m := by
  dsimp [codewordScore]
  have h1 : 0 ≤ (if (n : ℝ) * a < ∑ i : Fin n, (c m i) ^ 2 then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  exact add_nonneg h1 measureReal_nonneg

private lemma integrable_codewordScore (n K : ℕ) (hK : 0 < K) (a a' b η : ℝ) (m : Fin K) :
    Integrable (fun c ↦ codewordScore n K hK a a' b η c m) (randomCodebookMeasure n K a') := by
  refine (integrable_const (2 : ℝ)).mono' ?_ (ae_of_all _ fun c ↦ ?_)
  · have hm1 : Measurable (fun c : Fin K → (Fin n → ℝ) ↦
        if (n : ℝ) * a < ∑ i : Fin n, (c m i) ^ 2 then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
        measurable_const measurable_const
    let E_m : Set ((Fin K → (Fin n → ℝ)) × (Fin n → ℝ)) :=
      {p | awgnDecode n K hK a' b η p.1 (p.1 m + p.2) ≠ m}
    have hE_m : MeasurableSet E_m := by
      have hmg : Measurable (fun p : (Fin K → (Fin n → ℝ)) × (Fin n → ℝ) ↦
          (awgnDecode n K hK a' b η p.1 (p.1 m + p.2), m)) :=
        ((measurable_awgnDecode n K hK a' b η).comp (measurable_fst.prodMk
          ((measurable_pi_apply m |>.comp measurable_fst).add measurable_snd))).prodMk
          measurable_const
      exact hmg (Set.toFinite {q : Fin K × Fin K | q.1 ≠ q.2}).measurableSet
    have hm2 : Measurable (fun c : Fin K → (Fin n → ℝ) ↦
        (iidGaussian n b).real {z : Fin n → ℝ | awgnDecode n K hK a' b η c (c m + z) ≠ m}) := by
      have heq : (fun c : Fin K → (Fin n → ℝ) ↦
          (iidGaussian n b).real {z : Fin n → ℝ | awgnDecode n K hK a' b η c (c m + z) ≠ m}) =
          fun c ↦ ∫ z : Fin n → ℝ, E_m.indicator (fun _ ↦ (1 : ℝ)) (c, z) ∂iidGaussian n b := by
        ext c
        have hslice : MeasurableSet (Prod.mk c ⁻¹' E_m) :=
          hE_m.preimage (measurable_const.prodMk measurable_id)
        change (iidGaussian n b).real (Prod.mk c ⁻¹' E_m) = _
        rw [← integral_indicator_one hslice]; rfl
      rw [heq]
      exact (StronglyMeasurable.integral_prod_right
        (f := fun (c : Fin K → (Fin n → ℝ)) (z : Fin n → ℝ) ↦
          E_m.indicator (fun _ ↦ (1 : ℝ)) (c, z))
        (Measurable.stronglyMeasurable (measurable_const.indicator hE_m))).measurable
    exact (hm1.add hm2).aestronglyMeasurable
  · dsimp [codewordScore]
    have h1_le : (if (n : ℝ) * a < ∑ i : Fin n, (c m i) ^ 2 then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have h1_nn : 0 ≤ (if (n : ℝ) * a < ∑ i : Fin n, (c m i) ^ 2 then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have h2_nn : 0 ≤ (iidGaussian n b).real
        {z : Fin n → ℝ | awgnDecode n K hK a' b η c (c m + z) ≠ m} := measureReal_nonneg
    have h2_le : (iidGaussian n b).real
        {z : Fin n → ℝ | awgnDecode n K hK a' b η c (c m + z) ≠ m} ≤ 1 := measureReal_le_one
    rw [abs_of_nonneg (by linarith)]; linarith

private lemma exists_low_score_codebook (n K : ℕ) (hK : 0 < K) {a a' b η B : ℝ}
    (hexp : ∀ m : Fin K,
      ∫ c, codewordScore n K hK a a' b η c m ∂randomCodebookMeasure n K a' ≤ B) :
    ∃ c₀ : Fin K → (Fin n → ℝ),
      (∑ m : Fin K, codewordScore n K hK a a' b η c₀ m) ≤ (K : ℝ) * B := by
  let avgScore : (Fin K → (Fin n → ℝ)) → ℝ :=
    fun c ↦ (K : ℝ)⁻¹ * ∑ m : Fin K, codewordScore n K hK a a' b η c m
  have hscore_int : ∀ m : Fin K, Integrable (fun c ↦ codewordScore n K hK a a' b η c m)
      (randomCodebookMeasure n K a') := fun m ↦ integrable_codewordScore n K hK a a' b η m
  have hs_int : ∀ s : Finset (Fin K),
      Integrable (fun c ↦ ∑ m ∈ s, codewordScore n K hK a a' b η c m)
        (randomCodebookMeasure n K a') := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => simp only [Finset.sum_insert hx]; exact (hscore_int x).add ih
  have havg_int : Integrable avgScore (randomCodebookMeasure n K a') :=
    (hs_int Finset.univ).const_mul _
  have havg_exp : ∫ c, avgScore c ∂randomCodebookMeasure n K a' ≤ B := by
    dsimp [avgScore]; rw [integral_const_mul]
    have hsum_int : ∀ s : Finset (Fin K),
        (∫ c, ∑ m ∈ s, codewordScore n K hK a a' b η c m ∂randomCodebookMeasure n K a') =
          ∑ m ∈ s, ∫ c, codewordScore n K hK a a' b η c m ∂randomCodebookMeasure n K a' := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        simp only [Finset.sum_insert hx]; rw [integral_add (hscore_int x) (hs_int s), ih]
    rw [hsum_int]
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    calc (K : ℝ)⁻¹ * ∑ m : Fin K, ∫ c, codewordScore n K hK a a' b η c m
            ∂randomCodebookMeasure n K a'
        ≤ (K : ℝ)⁻¹ * ∑ _m : Fin K, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hexp m) (by positivity)
      _ = B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hK_ne]
  have hex_c₀ : ∃ c₀ : Fin K → (Fin n → ℝ), avgScore c₀ ≤ B := by
    by_contra! hall
    have hdiff_int : Integrable (fun c ↦ avgScore c - B) (randomCodebookMeasure n K a') :=
      havg_int.sub (integrable_const B)
    have hdiff_nn : ∀ c, 0 ≤ avgScore c - B := fun c ↦ sub_nonneg.mpr (hall c).le
    have hdiff_ne : ∫ c, (avgScore c - B) ∂randomCodebookMeasure n K a' ≠ 0 := by
      intro hzero
      obtain ⟨c_any, hc_any⟩ :=
        ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hdiff_nn) hdiff_int).mp hzero).exists
      dsimp only [Pi.zero_apply] at hc_any
      linarith [hall c_any]
    have hdiff_pos : 0 < ∫ c, (avgScore c - B) ∂randomCodebookMeasure n K a' :=
      lt_of_le_of_ne (integral_nonneg hdiff_nn) (Ne.symm hdiff_ne)
    rw [integral_sub havg_int (integrable_const B), integral_const, probReal_univ,
      smul_eq_mul, one_mul] at hdiff_pos
    linarith
  obtain ⟨c₀, hc₀⟩ := hex_c₀
  refine ⟨c₀, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hc₀ (Nat.cast_nonneg K)
  dsimp [avgScore] at hmul
  rwa [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_mul] at hmul

private lemma expurgate_awgn_code (n K L : ℕ) (hn : 1 ≤ n) (hK : 0 < K) (hL : 1 ≤ L)
    {a a' b η B R : ℝ} (c₀ : Fin K → (Fin n → ℝ))
    (hsum_le : (∑ m : Fin K, codewordScore n K hK a a' b η c₀ m) ≤ (K : ℝ) * B)
    (hKL : (K : ℝ) = 2 * (L : ℝ)) (hB_small : B < 1 / 4)
    (hL_ge : Real.exp ((n : ℝ) * R) ≤ (L : ℝ))
    (hK_le : (K : ℝ) ≤ 4 * Real.exp ((n : ℝ) * R)) :
    ∃ (M : Type) (_ : MeasurableSpace M) (_ : MeasurableSingletonClass M)
      (_ : Fintype M) (_ : DecidableEq M) (_ : Nonempty M) (H : DeterministicCode M n),
      R ≤ codeRate H.toStochasticCode ∧
      codeRate H.toStochasticCode ≤ R + Real.log 4 / (n : ℝ) ∧
      codePower H.toStochasticCode ≤ a ∧
      codeErrorProb H.toStochasticCode b ≤ 2 * B := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let good : Finset (Fin K) :=
    Finset.univ.filter fun m : Fin K ↦ ∑ i : Fin n, (c₀ m i) ^ 2 ≤ (n : ℝ) * a
  have hbad_card :
      ((Finset.univ \ good).card : ℝ) ≤ ∑ m : Fin K, codewordScore n K hK a a' b η c₀ m := by
    calc ((Finset.univ \ good).card : ℝ)
        = ∑ _m ∈ Finset.univ \ good, (1 : ℝ) := by simp
      _ ≤ ∑ m ∈ Finset.univ \ good, codewordScore n K hK a a' b η c₀ m := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hnot : (n : ℝ) * a < ∑ i : Fin n, (c₀ m i) ^ 2 := by
            have := (Finset.mem_sdiff.mp hm).2
            simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
            exact this
          dsimp [codewordScore]; simp only [hnot, ↓reduceIte]
          exact le_add_of_nonneg_right measureReal_nonneg
      _ ≤ ∑ m : Fin K, codewordScore n K hK a a' b η c₀ m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ ↦
            codewordScore_nonneg n K hK a a' b η c₀ m
  have hgood_ge_L : L ≤ good.card := by
    have hpart : (Finset.univ \ good).card + good.card = K := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ good), Finset.card_univ,
        Fintype.card_fin]
    have hbad_lt : ((Finset.univ \ good).card : ℝ) < (L : ℝ) := by
      have h1 : (K : ℝ) * B < (K : ℝ) * (1 / 4 : ℝ) :=
        mul_lt_mul_of_pos_left hB_small (Nat.cast_pos.mpr hK)
      linarith [show (K : ℝ) * (1 / 4 : ℝ) ≤ (L : ℝ) by linarith]
    have hbad_nat : (Finset.univ \ good).card < L := by exact_mod_cast hbad_lt
    have hKL_nat : K = 2 * L := by exact_mod_cast hKL
    omega
  have hgood_ne : good.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hL hgood_ge_L)
  let M := {m : Fin K // m ∈ good}
  have _ : Nonempty M := ⟨⟨hgood_ne.choose, hgood_ne.choose_spec⟩⟩
  let decM : (Fin n → ℝ) → M := fun y ↦
    if h : awgnDecode n K hK a' b η c₀ y ∈ good then ⟨awgnDecode n K hK a' b η c₀ y, h⟩
    else ⟨hgood_ne.choose, hgood_ne.choose_spec⟩
  have hdecM_meas : Measurable decM := by
    have hpickM : Measurable (fun m : Fin K ↦
        if h : m ∈ good then (⟨m, h⟩ : M) else ⟨hgood_ne.choose, hgood_ne.choose_spec⟩) :=
      Measurable.of_discrete
    exact hpickM.comp
      ((measurable_awgnDecode n K hK a' b η).comp (measurable_const.prodMk measurable_id))
  let H : DeterministicCode M n :=
    { encoder := fun m ↦ c₀ m.1
      decoder := decM
      measurable_decoder := hdecM_meas }
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, H,
    ?_, ?_, ?_, ?_⟩
  · rw [codeRate_def, Fintype.card_coe, le_div_iff₀ hn_pos]
    have hcard_ge : Real.exp ((n : ℝ) * R) ≤ (good.card : ℝ) :=
      hL_ge.trans (Nat.cast_le.mpr hgood_ge_L)
    calc R * (n : ℝ) = (n : ℝ) * R := mul_comm _ _
      _ = Real.log (Real.exp ((n : ℝ) * R)) := (Real.log_exp _).symm
      _ ≤ Real.log (good.card : ℝ) := Real.log_le_log (Real.exp_pos _) hcard_ge
  · rw [codeRate_def, Fintype.card_coe, div_le_iff₀ hn_pos]
    have hcard_pos : (0 : ℝ) < (good.card : ℝ) := by exact_mod_cast hgood_ne.card_pos
    have hcard_le : (good.card : ℝ) ≤ 4 * Real.exp ((n : ℝ) * R) :=
      (Nat.cast_le.mpr (good.card_le_univ.trans_eq (Fintype.card_fin K))).trans hK_le
    calc Real.log (good.card : ℝ)
        ≤ Real.log (4 * Real.exp ((n : ℝ) * R)) := Real.log_le_log hcard_pos hcard_le
      _ = Real.log 4 + (n : ℝ) * R := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      _ = (R + Real.log 4 / (n : ℝ)) * (n : ℝ) := by field_simp [hn_pos.ne']; ring
  · rw [codePower_of_nonempty]
    refine Finset.sup'_le _ _ fun m _ ↦ ?_
    rw [codewordPower_deterministic, div_le_iff₀ hn_pos]
    have hm_good := (Finset.mem_filter.mp m.2).2
    linarith [mul_comm a (n : ℝ)]
  · rw [codeErrorProb_def]
    have hterm : ∀ m : M,
        ((H.toStochasticCode.encoder m) ∗ iidGaussian n b).real
          {y : Fin n → ℝ | H.toStochasticCode.decoder y ≠ Sum.inl m} ≤
        codewordScore n K hK a a' b η c₀ m.1 := by
      intro m
      have hmeas_y : MeasurableSet {y : Fin n → ℝ | H.toStochasticCode.decoder y ≠ Sum.inl m} := by
        rw [show {y : Fin n → ℝ | H.toStochasticCode.decoder y ≠ Sum.inl m} =
          (decM ⁻¹' {m})ᶜ by ext y; simp [H]]
        exact (hdecM_meas (Set.toFinite {m}).measurableSet).compl
      rw [DeterministicCode.toStochasticCode_encoder, Measure.dirac_conv,
        map_measureReal_apply (measurable_const_add (c₀ m.1)) hmeas_y]
      refine (measureReal_mono
        (s₂ := {z : Fin n → ℝ | awgnDecode n K hK a' b η c₀ (c₀ m.1 + z) ≠ m.1})
        fun z hz ↦ ?_).trans ?_
      · simp only [mem_preimage, mem_ofPred_eq, DeterministicCode.toStochasticCode_decoder] at hz ⊢
        intro heq; apply hz; dsimp [H, decM]
        split_ifs with h
        · congr 1; exact Subtype.ext heq
        · exact absurd (heq.symm ▸ m.2) h
      · dsimp [codewordScore]
        have h1_nn : 0 ≤ (if (n : ℝ) * a < ∑ i : Fin n, (c₀ m.1 i) ^ 2 then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        linarith
    have hcard_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_ge_L : (L : ℝ) ≤ (Fintype.card M : ℝ) := by
      rw [Fintype.card_coe]; exact Nat.cast_le.mpr hgood_ge_L
    calc (∑ m : M, ((H.toStochasticCode.encoder m) ∗ iidGaussian n b).real
            {y : Fin n → ℝ | H.toStochasticCode.decoder y ≠ Sum.inl m}) / (Fintype.card M : ℝ)
        ≤ (∑ m : M, codewordScore n K hK a a' b η c₀ m.1) / (Fintype.card M : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦ hterm m) hcard_pos.le
      _ ≤ (∑ m : Fin K, codewordScore n K hK a a' b η c₀ m) / (L : ℝ) := by
          have hsub_sum : ∑ m : M, codewordScore n K hK a a' b η c₀ m.1 ≤
              ∑ m : Fin K, codewordScore n K hK a a' b η c₀ m := by
            change ∑ m : good, codewordScore n K hK a a' b η c₀ m.1 ≤
              ∑ m : Fin K, codewordScore n K hK a a' b η c₀ m
            rw [Finset.sum_coe_sort good (fun m ↦ codewordScore n K hK a a' b η c₀ m)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good)
              fun m _ _ ↦ codewordScore_nonneg n K hK a a' b η c₀ m
          exact div_le_div₀ (Finset.sum_nonneg fun m _ ↦ codewordScore_nonneg n K hK a a' b η c₀ m)
            hsub_sum (Nat.cast_pos.mpr hL) hcard_ge_L
      _ ≤ ((K : ℝ) * B) / (L : ℝ) := div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg L)
      _ = 2 * B := by rw [hKL]; field_simp [(Nat.cast_pos.mpr hL).ne']

private theorem awgn_shannon_achievability_core {a bLo bHi R : ℝ}
    (ha : 0 < a) (hbLo : 0 < bLo) (hbLoHi : bLo ≤ bHi)
    (hR0 : 0 < R) (hR : R < awgnChannelCapacity a bHi) :
    ∃ (N : ℕ) (C c : ℝ), 1 ≤ N ∧ 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (b : ℝ), N ≤ n → bLo ≤ b → b ≤ bHi →
        ∃ (M : Type) (_ : MeasurableSpace M) (_ : MeasurableSingletonClass M)
          (_ : Fintype M) (_ : DecidableEq M) (_ : Nonempty M)
          (H : DeterministicCode M n),
          R ≤ codeRate H.toStochasticCode ∧
          codeRate H.toStochasticCode ≤ R + Real.log 4 / (n : ℝ) ∧
          codePower H.toStochasticCode ≤ a ∧
          codeErrorProb H.toStochasticCode b ≤ C * Real.exp (-c * (n : ℝ)) := by
  have hbHi_pos : 0 < bHi := lt_of_lt_of_le hbLo hbLoHi
  have hev : ∀ᶠ x in 𝓝 a, R < awgnChannelCapacity x bHi :=
    (continuousAt_awgnChannelCapacity ha.le hbHi_pos).eventually (Ioi_mem_nhds hR)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let a' : ℝ := max (a / 2) (a - δ / 2)
  have ha' : 0 < a' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have haa' : a' < a := max_lt (by linarith) (by linarith)
  have hdist : dist a' a < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr haa'), neg_sub]
    linarith [show a - δ / 2 ≤ a' from le_max_right _ _]
  have hR' : R < awgnChannelCapacity a' bHi := hδ hdist
  let gap : ℝ := awgnChannelCapacity a' bHi - R
  have hgap : 0 < gap := sub_pos.mpr hR'
  let η : ℝ := min (1 / 2 : ℝ) (gap / 2)
  have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
  have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hη_gap : η ≤ gap / 2 := min_le_right _ _
  let c₁ : ℝ := (1 / 8 : ℝ) * (if a / a' - 1 ≤ 1 then (a / a' - 1) ^ 2 else a / a' - 1)
  have hc₁ : 0 < c₁ := by
    have hq : 0 < a / a' - 1 := sub_pos.mpr ((one_lt_div ha').mpr haa')
    dsimp [c₁]; split_ifs <;> positivity
  let c₂ : ℝ := (1 / 8 : ℝ) * (if η ≤ 1 then η ^ 2 else η)
  have hc₂ : 0 < c₂ := by dsimp [c₂]; split_ifs <;> positivity
  let c₄ : ℝ := awgnChannelCapacity a' bHi - η - R
  have hc₄ : 0 < c₄ := by dsimp [c₄, gap] at *; linarith
  let c : ℝ := min (min c₁ c₂) c₄
  have hc : 0 < c := lt_min (lt_min hc₁ hc₂) hc₄
  have htend : Tendsto (fun n : ℕ ↦ 7 * Real.exp (-c * (n : ℝ))) atTop (nhds 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ -c * (n : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hmul)
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨max 1 N₀, 14, c, le_max_left 1 N₀, by norm_num, hc, fun n b hn hb_lo hb_hi ↦ ?_⟩
  have hb : 0 < b := lt_of_lt_of_le hbLo hb_lo
  have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
  have herr_small : 7 * Real.exp (-c * (n : ℝ)) < 1 / 4 := hN₀ n ((le_max_right 1 N₀).trans hn)
  let L : ℕ := Nat.ceil (Real.exp ((n : ℝ) * R))
  have hL_pos : 1 ≤ L := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (Real.exp_pos _))
  have hL_ge : Real.exp ((n : ℝ) * R) ≤ (L : ℝ) := Nat.le_ceil _
  have hL_lt : (L : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
    have h1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * R) := Real.one_le_exp (by positivity)
    linarith [Nat.ceil_lt_add_one (Real.exp_nonneg ((n : ℝ) * R))]
  let K : ℕ := 2 * L
  have hK_pos : 0 < K := by omega
  have hK_real : (K : ℝ) = 2 * (L : ℝ) := by dsimp [K]; push_cast; ring
  have hK_le : (K : ℝ) ≤ 4 * Real.exp ((n : ℝ) * R) := by linarith
  have hcap_ge : awgnChannelCapacity a' bHi ≤ awgnChannelCapacity a' b := by
    rw [awgnChannelCapacity_def, awgnChannelCapacity_def]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
    exact add_le_add_right (div_le_div_of_nonneg_left ha'.le hb hb_hi) 1
  have hexp : ∀ m : Fin K,
      ∫ c_cb, codewordScore n K hK_pos a a' b η c_cb m ∂randomCodebookMeasure n K a' ≤
        7 * Real.exp (-c * (n : ℝ)) := fun m ↦ by
    have hbase := expected_codeword_score_le n K hK_pos ha' haa' hb hη0 hη1 hK_le m
    have he₁ : Real.exp (-(1 / 8 : ℝ) *
        (if a / a' - 1 ≤ 1 then (a / a' - 1) ^ 2 * (n : ℝ) else (a / a' - 1) * (n : ℝ))) ≤
        Real.exp (-c * (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hc_le : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
      have hrew : -(1 / 8 : ℝ) *
          (if a / a' - 1 ≤ 1 then (a / a' - 1) ^ 2 * (n : ℝ) else (a / a' - 1) * (n : ℝ)) =
          -c₁ * (n : ℝ) := by dsimp [c₁]; split_ifs <;> ring
      rw [hrew]; nlinarith
    have he₂ : Real.exp (-(1 / 8 : ℝ) * (if η ≤ 1 then η ^ 2 * (n : ℝ) else η * (n : ℝ))) ≤
        Real.exp (-c * (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hc_le : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
      have hrew : -(1 / 8 : ℝ) * (if η ≤ 1 then η ^ 2 * (n : ℝ) else η * (n : ℝ)) =
          -c₂ * (n : ℝ) := by dsimp [c₂]; split_ifs <;> ring
      rw [hrew]; nlinarith
    have he₄ : Real.exp (-(n : ℝ) * (awgnChannelCapacity a' b - η - R)) ≤
        Real.exp (-c * (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hc_le : c ≤ c₄ := min_le_right _ _
      have hc4_le : c₄ ≤ awgnChannelCapacity a' b - η - R := by dsimp [c₄]; linarith
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    dsimp [codewordScore]; linarith
  obtain ⟨c₀, hc₀⟩ := exists_low_score_codebook n K hK_pos hexp
  have hres := expurgate_awgn_code n K L hn1 hK_pos hL_pos c₀ hc₀ hK_real herr_small hL_ge hK_le
  simpa only [show (2 : ℝ) * (7 * Real.exp (-c * (n : ℝ))) = 14 * Real.exp (-c * (n : ℝ)) by ring]
    using hres

/-- **Shannon's AWGN Channel Coding Theorem (Uniform over Noise Interval `[bLo, bHi]`)**: for any
power limit `a > 0`, positive noise bounds `0 < bLo ≤ bHi`, and positive rate
`0 < R < awgnChannelCapacity a bHi`, there exist `N ≥ 1` and constants `C, c > 0` such that for
every `n ≥ N` and noise variance `b ∈ [bLo, bHi]`, there exists a finite discrete message type `M`
and deterministic block code `H : DeterministicCode M n` achieving `R ≤ codeRate ≤ R + log 4 / n`,
`codePower ≤ a`, and `codeErrorProb H b ≤ C * exp (-c * n)`. -/
theorem awgn_shannon_achievability_uniform_noise {a bLo bHi R : ℝ}
    (ha : 0 < a) (hbLo : 0 < bLo) (hbLoHi : bLo ≤ bHi)
    (hR0 : 0 < R) (hR : R < awgnChannelCapacity a bHi) :
    ∃ (N : ℕ) (C c : ℝ), 1 ≤ N ∧ 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (b : ℝ), N ≤ n → bLo ≤ b → b ≤ bHi →
        ∃ (M : Type) (_ : MeasurableSpace M) (_ : MeasurableSingletonClass M)
          (_ : Fintype M) (_ : DecidableEq M) (_ : Nonempty M)
          (H : DeterministicCode M n),
          R ≤ codeRate H.toStochasticCode ∧
          codeRate H.toStochasticCode ≤ R + Real.log 4 / (n : ℝ) ∧
          codePower H.toStochasticCode ≤ a ∧
          codeErrorProb H.toStochasticCode b ≤ C * Real.exp (-c * (n : ℝ)) := by
  obtain ⟨N, C, c, hN, hC, hc, h⟩ := awgn_shannon_achievability_core ha hbLo hbLoHi hR0 hR
  refine ⟨N, C, c, hN, hC, hc, fun n b hn hb1 hb2 ↦ ?_⟩
  obtain ⟨M, instMS, instMSC, instFin, instDec, instNE, H, h1, h2, h3, h4⟩ := h n b hn hb1 hb2
  exact ⟨M, instMS, instMSC, instFin, instDec, instNE, H, h1, h2, h3, h4⟩

/-- **Shannon's AWGN Channel Coding Theorem (Achievability)**: for any power limit `a > 0`, noise
variance `b > 0`, and positive rate `0 < R < awgnChannelCapacity a b`, there exist `N ≥ 1` and
positive constants `C, c > 0` such that for every blocklength `n ≥ N`, there is a finite discrete
message type `M` and a deterministic block code `H : DeterministicCode M n` achieving rate
`R ≤ codeRate H.toStochasticCode`, `codeRate H.toStochasticCode ≤ R + Real.log 4 / n`, maximum
power `codePower H.toStochasticCode ≤ a`, and exponentially small decoding error probability
`codeErrorProb H.toStochasticCode b ≤ C * exp (-c n)`. -/
theorem awgn_shannon_achievability_bounded_rate {a b R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hR0 : 0 < R) (hR : R < awgnChannelCapacity a b) :
    ∃ (N : ℕ) (C c : ℝ), 1 ≤ N ∧ 0 < C ∧ 0 < c ∧
      ∀ n : ℕ, N ≤ n →
        ∃ (M : Type) (_ : MeasurableSpace M) (_ : MeasurableSingletonClass M)
          (_ : Fintype M) (_ : DecidableEq M) (_ : Nonempty M)
          (H : DeterministicCode M n),
          R ≤ codeRate H.toStochasticCode ∧
          codeRate H.toStochasticCode ≤ R + Real.log 4 / (n : ℝ) ∧
          codePower H.toStochasticCode ≤ a ∧
          codeErrorProb H.toStochasticCode b ≤ C * Real.exp (-c * (n : ℝ)) := by
  obtain ⟨N, C, c, hN, hC, hc, h⟩ :=
    awgn_shannon_achievability_core ha hb le_rfl hR0 hR
  exact ⟨N, C, c, hN, hC, hc, fun n hn ↦ h n b hn le_rfl le_rfl⟩

/-- **Shannon's AWGN Channel Coding Theorem (Achievability)**: for any power limit `a > 0`, noise
variance `b > 0`, and positive rate `0 < R < awgnChannelCapacity a b`, there exist `N ≥ 1` and
positive constants `C, c > 0` such that for every blocklength `n ≥ N`, there is a finite discrete
message type `M` and a deterministic block code `H : DeterministicCode M n` achieving rate
`R ≤ codeRate H.toStochasticCode`, maximum power `codePower H.toStochasticCode ≤ a`, and
exponentially small decoding error probability
`codeErrorProb H.toStochasticCode b ≤ C * exp (-c n)`. -/
theorem awgn_shannon_achievability {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR0 : 0 < R)
    (hR : R < awgnChannelCapacity a b) :
    ∃ (N : ℕ) (C c : ℝ), 1 ≤ N ∧ 0 < C ∧ 0 < c ∧
      ∀ n : ℕ, N ≤ n →
        ∃ (M : Type) (_ : MeasurableSpace M) (_ : MeasurableSingletonClass M)
          (_ : Fintype M) (_ : DecidableEq M) (_ : Nonempty M)
          (H : DeterministicCode M n),
          R ≤ codeRate H.toStochasticCode ∧
          codePower H.toStochasticCode ≤ a ∧
          codeErrorProb H.toStochasticCode b ≤ C * Real.exp (-c * (n : ℝ)) := by
  obtain ⟨N, C, c, hN, hC, hc, h⟩ := awgn_shannon_achievability_bounded_rate ha hb hR0 hR
  refine ⟨N, C, c, hN, hC, hc, fun n hn ↦ ?_⟩
  obtain ⟨M, _, _, _, _, _, H, h1, _, h3, h4⟩ := h n hn
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, H,
    h1, h3, h4⟩

end Papers.arxiv_2111_06386

end
