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
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2111_06386.AddNoiseTargeted
public import Papers.arxiv_2111_06386.Defs
public import Papers.arxiv_2111_06386.GaussianLemmas
public import Papers.arxiv_2111_06386.GaussianPosterior
public import Papers.arxiv_2111_06386.OverlayCodes

import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Code Modification 1: Concentration Bounds and Deterministic Error Reduction

Formalizes the three high-probability concentration lemmas over the random shift
`t ~ addNoiseShiftMeasure` and the deterministic per-realization error probability bound for
Code Modification 1 (`addNoiseCode`) from Graves, Beemer, Kliewer, Kosut, and Yu,
*"Keyless Authentication for AWGN Channels"*, `arXiv:2111.06386`.

## Main declarations

- `Papers.arxiv_2111_06386.addNoiseModification_badQuad_le`: concentration bound for the
  quadratic shift + overlay energy term.
- `Papers.arxiv_2111_06386.addNoiseModification_badCross_le`: concentration bound for the
  encoder–shift cross-term.
- `Papers.arxiv_2111_06386.addNoiseModification_badErr_le`: Hoeffding concentration bound for the
  average decoding error under the base decoder.
- `Papers.arxiv_2111_06386.addNoiseCode_errorProb_le`: deterministic per-code upper bound on
  `codeErrorProb (addNoiseCode H ρDec ρDelta δ K f t) ρDec`.

## Source correspondence

In `main.tex`:
- Appendix `app:1stcode` (lines 1900–2040): `addNoiseModification_badQuad_le`,
  `addNoiseModification_badCross_le`, `addNoiseModification_badErr_le`, `addNoiseCode_errorProb_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Real Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_06386

/-! ### 1. Quadratic overlay-shift concentration (`main.tex:1900-1944`) -/

/-- Concentration bound for the per-codeword quadratic perturbation and overlay power term under
`addNoiseShiftMeasure`. -/
theorem addNoiseModification_badQuad_le {M : Type*} [Fintype M] {n : ℕ}
    (hn : 1 ≤ n) {rH ρDelta : ℝ} (hρDelta : 0 < ρDelta)
    {K : Finset ℝ} {f : M → Fin n → ℝ} {γ : ℝ} (hf : IsOverlayCode rH K γ f)
    (hexp_rH : (Fintype.card M : ℝ) * Real.exp (-(n : ℝ) * rH) = 1) :
    let Bquad := ρDelta * (1 + 8 * ((overlayExtendedLevels K).card : ℝ) *
      (rH + 1 + Real.log (K.card : ℝ) / (n : ℝ)))
    (addNoiseShiftMeasure M n ρDelta f).real
      {t : M → Fin n → ℝ | ∀ m : M,
        (∑ i : Fin n, ((t m i) ^ 2 + (f m i) ^ 2 * ρDelta)) / (n : ℝ) ≤ Bquad}ᶜ ≤
      Real.exp (-(n : ℝ)) := by
  classical
  intro Bquad
  let μT := addNoiseShiftMeasure M n ρDelta f
  set ℓ := overlayBlockSize K n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrH_pos : 0 < rH := hf.pos_rate
  let NullSet1 : Set (M → Fin n → ℝ) := {t | ∃ m i, f m i = 1 ∧ t m i ≠ 0}
  have hNullSet1 : μT.real NullSet1 = 0 := by
    have hsub_u : NullSet1 ⊆
        ⋃ p : M × Fin n, if f p.1 p.2 = 1 then {t | t p.1 p.2 ≠ 0} else ∅ := by
      intro t ⟨m, i, hf1, ht0⟩; exact mem_iUnion.mpr ⟨(m, i), by simp [hf1, ht0]⟩
    refine le_antisymm ((measureReal_mono hsub_u (measure_ne_top _ _)).trans ?_) measureReal_nonneg
    refine (measureReal_iUnion_fintype_le _).trans_eq (Finset.sum_eq_zero fun ⟨m, i⟩ _ ↦ ?_)
    split_ifs with hf1
    · have hmap := addNoiseShiftMeasure_eval_coord ρDelta f m i
      rw [hf1, one_pow, sub_self, zero_mul, Real.toNNReal_zero, gaussianReal_zero_var] at hmap
      have hreal : μT.real {t : M → Fin n → ℝ | t m i ≠ 0} =
          (μT.map (fun t : M → Fin n → ℝ ↦ t m i)).real {x : ℝ | x ≠ 0} :=
        (map_measureReal_apply (by fun_prop)
          (show MeasurableSet {x : ℝ | x ≠ 0} from (measurableSet_singleton 0).compl)).symm
      rw [hreal, hmap, Measure.dirac_real_apply,
        Set.indicator_of_notMem (by simp only [mem_ofPred_eq, ne_eq, not_not])]
    · rw [measureReal_empty]
  by_cases hdeg : ℓ = 0 ∨ K = ∅
  · have hsub_zero :
        {t : M → Fin n → ℝ | ∀ m : M,
          (∑ i : Fin n, ((t m i) ^ 2 + (f m i) ^ 2 * ρDelta)) / (n : ℝ) ≤ Bquad}ᶜ ⊆ NullSet1 := by
      intro t ht; by_contra hno
      simp only [NullSet1, mem_ofPred_eq] at hno; push Not at hno; apply ht; intro m
      have hall1 : ∀ i : Fin n, f m i = 1 := fun i ↦ by
        have hm := hf.range_subset m i
        rw [overlayExtendedLevels_def, Finset.mem_insert] at hm
        rcases hm with h1 | hkK
        · exact h1
        · exfalso; rcases hdeg with hℓ0 | hK0
          · have hc := hf.level_count m (f m i) hkK
            rw [show ℓ = overlayBlockSize K n from rfl] at hℓ0
            rw [hℓ0, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
            exact hc (Finset.mem_univ i) rfl
          · rw [hK0] at hkK; exact Finset.notMem_empty _ hkK
      have hsum_eq :
          (∑ i : Fin n, ((t m i) ^ 2 + (f m i) ^ 2 * ρDelta)) / (n : ℝ) = ρDelta := by
        have hterm (i : Fin n) : (t m i) ^ 2 + (f m i) ^ 2 * ρDelta = ρDelta := by
          rw [hno m i (hall1 i), hall1 i]; ring
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hn_pos.ne']
      rw [hsum_eq]
      have hlogK_nn : 0 ≤ Real.log (K.card : ℝ) := by
        rcases Nat.eq_zero_or_pos K.card with h0 | hpos
        · simp [h0]
        · exact Real.log_nonneg (by exact_mod_cast hpos)
      dsimp only [Bquad]
      nlinarith [show 0 ≤ 8 * ((overlayExtendedLevels K).card : ℝ) *
        (rH + 1 + Real.log (K.card : ℝ) / (n : ℝ)) by positivity]
    exact ((measureReal_mono hsub_zero (measure_ne_top _ _)).trans_eq hNullSet1).trans
      (Real.exp_nonneg _)
  · push Not at hdeg
    rcases hdeg with ⟨hℓ0, hKne⟩
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hℓ0)
    have hK_pos_nat : 1 ≤ K.card := Finset.card_pos.mpr hKne
    have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast hK_pos_nat
    have hlogK_nn : 0 ≤ Real.log (K.card : ℝ) := Real.log_nonneg (by exact_mod_cast hK_pos_nat)
    let c : ℝ := 8 * ((n : ℝ) / (ℓ : ℝ)) * (rH + 1 + Real.log (K.card : ℝ) / (n : ℝ))
    have hℓ_le_n : (ℓ : ℝ) ≤ (n : ℝ) := by
      dsimp only [ℓ]; rw [overlayBlockSize_def]; exact Nat.cast_le.mpr (Nat.div_le_self n _)
    have hc_gt1 : 1 < c := by
      have h1 : 1 ≤ (n : ℝ) / (ℓ : ℝ) := (one_le_div hℓ_pos).mpr hℓ_le_n
      have h2 : 1 < rH + 1 + Real.log (K.card : ℝ) / (n : ℝ) := by
        have : 0 ≤ Real.log (K.card : ℝ) / (n : ℝ) := div_nonneg hlogK_nn hn_pos.le
        linarith
      dsimp only [c]; nlinarith
    let BadPair (p : M × ℝ) : Set (M → Fin n → ℝ) :=
      {t | (ℓ : ℝ) * (1 + c) * ((1 - p.2 ^ 2) * ρDelta) <
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ f p.1 i = p.2), (t p.1 i) ^ 2}
    have hcompl :
        {t : M → Fin n → ℝ | ∀ m : M,
          (∑ i : Fin n, ((t m i) ^ 2 + (f m i) ^ 2 * ρDelta)) / (n : ℝ) ≤ Bquad}ᶜ ⊆
          NullSet1 ∪ ⋃ p ∈ (Finset.univ ×ˢ K), BadPair p := by
      intro t ht
      by_cases ht1 : t ∈ NullSet1
      · exact Or.inl ht1
      · right
        simp only [NullSet1, mem_ofPred_eq, not_exists, not_and, Classical.not_not] at ht1
        simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at ht
        rcases ht with ⟨m, hm⟩
        by_contra hnone
        simp only [mem_iUnion, Finset.mem_product, Finset.mem_univ, true_and, exists_prop,
          not_exists, not_and] at hnone
        have hle_all : ∀ k ∈ K,
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ f m i = k), (t m i) ^ 2 ≤
              (ℓ : ℝ) * (1 + c) * ((1 - k ^ 2) * ρDelta) := fun k hkK ↦ by
          by_contra hgt; push Not at hgt; exact hnone (m, k) hkK hgt
        have hsum_le := overlay_quad_sum_le hf hρDelta.le (zero_le_one.trans hc_gt1.le) m t
          (ht1 m) hle_all
        have hKl_c : (K.card : ℝ) * (ℓ : ℝ) * c ≤
            8 * ((overlayExtendedLevels K).card : ℝ) * (n : ℝ) *
              (rH + 1 + Real.log (K.card : ℝ) / (n : ℝ)) := by
          have hcancel : (K.card : ℝ) * (ℓ : ℝ) * c =
              8 * (K.card : ℝ) * (n : ℝ) * (rH + 1 + Real.log (K.card : ℝ) / (n : ℝ)) := by
            dsimp only [c]; field_simp [hℓ_pos.ne']
          rw [hcancel]
          have hK_le : (K.card : ℝ) ≤ ((overlayExtendedLevels K).card : ℝ) := by
            rw [overlayExtendedLevels_def]
            exact Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_insert 1 K))
          nlinarith [show 0 ≤ (n : ℝ) * (rH + 1 + Real.log (K.card : ℝ) / (n : ℝ)) by positivity]
        have htot_le :
            ∑ i : Fin n, ((t m i) ^ 2 + (f m i) ^ 2 * ρDelta) ≤ (n : ℝ) * Bquad := by
          dsimp only [Bquad]; nlinarith
        exact not_lt_of_ge ((div_le_iff₀ hn_pos).mpr (htot_le.trans_eq (mul_comm _ _))) hm
    have hpair_prob : ∀ p ∈ (Finset.univ ×ˢ K),
        μT.real (BadPair p) ≤ Real.exp (-(n : ℝ) * rH - (n : ℝ) - Real.log (K.card : ℝ)) := by
      rintro ⟨m, k⟩ hp
      have hkK : k ∈ K := (Finset.mem_product.mp hp).2
      let Ik := Finset.univ.filter fun i : Fin n ↦ f m i = k
      have hIk_card : Ik.card = ℓ := hf.level_count m k hkK
      let eIk : Fin ℓ ≃ Ik := (Ik.equivFin.trans (Equiv.cast (congrArg Fin hIk_card))).symm
      let μm : Measure (Fin n → ℝ) :=
        Measure.pi fun i : Fin n ↦ gaussianReal 0 ((1 - (f m i) ^ 2) * ρDelta).toNNReal
      have hmp_m : MeasurePreserving (Function.eval m) μT μm := by
        dsimp only [μT]; rw [addNoiseShiftMeasure_def]; exact measurePreserving_eval _ m
      have hvar_pos : 0 < (1 - k ^ 2) * ρDelta := by
        have hk0 := (hf.subset_Ico k hkK).1; have hk1 := (hf.subset_Ico k hkK).2
        exact mul_pos (by nlinarith) hρDelta
      have hev_eq : BadPair (m, k) = (Function.eval m) ⁻¹'
          {x : Fin n → ℝ | (ℓ : ℝ) * (1 + c) * ((1 - k ^ 2) * ρDelta) <
            ∑ i ∈ Ik, (x i) ^ 2} := rfl
      have hmeas_ev : MeasurableSet
          {x : Fin n → ℝ | (ℓ : ℝ) * (1 + c) * ((1 - k ^ 2) * ρDelta) <
            ∑ i ∈ Ik, (x i) ^ 2} :=
        measurableSet_lt measurable_const (by fun_prop)
      rw [hev_eq, ← measurePreserving_measureReal hmp_m hmeas_ev]
      have hμm_het : μm = heteroGaussian fun i : Fin n ↦ (1 - (f m i) ^ 2) * ρDelta := by
        rw [heteroGaussian_def]
      rw [hμm_het,
        show {x : Fin n → ℝ | (ℓ : ℝ) * (1 + c) * ((1 - k ^ 2) * ρDelta) <
            ∑ i ∈ Ik, (x i) ^ 2} =
          {g : Fin n → ℝ | (fun s b : ℝ ↦ b < s) (∑ i ∈ Ik, (g i) ^ 2)
            ((ℓ : ℝ) * (1 + c) * ((1 - k ^ 2) * ρDelta))} from rfl,
        heteroGaussian_subFinset_sum_sq_zero_measureReal Ik hIk_card _ _
          (fun s b ↦ b < s) (measurableSet_lt measurable_snd measurable_fst)]
      have hvar_sub : (fun j : Fin ℓ ↦ (1 - (f m (eIk j)) ^ 2) * ρDelta) =
          fun _ : Fin ℓ ↦ (1 - k ^ 2) * ρDelta := by
        ext j; rw [(Finset.mem_filter.mp (eIk j).2).2]
      rw [hvar_sub, heteroGaussian_const]
      have hchi := chiSq_upper_tail ℓ hvar_pos (zero_le_one.trans hc_gt1.le)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hc_gt1))] at hchi
      refine hchi.trans_eq ?_; congr 1; dsimp only [c]; field_simp [hℓ_pos.ne', hn_pos.ne']; ring
    have hsub : -(n : ℝ) * rH - (n : ℝ) - Real.log (K.card : ℝ) =
        (-(n : ℝ) * rH) + (-(n : ℝ)) + (-Real.log (K.card : ℝ)) := by ring
    have hsum_p : (∑ p ∈ Finset.univ ×ˢ K, μT.real (BadPair p)) ≤ Real.exp (-(n : ℝ)) := by
      refine (Finset.sum_le_sum hpair_prob).trans_eq ?_
      rw [Finset.sum_const, Finset.card_product, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul,
        hsub, Real.exp_add, Real.exp_add,
        Real.exp_neg (Real.log (K.card : ℝ)), Real.exp_log hK_pos,
        show (Fintype.card M : ℝ) * (K.card : ℝ) *
            (Real.exp (-(n : ℝ) * rH) * Real.exp (-(n : ℝ)) * (K.card : ℝ)⁻¹) =
          ((Fintype.card M : ℝ) * Real.exp (-(n : ℝ) * rH)) *
            ((K.card : ℝ) * (K.card : ℝ)⁻¹) * Real.exp (-(n : ℝ)) by ring,
        hexp_rH, mul_inv_cancel₀ hK_pos.ne', one_mul, one_mul]
    exact (measureReal_mono hcompl (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
      ((add_le_add hNullSet1.le ((measureReal_biUnion_finset_le _ _).trans hsum_p)).trans_eq
        (zero_add _)))

/-! ### 2. Encoder–shift cross-term concentration (`main.tex:1945-1975`) -/

/-- Concentration bound for the cross-term `2 ⟨t_m, x_m⟩ / n` under `addNoiseShiftMeasure`. -/
theorem addNoiseModification_badCross_le {M : Type*} [MeasurableSpace M]
    [Fintype M] [Nonempty M] {n : ℕ}
    (hn : 1 ≤ n) (H : DeterministicCode M n) {ρDelta : ℝ} (hρDelta : 0 < ρDelta)
    {f : M → Fin n → ℝ} (hf_bounds : ∀ m i, 0 ≤ f m i ∧ f m i ≤ 1)
    (hexp_rH : (Fintype.card M : ℝ) * Real.exp (-(n : ℝ) * codeRate H.toStochasticCode) = 1) :
    let rH := codeRate H.toStochasticCode
    let ωH := codePower H.toStochasticCode
    let Bcross := 2 * Real.sqrt (2 * ωH * ρDelta * (rH + 1))
    (addNoiseShiftMeasure M n ρDelta f).real
      {t : M → Fin n → ℝ | ∀ m : M,
        (∑ i : Fin n, 2 * t m i * H.encoder m i) / (n : ℝ) ≤ Bcross}ᶜ ≤
      Real.sqrt (2 / Real.pi) * Real.exp (-(n : ℝ)) := by
  classical
  intro rH ωH Bcross
  let μT := addNoiseShiftMeasure M n ρDelta f
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hωH_nn : 0 ≤ ωH := by
    obtain ⟨m₀⟩ := ‹Nonempty M›
    exact (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos.le).trans
      ((codewordPower_deterministic H m₀).symm.le.trans (codewordPower_le_codePower _ m₀))
  have hrH_nn : 0 ≤ rH := by
    dsimp only [rH]; rw [codeRate_def]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos))
      hn_pos.le
  have hσ_nn : ∀ m i, 0 ≤ (1 - (f m i) ^ 2) * ρDelta := fun m i ↦ by
    have ⟨h0, h1⟩ := hf_bounds m i
    exact mul_nonneg (sub_nonneg.mpr (by nlinarith)) hρDelta.le
  let BadM (m : M) : Set (M → Fin n → ℝ) :=
    {t | (n : ℝ) * Bcross < ∑ i : Fin n, 2 * H.encoder m i * t m i}
  have hcompl :
      {t : M → Fin n → ℝ | ∀ m : M,
        (∑ i : Fin n, 2 * t m i * H.encoder m i) / (n : ℝ) ≤ Bcross}ᶜ ⊆ ⋃ m : M, BadM m := by
    intro t ht
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at ht
    rcases ht with ⟨m, hm⟩
    refine mem_iUnion.mpr ⟨m, ?_⟩
    simp only [BadM, mem_ofPred_eq]
    have hmul := (lt_div_iff₀ hn_pos).mp hm
    rw [mul_comm] at hmul
    exact hmul.trans_eq (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hm_prob (m : M) :
      μT.real (BadM m) ≤ Real.sqrt (2 / Real.pi) * Real.exp (-(n : ℝ) * (rH + 1)) := by
    let Vm : ℝ := ∑ i : Fin n, (2 * H.encoder m i) ^ 2 * ((1 - (f m i) ^ 2) * ρDelta)
    have hVm_nn : 0 ≤ Vm := Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hσ_nn m i)
    have hB_nn : 0 ≤ (n : ℝ) * Bcross := by dsimp only [Bcross]; positivity
    have hev : BadM m =
        (fun t : M → Fin n → ℝ ↦ ∑ i : Fin n, 2 * H.encoder m i * t m i) ⁻¹'
          {x : ℝ | (n : ℝ) * Bcross < x} := rfl
    have hmap_real : μT.real (BadM m) =
        (μT.map (fun t : M → Fin n → ℝ ↦ ∑ i : Fin n, 2 * H.encoder m i * t m i)).real
          {x : ℝ | (n : ℝ) * Bcross < x} := by
      rw [hev]
      exact (map_measureReal_apply (by fun_prop)
        (show MeasurableSet {x : ℝ | (n : ℝ) * Bcross < x} from measurableSet_Ioi)).symm
    rw [hmap_real, addNoiseShiftMeasure_linear_sum hσ_nn m (fun i ↦ 2 * H.encoder m i)]
    rcases hVm_nn.eq_or_lt with hVm0 | hVm_pos
    · have hnot : (0 : ℝ) ∉ {x : ℝ | (n : ℝ) * Bcross < x} := by
        simp only [mem_ofPred_eq]; linarith
      have hsum0 : (∑ i : Fin n, (2 * H.encoder m i) ^ 2 * ((1 - (f m i) ^ 2) * ρDelta)) = 0 :=
        hVm0.symm
      rw [hsum0, Real.toNNReal_zero, gaussianReal_zero_var, Measure.dirac_real_apply,
        Set.indicator_of_notMem hnot]
      positivity
    · refine (gaussianReal_upper_tail_le hVm_nn hB_nn).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
      have hVm_le : Vm ≤ 4 * ρDelta * (n : ℝ) * ωH := by
        have h1 : Vm ≤ ∑ i : Fin n, 4 * (H.encoder m i) ^ 2 * ρDelta := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hf0 := (hf_bounds m i).1
          have hfsq : 1 - (f m i) ^ 2 ≤ 1 := by nlinarith
          have hmul := mul_le_mul_of_nonneg_left hfsq hρDelta.le
          nlinarith [sq_nonneg (H.encoder m i)]
        have h2 : ∑ i : Fin n, 4 * (H.encoder m i) ^ 2 * ρDelta =
            4 * ρDelta * (n : ℝ) * codewordPower H.toStochasticCode m := by
          rw [codewordPower_deterministic]; field_simp [hn_pos.ne']; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left
          (codewordPower_le_codePower H.toStochasticCode m) (by positivity))
      have hωH_pos : 0 < ωH := by
        by_contra hle; push Not at hle
        rw [le_antisymm hle hωH_nn, mul_zero] at hVm_le; linarith
      have hsq_B : ((n : ℝ) * Bcross) ^ 2 = 8 * (n : ℝ) ^ 2 * ωH * ρDelta * (rH + 1) := by
        dsimp only [Bcross]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [neg_div, show -(n : ℝ) * (rH + 1) = -((n : ℝ) * (rH + 1)) by ring, neg_le_neg_iff,
        le_div_iff₀ (by positivity), hsq_B]
      nlinarith [show 0 ≤ (n : ℝ) * (rH + 1) by positivity]
  have hsum_m : μT.real (⋃ m : M, BadM m) ≤ Real.sqrt (2 / Real.pi) * Real.exp (-(n : ℝ)) := by
    refine (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum fun m _ ↦ hm_prob m).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      show -(n : ℝ) * (rH + 1) = (-(n : ℝ) * rH) + (-(n : ℝ)) by ring, Real.exp_add,
      show (Fintype.card M : ℝ) * (Real.sqrt (2 / Real.pi) *
          (Real.exp (-(n : ℝ) * rH) * Real.exp (-(n : ℝ)))) =
        Real.sqrt (2 / Real.pi) * ((Fintype.card M : ℝ) * Real.exp (-(n : ℝ) * rH)) *
          Real.exp (-(n : ℝ)) by ring, hexp_rH, mul_one]
  exact (measureReal_mono hcompl (measure_ne_top _ _)).trans hsum_m

/-! ### 3. Base-decoder error concentration and Code 1 error bound (`main.tex:1976-2040`) -/

/-- Hoeffding concentration bound for the average base-decoder error probability under
`addNoiseShiftMeasure`. -/
theorem addNoiseModification_badErr_le {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype M] [Nonempty M] {n : ℕ}
    (hn : 1 ≤ n) (H : DeterministicCode M n) {ρDec ρDelta : ℝ}
    (hρDec : 0 < ρDec) (hρDelta : 0 < ρDelta)
    {f : M → Fin n → ℝ} (hf_bounds : ∀ m i, 0 ≤ f m i ∧ f m i ≤ 1)
    (hexp_rH : (Fintype.card M : ℝ) * Real.exp (-(n : ℝ) * codeRate H.toStochasticCode) = 1) :
    let rH := codeRate H.toStochasticCode
    let Berr := codeErrorProb H.toStochasticCode (ρDec + ρDelta) +
      Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rH))
    (addNoiseShiftMeasure M n ρDelta f).real
      {t : M → Fin n → ℝ |
        (∑ m : M, ((addNoiseEncoder H ρDelta f t m) ∗ iidGaussian n ρDec).real
          {y | H.decoder y ≠ m}) / (Fintype.card M : ℝ) ≤ Berr}ᶜ ≤
      Real.exp (-(n : ℝ)) := by
  classical
  intro rH Berr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hM_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hσ_nn : ∀ m i, 0 ≤ (1 - (f m i) ^ 2) * ρDelta := fun m i ↦ by
    have ⟨h0, h1⟩ := hf_bounds m i
    exact mul_nonneg (sub_nonneg.mpr (by nlinarith)) hρDelta.le
  let S_err (m : M) : Set (Fin n → ℝ) := {y | H.decoder y ≠ m}
  have hS_err (m : M) : MeasurableSet (S_err m) :=
    (measurableSet_singleton m).compl.preimage H.measurable_decoder
  let gErr (m : M) (xm : Fin n → ℝ) : ℝ :=
    ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
      (S_err m).indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ H.encoder m i + xm i + p.1 i + p.2 i)
      ∂((heteroGaussian fun i ↦ (f m i) ^ 2 * ρDelta).prod (iidGaussian n ρDec))
  let aErr (m : M) (t : M → Fin n → ℝ) : ℝ :=
    ((addNoiseEncoder H ρDelta f t m) ∗ iidGaussian n ρDec).real (S_err m)
  have ha_eq (m : M) : aErr m = fun t : M → Fin n → ℝ ↦ gErr m (t m) := by
    ext t; dsimp only [aErr, gErr]
    rw [addNoiseEncoder_def, addNoiseEncoder_conv_iidGaussian,
      map_measureReal_apply (by fun_prop) (hS_err m),
      ← integral_indicator_one ((hS_err m).preimage (by fun_prop))]
    rfl
  have hg_meas (m : M) : Measurable (gErr m) :=
    ((measurable_const.indicator (hS_err m)).comp
      (by fun_prop : Measurable fun u : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
        fun i ↦ H.encoder m i + u.1 i + u.2.1 i + u.2.2 i)).stronglyMeasurable
      |>.integral_prod_right'.measurable
  let μPi : Measure (M → Fin n → ℝ) := Measure.pi fun m : M ↦
    Measure.pi fun i : Fin n ↦ gaussianReal 0 ((1 - (f m i) ^ 2) * ρDelta).toNNReal
  have hμ_eq : addNoiseShiftMeasure M n ρDelta f = μPi := by rw [addNoiseShiftMeasure_def]
  rw [hμ_eq]
  have hind_aErr : iIndepFun aErr μPi := by
    have ha_fun : aErr = fun m t ↦ gErr m (t m) := funext ha_eq
    rw [ha_fun]; exact iIndepFun_pi_eval_comp _ gErr hg_meas
  have hexp_aErr (m : M) : μPi[aErr m] =
      ((H.toStochasticCode.encoder m) ∗ iidGaussian n (ρDec + ρDelta)).real (S_err m) := by
    let μm : Measure (Fin n → ℝ) :=
      Measure.pi fun i : Fin n ↦ gaussianReal 0 ((1 - (f m i) ^ 2) * ρDelta).toNNReal
    have hmp_m : MeasurePreserving (Function.eval m) μPi μm := measurePreserving_eval _ m
    let ν1 := heteroGaussian fun i : Fin n ↦ (f m i) ^ 2 * ρDelta
    let ν2 := iidGaussian n ρDec
    let F : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun u ↦
      (S_err m).indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ H.encoder m i + u.1 i + u.2.1 i + u.2.2 i)
    have hF_int : Integrable F (μm.prod (ν1.prod ν2)) :=
      integrable_of_bounded_meas' _ ((measurable_const.indicator (hS_err m)).comp (by fun_prop))
        (C := 1) fun _ ↦ by dsimp only [F]; simp only [Set.indicator_apply]; split_ifs <;> norm_num
    rw [show μPi[aErr m] = ∫ t : M → Fin n → ℝ, gErr m (t m) ∂μPi by simp_rw [ha_eq],
      ← measurePreserving_integral hmp_m (hg_meas m)]
    change (∫ xm, ∫ p, F (xm, p) ∂(ν1.prod ν2) ∂μm) = _
    rw [← integral_prod F hF_int]
    have htot_law : (μm.prod (ν1.prod ν2)).map
        (fun u : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
          fun i ↦ H.encoder m i + u.1 i + u.2.1 i + u.2.2 i) =
        (H.toStochasticCode.encoder m) ∗ iidGaussian n (ρDec + ρDelta) := by
      have hstep1 : (μm.prod (ν1.prod ν2)).map
          (fun u : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ u.1 + (u.2.1 + u.2.2)) =
          iidGaussian n (ρDec + ρDelta) := by
        have hmap2 : (ν1.prod ν2).map (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 + p.2) =
            ν1 ∗ ν2 := rfl
        have hmap12 : (μm.prod (ν1.prod ν2)).map
            (fun u : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ u.1 + (u.2.1 + u.2.2)) =
            μm ∗ (ν1 ∗ ν2) := by
          rw [Measure.conv, ← hmap2]
          conv_rhs => rw [← Measure.map_id (μ := μm)]
          rw [Measure.map_prod_map μm (ν1.prod ν2) measurable_id
            (by fun_prop : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 + p.2),
            Measure.map_map (by fun_prop) (by fun_prop)]; rfl
        rw [hmap12]
        have hν12 : ν1 ∗ ν2 = heteroGaussian fun i ↦ (f m i) ^ 2 * ρDelta + ρDec := by
          dsimp only [ν1, ν2]; rw [← heteroGaussian_const]
          exact heteroGaussian_conv_heteroGaussian
            (fun i ↦ mul_nonneg (sq_nonneg _) hρDelta.le) (fun _ ↦ hρDec.le)
        rw [hν12, show μm = heteroGaussian fun i ↦ (1 - (f m i) ^ 2) * ρDelta from
            by rw [heteroGaussian_def],
          heteroGaussian_conv_heteroGaussian (hσ_nn m) (fun _ ↦ by positivity),
          ← heteroGaussian_const]
        congr 1 with i; ring
      have hdirac_conv : (H.toStochasticCode.encoder m) ∗ iidGaussian n (ρDec + ρDelta) =
          (iidGaussian n (ρDec + ρDelta)).map (fun z i ↦ H.encoder m i + z i) := by
        rw [DeterministicCode.toStochasticCode_encoder, Measure.conv,
          Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
      rw [hdirac_conv, ← hstep1, Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1; ext u i; simp [add_assoc]
    rw [show F = ((fun u : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
          fun i ↦ H.encoder m i + u.1 i + u.2.1 i + u.2.2 i) ⁻¹' S_err m).indicator 1 from
        by ext u; simp only [F, Set.indicator_apply, Set.mem_preimage]; rfl,
      integral_indicator_one ((hS_err m).preimage (by fun_prop)),
      ← map_measureReal_apply (by fun_prop) (hS_err m), htot_law]
  let X (m : M) (t : M → Fin n → ℝ) : ℝ := aErr m t - μPi[aErr m]
  have hsubG : ∀ m ∈ (Finset.univ : Finset M), HasSubgaussianMGF (X m) (1 / 4 : ℝ≥0) μPi := by
    intro m _
    have h := hasSubgaussianMGF_of_mem_Icc (X := aErr m) (μ := μPi) (a := 0) (b := 1)
      (by rw [ha_eq]; exact ((hg_meas m).comp (measurable_pi_apply m)).aemeasurable)
      (ae_of_all _ fun t ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
    have hc_eq : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by apply Subtype.ext; norm_num
    rwa [hc_eq] at h
  let shift (m : M) (z : ℝ) : ℝ := z - μPi[aErr m]
  have hcomp : iIndepFun (fun m ↦ shift m ∘ aErr m) μPi :=
    hind_aErr.comp shift fun _ ↦ measurable_id.sub measurable_const
  have hind_X : iIndepFun X μPi := hcomp
  let eps : ℝ := (Fintype.card M : ℝ) *
    Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rH))
  have hhoeff :=
    HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_X hsubG (by positivity : 0 ≤ eps)
  have hsub_err :
      {t : M → Fin n → ℝ | (∑ m : M, aErr m t) / (Fintype.card M : ℝ) ≤ Berr}ᶜ ⊆
        {t : M → Fin n → ℝ | eps ≤ ∑ m : M, X m t} := by
    intro t ht
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at ht
    simp only [mem_ofPred_eq, X, Finset.sum_sub_distrib]
    have hmean_sum : (∑ m : M, μPi[aErr m]) =
        (Fintype.card M : ℝ) * codeErrorProb H.toStochasticCode (ρDec + ρDelta) := by
      simp_rw [hexp_aErr]; rw [codeErrorProb_def, mul_div_cancel₀ _ hM_pos.ne']
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [S_err, DeterministicCode.toStochasticCode_decoder, ne_eq, Sum.inl.injEq]
    rw [hmean_sum]
    have hmul := (lt_div_iff₀ hM_pos).mp ht
    rw [add_mul, mul_comm _ (Fintype.card M : ℝ),
      mul_comm (Real.sqrt _) (Fintype.card M : ℝ)] at hmul
    dsimp only [eps, Berr] at hmul ⊢; linarith
  refine (measureReal_mono hsub_err (measure_ne_top _ _)).trans (hhoeff.trans_eq ?_)
  congr 1
  have hsum_c : ((∑ _m : M, (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ) = (Fintype.card M : ℝ) / 4 := by
    rw [NNReal.coe_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; ring
  have heps_sq : eps ^ 2 = (n : ℝ) * (Fintype.card M : ℝ) / 2 := by
    dsimp only [eps]; rw [mul_pow, Real.sq_sqrt (by positivity),
      show (Fintype.card M : ℝ) ^ 2 * ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rH)) =
        (n : ℝ) * (Fintype.card M : ℝ) / 2 *
          ((Fintype.card M : ℝ) * Real.exp (-(n : ℝ) * rH)) by ring, hexp_rH, mul_one]
  rw [hsum_c, heps_sq]; field_simp [hM_pos.ne']; norm_num

/-- Deterministic per-code error probability bound for Code Modification 1
(`main.tex:2018-2039`). -/
theorem addNoiseCode_errorProb_le {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype M] {n : ℕ}
    (H : DeterministicCode M n) {ρDec ρDelta δ γ : ℝ}
    {K : Finset ℝ} {f : M → Fin n → ℝ}
    (hρDec : 0 < ρDec) (hρDelta : 0 < ρDelta) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hf : IsOverlayCode (codeRate H.toStochasticCode) K γ f)
    (t : M → Fin n → ℝ) :
    codeErrorProb (addNoiseCode H ρDec ρDelta δ K f t) ρDec ≤
      (∑ m : M, ((addNoiseEncoder H ρDelta f t m) ∗ iidGaussian n ρDec).real
        {y | H.decoder y ≠ m}) / (Fintype.card M : ℝ) +
      (K.card : ℝ) * Real.exp (-(1 / 8 : ℝ) * (overlayBlockSize K n : ℝ) * δ ^ 2) := by
  classical
  by_cases hM0 : Fintype.card M = 0
  · have hzero : codeErrorProb (addNoiseCode H ρDec ρDelta δ K f t) ρDec = 0 := by
      simp [codeErrorProb_def, hM0]
    have hsum : (∑ m : M, ((addNoiseEncoder H ρDelta f t m) ∗ iidGaussian n ρDec).real
        {y | H.decoder y ≠ m}) / (Fintype.card M : ℝ) = 0 := by
      simp [hM0]
    rw [hzero, hsum, zero_add]; positivity
  have hM_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
  set ℓ := overlayBlockSize K n
  let S_err (m : M) : Set (Fin n → ℝ) := {y | H.decoder y ≠ m}
  rw [codeErrorProb_def]
  have hm_err (m : M) :
      ((addNoiseCode H ρDec ρDelta δ K f t).encoder m ∗ iidGaussian n ρDec).real
        {y | (addNoiseCode H ρDec ρDelta δ K f t).decoder y ≠ Sum.inl m} ≤
      ((addNoiseEncoder H ρDelta f t m) ∗ iidGaussian n ρDec).real (S_err m) +
        (K.card : ℝ) * Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * δ ^ 2) := by
    let νm := (addNoiseEncoder H ρDelta f t m) ∗ iidGaussian n ρDec
    let Ek (k : ℝ) : Set (Fin n → ℝ) :=
      {y | (ℓ : ℝ) * (1 + δ) <
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ f m i = k),
          (y i - t m i - H.encoder m i) ^ 2 / (k ^ 2 * ρDelta + ρDec)}
    have hsub_u :
        {y | (addNoiseCode H ρDec ρDelta δ K f t).decoder y ≠ Sum.inl m} ⊆
          S_err m ∪ ⋃ k ∈ K, Ek k := by
      intro y hy
      simp only [mem_ofPred_eq, mem_union, mem_iUnion, S_err, Ek] at hy ⊢
      by_cases hdec : H.decoder y = m
      · right; rw [addNoiseCode_decoder, addNoiseDecoder_def] at hy
        split_ifs at hy with hdet
        · exact (hy (congrArg Sum.inl hdec)).elim
        · rw [addNoiseDetector_def] at hdet; push Not at hdet
          rcases hdet with ⟨k, hkK, hk_gt⟩; rw [hdec] at hk_gt; exact ⟨k, hkK, hk_gt⟩
      · exact Or.inl hdec
    have hbk (k : ℝ) (hkK : k ∈ K) :
        νm.real (Ek k) ≤ Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * δ ^ 2) := by
      let Ik : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ f m i = k
      have hIk_card : Ik.card = ℓ := hf.level_count m k hkK
      have hden_pos : 0 < k ^ 2 * ρDelta + ρDec := by positivity
      rcases Nat.eq_zero_or_pos ℓ with hℓ0 | _
      · have hIk0 : Finset.univ.filter (fun i : Fin n ↦ f m i = k) = ∅ :=
          Finset.card_eq_zero.mp (hIk_card.trans hℓ0)
        have hemp : Ek k = ∅ := by
          ext y; simp only [Ek, hℓ0, Nat.cast_zero, zero_mul, hIk0, Finset.sum_empty,
            lt_self_iff_false, mem_ofPred_eq, mem_empty_iff_false]
        rw [hemp, measureReal_empty]; exact Real.exp_nonneg _
      · let eIk : Fin ℓ ≃ Ik := (Ik.equivFin.trans (Equiv.cast (congrArg Fin hIk_card))).symm
        let varTot : Fin n → ℝ := fun i ↦ (f m i) ^ 2 * ρDelta + ρDec
        have hνm_eq : νm = (heteroGaussian varTot).map
            (fun g i ↦ H.encoder m i + t m i + g i) := by
          dsimp only [νm, varTot]; rw [addNoiseEncoder_def, addNoiseEncoder_conv_iidGaussian,
            ← heteroGaussian_const,
            show (fun (p : (Fin n → ℝ) × (Fin n → ℝ)) i ↦
              H.encoder m i + t m i + p.1 i + p.2 i) =
              (fun p i ↦ p.1 i + p.2 i + (H.encoder m i + t m i)) by ext p i; ring,
            heteroGaussian_prod_add_shift_map
              (fun i ↦ mul_nonneg (sq_nonneg _) hρDelta.le) (fun _ ↦ hρDec.le)
              (fun i ↦ H.encoder m i + t m i),
            show (fun (g : Fin n → ℝ) (i : Fin n) ↦ g i + (H.encoder m i + t m i)) =
              (fun g i ↦ H.encoder m i + t m i + g i) by ext g i; ring]
        rw [hνm_eq, map_measureReal_apply (by fun_prop)
          (measurableSet_lt measurable_const (by fun_prop) : MeasurableSet (Ek k))]
        have hpre_eq : ((fun g i ↦ H.encoder m i + t m i + g i) ⁻¹' Ek k) =
            {g : Fin n → ℝ | (ℓ : ℝ) * (1 + δ) * (k ^ 2 * ρDelta + ρDec) <
              ∑ i ∈ Ik, (g i) ^ 2} := by
          ext g; simp only [mem_preimage, Ek, Ik, mem_ofPred_eq]
          rw [← Finset.sum_div, lt_div_iff₀ hden_pos]
          simp only [show ∀ i, H.encoder m i + t m i + g i - t m i - H.encoder m i = g i from
            fun _ ↦ by ring]
        rw [hpre_eq,
          show {g : Fin n → ℝ | (ℓ : ℝ) * (1 + δ) * (k ^ 2 * ρDelta + ρDec) <
              ∑ i ∈ Ik, (g i) ^ 2} =
            {g : Fin n → ℝ | (fun s c : ℝ ↦ c < s) (∑ i ∈ Ik, (g i) ^ 2)
              ((ℓ : ℝ) * (1 + δ) * (k ^ 2 * ρDelta + ρDec))} from rfl,
          heteroGaussian_subFinset_sum_sq_zero_measureReal Ik hIk_card varTot _
            (fun s c ↦ c < s) (measurableSet_lt measurable_snd measurable_fst)]
        have hvar_sub : (fun j : Fin ℓ ↦ varTot (eIk j)) =
            fun _ : Fin ℓ ↦ k ^ 2 * ρDelta + ρDec := by
          ext j; dsimp only [varTot]; rw [(Finset.mem_filter.mp (eIk j).2).2]
        rw [hvar_sub, heteroGaussian_const]
        have hchi := chiSq_upper_tail ℓ hden_pos hδ0.le
        split_ifs at hchi with hle
        · refine hchi.trans_eq ?_; congr 1; ring
        · exact absurd hδ1.le hle
    have hsum_k := (Finset.sum_le_sum fun k hk ↦ hbk k hk).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
    rw [addNoiseCode_encoder]
    exact (measureReal_mono hsub_u (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl ((measureReal_biUnion_finset_le K Ek).trans hsum_k)))
  have hsum_m := Finset.sum_le_sum (s := Finset.univ) fun m _ ↦ hm_err m
  simp_rw [Finset.sum_add_distrib] at hsum_m
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card M : ℝ)] at hsum_m
  rw [div_le_iff₀ hM_pos, add_mul, div_mul_cancel₀ _ hM_pos.ne']
  exact hsum_m

end Papers.arxiv_2111_06386

end
