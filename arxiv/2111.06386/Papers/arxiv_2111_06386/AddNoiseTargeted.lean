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

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2111_06386.Defs
public import Papers.arxiv_2111_06386.GaussianLemmas
public import Papers.arxiv_2111_06386.GaussianPosterior
public import Papers.arxiv_2111_06386.OverlayCodes

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Code Modification 1: Targeted False Authentication, Power, and Shift-Distribution Lemmas

Formalizes the rate preservation, universal targeted false authentication probability bound,
per-codeword power formula, and Gaussian shift-distribution / tail / overlay helpers for
Code Modification 1 (`addNoiseCode`) from Graves, Beemer, Kliewer, Kosut, and Yu,
*"Keyless Authentication for AWGN Channels"*, `arXiv:2111.06386`.

## Main declarations

- `Papers.arxiv_2111_06386.addNoiseCode_rate`: rate preservation `r_J = r_H`.
- `Papers.arxiv_2111_06386.addNoiseDecoder_heteroGaussian_shift_prob_le`,
  `Papers.arxiv_2111_06386.addNoiseCode_targetedFalseAuthProb_le`: universal upper bound on
  the targeted false authentication probability `α*_J(ρ_Dec, ρ_Adv)`.
- `Papers.arxiv_2111_06386.integral_sq_gaussianReal_zero`, `codewordPower_addNoiseCode`,
  `addNoiseEncoder_conv_iidGaussian`, `addNoiseShiftMeasure_eval_coord`,
  `addNoiseShiftMeasure_linear_sum`, `gaussianReal_upper_tail_le`, `overlay_quad_sum_le`,
  `iIndepFun_pi_eval_comp`: encoder, shift-measure, and overlay quadratic helpers.

## Source correspondence

In `main.tex`:
- Appendix `app:1stcode` (lines 1898–2124): `addNoiseCode_rate`,
  `addNoiseDecoder_heteroGaussian_shift_prob_le`, `addNoiseCode_targetedFalseAuthProb_le`,
  `codewordPower_addNoiseCode`, `overlay_quad_sum_le`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Real Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_06386

/-! ### 1. Rate preservation (`main.tex:1898-1899`) -/

/-- Code Modification 1 preserves the message set and hence the code rate
(`main.tex:1898-1899`). -/
theorem addNoiseCode_rate {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype M] {n : ℕ} (H : DeterministicCode M n) (ρDec ρDelta δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) :
    codeRate (addNoiseCode H ρDec ρDelta δ K f t) = codeRate H.toStochasticCode := by
  rw [codeRate_def (addNoiseCode H ρDec ρDelta δ K f t), codeRate_def H.toStochasticCode]

/-! ### 2. Targeted false authentication bound (`main.tex:2041-2124`) -/

private lemma measurableSet_singleton_inl {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] (m : M) :
    MeasurableSet ({Sum.inl m} : Set (M ⊕ Unit)) := by
  classical
  have h : ({Sum.inl m} : Set (M ⊕ Unit)) =
      Sum.elim (fun a : M ↦ if a = m then (1 : ℝ) else 0) (fun _ : Unit ↦ 0) ⁻¹' {1} := by
    ext x; cases x with
    | inl a => simp [eq_comm]
    | inr u => simp
  rw [h]
  exact (measurableSet_singleton (1 : ℝ)).preimage
    ((Measurable.ite (measurableSet_singleton m) measurable_const measurable_const).sumElim
      measurable_const)

/-- Upper bound on the probability that a shifted heterogeneous residual vector with variances
`τ i = residualAdvVar ρDec ρDelta ρAdv (f m i)` passes `addNoiseDecoder` with distinct output
`Sum.inl c` (`c ≠ m`), shared between Code Modifications 1 and 2. -/
theorem addNoiseDecoder_heteroGaussian_shift_prob_le {M : Type*} [MeasurableSpace M]
    [Fintype M] {n : ℕ} (H : DeterministicCode M n)
    {ρDec ρDelta ρAdv δ γ : ℝ} {K : Finset ℝ} {f : M → Fin n → ℝ}
    (hρDec : 0 < ρDec) (hρDelta : 0 < ρDelta) (hρAdv : 0 < ρAdv) (hδ0 : 0 < δ)
    (hf : IsOverlayCode (codeRate H.toStochasticCode) K γ f) (t : M → Fin n → ℝ)
    {m c : M} (hmc : m ≠ c) (μ : Fin n → ℝ) :
    let lam := targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ
    let τ : Fin n → ℝ := fun i ↦ residualAdvVar ρDec ρDelta ρAdv (f m i)
    (heteroGaussian τ).real
      {g : Fin n → ℝ | addNoiseDecoder H ρDec ρDelta δ K f t (g + μ) = Sum.inl c} ≤
      Real.exp (-(1 / 8 : ℝ) * (overlayBlockSize K n : ℝ) * γ * lam ^ 2) +
        Real.exp (-(1 / 8 : ℝ) * (overlayBlockSize K n : ℝ) * (1 - γ) * lam ^ 2) := by
  classical
  intro lam τ
  set ℓ := overlayBlockSize K n
  obtain ⟨k, hkK, hk_ov, hk_zero⟩ := hf.pairwise_overlap c m hmc.symm
  have hk_ico := hf.subset_Ico k hkK
  have hdk := overlayNextLevel_mem_and_gt (K := K) hk_ico.2
  let α := residualAdvVar ρDec ρDelta ρAdv k
  let β := residualAdvVar ρDec ρDelta ρAdv (overlayNextLevel K k)
  let b := (ℓ : ℝ) * (1 + δ) * (k ^ 2 * ρDelta + ρDec)
  let Ic : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ f c i = k
  have hIc_card : Ic.card = ℓ := hf.level_count c k hkK
  let eIc : Fin ℓ ≃ Ic := (Ic.equivFin.trans (Equiv.cast (congrArg Fin hIc_card))).symm
  have hnot_k_ge_dk : ∀ i : Fin n, f c i = k → f m i ≠ k → overlayNextLevel K k ≤ f m i := by
    intro i hfc hfm
    have hgt_k : k < f m i := by
      by_contra hle; push Not at hle
      have hlt_k : f m i < k := lt_of_le_of_ne hle hfm
      have hmem_ext := hf.range_subset m i
      rw [overlayExtendedLevels_def, Finset.mem_insert] at hmem_ext
      rcases hmem_ext with h1 | hmemK
      · linarith [hk_ico.2]
      · have hcard0 := hk_zero (f m i) hmemK hlt_k
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard0
        exact hcard0 (Finset.mem_univ i) ⟨hfc, rfl⟩
    exact overlayNextLevel_le_of_mem_of_lt (hf.range_subset m i) hgt_k
  let μ' : Fin n → ℝ := fun i ↦ μ i - t c i - H.encoder c i
  have hsub_det :
      (heteroGaussian τ).real
          {g : Fin n → ℝ | addNoiseDecoder H ρDec ρDelta δ K f t (g + μ) = Sum.inl c} ≤
        (heteroGaussian τ).real {g : Fin n → ℝ | ∑ i ∈ Ic, (g i + μ' i) ^ 2 ≤ b} := by
    refine measureReal_mono (fun g hg ↦ ?_) (measure_ne_top _ _)
    simp only [mem_ofPred_eq] at hg ⊢
    rw [addNoiseDecoder_def] at hg; split_ifs at hg with hdet; cases Sum.inl.inj hg
    rw [addNoiseDetector_def] at hdet
    have hden_pos : 0 < k ^ 2 * ρDelta + ρDec := by positivity
    have hmul := mul_le_mul_of_nonneg_right (hdet k hkK) hden_pos.le
    rw [← Finset.sum_div, div_mul_cancel₀ _ hden_pos.ne'] at hmul
    refine hmul.trans_eq' (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [Pi.add_apply, μ']; ring
  have hball_eq :
      (heteroGaussian τ).real {g : Fin n → ℝ | ∑ i ∈ Ic, (g i + μ' i) ^ 2 ≤ b} =
        (heteroGaussian fun j : Fin ℓ ↦ τ (eIc j)).real
          {g₁ : Fin ℓ → ℝ | ∑ j : Fin ℓ, (g₁ j + μ' (eIc j)) ^ 2 ≤ b} :=
    heteroGaussian_subFinset_sum_sq_measureReal Ic hIc_card τ μ' b (· ≤ ·)
      (measurableSet_le measurable_fst measurable_snd)
  let τSub : Fin ℓ → ℝ := fun j ↦ τ (eIc j)
  let μSub : Fin ℓ → ℝ := fun j ↦ μ' (eIc j)
  have hτSub_pos : ∀ j : Fin ℓ, 0 ≤ τSub j := fun j ↦ by
    dsimp only [τSub, τ]; rw [residualAdvVar_def]; positivity
  have hα_pos : 0 < α := by dsimp only [α]; rw [residualAdvVar_def]; positivity
  have hαβ : α ≤ β := residualAdvVar_mono hρDelta hρAdv hk_ico.1 hdk.2.le
  have hτSub_ge : ∀ j : Fin ℓ, α ≤ τSub j := fun j ↦ by
    by_cases hfk : f m (eIc j).1 = k
    · dsimp only [τSub, τ, α]; rw [hfk]
    · exact hαβ.trans (residualAdvVar_mono hρDelta hρAdv (hk_ico.1.trans hdk.2.le)
        (hnot_k_ge_dk (eIc j).1 (Finset.mem_filter.mp (eIc j).2).2 hfk))
  have hcard_lt_β : ((Finset.univ.filter fun j : Fin ℓ ↦ τSub j < β).card : ℝ) ≤ (ℓ : ℝ) * γ := by
    have hsub_ov :
        ((Finset.univ.filter fun j : Fin ℓ ↦ τSub j < β).image fun j : Fin ℓ ↦ (eIc j).1) ⊆
          Finset.univ.filter fun i : Fin n ↦ f c i = k ∧ f m i = k := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, (Finset.mem_filter.mp (eIc j).2).2, ?_⟩
      by_contra hfk
      exact not_le_of_gt hj.2 (residualAdvVar_mono hρDelta hρAdv (hk_ico.1.trans hdk.2.le)
        (hnot_k_ge_dk (eIc j).1 (Finset.mem_filter.mp (eIc j).2).2 hfk))
    have hcard_le :
        (Finset.univ.filter fun j : Fin ℓ ↦ τSub j < β).card ≤
          (Finset.univ.filter fun i : Fin n ↦ f c i = k ∧ f m i = k).card := by
      rw [← Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ eIc.injective (Subtype.ext h))]
      exact Finset.card_le_card hsub_ov
    exact ((Nat.cast_le.mpr hcard_le).trans hk_ov).trans_eq (mul_comm _ _)
  have htail := (gaussian_shifted_ball_le hτSub_pos μSub b).trans
    (heteroGaussian_lower_tail hα_pos hαβ hτSub_ge (by positivity) hδ0
      (by linarith [hf.half_lt_gamma]) hcard_lt_β)
  let lamk := max 0 (1 - (1 + δ) * (k ^ 2 * ρDelta + ρDec) / (γ * α + (1 - γ) * β))
  have hlam_eq := targetedAuthExponentParam_eq_max_min' ρDec ρDelta ρAdv δ K γ ⟨k, hkK⟩
  have hlam_le_lamk : lam ≤ lamk := by
    dsimp only [lam]; rw [hlam_eq]
    exact max_le_max_left 0 (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hkK))
  have hlam_sq : lam ^ 2 ≤ lamk ^ 2 := by
    have hlam_nn : 0 ≤ lam := by dsimp only [lam]; rw [hlam_eq]; exact le_max_left 0 _
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg hlam_nn, abs_of_nonneg (hlam_nn.trans hlam_le_lamk)]; exact hlam_le_lamk)
  have hγ_pos : 0 ≤ (1 / 8 : ℝ) * (ℓ : ℝ) * γ := by have := hf.half_lt_gamma; positivity
  have h1γ_pos : 0 ≤ (1 / 8 : ℝ) * (ℓ : ℝ) * (1 - γ) := by have := hf.gamma_lt_one; positivity
  calc
    (heteroGaussian τ).real
        {g : Fin n → ℝ | addNoiseDecoder H ρDec ρDelta δ K f t (g + μ) = Sum.inl c}
      ≤ (heteroGaussian τ).real {g : Fin n → ℝ | ∑ i ∈ Ic, (g i + μ' i) ^ 2 ≤ b} := hsub_det
    _ = (heteroGaussian τSub).real {g₁ : Fin ℓ → ℝ | ∑ j : Fin ℓ, (g₁ j + μSub j) ^ 2 ≤ b} :=
        hball_eq
    _ ≤ Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * γ * lamk ^ 2) +
          Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * (1 - γ) * lamk ^ 2) := htail
    _ ≤ Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * γ * lam ^ 2) +
          Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * (1 - γ) * lam ^ 2) := by
        refine add_le_add (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_) <;> nlinarith

/-- Universal upper bound on the maximum targeted false authentication probability of Code
Modification 1 (`main.tex:1208-1213`, `2041-2124`). -/
theorem addNoiseCode_targetedFalseAuthProb_le {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype M] {n : ℕ}
    (H : DeterministicCode M n) {ρDec ρDelta ρAdv δ γ : ℝ} {K : Finset ℝ}
    {f : M → Fin n → ℝ}
    (hρDec : 0 < ρDec) (hρDelta : 0 < ρDelta) (hρAdv : 0 < ρAdv)
    (hδ0 : 0 < δ) (_hδ1 : δ < 1)
    (hf : IsOverlayCode (codeRate H.toStochasticCode) K γ f)
    (t : M → Fin n → ℝ) :
    let lam := targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ
    targetedFalseAuthProb (addNoiseCode H ρDec ρDelta δ K f t) ρDec ρAdv ≤
      Real.exp (-(1 / 8 : ℝ) * (overlayBlockSize K n : ℝ) * (1 - γ) * lam ^ 2) +
        Real.exp (-(1 / 8 : ℝ) * (overlayBlockSize K n : ℝ) * γ * lam ^ 2) := by
  classical
  intro lam
  set J := addNoiseCode H ρDec ρDelta δ K f t
  set ℓ := overlayBlockSize K n
  rw [targetedFalseAuthProb_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro q ⟨Z, m, m', hZ_meas, hmm', rfl⟩
  let τ : Fin n → ℝ := fun i ↦ residualAdvVar ρDec ρDelta ρAdv (f m i)
  let ρ : Fin n → ℝ := fun i ↦ (f m i) ^ 2 * ρDelta
  have hρ_nn : ∀ i, 0 ≤ ρ i := fun i ↦ mul_nonneg (sq_nonneg _) hρDelta.le
  let baseJoint : Measure ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :=
    (heteroGaussian ρ).prod ((iidGaussian n ρAdv).prod (iidGaussian n ρDec))
  let F : Set ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :=
    {u | addNoiseDecoder H ρDec ρDelta δ K f t
      (H.encoder m + t m + u.1 + u.2.2 + Z (H.encoder m + t m + u.2.1, m)) = Sum.inl m'}
  have hF_meas : MeasurableSet F := by
    refine (measurableSet_singleton_inl m').preimage
      ((measurable_addNoiseDecoder H ρDec ρDelta δ K f t).comp ?_)
    have hZ_part : Measurable fun u : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        Z (H.encoder m + t m + u.2.1, m) :=
      hZ_meas.comp ((measurable_const.add (measurable_fst.comp measurable_snd)).prodMk
        measurable_const)
    exact ((measurable_const.add measurable_fst).add (measurable_snd.comp measurable_snd)).add
      hZ_part
  have hmap_base : adversarySuccessProb J ρDec ρAdv Z m m' =
      baseJoint.real {q | (q.1, q.1 + q.2.1, q.2.2) ∈ F} := by
    rw [adversarySuccessProb_def, channelNoiseJoint_def, addNoiseCode_encoder,
      addNoiseCode_decoder, addNoiseEncoder_def]
    let encFn : (Fin n → ℝ) → (Fin n → ℝ) := fun g i ↦ H.encoder m i + t m i + g i
    have hprod_map :
        (((heteroGaussian ρ).map encFn).prod ((iidGaussian n ρAdv).prod (iidGaussian n ρDec))) =
          baseJoint.map (Prod.map encFn id) := by
      conv_lhs => rw [← Measure.map_id (μ := (iidGaussian n ρAdv).prod (iidGaussian n ρDec))]
      rw [Measure.map_prod_map _ _ (by fun_prop) measurable_id]
    have hS_meas : MeasurableSet
        {p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) |
          addNoiseDecoder H ρDec ρDelta δ K f t (p.1 + p.2.2 + Z (p.1 + p.2.1, m)) =
            Sum.inl m'} := by
      refine (measurableSet_singleton_inl m').preimage
        ((measurable_addNoiseDecoder H ρDec ρDelta δ K f t).comp ?_)
      have hZ_p : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
          Z (p.1 + p.2.1, m) :=
        hZ_meas.comp ((measurable_fst.add (measurable_fst.comp measurable_snd)).prodMk
          measurable_const)
      exact (measurable_fst.add (measurable_snd.comp measurable_snd)).add hZ_p
    rw [hprod_map, map_measureReal_apply (by fun_prop) hS_meas]
    congr 1 with q
    simp only [mem_preimage, mem_ofPred_eq, F, Prod.map, id_eq]
    have henc : encFn q.1 = H.encoder m + t m + q.1 := by ext j; simp [encFn, add_assoc]
    have harg : encFn q.1 + q.2.1 = H.encoder m + t m + (q.1 + q.2.1) := by rw [henc, add_assoc]
    rw [harg, henc]
  let μPost (s : Fin n → ℝ) : Measure (Fin n → ℝ) :=
    Measure.pi fun i ↦ gaussianReal (ρ i / (ρ i + ρAdv) * s i) (ρ i * ρAdv / (ρ i + ρAdv)).toNNReal
  let condVal (s : Fin n → ℝ) : ℝ :=
    ((μPost s).prod (iidGaussian n ρDec)).real {w | (w.1, s, w.2) ∈ F}
  have hsingle_s (s : Fin n → ℝ) : condVal s ≤
      Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * γ * lam ^ 2) +
        Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * (1 - γ) * lam ^ 2) := by
    let ρPost : Fin n → ℝ := fun i ↦ ρ i * ρAdv / (ρ i + ρAdv)
    have hρPost_nn : ∀ i, 0 ≤ ρPost i := fun i ↦ div_nonneg (mul_nonneg (hρ_nn i) hρAdv.le)
      (add_nonneg (hρ_nn i) hρAdv.le)
    let mPost : Fin n → ℝ := fun i ↦ ρ i / (ρ i + ρAdv) * s i
    let μs : Fin n → ℝ := H.encoder m + t m + mPost + Z (H.encoder m + t m + s, m)
    have hμPost_shift : μPost s = (heteroGaussian ρPost).map (fun g' i ↦ g' i + mPost i) := by
      dsimp only [μPost]; rw [heteroGaussian_def]; exact pi_gaussianReal_shift mPost _
    have hτ_eq : τ = fun i ↦ ρPost i + ρDec := by
      ext i; dsimp only [τ, ρPost, ρ]; rw [residualAdvVar_def]
    have hconv_eq : ((μPost s).prod (iidGaussian n ρDec)).map
        (fun w i ↦ w.1 i + w.2 i - mPost i) = heteroGaussian τ := by
      rw [hμPost_shift]
      conv_lhs => rw [← Measure.map_id (μ := iidGaussian n ρDec)]
      rw [Measure.map_prod_map _ _ (by fun_prop) measurable_id,
        Measure.map_map (by fun_prop) (by fun_prop)]
      have hcomp :
          ((fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun i ↦ w.1 i + w.2 i - mPost i) ∘
            Prod.map (fun g' i ↦ g' i + mPost i) id) =
            fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun i ↦ w.1 i + w.2 i + (0 : ℝ) := by
        ext ⟨g', gDec⟩ i; simp; ring
      rw [hcomp, ← heteroGaussian_const,
        heteroGaussian_prod_add_shift_map hρPost_nn (fun _ ↦ hρDec.le) (fun _ ↦ 0), hτ_eq]
      simp
    have hdec_meas : MeasurableSet
        {g : Fin n → ℝ | addNoiseDecoder H ρDec ρDelta δ K f t (g + μs) = Sum.inl m'} :=
      (measurableSet_singleton_inl m').preimage
        ((measurable_addNoiseDecoder H ρDec ρDelta δ K f t).comp
          (measurable_id.add measurable_const))
    have hcond_eq : condVal s = (heteroGaussian τ).real
        {g : Fin n → ℝ | addNoiseDecoder H ρDec ρDelta δ K f t (g + μs) = Sum.inl m'} := by
      dsimp only [condVal]
      rw [← hconv_eq, map_measureReal_apply (by fun_prop) hdec_meas]
      congr 1 with w; simp only [mem_preimage, mem_ofPred_eq, F]
      rw [show H.encoder m + t m + w.1 + w.2 + Z (H.encoder m + t m + s, m) =
        (fun i ↦ w.1 i + w.2 i - mPost i) + μs by ext i; simp [μs]; ring]
    rw [hcond_eq]
    exact addNoiseDecoder_heteroGaussian_shift_prob_le H hρDec hρDelta hρAdv hδ0 hf t hmm' μs
  calc
    adversarySuccessProb J ρDec ρAdv Z m m'
      = baseJoint.real {q | (q.1, q.1 + q.2.1, q.2.2) ∈ F} := hmap_base
    _ ≤ sSup (Set.range condVal) :=
        heteroGaussian_prod_posterior_le_sup hρ_nn hρAdv (iidGaussian n ρDec) hF_meas
    _ ≤ Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * γ * lam ^ 2) +
          Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * (1 - γ) * lam ^ 2) :=
        Real.sSup_le (by rintro _ ⟨s, rfl⟩; exact hsingle_s s) (by positivity)
    _ = Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * (1 - γ) * lam ^ 2) +
          Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * γ * lam ^ 2) := add_comm _ _

/-! ### 3. Encoder power, convolution, shift-distribution, and overlay helpers -/

/-- Second moment of a centered 1D Gaussian `gaussianReal 0 v`. -/
theorem integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
  have hvar : Var[id; gaussianReal 0 v] = (v : ℝ) := by simp [variance_id_gaussianReal]
  have hint : (gaussianReal 0 v)[id] = 0 := integral_id_gaussianReal
  rw [variance_of_integral_eq_zero aestronglyMeasurable_id.aemeasurable hint] at hvar
  simpa using hvar

/-- Exact per-codeword average power formula for `addNoiseCode`. -/
theorem codewordPower_addNoiseCode {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] [Finite M] {n : ℕ}
    (H : DeterministicCode M n) {ρDec ρDelta δ : ℝ} (hρDelta : 0 ≤ ρDelta)
    (K : Finset ℝ) (f t : M → Fin n → ℝ) (m : M) :
    codewordPower (addNoiseCode H ρDec ρDelta δ K f t) m =
      (∑ i : Fin n, ((H.encoder m i) ^ 2 + 2 * t m i * H.encoder m i +
        (t m i) ^ 2 + (f m i) ^ 2 * ρDelta)) / (n : ℝ) := by
  rw [codewordPower_def, addNoiseCode_encoder, addNoiseEncoder_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let ρ : Fin n → ℝ := fun j ↦ (f m j) ^ 2 * ρDelta
  have hρ_nn : ∀ j, 0 ≤ ρ j := fun j ↦ mul_nonneg (sq_nonneg _) hρDelta
  rw [integral_map (measurable_pi_iff.mpr fun _ ↦ (by fun_prop)).aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop : Measurable fun y : Fin n → ℝ ↦ (y i) ^ 2))]
  have heval : MeasurePreserving (Function.eval i) (heteroGaussian ρ)
      (gaussianReal 0 (ρ i).toNNReal) := by
    rw [heteroGaussian_def]
    exact measurePreserving_eval (fun j : Fin n ↦ gaussianReal 0 (ρ j).toNNReal) i
  rw [← measurePreserving_integral heval (by fun_prop : Measurable fun u : ℝ ↦
    (H.encoder m i + t m i + u) ^ 2)]
  have hexp : (fun u : ℝ ↦ (H.encoder m i + t m i + u) ^ 2) = fun u : ℝ ↦
      (H.encoder m i + t m i) ^ 2 + 2 * (H.encoder m i + t m i) * u + u ^ 2 := by ext u; ring
  rw [hexp]
  have hintu : Integrable (fun u : ℝ ↦ u) (gaussianReal 0 (ρ i).toNNReal) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hintu2 : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 (ρ i).toNNReal) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hint1 : Integrable (fun u : ℝ ↦
      (H.encoder m i + t m i) ^ 2 + 2 * (H.encoder m i + t m i) * u)
      (gaussianReal 0 (ρ i).toNNReal) := (integrable_const _).add (hintu.const_mul _)
  rw [integral_add hint1 hintu2, integral_add (integrable_const _) (hintu.const_mul _),
    integral_const, integral_const_mul, integral_id_gaussianReal, integral_sq_gaussianReal_zero]
  simp only [probReal_univ, one_smul, mul_zero, add_zero, Real.coe_toNNReal _ (hρ_nn i), ρ]; ring

/-- Convolution of the `addNoiseCode` local Gaussian perturbation with `iidGaussian n ρDec`. -/
theorem addNoiseEncoder_conv_iidGaussian {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : DeterministicCode M n) (ρDec ρDelta : ℝ) (f : M → Fin n → ℝ)
    (xm : Fin n → ℝ) (m : M) :
    ((heteroGaussian fun i ↦ (f m i) ^ 2 * ρDelta).map
      (fun g i ↦ H.encoder m i + xm i + g i)) ∗ iidGaussian n ρDec =
    ((heteroGaussian fun i ↦ (f m i) ^ 2 * ρDelta).prod (iidGaussian n ρDec)).map
      (fun p i ↦ H.encoder m i + xm i + p.1 i + p.2 i) := by
  show ((heteroGaussian fun i ↦ (f m i) ^ 2 * ρDelta).map
    (fun g i ↦ H.encoder m i + xm i + g i)) ∗ iidGaussian n ρDec = _
  rw [Measure.conv]; conv_lhs => rw [← Measure.map_id (μ := iidGaussian n ρDec)]
  rw [Measure.map_prod_map _ _ (by fun_prop) measurable_id,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-- Marginal law of a single shift coordinate `t m i` under `addNoiseShiftMeasure`. -/
theorem addNoiseShiftMeasure_eval_coord {M : Type*} [Fintype M] {n : ℕ}
    (ρDelta : ℝ) (f : M → Fin n → ℝ) (m : M) (i : Fin n) :
    (addNoiseShiftMeasure M n ρDelta f).map (fun t : M → Fin n → ℝ ↦ t m i) =
      gaussianReal 0 ((1 - (f m i) ^ 2) * ρDelta).toNNReal := by
  rw [addNoiseShiftMeasure_def]
  exact ((measurePreserving_eval _ i).comp (measurePreserving_eval
    (fun m' ↦ Measure.pi fun j : Fin n ↦ gaussianReal 0 ((1 - (f m' j) ^ 2) * ρDelta).toNNReal)
    m)).map_eq

/-- Law of a linear combination `∑ i, w i * t m i` of the random shift `t m` under
`addNoiseShiftMeasure`. -/
theorem addNoiseShiftMeasure_linear_sum {M : Type*} [Fintype M] {n : ℕ}
    {ρDelta : ℝ} {f : M → Fin n → ℝ}
    (hσ_nn : ∀ m i, 0 ≤ (1 - (f m i) ^ 2) * ρDelta) (m : M) (w : Fin n → ℝ) :
    (addNoiseShiftMeasure M n ρDelta f).map (fun t : M → Fin n → ℝ ↦ ∑ i : Fin n, w i * t m i) =
      gaussianReal 0 (∑ i : Fin n, w i ^ 2 * ((1 - (f m i) ^ 2) * ρDelta)).toNNReal := by
  let μm : Measure (Fin n → ℝ) :=
    Measure.pi fun i : Fin n ↦ gaussianReal 0 ((1 - (f m i) ^ 2) * ρDelta).toNNReal
  have hmp_m : MeasurePreserving (Function.eval m) (addNoiseShiftMeasure M n ρDelta f) μm := by
    rw [addNoiseShiftMeasure_def]; exact measurePreserving_eval _ m
  have hmap_m : (addNoiseShiftMeasure M n ρDelta f).map
      (fun t : M → Fin n → ℝ ↦ ∑ i : Fin n, w i * t m i) =
      μm.map (fun x : Fin n → ℝ ↦ ∑ i : Fin n, w i * x i) := by
    rw [← hmp_m.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [hmap_m]; apply Measure.ext_of_charFun; ext u
  have hind : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ w i * x i) μm :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun i z ↦ w i * z) (fun _ ↦ by fun_prop)
  have hchar_sum : ∀ s : Finset (Fin n),
      charFun (μm.map (fun x : Fin n → ℝ ↦ ∑ i ∈ s, w i * x i)) u =
        ∏ i ∈ s, charFun (μm.map (fun x : Fin n → ℝ ↦ w i * x i)) u := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.prod_empty]
      rw [Measure.map_const, measure_univ, one_smul, charFun_dirac]; simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; rw [Finset.prod_insert ha, ← ih]
      have hind_as : IndepFun (fun x : Fin n → ℝ ↦ w a * x a)
          (fun x : Fin n → ℝ ↦ ∑ i ∈ s, w i * x i) μm := by
        have hsum_fn : (fun x : Fin n → ℝ ↦ ∑ i ∈ s, w i * x i) =
            ∑ i ∈ s, fun x : Fin n → ℝ ↦ w i * x i := by ext x; simp
        rw [hsum_fn]; exact (hind.indepFun_finsetSum_of_notMem (fun _ ↦ by fun_prop) ha).symm
      have hconv : μm.map (fun x : Fin n → ℝ ↦ w a * x a + ∑ i ∈ s, w i * x i) =
          (μm.map (fun x : Fin n → ℝ ↦ w a * x a)) ∗
            (μm.map (fun x : Fin n → ℝ ↦ ∑ i ∈ s, w i * x i)) := by
        have hprod_eq := (indepFun_iff_map_prod_eq_prod_map_map
          (by fun_prop : Measurable fun x : Fin n → ℝ ↦ w a * x a).aemeasurable
          (by fun_prop : Measurable fun x : Fin n → ℝ ↦
            ∑ i ∈ s, w i * x i).aemeasurable).mp hind_as
        rw [Measure.conv, ← hprod_eq, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
      rw [hconv, charFun_conv]
  rw [hchar_sum Finset.univ, charFun_gaussianReal]
  have hterm (i : Fin n) : charFun (μm.map (fun x : Fin n → ℝ ↦ w i * x i)) u =
      Complex.exp (-(((w i ^ 2 * ((1 - (f m i) ^ 2) * ρDelta)).toNNReal : ℝ) * u ^ 2 / 2)) := by
    have hev : μm.map (Function.eval i) =
        gaussianReal 0 ((1 - (f m i) ^ 2) * ρDelta).toNNReal :=
      (measurePreserving_eval _ i).map_eq
    have hmul : μm.map (fun x : Fin n → ℝ ↦ w i * x i) =
        (gaussianReal 0 ((1 - (f m i) ^ 2) * ρDelta).toNNReal).map (w i * ·) := by
      rw [← hev, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [hmul, gaussianReal_map_const_mul, mul_zero, charFun_gaussianReal]; congr 1
    have hnn : 0 ≤ w i ^ 2 * ((1 - (f m i) ^ 2) * ρDelta) :=
      mul_nonneg (sq_nonneg _) (hσ_nn m i)
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_mul, NNReal.coe_mk,
      Real.coe_toNNReal _ hnn, Real.coe_toNNReal _ (hσ_nn m i)]
  simp_rw [hterm, ← Complex.exp_sum]; congr 1
  have hsum_nn : 0 ≤ ∑ i : Fin n, w i ^ 2 * ((1 - (f m i) ^ 2) * ρDelta) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hσ_nn m i)
  rw [Real.coe_toNNReal _ hsum_nn]
  simp_rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (hσ_nn m _))]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Complex.ofReal_sum]

/-- Gaussian upper tail bound `P(X > B) ≤ √(2 / π) exp(-B² / (2 V))` for `0 ≤ V, B`. -/
theorem gaussianReal_upper_tail_le {V B : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B) :
    (gaussianReal 0 V.toNNReal).real {x : ℝ | B < x} ≤
      Real.sqrt (2 / Real.pi) * Real.exp (-B ^ 2 / (2 * V)) := by
  rcases hV.eq_or_lt with rfl | hV_pos
  · have hnot : (0 : ℝ) ∉ {x : ℝ | B < x} := by simp only [mem_ofPred_eq]; linarith
    rw [Real.toNNReal_zero, gaussianReal_zero_var, Measure.dirac_real_apply,
      Set.indicator_of_notMem hnot, mul_zero, div_zero, Real.exp_zero, mul_one]
    positivity
  · rcases hB.eq_or_lt with rfl | hB_pos
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
        Real.exp_zero, mul_one]
      have hhalf : (gaussianReal 0 V.toNNReal).real {x : ℝ | 0 < x} ≤ 1 / 2 := by
        have hneg : (gaussianReal 0 V.toNNReal).map (fun x : ℝ ↦ -x) =
            gaussianReal 0 V.toNNReal := by rw [gaussianReal_map_neg, neg_zero]
        have hlt_eq : (gaussianReal 0 V.toNNReal).real {x : ℝ | x < 0} =
            (gaussianReal 0 V.toNNReal).real {x : ℝ | 0 < x} := by
          have hpre : ((fun x : ℝ ↦ -x) ⁻¹' {x : ℝ | x < 0}) = {x : ℝ | 0 < x} := by ext x; simp
          rw [show (gaussianReal 0 V.toNNReal).real {x : ℝ | x < 0} =
              ((gaussianReal 0 V.toNNReal).map (fun x : ℝ ↦ -x)).real {x : ℝ | x < 0} by
              rw [hneg],
            map_measureReal_apply measurable_neg
              (show MeasurableSet {x : ℝ | x < 0} from measurableSet_Iio), hpre]
        have hdisj : Disjoint {x : ℝ | x < 0} {x : ℝ | 0 < x} :=
          Set.disjoint_left.mpr fun (x : ℝ) (h1 : x < 0) (h2 : 0 < x) ↦ lt_asymm h1 h2
        have hsum_le : (gaussianReal 0 V.toNNReal).real {x : ℝ | x < 0} +
            (gaussianReal 0 V.toNNReal).real {x : ℝ | 0 < x} ≤ 1 := by
          rw [← measureReal_union hdisj (measurableSet_lt measurable_const measurable_id)]
          exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
        linarith
      refine hhalf.trans (Real.le_sqrt_of_sq_le ?_)
      rw [div_pow, one_pow, le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
    · let z : ℝ := B / Real.sqrt V
      have hz_pos : 0 < z := div_pos hB_pos (Real.sqrt_pos.mpr hV_pos)
      have hscale : gaussianReal 0 V.toNNReal =
          (gaussianReal 0 1).map (fun u : ℝ ↦ Real.sqrt V * u) := by
        rw [gaussianReal_map_const_mul, mul_zero, mul_one]
        congr 1; ext; simp [Real.coe_toNNReal _ hV_pos.le, Real.sq_sqrt hV_pos.le]
      rw [hscale, map_measureReal_apply (measurable_const_mul (Real.sqrt V))
        (show MeasurableSet {x : ℝ | B < x} from measurableSet_Ioi)]
      have hpre_z : ((fun u : ℝ ↦ Real.sqrt V * u) ⁻¹' {x : ℝ | B < x}) = {u : ℝ | z < u} := by
        ext u; simp only [mem_preimage, mem_ofPred_eq, z, div_lt_iff₀' (Real.sqrt_pos.mpr hV_pos)]
      rw [hpre_z]
      have hsymm : (gaussianReal 0 1).real {u : ℝ | z < u} ≤ stdNormalCDF (-z) := by
        have hneg : (gaussianReal 0 1).map (fun u : ℝ ↦ -u) = gaussianReal 0 1 := by
          rw [gaussianReal_map_neg, neg_zero]
        have hsub : {u : ℝ | z < u} ⊆ (fun u : ℝ ↦ -u) ⁻¹' Set.Iic (-z) := fun u hu ↦ by
          simp only [mem_preimage, mem_Iic, mem_ofPred_eq] at hu ⊢; linarith
        calc
          (gaussianReal 0 1).real {u : ℝ | z < u}
            ≤ (gaussianReal 0 1).real ((fun u : ℝ ↦ -u) ⁻¹' Set.Iic (-z)) :=
                measureReal_mono hsub (measure_ne_top _ _)
          _ = ((gaussianReal 0 1).map (fun u : ℝ ↦ -u)).real (Set.Iic (-z)) :=
                (map_measureReal_apply (by fun_prop) measurableSet_Iic).symm
          _ = stdNormalCDF (-z) := by rw [hneg, stdNormalCDF_def, cdf_eq_real]
      refine hsymm.trans ((stdNormalCDF_neg_le hz_pos.le).trans ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
      dsimp only [z]; rw [div_pow, Real.sq_sqrt hV_pos.le]; exact le_of_eq (by ring)

/-- Total quadratic energy bound across overlay level sets when each `k ∈ K` satisfies a
chi-squared bound and `f m i = 1` implies `t m i = 0`. -/
theorem overlay_quad_sum_le {M : Type*} [Fintype M] {n : ℕ} {r γ ρDelta c : ℝ}
    {K : Finset ℝ} {f : M → Fin n → ℝ} (hf : IsOverlayCode r K γ f)
    (hρDelta : 0 ≤ ρDelta) (hc : 0 ≤ c) (m : M) (t : M → Fin n → ℝ)
    (ht1 : ∀ i : Fin n, f m i = 1 → t m i = 0)
    (hle : ∀ k ∈ K, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ f m i = k), (t m i) ^ 2 ≤
      (overlayBlockSize K n : ℝ) * (1 + c) * ((1 - k ^ 2) * ρDelta)) :
    ∑ i : Fin n, ((t m i) ^ 2 + (f m i) ^ 2 * ρDelta) ≤
      (n : ℝ) * ρDelta + (K.card : ℝ) * (overlayBlockSize K n : ℝ) * c * ρDelta := by
  classical
  set ℓ := overlayBlockSize K n
  let I1 := Finset.univ.filter fun i : Fin n ↦ f m i = 1
  have h1_notK : (1 : ℝ) ∉ K := fun h1 ↦ lt_irrefl (1 : ℝ) (hf.subset_Ico 1 h1).2
  have hbi :
      Finset.univ = I1 ∪ K.biUnion (fun k ↦ Finset.univ.filter fun i : Fin n ↦ f m i = k) := by
    ext i; simp only [I1, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, Finset.mem_biUnion, true_iff]
    have hm_ext := hf.range_subset m i
    rw [overlayExtendedLevels_def, Finset.mem_insert] at hm_ext
    rcases hm_ext with h1 | hkK
    · exact Or.inl h1
    · exact Or.inr ⟨f m i, hkK, rfl⟩
  have hdisj1 : Disjoint I1 (K.biUnion fun k ↦ Finset.univ.filter fun i : Fin n ↦ f m i = k) := by
    rw [Finset.disjoint_left]; intro i hi1 hiK
    rcases Finset.mem_biUnion.mp hiK with ⟨k, hkK, hik⟩
    exact h1_notK ((Finset.mem_filter.mp hi1).2 ▸ (Finset.mem_filter.mp hik).2 ▸ hkK)
  have hdisjK : (K : Set ℝ).PairwiseDisjoint
      (fun k ↦ Finset.univ.filter fun i : Fin n ↦ f m i = k) := by
    intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro i h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hI1_sum : ∑ i ∈ I1, ((t m i) ^ 2 + (f m i) ^ 2 * ρDelta) = (I1.card : ℝ) * ρDelta := by
    have hterm : ∀ i ∈ I1, (t m i) ^ 2 + (f m i) ^ 2 * ρDelta = ρDelta := fun i hi ↦ by
      have hf1 : f m i = 1 := (Finset.mem_filter.mp hi).2; rw [ht1 i hf1, hf1]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hK_sum : (∑ k ∈ K, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ f m i = k),
      ((t m i) ^ 2 + (f m i) ^ 2 * ρDelta)) ≤ (K.card : ℝ) * ((ℓ : ℝ) * (1 + c) * ρDelta) := by
    refine (Finset.sum_le_sum fun k hkK ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    let Ik := Finset.univ.filter fun i : Fin n ↦ f m i = k
    have hIk_c : Ik.card = ℓ := hf.level_count m k hkK
    have hrew : ∑ i ∈ Ik, ((t m i) ^ 2 + (f m i) ^ 2 * ρDelta) =
        (∑ i ∈ Ik, (t m i) ^ 2) + (ℓ : ℝ) * (k ^ 2 * ρDelta) := by
      rw [Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
        Finset.sum_const, hIk_c, nsmul_eq_mul]
    rw [hrew]; have h1 := hle k hkK
    have hnonneg : 0 ≤ (ℓ : ℝ) * c * k ^ 2 * ρDelta := by positivity
    linarith [show (ℓ : ℝ) * (1 + c) * ((1 - k ^ 2) * ρDelta) + (ℓ : ℝ) * (k ^ 2 * ρDelta) =
      (ℓ : ℝ) * (1 + c) * ρDelta - (ℓ : ℝ) * c * k ^ 2 * ρDelta by ring]
  have hcard_tot : (I1.card : ℝ) + (K.card : ℝ) * (ℓ : ℝ) = (n : ℝ) := by
    have hnat : n = I1.card + K.card * ℓ := by
      have hcard := congrArg Finset.card hbi
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj1,
        Finset.card_biUnion hdisjK] at hcard
      have hsum_k : ∑ k ∈ K, (Finset.univ.filter fun i : Fin n ↦ f m i = k).card = K.card * ℓ := by
        rw [Finset.sum_congr rfl fun k hk ↦ hf.level_count m k hk, Finset.sum_const, nsmul_eq_mul]
        rfl
      omega
    exact_mod_cast hnat.symm
  conv_lhs => rw [hbi]
  rw [Finset.sum_union hdisj1, Finset.sum_biUnion hdisjK, hI1_sum]
  have hid2 : (I1.card : ℝ) * ρDelta + (K.card : ℝ) * ((ℓ : ℝ) * (1 + c) * ρDelta) =
      ((I1.card : ℝ) + (K.card : ℝ) * (ℓ : ℝ)) * ρDelta +
        (K.card : ℝ) * (ℓ : ℝ) * c * ρDelta := by ring
  rw [hcard_tot] at hid2; linarith

/-- Coordinatewise measurable functions of a product probability measure are mutually
independent. -/
theorem iIndepFun_pi_eval_comp {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (g : ∀ i, α i → β i) (hg : ∀ i, Measurable (g i)) :
    iIndepFun (fun i (x : ∀ j, α j) ↦ g i (x i)) (Measure.pi μ) :=
  (iIndepFun_pi fun _ ↦ aemeasurable_id).comp g hg

end Papers.arxiv_2111_06386

end
