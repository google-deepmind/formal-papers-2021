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

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2111_06386.DecimationDetector
public import Papers.arxiv_2111_06386.Defs
public import Papers.arxiv_2111_06386.OverlayCodes

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2111_06386.AddNoiseTargeted
import Papers.arxiv_2111_06386.GaussianLemmas
import Papers.arxiv_2111_06386.GaussianPosterior
import TauCeti.MeasureTheory.Measure.Real

/-!
# Code Modification 2: Non-Asymptotic Decimation Theorem (`thm:2ndcode`)

Formalizes the non-asymptotic performance theorem `decimationModification_nonasymptotic`
(`thm:2ndcode`) and deterministic existence `exists_decimateCodeFull` for the repaired Code
Modification 2 (`decimateCodeFull`) from Graves, Beemer, Kliewer, Kosut, and Yu,
*"Keyless Authentication for AWGN Channels"*, `arXiv:2111.06386`.

## Main declarations

- `Papers.arxiv_2111_06386.decimationModification_good_subsets_ge`: high-probability (`≥ 1 -
  e^{-n} - e^{-n/2}`) subset-decimation guarantee for any good shift realization `t`.
- `Papers.arxiv_2111_06386.decimationModification_nonasymptotic`: high-probability non-asymptotic
  rate, power, error probability, and untargeted false-authentication bounds (`thm:2ndcode`).
- `Papers.arxiv_2111_06386.exists_decimateCodeFull`: deterministic existence of a valid shift
  and decimated subset pair `(t, M‡)` for every `n ≥ 2`.

## Source correspondence

In `main.tex`:
- Appendix `app:gen`, Theorem `thm:2ndcode` (lines 1275–1311), and Appendix `app:2ndcode`
  (lines 2223–2505): `decimationModification_good_subsets_ge`,
  `decimationModification_nonasymptotic`, `exists_decimateCodeFull`.

## Formalization Notes

In `main.tex`:
1. `code:addnoise` (line 738) checks only `k ∈ K` and omits `k = 1` (`I₁`), invalidating
   `eq:2ndcode:pac` (line 2371) on coordinates where `f_i(c) = 1`; `decimateCodeFull` uses the
   repaired detector `addNoiseDetectorFull`.
2. `code:decimate` (line 1258) prints `ω_K` and `r_J` for `ω_H` and `r_H`, and line 2386 bounds
   `x_i(c) + t_i(c)` by `√(n ω_H)`, ignoring `t_i(c)`; `decimationGridBoundRepaired` uses the
   `thm:1stcode` power bound `addNoisePowerBound`.
3. `thm:2ndcode` (line 1293) prints `√(2 n e^{-n r_H})` instead of `√(2 n e^{-n r‡})`
   (`main.tex:2341`).
See `Papers/arxiv_2111_06386/README.md`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Real Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_06386

/-! ### 1. Posterior false-authentication reduction for `decimateCodeFull` -/

private def decProb {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : DeterministicCode M n) (ρDec ρDelta ρAdv δ : ℝ) (K : Finset ℝ)
    (f t : M → Fin n → ℝ) (m : M) (μ : Fin n → ℝ) (c : M) : ℝ :=
  (heteroGaussian fun i ↦ residualAdvVar ρDec ρDelta ρAdv (f m i)).real
    {g : Fin n → ℝ | addNoiseDecoderFull H ρDec ρDelta δ K f t (g + μ) = Sum.inl c}

private lemma decProb_le_addNoise {M : Type*} [MeasurableSpace M] [Fintype M] {n : ℕ}
    (H : DeterministicCode M n) {ρDec ρDelta ρAdv δ γ : ℝ} {K : Finset ℝ}
    {f : M → Fin n → ℝ} (hρDec : 0 < ρDec) (hρDelta : 0 < ρDelta) (hρAdv : 0 < ρAdv)
    (hδ0 : 0 < δ) (hf : IsOverlayCode (codeRate H.toStochasticCode) K γ f)
    (t : M → Fin n → ℝ) {m c : M} (hmc : m ≠ c) (μ : Fin n → ℝ) :
    decProb H ρDec ρDelta ρAdv δ K f t m μ c ≤
      2 * Real.exp (-(1 - γ) / 8 * (overlayBlockSize K n : ℝ) *
        (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) ^ 2) := by
  let τ : Fin n → ℝ := fun i ↦ residualAdvVar ρDec ρDelta ρAdv (f m i)
  have hsub :
      {g : Fin n → ℝ | addNoiseDecoderFull H ρDec ρDelta δ K f t (g + μ) = Sum.inl c} ⊆
        {g : Fin n → ℝ | addNoiseDecoder H ρDec ρDelta δ K f t (g + μ) = Sum.inl c} :=
    fun _ hg ↦ addNoiseDecoderFull_eq_inl_imp_addNoiseDecoder hg
  have hle := (measureReal_mono hsub (measure_ne_top (heteroGaussian τ) _)).trans
    (addNoiseDecoder_heteroGaussian_shift_prob_le H hρDec hρDelta hρAdv hδ0 hf t hmc μ)
  have hγ_ge : 1 - γ ≤ γ := by linarith [hf.half_lt_gamma]
  have hsq_nn : 0 ≤ (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) ^ 2 := sq_nonneg _
  have hℓ_nn : (0 : ℝ) ≤ (overlayBlockSize K n : ℝ) := Nat.cast_nonneg _
  have hexp_le :
      Real.exp (-(1 / 8 : ℝ) * (overlayBlockSize K n : ℝ) * γ *
          (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) ^ 2) ≤
        Real.exp (-(1 - γ) / 8 * (overlayBlockSize K n : ℝ) *
          (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_; nlinarith [mul_nonneg hℓ_nn hsq_nn]
  have heq_ex :
      -(1 / 8 : ℝ) * (overlayBlockSize K n : ℝ) * (1 - γ) *
          (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) ^ 2 =
        -(1 - γ) / 8 * (overlayBlockSize K n : ℝ) *
          (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) ^ 2 := by ring
  rw [heq_ex] at hle
  change decProb H ρDec ρDelta ρAdv δ K f t m μ c ≤ _ at hle
  linarith

private lemma sum_decProb_le_one {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Finite M] {n : ℕ} (H : DeterministicCode M n)
    (ρDec ρDelta ρAdv δ : ℝ) (K : Finset ℝ) (f t : M → Fin n → ℝ)
    (m : M) (μ : Fin n → ℝ) (S : Finset M) :
    ∑ c ∈ S, decProb H ρDec ρDelta ρAdv δ K f t m μ c ≤ 1 := by
  let ν := heteroGaussian fun i ↦ residualAdvVar ρDec ρDelta ρAdv (f m i)
  let A (c : M) : Set (Fin n → ℝ) :=
    {g : Fin n → ℝ | addNoiseDecoderFull H ρDec ρDelta δ K f t (g + μ) = Sum.inl c}
  have hA_meas (c : M) : MeasurableSet (A c) :=
    (measurableSet_singleton_inl_full c).preimage
      ((measurable_addNoiseDecoderFull H ρDec ρDelta δ K f t).comp
        (measurable_id.add measurable_const))
  have hA_disj : (S : Set M).PairwiseDisjoint A := fun c₁ _ c₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro g h1 h2
    exact hne (Sum.inl.inj (h1.symm.trans h2))
  have hunion : (∑ c ∈ S, ν.real (A c)) = ν.real (⋃ c ∈ S, A c) := by
    rw [measureReal_biUnion_finset hA_disj (fun c _ ↦ hA_meas c)]
  calc ∑ c ∈ S, decProb H ρDec ρDelta ρAdv δ K f t m μ c
      = ∑ c ∈ S, ν.real (A c) := rfl
    _ = ν.real (⋃ c ∈ S, A c) := hunion
    _ ≤ 1 := measureReal_le_one

private lemma decimateCodeFull_falseAuthProb_le_sup {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype M] [DecidableEq M] {n : ℕ}
    (H : DeterministicCode M n) {ρDec ρDelta ρAdv δ : ℝ}
    (hρDec : 0 < ρDec) (hρDelta : 0 < ρDelta) (hρAdv : 0 < ρAdv)
    (K : Finset ℝ) (f t : M → Fin n → ℝ) (MDagger : Finset M) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (m : M) (μ : Fin n → ℝ),
      ∑ c ∈ MDagger.erase m, decProb H ρDec ρDelta ρAdv δ K f t m μ c ≤ B) :
    falseAuthProb (decimateCodeFull H ρDec ρDelta δ K f t MDagger) ρDec ρAdv ≤ B := by
  classical
  set J := decimateCodeFull H ρDec ρDelta δ K f t MDagger
  rw [falseAuthProb_def]
  refine Real.sSup_le ?_ hB
  rintro q ⟨Z, a, hZ_meas, rfl⟩
  let m : M := a.1
  let τ : Fin n → ℝ := fun i ↦ residualAdvVar ρDec ρDelta ρAdv (f m i)
  let ρ : Fin n → ℝ := fun i ↦ (f m i) ^ 2 * ρDelta
  have hρ_nn : ∀ i, 0 ≤ ρ i := fun i ↦ mul_nonneg (sq_nonneg _) hρDelta.le
  let baseJoint : Measure ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :=
    (heteroGaussian ρ).prod ((iidGaussian n ρAdv).prod (iidGaussian n ρDec))
  let badSet : Set (MDagger ⊕ Unit) := ({Sum.inl a, Sum.inr ()} : Set (MDagger ⊕ Unit))ᶜ
  have hbad_meas : MeasurableSet badSet := by
    have hinr : MeasurableSet ({Sum.inr ()} : Set (M ⊕ Unit)) := by
      have h : ({Sum.inr ()} : Set (M ⊕ Unit)) =
          Sum.elim (fun _ : M ↦ (0 : ℝ)) (fun _ : Unit ↦ 1) ⁻¹' {1} := by
        ext x; cases x <;> simp
      rw [h]
      exact (measurableSet_singleton (1 : ℝ)).preimage
        (measurable_const.sumElim measurable_const)
    have hpre : ({Sum.inl a, Sum.inr ()} : Set (MDagger ⊕ Unit)) =
        Sum.map Subtype.val id ⁻¹' ({Sum.inl a.1, Sum.inr ()} : Set (M ⊕ Unit)) := by
      ext x; rcases x with ⟨x, hx⟩ | u <;> simp [Subtype.ext_iff]
    have hbase : MeasurableSet ({Sum.inl a.1, Sum.inr ()} : Set (M ⊕ Unit)) := by
      rw [Set.insert_eq]
      exact (measurableSet_singleton_inl_full a.1).union hinr
    rw [show badSet = ({Sum.inl a, Sum.inr ()} : Set (MDagger ⊕ Unit))ᶜ from rfl, hpre]
    exact (hbase.preimage (measurable_subtype_coe.sumMap measurable_id)).compl
  let F : Set ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :=
    {u | J.decoder (H.encoder m + t m + u.1 + u.2.2 + Z (H.encoder m + t m + u.2.1, a)) ∈
      badSet}
  have hF_meas : MeasurableSet F := by
    refine hbad_meas.preimage (J.measurable_decoder.comp ?_)
    have hZ_part : Measurable fun u : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        Z (H.encoder m + t m + u.2.1, a) :=
      hZ_meas.comp ((measurable_const.add (measurable_fst.comp measurable_snd)).prodMk
        measurable_const)
    exact ((measurable_const.add measurable_fst).add (measurable_snd.comp measurable_snd)).add
      hZ_part
  have hmap_base : adversaryFalseAuthEventProb J ρDec ρAdv Z a =
      baseJoint.real {q | (q.1, q.1 + q.2.1, q.2.2) ∈ F} := by
    rw [adversaryFalseAuthEventProb_def, channelNoiseJoint_def, decimateCodeFull_encoder,
      addNoiseEncoder_def]
    let encFn : (Fin n → ℝ) → (Fin n → ℝ) := fun g i ↦ H.encoder m i + t m i + g i
    have henc_meas : Measurable encFn := by fun_prop
    have hprod_map :
        (((heteroGaussian ρ).map encFn).prod ((iidGaussian n ρAdv).prod (iidGaussian n ρDec))) =
          baseJoint.map (Prod.map encFn id) := by
      conv_lhs => rw [← Measure.map_id (μ := (iidGaussian n ρAdv).prod (iidGaussian n ρDec))]
      rw [Measure.map_prod_map _ _ henc_meas measurable_id]
    have hS_meas : MeasurableSet
        {p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) |
          J.decoder (p.1 + p.2.2 + Z (p.1 + p.2.1, a)) ∈ badSet} := by
      refine hbad_meas.preimage (J.measurable_decoder.comp ?_)
      have hZ_p : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
          Z (p.1 + p.2.1, a) :=
        hZ_meas.comp ((measurable_fst.add (measurable_fst.comp measurable_snd)).prodMk
          measurable_const)
      exact (measurable_fst.add (measurable_snd.comp measurable_snd)).add hZ_p
    have hS_eq :
        {p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) |
          J.decoder (p.1 + p.2.2 + Z (p.1 + p.2.1, a)) ∉
            ({Sum.inl a, Sum.inr ()} : Set (MDagger ⊕ Unit))} =
          {p | J.decoder (p.1 + p.2.2 + Z (p.1 + p.2.1, a)) ∈ badSet} := rfl
    rw [hprod_map, hS_eq, map_measureReal_apply (henc_meas.prodMap measurable_id) hS_meas]
    congr 1 with q
    simp only [mem_preimage, mem_ofPred_eq, F, Prod.map, id_eq]
    have henc : encFn q.1 = H.encoder m + t m + q.1 := by ext j; simp [encFn, add_assoc]
    have harg : encFn q.1 + q.2.1 = H.encoder m + t m + (q.1 + q.2.1) := by rw [henc, add_assoc]
    rw [harg, henc]
  let μPost (s : Fin n → ℝ) : Measure (Fin n → ℝ) :=
    Measure.pi fun i ↦ gaussianReal (ρ i / (ρ i + ρAdv) * s i) (ρ i * ρAdv / (ρ i + ρAdv)).toNNReal
  let condVal (s : Fin n → ℝ) : ℝ :=
    ((μPost s).prod (iidGaussian n ρDec)).real {w | (w.1, s, w.2) ∈ F}
  have hsingle_s (s : Fin n → ℝ) : condVal s ≤ B := by
    let ρPost : Fin n → ℝ := fun i ↦ ρ i * ρAdv / (ρ i + ρAdv)
    have hρPost_nn : ∀ i, 0 ≤ ρPost i := fun i ↦ div_nonneg (mul_nonneg (hρ_nn i) hρAdv.le)
      (add_nonneg (hρ_nn i) hρAdv.le)
    let mPost : Fin n → ℝ := fun i ↦ ρ i / (ρ i + ρAdv) * s i
    let μs : Fin n → ℝ := H.encoder m + t m + mPost + Z (H.encoder m + t m + s, a)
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
    have hdec_meas : MeasurableSet {g : Fin n → ℝ | J.decoder (g + μs) ∈ badSet} :=
      hbad_meas.preimage (J.measurable_decoder.comp (measurable_id.add measurable_const))
    have hcond_eq : condVal s =
        (heteroGaussian τ).real {g : Fin n → ℝ | J.decoder (g + μs) ∈ badSet} := by
      dsimp only [condVal]
      rw [← hconv_eq, map_measureReal_apply (by fun_prop) hdec_meas]
      congr 1 with w; simp only [mem_preimage, mem_ofPred_eq, F]
      rw [show H.encoder m + t m + w.1 + w.2 + Z (H.encoder m + t m + s, a) =
        (fun i ↦ w.1 i + w.2 i - mPost i) + μs by ext i; simp [μs]; ring]
    have hset_sub : {g : Fin n → ℝ | J.decoder (g + μs) ∈ badSet} =
        ⋃ c ∈ MDagger.erase m,
          {g : Fin n → ℝ | addNoiseDecoderFull H ρDec ρDelta δ K f t (g + μs) = Sum.inl c} := by
      ext g; simp only [mem_ofPred_eq, badSet, mem_compl_iff, mem_insert_iff,
        mem_singleton_iff, mem_iUnion, Finset.mem_erase, exists_prop]
      rw [decimateCodeFull_decoder]
      cases hdec : addNoiseDecoderFull H ρDec ρDelta δ K f t (g + μs) with
      | inr u => cases u; simp
      | inl c =>
        dsimp only
        split_ifs with hc
        · constructor
          · intro hne; refine ⟨c, ⟨fun hcm ↦ hne (Or.inl (by
              congr 1; exact Subtype.ext hcm)), hc⟩, rfl⟩
          · rintro ⟨c', ⟨hc'ne, _⟩, hc'eq⟩
            have hcc' := Sum.inl.inj hc'eq
            rintro (h1 | h2)
            · exact hc'ne (hcc'.symm.trans (congrArg Subtype.val (Sum.inl.inj h1)))
            · cases h2
        · simp only [or_true, not_true_eq_false, false_iff, not_exists, not_and]
          intro c' hc' heq
          exact hc ((Sum.inl.inj heq).symm ▸ hc'.2)
    have hA_meas (c : M) : MeasurableSet
        {g : Fin n → ℝ | addNoiseDecoderFull H ρDec ρDelta δ K f t (g + μs) = Sum.inl c} :=
      (measurableSet_singleton_inl_full c).preimage
        ((measurable_addNoiseDecoderFull H ρDec ρDelta δ K f t).comp
          (measurable_id.add measurable_const))
    have hA_disj : ((MDagger.erase m : Finset M) : Set M).PairwiseDisjoint
        (fun c ↦ {g : Fin n → ℝ |
          addNoiseDecoderFull H ρDec ρDelta δ K f t (g + μs) = Sum.inl c}) := by
      intro c₁ _ c₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro g h1 h2
      exact hne (Sum.inl.inj (h1.symm.trans h2))
    rw [hcond_eq, hset_sub, measureReal_biUnion_finset hA_disj (fun c _ ↦ hA_meas c)]
    exact hbound m μs
  calc
    adversaryFalseAuthEventProb J ρDec ρAdv Z a
      = baseJoint.real {q | (q.1, q.1 + q.2.1, q.2.2) ∈ F} := hmap_base
    _ ≤ sSup (Set.range condVal) :=
        heteroGaussian_prod_posterior_le_sup hρ_nn hρAdv (iidGaussian n ρDec) hF_meas
    _ ≤ B := Real.sSup_le (by rintro _ ⟨s, rfl⟩; exact hsingle_s s) hB

/-! ### 2. Outside-box (`μ ∉ (-θ, θ)ⁿ`) deterministic bound -/

private lemma outside_box_sum_decProb_le {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype M] [DecidableEq M] {n : ℕ}
    (hn : 1 ≤ n) (H : DeterministicCode M n) {ρDec ρDelta ρAdv δ γ : ℝ}
    {K : Finset ℝ} {f : M → Fin n → ℝ}
    (hρDec : 0 < ρDec) (hρDelta : 0 < ρDelta) (hρAdv : 0 < ρAdv)
    (hδ0 : 0 < δ) (hf : IsOverlayCode (codeRate H.toStochasticCode) K γ f)
    {t : M → Fin n → ℝ}
    (ht_pow : codePower (addNoiseCode H ρDec ρDelta δ K f t) ≤
      addNoisePowerBound (codePower H.toStochasticCode)
        (codeRate H.toStochasticCode) ρDelta K n)
    {MDagger : Finset M}
    (hMD_card : (MDagger.card : ℝ) ≤ Real.exp ((n : ℝ) * codeRate H.toStochasticCode))
    (m : M) {μ : Fin n → ℝ}
    (hμ_out : ¬ ∀ i : Fin n, |μ i| ≤
      decimationGridBoundRepaired (codePower H.toStochasticCode)
        (codeRate H.toStochasticCode) ρDec ρDelta δ K
        (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) n) :
    ∑ c ∈ MDagger.erase m, decProb H ρDec ρDelta ρAdv δ K f t m μ c ≤
      (2 * (n : ℝ) + 1 / (2 * Real.sqrt ((n : ℝ) * ρDec))) *
        Real.exp (-(1 - γ) / 8 * (overlayBlockSize K n : ℝ) *
          (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) ^ 2) := by
  classical
  set rH := codeRate H.toStochasticCode
  set ωH := codePower H.toStochasticCode
  set lam := targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ
  set ωBar := addNoisePowerBound ωH rH ρDelta K n
  set θ := decimationGridBoundRepaired ωH rH ρDec ρDelta δ K lam n
  set τ : Fin n → ℝ := fun i ↦ residualAdvVar ρDec ρDelta ρAdv (f m i)
  push Not at hμ_out
  rcases hμ_out with ⟨i₀, hi₀_gt⟩
  have hθ_ge : Real.sqrt (3 * (n : ℝ) *
      (ωBar + (ρDelta + ρDec) * (1 + δ + 2 * lam ^ 2 + 2 * rH))) ≤ θ := by
    dsimp only [θ, ωBar]; rw [decimationGridBoundRepaired_def, decimationGridBound_def]
    exact le_max_right _ _
  have hμi_ge : Real.sqrt (3 * (n : ℝ) *
      (ωBar + (ρDelta + ρDec) * (1 + δ + 2 * lam ^ 2 + 2 * rH))) ≤ |μ i₀| :=
    hθ_ge.trans hi₀_gt.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrH_pos : 0 < rH := hf.pos_rate
  have hωBar_nn : 0 ≤ ωBar := by
    have hωL_nn : 0 ≤ codePower (addNoiseCode H ρDec ρDelta δ K f t) := by
      have hm_ne : Nonempty M := ⟨m⟩
      have hcw : 0 ≤ codewordPower (addNoiseCode H ρDec ρDelta δ K f t) m := by
        rw [codewordPower_addNoiseCode H hρDelta.le K f t m]
        exact div_nonneg (Finset.sum_nonneg fun j _ ↦ by
          nlinarith [sq_nonneg (H.encoder m j + t m j), mul_nonneg (sq_nonneg (f m j)) hρDelta.le])
          hn_pos.le
      exact hcw.trans (codewordPower_le_codePower _ m)
    exact hωL_nn.trans ht_pow
  let A := (n : ℝ) * ωBar
  let B := (n : ℝ) * (1 + δ) * (ρDelta + ρDec)
  let C := 2 * (n : ℝ) * (ρDelta + ρDec) * (lam ^ 2 + rH)
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have h3ABC : Real.sqrt A + Real.sqrt B + Real.sqrt C ≤ Real.sqrt (3 * (A + B + C)) := by
    have hcs : (Real.sqrt A + Real.sqrt B + Real.sqrt C) ^ 2 ≤ 3 * (A + B + C) := by
      have hsqA : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt hA_nn
      have hsqB : (Real.sqrt B) ^ 2 = B := Real.sq_sqrt hB_nn
      have hsqC : (Real.sqrt C) ^ 2 = C := Real.sq_sqrt hC_pos.le
      nlinarith [sq_nonneg (Real.sqrt A - Real.sqrt B), sq_nonneg (Real.sqrt B - Real.sqrt C),
        sq_nonneg (Real.sqrt C - Real.sqrt A)]
    exact Real.le_sqrt_of_sq_le hcs
  have hrad_eq : 3 * (A + B + C) =
      3 * (n : ℝ) * (ωBar + (ρDelta + ρDec) * (1 + δ + 2 * lam ^ 2 + 2 * rH)) := by
    dsimp only [A, B, C]; ring
  have hμ_ge_sum : Real.sqrt A + Real.sqrt B + Real.sqrt C ≤ |μ i₀| :=
    h3ABC.trans ((congrArg Real.sqrt hrad_eq).symm ▸ hμi_ge)
  have hτ_pos : 0 < τ i₀ := by dsimp only [τ]; rw [residualAdvVar_def]; positivity
  have hτ_le : τ i₀ ≤ ρDelta + ρDec := by
    dsimp only [τ]; rw [residualAdvVar_def]
    have hf1 : (f m i₀) ^ 2 ≤ 1 := by
      have hm := hf.range_subset m i₀
      rw [overlayExtendedLevels_def, Finset.mem_insert] at hm
      rcases hm with h1 | hkK
      · rw [h1, one_pow]
      · have hico := hf.subset_Ico _ hkK; nlinarith [hico.1, hico.2]
    have hnum_le : (f m i₀) ^ 2 * ρDelta * ρAdv ≤ ρDelta * (ρAdv + (f m i₀) ^ 2 * ρDelta) := by
      have h1 : (f m i₀) ^ 2 * ρDelta * ρAdv ≤ 1 * ρDelta * ρAdv :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf1 hρDelta.le) hρAdv.le
      have h2 : 0 ≤ (f m i₀) ^ 2 * ρDelta ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    have hdiv_le : (f m i₀) ^ 2 * ρDelta * ρAdv / ((f m i₀) ^ 2 * ρDelta + ρAdv) ≤ ρDelta := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hsingle (c : M) : decProb H ρDec ρDelta ρAdv δ K f t m μ c ≤
      Real.exp (-(n : ℝ) * rH - (n : ℝ) * lam ^ 2) := by
    have hxt : |H.encoder c i₀ + t c i₀| ≤ Real.sqrt A :=
      (encoder_add_shift_abs_le hn H hρDelta.le K f t c i₀).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht_pow hn_pos.le))
    have hsub_ev : {g : Fin n → ℝ | addNoiseDecoderFull H ρDec ρDelta δ K f t (g + μ) = Sum.inl c} ⊆
        {g : Fin n → ℝ | |(g i₀ + μ i₀) - t c i₀ - H.encoder c i₀| ≤ Real.sqrt B} := fun g hg ↦ by
      have hbd := addNoiseDecoderFull_eq_inl_coord_bound hρDec hρDelta hδ0 hf hg i₀
      simpa only [mem_ofPred_eq, Pi.add_apply, B] using hbd
    have hsub_1d : {g : Fin n → ℝ | |(g i₀ + μ i₀) - t c i₀ - H.encoder c i₀| ≤ Real.sqrt B} ⊆
        (Function.eval i₀) ⁻¹' {x : ℝ | Real.sqrt C ≤ |x|} := by
      intro g hg
      have htri : |μ i₀| - |g i₀| ≤ |g i₀ + μ i₀| := by
        simpa [add_comm] using abs_sub_abs_le_abs_add (μ i₀) (g i₀)
      have htri2 : |g i₀ + μ i₀| - |H.encoder c i₀ + t c i₀| ≤
          |(g i₀ + μ i₀) - t c i₀ - H.encoder c i₀| := by
        rw [show (g i₀ + μ i₀) - t c i₀ - H.encoder c i₀ =
          (g i₀ + μ i₀) - (H.encoder c i₀ + t c i₀) by ring]
        exact abs_sub_abs_le_abs_sub _ _
      change |(g i₀ + μ i₀) - t c i₀ - H.encoder c i₀| ≤ Real.sqrt B at hg
      change Real.sqrt C ≤ |g i₀|
      linarith
    have hev_meas : MeasurableSet {x : ℝ | Real.sqrt C ≤ |x|} :=
      measurableSet_le measurable_const (by fun_prop)
    have hmp : MeasurePreserving (Function.eval i₀) (heteroGaussian τ)
        (gaussianReal 0 (τ i₀).toNNReal) := by
      rw [heteroGaussian_def]
      exact measurePreserving_eval (fun j ↦ gaussianReal 0 (τ j).toNNReal) i₀
    have hprob_abs : (heteroGaussian τ).real
        {g : Fin n → ℝ | addNoiseDecoderFull H ρDec ρDelta δ K f t (g + μ) = Sum.inl c} ≤
        (gaussianReal 0 (τ i₀).toNNReal).real {x : ℝ | Real.sqrt C ≤ |x|} := by
      refine (measureReal_mono (hsub_ev.trans hsub_1d) (measure_ne_top _ _)).trans ?_
      rw [← map_measureReal_apply (measurable_pi_apply i₀) hev_meas, hmp.map_eq]
    let z : ℝ := Real.sqrt (C / τ i₀)
    have hz_pos : 0 < z := Real.sqrt_pos.mpr (div_pos hC_pos hτ_pos)
    have hz_sq : (n : ℝ) * rH + (n : ℝ) * lam ^ 2 ≤ z ^ 2 / 2 := by
      rw [Real.sq_sqrt (div_nonneg hC_pos.le hτ_pos.le)]
      have h1 : 2 * (n : ℝ) * (lam ^ 2 + rH) ≤ C / τ i₀ := by
        rw [le_div_iff₀ hτ_pos]
        have hC_eq : C = 2 * (n : ℝ) * (lam ^ 2 + rH) * (ρDelta + ρDec) := by
          dsimp only [C]; ring
        rw [hC_eq]; exact mul_le_mul_of_nonneg_left hτ_le (by positivity)
      linarith
    have hmap_scale : gaussianReal 0 (τ i₀).toNNReal =
        (gaussianReal 0 1).map (fun u : ℝ ↦ Real.sqrt (τ i₀) * u) := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1
      exact NNReal.coe_injective (by
        simp only [Real.coe_toNNReal _ hτ_pos.le, NNReal.coe_mk]
        exact (Real.sq_sqrt hτ_pos.le).symm)
    have hpre_z : (fun u : ℝ ↦ Real.sqrt (τ i₀) * u) ⁻¹' {x : ℝ | Real.sqrt C ≤ |x|} =
        {u : ℝ | z ≤ |u|} := by
      ext u; simp only [mem_preimage, mem_ofPred_eq, abs_mul,
        abs_of_pos (Real.sqrt_pos.mpr hτ_pos), z]
      rw [Real.sqrt_div hC_pos.le, div_le_iff₀' (Real.sqrt_pos.mpr hτ_pos)]
    have hsymm_tail : (gaussianReal 0 1).real {u : ℝ | z ≤ |u|} ≤ 2 * stdNormalCDF (-z) := by
      have hsplit : {u : ℝ | z ≤ |u|} ⊆ {u : ℝ | u ≤ -z} ∪ {u : ℝ | z ≤ u} := by
        intro u hu; simp only [mem_ofPred_eq, mem_union] at hu ⊢
        rcases le_abs.mp hu with h1 | h2
        · exact Or.inr h1
        · exact Or.inl (by linarith)
      have hneg : (gaussianReal 0 1).map (fun u : ℝ ↦ -u) = gaussianReal 0 1 := by
        rw [gaussianReal_map_neg, neg_zero]
      have hright_eq : (gaussianReal 0 1).real {u : ℝ | z ≤ u} = stdNormalCDF (-z) := by
        have hpre : (fun u : ℝ ↦ -u) ⁻¹' Set.Iic (-z) = {u : ℝ | z ≤ u} := by
          ext u; simp
        rw [← hpre, ← map_measureReal_apply measurable_neg measurableSet_Iic, hneg,
          stdNormalCDF_def, cdf_eq_real]
      have hleft_eq : (gaussianReal 0 1).real {u : ℝ | u ≤ -z} = stdNormalCDF (-z) := by
        rw [stdNormalCDF_def, cdf_eq_real]; rfl
      refine (measureReal_mono hsplit (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans_eq ?_)
      rw [hleft_eq, hright_eq]; ring
    have hcdf_le : stdNormalCDF (-z) ≤ (1 / 2 : ℝ) * Real.exp (-z ^ 2 / 2) := by
      rw [stdNormalCDF_def, ← ProbabilityTheory.gaussianQ_eq_cdf_neg]
      exact ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two hz_pos.le
    have hexp_le : 2 * stdNormalCDF (-z) ≤ Real.exp (-(n : ℝ) * rH - (n : ℝ) * lam ^ 2) :=
      (by linarith : 2 * stdNormalCDF (-z) ≤ Real.exp (-z ^ 2 / 2)).trans
        (Real.exp_le_exp.mpr (by linarith))
    refine hprob_abs.trans ?_
    rw [hmap_scale, map_measureReal_apply (measurable_const_mul _) hev_meas, hpre_z]
    exact hsymm_tail.trans hexp_le
  have hsum_le : ∑ c ∈ MDagger.erase m, decProb H ρDec ρDelta ρAdv δ K f t m μ c ≤
      Real.exp (-(n : ℝ) * lam ^ 2) := by
    calc ∑ c ∈ MDagger.erase m, decProb H ρDec ρDelta ρAdv δ K f t m μ c
        ≤ ∑ _c ∈ MDagger.erase m, Real.exp (-(n : ℝ) * rH - (n : ℝ) * lam ^ 2) :=
          Finset.sum_le_sum fun c _ ↦ hsingle c
      _ = ((MDagger.erase m).card : ℝ) *
            (Real.exp (-(n : ℝ) * rH) * Real.exp (-(n : ℝ) * lam ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, sub_eq_add_neg, Real.exp_add,
            neg_mul (n : ℝ) rH, neg_mul (n : ℝ) (lam ^ 2)]
      _ ≤ (MDagger.card : ℝ) * (Real.exp (-(n : ℝ) * rH) * Real.exp (-(n : ℝ) * lam ^ 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_le_card (Finset.erase_subset m MDagger)
      _ ≤ Real.exp ((n : ℝ) * rH) * (Real.exp (-(n : ℝ) * rH) * Real.exp (-(n : ℝ) * lam ^ 2)) :=
          mul_le_mul_of_nonneg_right hMD_card (by positivity)
      _ = Real.exp (-(n : ℝ) * lam ^ 2) := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul (n : ℝ) rH, add_neg_cancel, Real.exp_zero,
            one_mul]
  have hexp_lam : Real.exp (-(n : ℝ) * lam ^ 2) ≤
      Real.exp (-(1 - γ) / 8 * (overlayBlockSize K n : ℝ) * lam ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hℓ_le : (overlayBlockSize K n : ℝ) ≤ (n : ℝ) := by
      rw [overlayBlockSize_def]; exact_mod_cast Nat.div_le_self n _
    have h1γ_le : (1 - γ) / 8 ≤ 1 := by linarith [hf.half_lt_gamma]
    have hmul : (1 - γ) / 8 * (overlayBlockSize K n : ℝ) ≤ 1 * (n : ℝ) :=
      mul_le_mul h1γ_le hℓ_le (Nat.cast_nonneg _) zero_le_one
    nlinarith [sq_nonneg lam]
  have hone_le : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 / (2 * Real.sqrt ((n : ℝ) * ρDec)) := by
    have h2n : (2 : ℝ) ≤ 2 * (n : ℝ) := by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
    have hnn : 0 ≤ 1 / (2 * Real.sqrt ((n : ℝ) * ρDec)) := by positivity
    linarith
  exact hsum_le.trans (hexp_lam.trans (by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hone_le (Real.exp_nonneg _)))

/-! ### 3. Inside-box union bound and decimation subset probability -/

private lemma card_powersetCard_pos {M : Type*} [Fintype M] {β : ℕ} (hβM : β ≤ Fintype.card M) :
    0 < (((Finset.univ : Finset M).powersetCard β).card : ℝ) := by
  rw [Finset.card_powersetCard, Finset.card_univ]
  exact Nat.cast_pos.mpr (Nat.choose_pos hβM)

private lemma inside_box_bad_subsets_le {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype M] [DecidableEq M] {n : ℕ}
    (hn : 2 ≤ n) (H : DeterministicCode M n) {ρDec ρDelta ρAdv δ γ : ℝ}
    {K : Finset ℝ} {f : M → Fin n → ℝ}
    (hρDec : 0 < ρDec) (hρDelta : 0 < ρDelta) (hρAdv : 0 < ρAdv)
    (hδ0 : 0 < δ) (hf : IsOverlayCode (codeRate H.toStochasticCode) K γ f)
    {t : M → Fin n → ℝ} {θ rDagger : ℝ} {β : ℕ}
    (hθ_def : θ = decimationGridBoundRepaired (codePower H.toStochasticCode)
      (codeRate H.toStochasticCode) ρDec ρDelta δ K
      (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) n)
    (hrD_def : rDagger = decimatedTargetRate (codeRate H.toStochasticCode) γ
      (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) θ K n)
    (hβ_def : β = decimatedSize rDagger n)
    (hβ_lo : 2 * (n : ℝ) ≤ Real.exp ((n : ℝ) * rDagger))
    (hβ_lt : β < Fintype.card M) :
    let ℓ := overlayBlockSize K n
    let lam := targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ
    ∃ badSubsets : Finset (Finset M),
      badSubsets ⊆ (Finset.univ : Finset M).powersetCard β ∧
      (badSubsets.card : ℝ) / (((Finset.univ : Finset M).powersetCard β).card : ℝ) ≤
        Real.exp (-(n : ℝ) / 2) ∧
      ∀ MDagger ∈ (Finset.univ : Finset M).powersetCard β, MDagger ∉ badSubsets →
        ∀ (m : M) (μ : Fin n → ℝ), (∀ i : Fin n, |μ i| ≤ θ) →
          ∑ c ∈ MDagger.erase m, decProb H ρDec ρDelta ρAdv δ K f t m μ c ≤
            (2 * (n : ℝ) + 1 / (2 * Real.sqrt ((n : ℝ) * ρDec))) *
              Real.exp (-(1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2) := by
  classical
  intro ℓ lam
  set rH := codeRate H.toStochasticCode
  set ωH := codePower H.toStochasticCode
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hθ1 : 1 ≤ θ := by
    rw [hθ_def, decimationGridBoundRepaired_def, decimationGridBound_def]
    exact le_max_left _ _
  have hβ_ge2n : 2 * n ≤ β := by
    rw [hβ_def, decimatedSize_def]; exact Nat.le_floor (by exact_mod_cast hβ_lo)
  have hβ1 : 1 ≤ β := by omega
  have hβ_le_exp : (β : ℝ) ≤ Real.exp ((n : ℝ) * rDagger) := by
    rw [hβ_def, decimatedSize_def]; exact Nat.floor_le (Real.exp_pos _).le
  have htot_pos : 0 < ((Finset.univ.powersetCard β).card : ℝ) :=
    card_powersetCard_pos (M := M) hβ_lt.le
  let T : ℝ := 2 * (n : ℝ) * Real.exp (-(1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2)
  let η₀ : ℝ := 2 * Real.exp (-(1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2)
  have hη₀_pos : 0 < η₀ := by positivity
  have hT_pos : 0 < T := by positivity
  let cGrid : ℝ := Real.sqrt 2 * (n : ℝ) * Real.exp ((1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2)
  have hcGrid_pos : 0 < cGrid := by positivity
  have h2θc : 1 ≤ (θ - -θ) * cGrid := by
    have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hf.gamma_lt_one.le
    have hexp1 : 1 ≤ Real.exp ((1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2) :=
      Real.one_le_exp (by positivity)
    have hsqrt2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have hc_ge : 2 ≤ cGrid := by
      dsimp only [cGrid]
      calc (2 : ℝ) = 1 * 2 * 1 := by ring
        _ ≤ Real.sqrt 2 * (n : ℝ) * Real.exp ((1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2) := by
          refine mul_le_mul (mul_le_mul hsqrt2 hn2_real (by positivity) (by positivity))
            hexp1 (by positivity) (by positivity)
    nlinarith [show θ - -θ = 2 * θ by ring]
  have hgrid_each (m : M) : ∃ XDagger : Finset (Fin n → ℝ),
      XDagger.card = (Nat.floor ((θ - -θ) * cGrid)) ^ n ∧
      ∀ (D : Set (Fin n → ℝ)), MeasurableSet D →
      ∀ (xStar : Fin n → ℝ), (∀ i, xStar i ∈ Set.Icc (-θ) θ) →
      ∃ xDag ∈ XDagger,
        |(heteroGaussian fun i ↦ residualAdvVar ρDec ρDelta ρAdv (f m i)).real
            {g | g + xStar ∈ D} -
          (heteroGaussian fun i ↦ residualAdvVar ρDec ρDelta ρAdv (f m i)).real
            {g | g + xDag ∈ D}| ≤
          cGrid⁻¹ * Real.sqrt (∑ i : Fin n, 1 / (2 * residualAdvVar ρDec ρDelta ρAdv (f m i))) :=
    gaussian_grid_approx (by linarith : -θ < θ) hcGrid_pos h2θc
      fun i ↦ by rw [residualAdvVar_def]; positivity
  choose XDagger hXD_card hXD_approx using hgrid_each
  let badAt (m : M) (xDag : Fin n → ℝ) : Finset (Finset M) :=
    ((Finset.univ : Finset M).powersetCard β).filter fun MDagger : Finset M ↦
      T < ∑ c ∈ MDagger.erase m, decProb H ρDec ρDelta ρAdv δ K f t m xDag c
  have hbadAt_prob (m : M) (xDag : Fin n → ℝ) :
      ((badAt m xDag).card : ℝ) / (((Finset.univ : Finset M).powersetCard β).card : ℝ) ≤
        Real.exp (-(n : ℝ) * (rH + Real.log (4 * (n : ℝ) * θ) +
          (1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2 + 1 / 2)) := by
    let p : M → ℝ := fun c ↦ if c = m then 0 else decProb H ρDec ρDelta ρAdv δ K f t m xDag c
    have hp0 : ∀ c ∈ (Finset.univ : Finset M), 0 ≤ p c := fun c _ ↦ by
      dsimp only [p]; split_ifs <;> [exact le_rfl; exact measureReal_nonneg]
    have hsum_erase (MDagger : Finset M) :
        ∑ c ∈ MDagger.erase m, decProb H ρDec ρDelta ρAdv δ K f t m xDag c =
          ∑ c ∈ MDagger, p c := by
      by_cases hm : m ∈ MDagger
      · rw [← Finset.add_sum_erase MDagger p hm]
        have h0 : p m = 0 := by simp [p]
        have hcong : ∑ c ∈ MDagger.erase m, p c =
            ∑ c ∈ MDagger.erase m, decProb H ρDec ρDelta ρAdv δ K f t m xDag c :=
          Finset.sum_congr rfl fun c hc ↦ by simp [p, (Finset.mem_erase.mp hc).1]
        rw [h0, zero_add, hcong]
      · rw [Finset.erase_eq_of_notMem hm]
        exact (Finset.sum_congr rfl fun c hc ↦ by
          have hcm : c ≠ m := fun h ↦ hm (h ▸ hc)
          simp [p, hcm]).symm
    have hsum_all_le : ∑ c : M, p c ≤ 1 := by
      calc ∑ c : M, p c
          ≤ ∑ c : M, decProb H ρDec ρDelta ρAdv δ K f t m xDag c :=
            Finset.sum_le_sum fun c _ ↦ by
              dsimp only [p]; split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
        _ ≤ 1 := sum_decProb_le_one H ρDec ρDelta ρAdv δ K f t m xDag Finset.univ
    by_cases htrivial : 1 ≤ T ∨ ∑ c : M, p c = 0
    · have hemp : badAt m xDag = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro MDagger _; rw [hsum_erase]; push Not
        rcases htrivial with hT1 | hsum0
        · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ MDagger)
            fun c _ _ ↦ hp0 c (Finset.mem_univ c)).trans (hsum_all_le.trans hT1)
        · have hle0 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ MDagger)
            fun c _ _ ↦ hp0 c (Finset.mem_univ c)
          linarith
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; exact (Real.exp_pos _).le
    · push Not at htrivial
      rcases htrivial with ⟨hT1, hsum_ne0⟩
      have hsum_pos : 0 < ∑ c : M, p c :=
        lt_of_le_of_ne (Finset.sum_nonneg fun c _ ↦ hp0 c (Finset.mem_univ c))
          (Ne.symm hsum_ne0)
      have hη₀1 : η₀ < 1 := by
        have hT_eq : T = (n : ℝ) * η₀ := by dsimp only [T, η₀]; ring
        nlinarith
      have hpη : ∀ c ∈ (Finset.univ : Finset M), p c ≤ η₀ := fun c _ ↦ by
        dsimp only [p]; split_ifs with hcm
        · exact hη₀_pos.le
        · exact decProb_le_addNoise H hρDec hρDelta hρAdv hδ0 hf t (Ne.symm hcm) xDag
      have hM_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr (by omega)
      let μp : ℝ := (∑ c : M, p c) / (Fintype.card M : ℝ)
      have hμp_pos : 0 < μp := div_pos hsum_pos hM_pos
      have hμp_le : μp ≤ Real.exp (-(n : ℝ) * rH) := by
        dsimp only [μp]
        have h1 : (∑ c : M, p c) / (Fintype.card M : ℝ) ≤ 1 / (Fintype.card M : ℝ) :=
          div_le_div_of_nonneg_right hsum_all_le hM_pos.le
        have hM_eq : (Fintype.card M : ℝ) = Real.exp ((n : ℝ) * rH) := by
          dsimp only [rH]; rw [codeRate_def, mul_div_cancel₀ _ hn_pos.ne', Real.exp_log hM_pos]
        calc (∑ c : M, p c) / (Fintype.card M : ℝ)
            ≤ 1 / (Fintype.card M : ℝ) := h1
          _ = Real.exp (-(n : ℝ) * rH) := by rw [hM_eq, one_div, ← Real.exp_neg, neg_mul]
      let ch : ℝ := T / ((β : ℝ) * μp)
      have hβ_pos : (0 : ℝ) < (β : ℝ) := Nat.cast_pos.mpr hβ1
      have hcμ_eq : ch * (β : ℝ) * μp = T := by
        dsimp only [ch]; field_simp [hβ_pos.ne', hμp_pos.ne']
      have hcμ_η : ch * μp / η₀ = (n : ℝ) / (β : ℝ) := by
        dsimp only [ch, T, η₀]; field_simp [hβ_pos.ne', hμp_pos.ne', hη₀_pos.ne']
      have hnβ_le : (n : ℝ) / (β : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hβ_pos (by norm_num)]
        have h2n_real : 2 * (n : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ_ge2n
        linarith
      have hcμ_lt : ch * μp < η₀ := by
        rw [← div_lt_one hη₀_pos, hcμ_η]; exact hnβ_le.trans_lt (by norm_num)
      have hr_diff : (n : ℝ) * rH - (n : ℝ) * rDagger =
          rH + (1 - γ) / 4 * (ℓ : ℝ) * lam ^ 2 + 2 + Real.log (2 * θ) := by
        rw [hrD_def, decimatedTargetRate_def]
        field_simp [hn_pos.ne']; ring
      have hch_lb : 4 * (n : ℝ) * θ * Real.exp (rH + (1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2 + 2) ≤ ch := by
        have hprod_le : (β : ℝ) * μp ≤ Real.exp ((n : ℝ) * rDagger - (n : ℝ) * rH) := by
          rw [sub_eq_add_neg, Real.exp_add, ← neg_mul (n : ℝ) rH]
          exact mul_le_mul hβ_le_exp hμp_le hμp_pos.le (Real.exp_pos _).le
        have h1 : T / Real.exp ((n : ℝ) * rDagger - (n : ℝ) * rH) ≤ T / ((β : ℝ) * μp) :=
          div_le_div_of_nonneg_left hT_pos.le (mul_pos hβ_pos hμp_pos) hprod_le
        have hsub_eq : -(1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2 - ((n : ℝ) * rDagger - (n : ℝ) * rH) =
            (rH + (1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2 + 2) + Real.log (2 * θ) := by
          linarith [hr_diff]
        have hrhs_eq :
            T / Real.exp ((n : ℝ) * rDagger - (n : ℝ) * rH) =
              2 * (n : ℝ) *
                Real.exp ((rH + (1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2 + 2) + Real.log (2 * θ)) := by
          dsimp only [T]
          rw [mul_div_assoc, ← Real.exp_sub, hsub_eq]
        rw [hrhs_eq, Real.exp_add, Real.exp_log (by linarith)] at h1
        exact h1.trans' (le_of_eq (by ring))
      have hch_gt1 : 1 < ch := by
        have hexp_ge1 : 1 ≤ Real.exp (rH + (1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2 + 2) :=
          Real.one_le_exp (by
            have := hf.pos_rate
            have := sub_nonneg.mpr hf.gamma_lt_one.le
            positivity)
        have h4nθ : 8 ≤ 4 * (n : ℝ) * θ := by nlinarith
        have hmul_ge : 8 ≤ 4 * (n : ℝ) * θ *
            Real.exp (rH + (1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2 + 2) :=
          calc (8 : ℝ) = 8 * 1 := by ring
            _ ≤ 4 * (n : ℝ) * θ * Real.exp (rH + (1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2 + 2) :=
              mul_le_mul h4nθ hexp_ge1 zero_le_one (by positivity)
        linarith
      have hhoeff := (hoeffding_without_replacement_bounded (Finset.univ : Finset M)
        (by simpa using hβ_lt) p hp0 hη₀_pos hη₀1 hpη hch_gt1
        (by simpa [Finset.card_univ] using hμp_pos)
        (by simpa [Finset.card_univ, μp] using hcμ_lt)).2
      have hsub_bad : badAt m xDag ⊆ ((Finset.univ : Finset M).powersetCard β).filter
          fun MDagger ↦ ch * (β : ℝ) * μp ≤ ∑ c ∈ MDagger, p c := by
        intro MDagger hMD
        rw [Finset.mem_filter] at hMD ⊢
        refine ⟨hMD.1, ?_⟩
        rw [hcμ_eq, ← hsum_erase]; exact hMD.2.le
      have hcard_mono :
          ((badAt m xDag).card : ℝ) / (((Finset.univ : Finset M).powersetCard β).card : ℝ) ≤
            Real.exp (-(ch * (β : ℝ) * μp / η₀) *
              (Real.log ch - 1 / 2 - 1 / (2 * (1 - ch * μp / η₀)))) := by
        have hμp_eq : (∑ a : M, p a) / ((Finset.univ : Finset M).card : ℝ) = μp := by
          rw [Finset.card_univ]
        rw [hμp_eq] at hhoeff
        exact (div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card hsub_bad)) htot_pos.le).trans hhoeff
      refine hcard_mono.trans (Real.exp_le_exp.mpr ?_)
      have hpref : ch * (β : ℝ) * μp / η₀ = (n : ℝ) := by
        rw [hcμ_eq]; dsimp only [T, η₀]; field_simp [hη₀_pos.ne']
      rw [hpref, hcμ_η]
      have hden_ge : (1 / 2 : ℝ) ≤ 1 - (n : ℝ) / (β : ℝ) := by linarith
      have hfrac_le : 1 / (2 * (1 - (n : ℝ) / (β : ℝ))) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have hlog_ge : Real.log (4 * (n : ℝ) * θ) +
          (rH + (1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2 + 2) ≤ Real.log ch := by
        have hpos_lhs : 0 < 4 * (n : ℝ) * θ *
            Real.exp (rH + (1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2 + 2) := by
          positivity
        have hl := Real.log_le_log hpos_lhs hch_lb
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hl
        exact hl
      have hbrack : rH + Real.log (4 * (n : ℝ) * θ) +
          (1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2 + 1 / 2 ≤
          Real.log ch - 1 / 2 - 1 / (2 * (1 - (n : ℝ) / (β : ℝ))) := by
        linarith only [hlog_ge, hfrac_le]
      have hmul := mul_le_mul_of_nonneg_left hbrack hn_pos.le
      linarith only [hmul]
  let allBad : Finset (Finset M) :=
    Finset.univ.biUnion fun m : M ↦ (XDagger m).biUnion fun xDag ↦ badAt m xDag
  have hallBad_sub : allBad ⊆ Finset.univ.powersetCard β := by
    intro MDagger hMD
    rw [Finset.mem_biUnion] at hMD; rcases hMD with ⟨m, _, hMD⟩
    rw [Finset.mem_biUnion] at hMD; rcases hMD with ⟨xDag, _, hMD⟩
    exact (Finset.mem_filter.mp hMD).1
  have hallBad_prob :
      (allBad.card : ℝ) / (((Finset.univ : Finset M).powersetCard β).card : ℝ) ≤
        Real.exp (-(n : ℝ) / 2) := by
    have hcard_ub : (allBad.card : ℝ) ≤
        ∑ m : M, ∑ xDag ∈ XDagger m, ((badAt m xDag).card : ℝ) := by
      have h1 : allBad.card ≤ ∑ m : M, ((XDagger m).biUnion fun xDag ↦ badAt m xDag).card :=
        Finset.card_biUnion_le
      have h2 : ∀ m : M, ((XDagger m).biUnion fun xDag ↦ badAt m xDag).card ≤
          ∑ xDag ∈ XDagger m, (badAt m xDag).card := fun m ↦ Finset.card_biUnion_le
      have h3 : (allBad.card : ℝ) ≤
          ((∑ m : M, ∑ xDag ∈ XDagger m, (badAt m xDag).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr (h1.trans (Finset.sum_le_sum fun m _ ↦ h2 m))
      simpa only [Nat.cast_sum] using h3
    have hdiv_ub : (allBad.card : ℝ) / (((Finset.univ : Finset M).powersetCard β).card : ℝ) ≤
        ∑ m : M, ∑ _xDag ∈ XDagger m,
          Real.exp (-(n : ℝ) * (rH + Real.log (4 * (n : ℝ) * θ) +
            (1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2 + 1 / 2)) := by
      rw [div_le_iff₀ htot_pos, Finset.sum_mul]
      refine hcard_ub.trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun xDag _ ↦ (div_le_iff₀ htot_pos).mp (hbadAt_prob m xDag)
    have hXD_le (m : M) : (XDagger m).card ≤
        ((2 * Real.sqrt 2 * (n : ℝ) * θ * Real.exp ((1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2)) ^ n : ℝ) := by
      rw [hXD_card m]; push_cast
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n
      refine (Nat.floor_le (by positivity)).trans_eq ?_
      dsimp only [cGrid]; ring
    have hsum_prod :
        ∑ m : M, ∑ _xDag ∈ XDagger m,
            Real.exp (-(n : ℝ) * (rH + Real.log (4 * (n : ℝ) * θ) +
              (1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2 + 1 / 2)) ≤
          (Fintype.card M : ℝ) *
            (2 * Real.sqrt 2 * (n : ℝ) * θ * Real.exp ((1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2)) ^ n *
            Real.exp (-(n : ℝ) * (rH + Real.log (4 * (n : ℝ) * θ) +
              (1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2 + 1 / 2)) := by
      simp_rw [Finset.sum_const, nsmul_eq_mul]
      calc ∑ m : M, ((XDagger m).card : ℝ) * Real.exp _
          ≤ ∑ _m : M, (2 * Real.sqrt 2 * (n : ℝ) * θ *
              Real.exp ((1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2)) ^ n * Real.exp _ :=
            Finset.sum_le_sum fun m _ ↦
              mul_le_mul_of_nonneg_right (hXD_le m) (Real.exp_nonneg _)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    have hM_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_exp : (Fintype.card M : ℝ) = Real.exp ((n : ℝ) * rH) := by
      dsimp only [rH]; rw [codeRate_def, mul_div_cancel₀ _ hn_pos.ne', Real.exp_log hM_pos]
    have hpow_le : (2 * Real.sqrt 2 * (n : ℝ) * θ *
        Real.exp ((1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2)) ^ n ≤
        Real.exp ((n : ℝ) * (Real.log (4 * (n : ℝ) * θ) +
          (1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2)) := by
      have h2s2 : 2 * Real.sqrt 2 ≤ 4 := by
        have hsq : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        linarith
      have hbase_le : 2 * Real.sqrt 2 * (n : ℝ) * θ *
          Real.exp ((1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2) ≤
          4 * (n : ℝ) * θ * Real.exp ((1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2s2 hn_pos.le) (by linarith)
      have hpow1 := pow_le_pow_left₀ (by positivity) hbase_le n
      have hbase_eq : 4 * (n : ℝ) * θ * Real.exp ((1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2) =
          Real.exp (Real.log (4 * (n : ℝ) * θ) + (1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
      rw [hbase_eq, ← Real.exp_nat_mul] at hpow1; exact hpow1
    have hRHS_eq :
        Real.exp ((n : ℝ) * rH) *
          Real.exp ((n : ℝ) * (Real.log (4 * (n : ℝ) * θ) + (1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2)) *
          Real.exp (-(n : ℝ) * (rH + Real.log (4 * (n : ℝ) * θ) +
            (1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2 + 1 / 2)) =
          Real.exp (-(n : ℝ) / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    refine hdiv_ub.trans (hsum_prod.trans ?_)
    rw [hM_exp]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans_eq hRHS_eq
  refine ⟨allBad, hallBad_sub, hallBad_prob, fun MDagger hMD hnot_bad m μ hμ_in ↦ ?_⟩
  let D : Set (Fin n → ℝ) :=
    ⋃ c ∈ MDagger.erase m, {y : Fin n → ℝ | addNoiseDecoderFull H ρDec ρDelta δ K f t y = Sum.inl c}
  have hD_meas : MeasurableSet D :=
    Finset.measurableSet_biUnion _ fun c _ ↦
      (measurableSet_singleton_inl_full c).preimage
        (measurable_addNoiseDecoderFull H ρDec ρDelta δ K f t)
  obtain ⟨xDag, hxDag_mem, hxDag_err⟩ := hXD_approx m D hD_meas μ fun i ↦ by
    have hi := abs_le.mp (hμ_in i); exact ⟨hi.1, hi.2⟩
  have hnot_at : MDagger ∉ badAt m xDag := fun hmem ↦
    hnot_bad (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨xDag, hxDag_mem, hmem⟩⟩)
  have hxDag_sum : ∑ c ∈ MDagger.erase m, decProb H ρDec ρDelta ρAdv δ K f t m xDag c ≤ T := by
    rw [Finset.mem_filter, not_and, not_lt] at hnot_at; exact hnot_at hMD
  have hsum_prob (x : Fin n → ℝ) :
      (heteroGaussian fun i ↦ residualAdvVar ρDec ρDelta ρAdv (f m i)).real {g | g + x ∈ D} =
        ∑ c ∈ MDagger.erase m, decProb H ρDec ρDelta ρAdv δ K f t m x c := by
    have heq : {g : Fin n → ℝ | g + x ∈ D} = ⋃ c ∈ MDagger.erase m,
        {g : Fin n → ℝ | addNoiseDecoderFull H ρDec ρDelta δ K f t (g + x) = Sum.inl c} := by
      ext g; simp [D]
    have hdisj : ((MDagger.erase m : Finset M) : Set M).PairwiseDisjoint
        (fun c ↦ {g : Fin n → ℝ |
          addNoiseDecoderFull H ρDec ρDelta δ K f t (g + x) = Sum.inl c}) := by
      intro c₁ _ c₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro g h1 h2
      exact hne (Sum.inl.inj (h1.symm.trans h2))
    have hmeas (c : M) : MeasurableSet
        {g : Fin n → ℝ | addNoiseDecoderFull H ρDec ρDelta δ K f t (g + x) = Sum.inl c} :=
      (measurableSet_singleton_inl_full c).preimage
        ((measurable_addNoiseDecoderFull H ρDec ρDelta δ K f t).comp
          (measurable_id.add measurable_const))
    rw [heq, measureReal_biUnion_finset hdisj (fun c _ ↦ hmeas c)]; rfl
  rw [hsum_prob μ, hsum_prob xDag] at hxDag_err
  have herr_bd :
      cGrid⁻¹ * Real.sqrt (∑ i : Fin n, 1 / (2 * residualAdvVar ρDec ρDelta ρAdv (f m i))) ≤
        1 / (2 * Real.sqrt ((n : ℝ) * ρDec)) *
          Real.exp (-(1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2) := by
    have hterm_le (i : Fin n) :
        1 / (2 * residualAdvVar ρDec ρDelta ρAdv (f m i)) ≤ 1 / (2 * ρDec) := by
      refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      rw [residualAdvVar_def]; exact le_add_of_nonneg_left (by positivity)
    have hsum_le : ∑ i : Fin n, 1 / (2 * residualAdvVar ρDec ρDelta ρAdv (f m i)) ≤
        (n : ℝ) / (2 * ρDec) := by
      refine (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    have hsqrt_le := Real.sqrt_le_sqrt hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le (inv_nonneg.mpr hcGrid_pos.le)
    refine hmul.trans_eq ?_
    have hn_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have h2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hexp_inv : (Real.exp ((1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2))⁻¹ =
        Real.exp (-(1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2) := by
      rw [← Real.exp_neg]; exact congrArg Real.exp (by ring)
    rw [Real.sqrt_div hn_pos.le, Real.sqrt_mul zero_le_two, Real.sqrt_mul hn_pos.le]
    dsimp only [cGrid]
    rw [mul_inv, mul_inv, hexp_inv]
    have hden_ne : (Real.sqrt 2 * Real.sqrt (n : ℝ) * Real.sqrt ρDec) ≠ 0 := by positivity
    calc (Real.sqrt 2)⁻¹ * (n : ℝ)⁻¹ * Real.exp (-(1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2) *
          (Real.sqrt (n : ℝ) / (Real.sqrt 2 * Real.sqrt ρDec))
        = (Real.sqrt (n : ℝ) / (Real.sqrt 2 * Real.sqrt 2 *
            (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt ρDec)) *
            Real.exp (-(1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2) := by
          rw [hn_sq]; field_simp [(Real.sqrt_pos.mpr hn_pos).ne',
            (Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr hρDec).ne']
      _ = 1 / (2 * (Real.sqrt (n : ℝ) * Real.sqrt ρDec)) *
            Real.exp (-(1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2) := by
          rw [h2_sq]; field_simp [(Real.sqrt_pos.mpr hn_pos).ne',
            (Real.sqrt_pos.mpr hρDec).ne']
  have hdiff := (le_abs_self _).trans hxDag_err
  have hcomb : ∑ c ∈ MDagger.erase m, decProb H ρDec ρDelta ρAdv δ K f t m μ c ≤
      T + 1 / (2 * Real.sqrt ((n : ℝ) * ρDec)) * Real.exp (-(1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2) := by
    linarith
  exact hcomb.trans_eq (by dsimp only [T]; ring)

/-! ### 4. Main Non-Asymptotic Decimation Theorem (`thm:2ndcode`) & Existence -/

private lemma rDagger_bounds {M : Type*} [MeasurableSpace M] [Fintype M] {n : ℕ}
    (hn : 2 ≤ n) (H : DeterministicCode M n) {ρDec ρDelta ρAdv δ γ : ℝ}
    {K : Finset ℝ} {f : M → Fin n → ℝ}
    (hf : IsOverlayCode (codeRate H.toStochasticCode) K γ f)
    {θ rDagger : ℝ} {β : ℕ}
    (hr_hyp :
      (1 - γ) * (overlayBlockSize K n : ℝ) / (4 * ((n - 1 : ℕ) : ℝ)) *
          (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) ^ 2 +
        (2 + Real.log (4 * (n : ℝ) * θ)) / ((n - 1 : ℕ) : ℝ) ≤
      codeRate H.toStochasticCode)
    (hθ_def : θ = decimationGridBoundRepaired (codePower H.toStochasticCode)
      (codeRate H.toStochasticCode) ρDec ρDelta δ K
      (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) n)
    (hrD_def : rDagger = decimatedTargetRate (codeRate H.toStochasticCode) γ
      (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) θ K n)
    (hβ_def : β = decimatedSize rDagger n) :
    let rH := codeRate H.toStochasticCode
    let ℓ := overlayBlockSize K n
    let lam := targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ
    2 * (n : ℝ) ≤ Real.exp ((n : ℝ) * rDagger) ∧
    (n : ℝ) * rDagger ≤ (n : ℝ) * rH - 2 - Real.log 2 ∧
    β < Fintype.card M ∧
    (3 / 4 : ℝ) * Real.exp ((n : ℝ) * rDagger) ≤ (β : ℝ) ∧
    rH - (1 - γ) * (ℓ : ℝ) / (4 * (n : ℝ)) * lam ^ 2 -
      (rH + 2 + Real.log (4 * (n : ℝ) * θ)) / (n : ℝ) ≤
      Real.log (β : ℝ) / (n : ℝ) := by
  intro rH ℓ lam
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hnm1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hθ1 : 1 ≤ θ := by
    rw [hθ_def, decimationGridBoundRepaired_def, decimationGridBound_def]
    exact le_max_left _ _
  have hnr_eq : (n : ℝ) * rDagger =
      ((n : ℝ) - 1) * rH - (1 - γ) * (ℓ : ℝ) / 4 * lam ^ 2 - (2 + Real.log (2 * θ)) := by
    rw [hrD_def, decimatedTargetRate_def]; field_simp [hn_pos.ne']; ring
  have hr_mul : (1 - γ) * (ℓ : ℝ) / 4 * lam ^ 2 + (2 + Real.log (4 * (n : ℝ) * θ)) ≤
      ((n : ℝ) - 1) * rH := by
    have h1 := mul_le_mul_of_nonneg_right hr_hyp hnm1_pos.le
    rw [add_mul, hnm1_cast] at h1
    have hrew1 : (1 - γ) * (ℓ : ℝ) / (4 * ((n : ℝ) - 1)) * lam ^ 2 * ((n : ℝ) - 1) =
        (1 - γ) * (ℓ : ℝ) / 4 * lam ^ 2 := by
      field_simp [(by linarith : (n : ℝ) - 1 ≠ 0)]
    have hrew2 : (2 + Real.log (4 * (n : ℝ) * θ)) / ((n : ℝ) - 1) * ((n : ℝ) - 1) =
        2 + Real.log (4 * (n : ℝ) * θ) := by
      field_simp [(by linarith : (n : ℝ) - 1 ≠ 0)]
    have h1' : (1 - γ) * (ℓ : ℝ) / (4 * ((n : ℝ) - 1)) * lam ^ 2 * ((n : ℝ) - 1) +
        (2 + Real.log (4 * (n : ℝ) * θ)) / ((n : ℝ) - 1) * ((n : ℝ) - 1) ≤ rH * ((n : ℝ) - 1) := by
      simpa [hnm1_cast] using h1
    rw [hrew1, hrew2] at h1'; linarith [mul_comm rH ((n : ℝ) - 1)]
  have hnr_ge_log : Real.log (2 * (n : ℝ)) ≤ (n : ℝ) * rDagger := by
    have hlog_eq : Real.log (4 * (n : ℝ) * θ) = Real.log (2 * (n : ℝ)) + Real.log (2 * θ) := by
      rw [← Real.log_mul (by positivity) (by linarith)]; congr 1; ring
    linarith
  have h2n_le_exp : 2 * (n : ℝ) ≤ Real.exp ((n : ℝ) * rDagger) :=
    (Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.mpr hnr_ge_log)
  have hlog2_le : Real.log 2 ≤ Real.log (2 * θ) := Real.log_le_log zero_lt_two (by linarith)
  have hnr_ub : (n : ℝ) * rDagger ≤ (n : ℝ) * rH - 2 - Real.log 2 := by
    have hrH_pos : 0 ≤ rH := hf.pos_rate.le
    have hterm_nn : 0 ≤ (1 - γ) * (ℓ : ℝ) / 4 * lam ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hf.gamma_lt_one.le) (Nat.cast_nonneg _))
        (by norm_num)) (sq_nonneg _)
    linarith
  have hM_pos : (0 : ℝ) < (Fintype.card M : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : Fintype.card M = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
    have hr0 : rH = 0 := by dsimp only [rH]; rw [codeRate_def, h0]; simp
    exact absurd hr0 hf.pos_rate.ne'
  have hβ_lt_M : β < Fintype.card M := by
    have hlt_exp : Real.exp ((n : ℝ) * rDagger) < Real.exp ((n : ℝ) * rH) :=
      Real.exp_lt_exp.mpr (by linarith [Real.log_pos one_lt_two])
    have hM_eq : (Fintype.card M : ℝ) = Real.exp ((n : ℝ) * rH) := by
      dsimp only [rH]; rw [codeRate_def, mul_div_cancel₀ _ hn_pos.ne', Real.exp_log hM_pos]
    have hβ_lt_real : (β : ℝ) < (Fintype.card M : ℝ) := by
      rw [hβ_def, decimatedSize_def]
      exact (Nat.floor_le (Real.exp_pos _).le).trans_lt (hM_eq ▸ hlt_exp)
    exact_mod_cast hβ_lt_real
  have hβ_gt : (3 / 4 : ℝ) * Real.exp ((n : ℝ) * rDagger) ≤ (β : ℝ) := by
    have hlt_add : Real.exp ((n : ℝ) * rDagger) < (β : ℝ) + 1 := by
      rw [hβ_def, decimatedSize_def]; exact Nat.lt_floor_add_one _
    have h4_le : (4 : ℝ) ≤ Real.exp ((n : ℝ) * rDagger) := by linarith
    linarith
  have hrate_lb :
      rH - (1 - γ) * (ℓ : ℝ) / (4 * (n : ℝ)) * lam ^ 2 -
          (rH + 2 + Real.log (4 * (n : ℝ) * θ)) / (n : ℝ) ≤
        Real.log (β : ℝ) / (n : ℝ) := by
    have hβ_ge_div : Real.exp ((n : ℝ) * rDagger) / (2 * (n : ℝ)) ≤ (β : ℝ) := by
      have h1 : (1 : ℝ) / (2 * (n : ℝ)) ≤ 3 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      calc Real.exp ((n : ℝ) * rDagger) / (2 * (n : ℝ))
          = (1 / (2 * (n : ℝ))) * Real.exp ((n : ℝ) * rDagger) := by ring
        _ ≤ (3 / 4 : ℝ) * Real.exp ((n : ℝ) * rDagger) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ ≤ (β : ℝ) := hβ_gt
    have hlog_β := Real.log_le_log (by positivity) hβ_ge_div
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog_β
    have hrate_eq : (n : ℝ) * rDagger - Real.log (2 * (n : ℝ)) =
        (n : ℝ) * (rH - (1 - γ) * (ℓ : ℝ) / (4 * (n : ℝ)) * lam ^ 2 -
          (rH + 2 + Real.log (4 * (n : ℝ) * θ)) / (n : ℝ)) := by
      have hlog4 : Real.log (4 * (n : ℝ) * θ) = Real.log (2 * (n : ℝ)) + Real.log (2 * θ) := by
        rw [← Real.log_mul (by positivity) (by linarith)]; congr 1; ring
      rw [hnr_eq, hlog4]; field_simp [hn_pos.ne']; ring
    rw [hrate_eq] at hlog_β
    exact (div_le_div_of_nonneg_right hlog_β hn_pos.le).trans_eq'
      (by field_simp [hn_pos.ne'])
  exact ⟨h2n_le_exp, hnr_ub, hβ_lt_M, hβ_gt, hrate_lb⟩

/-- Combined rate, power, decoding-error, and untargeted false-authentication guarantees of
`thm:2ndcode` for decimated message subset `MDagger`. -/
def DecimationGoodCode {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype M] [DecidableEq M] {n : ℕ} (H : DeterministicCode M n)
    (ρDec ρDelta ρAdv δ γ : ℝ) (K : Finset ℝ) (f t : M → Fin n → ℝ)
    (MDagger : Finset M) : Prop :=
  codeRate H.toStochasticCode -
      (1 - γ) * (overlayBlockSize K n : ℝ) / (4 * (n : ℝ)) *
        (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) ^ 2 -
      (codeRate H.toStochasticCode + 2 +
        Real.log (4 * (n : ℝ) *
          decimationGridBoundRepaired (codePower H.toStochasticCode)
            (codeRate H.toStochasticCode) ρDec ρDelta δ K
            (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) n)) / (n : ℝ) ≤
    codeRate (decimateCodeFull H ρDec ρDelta δ K f t MDagger) ∧
  codePower (decimateCodeFull H ρDec ρDelta δ K f t MDagger) ≤
    addNoisePowerBound (codePower H.toStochasticCode) (codeRate H.toStochasticCode)
      ρDelta K n ∧
  codeErrorProb (decimateCodeFull H ρDec ρDelta δ K f t MDagger) ρDec ≤
    codeErrorProb H.toStochasticCode (ρDec + ρDelta) +
      Real.sqrt (2 * (n : ℝ) * Real.exp (-(n : ℝ) *
        decimatedTargetRate (codeRate H.toStochasticCode) γ
          (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ)
          (decimationGridBoundRepaired (codePower H.toStochasticCode)
            (codeRate H.toStochasticCode) ρDec ρDelta δ K
            (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) n) K n)) +
      ((overlayExtendedLevels K).card : ℝ) *
        Real.exp (-(1 / 8 : ℝ) * (overlayBlockSize K n : ℝ) * δ ^ 2) ∧
  falseAuthProb (decimateCodeFull H ρDec ρDelta δ K f t MDagger) ρDec ρAdv ≤
    (2 * (n : ℝ) + 1 / (2 * Real.sqrt ((n : ℝ) * ρDec))) *
      Real.exp (-(1 - γ) / 8 * (overlayBlockSize K n : ℝ) *
        (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) ^ 2)

theorem DecimationGoodCode_def {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype M] [DecidableEq M] {n : ℕ} (H : DeterministicCode M n)
    (ρDec ρDelta ρAdv δ γ : ℝ) (K : Finset ℝ) (f t : M → Fin n → ℝ)
    (MDagger : Finset M) :
    DecimationGoodCode H ρDec ρDelta ρAdv δ γ K f t MDagger =
      (codeRate H.toStochasticCode -
          (1 - γ) * (overlayBlockSize K n : ℝ) / (4 * (n : ℝ)) *
            (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) ^ 2 -
          (codeRate H.toStochasticCode + 2 +
            Real.log (4 * (n : ℝ) *
              decimationGridBoundRepaired (codePower H.toStochasticCode)
                (codeRate H.toStochasticCode) ρDec ρDelta δ K
                (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) n)) / (n : ℝ) ≤
        codeRate (decimateCodeFull H ρDec ρDelta δ K f t MDagger) ∧
      codePower (decimateCodeFull H ρDec ρDelta δ K f t MDagger) ≤
        addNoisePowerBound (codePower H.toStochasticCode) (codeRate H.toStochasticCode)
          ρDelta K n ∧
      codeErrorProb (decimateCodeFull H ρDec ρDelta δ K f t MDagger) ρDec ≤
        codeErrorProb H.toStochasticCode (ρDec + ρDelta) +
          Real.sqrt (2 * (n : ℝ) * Real.exp (-(n : ℝ) *
            decimatedTargetRate (codeRate H.toStochasticCode) γ
              (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ)
              (decimationGridBoundRepaired (codePower H.toStochasticCode)
                (codeRate H.toStochasticCode) ρDec ρDelta δ K
                (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) n) K n)) +
          ((overlayExtendedLevels K).card : ℝ) *
            Real.exp (-(1 / 8 : ℝ) * (overlayBlockSize K n : ℝ) * δ ^ 2) ∧
      falseAuthProb (decimateCodeFull H ρDec ρDelta δ K f t MDagger) ρDec ρAdv ≤
        (2 * (n : ℝ) + 1 / (2 * Real.sqrt ((n : ℝ) * ρDec))) *
          Real.exp (-(1 - γ) / 8 * (overlayBlockSize K n : ℝ) *
            (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) ^ 2)) := by
  show DecimationGoodCode H ρDec ρDelta ρAdv δ γ K f t MDagger = _
  unfold DecimationGoodCode; rfl

/-- Finset of decimated message subsets of size `β` satisfying `DecimationGoodCode`. -/
def decimationGoodSubsets {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype M] [DecidableEq M] {n : ℕ} (H : DeterministicCode M n)
    (ρDec ρDelta ρAdv δ γ : ℝ) (K : Finset ℝ) (f t : M → Fin n → ℝ)
    (β : ℕ) : Finset (Finset M) := by
  classical
  exact ((Finset.univ : Finset M).powersetCard β).filter fun MDagger : Finset M ↦
    DecimationGoodCode H ρDec ρDelta ρAdv δ γ K f t MDagger

@[simp]
theorem mem_decimationGoodSubsets {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype M] [DecidableEq M] {n : ℕ} (H : DeterministicCode M n)
    (ρDec ρDelta ρAdv δ γ : ℝ) (K : Finset ℝ) (f t : M → Fin n → ℝ)
    (β : ℕ) (MDagger : Finset M) :
    MDagger ∈ decimationGoodSubsets H ρDec ρDelta ρAdv δ γ K f t β ↔
      MDagger ∈ (Finset.univ : Finset M).powersetCard β ∧
      DecimationGoodCode H ρDec ρDelta ρAdv δ γ K f t MDagger := by
  classical
  change MDagger ∈ ((Finset.univ : Finset M).powersetCard β).filter
    (fun MDagger : Finset M ↦ DecimationGoodCode H ρDec ρDelta ρAdv δ γ K f t MDagger) ↔ _
  exact Finset.mem_filter

/-- Conditional on any shift realization `t` satisfying the Code Modification 1 full-detector
guarantees, uniform random decimation of `MDagger` of size `decimatedSize r‡ n` succeeds with
probability at least `1 - exp(-n) - exp(-n/2)` (`main.tex:2223-2505`). -/
theorem decimationModification_good_subsets_ge {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype M] [DecidableEq M] {n : ℕ}
    (hn : 2 ≤ n) (H : DeterministicCode M n) {ρDec ρDelta ρAdv δ γ : ℝ}
    {K : Finset ℝ} {f : M → Fin n → ℝ}
    (hρDec : 0 < ρDec) (hρDelta : 0 < ρDelta) (hρAdv : 0 < ρAdv)
    (hδ0 : 0 < δ) (_hδ1 : δ < 1)
    (hf : IsOverlayCode (codeRate H.toStochasticCode) K γ f)
    {θ : ℝ}
    (hθ_def : θ = decimationGridBoundRepaired (codePower H.toStochasticCode)
      (codeRate H.toStochasticCode) ρDec ρDelta δ K
      (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) n)
    (hr_hyp :
      (1 - γ) * (overlayBlockSize K n : ℝ) / (4 * ((n - 1 : ℕ) : ℝ)) *
          (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) ^ 2 +
        (2 + Real.log (4 * (n : ℝ) * θ)) / ((n - 1 : ℕ) : ℝ) ≤
      codeRate H.toStochasticCode)
    {t : M → Fin n → ℝ}
    (ht_pow : codePower (addNoiseCode H ρDec ρDelta δ K f t) ≤
      addNoisePowerBound (codePower H.toStochasticCode)
        (codeRate H.toStochasticCode) ρDelta K n)
    (ht_err : codeErrorProb (addNoiseCodeFull H ρDec ρDelta δ K f t) ρDec ≤
      codeErrorProb H.toStochasticCode (ρDec + ρDelta) +
        Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * codeRate H.toStochasticCode)) +
        ((overlayExtendedLevels K).card : ℝ) *
          Real.exp (-(1 / 8 : ℝ) * (overlayBlockSize K n : ℝ) * δ ^ 2)) :
    let rH := codeRate H.toStochasticCode
    let lam := targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ
    let rDagger := decimatedTargetRate rH γ lam θ K n
    let β := decimatedSize rDagger n
    1 - Real.exp (-(n : ℝ)) - Real.exp (-(n : ℝ) / 2) ≤
      ((decimationGoodSubsets H ρDec ρDelta ρAdv δ γ K f t β).card : ℝ) /
      (((Finset.univ : Finset M).powersetCard β).card : ℝ) := by
  classical
  intro rH lam rDagger β
  set ℓ := overlayBlockSize K n
  set ωH := codePower H.toStochasticCode
  obtain ⟨h2n_exp, hnr_ub, hβ_lt, hβ_gt, hrate_lb⟩ :=
    rDagger_bounds hn H hf hr_hyp hθ_def rfl rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hβ_ge2n : 2 * n ≤ β := by
    dsimp only [β]; rw [decimatedSize_def]; exact Nat.le_floor (by exact_mod_cast h2n_exp)
  have hβ1 : 1 ≤ β := by omega
  have hβ_pos : (0 : ℝ) < (β : ℝ) := Nat.cast_pos.mpr hβ1
  have htot_pos : 0 < ((Finset.univ.powersetCard β).card : ℝ) :=
    card_powersetCard_pos (M := M) hβ_lt.le
  obtain ⟨badAuth, hbadAuth_sub, hbadAuth_prob, hbadAuth_ok⟩ :=
    inside_box_bad_subsets_le hn H hρDec hρDelta hρAdv hδ0 hf hθ_def rfl rfl h2n_exp hβ_lt
  let aErr (m : M) : ℝ :=
    ((addNoiseCodeFull H ρDec ρDelta δ K f t).encoder m ∗ iidGaussian n ρDec).real
      {y : Fin n → ℝ | (addNoiseCodeFull H ρDec ρDelta δ K f t).decoder y ≠ Sum.inl m}
  have haErr_mem (m : M) : aErr m ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hM_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr (by omega)
  let μErr : ℝ := (∑ m : M, aErr m) / (Fintype.card M : ℝ)
  have hμErr_eq : μErr = codeErrorProb (addNoiseCodeFull H ρDec ρDelta δ K f t) ρDec := by
    rw [codeErrorProb_def]
  let ΔErr : ℝ := Real.sqrt ((n : ℝ) / (2 * (β : ℝ)))
  have hΔErr_pos : 0 < ΔErr := Real.sqrt_pos.mpr (div_pos hn_pos (mul_pos two_pos hβ_pos))
  let badErr : Finset (Finset M) :=
    ((Finset.univ : Finset M).powersetCard β).filter fun MDagger : Finset M ↦
      (β : ℝ) * (μErr + ΔErr) < ∑ m ∈ MDagger, aErr m
  have hbadErr_prob :
      (badErr.card : ℝ) / (((Finset.univ : Finset M).powersetCard β).card : ℝ) ≤
        Real.exp (-(n : ℝ)) := by
    by_cases hcase : μErr = 0 ∨ 1 ≤ μErr + ΔErr
    · have hemp : badErr = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro MDagger hMD; push Not
        rcases hcase with hμ0 | hge1
        · have hall0 : ∀ m : M, aErr m = 0 := fun m ↦ by
            have hsum0 : ∑ x : M, aErr x = 0 := by
              have := congrArg (· * (Fintype.card M : ℝ)) hμ0
              dsimp only [μErr] at this
              rwa [div_mul_cancel₀ _ hM_pos.ne', zero_mul] at this
            exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ (haErr_mem x).1).mp hsum0 m
              (Finset.mem_univ m)
          rw [Finset.sum_congr rfl fun m _ ↦ hall0 m, Finset.sum_const_zero]
          exact mul_nonneg hβ_pos.le (add_nonneg (hμ0 ▸ le_rfl) hΔErr_pos.le)
        · calc ∑ m ∈ MDagger, aErr m
              ≤ ∑ _m ∈ MDagger, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ (haErr_mem m).2
            _ = (MDagger.card : ℝ) := by simp
            _ = (β : ℝ) * 1 := by rw [(Finset.mem_powersetCard.mp hMD).2, mul_one]
            _ ≤ (β : ℝ) * (μErr + ΔErr) := mul_le_mul_of_nonneg_left hge1 hβ_pos.le
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; exact (Real.exp_pos _).le
    · push Not at hcase; rcases hcase with ⟨hμ_ne0, hlt1⟩
      have hμ_pos : 0 < μErr := lt_of_le_of_ne
        (div_nonneg (Finset.sum_nonneg fun m _ ↦ (haErr_mem m).1) hM_pos.le) (Ne.symm hμ_ne0)
      let cE : ℝ := (μErr + ΔErr) / μErr
      have hcE_gt1 : 1 < cE := by rw [one_lt_div hμ_pos]; linarith
      have hcE_μ : cE * μErr = μErr + ΔErr := div_mul_cancel₀ _ hμ_pos.ne'
      have hcE_lt1 : cE * μErr < 1 := hcE_μ ▸ hlt1
      have hsub_err : badErr ⊆ (Finset.univ.powersetCard β).filter
          fun MDagger ↦ cE * (β : ℝ) * μErr ≤ ∑ m ∈ MDagger, aErr m := by
        intro MDagger hMD; rw [Finset.mem_filter] at hMD ⊢
        refine ⟨hMD.1, ?_⟩
        rw [mul_right_comm, hcE_μ, mul_comm]; exact hMD.2.le
      have hhoeff := (hoeffding_without_replacement (Finset.univ : Finset M)
        (by simpa using hβ_lt) aErr (fun m _ ↦ haErr_mem m) hcE_gt1
        (by simpa [Finset.card_univ] using hμ_pos)
        (by simpa [Finset.card_univ, μErr] using hcE_lt1)).2
      have hexp_eq : -2 * (β : ℝ) * ((cE - 1) * μErr) ^ 2 = -(n : ℝ) := by
        have hdiff : (cE - 1) * μErr = ΔErr := by dsimp only [cE]; field_simp [hμ_pos.ne']; ring
        rw [hdiff]; dsimp only [ΔErr]; rw [Real.sq_sqrt (by positivity)]
        field_simp [hβ_pos.ne']
      have hμ_card : (∑ a : M, aErr a) / ((Finset.univ : Finset M).card : ℝ) = μErr := by
        rw [Finset.card_univ]
      rw [hμ_card, hexp_eq] at hhoeff
      refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_err))
        htot_pos.le).trans ?_
      simpa [Finset.card_univ, μErr] using hhoeff
  let goodSet := (Finset.univ.powersetCard β) \ (badErr ∪ badAuth)
  have hgood_sub : goodSet ⊆ decimationGoodSubsets H ρDec ρDelta ρAdv δ γ K f t β := by
    intro MDagger hMD
    rcases Finset.mem_sdiff.mp hMD with ⟨hMD_pow, hMD_notbad⟩
    rw [Finset.mem_union, not_or] at hMD_notbad
    rcases hMD_notbad with ⟨hnot_err, hnot_auth⟩
    have hMD_card : MDagger.card = β := (Finset.mem_powersetCard.mp hMD_pow).2
    have hMD_ne : MDagger.Nonempty := Finset.card_pos.mp (hMD_card ▸ hβ1)
    rw [mem_decimationGoodSubsets]; refine ⟨hMD_pow, ?_⟩
    rw [DecimationGoodCode_def, ← hθ_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [decimateCodeFull_rate, hMD_card]; exact hrate_lb
    · exact (decimateCodeFull_power_le H ρDec ρDelta δ K f t hMD_ne).trans ht_pow
    · have herr_not_lt : ∑ m ∈ MDagger, aErr m ≤ (β : ℝ) * (μErr + ΔErr) := by
        rw [Finset.mem_filter, not_and, not_lt] at hnot_err; exact hnot_err hMD_pow
      have hJ_err : codeErrorProb (decimateCodeFull H ρDec ρDelta δ K f t MDagger) ρDec ≤
          (∑ m ∈ MDagger, aErr m) / (β : ℝ) := by
        rw [codeErrorProb_def, Fintype.card_coe, hMD_card]
        refine div_le_div_of_nonneg_right ?_ hβ_pos.le
        rw [← Finset.sum_coe_sort MDagger fun m ↦ aErr m]
        refine Finset.sum_le_sum fun ⟨m, hm⟩ _ ↦ ?_
        rw [decimateCodeFull_encoder]
        dsimp only [aErr]
        rw [addNoiseCodeFull_encoder, addNoiseCodeFull_decoder]
        refine measureReal_mono (fun y hy ↦ ?_) (measure_ne_top _ _)
        simp only [mem_ofPred_eq, decimateCodeFull_decoder] at hy ⊢
        intro heq; apply hy; rw [heq]; dsimp only
        split_ifs
        rfl
      have hJ_le_sum : codeErrorProb (decimateCodeFull H ρDec ρDelta δ K f t MDagger) ρDec ≤
          μErr + ΔErr :=
        hJ_err.trans ((div_le_iff₀ hβ_pos).mpr (herr_not_lt.trans_eq (mul_comm _ _)))
      have hsqrt_comb :
          Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rH)) + ΔErr ≤
            Real.sqrt (2 * (n : ℝ) * Real.exp (-(n : ℝ) * rDagger)) := by
        have hexp_2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        have hexp_rH_le : Real.exp (-(n : ℝ) * rH) ≤
            (1 / 6 : ℝ) * Real.exp (-(n : ℝ) * rDagger) := by
          have h1 : Real.exp (-(n : ℝ) * rH) ≤ Real.exp (-(n : ℝ) * rDagger - 2 - Real.log 2) :=
            Real.exp_le_exp.mpr (by linarith)
          rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_neg 2,
            Real.exp_neg (Real.log 2), Real.exp_log zero_lt_two] at h1
          have hinv : (Real.exp 2)⁻¹ ≤ 1 / 3 := by
            rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]; linarith
          nlinarith [Real.exp_pos (-(n : ℝ) * rDagger)]
        have hterm1 : Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rH)) ≤
            (1 / 3 : ℝ) * Real.sqrt ((n : ℝ) * Real.exp (-(n : ℝ) * rDagger)) := by
          calc Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rH))
              ≤ Real.sqrt ((n : ℝ) / 2 * ((1 / 6 : ℝ) * Real.exp (-(n : ℝ) * rDagger))) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hexp_rH_le (by positivity))
            _ ≤ Real.sqrt ((1 / 9 : ℝ) * ((n : ℝ) * Real.exp (-(n : ℝ) * rDagger))) :=
                Real.sqrt_le_sqrt (by nlinarith [Real.exp_pos (-(n : ℝ) * rDagger)])
            _ = (1 / 3 : ℝ) * Real.sqrt ((n : ℝ) * Real.exp (-(n : ℝ) * rDagger)) := by
                rw [Real.sqrt_mul (by norm_num),
                  show Real.sqrt (1 / 9 : ℝ) = 1 / 3 by
                    rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have hterm2 : ΔErr ≤ Real.sqrt ((n : ℝ) * Real.exp (-(n : ℝ) * rDagger)) := by
          dsimp only [ΔErr]
          refine Real.sqrt_le_sqrt ?_
          have hdiv : (n : ℝ) / (2 * (β : ℝ)) ≤
              (n : ℝ) / ((3 / 2 : ℝ) * Real.exp ((n : ℝ) * rDagger)) :=
            div_le_div_of_nonneg_left hn_pos.le (by positivity) (by linarith)
          rw [show (n : ℝ) * Real.exp (-(n : ℝ) * rDagger) =
              (n : ℝ) / Real.exp ((n : ℝ) * rDagger) by
            rw [neg_mul (n : ℝ) rDagger, Real.exp_neg, div_eq_mul_inv]]
          exact hdiv.trans (div_le_div_of_nonneg_left hn_pos.le (Real.exp_pos _)
            (by linarith [Real.exp_pos ((n : ℝ) * rDagger)]))
        have h43 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
        calc Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rH)) + ΔErr
            ≤ (4 / 3 : ℝ) * Real.sqrt ((n : ℝ) * Real.exp (-(n : ℝ) * rDagger)) := by linarith
          _ ≤ Real.sqrt 2 * Real.sqrt ((n : ℝ) * Real.exp (-(n : ℝ) * rDagger)) :=
              mul_le_mul_of_nonneg_right h43 (Real.sqrt_nonneg _)
          _ = Real.sqrt (2 * (n : ℝ) * Real.exp (-(n : ℝ) * rDagger)) := by
              rw [← Real.sqrt_mul zero_le_two, mul_assoc]
      rw [hμErr_eq] at hJ_le_sum; linarith
    · refine decimateCodeFull_falseAuthProb_le_sup H hρDec hρDelta hρAdv K f t MDagger
        (by positivity) fun m μ ↦ ?_
      by_cases hμ_in : ∀ i : Fin n, |μ i| ≤ θ
      · exact hbadAuth_ok MDagger hMD_pow hnot_auth m μ hμ_in
      · have hMD_exp : (MDagger.card : ℝ) ≤ Real.exp ((n : ℝ) * rH) := by
          rw [hMD_card]
          have hM_eq : (Fintype.card M : ℝ) = Real.exp ((n : ℝ) * rH) := by
            dsimp only [rH]; rw [codeRate_def, mul_div_cancel₀ _ hn_pos.ne', Real.exp_log hM_pos]
          exact (Nat.cast_le.mpr hβ_lt.le).trans_eq hM_eq
        exact outside_box_sum_decProb_le (by omega) H hρDec hρDelta hρAdv hδ0 hf ht_pow hMD_exp m
          (hθ_def ▸ hμ_in)
  have hcard_good : (((Finset.univ : Finset M).powersetCard β).card : ℝ) - (badErr.card : ℝ) -
      (badAuth.card : ℝ) ≤ (goodSet.card : ℝ) := by
    have h1 : ((Finset.univ : Finset M).powersetCard β).card ≤
        goodSet.card + (badErr.card + badAuth.card) := by
      have hsub : (Finset.univ : Finset M).powersetCard β ⊆ goodSet ∪ (badErr ∪ badAuth) :=
        fun x hx ↦ by
          by_cases h : x ∈ badErr ∪ badAuth
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hle2 := Finset.card_union_le badErr badAuth
      omega
    have h1_real : (((Finset.univ : Finset M).powersetCard β).card : ℝ) ≤
        (goodSet.card : ℝ) + ((badErr.card : ℝ) + (badAuth.card : ℝ)) := by
      exact_mod_cast h1
    linarith
  have hfrac_good :
      1 - Real.exp (-(n : ℝ)) - Real.exp (-(n : ℝ) / 2) ≤
        (goodSet.card : ℝ) / (((Finset.univ : Finset M).powersetCard β).card : ℝ) := by
    have h1 :
        1 - (badErr.card : ℝ) / (((Finset.univ : Finset M).powersetCard β).card : ℝ) -
          (badAuth.card : ℝ) / (((Finset.univ : Finset M).powersetCard β).card : ℝ) ≤
          (goodSet.card : ℝ) / (((Finset.univ : Finset M).powersetCard β).card : ℝ) := by
      rw [sub_sub, ← add_div, one_sub_div htot_pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) htot_pos.le
    linarith
  exact hfrac_good.trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hgood_sub)) htot_pos.le)

private lemma filter_eq_decimationGoodSubsets {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype M] [DecidableEq M] {n : ℕ}
    {H : DeterministicCode M n} {ρDec ρDelta ρAdv δ γ : ℝ} {K : Finset ℝ}
    {f t : M → Fin n → ℝ} {β : ℕ} {p : Finset M → Prop} [DecidablePred p]
    (hp : ∀ MDagger, p MDagger ↔ DecimationGoodCode H ρDec ρDelta ρAdv δ γ K f t MDagger) :
    ((Finset.univ : Finset M).powersetCard β).filter p =
      decimationGoodSubsets H ρDec ρDelta ρAdv δ γ K f t β := by
  classical
  unfold decimationGoodSubsets
  exact Finset.filter_congr fun MDagger _ ↦ hp MDagger

/-- Non-asymptotic performance guarantees for repaired Code Modification 2 (`thm:2ndcode`,
`main.tex:1275-1311`, `2223-2505`): with probability at least `1 - (2 + √(2/π)) e^{-n}` over the
Code Modification 1 shift `t ~ addNoiseShiftMeasure`, uniform decimation of size
`decimatedSize r‡ n` succeeds with probability at least `1 - e^{-n} - e^{-n/2}`. -/
theorem decimationModification_nonasymptotic {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype M] [DecidableEq M] [Nonempty M] {n : ℕ}
    (hn : 2 ≤ n) (H : DeterministicCode M n) {ρDec ρDelta ρAdv δ γ : ℝ}
    {K : Finset ℝ} {f : M → Fin n → ℝ}
    (hρDec : 0 < ρDec) (hρDelta : 0 < ρDelta) (hρAdv : 0 < ρAdv)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hf : IsOverlayCode (codeRate H.toStochasticCode) K γ f)
    (hr_hyp :
      (1 - γ) * (overlayBlockSize K n : ℝ) / (4 * ((n - 1 : ℕ) : ℝ)) *
          (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) ^ 2 +
        (2 + Real.log (4 * (n : ℝ) *
          decimationGridBoundRepaired (codePower H.toStochasticCode)
            (codeRate H.toStochasticCode) ρDec ρDelta δ K
            (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) n)) / ((n - 1 : ℕ) : ℝ) ≤
      codeRate H.toStochasticCode) :
    let rH := codeRate H.toStochasticCode
    let ωH := codePower H.toStochasticCode
    let ℓ := overlayBlockSize K n
    let lam := targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ
    let θ := decimationGridBoundRepaired ωH rH ρDec ρDelta δ K lam n
    let rDagger := decimatedTargetRate rH γ lam θ K n
    let β := decimatedSize rDagger n
    1 - (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)) ≤
      (addNoiseShiftMeasure M n ρDelta f).real
        {t : M → Fin n → ℝ |
          1 - Real.exp (-(n : ℝ)) - Real.exp (-(n : ℝ) / 2) ≤
            ((((Finset.univ : Finset M).powersetCard β).filter fun MDagger : Finset M ↦
              let J := decimateCodeFull H ρDec ρDelta δ K f t MDagger
              rH - (1 - γ) * (ℓ : ℝ) / (4 * (n : ℝ)) * lam ^ 2 -
                  (rH + 2 + Real.log (4 * (n : ℝ) * θ)) / (n : ℝ) ≤ codeRate J ∧
              codePower J ≤ addNoisePowerBound ωH rH ρDelta K n ∧
              codeErrorProb J ρDec ≤ codeErrorProb H.toStochasticCode (ρDec + ρDelta) +
                Real.sqrt (2 * (n : ℝ) * Real.exp (-(n : ℝ) * rDagger)) +
                ((overlayExtendedLevels K).card : ℝ) *
                  Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * δ ^ 2) ∧
              falseAuthProb J ρDec ρAdv ≤
                (2 * (n : ℝ) + 1 / (2 * Real.sqrt ((n : ℝ) * ρDec))) *
                  Real.exp (-(1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2)).card : ℝ) /
            (((Finset.univ : Finset M).powersetCard β).card : ℝ)} := by
  classical
  intro rH ωH ℓ lam θ rDagger β
  have hshift := addNoiseShiftMeasure_good_set_ge (by omega : 1 ≤ n) H hρDec hρDelta hδ0 hδ1 hf
  refine hshift.trans (measureReal_mono ?_ (measure_ne_top _ _))
  rintro t ⟨_, ht_pow, ht_err⟩
  have hres := decimationModification_good_subsets_ge hn H hρDec hρDelta hρAdv hδ0 hδ1 hf rfl hr_hyp
    ht_pow ht_err
  simp only [mem_ofPred_eq]
  rwa [filter_eq_decimationGoodSubsets fun MDagger ↦
    (DecimationGoodCode_def H ρDec ρDelta ρAdv δ γ K f t MDagger).symm.to_iff]

/-- Deterministic existence of a shift vector `t` and decimated message subset `MDagger` of
size `decimatedSize r‡ n` satisfying all performance guarantees of `thm:2ndcode` for every
`n ≥ 2`. -/
theorem exists_decimateCodeFull {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype M] [DecidableEq M] [Nonempty M] {n : ℕ}
    (hn : 2 ≤ n) (H : DeterministicCode M n) {ρDec ρDelta ρAdv δ γ : ℝ}
    {K : Finset ℝ} {f : M → Fin n → ℝ}
    (hρDec : 0 < ρDec) (hρDelta : 0 < ρDelta) (hρAdv : 0 < ρAdv)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hf : IsOverlayCode (codeRate H.toStochasticCode) K γ f)
    (hr_hyp :
      (1 - γ) * (overlayBlockSize K n : ℝ) / (4 * ((n - 1 : ℕ) : ℝ)) *
          (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) ^ 2 +
        (2 + Real.log (4 * (n : ℝ) *
          decimationGridBoundRepaired (codePower H.toStochasticCode)
            (codeRate H.toStochasticCode) ρDec ρDelta δ K
            (targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ) n)) / ((n - 1 : ℕ) : ℝ) ≤
      codeRate H.toStochasticCode) :
    let rH := codeRate H.toStochasticCode
    let ωH := codePower H.toStochasticCode
    let ℓ := overlayBlockSize K n
    let lam := targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ
    let θ := decimationGridBoundRepaired ωH rH ρDec ρDelta δ K lam n
    let rDagger := decimatedTargetRate rH γ lam θ K n
    let β := decimatedSize rDagger n
    ∃ (t : M → Fin n → ℝ) (MDagger : Finset M),
      MDagger.card = β ∧
      let J := decimateCodeFull H ρDec ρDelta δ K f t MDagger
      rH - (1 - γ) * (ℓ : ℝ) / (4 * (n : ℝ)) * lam ^ 2 -
          (rH + 2 + Real.log (4 * (n : ℝ) * θ)) / (n : ℝ) ≤ codeRate J ∧
      codePower J ≤ addNoisePowerBound ωH rH ρDelta K n ∧
      codeErrorProb J ρDec ≤ codeErrorProb H.toStochasticCode (ρDec + ρDelta) +
        Real.sqrt (2 * (n : ℝ) * Real.exp (-(n : ℝ) * rDagger)) +
        ((overlayExtendedLevels K).card : ℝ) * Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * δ ^ 2) ∧
      falseAuthProb J ρDec ρAdv ≤ (2 * (n : ℝ) + 1 / (2 * Real.sqrt ((n : ℝ) * ρDec))) *
        Real.exp (-(1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2) := by
  intro rH ωH ℓ lam θ rDagger β
  have hexp_1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
    have hval : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ) = 8 / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith
  have hexp_neg1 : Real.exp (-1 : ℝ) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hexp_neg2 : Real.exp (-2 : ℝ) < 1 / 7 := by
    have h2 : (7 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp_n : Real.exp (-(n : ℝ)) < 1 / 7 :=
    (Real.exp_le_exp.mpr (by linarith)).trans_lt hexp_neg2
  have hexp_n2 : Real.exp (-(n : ℝ) / 2) < 1 / 2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans_lt hexp_neg1
  have hsqrt_le : Real.sqrt (2 / Real.pi) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one Real.pi_pos]; exact Real.two_le_pi
  have hshift_pos : 0 < 1 - (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)) := by
    have h1 : (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)) ≤ 3 * (1 / 7) :=
      mul_le_mul (by linarith) hexp_n.le (Real.exp_pos _).le (by norm_num)
    linarith
  have hsub_pos : 0 < 1 - Real.exp (-(n : ℝ)) - Real.exp (-(n : ℝ) / 2) := by linarith
  have hprob : 1 - (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)) ≤
      (addNoiseShiftMeasure M n ρDelta f).real {t : M → Fin n → ℝ |
        1 - Real.exp (-(n : ℝ)) - Real.exp (-(n : ℝ) / 2) ≤
          ((decimationGoodSubsets H ρDec ρDelta ρAdv δ γ K f t β).card : ℝ) /
            (((Finset.univ : Finset M).powersetCard β).card : ℝ)} := by
    refine (decimationModification_nonasymptotic hn H hρDec hρDelta hρAdv hδ0 hδ1 hf
      hr_hyp).trans_eq ?_
    congr 2; ext t
    rw [filter_eq_decimationGoodSubsets fun MDagger ↦
      (DecimationGoodCode_def H ρDec ρDelta ρAdv δ γ K f t MDagger).symm.to_iff]
  have ht_ne : ({t : M → Fin n → ℝ |
      1 - Real.exp (-(n : ℝ)) - Real.exp (-(n : ℝ) / 2) ≤
        ((decimationGoodSubsets H ρDec ρDelta ρAdv δ γ K f t β).card : ℝ) /
          (((Finset.univ : Finset M).powersetCard β).card : ℝ)} :
      Set (M → Fin n → ℝ)).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hprob
    exact lt_irrefl 0 (hshift_pos.trans_le hprob)
  rcases ht_ne with ⟨t, ht_frac⟩
  have hcard_pos :
      (0 : ℝ) < ((decimationGoodSubsets H ρDec ρDelta ρAdv δ γ K f t β).card : ℝ) := by
    have hlt := hsub_pos.trans_le ht_frac
    by_contra hle; push Not at hle
    have hnonpos := div_nonpos_of_nonpos_of_nonneg hle
      (Nat.cast_nonneg (((Finset.univ : Finset M).powersetCard β).card))
    linarith
  obtain ⟨MDagger, hMD⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
  rw [mem_decimationGoodSubsets, Finset.mem_powersetCard, DecimationGoodCode_def] at hMD
  exact ⟨t, MDagger, hMD.1.2, hMD.2⟩

end Papers.arxiv_2111_06386

end
