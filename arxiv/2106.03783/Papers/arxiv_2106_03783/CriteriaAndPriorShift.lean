module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Federici, Ryota Tomioka, Patrick
   Forré, "An Information-theoretic Approach to Distribution Shifts", arXiv:2106.03783 (v2),
   https://arxiv.org/abs/2106.03783. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03783.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Regularization Criteria, Prior-Shift Reweighting, and Sufficient-Statistic Invariance

Formalization of Section 3 and Appendices B.6, B.7, B.8, B.9, and D of Federici, Tomioka, and
Forré, *"An Information-theoretic Approach to Distribution Shifts"* (`arXiv:2106.03783v2`), using
standard Lean axioms.

## Main declarations

* `indepFun_fst_encMeasure`, `indepFun_fst_encMeasure_target_latent_env`,
  `indepFun_fst_encMeasure_latent_target_env`: noise independence lifted to `encMeasure`.
* `prop_suff_rv`, `prop_suff_encMeasure`: sufficiency $I(Y; T \mid Z) \le I(Y; E \mid Z)$.
* `prop_sep_rv`, `prop_sep_rv_of_indepFun`, `prop_sep_encMeasure`,
  `prop_sep_encMeasure_of_indepFun`: separation $I(Y; T \mid Z) \le I(Y; T) + I(E; Z \mid Y)$.
* `appendix_b8_prior_shift_bayes_eq`, `appendix_b8_prior_shift_literal_counterexample`,
  `appendix_b8_prior_shift_matched`, `appendix_b8_prior_shift_general_identity`: Bayes
  reweighting, Case-1 counterexample for general $q$, and sharp repairs.
* `criteria_relation_eq`, `criteria_relation_indep`, `criteria_relation_tradeoff`,
  `sepReg_add_mutualInfoRV_eq_suffReg_add_indepReg`: criteria relations and regularizers.
* `condMutualInfoRV_comp_given_orig_eq_zero`,
  `condMutualInfoRV_target_env_eq_of_sufficient_stat`,
  `mutualInfoRV_eq_of_sufficient_stat_target`, `ibReg_comap`, `indepReg_comap`,
  `suffReg_comap`, `sepReg_comap`: sufficient-statistic invariance.

## Source correspondence

* Section 3.3 & Appendix B.6 (`criteria.tex:33-40`, `appendix.tex:216-235`): `prop_suff_*`.
* Section 3.4 & Appendix B.7 (`criteria.tex:51-59`, `appendix.tex:237-268`): `prop_sep_*`.
* Appendix B.8 (`appendix.tex:270-300`, `app:prior_shift`): `appendix_b8_prior_shift_*`.
* Appendix B.9 (`appendix.tex:301-320`, `app:crit_relations`): `criteria_relation_*`,
  `sepReg_add_*`.
* Appendix D (`appendix.tex:486-515`): `*_sufficient_stat*`, `*_comap`.

## Formalization notes

* Case-1 discrepancy in Appendix B.8 (`sections/neurips/appendix.tex:287-299`, `app:prior_shift`):
  `appendix_b8_prior_shift_literal_counterexample` refutes normalization and KL equality for
  general $q(y \mid z) \ne p(y \mid z, t = 1)$; `appendix_b8_prior_shift_matched` and
  `appendix_b8_prior_shift_general_identity` provide the sharp repairs. See
  `## Formalization Notes` in `README.md`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_03783

/-! ### Encoder independence lifting -/

section EncoderIndependence

variable {Ω α β ε η ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace ε] [MeasurableSpace η] [MeasurableSpace ζ]

private lemma quasiMeasurePreserving_fst_encMeasure (P : Measure Ω) [SFinite P] (X : Ω → α)
    (hX : Measurable X) (qZX : Kernel α ζ) [IsMarkovKernel qZX] :
    QuasiMeasurePreserving (Prod.fst : Ω × ζ → Ω) (encMeasure P X hX qZX) P :=
  ⟨measurable_fst.aemeasurable, by change (encMeasure P X hX qZX).fst ≪ P; rw [fst_encMeasure]⟩

private lemma indepFun_fst_encMeasure_measurable {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} (hX : Measurable X) {Y : Ω → β} {E : Ω → ε} {N : Ω → η}
    (hY : Measurable Y) (hE : Measurable E) (hN : Measurable N)
    (qZX : Kernel α ζ) [IsMarkovKernel qZX] (hind : N ⟂ᵢ[P] fun ω ↦ (X ω, (Y ω, E ω))) :
    (N ∘ Prod.fst) ⟂ᵢ[encMeasure P X hX qZX]
      fun p ↦ (X p.1, (Y p.1, (E p.1, p.2))) := by
  let Pe : Measure (Ω × ζ) := encMeasure P X hX qZX
  let U : Ω → α × β × ε := fun ω ↦ (X ω, (Y ω, E ω))
  have hU : Measurable U := hX.prodMk (hY.prodMk hE)
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht ↦ ?_
  let A : Set (Ω × ζ) := (N ∘ Prod.fst) ⁻¹' s
  let B : Set (Ω × ζ) := (fun p ↦ (X p.1, (Y p.1, (E p.1, p.2)))) ⁻¹' t
  have hA : MeasurableSet A := hs.preimage (hN.comp measurable_fst)
  have hB : MeasurableSet B := ht.preimage (by fun_prop)
  have hPeA : Pe A = P (N ⁻¹' s) := by
    change Pe (Prod.fst ⁻¹' (N ⁻¹' s)) = P (N ⁻¹' s)
    rw [← Measure.fst_apply (hs.preimage hN), fst_encMeasure]
  let S : Set ((α × β × ε) × ζ) := {q | (q.1.1, (q.1.2.1, (q.1.2.2, q.2))) ∈ t}
  let φ : α × β × ε → ℝ≥0∞ := fun u ↦ qZX u.1 {z | (u.1, (u.2.1, (u.2.2, z))) ∈ t}
  have hφ : Measurable φ :=
    (Kernel.comap qZX Prod.fst measurable_fst).measurable_kernel_prodMk_left
      (ht.preimage (by fun_prop) : MeasurableSet S)
  have hPeB : Pe B = ∫⁻ ω, φ (U ω) ∂P := by
    change encMeasure P X hX qZX B = _; rw [encMeasure_def, Measure.compProd_apply hB]; rfl
  have hPeAB : Pe (A ∩ B) = ∫⁻ ω, s.indicator 1 (N ω) * φ (U ω) ∂P := by
    change encMeasure P X hX qZX (A ∩ B) = _
    rw [encMeasure_def, Measure.compProd_apply (hA.inter hB)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : N ω ∈ s
    · rw [show Prod.mk ω ⁻¹' (A ∩ B) = {z | (X ω, (Y ω, (E ω, z))) ∈ t} by ext z; simp [A, B, hω]]
      dsimp only [φ, U]; simp [hω]
    · rw [show Prod.mk ω ⁻¹' (A ∩ B) = ∅ by ext z; simp [A, hω]]; simp [hω]
  let ψ : η × (α × β × ε) → ℝ≥0∞ := fun p ↦ s.indicator 1 p.1 * φ p.2
  have hψ : Measurable ψ :=
    ((measurable_one.indicator hs).comp measurable_fst).mul (hφ.comp measurable_snd)
  have hprod : P.map (fun ω ↦ (N ω, U ω)) = (P.map N).prod (P.map U) :=
    (indepFun_iff_map_prod_eq_prod_map_map hN.aemeasurable hU.aemeasurable).mp hind
  have hinner (n : η) :
      ∫⁻ u, s.indicator 1 n * φ u ∂(P.map U) = s.indicator 1 n * ∫⁻ u, φ u ∂(P.map U) :=
    lintegral_const_mul _ hφ
  rw [hPeAB, hPeA, hPeB]
  change ∫⁻ ω, ψ (N ω, U ω) ∂P = P (N ⁻¹' s) * ∫⁻ ω, φ (U ω) ∂P
  rw [← lintegral_map hψ (hN.prodMk hU), hprod, lintegral_prod _ hψ.aemeasurable]
  simp_rw [ψ, hinner]
  rw [lintegral_mul_const _ (measurable_one.indicator hs), lintegral_indicator_one hs,
    Measure.map_apply hN hs, lintegral_map hφ hU]

/-- Lifting independence of exogenous noise `N` from the base probability measure `P` to the
encoder-extended joint measure `encMeasure P X hX qZX`. -/
theorem indepFun_fst_encMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} (hX : Measurable X) {Y : Ω → β} {E : Ω → ε} {N : Ω → η}
    (hY : AEMeasurable Y P) (hE : AEMeasurable E P) (hN : AEMeasurable N P)
    (qZX : Kernel α ζ) [IsMarkovKernel qZX] (hind : N ⟂ᵢ[P] fun ω ↦ (X ω, (Y ω, E ω))) :
    (N ∘ Prod.fst) ⟂ᵢ[encMeasure P X hX qZX] fun p ↦ (X p.1, (Y p.1, (E p.1, p.2))) := by
  let Pe : Measure (Ω × ζ) := encMeasure P X hX qZX
  have hqmp := quasiMeasurePreserving_fst_encMeasure P X hX qZX
  have hU_ae : (fun ω ↦ (X ω, (Y ω, E ω))) =ᵐ[P] fun ω ↦ (X ω, (hY.mk Y ω, hE.mk E ω)) := by
    filter_upwards [hY.ae_eq_mk, hE.ae_eq_mk] with ω hy he; simp [hy, he]
  have hmain := indepFun_fst_encMeasure_measurable hX hY.measurable_mk hE.measurable_mk
    hN.measurable_mk qZX (hind.congr hN.ae_eq_mk hU_ae)
  have hU_fst : (fun p : Ω × ζ ↦ (X p.1, (hY.mk Y p.1, (hE.mk E p.1, p.2)))) =ᵐ[Pe]
      fun p ↦ (X p.1, (Y p.1, (E p.1, p.2))) := by
    filter_upwards [hqmp.ae_eq_comp hY.ae_eq_mk.symm, hqmp.ae_eq_comp hE.ae_eq_mk.symm] with
      p hy he; exact Prod.ext rfl (Prod.ext hy (Prod.ext he rfl))
  exact hmain.congr (hqmp.ae_eq_comp hN.ae_eq_mk.symm) hU_fst

/-- Marginal projection of `indepFun_fst_encMeasure` onto `(Y, (Z, E))`. -/
theorem indepFun_fst_encMeasure_target_latent_env {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} (hX : Measurable X) {Y : Ω → β} {E : Ω → ε} {N : Ω → η}
    (hY : AEMeasurable Y P) (hE : AEMeasurable E P) (hN : AEMeasurable N P)
    (qZX : Kernel α ζ) [IsMarkovKernel qZX] (hind : N ⟂ᵢ[P] fun ω ↦ (X ω, (Y ω, E ω))) :
    (N ∘ Prod.fst) ⟂ᵢ[encMeasure P X hX qZX] fun p ↦ (Y p.1, (p.2, E p.1)) :=
  (indepFun_fst_encMeasure hX hY hE hN qZX hind).comp measurable_id
    (show Measurable fun q : α × β × ε × ζ ↦ (q.2.1, (q.2.2.2, q.2.2.1)) by fun_prop)

/-- Marginal projection of `indepFun_fst_encMeasure` onto `(Z, (Y, E))`. -/
theorem indepFun_fst_encMeasure_latent_target_env {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} (hX : Measurable X) {Y : Ω → β} {E : Ω → ε} {N : Ω → η}
    (hY : AEMeasurable Y P) (hE : AEMeasurable E P) (hN : AEMeasurable N P)
    (qZX : Kernel α ζ) [IsMarkovKernel qZX] (hind : N ⟂ᵢ[P] fun ω ↦ (X ω, (Y ω, E ω))) :
    (N ∘ Prod.fst) ⟂ᵢ[encMeasure P X hX qZX] fun p ↦ (p.2, (Y p.1, E p.1)) :=
  (indepFun_fst_encMeasure hX hY hE hN qZX hind).comp measurable_id
    (show Measurable fun q : α × β × ε × ζ ↦ (q.2.2.2, (q.2.1, q.2.2.1)) by fun_prop)

end EncoderIndependence

/-! ### Sufficiency and separation criteria -/

section SufficiencyAndSeparation

variable {Ω α β γ δ ε η ζ τ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSpace ε] [MeasurableSpace η]
  [MeasurableSpace ζ] [MeasurableSpace τ]

private lemma condMutualInfoRV_comp_snd_swap [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace δ] [Nonempty δ]
    {X : Ω → α} {Y : Ω → β} {W : Ω → δ} {Z : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hW : AEMeasurable W P)
    (hZ : AEMeasurable Z P) :
    condMutualInfoRV X (fun ω ↦ (Y ω, W ω)) Z P =
      condMutualInfoRV X (fun ω ↦ (W ω, Y ω)) Z P :=
  le_antisymm
    (by simpa [Function.comp_def] using
      condMutualInfoRV_comp_le hX (hW.prodMk hY) hZ measurable_id measurable_swap)
    (by simpa [Function.comp_def] using
      condMutualInfoRV_comp_le hX (hY.prodMk hW) hZ measurable_id measurable_swap)

private lemma mutualInfoRV_comp_fst_swap {X : Ω → α} {Z : Ω → γ} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hZ : AEMeasurable Z P)
    (hY : AEMeasurable Y P) :
    mutualInfoRV (fun ω ↦ (X ω, Z ω)) Y P = mutualInfoRV (fun ω ↦ (Z ω, X ω)) Y P :=
  le_antisymm
    (by simpa [Function.comp_def] using
      mutualInfoRV_comp_le (hZ.prodMk hX) hY measurable_swap measurable_id)
    (by simpa [Function.comp_def] using
      mutualInfoRV_comp_le (hX.prodMk hZ) hY measurable_swap measurable_id)

private lemma condMutualInfoRV_cond_swap [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β]
    [Nonempty β] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {W : Ω → δ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hW : AEMeasurable W P) :
    condMutualInfoRV X Y (fun ω ↦ (Z ω, W ω)) P =
      condMutualInfoRV X Y (fun ω ↦ (W ω, Z ω)) P := by
  let e : γ × δ ≃ᵐ δ × γ := ⟨Equiv.prodComm γ δ, measurable_swap, measurable_swap⟩
  exact (condMutualInfoRV_comp_cond_equiv e hX hY (hZ.prodMk hW)).symm

/-- Conditional mutual information between target `Y` and selection `T = f(E, N)` given `(E, Z)`
vanishes whenever the noise `N` is independent of `(Y, (Z, E))`. -/
theorem condMutualInfoRV_selection_eq_zero_of_indep_env [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace τ] [Nonempty τ] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β}
    {Z : Ω → γ} {E : Ω → ε} {N : Ω → η} {T : Ω → τ} (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) (hE : AEMeasurable E P) (hN : AEMeasurable N P) {f : ε × η → τ}
    (hf : Measurable f)
    (hT : T = fun ω ↦ f (E ω, N ω)) (hind : N ⟂ᵢ[P] fun ω ↦ (Y ω, (Z ω, E ω))) :
    condMutualInfoRV Y T (fun ω ↦ (E ω, Z ω)) P = 0 := by
  subst hT
  exact condMutualInfoRV_eq_zero_of_indepFun_of_comp hY (hE.prodMk hZ) hN
    (hf.comp (measurable_fst.fst.prodMk measurable_snd))
    (hind.comp measurable_id (measurable_id.prodMap measurable_swap))

/-- **Sufficiency criterion** (general random-variable form): if `T = f(E, N)` for measurable `f`
and noise `N` independent of `(Y, (Z, E))`, then `I(Y; T | Z) ≤ I(Y; E | Z)`. -/
theorem prop_suff_rv [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace ε] [Nonempty ε]
    [StandardBorelSpace τ] [Nonempty τ] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β}
    {Z : Ω → γ} {E : Ω → ε} {N : Ω → η} {T : Ω → τ} (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hE : AEMeasurable E P) (hN : AEMeasurable N P) {f : ε × η → τ} (hf : Measurable f)
    (hT : T = fun ω ↦ f (E ω, N ω)) (hind : N ⟂ᵢ[P] fun ω ↦ (Y ω, (Z ω, E ω))) :
    condMutualInfoRV Y T Z P ≤ condMutualInfoRV Y E Z P := by
  have hT_meas : AEMeasurable T P := hT ▸ hf.comp_aemeasurable (hE.prodMk hN)
  have hzero := condMutualInfoRV_selection_eq_zero_of_indep_env hY hZ hE hN hf hT hind
  calc condMutualInfoRV Y T Z P
      ≤ condMutualInfoRV Y (fun ω ↦ (T ω, E ω)) Z P := by
        rw [condMutualInfoRV_prod_right_eq_add hY hT_meas hE hZ]; exact le_self_add
    _ = condMutualInfoRV Y E Z P + condMutualInfoRV Y T (fun ω ↦ (E ω, Z ω)) P := by
        rw [condMutualInfoRV_comp_snd_swap hY hT_meas hE hZ,
          condMutualInfoRV_prod_right_eq_add hY hE hT_meas hZ]
    _ = condMutualInfoRV Y E Z P := by rw [hzero, add_zero]

/-- **Sufficiency criterion** (encoder-measure form): under `Pe := encMeasure P X hX qZX`, if
`T = f(E, N)` with `N ⟂ᵢ[P] (X, (Y, E))`, then `I_{Pe}(Y; T | Z) ≤ I_{Pe}(Y; E | Z)`. -/
theorem prop_suff_encMeasure [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace ε] [Nonempty ε]
    [StandardBorelSpace τ] [Nonempty τ] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α}
    (hX : Measurable X) {Y : Ω → β} {E : Ω → ε} {N : Ω → η} {T : Ω → τ} (hY : AEMeasurable Y P)
    (hE : AEMeasurable E P) (hN : AEMeasurable N P) (qZX : Kernel α ζ) [IsMarkovKernel qZX]
    {f : ε × η → τ} (hf : Measurable f) (hT : T = fun ω ↦ f (E ω, N ω))
    (hind : N ⟂ᵢ[P] fun ω ↦ (X ω, (Y ω, E ω))) :
    condMutualInfoRV (Y ∘ Prod.fst) (T ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX) ≤
      condMutualInfoRV (Y ∘ Prod.fst) (E ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX) := by
  have hqmp := quasiMeasurePreserving_fst_encMeasure P X hX qZX
  have hT' : T ∘ Prod.fst = fun p : Ω × ζ ↦ f ((E ∘ Prod.fst) p, (N ∘ Prod.fst) p) := by
    funext p; exact congrFun hT p.1
  exact prop_suff_rv (hY.comp_quasiMeasurePreserving hqmp) measurable_snd.aemeasurable
    (hE.comp_quasiMeasurePreserving hqmp) (hN.comp_quasiMeasurePreserving hqmp) hf hT'
    (indepFun_fst_encMeasure_target_latent_env hX hY hE hN qZX hind)

/-- First chain-rule upper bound for separation: `I(Y; T | Z) ≤ I(Y; T) + I(T; Z | Y)`. -/
theorem prop_sep_step1 [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace γ] [Nonempty γ]
    [StandardBorelSpace τ] [Nonempty τ] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β}
    {T : Ω → τ} {Z : Ω → γ} (hY : AEMeasurable Y P) (hT : AEMeasurable T P)
    (hZ : AEMeasurable Z P) :
    condMutualInfoRV Y T Z P ≤ mutualInfoRV Y T P + condMutualInfoRV T Z Y P := by
  calc condMutualInfoRV Y T Z P
      ≤ mutualInfoRV Z T P + condMutualInfoRV Y T Z P := le_add_self
    _ = mutualInfoRV (fun ω ↦ (Y ω, Z ω)) T P := (mutualInfoRV_prod_left_eq_add hY hT hZ).symm
    _ = mutualInfoRV (fun ω ↦ (Z ω, Y ω)) T P := mutualInfoRV_comp_fst_swap hY hZ hT
    _ = mutualInfoRV Y T P + condMutualInfoRV Z T Y P := mutualInfoRV_prod_left_eq_add hZ hT hY
    _ = mutualInfoRV Y T P + condMutualInfoRV T Z Y P := by rw [condMutualInfoRV_comm hZ hT hY]

/-- Second chain-rule upper bound for separation:
`I(T; Z | Y) ≤ I(E; Z | Y) + I(T; Z | (E, Y))`. -/
theorem prop_sep_step2 [StandardBorelSpace γ] [Nonempty γ] [StandardBorelSpace ε] [Nonempty ε]
    [StandardBorelSpace τ] [Nonempty τ] {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → τ}
    {Z : Ω → γ} {Y : Ω → β} {E : Ω → ε} (hT : AEMeasurable T P) (hZ : AEMeasurable Z P)
    (hY : AEMeasurable Y P) (hE : AEMeasurable E P) :
    condMutualInfoRV T Z Y P ≤
      condMutualInfoRV E Z Y P + condMutualInfoRV T Z (fun ω ↦ (E ω, Y ω)) P := by
  calc condMutualInfoRV T Z Y P
      = condMutualInfoRV Z T Y P := condMutualInfoRV_comm hT hZ hY
    _ ≤ condMutualInfoRV Z T Y P + condMutualInfoRV Z E (fun ω ↦ (T ω, Y ω)) P := le_self_add
    _ = condMutualInfoRV Z (fun ω ↦ (T ω, E ω)) Y P :=
        (condMutualInfoRV_prod_right_eq_add hZ hT hE hY).symm
    _ = condMutualInfoRV Z (fun ω ↦ (E ω, T ω)) Y P := condMutualInfoRV_comp_snd_swap hZ hT hE hY
    _ = condMutualInfoRV Z E Y P + condMutualInfoRV Z T (fun ω ↦ (E ω, Y ω)) P :=
        condMutualInfoRV_prod_right_eq_add hZ hE hT hY
    _ = condMutualInfoRV E Z Y P + condMutualInfoRV T Z (fun ω ↦ (E ω, Y ω)) P := by
        rw [condMutualInfoRV_comm hZ hE hY, condMutualInfoRV_comm hZ hT (hE.prodMk hY)]

/-- Vanishing of `I(T; Z | (E, Y))` when `T = f(E, Y, N)` with exogenous noise `N`. -/
theorem prop_sep_step3 [StandardBorelSpace γ] [Nonempty γ] [StandardBorelSpace τ] [Nonempty τ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → γ} {Y : Ω → β} {E : Ω → ε} {N : Ω → η}
    {T : Ω → τ} (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) (hE : AEMeasurable E P)
    (hN : AEMeasurable N P) {f : ε × β × η → τ} (hf : Measurable f)
    (hT : T = fun ω ↦ f (E ω, Y ω, N ω)) (hind : N ⟂ᵢ[P] fun ω ↦ (Z ω, (Y ω, E ω))) :
    condMutualInfoRV T Z (fun ω ↦ (E ω, Y ω)) P = 0 := by
  subst hT
  have hzero := condMutualInfoRV_eq_zero_of_indepFun_of_comp hZ (hE.prodMk hY) hN
    (hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
    (hind.comp measurable_id (measurable_id.prodMap measurable_swap))
  have hT_meas : AEMeasurable (fun ω ↦ f (E ω, Y ω, N ω)) P :=
    hf.comp_aemeasurable (hE.prodMk (hY.prodMk hN))
  rw [condMutualInfoRV_comm hT_meas hZ (hE.prodMk hY)]
  exact hzero

/-- **Separation criterion** (general random-variable form): if `T = f(E, Y, N)` for measurable
`f` and noise `N` independent of `(Z, (Y, E))`, then `I(Y; T | Z) ≤ I(Y; T) + I(E; Z | Y)`. -/
theorem prop_sep_rv [StandardBorelSpace γ] [Nonempty γ] [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace ε] [Nonempty ε] [StandardBorelSpace τ] [Nonempty τ] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → γ} {Y : Ω → β} {E : Ω → ε} {N : Ω → η} {T : Ω → τ}
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) (hE : AEMeasurable E P)
    (hN : AEMeasurable N P) {f : ε × β × η → τ} (hf : Measurable f)
    (hT : T = fun ω ↦ f (E ω, Y ω, N ω)) (hind : N ⟂ᵢ[P] fun ω ↦ (Z ω, (Y ω, E ω))) :
    condMutualInfoRV Y T Z P ≤ mutualInfoRV Y T P + condMutualInfoRV E Z Y P := by
  have hT_meas : AEMeasurable T P := hT ▸ hf.comp_aemeasurable (hE.prodMk (hY.prodMk hN))
  have h2 := prop_sep_step2 hT_meas hZ hY hE
  rw [prop_sep_step3 hZ hY hE hN hf hT hind, add_zero] at h2
  exact (prop_sep_step1 hY hT_meas hZ).trans (by gcongr)

/-- Corollary of the separation criterion under marginal independence `Y ⟂ᵢ[P] T`:
`I(Y; T | Z) ≤ I(E; Z | Y)`. -/
theorem prop_sep_rv_of_indepFun [StandardBorelSpace γ] [Nonempty γ] [StandardBorelSpace β]
    [Nonempty β] [StandardBorelSpace ε] [Nonempty ε] [StandardBorelSpace τ] [Nonempty τ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → γ} {Y : Ω → β} {E : Ω → ε} {N : Ω → η}
    {T : Ω → τ} (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) (hE : AEMeasurable E P)
    (hN : AEMeasurable N P) {f : ε × β × η → τ} (hf : Measurable f)
    (hT : T = fun ω ↦ f (E ω, Y ω, N ω)) (hind : N ⟂ᵢ[P] fun ω ↦ (Z ω, (Y ω, E ω)))
    (hYT : Y ⟂ᵢ[P] T) :
    condMutualInfoRV Y T Z P ≤ condMutualInfoRV E Z Y P := by
  have h0 : mutualInfoRV Y T P = 0 := (mutualInfoRV_eq_zero_iff_indepFun hY
    (hT ▸ hf.comp_aemeasurable (hE.prodMk (hY.prodMk hN)))).mpr hYT
  simpa [h0] using prop_sep_rv hZ hY hE hN hf hT hind

/-- **Separation criterion** (encoder-measure form): under `Pe := encMeasure P X hX qZX`, if
`T = f(E, Y, N)` with `N ⟂ᵢ[P] (X, (Y, E))`, then
`I_{Pe}(Y; T | Z) ≤ I_P(Y; T) + I_{Pe}(E; Z | Y)`. -/
theorem prop_sep_encMeasure [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace ε] [Nonempty ε]
    [StandardBorelSpace ζ] [Nonempty ζ] [StandardBorelSpace τ] [Nonempty τ] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → α} (hX : Measurable X) {Y : Ω → β} {E : Ω → ε} {N : Ω → η}
    {T : Ω → τ} (hY : AEMeasurable Y P) (hE : AEMeasurable E P) (hN : AEMeasurable N P)
    (qZX : Kernel α ζ) [IsMarkovKernel qZX] {f : ε × β × η → τ} (hf : Measurable f)
    (hT : T = fun ω ↦ f (E ω, Y ω, N ω)) (hind : N ⟂ᵢ[P] fun ω ↦ (X ω, (Y ω, E ω))) :
    condMutualInfoRV (Y ∘ Prod.fst) (T ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX) ≤
      mutualInfoRV Y T P +
        condMutualInfoRV (E ∘ Prod.fst) Prod.snd (Y ∘ Prod.fst) (encMeasure P X hX qZX) := by
  let Pe : Measure (Ω × ζ) := encMeasure P X hX qZX
  have hqmp := quasiMeasurePreserving_fst_encMeasure P X hX qZX
  have hT_meas : AEMeasurable T P := hT ▸ hf.comp_aemeasurable (hE.prodMk (hY.prodMk hN))
  have hT' : T ∘ Prod.fst =
      fun p : Ω × ζ ↦ f ((E ∘ Prod.fst) p, (Y ∘ Prod.fst) p, (N ∘ Prod.fst) p) := by
    funext p; exact congrFun hT p.1
  have hbound := prop_sep_rv measurable_snd.aemeasurable (hY.comp_quasiMeasurePreserving hqmp)
    (hE.comp_quasiMeasurePreserving hqmp) (hN.comp_quasiMeasurePreserving hqmp) hf hT'
    (indepFun_fst_encMeasure_latent_target_env hX hY hE hN qZX hind)
  have hmi : mutualInfoRV (Y ∘ Prod.fst) (T ∘ Prod.fst) Pe = mutualInfoRV Y T P := by
    have hfst : Pe.map Prod.fst = P := fst_encMeasure P X hX qZX
    have hmap : Pe.map (fun p : Ω × ζ ↦ ((Y ∘ Prod.fst) p, (T ∘ Prod.fst) p)) =
        P.map (fun ω ↦ (Y ω, T ω)) := by
      change Pe.map ((fun ω ↦ (Y ω, T ω)) ∘ Prod.fst) = P.map (fun ω ↦ (Y ω, T ω))
      rw [← hfst] at hY hT_meas
      rw [← AEMeasurable.map_map_of_aemeasurable (hY.prodMk hT_meas) measurable_fst.aemeasurable,
        hfst]
    rw [mutualInfoRV_def, mutualInfoRV_def, hmap]
  rwa [hmi] at hbound

/-- Encoder-measure separation corollary under `Y ⟂ᵢ[P] T`:
`I_{Pe}(Y; T | Z) ≤ I_{Pe}(E; Z | Y)`. -/
theorem prop_sep_encMeasure_of_indepFun [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace ε]
    [Nonempty ε] [StandardBorelSpace ζ] [Nonempty ζ] [StandardBorelSpace τ] [Nonempty τ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} (hX : Measurable X) {Y : Ω → β}
    {E : Ω → ε} {N : Ω → η} {T : Ω → τ} (hY : AEMeasurable Y P) (hE : AEMeasurable E P)
    (hN : AEMeasurable N P) (qZX : Kernel α ζ) [IsMarkovKernel qZX] {f : ε × β × η → τ}
    (hf : Measurable f) (hT : T = fun ω ↦ f (E ω, Y ω, N ω))
    (hind : N ⟂ᵢ[P] fun ω ↦ (X ω, (Y ω, E ω))) (hYT : Y ⟂ᵢ[P] T) :
    condMutualInfoRV (Y ∘ Prod.fst) (T ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX) ≤
      condMutualInfoRV (E ∘ Prod.fst) Prod.snd (Y ∘ Prod.fst) (encMeasure P X hX qZX) := by
  have h0 : mutualInfoRV Y T P = 0 := (mutualInfoRV_eq_zero_iff_indepFun hY
    (hT ▸ hf.comp_aemeasurable (hE.prodMk (hY.prodMk hN)))).mpr hYT
  simpa [h0] using prop_sep_encMeasure hX hY hE hN qZX hf hT hind

end SufficiencyAndSeparation

/-! ### Prior-shift Bayes reweighting, Case-1 erratum, and sharp repairs -/

section PriorShift

section DiscreteProb

variable {ζ β : Type*}

/-- Joint real-valued mass $p(z, y, t)$ extracted from a finite joint `PMF (ζ × β × Bool)`. -/
def jointProb (P : PMF (ζ × β × Bool)) (z : ζ) (y : β) (t : Bool) : ℝ := (P (z, y, t)).toReal

/-- Unfolding of `jointProb`. -/
theorem jointProb_def (P : PMF (ζ × β × Bool)) (z : ζ) (y : β) (t : Bool) :
    jointProb P z y t = (P (z, y, t)).toReal := by rfl

/-- Marginal selection probability $p(t) = \sum_{z, y} p(z, y, t)$. -/
def selProb [Fintype ζ] [Fintype β] (P : PMF (ζ × β × Bool)) (t : Bool) : ℝ :=
  ∑ z : ζ, ∑ y : β, jointProb P z y t

/-- Unfolding of `selProb`. -/
theorem selProb_def [Fintype ζ] [Fintype β] (P : PMF (ζ × β × Bool)) (t : Bool) :
    selProb P t = ∑ z : ζ, ∑ y : β, jointProb P z y t := by rfl

/-- Joint marginal mass $p(z, t) = \sum_y p(z, y, t)$. -/
def latentSelProb [Fintype β] (P : PMF (ζ × β × Bool)) (z : ζ) (t : Bool) : ℝ :=
  ∑ y : β, jointProb P z y t

/-- Unfolding of `latentSelProb`. -/
theorem latentSelProb_def [Fintype β] (P : PMF (ζ × β × Bool)) (z : ζ) (t : Bool) :
    latentSelProb P z t = ∑ y : β, jointProb P z y t := by rfl

/-- Joint marginal mass $p(y, t) = \sum_z p(z, y, t)$. -/
def targetSelProb [Fintype ζ] (P : PMF (ζ × β × Bool)) (y : β) (t : Bool) : ℝ :=
  ∑ z : ζ, jointProb P z y t

/-- Unfolding of `targetSelProb`. -/
theorem targetSelProb_def [Fintype ζ] (P : PMF (ζ × β × Bool)) (y : β) (t : Bool) :
    targetSelProb P y t = ∑ z : ζ, jointProb P z y t := by rfl

/-- Conditional predictive probability $p(y \mid z, t) = p(z, y, t) / p(z, t)$. -/
def condTargetGivenLatentSel [Fintype β] (P : PMF (ζ × β × Bool)) (y : β) (z : ζ) (t : Bool) : ℝ :=
  jointProb P z y t / latentSelProb P z t

/-- Unfolding of `condTargetGivenLatentSel`. -/
theorem condTargetGivenLatentSel_def [Fintype β] (P : PMF (ζ × β × Bool)) (y : β) (z : ζ)
    (t : Bool) : condTargetGivenLatentSel P y z t = jointProb P z y t / latentSelProb P z t := by
  rfl

/-- Conditional representation likelihood $p(z \mid y, t) = p(z, y, t) / p(y, t)$. -/
def condLatentGivenTargetSel [Fintype ζ] (P : PMF (ζ × β × Bool)) (z : ζ) (y : β) (t : Bool) : ℝ :=
  jointProb P z y t / targetSelProb P y t

/-- Unfolding of `condLatentGivenTargetSel`. -/
theorem condLatentGivenTargetSel_def [Fintype ζ] (P : PMF (ζ × β × Bool)) (z : ζ) (y : β)
    (t : Bool) : condLatentGivenTargetSel P z y t = jointProb P z y t / targetSelProb P y t := by
  rfl

/-- Marginal target probability conditioned on selection $p(y \mid t) = p(y, t) / p(t)$. -/
def condTargetGivenSel [Fintype ζ] [Fintype β] (P : PMF (ζ × β × Bool)) (y : β) (t : Bool) : ℝ :=
  targetSelProb P y t / selProb P t

/-- Unfolding of `condTargetGivenSel`. -/
theorem condTargetGivenSel_def [Fintype ζ] [Fintype β] (P : PMF (ζ × β × Bool)) (y : β)
    (t : Bool) : condTargetGivenSel P y t = targetSelProb P y t / selProb P t := by rfl

/-- Marginal representation probability conditioned on selection $p(z \mid t) = p(z, t) / p(t)$. -/
def condLatentGivenSel [Fintype ζ] [Fintype β] (P : PMF (ζ × β × Bool)) (z : ζ) (t : Bool) : ℝ :=
  latentSelProb P z t / selProb P t

/-- Unfolding of `condLatentGivenSel`. -/
theorem condLatentGivenSel_def [Fintype ζ] [Fintype β] (P : PMF (ζ × β × Bool)) (z : ζ)
    (t : Bool) : condLatentGivenSel P z t = latentSelProb P z t / selProb P t := by rfl

/-- Literal prior-shift reweighted weight
$(p(z \mid t=0) / p(z \mid t=1))^{-1} q(y) (p(y \mid t=0) / p(y \mid t=1))$. -/
def reweightedPred [Fintype ζ] [Fintype β] (P : PMF (ζ × β × Bool)) (q : β → ℝ) (z : ζ)
    (y : β) : ℝ :=
  (condLatentGivenSel P z false / condLatentGivenSel P z true)⁻¹ * q y *
    (condTargetGivenSel P y false / condTargetGivenSel P y true)

/-- Unfolding of `reweightedPred`. -/
theorem reweightedPred_def [Fintype ζ] [Fintype β] (P : PMF (ζ × β × Bool)) (q : β → ℝ) (z : ζ)
    (y : β) : reweightedPred P q z y =
      (condLatentGivenSel P z false / condLatentGivenSel P z true)⁻¹ * q y *
        (condTargetGivenSel P y false / condTargetGivenSel P y true) := by rfl

private lemma jointProb_nonneg (P : PMF (ζ × β × Bool)) (z : ζ) (y : β) (t : Bool) :
    0 ≤ jointProb P z y t := by rw [jointProb_def]; exact ENNReal.toReal_nonneg

private lemma latentSelProb_nonneg [Fintype β] (P : PMF (ζ × β × Bool)) (z : ζ) (t : Bool) :
    0 ≤ latentSelProb P z t := by
  rw [latentSelProb_def]; exact Finset.sum_nonneg fun _ _ ↦ jointProb_nonneg P _ _ _

private lemma targetSelProb_nonneg [Fintype ζ] (P : PMF (ζ × β × Bool)) (y : β) (t : Bool) :
    0 ≤ targetSelProb P y t := by
  rw [targetSelProb_def]; exact Finset.sum_nonneg fun _ _ ↦ jointProb_nonneg P _ _ _

private lemma selProb_pos_of_latentSelProb_pos [Fintype ζ] [Fintype β] {P : PMF (ζ × β × Bool)}
    {z : ζ} {t : Bool} (hz : 0 < latentSelProb P z t) : 0 < selProb P t := by
  rw [selProb_def]
  exact lt_of_lt_of_le hz <| by
    simpa [latentSelProb_def] using Finset.single_le_sum
      (f := fun z' ↦ ∑ y : β, jointProb P z' y t)
      (fun z' _ ↦ Finset.sum_nonneg fun _ _ ↦ jointProb_nonneg P _ _ _) (Finset.mem_univ z)

private lemma jointProb_eq_zero_of_targetSelProb_eq_zero [Fintype ζ] {P : PMF (ζ × β × Bool)}
    {z : ζ} {y : β} {t : Bool} (hy : targetSelProb P y t = 0) : jointProb P z y t = 0 := by
  have hle := Finset.single_le_sum (f := fun z' ↦ jointProb P z' y t)
    (fun z' _ ↦ jointProb_nonneg P z' y t) (Finset.mem_univ z)
  rw [← targetSelProb_def, hy] at hle; exact le_antisymm hle (jointProb_nonneg P z y t)

private lemma pmf_map_singleton_eq_sum {α γ : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [DecidableEq γ] (P : PMF α) (f : α → γ) (hf : Measurable f) (c : γ) :
    (P.toMeasure.map f) {c} = ∑ a : α, if f a = c then P a else 0 := by
  rw [Measure.map_apply hf (measurableSet_singleton c), P.toMeasure_apply_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : f a = c <;> simp [ha]

private lemma compProd_condDistrib_singleton {Ω γ δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] [Finite γ] [MeasurableSpace δ]
    [StandardBorelSpace δ] [Nonempty δ] [MeasurableSingletonClass δ] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : Ω → γ} {X : Ω → δ} (hY : AEMeasurable Y μ)
    (hX : AEMeasurable X μ) (y : γ) (x : δ) :
    μ.map (fun ω ↦ (Y ω, X ω)) {(y, x)} = μ.map Y {y} * condDistrib X Y μ y {x} := by
  have : Fintype γ := Fintype.ofFinite γ
  have hval := congrArg (fun m : Measure (γ × δ) ↦ m {(y, x)})
    (compProd_map_condDistrib (μ := μ) hY hX).symm
  rw [Measure.compProd_apply (measurableSet_singleton _), lintegral_fintype] at hval
  have hsum : (∑ b : γ, condDistrib X Y μ b (Prod.mk b ⁻¹' {(y, x)}) * (μ.map Y) {b}) =
      condDistrib X Y μ y {x} * (μ.map Y) {y} :=
    (Finset.sum_eq_single y (fun b _ hby ↦ by
      rw [show Prod.mk b ⁻¹' {(y, x)} = ∅ by ext x'; simp [hby]]; simp)
      (fun hy ↦ absurd (Finset.mem_univ y) hy)).trans (by
      rw [show Prod.mk y ⁻¹' {(y, x)} = {x} by ext x'; simp])
  rw [hval, hsum, mul_comm]

/-- Vanishing of `I(T; Z | Y)` on a finite discrete `PMF (ζ × β × Bool)` implies equality of the
cross-products `p(z, y, false) * p(y, true) = p(z, y, true) * p(y, false)` for all `(z, y)`. -/
theorem condMutualInfoRV_pmf_eq_zero_imp [Fintype ζ]
    [MeasurableSpace ζ] [MeasurableSingletonClass ζ] [StandardBorelSpace ζ] [Nonempty ζ]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Finite β] {P : PMF (ζ × β × Bool)}
    (hmi : condMutualInfoRV (fun p : ζ × β × Bool ↦ p.2.2) (fun p ↦ p.1)
      (fun p ↦ p.2.1) P.toMeasure = 0) (z : ζ) (y : β) :
    jointProb P z y false * targetSelProb P y true =
      jointProb P z y true * targetSelProb P y false := by
  classical
  have : Fintype β := Fintype.ofFinite β
  let μ : Measure (ζ × β × Bool) := P.toMeasure
  let Tfn : ζ × β × Bool → Bool := fun p ↦ p.2.2
  let Zfn : ζ × β × Bool → ζ := fun p ↦ p.1
  let Yfn : ζ × β × Bool → β := fun p ↦ p.2.1
  have hT : AEMeasurable Tfn μ := (measurable_of_countable Tfn).aemeasurable
  have hZ : AEMeasurable Zfn μ := (measurable_of_countable Zfn).aemeasurable
  have hY : AEMeasurable Yfn μ := (measurable_of_countable Yfn).aemeasurable
  have hmap := (condMutualInfoRV_eq_zero_iff_map_eq hT hZ hY).mp hmi
  have hsingle (t : Bool) :
      μ.map Yfn {y} * μ.map (fun p ↦ (Yfn p, (Tfn p, Zfn p))) {(y, (t, z))} =
        μ.map (fun p ↦ (Yfn p, Tfn p)) {(y, t)} * μ.map (fun p ↦ (Yfn p, Zfn p)) {(y, z)} := by
    have hdisT := compProd_condDistrib_singleton hY hT y t
    have hdisZ := compProd_condDistrib_singleton hY hZ y z
    have hval := congrArg (fun m : Measure (β × Bool × ζ) ↦ m {(y, (t, z))}) hmap
    rw [Measure.compProd_apply (measurableSet_singleton _), lintegral_fintype] at hval
    have hsum : (∑ b : β, (condDistrib Tfn Yfn μ ×ₖ condDistrib Zfn Yfn μ) b
          (Prod.mk b ⁻¹' {(y, (t, z))}) * (μ.map Yfn) {b}) =
        μ.map Yfn {y} * (condDistrib Tfn Yfn μ y {t} * condDistrib Zfn Yfn μ y {z}) :=
      (Finset.sum_eq_single y (fun b _ hby ↦ by
        rw [show Prod.mk b ⁻¹' {(y, (t, z))} = ∅ by ext x; simp [hby]]; simp)
        (fun hy ↦ absurd (Finset.mem_univ y) hy)).trans (by
        rw [show Prod.mk y ⁻¹' {(y, (t, z))} = {(t, z)} by ext x; simp,
          Kernel.prod_apply, ← Set.singleton_prod_singleton, Measure.prod_prod, mul_comm])
    rw [hsum] at hval
    by_cases hy0 : μ.map Yfn {y} = 0
    · have hYT0 : μ.map (fun p ↦ (Yfn p, Tfn p)) {(y, t)} = 0 := by rw [hdisT, hy0, zero_mul]
      simp [hy0, hYT0]
    · rw [hval, hdisT, hdisZ]; ring
  have heval_triple (t : Bool) :
      μ.map (fun p ↦ (Yfn p, (Tfn p, Zfn p))) {(y, (t, z))} = P (z, y, t) := by
    rw [pmf_map_singleton_eq_sum P _ (measurable_of_countable _)]
    cases t <;> simp [Yfn, Tfn, Zfn, Fintype.sum_prod_type, ite_and]
  have heval_YT (t : Bool) :
      μ.map (fun p ↦ (Yfn p, Tfn p)) {(y, t)} = ∑ z' : ζ, P (z', y, t) := by
    rw [pmf_map_singleton_eq_sum P _ (measurable_of_countable _)]
    cases t <;> simp [Yfn, Tfn, Fintype.sum_prod_type]
  have heval_Y : μ.map Yfn {y} = (∑ z' : ζ, P (z', y, false)) + ∑ z' : ζ, P (z', y, true) := by
    rw [pmf_map_singleton_eq_sum P _ (measurable_of_countable _)]
    simp [Yfn, Fintype.sum_prod_type, Finset.sum_add_distrib, add_comm]
  have heval_YZ : μ.map (fun p ↦ (Yfn p, Zfn p)) {(y, z)} = P (z, y, false) + P (z, y, true) := by
    rw [pmf_map_singleton_eq_sum P _ (measurable_of_countable _)]
    simp [Yfn, Zfn, Fintype.sum_prod_type, Finset.sum_add_distrib, ite_and, add_comm]
  have hsum_ne_top (t : Bool) : (∑ z' : ζ, P (z', y, t)) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun _ _ ↦ P.apply_ne_top _
  have hreal (t : Bool) :
      ((∑ z' : ζ, (P (z', y, false)).toReal) + ∑ z' : ζ, (P (z', y, true)).toReal) *
        (P (z, y, t)).toReal =
      (∑ z' : ζ, (P (z', y, t)).toReal) *
        ((P (z, y, false)).toReal + (P (z, y, true)).toReal) := by
    have h := congrArg ENNReal.toReal (hsingle t)
    rw [heval_triple t, heval_YT t, heval_Y, heval_YZ, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add (hsum_ne_top false) (hsum_ne_top true),
      ENNReal.toReal_add (P.apply_ne_top _) (P.apply_ne_top _)] at h
    simp_rw [ENNReal.toReal_sum (fun _ _ ↦ P.apply_ne_top _)] at h; exact h
  have hf_r := hreal false; have ht_r := hreal true
  have hp0 : (∑ z' : ζ, (P (z', y, false)).toReal) = targetSelProb P y false := rfl
  have hp1 : (∑ z' : ζ, (P (z', y, true)).toReal) = targetSelProb P y true := rfl
  rw [hp0, hp1, ← jointProb_def, ← jointProb_def] at hf_r ht_r; linarith

/-- Under `I(T; Z | Y) = 0`, `p(z | y, t = 0) = p(z | y, t = 1)` wherever both marginals
`p(y, t = 0)` and `p(y, t = 1)` are positive. -/
theorem condLatentGivenTargetSel_eq_of_condMutualInfoRV_eq_zero [Fintype ζ]
    [MeasurableSpace ζ] [MeasurableSingletonClass ζ] [StandardBorelSpace ζ] [Nonempty ζ]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Finite β] {P : PMF (ζ × β × Bool)}
    (hmi : condMutualInfoRV (fun p : ζ × β × Bool ↦ p.2.2) (fun p ↦ p.1)
      (fun p ↦ p.2.1) P.toMeasure = 0) {z : ζ} {y : β}
    (hy0 : 0 < targetSelProb P y false) (hy1 : 0 < targetSelProb P y true) :
    condLatentGivenTargetSel P z y false = condLatentGivenTargetSel P z y true := by
  rw [condLatentGivenTargetSel_def, condLatentGivenTargetSel_def, div_eq_div_iff hy0.ne' hy1.ne']
  exact condMutualInfoRV_pmf_eq_zero_imp hmi z y

/-- **Bayes reweighting identity** under exact equality `p(z | y, t = 0) = p(z | y, t = 1)`. -/
theorem appendix_b8_prior_shift_bayes_eq_of_condLatent [Fintype ζ] [Fintype β]
    {P : PMF (ζ × β × Bool)} {z : ζ} {y : β} (hz0 : 0 < latentSelProb P z false)
    (hz1 : 0 < latentSelProb P z true) (hy0 : 0 < targetSelProb P y false)
    (hy1 : 0 < targetSelProb P y true)
    (hsep : condLatentGivenTargetSel P z y false = condLatentGivenTargetSel P z y true) :
    condTargetGivenLatentSel P y z false = condTargetGivenLatentSel P y z true *
      (condTargetGivenSel P y false / condTargetGivenSel P y true) *
      (condLatentGivenSel P z true / condLatentGivenSel P z false) := by
  have ht0 := selProb_pos_of_latentSelProb_pos hz0
  have ht1 := selProb_pos_of_latentSelProb_pos hz1
  rw [condLatentGivenTargetSel_def, condLatentGivenTargetSel_def,
    div_eq_div_iff hy0.ne' hy1.ne'] at hsep
  rw [condTargetGivenLatentSel_def, condTargetGivenLatentSel_def, condTargetGivenSel_def,
    condTargetGivenSel_def, condLatentGivenSel_def, condLatentGivenSel_def]
  field_simp [hz0.ne', hz1.ne', hy0.ne', hy1.ne', ht0.ne', ht1.ne']; linarith

/-- **Bayes reweighting identity** derived directly from conditional independence `I(T; Z | Y) = 0`
on positive support `p(z, t = 0) > 0`, `p(z, t = 1) > 0`, `p(y, t = 1) > 0`. -/
theorem appendix_b8_prior_shift_bayes_eq [Fintype ζ] [Fintype β]
    [MeasurableSpace ζ] [MeasurableSingletonClass ζ] [StandardBorelSpace ζ] [Nonempty ζ]
    [MeasurableSpace β] [MeasurableSingletonClass β] {P : PMF (ζ × β × Bool)}
    (hmi : condMutualInfoRV (fun p : ζ × β × Bool ↦ p.2.2) (fun p ↦ p.1)
      (fun p ↦ p.2.1) P.toMeasure = 0) {z : ζ} {y : β} (hz0 : 0 < latentSelProb P z false)
    (hz1 : 0 < latentSelProb P z true) (hy1 : 0 < targetSelProb P y true) :
    condTargetGivenLatentSel P y z false = condTargetGivenLatentSel P y z true *
      (condTargetGivenSel P y false / condTargetGivenSel P y true) *
      (condLatentGivenSel P z true / condLatentGivenSel P z false) := by
  rcases (targetSelProb_nonneg P y false).eq_or_lt with hy0_eq | hy0_pos
  · have hj0 := jointProb_eq_zero_of_targetSelProb_eq_zero hy0_eq.symm (z := z)
    rw [condTargetGivenLatentSel_def, condTargetGivenSel_def, hj0, ← hy0_eq]; simp
  · exact appendix_b8_prior_shift_bayes_eq_of_condLatent hz0 hz1 hy0_pos hy1
      (condLatentGivenTargetSel_eq_of_condMutualInfoRV_eq_zero hmi hy0_pos hy1)

end DiscreteProb

section CounterexampleAndRepairs

private def boolPMF (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : PMF Bool :=
  PMF.ofFintype (fun c ↦ cond c (ENNReal.ofReal b) (ENNReal.ofReal a)) (by
    simp only [Fintype.sum_bool, Bool.cond_false, Bool.cond_true]
    rw [← ENNReal.ofReal_add hb ha, add_comm b a, hab, ENNReal.ofReal_one])

private lemma boolPMF_real (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (boolPMF a b ha hb hab).toMeasure.real {false} = a ∧
      (boolPMF a b ha hb hab).toMeasure.real {true} = b := by
  simp only [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    boolPMF, PMF.ofFintype_apply, Bool.cond_false, Bool.cond_true]
  exact ⟨ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb⟩

private lemma klDiv_boolPMF_eq (p0 p1 q0 q1 : ℝ) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp : p0 + p1 = 1)
    (hq0 : 0 < q0) (hq1 : 0 < q1) (hq : q0 + q1 = 1) :
    klDiv (boolPMF p0 p1 hp0 hp1 hp).toMeasure (boolPMF q0 q1 hq0.le hq1.le hq).toMeasure =
      ENNReal.ofReal (p0 * Real.log (p0 / q0) + p1 * Real.log (p1 / q1)) := by
  have hfull : ∀ b : Bool, (boolPMF q0 q1 hq0.le hq1.le hq).toMeasure {b} ≠ 0 := fun b ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
    cases b <;> simp [boolPMF, hq0, hq1]
  obtain ⟨hmp0, hmp1⟩ := boolPMF_real p0 p1 hp0 hp1 hp
  obtain ⟨hmq0, hmq1⟩ := boolPMF_real q0 q1 hq0.le hq1.le hq
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hfull, probReal_univ, probReal_univ,
    add_sub_cancel_right, Fintype.sum_bool, hmp0, hmp1, hmq0, hmq1, add_comm]

private def counterexWeights : Unit × Bool × Bool → ℝ≥0∞
  | ((), false, false) => ENNReal.ofReal (3 / 8)
  | ((), true, false) => ENNReal.ofReal (1 / 8)
  | ((), false, true) => ENNReal.ofReal (1 / 6)
  | ((), true, true) => ENNReal.ofReal (1 / 3)

private lemma sum_counterexWeights : ∑ p : Unit × Bool × Bool, counterexWeights p = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool, counterexWeights]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Joint `PMF (Unit × Bool × Bool)` witness for the prior-shift counterexample. -/
def priorShiftCounterexPMF : PMF (Unit × Bool × Bool) :=
  PMF.ofFintype counterexWeights sum_counterexWeights

/-- Uniform binary predictive `PMF Bool` with $q(\mathrm{false}) = q(\mathrm{true}) = 1/2$. -/
def priorShiftCounterexPred : PMF Bool :=
  boolPMF (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)

/-- Binary training target `PMF Bool` with $p_{\mathrm{train}}(\mathrm{false}) = 1/3$. -/
def priorShiftCounterexTrainPMF : PMF Bool :=
  boolPMF (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)

/-- Binary test target `PMF Bool` with $p_{\mathrm{test}}(\mathrm{false}) = 3/4$. -/
def priorShiftCounterexTestPMF : PMF Bool :=
  boolPMF (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)

/-- Renormalized `PMF Bool` (`6/7, 1/7`) obtained by normalizing `reweightedPred` (`9/8, 3/16`). -/
def priorShiftCounterexRenormPMF : PMF Bool :=
  boolPMF (6 / 7) (1 / 7) (by norm_num) (by norm_num) (by norm_num)

/-- Unnormalized measure on `Bool` weighted by `reweightedPred` (`9/8, 3/16`). -/
def priorShiftCounterexLiteralMeas : Measure Bool :=
  ENNReal.ofReal (9 / 8) • Measure.dirac false + ENNReal.ofReal (3 / 16) • Measure.dirac true

private lemma counterex_cond_vals :
    latentSelProb priorShiftCounterexPMF () false = 1 / 2 ∧
    latentSelProb priorShiftCounterexPMF () true = 1 / 2 ∧
    targetSelProb priorShiftCounterexPMF false true = 1 / 6 ∧
    targetSelProb priorShiftCounterexPMF true true = 1 / 3 ∧
    condTargetGivenLatentSel priorShiftCounterexPMF false () false = 3 / 4 ∧
    condTargetGivenLatentSel priorShiftCounterexPMF true () false = 1 / 4 ∧
    condTargetGivenSel priorShiftCounterexPMF false false = 3 / 4 ∧
    condTargetGivenSel priorShiftCounterexPMF true false = 1 / 4 ∧
    condTargetGivenSel priorShiftCounterexPMF false true = 1 / 3 ∧
    condTargetGivenSel priorShiftCounterexPMF true true = 2 / 3 ∧
    condLatentGivenSel priorShiftCounterexPMF () false = 1 ∧
    condLatentGivenSel priorShiftCounterexPMF () true = 1 := by
  have hjp : jointProb priorShiftCounterexPMF () false false = 3 / 8 ∧
      jointProb priorShiftCounterexPMF () true false = 1 / 8 ∧
      jointProb priorShiftCounterexPMF () false true = 1 / 6 ∧
      jointProb priorShiftCounterexPMF () true true = 1 / 3 := by
    simp only [jointProb_def, priorShiftCounterexPMF, PMF.ofFintype_apply, counterexWeights]
    exact ⟨ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)⟩
  simp only [condTargetGivenLatentSel_def, condTargetGivenSel_def, condLatentGivenSel_def,
    selProb_def, latentSelProb_def, targetSelProb_def, Fintype.sum_unique, Fintype.sum_bool,
    hjp.1, hjp.2.1, hjp.2.2.1, hjp.2.2.2]
  norm_num

private lemma counterex_reweighted_vals :
    let q : Bool → ℝ := fun y ↦ (priorShiftCounterexPred y).toReal
    reweightedPred priorShiftCounterexPMF q () false = 9 / 8 ∧
    reweightedPred priorShiftCounterexPMF q () true = 3 / 16 := by
  obtain ⟨_, _, _, _, _, _, hysf0, hyst0, hysf1, hyst1, hls0, hls1⟩ := counterex_cond_vals
  have hq : (priorShiftCounterexPred false).toReal = 1 / 2 ∧
      (priorShiftCounterexPred true).toReal = 1 / 2 := by
    simp only [priorShiftCounterexPred, boolPMF, PMF.ofFintype_apply, Bool.cond_false,
      Bool.cond_true]
    exact ⟨ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)⟩
  simp only [reweightedPred_def, hq.1, hq.2, hysf0, hyst0, hysf1, hyst1, hls0, hls1]
  norm_num

/-- **Case-1 counterexample to the literal prior-shift KL claim**: on a valid joint distribution
`priorShiftCounterexPMF` satisfying exact separation (`I(T; Z | Y) = 0`) and positive support,
and a valid binary predictive distribution `priorShiftCounterexPred`:
1. The literal reweighted weights `q'` fail normalization (`9/8 + 3/16 = 21/16 ≠ 1`).
2. The literal log-ratio sum is negative (`(1/4) * log(32/81) < 0`) whereas
   `KL(p_train || q) = (1/3) * log(32/27) > 0`.
3. Mathlib's `klDiv p_test q'` (`q'` unnormalized) strictly exceeds `klDiv p_train q`.
4. Even after renormalizing `q'` to `priorShiftCounterexRenormPMF`,
   `klDiv p_test q'_norm < klDiv p_train q`. -/
theorem appendix_b8_prior_shift_literal_counterexample :
    let P := priorShiftCounterexPMF
    let q : Bool → ℝ := fun y ↦ (priorShiftCounterexPred y).toReal
    let q' : Bool → ℝ := fun y ↦ reweightedPred P q () y
    let kTrain := klDiv priorShiftCounterexTrainPMF.toMeasure priorShiftCounterexPred.toMeasure
    let kLit := klDiv priorShiftCounterexTestPMF.toMeasure priorShiftCounterexLiteralMeas
    let kRen := klDiv priorShiftCounterexTestPMF.toMeasure priorShiftCounterexRenormPMF.toMeasure
    condMutualInfoRV (fun p : Unit × Bool × Bool ↦ p.2.2) (fun p ↦ p.1)
        (fun p ↦ p.2.1) P.toMeasure = 0 ∧
      (0 < latentSelProb P () false ∧ 0 < latentSelProb P () true ∧
        (∀ y : Bool, 0 < targetSelProb P y true)) ∧
      (∑ y : Bool, q' y = 21 / 16 ∧ ∑ y : Bool, q' y ≠ 1) ∧
      ((∑ y : Bool, condTargetGivenLatentSel P y () false *
          Real.log (condTargetGivenLatentSel P y () false / q' y)) =
          (1 / 4 : ℝ) * Real.log (32 / 81) ∧
        (∑ y : Bool, condTargetGivenLatentSel P y () false *
          Real.log (condTargetGivenLatentSel P y () false / q' y)) < 0 ∧
        kTrain = ENNReal.ofReal ((1 / 3 : ℝ) * Real.log (32 / 27)) ∧ 0 < kTrain) ∧
      (kLit = ENNReal.ofReal ((1 / 4 : ℝ) * Real.log (32 / 81) + 5 / 16) ∧
        kTrain < kLit ∧ kLit ≠ kTrain) ∧
      (kRen = ENNReal.ofReal ((1 / 4 : ℝ) * Real.log (2401 / 2048)) ∧
        kRen < kTrain ∧ kRen ≠ kTrain) := by
  dsimp only
  have hmi : condMutualInfoRV (fun p : Unit × Bool × Bool ↦ p.2.2) (fun p ↦ p.1)
      (fun p ↦ p.2.1) priorShiftCounterexPMF.toMeasure = 0 :=
    condMutualInfoRV_const_right () (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable
  obtain ⟨hl0, hl1, _, _, htlsf0, htlst0, _, _, _, _, _, _⟩ := counterex_cond_vals
  have hsupp : 0 < latentSelProb priorShiftCounterexPMF () false ∧
      0 < latentSelProb priorShiftCounterexPMF () true ∧
      ∀ y : Bool, 0 < targetSelProb priorShiftCounterexPMF y true :=
    ⟨by linarith, by linarith, fun y ↦ by cases y <;> linarith⟩
  obtain ⟨hq'0, hq'1⟩ := counterex_reweighted_vals
  have hsum_q' : (∑ y : Bool, reweightedPred priorShiftCounterexPMF
      (fun y ↦ (priorShiftCounterexPred y).toReal) () y) = 21 / 16 := by
    rw [Fintype.sum_bool, hq'0, hq'1]; norm_num
  have hlit_eq : (∑ y : Bool, condTargetGivenLatentSel priorShiftCounterexPMF y () false *
      Real.log (condTargetGivenLatentSel priorShiftCounterexPMF y () false /
        reweightedPred priorShiftCounterexPMF (fun y ↦ (priorShiftCounterexPred y).toReal) () y)) =
      (1 / 4 : ℝ) * Real.log (32 / 81) := by
    rw [Fintype.sum_bool, htlsf0, htlst0, hq'0, hq'1,
      show (3 / 4 : ℝ) / (9 / 8) = 2 / 3 by norm_num,
      show (1 / 4 : ℝ) / (3 / 16) = 4 / 3 by norm_num,
      show (32 / 81 : ℝ) = (2 / 3 : ℝ) ^ (3 : ℕ) * (4 / 3 : ℝ) by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have hlit_neg : (1 / 4 : ℝ) * Real.log (32 / 81) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
  have hkl_train : klDiv priorShiftCounterexTrainPMF.toMeasure priorShiftCounterexPred.toMeasure =
      ENNReal.ofReal ((1 / 3 : ℝ) * Real.log (32 / 27)) := by
    rw [priorShiftCounterexTrainPMF, priorShiftCounterexPred,
      klDiv_boolPMF_eq (1 / 3) (2 / 3) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num),
      show (1 / 3 : ℝ) / (1 / 2) = 2 / 3 by norm_num,
      show (2 / 3 : ℝ) / (1 / 2) = 4 / 3 by norm_num,
      show (32 / 27 : ℝ) = (2 / 3 : ℝ) * (4 / 3 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    congr 1; push_cast; ring
  have hkl_train_pos_real : (0 : ℝ) < (1 / 3 : ℝ) * Real.log (32 / 27) :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hkl_train_pos : 0 < klDiv priorShiftCounterexTrainPMF.toMeasure
      priorShiftCounterexPred.toMeasure := hkl_train ▸ ENNReal.ofReal_pos.mpr hkl_train_pos_real
  obtain ⟨hm_te0, hm_te1⟩ := boolPMF_real (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hkl_lit : klDiv priorShiftCounterexTestPMF.toMeasure priorShiftCounterexLiteralMeas =
      ENNReal.ofReal ((1 / 4 : ℝ) * Real.log (32 / 81) + 5 / 16) := by
    have hfull : ∀ b : Bool, priorShiftCounterexLiteralMeas {b} ≠ 0 := fun b ↦ by
      cases b <;> simp [priorShiftCounterexLiteralMeas]
    have hfin : IsFiniteMeasure priorShiftCounterexLiteralMeas :=
      ⟨by simp [priorShiftCounterexLiteralMeas]⟩
    have hm_quniv : priorShiftCounterexLiteralMeas.real Set.univ = 21 / 16 := by
      simp only [Measure.real, priorShiftCounterexLiteralMeas, add_apply, smul_apply,
        measure_univ, smul_eq_mul, mul_one]
      rw [ENNReal.toReal_add (by simp) (by simp)]; norm_num
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hfull, Fintype.sum_bool,
      priorShiftCounterexTestPMF, hm_te0, hm_te1, hm_quniv,
      probReal_univ (μ := (boolPMF (3 / 4) (1 / 4) _ _ _).toMeasure),
      show priorShiftCounterexLiteralMeas.real {false} = 9 / 8 by
        simp [Measure.real, priorShiftCounterexLiteralMeas]; norm_num,
      show priorShiftCounterexLiteralMeas.real {true} = 3 / 16 by
        simp [Measure.real, priorShiftCounterexLiteralMeas]; norm_num,
      show (3 / 4 : ℝ) / (9 / 8) = 2 / 3 by norm_num,
      show (1 / 4 : ℝ) / (3 / 16) = 4 / 3 by norm_num,
      show (32 / 81 : ℝ) = (2 / 3 : ℝ) ^ (3 : ℕ) * (4 / 3 : ℝ) by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    congr 1; push_cast; ring
  have hgap_lit : (1 / 3 : ℝ) * Real.log (32 / 27) <
      (1 / 4 : ℝ) * Real.log (32 / 81) + 5 / 16 := by
    rw [show Real.log (32 / 81) = 5 * Real.log 2 - 4 * Real.log 3 by
        rw [show (32 / 81 : ℝ) = 2 ^ (5 : ℕ) / 3 ^ (4 : ℕ) by norm_num, Real.log_div
          (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring,
      show Real.log (32 / 27) = 5 * Real.log 2 - 3 * Real.log 3 by
        rw [show (32 / 27 : ℝ) = 2 ^ (5 : ℕ) / 3 ^ (3 : ℕ) by norm_num, Real.log_div
          (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring]
    linarith [Real.log_two_lt_d9]
  have hkl_train_lt_lit := (ENNReal.ofReal_lt_ofReal_iff
    (lt_trans hkl_train_pos_real hgap_lit)).mpr hgap_lit
  rw [← hkl_train, ← hkl_lit] at hkl_train_lt_lit
  have hkl_renorm : klDiv priorShiftCounterexTestPMF.toMeasure
      priorShiftCounterexRenormPMF.toMeasure =
        ENNReal.ofReal ((1 / 4 : ℝ) * Real.log (2401 / 2048)) := by
    rw [priorShiftCounterexTestPMF, priorShiftCounterexRenormPMF,
      klDiv_boolPMF_eq (3 / 4) (1 / 4) (6 / 7) (1 / 7) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num),
      show (3 / 4 : ℝ) / (6 / 7) = 7 / 8 by norm_num,
      show (1 / 4 : ℝ) / (1 / 7) = 7 / 4 by norm_num,
      show (2401 / 2048 : ℝ) = (7 / 8 : ℝ) ^ (3 : ℕ) * (7 / 4 : ℝ) by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    congr 1; push_cast; ring
  have hgap_renorm : (1 / 4 : ℝ) * Real.log (2401 / 2048) < (1 / 3 : ℝ) * Real.log (32 / 27) := by
    have hlog_lt := Real.log_lt_log (by positivity)
      (by norm_num : ((2401 / 2048 : ℝ) ^ (3 : ℕ)) < ((32 / 27 : ℝ) ^ (4 : ℕ)))
    rw [Real.log_pow, Real.log_pow] at hlog_lt; push_cast at hlog_lt; linarith
  have hkl_renorm_lt_train := (ENNReal.ofReal_lt_ofReal_iff hkl_train_pos_real).mpr hgap_renorm
  rw [← hkl_renorm, ← hkl_train] at hkl_renorm_lt_train
  exact ⟨hmi, hsupp, ⟨hsum_q', by rw [hsum_q']; norm_num⟩,
    ⟨hlit_eq, hlit_eq ▸ hlit_neg, hkl_train, hkl_train_pos⟩,
    ⟨hkl_lit, hkl_train_lt_lit, hkl_train_lt_lit.ne'⟩,
    ⟨hkl_renorm, hkl_renorm_lt_train, hkl_renorm_lt_train.ne⟩⟩

private lemma sum_condTargetGivenLatentSel {ζ β : Type*} [Fintype β]
    {P : PMF (ζ × β × Bool)} {z : ζ} {t : Bool} (hz : 0 < latentSelProb P z t) :
    ∑ y : β, condTargetGivenLatentSel P y z t = 1 := by
  simp only [condTargetGivenLatentSel_def, ← Finset.sum_div, ← latentSelProb_def]
  exact div_self hz.ne'

private lemma condTargetGivenLatentSel_nonneg {ζ β : Type*} [Fintype β]
    (P : PMF (ζ × β × Bool)) (y : β) (z : ζ) (t : Bool) :
    0 ≤ condTargetGivenLatentSel P y z t := by
  rw [condTargetGivenLatentSel_def]
  exact div_nonneg (jointProb_nonneg P z y t) (latentSelProb_nonneg P z t)

/-- Discrete `PMF β` induced by conditioning `P : PMF (ζ × β × Bool)` on `(Z = z, T = t)`. -/
def condTargetGivenLatentSelPMF {ζ β : Type*} [Fintype β]
    (P : PMF (ζ × β × Bool)) (z : ζ) (t : Bool) (hz : 0 < latentSelProb P z t) : PMF β :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (condTargetGivenLatentSel P y z t)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ condTargetGivenLatentSel_nonneg P y z t),
      sum_condTargetGivenLatentSel hz, ENNReal.ofReal_one])

/-- Evaluation of `condTargetGivenLatentSelPMF`. -/
@[simp]
theorem condTargetGivenLatentSelPMF_apply {ζ β : Type*} [Fintype β]
    (P : PMF (ζ × β × Bool)) (z : ζ) (t : Bool) (hz : 0 < latentSelProb P z t) (y : β) :
    condTargetGivenLatentSelPMF P z t hz y = ENNReal.ofReal (condTargetGivenLatentSel P y z t) := by
  rfl

private lemma reweightedPred_eq_condTarget_of_matched {ζ β : Type*} [Fintype ζ] [Fintype β]
    [MeasurableSpace ζ] [MeasurableSingletonClass ζ] [StandardBorelSpace ζ] [Nonempty ζ]
    [MeasurableSpace β] [MeasurableSingletonClass β] {P : PMF (ζ × β × Bool)}
    (hmi : condMutualInfoRV (fun p : ζ × β × Bool ↦ p.2.2) (fun p ↦ p.1)
      (fun p ↦ p.2.1) P.toMeasure = 0) {z : ζ} (hz0 : 0 < latentSelProb P z false)
    (hz1 : 0 < latentSelProb P z true) (hy1 : ∀ y : β, 0 < targetSelProb P y true)
    {q : β → ℝ} (hq : ∀ y : β, q y = condTargetGivenLatentSel P y z true) (y : β) :
    reweightedPred P q z y = condTargetGivenLatentSel P y z false := by
  have hbayes := appendix_b8_prior_shift_bayes_eq hmi hz0 hz1 (hy1 y)
  rw [reweightedPred_def, hq y, inv_div]; linarith

/-- **Sharp repair (matched train classifier)**: when `q(y) = p(y | z, t = 1)` on support under
separation `I(T; Z | Y) = 0`, the reweighted weights `q'` equal `p(y | z, t = 0)`, sum to `1`,
and achieve zero test and train KL divergence. -/
theorem appendix_b8_prior_shift_matched {ζ β : Type*} [Fintype ζ] [Fintype β]
    [MeasurableSpace ζ] [MeasurableSingletonClass ζ] [StandardBorelSpace ζ] [Nonempty ζ]
    [MeasurableSpace β] [MeasurableSingletonClass β] {P : PMF (ζ × β × Bool)}
    (hmi : condMutualInfoRV (fun p : ζ × β × Bool ↦ p.2.2) (fun p ↦ p.1)
      (fun p ↦ p.2.1) P.toMeasure = 0)
    {z : ζ} (hz0 : 0 < latentSelProb P z false) (hz1 : 0 < latentSelProb P z true)
    (hy1 : ∀ y : β, 0 < targetSelProb P y true)
    {q : β → ℝ} (hq : ∀ y : β, q y = condTargetGivenLatentSel P y z true) :
    (∀ y : β, reweightedPred P q z y = condTargetGivenLatentSel P y z false) ∧
      (∑ y : β, reweightedPred P q z y = 1) ∧
      let qPMF : PMF β := PMF.ofFintype (fun y ↦ ENNReal.ofReal (q y)) (by
        simp_rw [hq]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ condTargetGivenLatentSel_nonneg P y z true),
          sum_condTargetGivenLatentSel hz1, ENNReal.ofReal_one])
      let q'PMF : PMF β := PMF.ofFintype (fun y ↦ ENNReal.ofReal (reweightedPred P q z y)) (by
        simp_rw [reweightedPred_eq_condTarget_of_matched hmi hz0 hz1 hy1 hq]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ condTargetGivenLatentSel_nonneg P y z false),
          sum_condTargetGivenLatentSel hz0, ENNReal.ofReal_one])
      klDiv (condTargetGivenLatentSelPMF P z false hz0).toMeasure q'PMF.toMeasure = 0 ∧
        klDiv (condTargetGivenLatentSelPMF P z true hz1).toMeasure qPMF.toMeasure = 0 := by
  have hrew := reweightedPred_eq_condTarget_of_matched hmi hz0 hz1 hy1 hq
  refine ⟨hrew, by simp_rw [hrew]; exact sum_condTargetGivenLatentSel hz0, ?_⟩
  dsimp only
  have hq_eq : ∀ h, PMF.ofFintype (fun y ↦ ENNReal.ofReal (q y)) h =
      condTargetGivenLatentSelPMF P z true hz1 := fun _ ↦ by ext y; simp [hq]
  have hq'_eq : ∀ h, PMF.ofFintype (fun y ↦ ENNReal.ofReal (reweightedPred P q z y)) h =
      condTargetGivenLatentSelPMF P z false hz0 := fun _ ↦ by ext y; simp [hrew]
  rw [hq_eq _, hq'_eq _, klDiv_self, klDiv_self]; exact ⟨rfl, rfl⟩

/-- Positivity of marginal `latentSelProb` from positive joint support across targets `y`. -/
theorem latentSelProb_pos_of_jointProb_pos {ζ β : Type*} [Fintype β] [Nonempty β]
    {P : PMF (ζ × β × Bool)} {z : ζ} {t : Bool} (h : ∀ y : β, 0 < jointProb P z y t) :
    0 < latentSelProb P z t := by
  rw [latentSelProb_def]
  exact lt_of_lt_of_le (h (Classical.arbitrary β))
    (Finset.single_le_sum (fun y _ ↦ jointProb_nonneg P z y t) (Finset.mem_univ _))

/-- Positivity of marginal `targetSelProb` from positive joint support at `z`. -/
theorem targetSelProb_pos_of_jointProb_pos {ζ β : Type*} [Fintype ζ]
    {P : PMF (ζ × β × Bool)} {z : ζ} {y : β} {t : Bool} (h : 0 < jointProb P z y t) :
    0 < targetSelProb P y t := by
  rw [targetSelProb_def]
  exact lt_of_lt_of_le h
    (Finset.single_le_sum (fun z' _ ↦ jointProb_nonneg P z' y t) (Finset.mem_univ z))

/-- Positivity of `reweightedPred` weights under full positive joint support at `z` and `q > 0`. -/
theorem reweightedPred_pos_of_jointProb_pos {ζ β : Type*} [Fintype ζ] [Fintype β] [Nonempty β]
    {P : PMF (ζ × β × Bool)} {z : ζ} (h0 : ∀ y : β, 0 < jointProb P z y false)
    (h1 : ∀ y : β, 0 < jointProb P z y true) {q : β → ℝ} (hq : ∀ y : β, 0 < q y) (y : β) :
    0 < reweightedPred P q z y := by
  have hz0 := latentSelProb_pos_of_jointProb_pos h0
  have hz1 := latentSelProb_pos_of_jointProb_pos h1
  have ht0 := selProb_pos_of_latentSelProb_pos hz0
  have ht1 := selProb_pos_of_latentSelProb_pos hz1
  rw [reweightedPred_def, condLatentGivenSel_def, condLatentGivenSel_def,
    condTargetGivenSel_def, condTargetGivenSel_def]
  exact mul_pos (mul_pos (inv_pos.mpr (div_pos (div_pos hz0 ht0) (div_pos hz1 ht1))) (hq y))
    (div_pos (div_pos (targetSelProb_pos_of_jointProb_pos (h0 y)) ht0)
      (div_pos (targetSelProb_pos_of_jointProb_pos (h1 y)) ht1))

/-- Normalized `PMF β` associated to `reweightedPred` under full positive joint support at `z`. -/
def reweightedPredNormPMF {ζ β : Type*} [Fintype ζ] [Fintype β] [Nonempty β]
    {P : PMF (ζ × β × Bool)} {z : ζ} (h0 : ∀ y : β, 0 < jointProb P z y false)
    (h1 : ∀ y : β, 0 < jointProb P z y true) {q : β → ℝ} (hq : ∀ y : β, 0 < q y) : PMF β :=
  let q' : β → ℝ := fun y ↦ reweightedPred P q z y
  let Z' : ℝ := ∑ y : β, q' y
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (q' y / Z')) (by
    have hpos := fun y ↦ reweightedPred_pos_of_jointProb_pos h0 h1 hq y
    have hZ : 0 < Z' := lt_of_lt_of_le (hpos (Classical.arbitrary β))
      (Finset.single_le_sum (fun y _ ↦ (hpos y).le) (Finset.mem_univ _))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ div_nonneg (hpos y).le hZ.le),
      ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one])

/-- Evaluation of `reweightedPredNormPMF`. -/
@[simp]
theorem reweightedPredNormPMF_apply {ζ β : Type*} [Fintype ζ] [Fintype β] [Nonempty β]
    {P : PMF (ζ × β × Bool)} {z : ζ} (h0 : ∀ y : β, 0 < jointProb P z y false)
    (h1 : ∀ y : β, 0 < jointProb P z y true) {q : β → ℝ} (hq : ∀ y : β, 0 < q y) (y : β) :
    reweightedPredNormPMF h0 h1 hq y =
      ENNReal.ofReal (reweightedPred P q z y / ∑ y' : β, reweightedPred P q z y') := by rfl

/-- **Sharp repair (general full-support identity)**: for any full-support model `q : PMF β` under
separation `I(T; Z | Y) = 0` and full joint support at `z`, the literal log-ratio expectation of
`reweightedPred` equals the `p(· | z, t = 0)`-weighted cross-ratio (not `KL(p_train || q)`), and
the renormalized `PMF` `klDiv` adds `log (∑ y, q' y)`. -/
theorem appendix_b8_prior_shift_general_identity {ζ β : Type*} [Fintype ζ] [Fintype β]
    [Nonempty ζ] [Nonempty β] [MeasurableSpace ζ] [MeasurableSingletonClass ζ]
    [StandardBorelSpace ζ] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : PMF (ζ × β × Bool)}
    (hmi : condMutualInfoRV (fun p : ζ × β × Bool ↦ p.2.2) (fun p ↦ p.1)
      (fun p ↦ p.2.1) P.toMeasure = 0) {z : ζ} (hsupp0 : ∀ y : β, 0 < jointProb P z y false)
    (hsupp1 : ∀ y : β, 0 < jointProb P z y true) (q : PMF β)
    (hq_pos : ∀ y : β, 0 < (q y).toReal) :
    let hz0 : 0 < latentSelProb P z false := latentSelProb_pos_of_jointProb_pos hsupp0
    let q' : β → ℝ := fun y ↦ reweightedPred P (fun y' ↦ (q y').toReal) z y
    let Z' : ℝ := ∑ y : β, q' y
    (∑ y : β, condTargetGivenLatentSel P y z false *
        Real.log (condTargetGivenLatentSel P y z false / q' y)) =
      ∑ y : β, condTargetGivenLatentSel P y z false *
        Real.log (condTargetGivenLatentSel P y z true / (q y).toReal) ∧
    (0 < Z' ∧
      klDiv (condTargetGivenLatentSelPMF P z false hz0).toMeasure
          (reweightedPredNormPMF hsupp0 hsupp1 hq_pos).toMeasure =
        ENNReal.ofReal ((∑ y : β, condTargetGivenLatentSel P y z false *
          Real.log (condTargetGivenLatentSel P y z true / (q y).toReal)) + Real.log Z')) := by
  intro hz0 q' Z'
  have hz1 := latentSelProb_pos_of_jointProb_pos hsupp1
  have ht0 := selProb_pos_of_latentSelProb_pos hz0
  have ht1 := selProb_pos_of_latentSelProb_pos hz1
  have hy0_pos := fun y ↦ targetSelProb_pos_of_jointProb_pos (hsupp0 y)
  have hy1_pos := fun y ↦ targetSelProb_pos_of_jointProb_pos (hsupp1 y)
  have hq'_pos := fun y ↦ reweightedPred_pos_of_jointProb_pos hsupp0 hsupp1 hq_pos y
  have hZ'_pos : 0 < Z' := lt_of_lt_of_le (hq'_pos (Classical.arbitrary β))
    (Finset.single_le_sum (fun y _ ↦ (hq'_pos y).le) (Finset.mem_univ _))
  have hratio (y : β) : condTargetGivenLatentSel P y z false / q' y =
      condTargetGivenLatentSel P y z true / (q y).toReal := by
    have hne : condLatentGivenSel P z false ≠ 0 ∧ condLatentGivenSel P z true ≠ 0 ∧
        condTargetGivenSel P y false ≠ 0 ∧ condTargetGivenSel P y true ≠ 0 := by
      simp only [condLatentGivenSel_def, condTargetGivenSel_def]
      exact ⟨div_ne_zero hz0.ne' ht0.ne', div_ne_zero hz1.ne' ht1.ne',
        div_ne_zero (hy0_pos y).ne' ht0.ne', div_ne_zero (hy1_pos y).ne' ht1.ne'⟩
    have hq'_eq : q' y = (q y).toReal * ((condTargetGivenSel P y false /
        condTargetGivenSel P y true) *
        (condLatentGivenSel P z true / condLatentGivenSel P z false)) := by
      dsimp only [q']; rw [reweightedPred_def, inv_div]; ring
    rw [appendix_b8_prior_shift_bayes_eq hmi hz0 hz1 (hy1_pos y), hq'_eq]
    field_simp [(hq_pos y).ne', hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]
  have hlit : (∑ y : β, condTargetGivenLatentSel P y z false *
      Real.log (condTargetGivenLatentSel P y z false / q' y)) =
      ∑ y : β, condTargetGivenLatentSel P y z false *
        Real.log (condTargetGivenLatentSel P y z true / (q y).toReal) :=
    Finset.sum_congr rfl fun y _ ↦ by rw [hratio y]
  refine ⟨hlit, hZ'_pos, ?_⟩
  let q'Norm := reweightedPredNormPMF hsupp0 hsupp1 hq_pos
  have hfull : ∀ y : β, q'Norm.toMeasure {y} ≠ 0 := fun y ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
    exact ENNReal.ofReal_ne_zero_iff.mpr (div_pos (hq'_pos y) hZ'_pos)
  have hp_real (y : β) : (condTargetGivenLatentSelPMF P z false hz0).toMeasure.real {y} =
      condTargetGivenLatentSel P y z false := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      condTargetGivenLatentSelPMF_apply,
      ENNReal.toReal_ofReal (condTargetGivenLatentSel_nonneg _ _ _ _)]
  have hq'_real (y : β) : q'Norm.toMeasure.real {y} = q' y / Z' := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
    exact ENNReal.toReal_ofReal (div_pos (hq'_pos y) hZ'_pos).le
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hfull, probReal_univ, probReal_univ,
    add_sub_cancel_right]; congr 1
  have hterm (y : β) : (condTargetGivenLatentSelPMF P z false hz0).toMeasure.real {y} *
      Real.log ((condTargetGivenLatentSelPMF P z false hz0).toMeasure.real {y} /
        q'Norm.toMeasure.real {y}) = condTargetGivenLatentSel P y z false *
      (Real.log (condTargetGivenLatentSel P y z false / q' y) + Real.log Z') := by
    have hp_pos : 0 < condTargetGivenLatentSel P y z false := by
      rw [condTargetGivenLatentSel_def]; exact div_pos (hsupp0 y) hz0
    rw [hp_real y, hq'_real y, show condTargetGivenLatentSel P y z false / (q' y / Z') =
        (condTargetGivenLatentSel P y z false / q' y) * Z' by
          field_simp [(hq'_pos y).ne', hZ'_pos.ne'],
      Real.log_mul (div_pos hp_pos (hq'_pos y)).ne' hZ'_pos.ne']
  simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hlit,
    sum_condTargetGivenLatentSel hz0, one_mul]

end CounterexampleAndRepairs

end PriorShift

/-! ### Relations between regularization criteria -/

section CriteriaRelations

variable {Ω α β γ ε ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace ε] [MeasurableSpace ζ]

private lemma mutualInfoRV_comp_snd_swap {E : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hE : AEMeasurable E P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) :
    mutualInfoRV E (fun ω ↦ (Y ω, Z ω)) P = mutualInfoRV E (fun ω ↦ (Z ω, Y ω)) P :=
  le_antisymm
    (by simpa [Function.comp_def] using
      mutualInfoRV_comp_le hE (hZ.prodMk hY) measurable_id measurable_swap)
    (by simpa [Function.comp_def] using
      mutualInfoRV_comp_le hE (hY.prodMk hZ) measurable_id measurable_swap)

private lemma condMutualInfoRV_congr_measure [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    {P₁ P₂ : Measure Ω} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂] (h : P₁ = P₂) :
    condMutualInfoRV X Y Z P₁ = condMutualInfoRV X Y Z P₂ := by subst h; rfl

/-- **Chain-rule identity relating criteria**:
`I(E; Z | Y) + I(E; Y) = I(Y; E | Z) + I(E; Z)`. -/
theorem criteria_relation_eq [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace ε] [Nonempty ε]
    [StandardBorelSpace ζ] [Nonempty ζ] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β}
    {E : Ω → ε} {Z : Ω → ζ} (hY : AEMeasurable Y P) (hE : AEMeasurable E P)
    (hZ : AEMeasurable Z P) :
    condMutualInfoRV E Z Y P + mutualInfoRV E Y P =
      condMutualInfoRV Y E Z P + mutualInfoRV E Z P := by
  have h1 := mutualInfoRV_prod_right_eq_add hE hZ hY
  have h2 := mutualInfoRV_prod_right_eq_add hE hY hZ
  rw [mutualInfoRV_comp_snd_swap hE hY hZ, h1] at h2
  rw [add_comm (condMutualInfoRV E Z Y P), h2, condMutualInfoRV_comm hE hY hZ, add_comm]

/-- When `I(E; Y) = 0`, separation vanishes iff sufficiency and independence both vanish. -/
theorem criteria_relation_indep_of_mutualInfo_eq_zero [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace ε] [Nonempty ε] [StandardBorelSpace ζ] [Nonempty ζ] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → β} {E : Ω → ε} {Z : Ω → ζ} (hY : AEMeasurable Y P)
    (hE : AEMeasurable E P) (hZ : AEMeasurable Z P) (h0 : mutualInfoRV E Y P = 0) :
    condMutualInfoRV E Z Y P = 0 ↔ condMutualInfoRV Y E Z P = 0 ∧ mutualInfoRV E Z P = 0 := by
  have heq := criteria_relation_eq hY hE hZ
  rw [h0, add_zero] at heq; rw [heq, add_eq_zero]

/-- When `Y ⟂ᵢ[P] E`, separation vanishes iff sufficiency and independence both vanish. -/
theorem criteria_relation_indep [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace ε]
    [Nonempty ε] [StandardBorelSpace ζ] [Nonempty ζ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {E : Ω → ε} {Z : Ω → ζ} (hY : AEMeasurable Y P) (hE : AEMeasurable E P)
    (hZ : AEMeasurable Z P) (hYE : Y ⟂ᵢ[P] E) :
    condMutualInfoRV E Z Y P = 0 ↔ condMutualInfoRV Y E Z P = 0 ∧ mutualInfoRV E Z P = 0 :=
  criteria_relation_indep_of_mutualInfo_eq_zero hY hE hZ
    ((mutualInfoRV_eq_zero_iff_indepFun hE hY).mpr hYE.symm)

/-- **Sufficiency–independence tradeoff inequality**: `I(E; Y) ≤ I(Y; E | Z) + I(E; Z)`. -/
theorem criteria_relation_tradeoff [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace ε]
    [Nonempty ε] [StandardBorelSpace ζ] [Nonempty ζ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {E : Ω → ε} {Z : Ω → ζ} (hY : AEMeasurable Y P) (hE : AEMeasurable E P)
    (hZ : AEMeasurable Z P) :
    mutualInfoRV E Y P ≤ condMutualInfoRV Y E Z P + mutualInfoRV E Z P := by
  rw [← criteria_relation_eq hY hE hZ]; exact le_add_self

/-- When `I(E; Y) > 0`, sufficiency (`I(Y; E | Z) = 0`) and independence (`I(E; Z) = 0`) are
mutually exclusive. -/
theorem criteria_relation_incompatible_of_pos [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace ε] [Nonempty ε] [StandardBorelSpace ζ] [Nonempty ζ] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → β} {E : Ω → ε} {Z : Ω → ζ} (hY : AEMeasurable Y P)
    (hE : AEMeasurable E P) (hZ : AEMeasurable Z P) (hpos : 0 < mutualInfoRV E Y P) :
    ¬ (condMutualInfoRV Y E Z P = 0 ∧ mutualInfoRV E Z P = 0) := by
  rintro ⟨hsuff, hindep⟩
  have hle := criteria_relation_tradeoff hY hE hZ
  rw [hsuff, hindep, add_zero] at hle; exact not_lt_of_ge hle hpos

private lemma encMeasure_train_eq_zero_of_measure_zero {T : Ω → Bool} {P : Measure Ω}
    {X : Ω → α} (hX : Measurable X) (qZX : Kernel α ζ) (hT0 : P (T ⁻¹' {true}) = 0) :
    encMeasure (trainMeasure T P) X hX qZX = 0 := by
  rw [encMeasure_def, trainMeasure_def, cond_eq_zero_of_meas_eq_zero hT0,
    Measure.compProd_zero_left]

/-- Exact relation among `sepReg`, `suffReg`, and `indepReg`:
`sepReg + I_{t=1}(E; Y) = suffReg + indepReg`. -/
theorem sepReg_add_mutualInfoRV_eq_suffReg_add_indepReg [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace ε] [Nonempty ε] [StandardBorelSpace ζ] [Nonempty ζ] {P : Measure Ω}
    [IsFiniteMeasure P] (X : Ω → α) (hX : Measurable X) {Y : Ω → β} {E : Ω → ε}
    (hY : AEMeasurable Y P) (hE : AEMeasurable E P) (T : Ω → Bool) (qZX : Kernel α ζ)
    [IsMarkovKernel qZX] :
    sepReg X hX Y E T P qZX + mutualInfoRV E Y (trainMeasure T P) =
      suffReg X hX Y E T P qZX + indepReg X hX E T P qZX := by
  by_cases hT0 : P (T ⁻¹' {true}) = 0
  · have htr : trainMeasure T P = 0 := by rw [trainMeasure_def, cond_eq_zero_of_meas_eq_zero hT0]
    have hPe := encMeasure_train_eq_zero_of_measure_zero hX qZX hT0
    rw [sepReg_def, suffReg_def, indepReg_def,
      (condMutualInfoRV_congr_measure _ _ _ hPe).trans (condMutualInfoRV_zero_measure _ _ _),
      (condMutualInfoRV_congr_measure _ _ _ hPe).trans (condMutualInfoRV_zero_measure _ _ _),
      show mutualInfoRV (E ∘ Prod.fst) Prod.snd (encMeasure (trainMeasure T P) X hX qZX) = 0 by
        rw [mutualInfoRV_def, hPe]; simp,
      show mutualInfoRV E Y (trainMeasure T P) = 0 by rw [mutualInfoRV_def, htr]; simp]
  · have hprob_tr := isProbabilityMeasure_trainMeasure hT0
    let Pe := encMeasure (trainMeasure T P) X hX qZX
    have hqmp := quasiMeasurePreserving_fst_encMeasure (trainMeasure T P) X hX qZX
    have hac : trainMeasure T P ≪ P := by rw [trainMeasure_def]; exact cond_absolutelyContinuous
    have hY_tr : AEMeasurable Y (trainMeasure T P) := hY.mono_ac hac
    have hE_tr : AEMeasurable E (trainMeasure T P) := hE.mono_ac hac
    have heq := criteria_relation_eq (hY_tr.comp_quasiMeasurePreserving hqmp)
      (hE_tr.comp_quasiMeasurePreserving hqmp) measurable_snd.aemeasurable
    have hmi : mutualInfoRV (E ∘ Prod.fst) (Y ∘ Prod.fst) Pe =
        mutualInfoRV E Y (trainMeasure T P) := by
      have hfst : Pe.map Prod.fst = trainMeasure T P :=
        fst_encMeasure (trainMeasure T P) X hX qZX
      rw [mutualInfoRV_def, mutualInfoRV_def,
        show Pe.map (fun p : Ω × ζ ↦ ((E ∘ Prod.fst) p, (Y ∘ Prod.fst) p)) =
            (trainMeasure T P).map (fun ω ↦ (E ω, Y ω)) by
          change Pe.map ((fun ω ↦ (E ω, Y ω)) ∘ Prod.fst) = _
          rw [← hfst] at hE_tr hY_tr
          rw [← AEMeasurable.map_map_of_aemeasurable (hE_tr.prodMk hY_tr)
            measurable_fst.aemeasurable, hfst]]
    rw [sepReg_def, suffReg_def, indepReg_def]; exact hmi ▸ heq

/-- When `Y ⟂ᵢ[trainMeasure T P] E`, `sepReg = 0` iff `suffReg = 0 ∧ indepReg = 0`. -/
theorem sepReg_eq_zero_iff_suffReg_and_indepReg_of_indepFun [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace ε] [Nonempty ε] [StandardBorelSpace ζ] [Nonempty ζ] {P : Measure Ω}
    [IsFiniteMeasure P] (X : Ω → α) (hX : Measurable X) {Y : Ω → β} {E : Ω → ε}
    (hY : AEMeasurable Y P) (hE : AEMeasurable E P) (T : Ω → Bool) (qZX : Kernel α ζ)
    [IsMarkovKernel qZX] (hT : P (T ⁻¹' {true}) ≠ 0) (hYE : Y ⟂ᵢ[trainMeasure T P] E) :
    sepReg X hX Y E T P qZX = 0 ↔
      suffReg X hX Y E T P qZX = 0 ∧ indepReg X hX E T P qZX = 0 := by
  have hprob_tr := isProbabilityMeasure_trainMeasure hT
  have hac : trainMeasure T P ≪ P := by rw [trainMeasure_def]; exact cond_absolutelyContinuous
  have hmi0 : mutualInfoRV E Y (trainMeasure T P) = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun (hE.mono_ac hac) (hY.mono_ac hac)).mpr hYE.symm
  have heq := sepReg_add_mutualInfoRV_eq_suffReg_add_indepReg X hX hY hE T qZX
  rw [hmi0, add_zero] at heq; rw [heq, add_eq_zero]

/-- Regularizer tradeoff bound on the training distribution: `I_{t=1}(E; Y) ≤ suffReg + indepReg`.
-/
theorem mutualInfoRV_le_suffReg_add_indepReg [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace ε] [Nonempty ε] [StandardBorelSpace ζ] [Nonempty ζ] {P : Measure Ω}
    [IsFiniteMeasure P] (X : Ω → α) (hX : Measurable X) {Y : Ω → β} {E : Ω → ε}
    (hY : AEMeasurable Y P) (hE : AEMeasurable E P) (T : Ω → Bool) (qZX : Kernel α ζ)
    [IsMarkovKernel qZX] :
    mutualInfoRV E Y (trainMeasure T P) ≤ suffReg X hX Y E T P qZX + indepReg X hX E T P qZX := by
  rw [← sepReg_add_mutualInfoRV_eq_suffReg_add_indepReg X hX hY hE T qZX]; exact le_add_self

/-- When `I_{t=1}(E; Y) > 0`, `suffReg = 0` and `indepReg = 0` cannot hold simultaneously. -/
theorem not_suffReg_and_indepReg_of_pos [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace ε]
    [Nonempty ε] [StandardBorelSpace ζ] [Nonempty ζ] {P : Measure Ω} [IsFiniteMeasure P]
    (X : Ω → α) (hX : Measurable X) {Y : Ω → β} {E : Ω → ε} (hY : AEMeasurable Y P)
    (hE : AEMeasurable E P) (T : Ω → Bool) (qZX : Kernel α ζ) [IsMarkovKernel qZX]
    (hpos : 0 < mutualInfoRV E Y (trainMeasure T P)) :
    ¬ (suffReg X hX Y E T P qZX = 0 ∧ indepReg X hX E T P qZX = 0) := by
  rintro ⟨hs, hi⟩
  have hle := mutualInfoRV_le_suffReg_add_indepReg X hX hY hE T qZX
  rw [hs, hi, add_zero] at hle; exact not_lt_of_ge hle hpos

end CriteriaRelations

/-! ### Direct optimization and sufficient-statistic invariance -/

section SufficientStatistic

variable {Ω α α' β ε ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace α']
  [MeasurableSpace β] [MeasurableSpace ε] [MeasurableSpace ζ]

/-- If `Xhat = g ∘ X` for measurable `g`, then `I(Xhat; (Y, E) | X) = 0`. -/
theorem condMutualInfoRV_comp_given_orig_eq_zero [StandardBorelSpace α'] [Nonempty α']
    [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace ε] [Nonempty ε] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → α} {Xhat : Ω → α'} {Y : Ω → β} {E : Ω → ε}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hE : AEMeasurable E P) {g : α → α'}
    (hg : Measurable g) (hXhat : Xhat = g ∘ X) :
    condMutualInfoRV Xhat (fun ω ↦ (Y ω, E ω)) X P = 0 := by
  subst hXhat
  have h0 := condMutualInfoRV_eq_zero_of_indepFun_of_comp (hY.prodMk hE) hX aemeasurable_const
    (hg.comp measurable_fst) (indepFun_const_left () _)
  change condMutualInfoRV (fun ω ↦ (Y ω, E ω)) (g ∘ X) X P = 0 at h0
  rwa [condMutualInfoRV_comm (hY.prodMk hE) (hg.comp_aemeasurable hX) hX] at h0

private lemma sufficient_stat_zero_projections [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace α'] [Nonempty α'] [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace ε] [Nonempty ε] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α}
    {Xhat : Ω → α'} {Y : Ω → β} {E : Ω → ε} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hE : AEMeasurable E P) {g : α → α'} (hg : Measurable g) (hXhat : Xhat = g ∘ X)
    (hind : condMutualInfoRV X (fun ω ↦ (Y ω, E ω)) Xhat P = 0) :
    condMutualInfoRV X Y Xhat P = 0 ∧ condMutualInfoRV X E (fun ω ↦ (Y ω, Xhat ω)) P = 0 ∧
      condMutualInfoRV Xhat Y X P = 0 ∧ condMutualInfoRV Xhat E (fun ω ↦ (Y ω, X ω)) P = 0 := by
  have hXhat_m : AEMeasurable Xhat P := hXhat ▸ hg.comp_aemeasurable hX
  rw [condMutualInfoRV_prod_right_eq_add hX hY hE hXhat_m, add_eq_zero] at hind
  have hstat := condMutualInfoRV_comp_given_orig_eq_zero hX hY hE hg hXhat
  rw [condMutualInfoRV_prod_right_eq_add hXhat_m hY hE hX, add_eq_zero] at hstat
  exact ⟨hind.1, hind.2, hstat.1, hstat.2⟩

/-- Sufficient-statistic invariance of mutual information with target `Y`:
`I(X; Y) = I(Xhat; Y)`. -/
theorem mutualInfoRV_eq_of_sufficient_stat_target [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace α'] [Nonempty α'] [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace ε] [Nonempty ε] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α}
    {Xhat : Ω → α'} {Y : Ω → β} {E : Ω → ε} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hE : AEMeasurable E P) {g : α → α'} (hg : Measurable g) (hXhat : Xhat = g ∘ X)
    (hind : condMutualInfoRV X (fun ω ↦ (Y ω, E ω)) Xhat P = 0) :
    mutualInfoRV X Y P = mutualInfoRV Xhat Y P := by
  have hXhat_m : AEMeasurable Xhat P := hXhat ▸ hg.comp_aemeasurable hX
  obtain ⟨hXYXh, _, hXhYX, _⟩ := sufficient_stat_zero_projections hX hY hE hg hXhat hind
  have hL := mutualInfoRV_prod_left_eq_add hXhat_m hY hX
  have hR := mutualInfoRV_prod_left_eq_add hX hY hXhat_m
  rw [hXhYX, add_zero] at hL; rw [hXYXh, add_zero] at hR; rw [← hL, ← hR]
  exact mutualInfoRV_comp_fst_swap hXhat_m hX hY

/-- Sufficient-statistic invariance of mutual information with environment `E`:
`I(X; E) = I(Xhat; E)`. -/
theorem mutualInfoRV_eq_of_sufficient_stat_env [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace α'] [Nonempty α'] [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace ε] [Nonempty ε] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α}
    {Xhat : Ω → α'} {Y : Ω → β} {E : Ω → ε} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hE : AEMeasurable E P) {g : α → α'} (hg : Measurable g) (hXhat : Xhat = g ∘ X)
    (hind : condMutualInfoRV X (fun ω ↦ (Y ω, E ω)) Xhat P = 0) :
    mutualInfoRV X E P = mutualInfoRV Xhat E P := by
  rw [condMutualInfoRV_comp_snd_swap hX hY hE (hXhat ▸ hg.comp_aemeasurable hX)] at hind
  exact mutualInfoRV_eq_of_sufficient_stat_target hX hE hY hg hXhat hind

/-- Sufficient-statistic invariance of `I(X; E | Y) = I(Xhat; E | Y)`. -/
theorem condMutualInfoRV_eq_of_sufficient_stat_target [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace α'] [Nonempty α'] [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace ε] [Nonempty ε] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α}
    {Xhat : Ω → α'} {Y : Ω → β} {E : Ω → ε} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hE : AEMeasurable E P) {g : α → α'} (hg : Measurable g) (hXhat : Xhat = g ∘ X)
    (hind : condMutualInfoRV X (fun ω ↦ (Y ω, E ω)) Xhat P = 0) :
    condMutualInfoRV X E Y P = condMutualInfoRV Xhat E Y P := by
  have hXhat_m : AEMeasurable Xhat P := hXhat ▸ hg.comp_aemeasurable hX
  obtain ⟨_, h1, _, h2⟩ := sufficient_stat_zero_projections hX hY hE hg hXhat hind
  have h1' : condMutualInfoRV E X (fun ω ↦ (Xhat ω, Y ω)) P = 0 := by
    rwa [condMutualInfoRV_comm hE hX (hXhat_m.prodMk hY),
      condMutualInfoRV_cond_swap hX hE hXhat_m hY]
  have h2' : condMutualInfoRV E Xhat (fun ω ↦ (X ω, Y ω)) P = 0 := by
    rwa [condMutualInfoRV_comm hE hXhat_m (hX.prodMk hY),
      condMutualInfoRV_cond_swap hXhat_m hE hX hY]
  rw [condMutualInfoRV_comm hX hE hY, condMutualInfoRV_comm hXhat_m hE hY]
  exact condMutualInfoRV_eq_of_condMutualInfoRV_eq_zero hE hXhat_m hX hY h1' h2'

/-- Sufficient-statistic invariance of `I(X; Y | E) = I(Xhat; Y | E)`. -/
theorem condMutualInfoRV_eq_of_sufficient_stat_env [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace α'] [Nonempty α'] [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace ε] [Nonempty ε] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α}
    {Xhat : Ω → α'} {Y : Ω → β} {E : Ω → ε} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hE : AEMeasurable E P) {g : α → α'} (hg : Measurable g) (hXhat : Xhat = g ∘ X)
    (hind : condMutualInfoRV X (fun ω ↦ (Y ω, E ω)) Xhat P = 0) :
    condMutualInfoRV X Y E P = condMutualInfoRV Xhat Y E P := by
  rw [condMutualInfoRV_comp_snd_swap hX hY hE (hXhat ▸ hg.comp_aemeasurable hX)] at hind
  exact condMutualInfoRV_eq_of_sufficient_stat_target hX hE hY hg hXhat hind

/-- Sufficient-statistic invariance of `I(Y; E | X) = I(Y; E | Xhat)`, proved directly via
conditional-distribution factoring without requiring finiteness of mutual information. -/
theorem condMutualInfoRV_target_env_eq_of_sufficient_stat [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace ε] [Nonempty ε] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → α} {Xhat : Ω → α'} {Y : Ω → β} {E : Ω → ε}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hE : AEMeasurable E P) {g : α → α'}
    (hg : Measurable g) (hXhat : Xhat = g ∘ X)
    (hind : condMutualInfoRV X (fun ω ↦ (Y ω, E ω)) Xhat P = 0) :
    condMutualInfoRV Y E X P = condMutualInfoRV Y E Xhat P := by
  subst hXhat
  let Xhat : Ω → α' := g ∘ X
  have hXhat : AEMeasurable Xhat P := hg.comp_aemeasurable hX
  let κ : Kernel α' (β × ε) := condDistrib (fun ω ↦ (Y ω, E ω)) Xhat P
  have hzero := (condMutualInfoRV_eq_zero_iff_map_eq hX (hY.prodMk hE) hXhat).mp hind
  have hcomp : P.map (fun ω ↦ (X ω, (Y ω, E ω))) = (P.map X) ⊗ₘ (κ.comap g hg) := by
    ext s hs
    let t : Set (α' × (α × (β × ε))) := {q | (q.2.1, q.2.2) ∈ s}
    have ht : MeasurableSet t :=
      hs.preimage ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
    have hdis := congrArg (fun m : Measure (α' × (α × (β × ε))) ↦ m t) hzero
    change P.map (fun ω ↦ (Xhat ω, (X ω, (Y ω, E ω)))) t =
      ((P.map Xhat) ⊗ₘ (condDistrib X Xhat P ×ₖ κ)) t at hdis
    rw [Measure.compProd_apply ht] at hdis
    have hprod_eval (xhat : α') : (condDistrib X Xhat P ×ₖ κ) xhat (Prod.mk xhat ⁻¹' t) =
        ∫⁻ x : α, κ xhat {p | (x, p) ∈ s} ∂(condDistrib X Xhat P xhat) := by
      rw [Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left ht)]; rfl
    have hmeas_int : Measurable fun p : α' × α ↦ κ p.1 {p' : β × ε | (p.2, p') ∈ s} :=
      (κ.comap Prod.fst measurable_fst).measurable_kernel_prodMk_left
        (hs.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hlhs : P.map (fun ω ↦ (X ω, (Y ω, E ω))) s =
        ∫⁻ ω, κ (Xhat ω) {p | (X ω, p) ∈ s} ∂P := by
      rw [Measure.map_apply_of_aemeasurable (hX.prodMk (hY.prodMk hE)) hs]
      change P ((fun ω ↦ (Xhat ω, (X ω, (Y ω, E ω)))) ⁻¹' t) = _
      rw [← Measure.map_apply_of_aemeasurable (hXhat.prodMk (hX.prodMk (hY.prodMk hE))) ht, hdis]
      simp_rw [hprod_eval]
      rw [← Measure.lintegral_compProd hmeas_int, compProd_map_condDistrib hXhat hX,
        lintegral_map' hmeas_int.aemeasurable (hXhat.prodMk hX)]
    have hrhs : ((P.map X) ⊗ₘ (κ.comap g hg)) s = ∫⁻ ω, κ (g (X ω)) {p | (X ω, p) ∈ s} ∂P := by
      rw [Measure.compProd_apply hs,
        lintegral_map' (Kernel.measurable_kernel_prodMk_left hs).aemeasurable hX]
      exact lintegral_congr fun ω ↦ by rw [Kernel.comap_apply]; rfl
    rw [hlhs, hrhs]; rfl
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd hX (hY.prodMk hE) hcomp
  rw [condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hY hE hX,
    condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hY hE hXhat,
    show P.map Xhat = (P.map X).map g from
      (AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hX).symm,
    lintegral_map measurable_sampleCondMutualInfo hg]
  exact lintegral_congr_ae (hcd.mono fun x hx ↦ by
    dsimp only; rw [sampleCondMutualInfo_def, sampleCondMutualInfo_def, hx, Kernel.comap_apply])

/-- Factoring `qZX = qZhat.comap g hg` commutes with `encMeasure`. -/
theorem encMeasure_comap (P : Measure Ω) {X : Ω → α} (hX : Measurable X) {g : α → α'}
    (hg : Measurable g) (qZhat : Kernel α' ζ) :
    encMeasure P X hX (qZhat.comap g hg) = encMeasure P (g ∘ X) (hg.comp hX) qZhat := by
  rw [encMeasure_def, encMeasure_def,
    show (qZhat.comap g hg).comap X hX = qZhat.comap (g ∘ X) (hg.comp hX) by
      ext ω s hs; simp [Kernel.comap_apply]]

/-- Factoring `qZX = qZhat.comap g hg` leaves `indepReg` unchanged under `X ↦ g ∘ X`. -/
theorem indepReg_comap (X : Ω → α) (hX : Measurable X) {g : α → α'} (hg : Measurable g)
    (E : Ω → ε) (T : Ω → Bool) (P : Measure Ω) (qZhat : Kernel α' ζ) :
    indepReg X hX E T P (qZhat.comap g hg) = indepReg (g ∘ X) (hg.comp hX) E T P qZhat := by
  rw [indepReg_def, indepReg_def, encMeasure_comap]

/-- Factoring `qZX = qZhat.comap g hg` leaves `suffReg` unchanged under `X ↦ g ∘ X`. -/
theorem suffReg_comap [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace ε] [Nonempty ε]
    (X : Ω → α) (hX : Measurable X) {g : α → α'} (hg : Measurable g) (Y : Ω → β) (E : Ω → ε)
    (T : Ω → Bool) (P : Measure Ω) (qZhat : Kernel α' ζ) [IsMarkovKernel qZhat] :
    suffReg X hX Y E T P (qZhat.comap g hg) = suffReg (g ∘ X) (hg.comp hX) Y E T P qZhat := by
  rw [suffReg_def, suffReg_def]
  exact condMutualInfoRV_congr_measure _ _ _ (encMeasure_comap _ hX hg qZhat)

/-- Factoring `qZX = qZhat.comap g hg` leaves `sepReg` unchanged under `X ↦ g ∘ X`. -/
theorem sepReg_comap [StandardBorelSpace ε] [Nonempty ε] [StandardBorelSpace ζ] [Nonempty ζ]
    (X : Ω → α) (hX : Measurable X) {g : α → α'} (hg : Measurable g) (Y : Ω → β) (E : Ω → ε)
    (T : Ω → Bool) (P : Measure Ω) (qZhat : Kernel α' ζ) [IsMarkovKernel qZhat] :
    sepReg X hX Y E T P (qZhat.comap g hg) = sepReg (g ∘ X) (hg.comp hX) Y E T P qZhat := by
  rw [sepReg_def, sepReg_def]
  exact condMutualInfoRV_congr_measure _ _ _ (encMeasure_comap _ hX hg qZhat)

private lemma condMutualInfoRV_orig_latent_given_comp_eq_zero [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace ζ] [Nonempty ζ] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α}
    (hX : Measurable X) {g : α → α'} (hg : Measurable g) (qZhat : Kernel α' ζ)
    [IsMarkovKernel qZhat] :
    condMutualInfoRV (X ∘ Prod.fst) Prod.snd ((g ∘ X) ∘ Prod.fst)
      (encMeasure μ (g ∘ X) (hg.comp hX) qZhat) = 0 := by
  let Xhat : Ω → α' := g ∘ X
  let hXhat : Measurable Xhat := hg.comp hX
  let Pe := encMeasure μ Xhat hXhat qZhat
  have hPe_fst : Pe.fst = μ := fst_encMeasure μ Xhat hXhat qZhat
  have hqmp := quasiMeasurePreserving_fst_encMeasure μ Xhat hXhat qZhat
  have hX_pe : AEMeasurable (X ∘ Prod.fst) Pe := hX.aemeasurable.comp_quasiMeasurePreserving hqmp
  have hXh_pe : AEMeasurable (Xhat ∘ Prod.fst) Pe :=
    hXhat.aemeasurable.comp_quasiMeasurePreserving hqmp
  refine (condMutualInfoRV_eq_zero_iff_map_eq hX_pe measurable_snd.aemeasurable hXh_pe).mpr ?_
  have hmap_fst : Pe.map (Xhat ∘ Prod.fst) = μ.map Xhat := by
    rw [← Measure.map_map hXhat measurable_fst]; change Pe.fst.map Xhat = _; rw [hPe_fst]
  have hcd_Z : condDistrib Prod.snd (Xhat ∘ Prod.fst) Pe =ᵐ[μ.map Xhat] qZhat := by
    rw [← hmap_fst]; refine condDistrib_ae_eq_of_measure_eq_compProd hXh_pe
      measurable_snd.aemeasurable (hmap_fst ▸ map_features_latent_encMeasure μ Xhat hXhat qZhat)
  have hcd_X : condDistrib (X ∘ Prod.fst) (Xhat ∘ Prod.fst) Pe =ᵐ[μ.map Xhat]
      condDistrib X Xhat μ := by
    rw [← hmap_fst]; refine condDistrib_ae_eq_of_measure_eq_compProd hXh_pe hX_pe ?_
    change Pe.map ((fun ω ↦ (Xhat ω, X ω)) ∘ Prod.fst) = _
    rw [hmap_fst, ← Measure.map_map (hXhat.prodMk hX) measurable_fst]
    change Pe.fst.map (fun ω ↦ (Xhat ω, X ω)) = _; rw [hPe_fst]
    exact (compProd_map_condDistrib hXhat.aemeasurable hX.aemeasurable).symm
  have hprod_ae : condDistrib (X ∘ Prod.fst) (Xhat ∘ Prod.fst) Pe ×ₖ
      condDistrib Prod.snd (Xhat ∘ Prod.fst) Pe =ᵐ[μ.map Xhat] condDistrib X Xhat μ ×ₖ qZhat := by
    filter_upwards [hcd_X, hcd_Z] with xhat hx hz; rw [Kernel.prod_apply, Kernel.prod_apply, hx, hz]
  rw [hmap_fst, Measure.compProd_congr hprod_ae]
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply hs]
  have hmeas_int : Measurable fun p : α' × α ↦ qZhat p.1 {z : ζ | (p.1, (p.2, z)) ∈ s} :=
    (qZhat.comap Prod.fst measurable_fst).measurable_kernel_prodMk_left
      (hs.preimage ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  rw [show Pe ((fun p : Ω × ζ ↦ ((Xhat ∘ Prod.fst) p, ((X ∘ Prod.fst) p, p.2))) ⁻¹' s) =
      ∫⁻ ω, qZhat (Xhat ω) {z | (Xhat ω, (X ω, z)) ∈ s} ∂μ by
    change encMeasure μ Xhat hXhat qZhat _ = _
    rw [encMeasure_def, Measure.compProd_apply (hs.preimage (by fun_prop))]
    exact lintegral_congr fun ω ↦ by rw [Kernel.comap_apply]; rfl]
  have hstep (xhat : α') : (condDistrib X Xhat μ ×ₖ qZhat) xhat (Prod.mk xhat ⁻¹' s) =
      ∫⁻ x : α, qZhat xhat {z | (xhat, (x, z)) ∈ s} ∂(condDistrib X Xhat μ xhat) := by
    rw [Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left hs)]; rfl
  simp_rw [hstep]
  rw [← Measure.lintegral_compProd hmeas_int, compProd_map_condDistrib hXhat.aemeasurable
    hX.aemeasurable, lintegral_map hmeas_int (hXhat.prodMk hX)]

/-- Factoring `qZX = qZhat.comap g hg` leaves `ibReg` unchanged under `X ↦ g ∘ X`. -/
theorem ibReg_comap [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace α'] [Nonempty α']
    [StandardBorelSpace ζ] [Nonempty ζ] (X : Ω → α) (hX : Measurable X) {g : α → α'}
    (hg : Measurable g) (T : Ω → Bool) (P : Measure Ω) [IsFiniteMeasure P]
    (qZhat : Kernel α' ζ) [IsMarkovKernel qZhat] :
    ibReg X hX T P (qZhat.comap g hg) = ibReg (g ∘ X) (hg.comp hX) T P qZhat := by
  rw [ibReg_def, ibReg_def, encMeasure_comap]
  by_cases hT0 : P (T ⁻¹' {true}) = 0
  · rw [encMeasure_train_eq_zero_of_measure_zero (hg.comp hX) qZhat hT0]; simp [mutualInfoRV_def]
  · have hprob_tr := isProbabilityMeasure_trainMeasure hT0
    let Xhat : Ω → α' := g ∘ X; let hXhat : Measurable Xhat := hg.comp hX
    let Pe := encMeasure (trainMeasure T P) Xhat hXhat qZhat
    have hqmp := quasiMeasurePreserving_fst_encMeasure (trainMeasure T P) Xhat hXhat qZhat
    have hX_pe : AEMeasurable (X ∘ Prod.fst) Pe := hX.aemeasurable.comp_quasiMeasurePreserving hqmp
    have hXh_pe : AEMeasurable (Xhat ∘ Prod.fst) Pe :=
      hXhat.aemeasurable.comp_quasiMeasurePreserving hqmp
    have h1 := condMutualInfoRV_orig_latent_given_comp_eq_zero (μ := trainMeasure T P) hX hg qZhat
    have h2 : condMutualInfoRV (Xhat ∘ Prod.fst) Prod.snd (X ∘ Prod.fst) Pe = 0 := by
      have hconst := condMutualInfoRV_comp_given_orig_eq_zero hX_pe measurable_snd.aemeasurable
        measurable_snd.aemeasurable hg (Xhat := Xhat ∘ Prod.fst) rfl
      rw [condMutualInfoRV_prod_right_eq_add hXh_pe measurable_snd.aemeasurable
        measurable_snd.aemeasurable hX_pe] at hconst
      exact (add_eq_zero.mp hconst).1
    have hL := mutualInfoRV_prod_left_eq_add hXh_pe measurable_snd.aemeasurable hX_pe
    have hR := mutualInfoRV_prod_left_eq_add hX_pe measurable_snd.aemeasurable hXh_pe
    rw [h2, add_zero] at hL; rw [h1, add_zero] at hR
    rw [← hL, ← hR]; exact mutualInfoRV_comp_fst_swap hXh_pe hX_pe measurable_snd.aemeasurable

end SufficientStatistic

end Papers.arxiv_2106_03783
