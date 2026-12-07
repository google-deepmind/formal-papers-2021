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

import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Information-Theoretic Framework Bounds (`arXiv:2106.03783v2`)

This module formalizes Propositions 1 and 2 from Section 2 and the information-loss chain rule and
variational upper bound from Appendix B.5 of Federici, Tomioka, and Forré,
*"An Information-theoretic Approach to Distribution Shifts"* (`arXiv:2106.03783v2`).

## Main declarations

* `Papers.arxiv_2106_03783.condKlDivRV_prod_bool_eq_add`,
  `Papers.arxiv_2106_03783.condKlDivRV_prod_bool_eq_weighted_errors`,
  `Papers.arxiv_2106_03783.prop_ood_error`,
  `Papers.arxiv_2106_03783.toReal_prop_ood_error`,
  `Papers.arxiv_2106_03783.testError_pos_of_condMutualInfoRV_pos_of_trainError_eq_zero`:
  Proposition 1, bounding `trainError + testError` below by `(1 - α)⁻¹ * I(Y; T | X)`.
* `Papers.arxiv_2106_03783.condKlDivRV_inducedModel_le_encLatentKlDiv`,
  `Papers.arxiv_2106_03783.condKlDivRV_inducedModel_deterministic_eq`,
  `Papers.arxiv_2106_03783.encLatentKlDiv_eq_condMutualInfoRV_add_condKlDiv`,
  `Papers.arxiv_2106_03783.trainError_inducedModel_le_decomposition`,
  `Papers.arxiv_2106_03783.testError_inducedModel_le_decomposition`:
  Proposition 2, decomposing predictive KL error into information loss and latent KL error, with
  exact equality for deterministic encoders.
* `Papers.arxiv_2106_03783.condMutualInfoRV_latent_target_given_features`,
  `Papers.arxiv_2106_03783.enc_condMutualInfoRV_add_mutualInfoRV`,
  `Papers.arxiv_2106_03783.condMutualInfoRV_eq_encLatentKlDiv_condDistrib`,
  `Papers.arxiv_2106_03783.condMutualInfoRV_le_encLatentKlDiv`,
  `Papers.arxiv_2106_03783.condMutualInfoRV_eq_iInf_encLatentKlDiv`,
  `Papers.arxiv_2106_03783.iInf_train_condMutualInfoRV_eq_iInf_encLatentKlDiv`:
  Appendix B.5 encoder Markov identity $I(Z; Y \mid X) = 0$, information-loss chain rule, and
  variational upper bound with infimum attainment.

## Source correspondence

* Section 2 & Appendix B.1 (`sections/neurips/framework.tex:57-65`,
  `sections/neurips/appendix.tex:48-77`): Proposition 1 (`prop:ood_error`).
* Section 2 & Appendix B.2 (`sections/neurips/framework.tex:75-80`,
  `sections/neurips/appendix.tex:79-98`): Proposition 2 (`prop:decomposition`).
* Section 2.2 & Appendix B.5 (`sections/neurips/framework.tex:105-109`,
  `sections/neurips/appendix.tex:188-214`): variational information-loss bound (`eq:bounds_info`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_03783

section PrivateHelpers

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma aemeasurable_comp_fst_encMeasure {Ω α β ζ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace ζ]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} (hX : Measurable X)
    (qZX : Kernel α ζ) [IsMarkovKernel qZX] {f : Ω → β} (hf : AEMeasurable f P) :
    AEMeasurable (f ∘ Prod.fst) (encMeasure P X hX qZX) :=
  hf.comp_quasiMeasurePreserving
    (MeasurePreserving.quasiMeasurePreserving
      ⟨measurable_fst, fst_encMeasure P X hX qZX⟩)

private lemma map_assoc_compProd_comap_fst {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [SFinite μ] (κ : Kernel α γ) [IsSFiniteKernel κ]
    (η : Kernel α β) [IsSFiniteKernel η]
    (e : (α × γ) × β ≃ᵐ α × (γ × β))
    (he : ∀ p, e p = (p.1.1, (p.1.2, p.2))) :
    ((μ ⊗ₘ κ) ⊗ₘ (η.comap Prod.fst measurable_fst)).map e = μ ⊗ₘ (κ ×ₖ η) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, Measure.compProd_apply (e.measurable hs),
    Measure.compProd_apply hs]
  have hmeas : Measurable (fun p : α × γ ↦
      (η.comap Prod.fst measurable_fst) p (Prod.mk p ⁻¹' (e ⁻¹' s))) :=
    Kernel.measurable_kernel_prodMk_left (e.measurable hs)
  rw [Measure.lintegral_compProd hmeas]
  refine lintegral_congr fun a ↦ ?_
  rw [Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left hs)]
  refine lintegral_congr fun c ↦ ?_
  rw [Kernel.comap_apply]
  congr 1
  ext y
  simp [he]

private lemma map_swap_compProd_comap_snd {α β ζ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace ζ]
    (ν : Measure ζ) [SFinite ν] (κ : Kernel ζ α) [IsSFiniteKernel κ]
    (η : Kernel ζ β) [IsSFiniteKernel η]
    (e : (α × ζ) × β ≃ᵐ ζ × (α × β))
    (he : ∀ p, e p = (p.1.2, (p.1.1, p.2))) :
    (((ν ⊗ₘ κ).map Prod.swap) ⊗ₘ (η.comap Prod.snd measurable_snd)).map e = ν ⊗ₘ (κ ×ₖ η) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, Measure.compProd_apply (e.measurable hs),
    Measure.compProd_apply hs]
  have hmeas : Measurable (fun p : α × ζ ↦
      (η.comap Prod.snd measurable_snd) p (Prod.mk p ⁻¹' (e ⁻¹' s))) :=
    Kernel.measurable_kernel_prodMk_left (e.measurable hs)
  have hmeas_swap : Measurable (fun p : ζ × α ↦
      (η.comap Prod.snd measurable_snd) p.swap (Prod.mk p.swap ⁻¹' (e ⁻¹' s))) :=
    hmeas.comp measurable_swap
  rw [lintegral_map hmeas measurable_swap, Measure.lintegral_compProd hmeas_swap]
  refine lintegral_congr fun z ↦ ?_
  rw [Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left hs)]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.comap_apply]
  congr 1
  ext y
  simp [he]

private lemma condDistrib_fst_pair {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] {U : Ω → γ} {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    condDistrib X U P =ᵐ[P.map U] Kernel.fst (condDistrib (fun ω ↦ (X ω, Y ω)) U P) := by
  have h := condDistrib_comp (μ := P) hU (hX.prodMk hY) measurable_fst
  rwa [Kernel.fst_eq]

private lemma condDistrib_snd_pair {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] {U : Ω → γ} {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    condDistrib Y U P =ᵐ[P.map U] Kernel.snd (condDistrib (fun ω ↦ (X ω, Y ω)) U P) := by
  have h := condDistrib_comp (μ := P) hU (hX.prodMk hY) measurable_snd
  rwa [Kernel.snd_eq]

private lemma lintegral_bool {f : Bool → ℝ≥0∞} (μ : Measure Bool) :
    ∫⁻ b, f b ∂μ = μ {false} * f false + μ {true} * f true := by
  have hc : ({false} : Set Bool)ᶜ = {true} := by
    ext b
    cases b <;> simp
  rw [← lintegral_add_compl f (measurableSet_singleton false), hc,
    Measure.restrict_singleton, Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ Measurable.of_discrete,
    lintegral_dirac' _ Measurable.of_discrete, smul_eq_mul, smul_eq_mul]

private lemma measure_smul_cond_eq_restrict {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (s : Set Ω) :
    P s • ProbabilityTheory.cond P s = P.restrict s := by
  by_cases h0 : P s = 0
  · rw [h0, zero_smul, Measure.restrict_eq_zero.mpr h0]
  · rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top P s),
      one_smul]

private lemma lintegral_bool_cond_split {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {T : Ω → Bool} (hT : Measurable T) (g : Ω → ℝ≥0∞) :
    ∫⁻ ω, g ω ∂P =
      P (T ⁻¹' {false}) * ∫⁻ ω, g ω ∂(ProbabilityTheory.cond P (T ⁻¹' {false})) +
        P (T ⁻¹' {true}) * ∫⁻ ω, g ω ∂(ProbabilityTheory.cond P (T ⁻¹' {true})) := by
  have hf : MeasurableSet (T ⁻¹' {false}) := hT (measurableSet_singleton false)
  have hc : (T ⁻¹' {false})ᶜ = T ⁻¹' {true} := by
    ext ω
    cases T ω <;> simp
  rw [← lintegral_add_compl g hf, hc, ← measure_smul_cond_eq_restrict P (T ⁻¹' {false}),
    ← measure_smul_cond_eq_restrict P (T ⁻¹' {true}),
    lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]

private lemma trainMeasure_ac {Ω : Type*} [MeasurableSpace Ω] (T : Ω → Bool) (P : Measure Ω) :
    trainMeasure T P ≪ P := by
  rw [trainMeasure_def]
  exact cond_absolutelyContinuous

private lemma testMeasure_ac {Ω : Type*} [MeasurableSpace Ω] (T : Ω → Bool) (P : Measure Ω) :
    testMeasure T P ≪ P := by
  rw [testMeasure_def]
  exact cond_absolutelyContinuous

private lemma condMutualInfoRV_eq_zero_of_eq_zero {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (U : Ω → γ) {P : Measure Ω} [IsFiniteMeasure P] (hP : P = 0) :
    condMutualInfoRV X Y U P = 0 := by
  subst hP
  exact condMutualInfoRV_zero_measure X Y U

end PrivateHelpers

/-! ### Proposition 1: Lower bound via concept shift -/

section Proposition1

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]

/-- **Equation (54) (`eq:prop_1_1`, Appendix B.1)**: conditioning on `(X, T)` adds the conditional
mutual information $I(Y; T \mid X)$ to the conditional KL divergence against `q`:
$\mathrm{KL}(p_{Y|X,T} \Vert q_{Y|X}) = \mathrm{KL}(p_{Y|X} \Vert q_{Y|X}) + I(Y; T \mid X)$. -/
theorem condKlDivRV_prod_bool_eq_add
    {X : Ω → α} {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hT : Measurable T)
    (q : Kernel α β) [IsMarkovKernel q] :
    condKlDivRV (fun ω ↦ (X ω, T ω)) Y P (q.comap Prod.fst measurable_fst) =
      condKlDivRV X Y P q + condMutualInfoRV Y T X P := by
  have hXT : AEMeasurable (fun ω ↦ (X ω, T ω)) P := hX.prodMk hT.aemeasurable
  rw [condKlDivRV_eq_klDiv_compProd hXT hY]
  let e : (α × Bool) × β ≃ᵐ α × (Bool × β) :=
    { toEquiv :=
        { toFun := fun p ↦ (p.1.1, (p.1.2, p.2))
          invFun := fun q ↦ ((q.1, q.2.1), q.2.2)
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
      measurable_toFun := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
      measurable_invFun := (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd }
  let κ : Kernel α (Bool × β) := condDistrib (fun ω ↦ (T ω, Y ω)) X P
  let η : Kernel α (Bool × β) := condDistrib T X P ×ₖ q
  have h1 : (P.map fun ω ↦ ((X ω, T ω), Y ω)).map e = (P.map X) ⊗ₘ κ := by
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable (hXT.prodMk hY)]
    exact (compProd_map_condDistrib hX (hT.aemeasurable.prodMk hY)).symm
  have h2 : ((P.map fun ω ↦ (X ω, T ω)) ⊗ₘ (q.comap Prod.fst measurable_fst)).map e =
      (P.map X) ⊗ₘ η := by
    rw [← compProd_map_condDistrib hX hT.aemeasurable]
    exact map_assoc_compProd_comap_fst (P.map X) (condDistrib T X P) q e (fun _ ↦ rfl)
  rw [← klDiv_map_measurableEquiv _ _ e, h1, h2, TauCeti.klDiv_compProd_right]
  have hae : ∀ᵐ x ∂(P.map X),
      klDiv (κ x) (η x) =
        sampleCondMutualInfo T Y X P x + klDiv (condDistrib Y X P x) (q x) := by
    filter_upwards [condDistrib_fst_pair hX hT.aemeasurable hY,
      condDistrib_snd_pair hX hT.aemeasurable hY] with x hx1 hx2
    have hx1' : condDistrib T X P x = (κ x).fst := hx1.trans (Kernel.fst_apply _ _)
    have hx2' : condDistrib Y X P x = (κ x).snd := hx2.trans (Kernel.snd_apply _ _)
    have hηx : η x = (κ x).fst.prod (q x) := by
      dsimp only [η]
      rw [Kernel.prod_apply, hx1']
    rw [hηx, klDiv_fst_prod_eq_mutualInfo_add, ← sampleCondMutualInfo_def, hx2']
  rw [lintegral_congr_ae hae, lintegral_add_left measurable_sampleCondMutualInfo,
    ← condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hT.aemeasurable hY hX,
    condMutualInfoRV_comm hT.aemeasurable hY hX, ← condKlDiv_def, ← condKlDivRV_def, add_comm]

/-- **Equation (61) (`eq:prop_1_2`, Appendix B.1)**: splitting `condKlDivRV (X, T) Y P q` over
the binary selection variable `T` yields the `P(T=b)`-weighted sum of `testError` and
`trainError`. -/
theorem condKlDivRV_prod_bool_eq_weighted_errors
    {X : Ω → α} {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hT : Measurable T)
    (q : Kernel α β) [IsMarkovKernel q] :
    condKlDivRV (fun ω ↦ (X ω, T ω)) Y P (q.comap Prod.fst measurable_fst) =
      P (T ⁻¹' {false}) * testError X Y T P q + P (T ⁻¹' {true}) * trainError X Y T P q := by
  have hXT : AEMeasurable (fun ω ↦ (X ω, T ω)) P := hX.prodMk hT.aemeasurable
  rw [condKlDivRV_eq_klDiv_compProd hXT hY]
  let e : (α × Bool) × β ≃ᵐ Bool × (α × β) :=
    { toEquiv :=
        { toFun := fun p ↦ (p.1.2, (p.1.1, p.2))
          invFun := fun q ↦ ((q.2.1, q.1), q.2.2)
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
      measurable_toFun := measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)
      measurable_invFun := (measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd }
  let κ : Kernel Bool (α × β) :=
    { toFun := fun b ↦ (ProbabilityTheory.cond P (T ⁻¹' {b})).map (fun ω ↦ (X ω, Y ω))
      measurable' := Measurable.of_discrete }
  have hcond_le : ∀ b : Bool, (ProbabilityTheory.cond P (T ⁻¹' {b})) Set.univ ≤ 1 := fun b ↦ by
    rw [ProbabilityTheory.cond_apply (hT (measurableSet_singleton b)), Set.inter_univ]
    by_cases hb : P (T ⁻¹' {b}) = 0
    · simp [hb]
    · rw [ENNReal.inv_mul_cancel hb (measure_ne_top P _)]
  have hκ_fin : IsFiniteKernel κ := by
    refine ⟨1, ENNReal.one_lt_top, fun b ↦ ?_⟩
    have hXYb : AEMeasurable (fun ω ↦ (X ω, Y ω)) (ProbabilityTheory.cond P (T ⁻¹' {b})) :=
      (hX.prodMk hY).mono_ac cond_absolutelyContinuous
    change ((ProbabilityTheory.cond P (T ⁻¹' {b})).map (fun ω ↦ (X ω, Y ω))) Set.univ ≤ 1
    rw [Measure.map_apply_of_aemeasurable hXYb MeasurableSet.univ, Set.preimage_univ]
    exact hcond_le b
  let η : Kernel Bool (α × β) :=
    { toFun := fun b ↦ ((ProbabilityTheory.cond P (T ⁻¹' {b})).map X) ⊗ₘ q
      measurable' := Measurable.of_discrete }
  have hη_fin : IsFiniteKernel η := by
    refine ⟨1, ENNReal.one_lt_top, fun b ↦ ?_⟩
    change (((ProbabilityTheory.cond P (T ⁻¹' {b})).map X) ⊗ₘ q) Set.univ ≤ 1
    rw [Measure.compProd_apply MeasurableSet.univ]
    have hq1 : ∀ x, q x (Prod.mk x ⁻¹' Set.univ) = 1 := fun x ↦ by
      simp [measure_univ]
    simp_rw [hq1, lintegral_const, one_mul]
    have hXb : AEMeasurable X (ProbabilityTheory.cond P (T ⁻¹' {b})) :=
      hX.mono_ac cond_absolutelyContinuous
    rw [Measure.map_apply_of_aemeasurable hXb MeasurableSet.univ, Set.preimage_univ]
    exact hcond_le b
  have hκb : ∀ b, κ b = (ProbabilityTheory.cond P (T ⁻¹' {b})).map (fun ω ↦ (X ω, Y ω)) :=
    fun _ ↦ rfl
  have hηb : ∀ b, η b = ((ProbabilityTheory.cond P (T ⁻¹' {b})).map X) ⊗ₘ q := fun _ ↦ rfl
  let X' : Ω → α := hX.mk X
  let Y' : Ω → β := hY.mk Y
  have hX'_meas : Measurable X' := hX.measurable_mk
  have hY'_meas : Measurable Y' := hY.measurable_mk
  have hX_ae : X =ᵐ[P] X' := hX.ae_eq_mk
  have hY_ae : Y =ᵐ[P] Y' := hY.ae_eq_mk
  have h1 : (P.map fun ω ↦ ((X ω, T ω), Y ω)).map e = (P.map T) ⊗ₘ κ := by
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable (hXT.prodMk hY),
      show (⇑e ∘ fun ω ↦ ((X ω, T ω), Y ω)) = fun ω ↦ (T ω, (X ω, Y ω)) from rfl]
    have hswap_P : P.map (fun ω ↦ (T ω, (X ω, Y ω))) = P.map (fun ω ↦ (T ω, (X' ω, Y' ω))) :=
      Measure.map_congr (by filter_upwards [hX_ae, hY_ae] with ω hx hy; simp [hx, hy])
    have hκ_eq : ∀ b, κ b = (ProbabilityTheory.cond P (T ⁻¹' {b})).map (fun ω ↦ (X' ω, Y' ω)) :=
      fun b ↦ (hκb b).trans (Measure.map_congr (cond_absolutelyContinuous.ae_eq
        (by filter_upwards [hX_ae, hY_ae] with ω hx hy; simp [hx, hy])))
    rw [hswap_P]
    ext s hs
    rw [Measure.map_apply (hT.prodMk (hX'_meas.prodMk hY'_meas)) hs, Measure.compProd_apply hs,
      lintegral_bool, Measure.map_apply hT (measurableSet_singleton false),
      Measure.map_apply hT (measurableSet_singleton true)]
    rw [hκ_eq false, hκ_eq true,
      Measure.map_apply (hX'_meas.prodMk hY'_meas) (measurable_prodMk_left hs),
      Measure.map_apply (hX'_meas.prodMk hY'_meas) (measurable_prodMk_left hs)]
    have ht_meas : MeasurableSet (T ⁻¹' {true}) := hT (measurableSet_singleton true)
    have hsplit : ((fun ω ↦ (T ω, (X' ω, Y' ω))) ⁻¹' s) =
        (T ⁻¹' {false} ∩ ((fun ω ↦ (X' ω, Y' ω)) ⁻¹' (Prod.mk false ⁻¹' s))) ∪
          (T ⁻¹' {true} ∩ ((fun ω ↦ (X' ω, Y' ω)) ⁻¹' (Prod.mk true ⁻¹' s))) := by
      ext ω
      cases h : T ω <;> simp [h]
    have hdisj : Disjoint (T ⁻¹' {false} ∩ ((fun ω ↦ (X' ω, Y' ω)) ⁻¹' (Prod.mk false ⁻¹' s)))
        (T ⁻¹' {true} ∩ ((fun ω ↦ (X' ω, Y' ω)) ⁻¹' (Prod.mk true ⁻¹' s))) :=
      Set.disjoint_iff.2 fun ω ⟨h0, h1⟩ ↦ by
        have h0' : T ω = false := h0.1
        have h1' : T ω = true := h1.1
        simp [h0'] at h1'
    have hmul_cond : ∀ (b : Bool) (A : Set Ω),
        P (T ⁻¹' {b} ∩ A) = P (T ⁻¹' {b}) * (ProbabilityTheory.cond P (T ⁻¹' {b})) A :=
      fun b A ↦ by
        rw [ProbabilityTheory.cond_apply (hT (measurableSet_singleton b))]
        by_cases hb : P (T ⁻¹' {b}) = 0
        · rw [hb, zero_mul]
          exact measure_mono_null Set.inter_subset_left hb
        · rw [← mul_assoc, ENNReal.mul_inv_cancel hb (measure_ne_top P _), one_mul]
    rw [hsplit, measure_union hdisj
        (ht_meas.inter ((hX'_meas.prodMk hY'_meas) (measurable_prodMk_left hs))),
      hmul_cond, hmul_cond]
  have h2 : ((P.map fun ω ↦ (X ω, T ω)) ⊗ₘ (q.comap Prod.fst measurable_fst)).map e =
      (P.map T) ⊗ₘ η := by
    have hXT_eq : P.map (fun ω ↦ (X ω, T ω)) = P.map (fun ω ↦ (X' ω, T ω)) :=
      Measure.map_congr (by filter_upwards [hX_ae] with ω hx; simp [hx])
    have hη_eq : ∀ b,
        η b = ((ProbabilityTheory.cond P (T ⁻¹' {b})).map X') ⊗ₘ q := fun b ↦ by
      rw [hηb b]
      congr 1
      exact Measure.map_congr (cond_absolutelyContinuous.ae_eq hX_ae)
    rw [hXT_eq]
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.compProd_apply (e.measurable hs),
      Measure.compProd_apply hs, lintegral_bool,
      Measure.map_apply hT (measurableSet_singleton false),
      Measure.map_apply hT (measurableSet_singleton true)]
    let q' : Kernel (α × Bool) β := q.comap Prod.fst measurable_fst
    have hmeas_q : Measurable (fun p : α × Bool ↦ q' p (Prod.mk p ⁻¹' (e ⁻¹' s))) :=
      Kernel.measurable_kernel_prodMk_left (e.measurable hs)
    rw [lintegral_map hmeas_q (hX'_meas.prodMk hT), lintegral_bool_cond_split P hT]
    have hbranch : ∀ b : Bool,
        ∫⁻ ω, q' (X' ω, T ω) (Prod.mk (X' ω, T ω) ⁻¹' (e ⁻¹' s))
            ∂(ProbabilityTheory.cond P (T ⁻¹' {b})) =
          η b (Prod.mk b ⁻¹' s) := fun b ↦ by
      rw [hη_eq b, Measure.compProd_apply (measurable_prodMk_left hs),
        lintegral_map (Kernel.measurable_kernel_prodMk_left (measurable_prodMk_left hs)) hX'_meas]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_cond_mem (hT (measurableSet_singleton b))] with ω hω
      have hTω : T ω = b := by simpa using hω
      rw [hTω]
      rfl
    rw [hbranch false, hbranch true]
  rw [← klDiv_map_measurableEquiv _ _ e, h1, h2, TauCeti.klDiv_compProd_right, lintegral_bool,
    Measure.map_apply hT (measurableSet_singleton false),
    Measure.map_apply hT (measurableSet_singleton true)]
  have hfalse : klDiv (κ false) (η false) = testError X Y T P q := by
    rw [hκb false, hηb false, testError_def, ← testMeasure_def, condKlDivRV_eq_klDiv_compProd
      (hX.mono_ac (testMeasure_ac T P)) (hY.mono_ac (testMeasure_ac T P))]
  have htrue : klDiv (κ true) (η true) = trainError X Y T P q := by
    rw [hκb true, hηb true, trainError_def, ← trainMeasure_def, condKlDivRV_eq_klDiv_compProd
      (hX.mono_ac (trainMeasure_ac T P)) (hY.mono_ac (trainMeasure_ac T P))]
  rw [hfalse, htrue]

/-- Combined identity from Equations (54) and (61):
$p(t=0)\,\mathrm{KL}(p^{t=0}_{Y|X} \Vert q_{Y|X}) + p(t=1)\,\mathrm{KL}(p^{t=1}_{Y|X} \Vert q_{Y|X})
= \mathrm{KL}(p_{Y|X} \Vert q_{Y|X}) + I(Y; T \mid X)$. -/
theorem weighted_errors_eq_condKlDivRV_add_condMutualInfoRV
    {X : Ω → α} {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hT : Measurable T)
    (q : Kernel α β) [IsMarkovKernel q] :
    P (T ⁻¹' {false}) * testError X Y T P q + P (T ⁻¹' {true}) * trainError X Y T P q =
      condKlDivRV X Y P q + condMutualInfoRV Y T X P := by
  rw [← condKlDivRV_prod_bool_eq_weighted_errors hX hY hT q,
    condKlDivRV_prod_bool_eq_add hX hY hT q]

/-- Concept shift is bounded above by the selection-weighted sum of test and train errors. -/
theorem condMutualInfoRV_le_weighted_errors
    {X : Ω → α} {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hT : Measurable T)
    (q : Kernel α β) [IsMarkovKernel q] :
    condMutualInfoRV Y T X P ≤
      P (T ⁻¹' {false}) * testError X Y T P q + P (T ⁻¹' {true}) * trainError X Y T P q := by
  rw [weighted_errors_eq_condKlDivRV_add_condMutualInfoRV hX hY hT q]
  exact le_add_self

/-- Multiplicative form of Proposition 1 (`appendix.tex:67`):
$I(Y; T \mid X) \le (1 - \alpha) \left(\mathrm{KL}(p^{t=1}_{Y|X} \Vert q_{Y|X}) +
\mathrm{KL}(p^{t=0}_{Y|X} \Vert q_{Y|X})\right)$. -/
theorem condMutualInfoRV_le_selectionMaxWeight_mul_errors
    {X : Ω → α} {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hT : Measurable T)
    (q : Kernel α β) [IsMarkovKernel q] :
    condMutualInfoRV Y T X P ≤
      selectionMaxWeight T P * (trainError X Y T P q + testError X Y T P q) := by
  have hmax : selectionMaxWeight T P = max (P (T ⁻¹' {false})) (P (T ⁻¹' {true})) :=
    selectionMaxWeight_eq_max hT
  have hle0 : P (T ⁻¹' {false}) ≤ selectionMaxWeight T P := hmax ▸ le_max_left _ _
  have hle1 : P (T ⁻¹' {true}) ≤ selectionMaxWeight T P := hmax ▸ le_max_right _ _
  calc condMutualInfoRV Y T X P
      ≤ P (T ⁻¹' {false}) * testError X Y T P q + P (T ⁻¹' {true}) * trainError X Y T P q :=
        condMutualInfoRV_le_weighted_errors hX hY hT q
    _ ≤ selectionMaxWeight T P * testError X Y T P q +
          selectionMaxWeight T P * trainError X Y T P q := by gcongr
    _ = selectionMaxWeight T P * (trainError X Y T P q + testError X Y T P q) := by
        rw [← mul_add, add_comm (testError X Y T P q)]

/-- **Proposition 1 (`prop:ood_error`, `framework.tex:61`)**: the sum of train and test errors is
lower-bounded by $(1 - \alpha)^{-1} I(Y; T \mid X)$, where
$\alpha := \min\{p(T = \mathrm{false}), p(T = \mathrm{true})\}$. -/
theorem prop_ood_error
    {X : Ω → α} {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hT : Measurable T)
    (q : Kernel α β) [IsMarkovKernel q] :
    (selectionMaxWeight T P)⁻¹ * condMutualInfoRV Y T X P ≤
      trainError X Y T P q + testError X Y T P q := by
  have h := condMutualInfoRV_le_selectionMaxWeight_mul_errors hX hY hT q
  have hpos : selectionMaxWeight T P ≠ 0 := selectionMaxWeight_ne_zero hT
  have htop : selectionMaxWeight T P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (selectionMaxWeight_le_one T P)
  calc (selectionMaxWeight T P)⁻¹ * condMutualInfoRV Y T X P
      ≤ (selectionMaxWeight T P)⁻¹ *
          (selectionMaxWeight T P * (trainError X Y T P q + testError X Y T P q)) := by gcongr
    _ = trainError X Y T P q + testError X Y T P q := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hpos htop, one_mul]

/-- Real-valued form of Proposition 1 (`prop:ood_error`) when both `trainError` and `testError` are
finite. -/
theorem toReal_prop_ood_error
    {X : Ω → α} {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hT : Measurable T)
    (q : Kernel α β) [IsMarkovKernel q]
    (htr : trainError X Y T P q ≠ ∞) (hte : testError X Y T P q ≠ ∞) :
    (selectionMaxWeight T P).toReal⁻¹ * (condMutualInfoRV Y T X P).toReal ≤
      (trainError X Y T P q).toReal + (testError X Y T P q).toReal := by
  have hle := prop_ood_error hX hY hT q
  have hcmi : condMutualInfoRV Y T X P ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (condMutualInfoRV_le_selectionMaxWeight_mul_errors hX hY hT q)
    exact ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (selectionMaxWeight_le_one T P))
      (ENNReal.add_ne_top.mpr ⟨htr, hte⟩)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htr, hte⟩) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_add htr hte] at hreal

/-- **Consequence of Proposition 1 (`framework.tex:65`)**: whenever selection induces strictly
positive concept shift $I(Y; T \mid X) > 0$, any model achieving zero training error must incur
strictly positive test error. -/
theorem testError_pos_of_condMutualInfoRV_pos_of_trainError_eq_zero
    {X : Ω → α} {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hT : Measurable T)
    (q : Kernel α β) [IsMarkovKernel q]
    (hcmi : 0 < condMutualInfoRV Y T X P) (htrain : trainError X Y T P q = 0) :
    0 < testError X Y T P q := by
  have hinv_pos : 0 < (selectionMaxWeight T P)⁻¹ :=
    ENNReal.inv_pos.mpr (ne_top_of_le_ne_top ENNReal.one_ne_top (selectionMaxWeight_le_one T P))
  have hle := prop_ood_error hX hY hT q
  rw [htrain, zero_add] at hle
  exact lt_of_lt_of_le (ENNReal.mul_pos hinv_pos.ne' hcmi.ne') hle

end Proposition1

/-! ### Proposition 2: Encoder–classifier decomposition -/

section Proposition2

variable {Ω α β ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace ζ]

/-- **Step 1 of Proposition 2 (`appendix.tex:85`)**: data processing / Jensen's inequality gives
$\mathrm{KL}(p_{Y|X} \Vert q_{Y|X}) \le \mathrm{KL}(p_{Y|X} \Vert q_{Y|Z})$ for the induced
predictive model `inducedModel qZX qYZ = qYZ ∘ₖ qZX`. -/
theorem condKlDivRV_inducedModel_le_encLatentKlDiv
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX]
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] :
    condKlDivRV X Y P (inducedModel qZX qYZ) ≤ encLatentKlDiv X hX Y P qZX qYZ := by
  let Pe := encMeasure P X hX qZX
  have hY_Pe : AEMeasurable (Y ∘ Prod.fst) Pe := aemeasurable_comp_fst_encMeasure hX qZX hY
  have hXZ_Pe : AEMeasurable (fun p : Ω × ζ ↦ (X p.1, p.2)) Pe :=
    ((hX.comp measurable_fst).prodMk measurable_snd).aemeasurable
  let σ₁ : Measure ((α × ζ) × β) := Pe.map fun p ↦ ((X p.1, p.2), (Y ∘ Prod.fst) p)
  let σ₂ : Measure ((α × ζ) × β) := (P.map X ⊗ₘ qZX) ⊗ₘ (qYZ.comap Prod.snd measurable_snd)
  have henc : encLatentKlDiv X hX Y P qZX qYZ = klDiv σ₁ σ₂ := by
    rw [encLatentKlDiv_def]
    dsimp only
    rw [condKlDiv_eq_klDiv_compProd, compProd_map_condDistrib hXZ_Pe hY_Pe,
      map_features_latent_encMeasure P X hX qZX]
  let proj : (α × ζ) × β → α × β := fun q ↦ (q.1.1, q.2)
  have hproj : Measurable proj := measurable_fst.fst.prodMk measurable_snd
  have hmap₁ : σ₁.map proj = P.map fun ω ↦ (X ω, Y ω) := by
    dsimp only [σ₁]
    rw [AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable (hXZ_Pe.prodMk hY_Pe)]
    have hcomp : (proj ∘ fun p : Ω × ζ ↦ ((X p.1, p.2), (Y ∘ Prod.fst) p)) =
        (fun ω ↦ (X ω, Y ω)) ∘ Prod.fst := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable _ measurable_fst.aemeasurable]
    · change (Pe.fst).map (fun ω ↦ (X ω, Y ω)) = _
      rw [fst_encMeasure]
    · change AEMeasurable (fun ω ↦ (X ω, Y ω)) Pe.fst
      rw [fst_encMeasure]
      exact hX.aemeasurable.prodMk hY
  have hmap₂ : σ₂.map proj = (P.map X) ⊗ₘ inducedModel qZX qYZ := by
    dsimp only [σ₂]
    ext s hs
    rw [Measure.map_apply hproj hs, Measure.compProd_apply (hproj hs), Measure.compProd_apply hs]
    have hmeas : Measurable (fun p : α × ζ ↦
        (qYZ.comap Prod.snd measurable_snd) p (Prod.mk p ⁻¹' (proj ⁻¹' s))) :=
      Kernel.measurable_kernel_prodMk_left (hproj hs)
    rw [Measure.lintegral_compProd hmeas]
    refine lintegral_congr fun x ↦ ?_
    rw [inducedModel_def, Kernel.comp_apply' _ _ _ (measurable_prodMk_left hs)]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.comap_apply]
    rfl
  rw [condKlDivRV_eq_klDiv_compProd hX.aemeasurable hY (inducedModel qZX qYZ), henc, ← hmap₁,
    ← hmap₂]
  exact klDiv_map_le σ₁ σ₂ hproj

/-- **Equality in Step 1 for deterministic encoders (`appendix.tex:88`, `framework.tex` fn. 2)**:
when `qZX = Kernel.deterministic g hg`, data processing holds in both directions and
$\mathrm{KL}(p_{Y|X} \Vert q_{Y|X}) = \mathrm{KL}(p_{Y|X} \Vert q_{Y|Z})$. -/
theorem condKlDivRV_inducedModel_deterministic_eq
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (g : α → ζ) (hg : Measurable g)
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] :
    condKlDivRV X Y P (inducedModel (Kernel.deterministic g hg) qYZ) =
      encLatentKlDiv X hX Y P (Kernel.deterministic g hg) qYZ := by
  refine le_antisymm
    (condKlDivRV_inducedModel_le_encLatentKlDiv X hX Y P hY (Kernel.deterministic g hg) qYZ) ?_
  let Pe := encMeasure P X hX (Kernel.deterministic g hg)
  have hY_Pe : AEMeasurable (Y ∘ Prod.fst) Pe := aemeasurable_comp_fst_encMeasure hX _ hY
  have hXZ_Pe : AEMeasurable (fun p : Ω × ζ ↦ (X p.1, p.2)) Pe :=
    ((hX.comp measurable_fst).prodMk measurable_snd).aemeasurable
  let σ₁ : Measure ((α × ζ) × β) := Pe.map fun p ↦ ((X p.1, p.2), (Y ∘ Prod.fst) p)
  let σ₂ : Measure ((α × ζ) × β) :=
    (P.map X ⊗ₘ Kernel.deterministic g hg) ⊗ₘ (qYZ.comap Prod.snd measurable_snd)
  have henc : encLatentKlDiv X hX Y P (Kernel.deterministic g hg) qYZ = klDiv σ₁ σ₂ := by
    rw [encLatentKlDiv_def]
    dsimp only
    rw [condKlDiv_eq_klDiv_compProd, compProd_map_condDistrib hXZ_Pe hY_Pe,
      map_features_latent_encMeasure P X hX _]
  let ι : α × β → (α × ζ) × β := fun p ↦ ((p.1, g p.1), p.2)
  have hι : Measurable ι := (measurable_fst.prodMk (hg.comp measurable_fst)).prodMk measurable_snd
  let Y' : Ω → β := hY.mk Y
  have hY'_meas : Measurable Y' := hY.measurable_mk
  have hY_ae : Y =ᵐ[P] Y' := hY.ae_eq_mk
  have hmap₁ : (P.map fun ω ↦ (X ω, Y ω)).map ι = σ₁ := by
    have hP_eq : P.map (fun ω ↦ (X ω, Y ω)) = P.map (fun ω ↦ (X ω, Y' ω)) :=
      Measure.map_congr (by filter_upwards [hY_ae] with ω hy; simp [hy])
    have hPe_eq : σ₁ = Pe.map (fun p ↦ ((X p.1, p.2), Y' p.1)) := by
      refine Measure.map_congr ?_
      filter_upwards [(MeasurePreserving.quasiMeasurePreserving
        ⟨measurable_fst, fst_encMeasure P X hX (Kernel.deterministic g hg)⟩).ae hY_ae] with p hp
      simp [hp]
    rw [hP_eq, hPe_eq, Measure.map_map hι (hX.prodMk hY'_meas)]
    ext s hs
    have hmeas_Pe : Measurable (fun p : Ω × ζ ↦ ((X p.1, p.2), Y' p.1)) :=
      ((hX.comp measurable_fst).prodMk measurable_snd).prodMk (hY'_meas.comp measurable_fst)
    rw [Measure.map_apply (hι.comp (hX.prodMk hY'_meas)) hs, Measure.map_apply hmeas_Pe hs]
    dsimp only [Pe]
    rw [encMeasure_def, Measure.compProd_apply (hmeas_Pe hs),
      ← lintegral_indicator_one ((hι.comp (hX.prodMk hY'_meas)) hs)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Kernel.comap_apply, Kernel.deterministic_apply]
    have hpre : Prod.mk ω ⁻¹' ((fun p : Ω × ζ ↦ ((X p.1, p.2), Y' p.1)) ⁻¹' s) =
        {z | ((X ω, z), Y' ω) ∈ s} := rfl
    have hset_z : MeasurableSet {z : ζ | ((X ω, z), Y' ω) ∈ s} :=
      ((measurable_const.prodMk measurable_id).prodMk measurable_const) hs
    rw [hpre, Measure.dirac_apply' _ hset_z]
    by_cases hmem : ((X ω, g (X ω)), Y' ω) ∈ s
    · simp [ι, hmem]
    · simp [ι, hmem]
  have hmap₂ : ((P.map X) ⊗ₘ inducedModel (Kernel.deterministic g hg) qYZ).map ι = σ₂ := by
    dsimp only [σ₂]
    ext s hs
    rw [Measure.map_apply hι hs, Measure.compProd_apply (hι hs), Measure.compProd_apply hs]
    have hmeas : Measurable (fun p : α × ζ ↦
        (qYZ.comap Prod.snd measurable_snd) p (Prod.mk p ⁻¹' s)) :=
      Kernel.measurable_kernel_prodMk_left hs
    rw [Measure.lintegral_compProd hmeas]
    refine lintegral_congr fun x ↦ ?_
    have hmeas_x : Measurable (fun b : ζ ↦
        (qYZ.comap Prod.snd measurable_snd) (x, b) (Prod.mk (x, b) ⁻¹' s)) :=
      hmeas.comp (measurable_const.prodMk measurable_id)
    rw [Kernel.deterministic_apply, lintegral_dirac' _ hmeas_x, Kernel.comap_apply,
      inducedModel_deterministic]
    rfl
  rw [condKlDivRV_eq_klDiv_compProd hX.aemeasurable hY
      (inducedModel (Kernel.deterministic g hg) qYZ),
    henc, ← hmap₁, ← hmap₂]
  exact klDiv_map_le _ _ hι

/-- **Step 2 of Proposition 2 (`appendix.tex:94`, `eq:latent_bound_1`)**: exact decomposition of
`encLatentKlDiv` into predictive information loss $I(X; Y \mid Z)$ and latent predictor KL error
$\mathrm{KL}(p_{Y|Z} \Vert q_{Y|Z})$. -/
theorem encLatentKlDiv_eq_condMutualInfoRV_add_condKlDiv
    [StandardBorelSpace α] [Nonempty α]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX]
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] :
    encLatentKlDiv X hX Y P qZX qYZ =
      condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX) +
        condKlDiv ((encMeasure P X hX qZX).map Prod.snd)
          (condDistrib (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX)) qYZ := by
  let Pe := encMeasure P X hX qZX
  have hX_Pe : AEMeasurable (X ∘ Prod.fst) Pe := (hX.comp measurable_fst).aemeasurable
  have hY_Pe : AEMeasurable (Y ∘ Prod.fst) Pe := aemeasurable_comp_fst_encMeasure hX qZX hY
  have hZ_Pe : AEMeasurable (Prod.snd : Ω × ζ → ζ) Pe := measurable_snd.aemeasurable
  have hXZ_Pe : AEMeasurable (fun p : Ω × ζ ↦ (X p.1, p.2)) Pe :=
    ((hX.comp measurable_fst).prodMk measurable_snd).aemeasurable
  let σ₁ : Measure ((α × ζ) × β) := Pe.map fun p ↦ ((X p.1, p.2), (Y ∘ Prod.fst) p)
  let σ₂ : Measure ((α × ζ) × β) := (P.map X ⊗ₘ qZX) ⊗ₘ (qYZ.comap Prod.snd measurable_snd)
  have henc : encLatentKlDiv X hX Y P qZX qYZ = klDiv σ₁ σ₂ := by
    rw [encLatentKlDiv_def]
    dsimp only
    rw [condKlDiv_eq_klDiv_compProd, compProd_map_condDistrib hXZ_Pe hY_Pe,
      map_features_latent_encMeasure P X hX qZX]
  let e : (α × ζ) × β ≃ᵐ ζ × (α × β) :=
    { toEquiv :=
        { toFun := fun p ↦ (p.1.2, (p.1.1, p.2))
          invFun := fun q ↦ ((q.2.1, q.1), q.2.2)
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
      measurable_toFun := measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)
      measurable_invFun := (measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd }
  let κ : Kernel ζ (α × β) :=
    condDistrib (fun p : Ω × ζ ↦ ((X ∘ Prod.fst) p, (Y ∘ Prod.fst) p)) Prod.snd Pe
  let η : Kernel ζ (α × β) := condDistrib (X ∘ Prod.fst) Prod.snd Pe ×ₖ qYZ
  have h1 : σ₁.map e = (Pe.map Prod.snd) ⊗ₘ κ := by
    dsimp only [σ₁]
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable (hXZ_Pe.prodMk hY_Pe),
      show (⇑e ∘ fun p : Ω × ζ ↦ ((X p.1, p.2), (Y ∘ Prod.fst) p)) =
        fun p ↦ (p.2, ((X ∘ Prod.fst) p, (Y ∘ Prod.fst) p)) from rfl]
    exact (compProd_map_condDistrib hZ_Pe (hX_Pe.prodMk hY_Pe)).symm
  have h2 : σ₂.map e = (Pe.map Prod.snd) ⊗ₘ η := by
    have hXZ_swap : P.map X ⊗ₘ qZX =
        ((Pe.map Prod.snd) ⊗ₘ condDistrib (X ∘ Prod.fst) Prod.snd Pe).map Prod.swap := by
      rw [← map_features_latent_encMeasure P X hX qZX, compProd_map_condDistrib hZ_Pe hX_Pe,
        AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hZ_Pe.prodMk hX_Pe)]
      rfl
    dsimp only [σ₂]
    rw [hXZ_swap]
    exact map_swap_compProd_comap_snd (Pe.map Prod.snd)
      (condDistrib (X ∘ Prod.fst) Prod.snd Pe) qYZ e (fun _ ↦ rfl)
  rw [henc, ← klDiv_map_measurableEquiv _ _ e, h1, h2, TauCeti.klDiv_compProd_right]
  have hae : ∀ᵐ z ∂(Pe.map Prod.snd),
      klDiv (κ z) (η z) =
        sampleCondMutualInfo (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd Pe z +
          klDiv (condDistrib (Y ∘ Prod.fst) Prod.snd Pe z) (qYZ z) := by
    filter_upwards [condDistrib_fst_pair hZ_Pe hX_Pe hY_Pe,
      condDistrib_snd_pair hZ_Pe hX_Pe hY_Pe] with z hz1 hz2
    have hz1' : condDistrib (X ∘ Prod.fst) Prod.snd Pe z = (κ z).fst :=
      hz1.trans (Kernel.fst_apply _ _)
    have hz2' : condDistrib (Y ∘ Prod.fst) Prod.snd Pe z = (κ z).snd :=
      hz2.trans (Kernel.snd_apply _ _)
    have hηz : η z = (κ z).fst.prod (qYZ z) := by
      dsimp only [η]
      rw [Kernel.prod_apply, hz1']
    rw [hηz, klDiv_fst_prod_eq_mutualInfo_add, ← sampleCondMutualInfo_def, hz2']
  rw [lintegral_congr_ae hae, lintegral_add_left measurable_sampleCondMutualInfo,
    ← condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hX_Pe hY_Pe hZ_Pe, ← condKlDiv_def]

/-- **Proposition 2 (general measure)**: for any encoder `qZX` and classifier `qYZ`,
$\mathrm{KL}(p_{Y|X} \Vert q_{Y|X}) \le I(X; Y \mid Z) + \mathrm{KL}(p_{Y|Z} \Vert q_{Y|Z})$. -/
theorem condKlDivRV_inducedModel_le_decomposition
    [StandardBorelSpace α] [Nonempty α]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX]
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] :
    condKlDivRV X Y P (inducedModel qZX qYZ) ≤
      condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX) +
        condKlDiv ((encMeasure P X hX qZX).map Prod.snd)
          (condDistrib (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX)) qYZ :=
  (condKlDivRV_inducedModel_le_encLatentKlDiv X hX Y P hY qZX qYZ).trans_eq
    (encLatentKlDiv_eq_condMutualInfoRV_add_condKlDiv X hX Y P hY qZX qYZ)

/-- **Proposition 2 (general measure, deterministic encoder)**: equality holds when
`qZX = Kernel.deterministic g hg`. -/
theorem condKlDivRV_inducedModel_deterministic_eq_decomposition
    [StandardBorelSpace α] [Nonempty α]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (g : α → ζ) (hg : Measurable g)
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] :
    condKlDivRV X Y P (inducedModel (Kernel.deterministic g hg) qYZ) =
      condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
          (encMeasure P X hX (Kernel.deterministic g hg)) +
        condKlDiv ((encMeasure P X hX (Kernel.deterministic g hg)).map Prod.snd)
          (condDistrib (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX (Kernel.deterministic g hg)))
          qYZ :=
  (condKlDivRV_inducedModel_deterministic_eq X hX Y P hY g hg qYZ).trans
    (encLatentKlDiv_eq_condMutualInfoRV_add_condKlDiv X hX Y P hY
      (Kernel.deterministic g hg) qYZ)

/-- **Proposition 2 (training distribution, `eq:latent_train`, `framework.tex:78`)**:
$\mathrm{KL}(p^{t=1}_{Y|X} \Vert q_{Y|X}) \le I_{t=1}(X; Y \mid Z) +
\mathrm{KL}(p^{t=1}_{Y|Z} \Vert q_{Y|Z})$. -/
theorem trainError_inducedModel_le_decomposition
    [StandardBorelSpace α] [Nonempty α]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (T : Ω → Bool) (P : Measure Ω)
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX]
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] :
    trainError X Y T P (inducedModel qZX qYZ) ≤
      condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
          (encMeasure (trainMeasure T P) X hX qZX) +
        condKlDiv ((encMeasure (trainMeasure T P) X hX qZX).map Prod.snd)
          (condDistrib (Y ∘ Prod.fst) Prod.snd (encMeasure (trainMeasure T P) X hX qZX)) qYZ := by
  rw [trainError_def]
  exact condKlDivRV_inducedModel_le_decomposition X hX Y (trainMeasure T P)
    (hY.mono_ac (trainMeasure_ac T P)) qZX qYZ

/-- **Proposition 2 (training distribution, deterministic encoder, `framework.tex` fn. 2)**:
exact equality in `eq:latent_train` when `qZX = Kernel.deterministic g hg`. -/
theorem trainError_inducedModel_deterministic_eq_decomposition
    [StandardBorelSpace α] [Nonempty α]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (T : Ω → Bool) (P : Measure Ω)
    (hY : AEMeasurable Y P) (g : α → ζ) (hg : Measurable g)
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] :
    trainError X Y T P (inducedModel (Kernel.deterministic g hg) qYZ) =
      condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
          (encMeasure (trainMeasure T P) X hX (Kernel.deterministic g hg)) +
        condKlDiv ((encMeasure (trainMeasure T P) X hX (Kernel.deterministic g hg)).map Prod.snd)
          (condDistrib (Y ∘ Prod.fst) Prod.snd
            (encMeasure (trainMeasure T P) X hX (Kernel.deterministic g hg))) qYZ := by
  rw [trainError_def]
  exact condKlDivRV_inducedModel_deterministic_eq_decomposition X hX Y (trainMeasure T P)
    (hY.mono_ac (trainMeasure_ac T P)) g hg qYZ

/-- **Proposition 2 (test distribution, `eq:latent_ood`, `framework.tex:79`)**:
$\mathrm{KL}(p^{t=0}_{Y|X} \Vert q_{Y|X}) \le I_{t=0}(X; Y \mid Z) +
\mathrm{KL}(p^{t=0}_{Y|Z} \Vert q_{Y|Z})$. -/
theorem testError_inducedModel_le_decomposition
    [StandardBorelSpace α] [Nonempty α]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (T : Ω → Bool) (P : Measure Ω)
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX]
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] :
    testError X Y T P (inducedModel qZX qYZ) ≤
      condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
          (encMeasure (testMeasure T P) X hX qZX) +
        condKlDiv ((encMeasure (testMeasure T P) X hX qZX).map Prod.snd)
          (condDistrib (Y ∘ Prod.fst) Prod.snd (encMeasure (testMeasure T P) X hX qZX)) qYZ := by
  rw [testError_def]
  exact condKlDivRV_inducedModel_le_decomposition X hX Y (testMeasure T P)
    (hY.mono_ac (testMeasure_ac T P)) qZX qYZ

/-- **Proposition 2 (test distribution, deterministic encoder, `framework.tex` fn. 2)**:
exact equality in `eq:latent_ood` when `qZX = Kernel.deterministic g hg`. -/
theorem testError_inducedModel_deterministic_eq_decomposition
    [StandardBorelSpace α] [Nonempty α]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (T : Ω → Bool) (P : Measure Ω)
    (hY : AEMeasurable Y P) (g : α → ζ) (hg : Measurable g)
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] :
    testError X Y T P (inducedModel (Kernel.deterministic g hg) qYZ) =
      condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
          (encMeasure (testMeasure T P) X hX (Kernel.deterministic g hg)) +
        condKlDiv ((encMeasure (testMeasure T P) X hX (Kernel.deterministic g hg)).map Prod.snd)
          (condDistrib (Y ∘ Prod.fst) Prod.snd
            (encMeasure (testMeasure T P) X hX (Kernel.deterministic g hg))) qYZ := by
  rw [testError_def]
  exact condKlDivRV_inducedModel_deterministic_eq_decomposition X hX Y (testMeasure T P)
    (hY.mono_ac (testMeasure_ac T P)) g hg qYZ

end Proposition2

/-! ### Appendix B.5: Information loss chain rule and variational bound -/

section AppendixB5

variable {Ω α β ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace ζ]

/-- Joint law of `(X, (Z, Y))` under the encoder extension `encMeasure P X hX qZX` equals the
composition-product `(P.map X) ⊗ₘ (qZX ×ₖ condDistrib Y X P)`. -/
theorem map_encMeasure_features_latent_target
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX] :
    (encMeasure P X hX qZX).map (fun p ↦ (X p.1, (p.2, Y p.1))) =
      (P.map X) ⊗ₘ (qZX ×ₖ condDistrib Y X P) := by
  let Y' : Ω → β := hY.mk Y
  have hY'_meas : Measurable Y' := hY.measurable_mk
  have hY_ae : Y =ᵐ[P] Y' := hY.ae_eq_mk
  have hPe_eq : (encMeasure P X hX qZX).map (fun p ↦ (X p.1, (p.2, Y p.1))) =
      (encMeasure P X hX qZX).map (fun p ↦ (X p.1, (p.2, Y' p.1))) := by
    refine Measure.map_congr ?_
    filter_upwards [(MeasurePreserving.quasiMeasurePreserving
      ⟨measurable_fst, fst_encMeasure P X hX qZX⟩).ae hY_ae] with p hp
    simp [hp]
  have hP_eq : P.map (fun ω ↦ (X ω, Y ω)) = P.map (fun ω ↦ (X ω, Y' ω)) :=
    Measure.map_congr (by filter_upwards [hY_ae] with ω hy; simp [hy])
  rw [hPe_eq]
  ext s hs
  have hf_meas : Measurable (fun p : Ω × ζ ↦ (X p.1, (p.2, Y' p.1))) :=
    (hX.comp measurable_fst).prodMk (measurable_snd.prodMk (hY'_meas.comp measurable_fst))
  rw [Measure.map_apply hf_meas hs, Measure.compProd_apply hs, encMeasure_def,
    Measure.compProd_apply (hf_meas hs)]
  have h_inner : ∀ x : α, ∀ y : β, ∀ (p : Ω), X p = x → Y' p = y →
      (qZX.comap X hX) p (Prod.mk p ⁻¹' ((fun p : Ω × ζ ↦ (X p.1, (p.2, Y' p.1))) ⁻¹' s)) =
        qZX x {z | (x, (z, y)) ∈ s} := fun x y p hpx hpy ↦ by
    rw [Kernel.comap_apply, hpx]
    congr 1
    ext z
    simp [hpx, hpy]
  have hq_meas : Measurable (fun p : α × β ↦ qZX p.1 {z | (p.1, (z, p.2)) ∈ s}) := by
    let ψ : (α × β) × ζ → α × (ζ × β) := fun r ↦ (r.1.1, (r.2, r.1.2))
    have hψ : Measurable ψ :=
      measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)
    exact (qZX.comap Prod.fst measurable_fst).measurable_kernel_prodMk_left (hψ hs)
  have hstep : (∫⁻ ω, (qZX.comap X hX) ω
      (Prod.mk ω ⁻¹' ((fun p : Ω × ζ ↦ (X p.1, (p.2, Y' p.1))) ⁻¹' s)) ∂P) =
      ∫⁻ p : α × β, qZX p.1 {z | (p.1, (z, p.2)) ∈ s} ∂(P.map fun ω ↦ (X ω, Y ω)) := by
    rw [hP_eq, lintegral_map hq_meas (hX.prodMk hY'_meas)]
    refine lintegral_congr fun ω ↦ ?_
    exact h_inner (X ω) (Y' ω) ω rfl rfl
  rw [hstep, ← compProd_map_condDistrib hX.aemeasurable hY, Measure.lintegral_compProd hq_meas]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.prod_apply, Measure.prod_apply_symm (measurable_prodMk_left hs)]
  rfl

/-- **Encoder Markov identity (`appendix.tex:196`)**: under `encMeasure P X hX qZX`, the latent
code `Z = Prod.snd` and target `Y ∘ Prod.fst` are conditionally independent given `X ∘ Prod.fst`,
so $I(Z; Y \mid X) = 0$. -/
theorem condMutualInfoRV_latent_target_given_features
    [StandardBorelSpace ζ] [Nonempty ζ]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX] :
    condMutualInfoRV Prod.snd (Y ∘ Prod.fst) (X ∘ Prod.fst) (encMeasure P X hX qZX) = 0 := by
  let Pe := encMeasure P X hX qZX
  have hX_Pe : AEMeasurable (X ∘ Prod.fst) Pe := (hX.comp measurable_fst).aemeasurable
  have hY_Pe : AEMeasurable (Y ∘ Prod.fst) Pe := aemeasurable_comp_fst_encMeasure hX qZX hY
  have hZ_Pe : AEMeasurable (Prod.snd : Ω × ζ → ζ) Pe := measurable_snd.aemeasurable
  rw [condMutualInfoRV_eq_zero_iff_map_eq hZ_Pe hY_Pe hX_Pe]
  change Pe.map (fun p ↦ (X p.1, (p.2, Y p.1))) = _
  rw [map_encMeasure_features_latent_target X hX Y P hY qZX]
  have hmapX : Pe.map (X ∘ Prod.fst) = P.map X := by
    rw [← Measure.map_map hX measurable_fst]
    change (Pe.fst).map X = P.map X
    rw [fst_encMeasure]
  have hcdZ : condDistrib (Prod.snd : Ω × ζ → ζ) (X ∘ Prod.fst) Pe =ᵐ[Pe.map (X ∘ Prod.fst)]
      qZX := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hX_Pe hZ_Pe ?_
    rw [hmapX]
    exact map_features_latent_encMeasure P X hX qZX
  have hcdY : condDistrib (Y ∘ Prod.fst) (X ∘ Prod.fst) Pe =ᵐ[Pe.map (X ∘ Prod.fst)]
      condDistrib Y X P := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hX_Pe hY_Pe ?_
    rw [hmapX]
    have hPe_XY : Pe.map (fun p ↦ ((X ∘ Prod.fst) p, (Y ∘ Prod.fst) p)) =
        P.map (fun ω ↦ (X ω, Y ω)) := by
      rw [show (fun p : Ω × ζ ↦ ((X ∘ Prod.fst) p, (Y ∘ Prod.fst) p)) =
          (fun ω ↦ (X ω, Y ω)) ∘ Prod.fst from rfl,
        ← AEMeasurable.map_map_of_aemeasurable _ measurable_fst.aemeasurable]
      · change (Pe.fst).map (fun ω ↦ (X ω, Y ω)) = _
        rw [fst_encMeasure]
      · change AEMeasurable (fun ω ↦ (X ω, Y ω)) Pe.fst
        rw [fst_encMeasure]
        exact hX.aemeasurable.prodMk hY
    rw [hPe_XY, compProd_map_condDistrib hX.aemeasurable hY]
  have hprod_ae :
      condDistrib (Prod.snd : Ω × ζ → ζ) (X ∘ Prod.fst) Pe ×ₖ
          condDistrib (Y ∘ Prod.fst) (X ∘ Prod.fst) Pe =ᵐ[Pe.map (X ∘ Prod.fst)]
        qZX ×ₖ condDistrib Y X P := by
    filter_upwards [hcdZ, hcdY] with x hzx hyx
    rw [Kernel.prod_apply, Kernel.prod_apply, hzx, hyx]
  rw [Measure.compProd_congr hprod_ae, hmapX]

/-- **Information-loss chain rule (`appendix.tex:194`)**: for any probability measure `P` and
encoder `qZX`, $I(X; Y \mid Z) + I(Y; Z) = I(X; Y)$. -/
theorem enc_condMutualInfoRV_add_mutualInfoRV
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace ζ] [Nonempty ζ]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX] :
    condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX) +
        mutualInfoRV (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX) =
      mutualInfoRV X Y P := by
  let Pe := encMeasure P X hX qZX
  have hX_Pe : AEMeasurable (X ∘ Prod.fst) Pe := (hX.comp measurable_fst).aemeasurable
  have hY_Pe : AEMeasurable (Y ∘ Prod.fst) Pe := aemeasurable_comp_fst_encMeasure hX qZX hY
  have hZ_Pe : AEMeasurable (Prod.snd : Ω × ζ → ζ) Pe := measurable_snd.aemeasurable
  have h1 := mutualInfoRV_prod_left_eq_add_condMutualInfoRV hX_Pe hY_Pe hZ_Pe
  have h2 := mutualInfoRV_prod_left_eq_add_condMutualInfoRV hZ_Pe hY_Pe hX_Pe
  have hswap : mutualInfoRV (fun p ↦ (Prod.snd p, (X ∘ Prod.fst) p)) (Y ∘ Prod.fst) Pe =
      mutualInfoRV (fun p ↦ ((X ∘ Prod.fst) p, Prod.snd p)) (Y ∘ Prod.fst) Pe := by
    refine le_antisymm ?_ ?_
    · simpa [Function.comp_def] using mutualInfoRV_comp_le (hX_Pe.prodMk hZ_Pe) hY_Pe
        (f := Prod.swap) measurable_swap (g := id) measurable_id
    · simpa [Function.comp_def] using mutualInfoRV_comp_le (hZ_Pe.prodMk hX_Pe) hY_Pe
        (f := Prod.swap) measurable_swap (g := id) measurable_id
  have hmarkov : condMutualInfoRV Prod.snd (Y ∘ Prod.fst) (X ∘ Prod.fst) Pe = 0 :=
    condMutualInfoRV_latent_target_given_features X hX Y P hY qZX
  have hXY_eq : mutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Pe = mutualInfoRV X Y P := by
    rw [mutualInfoRV_def, mutualInfoRV_def]
    congr 1
    rw [show (fun p : Ω × ζ ↦ ((X ∘ Prod.fst) p, (Y ∘ Prod.fst) p)) =
        (fun ω ↦ (X ω, Y ω)) ∘ Prod.fst from rfl,
      ← AEMeasurable.map_map_of_aemeasurable _ measurable_fst.aemeasurable]
    · change (Pe.fst).map (fun ω ↦ (X ω, Y ω)) = _
      rw [fst_encMeasure]
    · change AEMeasurable (fun ω ↦ (X ω, Y ω)) Pe.fst
      rw [fst_encMeasure]
      exact hX.aemeasurable.prodMk hY
  rw [hswap, h2, hmarkov, add_zero, hXY_eq, mutualInfoRV_comm hZ_Pe hY_Pe] at h1
  rw [add_comm, ← h1]

/-- Real-valued subtraction form of the information-loss chain rule (`appendix.tex:194`) when
$I(X; Y) < \infty$: $I(X; Y \mid Z) = I(X; Y) - I(Y; Z)$. -/
theorem toReal_enc_condMutualInfoRV_eq_sub
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace ζ] [Nonempty ζ]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX]
    (hfin : mutualInfoRV X Y P ≠ ∞) :
    (condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX)).toReal =
      (mutualInfoRV X Y P).toReal -
        (mutualInfoRV (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX)).toReal := by
  have hsum := enc_condMutualInfoRV_add_mutualInfoRV X hX Y P hY qZX
  have h1 : condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
      (encMeasure P X hX qZX) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (hsum ▸ le_self_add)
  have h2 : mutualInfoRV (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (hsum ▸ le_add_self)
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add h1 h2] at hreal
  linarith

/-- **Information-loss chain rule on the training distribution (`appendix.tex:194`)**:
$I_{t=1}(X; Y \mid Z) + I_{t=1}(Y; Z) = I_{t=1}(X; Y)$, holding unconditionally even if
$P(T = \mathrm{true}) = 0$. -/
theorem enc_train_condMutualInfoRV_add_mutualInfoRV
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace ζ] [Nonempty ζ]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (T : Ω → Bool)
    (P : Measure Ω) [IsFiniteMeasure P] (hY : AEMeasurable Y P)
    (qZX : Kernel α ζ) [IsMarkovKernel qZX] :
    condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
          (encMeasure (trainMeasure T P) X hX qZX) +
        mutualInfoRV (Y ∘ Prod.fst) Prod.snd (encMeasure (trainMeasure T P) X hX qZX) =
      mutualInfoRV X Y (trainMeasure T P) := by
  by_cases hT0 : P (T ⁻¹' {true}) = 0
  · have htr : trainMeasure T P = 0 := by
      rw [trainMeasure_def, ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hT0]
    have hPe : encMeasure (trainMeasure T P) X hX qZX = 0 := by
      rw [htr, encMeasure_def, Measure.compProd_zero_left]
    have h1 : condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
        (encMeasure (trainMeasure T P) X hX qZX) = 0 :=
      condMutualInfoRV_eq_zero_of_eq_zero (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd hPe
    have h2 : mutualInfoRV (Y ∘ Prod.fst) Prod.snd
        (encMeasure (trainMeasure T P) X hX qZX) = 0 := by
      rw [mutualInfoRV_def, hPe, Measure.map_zero, mutualInfo_zero]
    have h3 : mutualInfoRV X Y (trainMeasure T P) = 0 := by
      rw [mutualInfoRV_def, htr, Measure.map_zero, mutualInfo_zero]
    rw [h1, h2, h3, add_zero]
  · have : IsProbabilityMeasure (trainMeasure T P) := isProbabilityMeasure_trainMeasure hT0
    exact enc_condMutualInfoRV_add_mutualInfoRV X hX Y (trainMeasure T P)
      (hY.mono_ac (trainMeasure_ac T P)) qZX

/-- Real-valued subtraction form of the training-distribution information-loss chain rule when
$I_{t=1}(X; Y) < \infty$. -/
theorem toReal_enc_train_condMutualInfoRV_eq_sub
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace ζ] [Nonempty ζ]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (T : Ω → Bool)
    (P : Measure Ω) [IsFiniteMeasure P] (hY : AEMeasurable Y P)
    (qZX : Kernel α ζ) [IsMarkovKernel qZX]
    (hfin : mutualInfoRV X Y (trainMeasure T P) ≠ ∞) :
    (condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
        (encMeasure (trainMeasure T P) X hX qZX)).toReal =
      (mutualInfoRV X Y (trainMeasure T P)).toReal -
        (mutualInfoRV (Y ∘ Prod.fst) Prod.snd (encMeasure (trainMeasure T P) X hX qZX)).toReal := by
  have hsum := enc_train_condMutualInfoRV_add_mutualInfoRV X hX Y T P hY qZX
  have h1 : condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
      (encMeasure (trainMeasure T P) X hX qZX) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (hsum ▸ le_self_add)
  have h2 : mutualInfoRV (Y ∘ Prod.fst) Prod.snd (encMeasure (trainMeasure T P) X hX qZX) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (hsum ▸ le_add_self)
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add h1 h2] at hreal
  linarith

/-- **Equality at the true latent posterior (`appendix.tex:205`)**:
$I(X; Y \mid Z) = \mathrm{KL}(p_{Y|X} \Vert p_{Y|Z})$. -/
theorem condMutualInfoRV_eq_encLatentKlDiv_condDistrib
    [StandardBorelSpace α] [Nonempty α]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX] :
    condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX) =
      encLatentKlDiv X hX Y P qZX
        (condDistrib (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX)) := by
  rw [encLatentKlDiv_eq_condMutualInfoRV_add_condKlDiv X hX Y P hY qZX
    (condDistrib (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX)), condKlDiv_self, add_zero]

/-- **Equation (206) (`appendix.tex:206`)**: for any variational classifier `qYZ`,
$I(X; Y \mid Z) + \mathrm{KL}(p_{Y|Z} \Vert q_{Y|Z}) = \mathrm{KL}(p_{Y|X} \Vert q_{Y|Z})$. -/
theorem condMutualInfoRV_add_condKlDiv_eq_encLatentKlDiv
    [StandardBorelSpace α] [Nonempty α]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX]
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] :
    condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX) +
        condKlDiv ((encMeasure P X hX qZX).map Prod.snd)
          (condDistrib (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX)) qYZ =
      encLatentKlDiv X hX Y P qZX qYZ :=
  (encLatentKlDiv_eq_condMutualInfoRV_add_condKlDiv X hX Y P hY qZX qYZ).symm

/-- Real-valued subtraction form of Equation (206) when `encLatentKlDiv X hX Y P qZX qYZ < ∞`. -/
theorem toReal_condMutualInfoRV_eq_sub_condKlDiv
    [StandardBorelSpace α] [Nonempty α]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX]
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ]
    (hfin : encLatentKlDiv X hX Y P qZX qYZ ≠ ∞) :
    (condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX)).toReal =
      (encLatentKlDiv X hX Y P qZX qYZ).toReal -
        (condKlDiv ((encMeasure P X hX qZX).map Prod.snd)
          (condDistrib (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX)) qYZ).toReal := by
  have hsum := condMutualInfoRV_add_condKlDiv_eq_encLatentKlDiv X hX Y P hY qZX qYZ
  have h1 : condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
      (encMeasure P X hX qZX) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (hsum ▸ le_self_add)
  have h2 : condKlDiv ((encMeasure P X hX qZX).map Prod.snd)
      (condDistrib (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX)) qYZ ≠ ∞ :=
    ne_top_of_le_ne_top hfin (hsum ▸ le_add_self)
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add h1 h2] at hreal
  linarith

/-- **Variational upper bound on information loss (`appendix.tex:207`)**:
$I(X; Y \mid Z) \le \mathrm{KL}(p_{Y|X} \Vert q_{Y|Z})$. -/
theorem condMutualInfoRV_le_encLatentKlDiv
    [StandardBorelSpace α] [Nonempty α]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX]
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] :
    condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX) ≤
      encLatentKlDiv X hX Y P qZX qYZ := by
  rw [← condMutualInfoRV_add_condKlDiv_eq_encLatentKlDiv X hX Y P hY qZX qYZ]
  exact le_self_add

/-- **Variational characterization (`appendix.tex:211`)**: $I(X; Y \mid Z)$ is the infimum of
`encLatentKlDiv X hX Y P qZX qYZ` over all Markov latent classifiers `qYZ`, attained at
`qYZ = condDistrib (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX)`. -/
theorem condMutualInfoRV_eq_iInf_encLatentKlDiv
    [StandardBorelSpace α] [Nonempty α]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX] :
    condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX) =
      ⨅ (qYZ : Kernel ζ β) (_ : IsMarkovKernel qYZ), encLatentKlDiv X hX Y P qZX qYZ := by
  refine le_antisymm (le_iInf₂ fun qYZ _ ↦ condMutualInfoRV_le_encLatentKlDiv X hX Y P hY qZX qYZ)
    ?_
  refine iInf₂_le_of_le (condDistrib (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX)) inferInstance
    ?_
  exact (condMutualInfoRV_eq_encLatentKlDiv_condDistrib X hX Y P hY qZX).ge

/-- Training-distribution specialization of `appendix.tex:205`: equality at `qYZ = p^{t=1}_{Y|Z}`.
-/
theorem train_condMutualInfoRV_eq_encLatentKlDiv_condDistrib
    [StandardBorelSpace α] [Nonempty α]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (T : Ω → Bool) (P : Measure Ω)
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX] :
    condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
        (encMeasure (trainMeasure T P) X hX qZX) =
      encLatentKlDiv X hX Y (trainMeasure T P) qZX
        (condDistrib (Y ∘ Prod.fst) Prod.snd (encMeasure (trainMeasure T P) X hX qZX)) :=
  condMutualInfoRV_eq_encLatentKlDiv_condDistrib X hX Y (trainMeasure T P)
    (hY.mono_ac (trainMeasure_ac T P)) qZX

/-- Training-distribution specialization of `appendix.tex:206` (`eq:bounds_info`). -/
theorem train_condMutualInfoRV_add_condKlDiv_eq_encLatentKlDiv
    [StandardBorelSpace α] [Nonempty α]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (T : Ω → Bool) (P : Measure Ω)
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX]
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] :
    condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
          (encMeasure (trainMeasure T P) X hX qZX) +
        condKlDiv ((encMeasure (trainMeasure T P) X hX qZX).map Prod.snd)
          (condDistrib (Y ∘ Prod.fst) Prod.snd (encMeasure (trainMeasure T P) X hX qZX)) qYZ =
      encLatentKlDiv X hX Y (trainMeasure T P) qZX qYZ :=
  condMutualInfoRV_add_condKlDiv_eq_encLatentKlDiv X hX Y (trainMeasure T P)
    (hY.mono_ac (trainMeasure_ac T P)) qZX qYZ

/-- Training-distribution specialization of `appendix.tex:207`:
$I_{t=1}(X; Y \mid Z) \le \mathrm{KL}(p^{t=1}_{Y|X} \Vert q_{Y|Z})$. -/
theorem train_condMutualInfoRV_le_encLatentKlDiv
    [StandardBorelSpace α] [Nonempty α]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (T : Ω → Bool) (P : Measure Ω)
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX]
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] :
    condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
        (encMeasure (trainMeasure T P) X hX qZX) ≤
      encLatentKlDiv X hX Y (trainMeasure T P) qZX qYZ :=
  condMutualInfoRV_le_encLatentKlDiv X hX Y (trainMeasure T P)
    (hY.mono_ac (trainMeasure_ac T P)) qZX qYZ

/-- Training-distribution variational infimum characterization (`eq:bounds_info`,
`framework.tex:106-108`): minimizing training information loss over encoders `qZX` equals the
joint infimum of `encLatentKlDiv` over `(qZX, qYZ)`. -/
theorem iInf_train_condMutualInfoRV_eq_iInf_encLatentKlDiv
    [StandardBorelSpace α] [Nonempty α]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (T : Ω → Bool) (P : Measure Ω)
    (hY : AEMeasurable Y P) :
    (⨅ (qZX : Kernel α ζ) (_ : IsMarkovKernel qZX),
      condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
        (encMeasure (trainMeasure T P) X hX qZX)) =
      ⨅ (qZX : Kernel α ζ) (_ : IsMarkovKernel qZX) (qYZ : Kernel ζ β) (_ : IsMarkovKernel qYZ),
        encLatentKlDiv X hX Y (trainMeasure T P) qZX qYZ := by
  refine iInf_congr fun qZX ↦ iInf_congr fun _ ↦ ?_
  exact condMutualInfoRV_eq_iInf_encLatentKlDiv X hX Y (trainMeasure T P)
    (hY.mono_ac (trainMeasure_ac T P)) qZX

/-- Training-distribution variational upper bound (`eq:bounds_info`, `framework.tex:107`):
$\inf_{q_{Z|X}} I_{t=1}(X; Y \mid Z) \le \mathrm{KL}(p^{t=1}_{Y|X} \Vert q_{Y|Z})$. -/
theorem iInf_train_condMutualInfoRV_le_encLatentKlDiv
    [StandardBorelSpace α] [Nonempty α]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (T : Ω → Bool) (P : Measure Ω)
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX]
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] :
    (⨅ (qZX' : Kernel α ζ) (_ : IsMarkovKernel qZX'),
      condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
        (encMeasure (trainMeasure T P) X hX qZX')) ≤
      encLatentKlDiv X hX Y (trainMeasure T P) qZX qYZ :=
  (iInf₂_le qZX ‹_›).trans (train_condMutualInfoRV_le_encLatentKlDiv X hX Y T P hY qZX qYZ)

end AppendixB5

end Papers.arxiv_2106_03783
