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

public import Papers.arxiv_2106_03783.CriteriaAndPriorShift
public import Papers.arxiv_2106_03783.Defs
public import Papers.arxiv_2106_03783.FrameworkBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Conditional KL Characterization and Graphical Model Witnesses (`arXiv:2106.03783v2`)

This module formalizes the conditional Kullback–Leibler characterizations of mutual information
and conditional mutual information from Appendix A.3, the non-IID selection witness from
Section 1.2, and the Figure 1(b) DAG vanishing theorem, strict/reverse ordering witnesses, and
Information Bottleneck concept-shift witness from Sections 1.2 and 3.1 of Federici, Tomioka,
and Forré, *"An Information-theoretic Approach to Distribution Shifts"* (`arXiv:2106.03783v2`),
along with reusable finite-`PMF` and `encMeasure` helper lemmas.

## Main declarations

* `mutualInfoRV_eq_condKlDiv_right`, `mutualInfoRV_eq_condKlDiv_left`,
  `condMutualInfoRV_eq_condKlDiv_right`, `condMutualInfoRV_eq_condKlDiv_left`: Appendix A.3
  conditional KL characterizations of `mutualInfoRV` and `condMutualInfoRV`.
* `section12_non_iid_selection_witness`: Section 1.2 witness showing `T = f(E, N)` with
  `N ⟂ᵢ[P] (X, (Y, E))` and `Y ⟂ᵢ[P] X` can still induce positive distribution shift and
  concept shift.
* `fig1b_condMutualInfoRV_eq_zero`, `fig1b_strict_chain_witness`, `fig1b_reverse_witness`:
  Figure 1(b) DAG vanishing theorem, strict chain `0 = I(Y; T | X₁) < I(Y; T | X₁, X₂) <
  I(Y; T | X₂)`, and reverse witness `0 = I(Y; T | X₁) ≤ I(Y; T | X₂) < I(Y; T | X₁, X₂)`.
* `pmf_real_pre₁`, `pmf_real_pre₂`, `cond_pmf_real_pre₁`, `cond_pmf_real_pre₂`: shared finite-`PMF`
  marginal and conditional preimage probability evaluators reused across witness modules.
* `ib_discarding_can_increase_concept_shift`: Section 3.1 Information Bottleneck witness showing
  that discarding feature information can strictly increase concept shift.

## Source correspondence

* Appendix A.3 (`sections/neurips/appendix.tex:20-35`): `mutualInfoRV_eq_condKlDiv_*`,
  `condMutualInfoRV_eq_condKlDiv_*`.
* Section 1.2 & Figure 1(b) (`sections/neurips/framework.tex:33, 47-51`,
  `figures/graphical_model_1.tex`): `section12_non_iid_selection_witness`, `fig1b_*`.
* Section 3.1 (`sections/neurips/criteria.tex:17`): `ib_discarding_can_increase_concept_shift`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_03783

/-! ### Reusable finite-PMF, encoder, and conditional mutual information helpers -/

section Helpers

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma map_swap_compProd_comap_snd {α β ζ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace ζ]
    (ν : Measure ζ) [SFinite ν] (κ : Kernel ζ α) [IsSFiniteKernel κ]
    (η : Kernel ζ β) [IsSFiniteKernel η] (e : (α × ζ) × β ≃ᵐ ζ × (α × β))
    (he : ∀ p, e p = (p.1.2, (p.1.1, p.2))) :
    (((ν ⊗ₘ κ).map Prod.swap) ⊗ₘ (η.comap Prod.snd measurable_snd)).map e = ν ⊗ₘ (κ ×ₖ η) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, Measure.compProd_apply (e.measurable hs),
    Measure.compProd_apply hs]
  have hmeas : Measurable (fun p : α × ζ ↦
      (η.comap Prod.snd measurable_snd) p (Prod.mk p ⁻¹' (e ⁻¹' s))) :=
    Kernel.measurable_kernel_prodMk_left (e.measurable hs)
  have hmeas' : Measurable (fun a : ζ × α ↦
      (η.comap Prod.snd measurable_snd) a.swap (Prod.mk a.swap ⁻¹' (e ⁻¹' s))) :=
    hmeas.comp measurable_swap
  rw [lintegral_map hmeas measurable_swap, Measure.lintegral_compProd hmeas']
  refine lintegral_congr fun z ↦ ?_
  rw [Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left hs)]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.comap_apply]; congr 1; ext y; simp [he]

/-- `trainMeasure T P` is absolutely continuous with respect to `P`. -/
theorem trainMeasure_ac {Ω : Type*} [MeasurableSpace Ω] (T : Ω → Bool) (P : Measure Ω) :
    trainMeasure T P ≪ P := by
  rw [trainMeasure_def]; exact cond_absolutelyContinuous

/-- `testMeasure T P` is absolutely continuous with respect to `P`. -/
theorem testMeasure_ac {Ω : Type*} [MeasurableSpace Ω] (T : Ω → Bool) (P : Measure Ω) :
    testMeasure T P ≪ P := by
  rw [testMeasure_def]; exact cond_absolutelyContinuous

/-- First projection from `encMeasure P X hX qZX` to `P` is quasi-measure-preserving. -/
theorem quasiMeasurePreserving_fst_encMeasure {Ω α ζ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace ζ] (P : Measure Ω) [SFinite P] (X : Ω → α)
    (hX : Measurable X) (qZX : Kernel α ζ) [IsMarkovKernel qZX] :
    QuasiMeasurePreserving (Prod.fst : Ω × ζ → Ω) (encMeasure P X hX qZX) P :=
  ⟨measurable_fst.aemeasurable, by change (encMeasure P X hX qZX).fst ≪ P; rw [fst_encMeasure]⟩

/-- `encMeasure` on `trainMeasure T P` vanishes when `P (T ⁻¹' {true}) = 0`. -/
theorem encMeasure_train_eq_zero {Ω α ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace ζ] {T : Ω → Bool} {P : Measure Ω} {X : Ω → α} (hX : Measurable X)
    (qZX : Kernel α ζ) (hT0 : P (T ⁻¹' {true}) = 0) :
    encMeasure (trainMeasure T P) X hX qZX = 0 := by
  rw [encMeasure_def, trainMeasure_def, cond_eq_zero_of_meas_eq_zero hT0,
    Measure.compProd_zero_left]

/-- Congruence of `condMutualInfoRV` in the underlying measure. -/
theorem condMutualInfoRV_congr_measure {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    {P₁ P₂ : Measure Ω} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂] (h : P₁ = P₂) :
    condMutualInfoRV X Y Z P₁ = condMutualInfoRV X Y Z P₂ := by
  subst h; rfl

/-- Equality of `condMutualInfoRV` when the joint pushforward laws `(U, (X, Y))` coincide. -/
theorem condMutualInfoRV_eq_of_map_eq {Ω₁ Ω₂ α β γ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ]
    {X₁ : Ω₁ → α} {Y₁ : Ω₁ → β} {U₁ : Ω₁ → γ} {P₁ : Measure Ω₁} [IsFiniteMeasure P₁]
    {X₂ : Ω₂ → α} {Y₂ : Ω₂ → β} {U₂ : Ω₂ → γ} {P₂ : Measure Ω₂} [IsFiniteMeasure P₂]
    (h : P₁.map (fun ω ↦ (U₁ ω, (X₁ ω, Y₁ ω))) = P₂.map (fun ω ↦ (U₂ ω, (X₂ ω, Y₂ ω)))) :
    condMutualInfoRV X₁ Y₁ U₁ P₁ = condMutualInfoRV X₂ Y₂ U₂ P₂ := by
  rw [condMutualInfoRV_def, condMutualInfoRV_def]
  set ρ₁ := P₁.map fun ω ↦ (U₁ ω, (X₁ ω, Y₁ ω))
  set ρ₂ := P₂.map fun ω ↦ (U₂ ω, (X₂ ω, Y₂ ω))
  change ∫⁻ z, mutualInfo (ρ₁.condKernel z) ∂ρ₁.fst =
    ∫⁻ z, mutualInfo (ρ₂.condKernel z) ∂ρ₂.fst
  have hdis : ρ₁ = ρ₁.fst ⊗ₘ ρ₂.condKernel := by
    rw [h]; exact (ρ₂.disintegrate ρ₂.condKernel).symm
  have hae : ρ₂.condKernel =ᵐ[ρ₁.fst] ρ₁.condKernel :=
    eq_condKernel_of_measure_eq_compProd ρ₂.condKernel hdis
  have hae' : (fun z ↦ mutualInfo (ρ₁.condKernel z)) =ᵐ[ρ₁.fst]
      fun z ↦ mutualInfo (ρ₂.condKernel z) := by
    filter_upwards [hae] with z hz; rw [hz]
  rw [lintegral_congr_ae hae', h]

/-- Scaling a finite measure scales `condMutualInfoRV` by the same factor. -/
theorem condMutualInfoRV_smul {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} (c : ℝ≥0∞) (μ : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure (c • μ)]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (hZ : AEMeasurable Z μ) :
    condMutualInfoRV X Y Z (c • μ) = c * condMutualInfoRV X Y Z μ := by
  rw [condMutualInfoRV_def, condMutualInfoRV_def]
  set ρ₁ := (c • μ).map fun ω ↦ (Z ω, (X ω, Y ω))
  set ρ := μ.map fun ω ↦ (Z ω, (X ω, Y ω))
  change ∫⁻ z, mutualInfo (ρ₁.condKernel z) ∂ρ₁.fst =
    c * ∫⁻ z, mutualInfo (ρ.condKernel z) ∂ρ.fst
  have hm : AEMeasurable (fun ω ↦ (Z ω, (X ω, Y ω))) μ := hZ.prodMk (hX.prodMk hY)
  have hρ₁ : ρ₁ = c • ρ := Measure.map_smul c hm
  have hfst : ρ₁.fst = c • ρ.fst := by
    rw [hρ₁]; exact Measure.map_smul c measurable_fst.aemeasurable
  have hdis : ρ₁ = ρ₁.fst ⊗ₘ ρ.condKernel := by
    rw [hfst, Measure.compProd_smul_left, hρ₁]
    exact congrArg (c • ·) (ρ.disintegrate ρ.condKernel).symm
  have hck : ρ.condKernel =ᵐ[ρ₁.fst] ρ₁.condKernel :=
    eq_condKernel_of_measure_eq_compProd ρ.condKernel hdis
  have hck' : (fun z ↦ mutualInfo (ρ₁.condKernel z)) =ᵐ[ρ₁.fst]
      fun z ↦ mutualInfo (ρ.condKernel z) := by
    filter_upwards [hck] with z hz; rw [hz]
  rw [lintegral_congr_ae hck', hfst, lintegral_smul_measure, smul_eq_mul]

/-- Under a deterministic encoder `Kernel.deterministic g hg`, `p.2 = g (X p.1)` a.e. -/
theorem snd_ae_eq_encMeasure_deterministic {Ω α ζ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace ζ] [MeasurableEq ζ]
    (Q : Measure Ω) [SFinite Q] (X : Ω → α) (hX : Measurable X)
    (g : α → ζ) (hg : Measurable g) :
    (Prod.snd : Ω × ζ → ζ) =ᵐ[encMeasure Q X hX (Kernel.deterministic g hg)]
      fun p ↦ g (X p.1) := by
  have hs : MeasurableSet {p : Ω × ζ | p.2 ≠ g (X p.1)} :=
    (measurableSet_eq_fun measurable_snd (hg.comp (hX.comp measurable_fst))).compl
  rw [Filter.EventuallyEq, ae_iff]
  change encMeasure Q X hX (Kernel.deterministic g hg) {p : Ω × ζ | p.2 ≠ g (X p.1)} = 0
  rw [encMeasure_def, Measure.compProd_apply hs]
  refine lintegral_eq_zero_iff' (Kernel.measurable_kernel_prodMk_left hs).aemeasurable
    |>.mpr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Kernel.comap_apply, Kernel.deterministic_apply,
    Measure.dirac_apply' _ (measurable_prodMk_left hs)]
  simp

/-- Pushforward of `encMeasure` under a deterministic encoder collapses to `Q.map`. -/
theorem map_encMeasure_deterministic {Ω α ζ δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace ζ] [MeasurableEq ζ] [MeasurableSpace δ]
    (Q : Measure Ω) [IsFiniteMeasure Q] (X : Ω → α) (hX : Measurable X)
    (g : α → ζ) (hg : Measurable g) (φ : Ω → ζ → δ)
    (hφ : Measurable fun p : Ω × ζ ↦ φ p.1 p.2) :
    (encMeasure Q X hX (Kernel.deterministic g hg)).map (fun p ↦ φ p.1 p.2) =
      Q.map (fun ω ↦ φ ω (g (X ω))) := by
  have h1 : (encMeasure Q X hX (Kernel.deterministic g hg)).map (fun p ↦ φ p.1 p.2) =
      (encMeasure Q X hX (Kernel.deterministic g hg)).map (fun p ↦ φ p.1 (g (X p.1))) :=
    Measure.map_congr ((snd_ae_eq_encMeasure_deterministic Q X hX g hg).mono
      fun p hp ↦ by dsimp only; rw [hp])
  have hφ' : Measurable (fun ω ↦ φ ω (g (X ω))) := hφ.comp (measurable_id.prodMk (hg.comp hX))
  rw [h1, show (fun p : Ω × ζ ↦ φ p.1 (g (X p.1))) = (fun ω ↦ φ ω (g (X ω))) ∘ Prod.fst
      from rfl, ← Measure.map_map hφ' measurable_fst]
  change (encMeasure Q X hX (Kernel.deterministic g hg)).fst.map _ = _
  rw [fst_encMeasure]

/-- Real singleton mass of a pushforward under `encMeasure` with a deterministic encoder. -/
theorem map_encMeasure_det_singleton_real {Ω α ζ γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace ζ] [MeasurableEq ζ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (Q : Measure Ω) [IsFiniteMeasure Q] (X : Ω → α)
    (hX : Measurable X) (g : α → ζ) (hg : Measurable g) (ψ : Ω → ζ → γ)
    (hψ : Measurable fun p : Ω × ζ ↦ ψ p.1 p.2) (c : γ) :
    ((encMeasure Q X hX (Kernel.deterministic g hg)).map (fun p ↦ ψ p.1 p.2)).real {c} =
      Q.real {ω | ψ ω (g (X ω)) = c} := by
  have hψ' : Measurable (fun ω ↦ ψ ω (g (X ω))) := hψ.comp (measurable_id.prodMk (hg.comp hX))
  rw [map_encMeasure_deterministic Q X hX g hg ψ hψ, Measure.real,
    Measure.map_apply hψ' (measurableSet_singleton c), ← Measure.real]
  rfl

/-- Construct a finite `PMF` from non-negative real weights summing to `1`. -/
def mkFintypePMF {α : Type*} [Fintype α] (w : α → ℝ)
    (hw_nonneg : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : α, w a = 1) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hw_nonneg a, hw_sum, ENNReal.ofReal_one]

/-- Pointwise evaluation of `mkFintypePMF`. -/
theorem mkFintypePMF_apply {α : Type*} [Fintype α] (w : α → ℝ)
    (hw_nonneg : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : α, w a = 1) (a : α) :
    mkFintypePMF w hw_nonneg hw_sum a = ENNReal.ofReal (w a) := by
  simp [mkFintypePMF]

/-- Real-valued pointwise evaluation of `mkFintypePMF`. -/
theorem mkFintypePMF_real {α : Type*} [Fintype α] (w : α → ℝ)
    (hw_nonneg : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : α, w a = 1) (a : α) :
    (mkFintypePMF w hw_nonneg hw_sum a).toReal = w a := by
  simp [mkFintypePMF_apply, ENNReal.toReal_ofReal (hw_nonneg a)]

/-- Bernoulli `PMF` on `Bool` with probability `a` on `false` and `1 - a` on `true`. -/
def boolPMF (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : PMF Bool :=
  mkFintypePMF (fun b ↦ if b = false then a else 1 - a)
    (fun b ↦ by cases b <;> simp [ha0, ha1]) (by simp)

/-- Real-valued pointwise evaluation of `boolPMF`. -/
theorem boolPMF_real (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (b : Bool) :
    (boolPMF a ha0 ha1 b).toReal = if b = false then a else 1 - a :=
  mkFintypePMF_real _ _ _ b

/-- Independent product of two `PMF`s. -/
def prodPMF {α β : Type*} (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind fun a ↦ q.map (a, ·)

private lemma prodPMF_apply {α β : Type*} (p : PMF α) (q : PMF β) (a : α) (b : β) :
    prodPMF p q (a, b) = p a * q b := by
  classical
  rw [prodPMF, PMF.bind_apply]
  refine (tsum_eq_single a fun x hx ↦ ?_).trans ?_
  · simp [PMF.map_apply, Prod.mk.injEq, hx.symm]
  · simp [PMF.map_apply]

/-- Real-valued pointwise evaluation of `prodPMF`. -/
theorem prodPMF_real_apply {α β : Type*} (p : PMF α) (q : PMF β) (a : α) (b : β) :
    (prodPMF p q (a, b)).toReal = (p a).toReal * (q b).toReal := by
  rw [prodPMF_apply, ENNReal.toReal_mul]

private lemma toMeasure_prodPMF {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF α) (q : PMF β) :
    (prodPMF p q).toMeasure = p.toMeasure.prod q.toMeasure := by
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), prodPMF_apply,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    p.toMeasure_apply_singleton _ (measurableSet_singleton _),
    q.toMeasure_apply_singleton _ (measurableSet_singleton _)]

/-- Under `prodPMF p q`, the second coordinate is independent of any measurable function of the
first coordinate. -/
theorem indepFun_snd_comp_fst {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Finite α] [Finite β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (p : PMF α) (q : PMF β) (f : α → γ) (hf : Measurable f) :
    (Prod.snd : α × β → β) ⟂ᵢ[(prodPMF p q).toMeasure] (fun ω ↦ f ω.1) := by
  rw [toMeasure_prodPMF]
  exact (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).symm.comp
    measurable_id hf

private lemma pmf_map_real_singleton {α γ : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [DecidableEq γ] (p : PMF α) (f : α → γ) (c : γ) :
    (p.toMeasure.map f).real {c} = ∑ a : α, if f a = c then (p a).toReal else 0 := by
  have hsum : (p.toMeasure.map f) {c} = ∑ a : α, if f a = c then p a else 0 := by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton c),
      p.toMeasure_apply_fintype]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : f a = c <;> simp [ha]
  rw [Measure.real, hsum, ENNReal.toReal_sum fun _ _ ↦ by split_ifs <;> simp [p.apply_ne_top]]
  exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp

/-- Real probability of `{a | P a}` under `p.toMeasure` as a finite sum. -/
theorem pmf_real_setOf {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (P : α → Prop) [DecidablePred P] :
    p.toMeasure.real {a | P a} = ∑ a : α, if P a then (p a).toReal else 0 := by
  rw [Measure.real, p.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun a _ ↦ by by_cases h : P a <;> simp [Set.indicator, h, p.apply_ne_top]]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases h : P a <;> simp [Set.indicator, h]

/-- Real probability of `f ⁻¹' {c}` under `p.toMeasure` as a finite sum. -/
theorem pmf_real_pre₁ {α γ : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq γ] (p : PMF α) (f : α → γ) (c : γ) :
    p.toMeasure.real (f ⁻¹' {c}) = ∑ a : α, if f a = c then (p a).toReal else 0 := by
  simpa [Set.preimage, Set.mem_singleton_iff] using pmf_real_setOf p (fun a ↦ f a = c)

/-- Real probability of `f ⁻¹' {c} ∩ g ⁻¹' {d}` under `p.toMeasure` as a finite sum. -/
theorem pmf_real_pre₂ {α γ δ : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq γ] [DecidableEq δ]
    (p : PMF α) (f : α → γ) (g : α → δ) (c : γ) (d : δ) :
    p.toMeasure.real (f ⁻¹' {c} ∩ g ⁻¹' {d}) =
      ∑ a : α, if f a = c ∧ g a = d then (p a).toReal else 0 := by
  rw [show f ⁻¹' {c} ∩ g ⁻¹' {d} = {a | f a = c ∧ g a = d} by ext a; simp, pmf_real_setOf]

/-- Real probability of a triple preimage intersection under `p.toMeasure` as a finite sum. -/
theorem pmf_real_pre₃ {α γ δ η : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq γ] [DecidableEq δ] [DecidableEq η]
    (p : PMF α) (f : α → γ) (g : α → δ) (h : α → η) (c : γ) (d : δ) (e : η) :
    p.toMeasure.real (f ⁻¹' {c} ∩ (g ⁻¹' {d} ∩ h ⁻¹' {e})) =
      ∑ a : α, if f a = c ∧ g a = d ∧ h a = e then (p a).toReal else 0 := by
  rw [show f ⁻¹' {c} ∩ (g ⁻¹' {d} ∩ h ⁻¹' {e}) = {a | f a = c ∧ g a = d ∧ h a = e} by
    ext a; simp, pmf_real_setOf]

/-- Conditional real probability of `{a | P a}` given `f a = c` under `p.toMeasure`. -/
theorem cond_pmf_real_pre {α γ : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq γ] (p : PMF α) (f : α → γ) (c : γ)
    (P : α → Prop) [DecidablePred P] :
    (ProbabilityTheory.cond p.toMeasure (f ⁻¹' {c})).real {a | P a} =
      (∑ a : α, if f a = c ∧ P a then (p a).toReal else 0) /
        (∑ a : α, if f a = c then (p a).toReal else 0) := by
  rw [Measure.real, ProbabilityTheory.cond_apply (Set.toFinite _).measurableSet,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm,
    show f ⁻¹' {c} ∩ {a | P a} = {a | f a = c ∧ P a} by ext a; simp,
    ← Measure.real, ← Measure.real, pmf_real_setOf, pmf_real_pre₁]

/-- Conditional real probability of `g a = d` given `f a = c` under `p.toMeasure`. -/
theorem cond_pmf_real_pre₁ {α γ δ : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq γ] [DecidableEq δ]
    (p : PMF α) (f : α → γ) (g : α → δ) (c : γ) (d : δ) :
    (ProbabilityTheory.cond p.toMeasure (f ⁻¹' {c})).real (g ⁻¹' {d}) =
      (∑ a : α, if f a = c ∧ g a = d then (p a).toReal else 0) /
        (∑ a : α, if f a = c then (p a).toReal else 0) := by
  rw [show g ⁻¹' {d} = {a | g a = d} by ext a; simp, cond_pmf_real_pre]

/-- Conditional real probability of `g a = d ∧ h a = e` given `f a = c` under `p.toMeasure`. -/
theorem cond_pmf_real_pre₂ {α γ δ η : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq γ] [DecidableEq δ] [DecidableEq η]
    (p : PMF α) (f : α → γ) (g : α → δ) (h : α → η) (c : γ) (d : δ) (e : η) :
    (ProbabilityTheory.cond p.toMeasure (f ⁻¹' {c})).real (g ⁻¹' {d} ∩ h ⁻¹' {e}) =
      (∑ a : α, if f a = c ∧ g a = d ∧ h a = e then (p a).toReal else 0) /
        (∑ a : α, if f a = c then (p a).toReal else 0) := by
  rw [show g ⁻¹' {d} ∩ h ⁻¹' {e} = {a | g a = d ∧ h a = e} by ext a; simp, cond_pmf_real_pre]

/-- Conditional real probability of a triple intersection given `f a = c` under `p.toMeasure`. -/
theorem cond_pmf_real_pre₃ {α γ δ η θ : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq γ] [DecidableEq δ] [DecidableEq η] [DecidableEq θ]
    (p : PMF α) (f : α → γ) (g₁ : α → δ) (g₂ : α → η) (g₃ : α → θ)
    (c : γ) (d₁ : δ) (d₂ : η) (d₃ : θ) :
    (ProbabilityTheory.cond p.toMeasure (f ⁻¹' {c})).real
        (g₁ ⁻¹' {d₁} ∩ (g₂ ⁻¹' {d₂} ∩ g₃ ⁻¹' {d₃})) =
      (∑ a : α, if f a = c ∧ g₁ a = d₁ ∧ g₂ a = d₂ ∧ g₃ a = d₃ then (p a).toReal else 0) /
        (∑ a : α, if f a = c then (p a).toReal else 0) := by
  rw [show g₁ ⁻¹' {d₁} ∩ (g₂ ⁻¹' {d₂} ∩ g₃ ⁻¹' {d₃}) =
    {a | g₁ a = d₁ ∧ g₂ a = d₂ ∧ g₃ a = d₃} by ext a; simp, cond_pmf_real_pre]

private lemma toReal_condMutualInfoRV_eq_condMutualInfoRVReal {Ω α β γ : Type*}
    [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    (condMutualInfoRV X Y Z P).toReal = condMutualInfoRVReal X Y Z P := by
  have hreal := congrArg ENNReal.toReal (mutualInfoRV_prod_right_eq_add hX hY hZ)
  rw [ENNReal.toReal_add (mutualInfoRV_ne_top_of_fintype X Z P)
      (condMutualInfoRV_ne_top_of_finite_right X Y Z P),
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX (hY.prodMk hZ),
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hZ] at hreal
  rw [condMutualInfoRVReal_eq_cond_sub hX hY hZ]; linarith

/-- Finite-alphabet factorization characterization of `condMutualInfoRV X Y Z P = 0`. -/
theorem condMutualInfoRV_eq_zero_iff_fintype {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Finite α] [Finite β] [Finite γ]
    [MeasurableSpace α] [MeasurableSingletonClass α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoRV X Y Z P = 0 ↔
      ∀ (x : α) (y : β) (z : γ),
        P.real (X ⁻¹' {x} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) * P.real (Z ⁻¹' {z}) =
          P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z}) * P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β; have := Fintype.ofFinite γ
  have hzero : (condMutualInfoRV X Y Z P).toReal = 0 ↔ condMutualInfoRV X Y Z P = 0 := by
    simp [ENNReal.toReal_eq_zero_iff, condMutualInfoRV_ne_top_of_finite_right X Y Z P]
  rw [← hzero, toReal_condMutualInfoRV_eq_condMutualInfoRVReal hX hY hZ,
    condMutualInfoRVReal_eq_zero_iff hX hY hZ]

/-- Positivity of `condMutualInfoRV` from a single non-factorizing finite cell. -/
theorem condMutualInfoRV_pos_of_fintype_witness {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Finite α] [Finite β] [Finite γ]
    [MeasurableSpace α] [MeasurableSingletonClass α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (x : α) (y : β) (z : γ)
    (hne : P.real (X ⁻¹' {x} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) * P.real (Z ⁻¹' {z}) ≠
      P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z}) * P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) :
    0 < condMutualInfoRV X Y Z P :=
  pos_iff_ne_zero.mpr fun h0 ↦ hne ((condMutualInfoRV_eq_zero_iff_fintype hX hY hZ).mp h0 x y z)

/-- Positivity of `mutualInfoRV` from a single non-product cell. -/
theorem mutualInfoRV_pos_of_fintype_witness {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {a : α} {b : β} (ha : MeasurableSet ({a} : Set α)) (hb : MeasurableSet ({b} : Set β))
    (hne : P.real (X ⁻¹' {a} ∩ Y ⁻¹' {b}) ≠ P.real (X ⁻¹' {a}) * P.real (Y ⁻¹' {b})) :
    0 < mutualInfoRV X Y P := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ hne ?_
  have heq := indepFun_iff_measure_inter_preimage_eq_mul.mp
    ((mutualInfoRV_eq_zero_iff_indepFun hX hY).mp h0) {a} {b} ha hb
  have hr := congrArg ENNReal.toReal heq
  rwa [ENNReal.toReal_mul, ← Measure.real, ← Measure.real, ← Measure.real] at hr

/-- Convert a `Measure.real` equality to an `ENNReal` measure equality. -/
theorem measure_eq_of_real_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {s : Set Ω} {r : ℝ≥0}
    (hr : P.real s = (r : ℝ)) : P s = (r : ℝ≥0∞) := by
  have hval := congrArg ENNReal.ofReal hr
  rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P s), ENNReal.ofReal_coe_nnreal] at hval

/-- Positivity and strict upper bound `selectionMinWeight T P < 2⁻¹` from selection weights. -/
theorem selectionMinWeight_pos_lt_half {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Bool}
    {P : Measure Ω} [IsFiniteMeasure P] {a b : ℝ≥0} (ha0 : 0 < a) (hb0 : 0 < b)
    (hmin : (min a b : ℝ) < 1 / 2)
    (hf : P.real (T ⁻¹' {false}) = a) (ht : P.real (T ⁻¹' {true}) = b) :
    0 < selectionMinWeight T P ∧ selectionMinWeight T P < 2⁻¹ := by
  have hs : selectionMinWeight T P = ((min a b : ℝ≥0) : ℝ≥0∞) := by
    rw [selectionMinWeight_def, measure_eq_of_real_eq hf, measure_eq_of_real_eq ht,
      ENNReal.coe_min]
  rw [hs, show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by
    rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]]
  exact ⟨ENNReal.coe_pos.mpr (lt_min ha0 hb0),
    ENNReal.coe_lt_coe.mpr (by exact_mod_cast (by simpa [one_div] using hmin :
      ((min a b : ℝ≥0) : ℝ) < 2⁻¹))⟩

/-- Finite-alphabet independence from real cell factorization. -/
theorem indepFun_of_real_eq {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ x y, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = P.real (X ⁻¹' {x}) * P.real (Y ⁻¹' {y})) :
    X ⟂ᵢ[P] Y := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
  refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
  rw [Measure.map_apply (hX.prodMk hY) (measurableSet_singleton _),
    show (fun ω ↦ (X ω, Y ω)) ⁻¹' {(x, y)} = X ⁻¹' {x} ∩ Y ⁻¹' {y} by ext ω; simp,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.map_apply hX (measurableSet_singleton x),
    Measure.map_apply hY (measurableSet_singleton y)]
  have hreal := congrArg ENNReal.ofReal (h x y)
  rw [Measure.real, Measure.real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at hreal
  exact hreal

/-- Pointwise kernel equality at atoms of `μ` when `condKlDiv μ κ η = 0`. -/
theorem condDistrib_eq_of_condKlDiv_eq_zero {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace.CountableOrCountablyGenerated α β]
    {μ : Measure α} {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η]
    (h0 : condKlDiv μ κ η = 0) {x : α} (hx : μ {x} ≠ 0) : κ x = η x := by
  by_contra hne
  exact hx (measure_mono_null (Set.singleton_subset_iff.mpr hne)
    (ae_iff.mp (condKlDiv_eq_zero_iff.mp h0)))

/-- Singleton evaluation of a composition product `ν ⊗ₘ κ`. -/
theorem compProd_singleton {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (ν : Measure α) [SFinite ν] (κ : Kernel α β) [IsSFiniteKernel κ] (x : α) (y : β) :
    (ν ⊗ₘ κ) {(x, y)} = ν {x} * κ x {y} := by
  rw [Measure.compProd_apply (measurableSet_singleton _)]
  have hfn : (fun a : α ↦ κ a (Prod.mk a ⁻¹' ({(x, y)} : Set (α × β)))) =
      Set.indicator {x} (fun _ ↦ κ x {y}) := by
    ext a
    by_cases h : a = x
    · subst h; rw [show Prod.mk a ⁻¹' ({(a, y)} : Set (α × β)) = {y} by ext z; simp]; simp
    · simp [h, show Prod.mk a ⁻¹' ({(x, y)} : Set (α × β)) = ∅ by ext z; simp [h]]
  rw [hfn, lintegral_indicator_const (measurableSet_singleton x), mul_comm]

/-- Joint singleton factorization into marginal and `condDistrib`. -/
theorem compProd_condDistrib_singleton {Ω γ δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] [MeasurableSpace δ]
    [StandardBorelSpace δ] [Nonempty δ] [MeasurableSingletonClass δ] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : Ω → γ} {X : Ω → δ} (hY : AEMeasurable Y μ)
    (hX : AEMeasurable X μ) (y : γ) (x : δ) :
    μ.map (fun ω ↦ (Y ω, X ω)) {(y, x)} = μ.map Y {y} * condDistrib X Y μ y {x} := by
  have hval := congrArg (fun m : Measure (γ × δ) ↦ m {(y, x)})
    (compProd_map_condDistrib (μ := μ) hY hX).symm
  rwa [compProd_singleton] at hval

/-- Almost-everywhere characterization on finite discrete spaces via singleton support. -/
theorem ae_iff_fintype_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {ν : Measure α} {P : α → Prop} :
    (∀ᵐ a ∂ν, P a) ↔ ∀ a, ν {a} ≠ 0 → P a := by
  rw [ae_iff]
  refine ⟨fun h a ha ↦ by_contra fun hna ↦
      ha (measure_mono_null (Set.singleton_subset_iff.mpr hna) h),
    fun h ↦ ?_⟩
  rw [← (Set.toFinite {a | ¬P a}).coe_toFinset, ← sum_measure_singleton]
  exact Finset.sum_eq_zero fun a ha ↦ by_contra fun ha0 ↦
    absurd (h a ha0) ((Set.toFinite _).mem_toFinset.mp ha)

private lemma log_rat (q : ℝ) (c2 c3 c5 c7 c19 c61 : ℤ)
    (hq : q = (2 : ℝ) ^ c2 * 3 ^ c3 * 5 ^ c5 * 7 ^ c7 * 19 ^ c19 * 61 ^ c61) :
    Real.log q = c2 * Real.log 2 + c3 * Real.log 3 + c5 * Real.log 5 +
      c7 * Real.log 7 + c19 * Real.log 19 + c61 * Real.log 61 := by
  rw [hq, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_zpow, Real.log_zpow, Real.log_zpow, Real.log_zpow, Real.log_zpow, Real.log_zpow]

private lemma toReal_condMutualInfoRV_eq_joint_fintype {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    (condMutualInfoRV X Y Z P).toReal =
      shannonEntropyRVReal (fun ω ↦ (X ω, Z ω)) P +
        shannonEntropyRVReal (fun ω ↦ (Y ω, Z ω)) P -
        shannonEntropyRVReal (fun ω ↦ ((X ω, Y ω), Z ω)) P -
        shannonEntropyRVReal Z P := by
  rw [toReal_condMutualInfoRV_eq_condMutualInfoRVReal hX.aemeasurable hY.aemeasurable
      hZ.aemeasurable,
    condMutualInfoRVReal_eq_joint hX.aemeasurable hY.aemeasurable hZ.aemeasurable]

end Helpers

/-! ### Appendix A.3: Conditional KL characterization of mutual information -/

section AppendixA3

variable {Ω α β ε : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace ε]

/-- **Appendix A.3**: mutual information equals the conditional KL divergence of
`condDistrib Y X P` against the marginal law `P.map Y`:
$I(X; Y) = \mathrm{KL}(p(y \mid x) \Vert p(y))$. -/
theorem mutualInfoRV_eq_condKlDiv_right
    [StandardBorelSpace β] [Nonempty β] [MeasurableSpace.CountableOrCountablyGenerated α β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P = condKlDiv (P.map X) (condDistrib Y X P) (Kernel.const α (P.map Y)) := by
  rw [mutualInfoRV_def, mutualInfo_def, condKlDiv_eq_klDiv_compProd,
    compProd_map_condDistrib hX hY, Measure.compProd_const,
    Measure.fst_map_prodMk₀ hX hY, Measure.snd_map_prodMk₀ hX hY]

/-- **Appendix A.3**: mutual information equals the conditional KL divergence of
`condDistrib X Y P` against the marginal law `P.map X`:
$I(X; Y) = \mathrm{KL}(p(x \mid y) \Vert p(x))$. -/
theorem mutualInfoRV_eq_condKlDiv_left
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace.CountableOrCountablyGenerated β α]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P = condKlDiv (P.map Y) (condDistrib X Y P) (Kernel.const β (P.map X)) := by
  have hmap : (P.map fun ω ↦ (X ω, Y ω)).map MeasurableEquiv.prodComm =
      P.map fun ω ↦ (Y ω, X ω) := by
    rw [AEMeasurable.map_map_of_aemeasurable
      MeasurableEquiv.prodComm.measurable.aemeasurable (hX.prodMk hY)]
    rfl
  have hfst : (P.map fun ω ↦ (Y ω, X ω)).fst = (P.map fun ω ↦ (X ω, Y ω)).snd := by
    rw [Measure.fst_map_prodMk₀ hY hX, Measure.snd_map_prodMk₀ hX hY]
  have hsnd : (P.map fun ω ↦ (Y ω, X ω)).snd = (P.map fun ω ↦ (X ω, Y ω)).fst := by
    rw [Measure.snd_map_prodMk₀ hY hX, Measure.fst_map_prodMk₀ hX hY]
  have hswap : mutualInfo (P.map fun ω ↦ (X ω, Y ω)) = mutualInfo (P.map fun ω ↦ (Y ω, X ω)) := by
    rw [mutualInfo_def, mutualInfo_def, hfst, hsnd, ← hmap,
      show (P.map fun ω ↦ (X ω, Y ω)).snd.prod (P.map fun ω ↦ (X ω, Y ω)).fst =
        ((P.map fun ω ↦ (X ω, Y ω)).fst.prod (P.map fun ω ↦ (X ω, Y ω)).snd).map
          MeasurableEquiv.prodComm from Measure.prod_swap.symm,
      klDiv_map_measurableEquiv _ _ MeasurableEquiv.prodComm]
  rw [mutualInfoRV_def, hswap, ← mutualInfoRV_def]
  exact mutualInfoRV_eq_condKlDiv_right hY hX

/-- **Appendix A.3**: conditional mutual information equals the conditional KL divergence of
`condDistrib Y (X, E) P` against `condDistrib Y E P` lifted to `α × ε`:
$I(X; Y \mid E) = \mathrm{KL}(p(y \mid x, e) \Vert p(y \mid e))$. -/
theorem condMutualInfoRV_eq_condKlDiv_right
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace.CountableOrCountablyGenerated (α × ε) β]
    {X : Ω → α} {Y : Ω → β} {E : Ω → ε} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hE : AEMeasurable E P) :
    condMutualInfoRV X Y E P =
      condKlDiv (P.map fun ω ↦ (X ω, E ω)) (condDistrib Y (fun ω ↦ (X ω, E ω)) P)
        ((condDistrib Y E P).comap Prod.snd measurable_snd) := by
  let e : (α × ε) × β ≃ᵐ ε × (α × β) :=
    { toEquiv :=
        { toFun := fun p ↦ (p.1.2, (p.1.1, p.2))
          invFun := fun q ↦ ((q.2.1, q.1), q.2.2)
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
      measurable_toFun := measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)
      measurable_invFun := (measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd }
  have h1 : ((P.map fun ω ↦ (X ω, E ω)) ⊗ₘ condDistrib Y (fun ω ↦ (X ω, E ω)) P).map e =
      P.map fun ω ↦ (E ω, (X ω, Y ω)) := by
    rw [compProd_map_condDistrib (hX.prodMk hE) hY,
      AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
        ((hX.prodMk hE).prodMk hY)]; rfl
  have h2 : ((P.map fun ω ↦ (X ω, E ω)) ⊗ₘ
      ((condDistrib Y E P).comap Prod.snd measurable_snd)).map e =
      (P.map E) ⊗ₘ (condDistrib X E P ×ₖ condDistrib Y E P) := by
    have hXE : P.map (fun ω ↦ (X ω, E ω)) = ((P.map E) ⊗ₘ condDistrib X E P).map Prod.swap := by
      rw [compProd_map_condDistrib hE hX,
        AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hE.prodMk hX)]; rfl
    rw [hXE]
    exact map_swap_compProd_comap_snd (P.map E) (condDistrib X E P) (condDistrib Y E P) e
      (fun _ ↦ rfl)
  rw [condMutualInfoRV_eq_klDiv_compProd hX hY hE, condKlDiv_eq_klDiv_compProd,
    ← klDiv_map_measurableEquiv _ _ e, h1, h2]

/-- **Appendix A.3**: symmetric conditional KL characterization
$I(X; Y \mid E) = \mathrm{KL}(p(x \mid y, e) \Vert p(x \mid e))$. -/
theorem condMutualInfoRV_eq_condKlDiv_left
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace.CountableOrCountablyGenerated (β × ε) α]
    {X : Ω → α} {Y : Ω → β} {E : Ω → ε} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hE : AEMeasurable E P) :
    condMutualInfoRV X Y E P =
      condKlDiv (P.map fun ω ↦ (Y ω, E ω)) (condDistrib X (fun ω ↦ (Y ω, E ω)) P)
        ((condDistrib X E P).comap Prod.snd measurable_snd) := by
  rw [condMutualInfoRV_comm hX hY hE]
  exact condMutualInfoRV_eq_condKlDiv_right hY hX hE

end AppendixA3

/-! ### Section 1.2: Non-IID selection witness -/

section NonIIDWitness

private def sec12PMF : PMF ((Bool × Bool) × Bool) :=
  prodPMF (prodPMF (boolPMF (1 / 2) (by norm_num) (by norm_num))
    (boolPMF (1 / 2) (by norm_num) (by norm_num))) (boolPMF (3 / 4) (by norm_num) (by norm_num))

private lemma sec12PMF_real (ω : (Bool × Bool) × Bool) :
    (sec12PMF ω).toReal = (1 / 4 : ℝ) * (if ω.2 = false then 3 / 4 else 1 / 4) := by
  rw [sec12PMF, prodPMF_real_apply, prodPMF_real_apply, boolPMF_real, boolPMF_real, boolPMF_real]
  cases ω.1.1 <;> cases ω.1.2 <;> cases ω.2 <;> norm_num

/-- **Section 1.2 non-IID selection witness**: even when `T = f(E, N)` depends only on
environmental variable `E` and exogenous noise `N ⟂ᵢ[P] (X, (Y, E))`, and `Y ⟂ᵢ[P] X`, both
distribution shift $I((X, Y); T)$ and concept shift $I(Y; T \mid X)$ can be strictly positive. -/
theorem section12_non_iid_selection_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y E N T : Ω → Bool) (f : Bool × Bool → Bool),
      Measurable X ∧ Measurable Y ∧ Measurable E ∧ Measurable N ∧ Measurable f ∧
      T = (fun ω ↦ f (E ω, N ω)) ∧
      (N ⟂ᵢ[P] fun ω ↦ (X ω, (Y ω, E ω))) ∧
      (Y ⟂ᵢ[P] X) ∧
      0 < mutualInfoRV (fun ω ↦ (X ω, Y ω)) T P ∧
      0 < condMutualInfoRV Y T X P := by
  let X : (Bool × Bool) × Bool → Bool := fun ω ↦ ω.1.1
  let Y : (Bool × Bool) × Bool → Bool := fun ω ↦ ω.1.2
  let E : (Bool × Bool) × Bool → Bool := fun ω ↦ ω.1.2
  let N : (Bool × Bool) × Bool → Bool := Prod.snd
  let f : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
  let T : (Bool × Bool) × Bool → Bool := fun ω ↦ f (E ω, N ω)
  have hYX : Y ⟂ᵢ[sec12PMF.toMeasure] X := by
    refine indepFun_of_real_eq Measurable.of_discrete Measurable.of_discrete fun y x ↦ ?_
    simp only [pmf_real_pre₁, pmf_real_pre₂, Fintype.sum_prod_type, Fintype.sum_bool,
      sec12PMF_real, X, Y]
    cases y <;> cases x <;> norm_num
  have hYT_pos : 0 < mutualInfoRV Y T sec12PMF.toMeasure := by
    refine mutualInfoRV_pos_of_fintype_witness Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable (measurableSet_singleton false)
      (measurableSet_singleton false) ?_
    simp only [pmf_real_pre₁, pmf_real_pre₂, Fintype.sum_prod_type, Fintype.sum_bool,
      sec12PMF_real, Y, T, f, E, N]
    norm_num
  have hcmi_pos : 0 < condMutualInfoRV Y T X sec12PMF.toMeasure :=
    lt_of_lt_of_le hYT_pos (mutualInfoRV_le_condMutualInfoRV_of_indepFun
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable hYX)
  have hds_pos : 0 < mutualInfoRV (fun ω ↦ (X ω, Y ω)) T sec12PMF.toMeasure := by
    rw [distributionShift_eq_covariate_add_concept Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    exact lt_of_lt_of_le hcmi_pos le_add_self
  exact ⟨(Bool × Bool) × Bool, inferInstance, sec12PMF.toMeasure, inferInstance, X, Y, E, N, T, f,
    Measurable.of_discrete, Measurable.of_discrete, Measurable.of_discrete, measurable_snd,
    Measurable.of_discrete, rfl,
    indepFun_snd_comp_fst _ _ (fun q : Bool × Bool ↦ (q.1, (q.2, q.2))) Measurable.of_discrete,
    hYX, hds_pos, hcmi_pos⟩

end NonIIDWitness

/-! ### Figure 1(b): Graphical model DAG and ordering witnesses -/

section Figure1b

/-- **Figure 1(b) vanishing theorem**: under the DAG factorization $Y \perp_P E \mid X_1$ and
$T = f(E, N)$ with exogenous noise $N \perp_P (X_1, (Y, E))$, concept shift conditioned on
$X_1$ vanishes: $I(Y; T \mid X_1) = 0$. -/
theorem fig1b_condMutualInfoRV_eq_zero {Ω α₁ β ε η τ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α₁] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] [MeasurableSpace ε] [StandardBorelSpace ε] [Nonempty ε] [MeasurableSpace η]
    [MeasurableSpace τ] [StandardBorelSpace τ] [Nonempty τ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ : Ω → α₁} (hX₁ : Measurable X₁)
    {Y : Ω → β} (hY : Measurable Y) {E : Ω → ε} (hE : Measurable E)
    {N : Ω → η} (hN : Measurable N) {T : Ω → τ} {f : ε × η → τ} (hf : Measurable f)
    (hT : T = fun ω ↦ f (E ω, N ω)) (hind : N ⟂ᵢ[P] fun ω ↦ (X₁ ω, (Y ω, E ω)))
    (hcond : Y ⟂ᵢ[X₁, hX₁; P] E) :
    condMutualInfoRV Y T X₁ P = 0 := by
  have hind' : N ⟂ᵢ[P] fun ω ↦ (Y ω, (X₁ ω, E ω)) :=
    hind.comp measurable_id (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
  have hsuff := prop_suff_rv hY.aemeasurable hX₁.aemeasurable hE.aemeasurable hN.aemeasurable
    hf hT hind'
  have hzero : condMutualInfoRV Y E X₁ P = 0 :=
    (condMutualInfoRV_eq_zero_iff_condIndepFun hY hE hX₁).mpr hcond
  rw [hzero] at hsuff
  exact le_antisymm hsuff bot_le

private def strictChainBaseW (ω : Bool × Bool × Bool) : ℝ :=
  (1 / 2 : ℝ) * (if ω.1 = ω.2.1 then 3 / 4 else 1 / 4) * (if ω.1 = ω.2.2 then 9 / 10 else 1 / 10)

private def strictChainBasePMF : PMF (Bool × Bool × Bool) :=
  mkFintypePMF strictChainBaseW (fun ω ↦ by dsimp [strictChainBaseW]; split_ifs <;> norm_num)
    (by simp only [Fintype.sum_prod_type, Fintype.sum_bool, strictChainBaseW]; norm_num)

private def strictChainPMF : PMF ((Bool × Bool × Bool) × Bool) :=
  prodPMF strictChainBasePMF (boolPMF (9 / 10) (by norm_num) (by norm_num))

private lemma strictChainPMF_real (ω : (Bool × Bool × Bool) × Bool) :
    (strictChainPMF ω).toReal =
      strictChainBaseW ω.1 * (if ω.2 = false then 9 / 10 else 1 / 10) := by
  rw [strictChainPMF, prodPMF_real_apply, strictChainBasePMF, mkFintypePMF_real, boolPMF_real]
  cases ω.2 <;> norm_num

private def reverseChainBaseW (ω : Bool × Bool × Bool) : ℝ :=
  (if ω.1 = false then 1 / 4 else 3 / 4) *
    (if ω.1 = false then (if ω.2.1 = false then 3 / 4 else 1 / 4) else 1 / 2) *
    (if ω.1 = false then (if ω.2.2 = false then 3 / 4 else 1 / 4)
      else (if ω.2.2 = false then 1 / 4 else 3 / 4))

private def reverseChainBasePMF : PMF (Bool × Bool × Bool) :=
  mkFintypePMF reverseChainBaseW (fun ω ↦ by dsimp [reverseChainBaseW]; split_ifs <;> norm_num)
    (by simp only [Fintype.sum_prod_type, Fintype.sum_bool, reverseChainBaseW]; norm_num)

private def reverseChainPMF : PMF ((Bool × Bool × Bool) × Bool) :=
  prodPMF reverseChainBasePMF (boolPMF (1 / 2) (by norm_num) (by norm_num))

private lemma reverseChainPMF_real (ω : (Bool × Bool × Bool) × Bool) :
    (reverseChainPMF ω).toReal = reverseChainBaseW ω.1 * (1 / 2 : ℝ) := by
  rw [reverseChainPMF, prodPMF_real_apply, reverseChainBasePMF, mkFintypePMF_real, boolPMF_real]
  cases ω.2 <;> norm_num

private lemma strictChain_props :
    let P : Measure ((Bool × Bool × Bool) × Bool) := strictChainPMF.toMeasure
    let X₁ : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ ω.1.1
    let Y : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ ω.1.2.1
    let E : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ ω.1.2.2
    let N : (Bool × Bool × Bool) × Bool → Bool := Prod.snd
    let X₂ : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ (Y ω == E ω)
    let T : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ xor (E ω) (N ω)
    (N ⟂ᵢ[P] fun ω ↦ (X₁ ω, (Y ω, E ω))) ∧
    (Y ⟂ᵢ[X₁, Measurable.of_discrete; P] E) ∧
    condMutualInfoRV Y T X₁ P = 0 ∧
    0 < condMutualInfoRV Y T (fun ω ↦ (X₁ ω, X₂ ω)) P ∧
    condMutualInfoRV Y T (fun ω ↦ (X₁ ω, X₂ ω)) P < condMutualInfoRV Y T X₂ P ∧
    condMutualInfoRV Y T X₂ P ≠ ∞ ∧
    0 < selectionMinWeight T P ∧
    P (T ⁻¹' {true}) = 2⁻¹ := by
  dsimp only
  let X₁ : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ ω.1.1
  let Y : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ ω.1.2.1
  let E : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ ω.1.2.2
  let N : (Bool × Bool × Bool) × Bool → Bool := Prod.snd
  let X₂ : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ (Y ω == E ω)
  let T : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ xor (E ω) (N ω)
  have hindN : N ⟂ᵢ[strictChainPMF.toMeasure] fun ω ↦ (X₁ ω, (Y ω, E ω)) :=
    indepFun_snd_comp_fst strictChainBasePMF _ (fun q ↦ (q.1, (q.2.1, q.2.2)))
      Measurable.of_discrete
  have hcondYE : Y ⟂ᵢ[X₁, Measurable.of_discrete; strictChainPMF.toMeasure] E := by
    rw [← condMutualInfoRV_eq_zero_iff_condIndepFun Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete,
      condMutualInfoRV_eq_zero_iff_fintype Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    intro y e x₁
    simp only [pmf_real_pre₁, pmf_real_pre₂, pmf_real_pre₃, Fintype.sum_prod_type,
      Fintype.sum_bool, strictChainPMF_real]
    cases y <;> cases e <;> cases x₁ <;> simp [X₁, Y, E, strictChainBaseW] <;> norm_num
  have hcmiX₁ : condMutualInfoRV Y T X₁ strictChainPMF.toMeasure = 0 :=
    fig1b_condMutualInfoRV_eq_zero Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete measurable_snd (f := fun p : Bool × Bool ↦ xor p.1 p.2)
      Measurable.of_discrete rfl hindN hcondYE
  have hcmi_x1x2 :
      (condMutualInfoRV Y T (fun ω ↦ (X₁ ω, X₂ ω)) strictChainPMF.toMeasure).toReal =
        (153 / 100 : ℝ) * Real.log 3 + (49 / 100 : ℝ) * Real.log 7 -
          (61 / 100 : ℝ) * Real.log 61 := by
    rw [toReal_condMutualInfoRV_eq_joint_fintype Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete]
    simp only [shannonEntropyRVReal_def, shannonEntropyReal_def, pmf_map_real_singleton,
      Fintype.sum_prod_type, Fintype.sum_bool, strictChainPMF_real, X₁, X₂, Y, E, N, T,
      strictChainBaseW, Real.negMulLog]
    norm_num
    rw [log_rat (3 / 80) (-4) 1 (-1) 0 0 0 (by norm_num),
      log_rat (27 / 80) (-4) 3 (-1) 0 0 0 (by norm_num),
      log_rat (9 / 80) (-4) 2 (-1) 0 0 0 (by norm_num),
      log_rat (1 / 80) (-4) 0 (-1) 0 0 0 (by norm_num),
      log_rat (21 / 200) (-3) 1 (-2) 1 0 0 (by norm_num),
      log_rat (61 / 200) (-3) 0 (-2) 0 0 1 (by norm_num),
      log_rat (9 / 200) (-3) 2 (-2) 0 0 0 (by norm_num),
      log_rat (3 / 800) (-5) 1 (-2) 0 0 0 (by norm_num),
      log_rat (243 / 800) (-5) 5 (-2) 0 0 0 (by norm_num),
      log_rat (9 / 800) (-5) 2 (-2) 0 0 0 (by norm_num),
      log_rat (27 / 800) (-5) 3 (-2) 0 0 0 (by norm_num),
      log_rat (81 / 800) (-5) 4 (-2) 0 0 0 (by norm_num),
      log_rat (1 / 800) (-5) 0 (-2) 0 0 0 (by norm_num),
      log_rat (3 / 20) (-2) 1 (-1) 0 0 0 (by norm_num),
      log_rat (7 / 20) (-2) 0 (-1) 1 0 0 (by norm_num)]
    push_cast; ring
  have hcmi_x2 : (condMutualInfoRV Y T X₂ strictChainPMF.toMeasure).toReal =
      (9 / 5 : ℝ) * Real.log 3 - Real.log 5 := by
    rw [toReal_condMutualInfoRV_eq_joint_fintype Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete]
    simp only [shannonEntropyRVReal_def, shannonEntropyReal_def, pmf_map_real_singleton,
      Fintype.sum_prod_type, Fintype.sum_bool, strictChainPMF_real, X₂, Y, E, N, T,
      strictChainBaseW, Real.negMulLog]
    norm_num
    rw [log_rat (3 / 20) (-2) 1 (-1) 0 0 0 (by norm_num),
      log_rat (7 / 20) (-2) 0 (-1) 1 0 0 (by norm_num),
      log_rat (3 / 10) (-1) 1 (-1) 0 0 0 (by norm_num),
      log_rat (7 / 10) (-1) 0 (-1) 1 0 0 (by norm_num),
      log_rat (63 / 200) (-3) 2 (-2) 1 0 0 (by norm_num),
      log_rat (3 / 200) (-3) 1 (-2) 0 0 0 (by norm_num),
      log_rat (7 / 200) (-3) 0 (-2) 1 0 0 (by norm_num),
      log_rat (27 / 200) (-3) 3 (-2) 0 0 0 (by norm_num)]
    push_cast; ring
  have hfin1 : condMutualInfoRV Y T (fun ω ↦ (X₁ ω, X₂ ω)) strictChainPMF.toMeasure ≠ ∞ :=
    condMutualInfoRV_ne_top_of_finite_right _ _ _ _
  have hfin2 : condMutualInfoRV Y T X₂ strictChainPMF.toMeasure ≠ ∞ :=
    condMutualInfoRV_ne_top_of_finite_right _ _ _ _
  have hpos1_real :
      0 < (condMutualInfoRV Y T (fun ω ↦ (X₁ ω, X₂ ω)) strictChainPMF.toMeasure).toReal := by
    rw [hcmi_x1x2]
    have hpow := Real.log_lt_log (by positivity) (by norm_num : (61 : ℝ) ^ 61 < 3 ^ 153 * 7 ^ 49)
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at hpow
    norm_num at hpow; linarith
  have hlt_real :
      (condMutualInfoRV Y T (fun ω ↦ (X₁ ω, X₂ ω)) strictChainPMF.toMeasure).toReal <
        (condMutualInfoRV Y T X₂ strictChainPMF.toMeasure).toReal := by
    rw [hcmi_x1x2, hcmi_x2]
    have hpow := Real.log_lt_log (by positivity)
      (by norm_num : (5 : ℝ) ^ 100 * 7 ^ 49 < 3 ^ 27 * 61 ^ 61)
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hpow
    norm_num at hpow; linarith
  have hm (b : Bool) : strictChainPMF.toMeasure (T ⁻¹' {b}) = (2⁻¹ : ℝ≥0∞) := by
    have hreal : strictChainPMF.toMeasure.real (T ⁻¹' {b}) = ((2⁻¹ : ℝ≥0) : ℝ) := by
      rw [pmf_real_pre₁]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, strictChainPMF_real, T, E, N,
        strictChainBaseW]
      cases b <;> norm_num
    simpa [ENNReal.coe_inv] using measure_eq_of_real_eq hreal
  have hsel_pos : 0 < selectionMinWeight T strictChainPMF.toMeasure := by
    rw [selectionMinWeight_def, hm false, hm true, min_self]; norm_num
  exact ⟨hindN, hcondYE, hcmiX₁, (ENNReal.toReal_pos_iff.mp hpos1_real).1,
    (ENNReal.toReal_lt_toReal hfin1 hfin2).mp hlt_real, hfin2, hsel_pos, hm true⟩

/-- **Figure 1(b) strict-chain witness**: concrete DAG distribution satisfying
$Y \perp_P E \mid X_1$, $T = f(E, N)$ with $N \perp_P (X_1, (Y, E))$, and $X_2 = (Y == E)$
where $0 = I(Y; T \mid X_1) < I(Y; T \mid (X_1, X_2)) < I(Y; T \mid X_2) < \infty$ and
$0 < \alpha(T; P)$. -/
theorem fig1b_strict_chain_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X₁ X₂ Y E N T : Ω → Bool) (f : Bool × Bool → Bool) (hX₁ : Measurable X₁),
      Measurable X₂ ∧ Measurable Y ∧ Measurable E ∧ Measurable N ∧
      Measurable f ∧ T = (fun ω ↦ f (E ω, N ω)) ∧
      (N ⟂ᵢ[P] fun ω ↦ (X₁ ω, (Y ω, E ω))) ∧
      (Y ⟂ᵢ[X₁, hX₁; P] E) ∧
      X₂ = (fun ω ↦ (Y ω == E ω)) ∧
      condMutualInfoRV Y T X₁ P = 0 ∧
      0 < condMutualInfoRV Y T (fun ω ↦ (X₁ ω, X₂ ω)) P ∧
      condMutualInfoRV Y T (fun ω ↦ (X₁ ω, X₂ ω)) P < condMutualInfoRV Y T X₂ P ∧
      condMutualInfoRV Y T X₂ P ≠ ∞ ∧
      0 < selectionMinWeight T P := by
  obtain ⟨hindN, hcondYE, hcmiX₁, hpos1, hlt, hfin2, hsel, _⟩ := strictChain_props
  exact ⟨(Bool × Bool × Bool) × Bool, inferInstance, inferInstance, strictChainPMF.toMeasure,
    inferInstance, (fun ω ↦ ω.1.1), (fun ω ↦ (ω.1.2.1 == ω.1.2.2)), (fun ω ↦ ω.1.2.1),
    (fun ω ↦ ω.1.2.2), Prod.snd, (fun ω ↦ xor ω.1.2.2 ω.2), (fun p ↦ xor p.1 p.2),
    Measurable.of_discrete, Measurable.of_discrete, Measurable.of_discrete,
    Measurable.of_discrete, measurable_snd, Measurable.of_discrete, rfl, hindN, hcondYE, rfl,
    hcmiX₁, hpos1, hlt, hfin2, hsel⟩

/-- **Figure 1(b) reverse witness**: concrete DAG distribution satisfying $Y \perp_P E \mid X_1$,
$T = f(E, N)$ with $N \perp_P (X_1, (Y, E))$, and $X_2 = (Y \wedge E)$ where removing $X_1$
strictly *decreases* concept shift:
$0 = I(Y; T \mid X_1) \le I(Y; T \mid X_2) < I(Y; T \mid (X_1, X_2)) < \infty$, with
$0 < \alpha(T; P) < 1/2$. -/
theorem fig1b_reverse_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X₁ X₂ Y E N T : Ω → Bool) (f : Bool × Bool → Bool) (hX₁ : Measurable X₁),
      Measurable X₂ ∧ Measurable Y ∧ Measurable E ∧ Measurable N ∧
      Measurable f ∧ T = (fun ω ↦ f (E ω, N ω)) ∧
      (N ⟂ᵢ[P] fun ω ↦ (X₁ ω, (Y ω, E ω))) ∧
      (Y ⟂ᵢ[X₁, hX₁; P] E) ∧
      X₂ = (fun ω ↦ (Y ω && E ω)) ∧
      condMutualInfoRV Y T X₁ P = 0 ∧
      condMutualInfoRV Y T X₁ P ≤ condMutualInfoRV Y T X₂ P ∧
      condMutualInfoRV Y T X₂ P < condMutualInfoRV Y T (fun ω ↦ (X₁ ω, X₂ ω)) P ∧
      condMutualInfoRV Y T (fun ω ↦ (X₁ ω, X₂ ω)) P ≠ ∞ ∧
      0 < selectionMinWeight T P ∧
      selectionMinWeight T P < 2⁻¹ := by
  let X₁ : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ ω.1.1
  let Y : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ ω.1.2.1
  let E : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ ω.1.2.2
  let N : (Bool × Bool × Bool) × Bool → Bool := Prod.snd
  let X₂ : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ (Y ω && E ω)
  let f : Bool × Bool → Bool := Prod.fst
  let T : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ f (E ω, N ω)
  have hindN : N ⟂ᵢ[reverseChainPMF.toMeasure] fun ω ↦ (X₁ ω, (Y ω, E ω)) :=
    indepFun_snd_comp_fst reverseChainBasePMF _ (fun q ↦ (q.1, (q.2.1, q.2.2)))
      Measurable.of_discrete
  have hcondYE : Y ⟂ᵢ[X₁, Measurable.of_discrete; reverseChainPMF.toMeasure] E := by
    rw [← condMutualInfoRV_eq_zero_iff_condIndepFun Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete,
      condMutualInfoRV_eq_zero_iff_fintype Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    intro y e x₁
    simp only [pmf_real_pre₁, pmf_real_pre₂, pmf_real_pre₃, Fintype.sum_prod_type,
      Fintype.sum_bool, reverseChainPMF_real]
    cases y <;> cases e <;> cases x₁ <;> simp [X₁, Y, E, reverseChainBaseW] <;> norm_num
  have hcmiX₁ : condMutualInfoRV Y T X₁ reverseChainPMF.toMeasure = 0 :=
    fig1b_condMutualInfoRV_eq_zero Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete measurable_snd measurable_fst rfl hindN hcondYE
  have hcmi_x2 : (condMutualInfoRV Y T X₂ reverseChainPMF.toMeasure).toReal =
      -(9 / 4 : ℝ) * Real.log 2 + (9 / 64 : ℝ) * Real.log 3 + (15 / 16 : ℝ) * Real.log 5 := by
    rw [toReal_condMutualInfoRV_eq_joint_fintype Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete]
    simp only [shannonEntropyRVReal_def, shannonEntropyReal_def, pmf_map_real_singleton,
      Fintype.sum_prod_type, Fintype.sum_bool, reverseChainPMF_real, X₂, Y, E, T, f,
      reverseChainBaseW, Real.negMulLog]
    norm_num
    rw [log_rat (9 / 16) (-4) 2 0 0 0 0 (by norm_num),
      log_rat (9 / 64) (-6) 2 0 0 0 0 (by norm_num),
      log_rat (19 / 64) (-6) 0 0 0 1 0 (by norm_num),
      log_rat (3 / 8) (-3) 1 0 0 0 0 (by norm_num),
      log_rat (21 / 64) (-6) 1 0 1 0 0 (by norm_num),
      log_rat (15 / 64) (-6) 1 1 0 0 0 (by norm_num),
      log_rat (45 / 64) (-6) 2 1 0 0 0 (by norm_num)]
    push_cast; ring
  have hcmi_x1x2 :
      (condMutualInfoRV Y T (fun ω ↦ (X₁ ω, X₂ ω)) reverseChainPMF.toMeasure).toReal =
        -(27 / 16 : ℝ) * Real.log 2 + (9 / 64 : ℝ) * Real.log 3 +
          (45 / 64 : ℝ) * Real.log 5 := by
    rw [toReal_condMutualInfoRV_eq_joint_fintype Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete]
    simp only [shannonEntropyRVReal_def, shannonEntropyReal_def, pmf_map_real_singleton,
      Fintype.sum_prod_type, Fintype.sum_bool, reverseChainPMF_real, X₁, X₂, Y, E, T, f,
      reverseChainBaseW, Real.negMulLog]
    norm_num
    rw [log_rat (3 / 16) (-4) 1 0 0 0 0 (by norm_num),
      log_rat (3 / 8) (-3) 1 0 0 0 0 (by norm_num),
      log_rat (3 / 64) (-6) 1 0 0 0 0 (by norm_num),
      log_rat (1 / 64) (-6) 0 0 0 0 0 (by norm_num),
      log_rat (3 / 32) (-5) 1 0 0 0 0 (by norm_num),
      log_rat (9 / 32) (-5) 2 0 0 0 0 (by norm_num),
      log_rat (9 / 64) (-6) 2 0 0 0 0 (by norm_num),
      log_rat (15 / 32) (-5) 1 1 0 0 0 (by norm_num),
      log_rat (15 / 64) (-6) 1 1 0 0 0 (by norm_num)]
    push_cast; ring
  have hfin1 : condMutualInfoRV Y T X₂ reverseChainPMF.toMeasure ≠ ∞ :=
    condMutualInfoRV_ne_top_of_finite_right _ _ _ _
  have hfin2 : condMutualInfoRV Y T (fun ω ↦ (X₁ ω, X₂ ω)) reverseChainPMF.toMeasure ≠ ∞ :=
    condMutualInfoRV_ne_top_of_finite_right _ _ _ _
  have hlt_real : (condMutualInfoRV Y T X₂ reverseChainPMF.toMeasure).toReal <
      (condMutualInfoRV Y T (fun ω ↦ (X₁ ω, X₂ ω)) reverseChainPMF.toMeasure).toReal := by
    rw [hcmi_x2, hcmi_x1x2]
    have hpow := Real.log_lt_log (by positivity) (by norm_num : (5 : ℝ) ^ 5 < 2 ^ 12)
    rw [Real.log_pow, Real.log_pow] at hpow
    norm_num at hpow; linarith
  have hf_rev : reverseChainPMF.toMeasure.real (T ⁻¹' {false}) = ((3 / 8 : ℝ≥0) : ℝ) := by
    rw [pmf_real_pre₁]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, reverseChainPMF_real, T, f, E,
      reverseChainBaseW]
    norm_num
  have ht_rev : reverseChainPMF.toMeasure.real (T ⁻¹' {true}) = ((5 / 8 : ℝ≥0) : ℝ) := by
    rw [pmf_real_pre₁]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, reverseChainPMF_real, T, f, E,
      reverseChainBaseW]
    norm_num
  have hsel := selectionMinWeight_pos_lt_half (a := (3 / 8 : ℝ≥0)) (b := (5 / 8 : ℝ≥0))
    (by norm_num) (by norm_num) (by norm_num) hf_rev ht_rev
  exact ⟨(Bool × Bool × Bool) × Bool, inferInstance, inferInstance, reverseChainPMF.toMeasure,
    inferInstance, X₁, X₂, Y, E, N, T, f, Measurable.of_discrete, Measurable.of_discrete,
    Measurable.of_discrete, Measurable.of_discrete, measurable_snd, measurable_fst, rfl, hindN,
    hcondYE, rfl, hcmiX₁, hcmiX₁ ▸ bot_le, (ENNReal.toReal_lt_toReal hfin1 hfin2).mp hlt_real,
    hfin2, hsel.1, hsel.2⟩

/-- **Section 3.1 Information Bottleneck remark**: discarding feature information
($I_{t=1}(X; Y \mid Z) > 0$) via an encoder `qZX` can strictly *increase* concept shift
($I(Y; T \mid X) < I_{P_e}(Y; T \mid Z)$). -/
theorem ib_discarding_can_increase_concept_shift :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X₁ X₂ Y E N T : Ω → Bool) (f : Bool × Bool → Bool)
      (hX : Measurable fun ω ↦ (X₁ ω, X₂ ω)),
      Measurable X₁ ∧ Measurable X₂ ∧ Measurable Y ∧ Measurable E ∧ Measurable N ∧
      Measurable f ∧ T = (fun ω ↦ f (E ω, N ω)) ∧
      (N ⟂ᵢ[P] fun ω ↦ ((X₁ ω, X₂ ω), (Y ω, E ω))) ∧
      let X : Ω → Bool × Bool := fun ω ↦ (X₁ ω, X₂ ω)
      let qZX : Kernel (Bool × Bool) Bool := Kernel.deterministic Prod.snd measurable_snd
      0 < condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
        (encMeasure (trainMeasure T P) X hX qZX) ∧
      condMutualInfoRV Y T X P <
        condMutualInfoRV (Y ∘ Prod.fst) (T ∘ Prod.fst) Prod.snd
          (encMeasure P X hX qZX) := by
  let X₁ : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ ω.1.1
  let Y : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ ω.1.2.1
  let E : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ ω.1.2.2
  let N : (Bool × Bool × Bool) × Bool → Bool := Prod.snd
  let X₂ : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ (Y ω == E ω)
  let X : (Bool × Bool × Bool) × Bool → Bool × Bool := fun ω ↦ (X₁ ω, X₂ ω)
  let f : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
  let T : (Bool × Bool × Bool) × Bool → Bool := fun ω ↦ f (E ω, N ω)
  let qZX : Kernel (Bool × Bool) Bool := Kernel.deterministic Prod.snd measurable_snd
  obtain ⟨hindN0, _, _, _, hlt, _, _, hTt⟩ := strictChain_props
  have hindN : N ⟂ᵢ[strictChainPMF.toMeasure] fun ω ↦ (X ω, (Y ω, E ω)) :=
    hindN0.comp measurable_id (Measurable.of_discrete :
      Measurable fun q : Bool × Bool × Bool ↦ ((q.1, (q.2.1 == q.2.2)), (q.2.1, q.2.2)))
  have hT_tr : strictChainPMF.toMeasure (T ⁻¹' {true}) ≠ 0 := by rw [hTt]; norm_num
  have : IsProbabilityMeasure (trainMeasure T strictChainPMF.toMeasure) :=
    isProbabilityMeasure_trainMeasure hT_tr
  have hmap_enc :
      (encMeasure strictChainPMF.toMeasure X Measurable.of_discrete qZX).map
        (fun p ↦ (Prod.snd p, ((Y ∘ Prod.fst) p, (T ∘ Prod.fst) p))) =
      strictChainPMF.toMeasure.map (fun ω ↦ (X₂ ω, (Y ω, T ω))) :=
    map_encMeasure_deterministic strictChainPMF.toMeasure X Measurable.of_discrete Prod.snd
      measurable_snd (fun ω z ↦ (z, (Y ω, T ω))) Measurable.of_discrete
  have h_enc_cmi : condMutualInfoRV (Y ∘ Prod.fst) (T ∘ Prod.fst) Prod.snd
      (encMeasure strictChainPMF.toMeasure X Measurable.of_discrete qZX) =
      condMutualInfoRV Y T X₂ strictChainPMF.toMeasure :=
    condMutualInfoRV_eq_of_map_eq hmap_enc
  have hmap_tr :
      (encMeasure (trainMeasure T strictChainPMF.toMeasure) X Measurable.of_discrete qZX).map
        (fun p ↦ (Prod.snd p, ((X ∘ Prod.fst) p, (Y ∘ Prod.fst) p))) =
      (trainMeasure T strictChainPMF.toMeasure).map (fun ω ↦ (X₂ ω, (X ω, Y ω))) :=
    map_encMeasure_deterministic (trainMeasure T strictChainPMF.toMeasure) X Measurable.of_discrete
      Prod.snd measurable_snd (fun ω z ↦ (z, (X ω, Y ω))) Measurable.of_discrete
  have h_info_loss_pos : 0 < condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
      (encMeasure (trainMeasure T strictChainPMF.toMeasure) X Measurable.of_discrete qZX) := by
    rw [condMutualInfoRV_eq_of_map_eq hmap_tr]
    refine condMutualInfoRV_pos_of_fintype_witness Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      (false, true) false true ?_
    simp only [trainMeasure_def, cond_pmf_real_pre₁, cond_pmf_real_pre₂, cond_pmf_real_pre₃,
      Fintype.sum_prod_type, Fintype.sum_bool, strictChainPMF_real, X, X₁, X₂, Y, E, N, T, f,
      strictChainBaseW]
    norm_num
  exact ⟨(Bool × Bool × Bool) × Bool, inferInstance, strictChainPMF.toMeasure, inferInstance,
    X₁, X₂, Y, E, N, T, f, Measurable.of_discrete, Measurable.of_discrete, Measurable.of_discrete,
    Measurable.of_discrete, Measurable.of_discrete, measurable_snd, Measurable.of_discrete, rfl,
    hindN, h_info_loss_pos, h_enc_cmi ▸ hlt⟩

end Figure1b

end Papers.arxiv_2106_03783
