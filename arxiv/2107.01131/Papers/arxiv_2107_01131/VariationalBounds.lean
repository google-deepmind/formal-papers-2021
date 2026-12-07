module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Guo, Junya Chen, Dong Wang, Yuewei
   Yang, Xinwei Deng, Lawrence Carin, Fan Li, Jing Huang, Chenyang Tao, "Tight Mutual
   Information Estimation With Contrastive Fenchel-Legendre Optimization", arXiv:2107.01131
   (v1), https://arxiv.org/abs/2107.01131. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01131.Estimator
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule

import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Variational Mutual Information Bounds and Hierarchy

Formalizes the classical variational mutual information bounds (`BA`, `UBA`, `NWJ`, `TUBA`, `DV`,
`FDV`, and `JSD`) and their structural hierarchy within the Fenchel–Legendre optimization (`FLO`)
framework from `arXiv:2107.01131v3`. Multi-sample `InfoNCE` asymptotics (Proposition 2.1),
$\alpha$-`InfoNCE`, and finite benchmark witnesses are formalized in
`Papers.arxiv_2107_01131.InfoNCE`.

## Source correspondence & formalization notes

`FLO-neurips-2022-camera-ready.tex`: Section 2.1 (lines 269–396),
Table 1 (``, lines 777–830), Section 2.3 (lines 834–863), and Figure 1
(``).
- Table 1 (line 805) prints `TUBA` with `+ u(x_i)` instead of `- u(x_i)` (from Poole et al. 2019
  and Section 2.3 line 853); we formalize the valid `- u(x_i)` objective (`tubaLowerBound`).
- Equation (9) (``, lines 847–848) uses `+` before the normalized exponential ratio,
  which negates the gradient of `empiricalDV`; we formalize both the printed form (`empiricalFDV`,
  with `hasDerivAt_empiricalFDV_eq_neg_empiricalDV`) and the ascent-aligned repair
  (`repairedEmpiricalFDV`, with `hasDerivAt_repairedEmpiricalFDV_eq_empiricalDV`).
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2107_01131

section MutualInfoProperties
variable {α β γ δ Ω : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] [MeasurableSpace Ω]

/-- Mutual information of a joint probability measure is invariant under measurable equivalences
on each factor. -/
theorem mutualInfo_map_measurableEquiv_eq (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (e₁ : α
    ≃ᵐ γ) (e₂ : β ≃ᵐ δ) : mutualInfo (ρ.map (Prod.map e₁ e₂)) = mutualInfo ρ := by
  refine le_antisymm (mutualInfo_map_prodMap_le ρ e₁.measurable e₂.measurable) ?_
  have h := mutualInfo_map_prodMap_le (ρ.map (Prod.map e₁ e₂)) e₁.symm.measurable
    e₂.symm.measurable
  rwa [Measure.map_map (e₁.symm.measurable.prodMap e₂.symm.measurable) (e₁.measurable.prodMap
    e₂.measurable), show (Prod.map (e₁.symm : γ → α) (e₂.symm : δ → β)) ∘ (Prod.map e₁ e₂) = id
    from funext fun z ↦ Prod.ext (e₁.symm_apply_apply z.1) (e₂.symm_apply_apply z.2),
    Measure.map_id] at h

/-- Mutual information of random variables is invariant under measurable equivalences applied to
each variable. -/
theorem mutualInfoRV_comp_measurableEquiv_eq {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (e₁ : α ≃ᵐ γ) (e₂ : β
    ≃ᵐ δ) : mutualInfoRV (e₁ ∘ X) (e₂ ∘ Y) P = mutualInfoRV X Y P := by
  refine le_antisymm (mutualInfoRV_comp_le hX hY e₁.measurable e₂.measurable) ?_
  have h := mutualInfoRV_comp_le (e₁.measurable.comp_aemeasurable hX)
    (e₂.measurable.comp_aemeasurable hY) e₁.symm.measurable e₂.symm.measurable
  rwa [show (e₁.symm ∘ (e₁ ∘ X)) = X from funext fun _ ↦ by simp,
    show (e₂.symm ∘ (e₂ ∘ Y)) = Y from funext fun _ ↦ by simp] at h

/-- Symmetric Shannon-entropy reduction identity for finite-alphabet random variables: $I_P(U; V)
= H_P(U) - H_P(U \mid V) = H_P(V) - H_P(V \mid U)$. -/
theorem toReal_mutualInfoRV_eq_shannonEntropy_sub_cond {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass
    Y] {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) : (mutualInfoRV U V P).toReal = shannonEntropyRVReal U P -
    condEntropyRVReal U V P ∧ (mutualInfoRV U V P).toReal = shannonEntropyRVReal V P -
    condEntropyRVReal V U P :=
  ⟨toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV, by
    rw [mutualInfoRV_comm hU hV]; exact toReal_mutualInfoRV_eq_sub_condEntropyRVReal hV hU⟩
end MutualInfoProperties

section BarberAgakovAndUBA
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma integrable_comp_fst' {ρ : Measure (α × β)} {f : α → ℝ} (hf : Integrable f ρ.fst) :
    Integrable (fun z : α × β ↦ f z.1) ρ := (integrable_map_measure hf.aestronglyMeasurable
    measurable_fst.aemeasurable).1 hf
private lemma integral_comp_fst' {ρ : Measure (α × β)} {f : α → ℝ} (hf : Integrable f ρ.fst) : ∫ z
    : α × β, f z.1 ∂ρ = ∫ x : α, f x ∂ρ.fst := (integral_map measurable_fst.aemeasurable
    hf.aestronglyMeasurable).symm
private lemma integrable_of_abs_le' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) : Integrable
    f μ :=
  .of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)
private lemma integrable_of_nonneg_le' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (h0 : ∀ ω, 0 ≤ f ω) {C : ℝ} (hC : ∀ ω, f ω
    ≤ C) : Integrable f μ := .of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (h0 ω)]; exact hC ω)
private lemma abs_log_le_of_exp_bounds {x C : ℝ} (hlo : Real.exp (-C) ≤ x) (hhi : x ≤ Real.exp C)
    : |Real.log x| ≤ C := abs_le.2
  ⟨by linarith [Real.log_exp (-C), Real.log_le_log (Real.exp_pos (-C)) hlo],
    by linarith [Real.log_exp C, Real.log_le_log (lt_of_lt_of_le (Real.exp_pos (-C)) hlo) hhi]⟩
private lemma ae_snd_integral_rnDeriv_eq_one' (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (hac
    : ρ ≪ ρ.fst.prod ρ.snd) : ∀ᵐ x ∂ρ.fst, ∫ y' : β, (ρ.rnDeriv (ρ.fst.prod ρ.snd) (x, y')).toReal
    ∂ρ.snd = 1 := by
  let rn : α × β → ℝ := fun z ↦ (ρ.rnDeriv (ρ.fst.prod ρ.snd) z).toReal
  have hrn_int : Integrable rn (ρ.fst.prod ρ.snd) := Measure.integrable_toReal_rnDeriv
  refine MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := ρ.fst) (fun _ _ _ ↦
    hrn_int.integral_prod_left.integrableOn) (fun _ _ _ ↦ (integrable_const (1 : ℝ)).integrableOn)
    fun A hA _ ↦ ?_
  have h1 : ∫ x in A, (∫ y' : β, rn (x, y') ∂ρ.snd) ∂ρ.fst = ∫ x : α, ∫ y' : β, (A ×ˢ
    Set.univ).indicator rn (x, y') ∂ρ.snd ∂ρ.fst := by
    rw [← integral_indicator hA]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]; exact integral_congr_ae (ae_of_all _ fun y' ↦
      (Set.indicator_of_mem (⟨hx, Set.mem_univ y'⟩ : (x, y') ∈ A ×ˢ Set.univ) rn).symm)
    · rw [Set.indicator_of_notMem hx, ← integral_zero (μ := ρ.snd) (G := ℝ)]
      exact integral_congr_ae (ae_of_all _ fun y' ↦ (Set.indicator_of_notMem (fun h ↦ hx h.1 : (x,
        y') ∉ A ×ˢ Set.univ) rn).symm)
  rw [h1, ← integral_prod _ (hrn_int.indicator (hA.prod MeasurableSet.univ)), integral_indicator
    (hA.prod MeasurableSet.univ), Measure.setIntegral_toReal_rnDeriv hac,
    show (A ×ˢ Set.univ : Set (α × β)) = Prod.fst ⁻¹' A by ext z; simp, Measure.real_def,
    ← Measure.fst_apply hA, setIntegral_const, smul_eq_mul, mul_one]; rfl
private lemma bounded_critic_integrabilities (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] {g : α
    → β → ℝ} (hg : Measurable (Function.uncurry g)) {C : ℝ} (hC : ∀ x y, |g x y| ≤ C) : Integrable
    (fun z : α × β ↦ g z.1 z.2) ρ ∧ (∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd) ∧ (∀ x,
    Real.exp (-C) ≤ ∫ y', Real.exp (g x y') ∂ρ.snd) ∧ (∀ x, ∫ y', Real.exp (g x y') ∂ρ.snd ≤
    Real.exp C) ∧ (∀ x, |Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)| ≤ C) ∧ Integrable (fun x : α ↦
    Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)) ρ.fst ∧ Integrable (fun x : α ↦ ∫ y', Real.exp (g x
    y') ∂ρ.snd) ρ.fst ∧ Integrable (fun z : α × β ↦ Real.exp (g z.1 z.2)) (ρ.fst.prod ρ.snd) := by
  have hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd := fun x ↦
    integrable_of_nonneg_le' (hg.comp (measurable_const.prodMk measurable_id)).exp (fun _ ↦
    (Real.exp_pos _).le) fun y' ↦ Real.exp_le_exp.2 (le_of_abs_le (hC x y'))
  have hZ_meas : Measurable (fun x : α ↦ ∫ y', Real.exp (g x y') ∂ρ.snd) :=
    (StronglyMeasurable.integral_prod_right hg.exp.stronglyMeasurable).measurable
  have hZ_lo : ∀ x, Real.exp (-C) ≤ ∫ y', Real.exp (g x y') ∂ρ.snd := fun x ↦ by
    simpa using integral_mono (integrable_const (Real.exp (-C))) (hExpInt x)
      fun y' ↦ Real.exp_le_exp.2 (abs_le.mp (hC x y')).1
  have hZ_hi : ∀ x, ∫ y', Real.exp (g x y') ∂ρ.snd ≤ Real.exp C := fun x ↦ by
    simpa using integral_mono (hExpInt x) (integrable_const (Real.exp C))
      fun y' ↦ Real.exp_le_exp.2 (le_of_abs_le (hC x y'))
  have hZ_log_bd : ∀ x, |Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)| ≤ C := fun x ↦
    abs_log_le_of_exp_bounds (hZ_lo x) (hZ_hi x)
  exact ⟨integrable_of_abs_le' hg fun z ↦ hC z.1 z.2, hExpInt, hZ_lo, hZ_hi, hZ_log_bd,
    integrable_of_abs_le' hZ_meas.log hZ_log_bd, integrable_of_nonneg_le' hZ_meas (fun x ↦
    (integral_exp_pos (hExpInt x)).le) hZ_hi, integrable_of_nonneg_le' hg.exp (fun _ ↦
    (Real.exp_pos _).le) fun z ↦ Real.exp_le_exp.2 (le_of_abs_le (hC z.1 z.2))⟩

/-- Barber–Agakov (`BA`) mutual information lower bound $I_{\mathrm{BA}}(\rho \mid q) = \int \log
q_{\mathrm{ratio}}(x, y) \, \mathrm{d}\rho(x, y)$. -/
noncomputable def baLowerBound (ρ : Measure (α × β)) (qRatio : α → β → ℝ) : ℝ := ∫ z : α × β,
    Real.log (qRatio z.1 z.2) ∂ρ
/-- Definitional unfolding of `baLowerBound`. -/
theorem baLowerBound_def (ρ : Measure (α × β)) (qRatio : α → β → ℝ) : baLowerBound ρ qRatio = ∫ z
    : α × β, Real.log (qRatio z.1 z.2) ∂ρ := (rfl)
/-- Pointwise evaluation of `baLowerBound`. -/
@[simp, grind =]
theorem baLowerBound_apply (ρ : Measure (α × β)) (qRatio : α → β → ℝ) : baLowerBound ρ qRatio = ∫
    z : α × β, Real.log (qRatio z.1 z.2) ∂ρ := (rfl)
/-- `baLowerBound ρ qRatio` lower-bounds `mutualInfo ρ` when `qRatio` is positive, measurable, and
normalized ($\int q_{\mathrm{ratio}}(x, y)\,\mathrm{d}\rho_2(y) = 1$). -/
theorem ofReal_baLowerBound_le_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (qRatio :
    α → β → ℝ) (hq_meas : Measurable (Function.uncurry qRatio)) (hq_pos : ∀ x y, 0 < qRatio x y)
    (hq_int : ∀ x, ∫ y, qRatio x y ∂ρ.snd = 1) : ENNReal.ofReal (baLowerBound ρ qRatio) ≤
    mutualInfo ρ := by
  by_cases hlog : Integrable (fun z : α × β ↦ Real.log (qRatio z.1 z.2)) ρ
  · have hq_slice : ∀ x, Integrable (fun y ↦ qRatio x y) ρ.snd := fun x ↦ by_contra fun h ↦
      zero_ne_one (by rw [← hq_int x, integral_undef h])
    have heq : (fun z : α × β ↦ Real.exp (Real.log (qRatio z.1 z.2))) = Function.uncurry qRatio :=
      funext fun z ↦ Real.exp_log (hq_pos z.1 z.2)
    have hexp_int : Integrable (fun z : α × β ↦ Real.exp (Real.log (qRatio z.1 z.2))) (ρ.fst.prod
      ρ.snd) := by
      rw [integrable_prod_iff (heq ▸ hq_meas).aestronglyMeasurable]
      refine ⟨ae_of_all _ fun x ↦ (hq_slice x).congr (ae_of_all _ fun y ↦ (Real.exp_log (hq_pos x
        y)).symm), ?_⟩
      rw [show (fun x : α ↦ ∫ y : β, ‖Real.exp (Real.log (qRatio x y))‖ ∂ρ.snd) = fun _ ↦ 1 from
        funext fun x ↦ by
          simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_log (hq_pos x _), hq_int x]]
      exact integrable_const 1
    have hprod_eq : ∫ z : α × β, Real.exp (Real.log (qRatio z.1 z.2)) ∂(ρ.fst.prod ρ.snd) = 1 := by
      rw [integral_prod _ hexp_int, show (fun x : α ↦ ∫ y : β, Real.exp (Real.log (qRatio x y))
        ∂ρ.snd) = fun _ ↦ 1 from funext fun x ↦ by simp_rw [Real.exp_log (hq_pos x _), hq_int x]]
      simp
    have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hlog hexp_int
    rw [← mutualInfo_def] at hdv; rwa [hprod_eq, Real.log_one, sub_zero, ← baLowerBound_def] at hdv
  · rw [baLowerBound_def, integral_undef hlog, ENNReal.ofReal_zero]; exact bot_le
/-- Exact Barber–Agakov decomposition (Eq. (1)): when $\beta$ is standard Borel,
$(I(\rho)).\mathrm{toReal} = I_{\mathrm{BA}}(\rho \mid q) + \int D(\rho(\cdot \mid x) \Vert
q(\cdot \mid x)) \, \mathrm{d}\rho_1(x)$. -/
theorem toReal_mutualInfo_eq_baLowerBound_add_klDiv [StandardBorelSpace β] [Nonempty β] (ρ :
    Measure (α × β)) [IsProbabilityMeasure ρ] (qRatio : α → β → ℝ) (hq_meas : Measurable
    (Function.uncurry qRatio)) (hq_pos : ∀ x y, 0 < qRatio x y) (hq_int : ∀ x, ∫ y, qRatio x y
    ∂ρ.snd = 1) (hlog_int : Integrable (fun z : α × β ↦ Real.log (qRatio z.1 z.2)) ρ) (hfin :
    mutualInfo ρ ≠ ⊤) : (mutualInfo ρ).toReal = baLowerBound ρ qRatio + ∫ x : α, (klDiv
    (ρ.condKernel x) (ρ.snd.withDensity fun y ↦ ENNReal.ofReal (qRatio x y))).toReal ∂ρ.fst := by
  let μProd := ρ.fst.prod ρ.snd; rw [mutualInfo_def] at hfin ⊢
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.1 hfin
  have hq_slice : ∀ x, Integrable (fun y ↦ qRatio x y) ρ.snd := fun x ↦ by_contra fun h ↦
    zero_ne_one (by rw [← hq_int x, integral_undef h])
  have hq_enn : Measurable (Function.uncurry fun x y ↦ ENNReal.ofReal (qRatio x y)) :=
    hq_meas.ennreal_ofReal
  let η : Kernel α β := (Kernel.const α ρ.snd).withDensity fun x y ↦ ENNReal.ofReal (qRatio x y)
  have hη_eq : ∀ x, η x = ρ.snd.withDensity fun y ↦ ENNReal.ofReal (qRatio x y) := fun x ↦
    Kernel.withDensity_apply (Kernel.const α ρ.snd) hq_enn x
  have hη_markov : IsMarkovKernel η := ⟨fun x ↦ ⟨by
    rw [hη_eq x, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ←
      ofReal_integral_eq_lintegral_ofReal (hq_slice x) (ae_of_all _ fun y ↦ (hq_pos x y).le),
      hq_int x, ENNReal.ofReal_one]⟩⟩
  let σ : Measure (α × β) := ρ.fst ⊗ₘ η; have hσ_prob : IsProbabilityMeasure σ := inferInstance
  have hσ_eq : σ = μProd.withDensity fun z : α × β ↦ ENNReal.ofReal (qRatio z.1 z.2) := by
    ext s hs; rw [Measure.compProd_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs]
    change ∫⁻ x : α, (η x) (Prod.mk x ⁻¹' s) ∂ρ.fst = ∫⁻ z : α × β, s.indicator (fun z ↦
      ENNReal.ofReal (qRatio z.1 z.2)) z ∂(ρ.fst.prod ρ.snd)
    rw [lintegral_prod _ ((show Measurable (fun z : α × β ↦ ENNReal.ofReal (qRatio z.1 z.2)) from
      hq_enn).indicator hs).aemeasurable]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [η]
    rw [Kernel.withDensity_apply (Kernel.const α ρ.snd) hq_enn x, withDensity_apply _
      (measurable_prodMk_left hs), ← lintegral_indicator (measurable_prodMk_left hs)]; rfl
  have hρ_σ : ρ ≪ σ := hac.trans (by
    rw [hσ_eq]; refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
    rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff hs (show Measurable (fun z : α × β ↦
      ENNReal.ofReal (qRatio z.1 z.2)) from hq_enn)] at hs0
    refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.1 hs0)
    simp only [Set.mem_ofPred_eq, not_imp]
    exact ⟨hz, (ENNReal.ofReal_pos.2 (hq_pos z.1 z.2)).ne'⟩)
  have hllr_σ_μProd : llr σ μProd =ᵐ[ρ] fun z : α × β ↦ Real.log (qRatio z.1 z.2) := by
    refine hac.ae_le ?_
    have hlt := TauCeti.llr_withDensity_exp (R := μProd) (f := fun z : α × β ↦ Real.log (qRatio
      z.1 z.2)) hq_meas.log.aemeasurable
    rwa [← show (fun z : α × β ↦ ENNReal.ofReal (qRatio z.1 z.2)) = fun z : α × β ↦ ENNReal.ofReal
      (Real.exp (Real.log (qRatio z.1 z.2))) from
      funext fun z ↦ by rw [Real.exp_log (hq_pos z.1 z.2)], ← hσ_eq] at hlt
  have hllr_ρ_σ : llr ρ σ =ᵐ[ρ] fun z : α × β ↦ llr ρ μProd z - Real.log (qRatio z.1 z.2) := by
    filter_upwards [TauCeti.llr_add_llr hρ_σ hac, hllr_σ_μProd] with z hz1 hz2
    have hsum : llr ρ σ z + llr σ μProd z = llr ρ μProd z := hz1; linarith
  have hllr_σ_int : Integrable (llr ρ σ) ρ := (integrable_congr hllr_ρ_σ).2 (hllr.sub hlog_int)
  have hkl_comp : klDiv ρ σ = ∫⁻ x : α, klDiv (ρ.condKernel x) (η x) ∂ρ.fst := by
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]; exact TauCeti.klDiv_compProd_right
  simp_rw [← hη_eq]
  rw [integral_toReal (ProbabilityTheory.Kernel.measurable_klDiv ρ.condKernel η).aemeasurable
    (ae_lt_top (ProbabilityTheory.Kernel.measurable_klDiv ρ.condKernel η) (hkl_comp ▸ klDiv_ne_top
    hρ_σ hllr_σ_int)), ← hkl_comp, toReal_klDiv hρ_σ hllr_σ_int, toReal_klDiv hac hllr,
    integral_congr_ae hllr_ρ_σ, integral_sub hllr hlog_int, baLowerBound_def]
  simp only [probReal_univ, add_sub_cancel_right]; ring
/-- Tightness of the Barber–Agakov bound when `qRatio` agrees `ρ.fst.prod ρ.snd`-a.e. with the
Radon–Nikodym derivative $\frac{\mathrm{d}\rho}{\mathrm{d}(\rho_1 \otimes \rho_2)}$. -/
theorem baLowerBound_eq_toReal_mutualInfo_of_rnDeriv (ρ : Measure (α × β)) [IsProbabilityMeasure
    ρ] {r : α → β → ℝ} (hr_ae : ∀ᵐ z ∂(ρ.fst.prod ρ.snd), r z.1 z.2 = (ρ.rnDeriv (ρ.fst.prod
    ρ.snd) z).toReal) (hfin : mutualInfo ρ ≠ ⊤) : baLowerBound ρ r = (mutualInfo ρ).toReal := by
  let μProd := ρ.fst.prod ρ.snd; rw [mutualInfo_def] at hfin ⊢
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.1 hfin
  have hae : (fun z : α × β ↦ Real.log (r z.1 z.2)) =ᵐ[ρ] llr ρ μProd := by
    filter_upwards [hac.ae_le hr_ae] with z hz; dsimp only [μProd]; rw [llr_def, hz]
  rw [baLowerBound_def, integral_congr_ae hae, toReal_klDiv hac hllr]
  dsimp only [μProd]; simp only [probReal_univ, add_sub_cancel_right]
/-- Unnormalized Barber–Agakov (`UBA`) mutual information lower bound (Eq. (2)):
$I_{\mathrm{UBA}}(\rho \mid g) = \int g(x, y) \, \mathrm{d}\rho(x, y) - \int \log(\int \exp(g(x,
y')) \, \mathrm{d}\rho_2(y')) \, \mathrm{d}\rho_1(x)$. -/
noncomputable def ubaLowerBound (ρ : Measure (α × β)) (g : α → β → ℝ) : ℝ := ∫ z : α × β, g z.1
    z.2 ∂ρ - ∫ x : α, Real.log (∫ y', Real.exp (g x y') ∂ρ.snd) ∂ρ.fst
/-- Definitional unfolding of `ubaLowerBound`. -/
theorem ubaLowerBound_def (ρ : Measure (α × β)) (g : α → β → ℝ) : ubaLowerBound ρ g = ∫ z : α × β,
    g z.1 z.2 ∂ρ - ∫ x : α, Real.log (∫ y', Real.exp (g x y') ∂ρ.snd) ∂ρ.fst := (rfl)
/-- Pointwise evaluation of `ubaLowerBound`. -/
@[simp, grind =]
theorem ubaLowerBound_apply (ρ : Measure (α × β)) (g : α → β → ℝ) : ubaLowerBound ρ g = ∫ z : α ×
    β, g z.1 z.2 ∂ρ - ∫ x : α, Real.log (∫ y', Real.exp (g x y') ∂ρ.snd) ∂ρ.fst := (rfl)
/-- Substituting the energy-based density ratio $q_{\mathrm{ratio}}(x, y) = \exp(g(x, y)) / \int
\exp(g(x, y')) \, \mathrm{d}\rho_2(y')$ into `baLowerBound` recovers `ubaLowerBound ρ g`. -/
theorem baLowerBound_tilted_eq_ubaLowerBound (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g : α
    → β → ℝ) (hgInt : Integrable (fun z : α × β ↦ g z.1 z.2) ρ) (hExpInt : ∀ x, Integrable (fun y'
    ↦ Real.exp (g x y')) ρ.snd) (hLogInt : Integrable (fun x : α ↦ Real.log (∫ y', Real.exp (g x
    y') ∂ρ.snd)) ρ.fst) : baLowerBound ρ (fun x y ↦ Real.exp (g x y) / ∫ y', Real.exp (g x y')
    ∂ρ.snd) = ubaLowerBound ρ g := by
  rw [baLowerBound_def, show (fun z : α × β ↦ Real.log (Real.exp (g z.1 z.2) / ∫ y', Real.exp (g
    z.1 y') ∂ρ.snd)) = fun z : α × β ↦ g z.1 z.2 - Real.log (∫ y', Real.exp (g z.1 y') ∂ρ.snd)
    from funext fun z ↦ by
      rw [Real.log_div (Real.exp_pos _).ne' (integral_exp_pos (hExpInt z.1)).ne', Real.log_exp],
    integral_sub hgInt (integrable_comp_fst' hLogInt), integral_comp_fst' hLogInt,
    ubaLowerBound_def]
/-- `floLowerBound ρ g u` is bounded above by `ubaLowerBound ρ g`. -/
theorem floLowerBound_le_ubaLowerBound (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g u : α → β
    → ℝ) (huInt : Integrable (fun z : α × β ↦ u z.1 z.2 + Real.exp (-u z.1 z.2) *
    contrastNormalizer ρ.snd g z.1 z.2) ρ) (hgInt : Integrable (fun z : α × β ↦ g z.1 z.2) ρ)
    (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd) (hLogInt : Integrable (fun x :
    α ↦ Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)) ρ.fst) : floLowerBound ρ g u ≤ ubaLowerBound ρ
    g := floLowerBound_le_uba ρ g u huInt hgInt hExpInt hLogInt
/-- Profiling out `optimalFLOAux` in `floLowerBound` recovers `ubaLowerBound ρ g`. -/
theorem floLowerBound_optimalFLOAux_eq_ubaLowerBound (ρ : Measure (α × β)) [IsProbabilityMeasure
    ρ] (g : α → β → ℝ) (hgInt : Integrable (fun z : α × β ↦ g z.1 z.2) ρ) (hExpInt : ∀ x,
    Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd) (hLogInt : Integrable (fun x : α ↦ Real.log (∫
    y', Real.exp (g x y') ∂ρ.snd)) ρ.fst) : floLowerBound ρ g (optimalFLOAux ρ.snd g) =
    ubaLowerBound ρ g := floLowerBound_optimalFLOAux_eq_uba ρ g hgInt hExpInt hLogInt
/-- The `UBA` objective lower-bounds mutual information. -/
theorem ofReal_ubaLowerBound_le_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g : α →
    β → ℝ) (hg : Measurable (Function.uncurry g)) (hgInt : Integrable (fun z : α × β ↦ g z.1 z.2)
    ρ) (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd) (hLogInt : Integrable (fun x
    : α ↦ Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)) ρ.fst) : ENNReal.ofReal (ubaLowerBound ρ g) ≤
    mutualInfo ρ := by
  have hZ_meas : Measurable (fun x : α ↦ ∫ y', Real.exp (g x y') ∂ρ.snd) :=
    (StronglyMeasurable.integral_prod_right hg.exp.stronglyMeasurable).measurable
  rw [← baLowerBound_tilted_eq_ubaLowerBound ρ g hgInt hExpInt hLogInt]
  exact ofReal_baLowerBound_le_mutualInfo ρ _ (hg.exp.div (hZ_meas.comp measurable_fst)) (fun x y
    ↦ div_pos (Real.exp_pos _) (integral_exp_pos (hExpInt x)))
    fun x ↦ by rw [integral_div, div_self (integral_exp_pos (hExpInt x)).ne']
/-- Donsker–Varadhan (`DV`) mutual information lower bound. -/
noncomputable def dvLowerBound (ρ : Measure (α × β)) (g : α → β → ℝ) : ℝ := ∫ z : α × β, g z.1 z.2
    ∂ρ - Real.log (∫ z : α × β, Real.exp (g z.1 z.2) ∂(ρ.fst.prod ρ.snd))
/-- Definitional unfolding of `dvLowerBound`. -/
theorem dvLowerBound_def (ρ : Measure (α × β)) (g : α → β → ℝ) : dvLowerBound ρ g = ∫ z : α × β, g
    z.1 z.2 ∂ρ - Real.log (∫ z : α × β, Real.exp (g z.1 z.2) ∂(ρ.fst.prod ρ.snd)) := (rfl)
/-- Pointwise evaluation of `dvLowerBound`. -/
@[simp, grind =]
theorem dvLowerBound_apply (ρ : Measure (α × β)) (g : α → β → ℝ) : dvLowerBound ρ g = ∫ z : α × β,
    g z.1 z.2 ∂ρ - Real.log (∫ z : α × β, Real.exp (g z.1 z.2) ∂(ρ.fst.prod ρ.snd)) := (rfl)
/-- The Donsker–Varadhan bound lower-bounds mutual information. -/
theorem ofReal_dvLowerBound_le_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g : α →
    β → ℝ) (hgInt : Integrable (fun z : α × β ↦ g z.1 z.2) ρ) (hExpProd : Integrable (fun z : α ×
    β ↦ Real.exp (g z.1 z.2)) (ρ.fst.prod ρ.snd)) : ENNReal.ofReal (dvLowerBound ρ g) ≤ mutualInfo
    ρ := by
  rw [mutualInfo_def]; exact TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hgInt hExpProd
/-- Conditional-partition normalization improves upon global normalization: `dvLowerBound ρ g ≤
ubaLowerBound ρ g`. -/
theorem dvLowerBound_le_ubaLowerBound (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g : α → β →
    ℝ) (hExpProd : Integrable (fun z : α × β ↦ Real.exp (g z.1 z.2)) (ρ.fst.prod ρ.snd)) (hExpInt
    : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd) (hLogInt : Integrable (fun x : α ↦
    Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)) ρ.fst) : dvLowerBound ρ g ≤ ubaLowerBound ρ g := by
  let Z : α → ℝ := fun x ↦ ∫ y', Real.exp (g x y') ∂ρ.snd
  have hexp_prod : ∫ z : α × β, Real.exp (g z.1 z.2) ∂(ρ.fst.prod ρ.snd) = ∫ x : α, Z x ∂ρ.fst :=
    integral_prod _ hExpProd
  have hM_pos : 0 < ∫ x : α, Z x ∂ρ.fst := hexp_prod ▸ integral_exp_pos hExpProd
  set M := ∫ x : α, Z x ∂ρ.fst
  have hmono : ∫ x : α, (Real.log (Z x) - Real.log M) ∂ρ.fst ≤ ∫ x : α, (Z x / M - 1) ∂ρ.fst :=
    integral_mono (hLogInt.sub (integrable_const (Real.log M)))
    ((hExpProd.integral_prod_left.div_const M).sub (integrable_const (1 : ℝ))) fun x ↦ by
      simp only; rw [← Real.log_div (integral_exp_pos (hExpInt x)).ne' hM_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (integral_exp_pos (hExpInt x)) hM_pos)
  rw [integral_sub hLogInt (integrable_const (Real.log M)), integral_sub
    (hExpProd.integral_prod_left.div_const M) (integrable_const (1 : ℝ))] at hmono
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div] at hmono
  rw [div_self hM_pos.ne', sub_self] at hmono; rw [dvLowerBound_def, hexp_prod, ubaLowerBound_def]
  linarith
/-- Variational equality for `dvLowerBound`: supremum over bounded measurable critics equals
`mutualInfo ρ`. -/
theorem iSup_dvLowerBound_eq_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] : (⨆ (g : α
    → β → ℝ) (_ : Measurable (Function.uncurry g)) (_ : ∃ C, ∀ x y, |g x y| ≤ C), ENNReal.ofReal
    (dvLowerBound ρ g)) = mutualInfo ρ := by
  rw [mutualInfo_def, TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp]
  exact le_antisymm (iSup₂_le fun g hg ↦ iSup_le fun ⟨C, hC⟩ ↦ le_iSup_of_le (Function.uncurry g)
    (le_iSup_of_le hg (le_iSup_of_le ⟨C, fun z ↦ hC z.1 z.2⟩ le_rfl))) (iSup₂_le fun f hf ↦
    iSup_le fun ⟨C, hC⟩ ↦ le_iSup_of_le (fun x y ↦ f (x, y)) (le_iSup_of_le hf (le_iSup_of_le ⟨C,
    fun x y ↦ hC (x, y)⟩ le_rfl)))
/-- Variational tightness of `UBA` over all bounded measurable critics `g`. -/
theorem iSup_ubaLowerBound_eq_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] : (⨆ (g :
    α → β → ℝ) (_ : Measurable (Function.uncurry g)) (_ : ∃ C, ∀ x y, |g x y| ≤ C), ENNReal.ofReal
    (ubaLowerBound ρ g)) = mutualInfo ρ := by
  refine le_antisymm (iSup₂_le fun g hg ↦ iSup_le fun ⟨C, hC⟩ ↦ by
      obtain ⟨hgInt, hExpInt, _, _, _, hLogInt, _, _⟩ := bounded_critic_integrabilities ρ hg hC
      exact ofReal_ubaLowerBound_le_mutualInfo ρ g hg hgInt hExpInt hLogInt) ?_
  rw [← iSup_dvLowerBound_eq_mutualInfo ρ]
  refine iSup₂_le fun g hg ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
  obtain ⟨_, hExpInt, _, _, _, hLogInt, _, hexp_prod⟩ := bounded_critic_integrabilities ρ hg hC
  exact (ENNReal.ofReal_le_ofReal (dvLowerBound_le_ubaLowerBound ρ g hexp_prod hExpInt
    hLogInt)).trans (le_iSup_of_le g (le_iSup_of_le hg (le_iSup_of_le ⟨C, hC⟩ le_rfl)))
end BarberAgakovAndUBA

section NWJTUBAFDV
section EmpiricalDefs
variable {α β : Type*}
/-- Empirical per-anchor `DV` / contrast log-normalizer objective. -/
noncomputable def empiricalDV (g : α → β → ℝ) (K : ℕ) (batch : Fin K → α × β) (i : Fin K) : ℝ :=
    -Real.log ((1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (contrastScore g (batch i).1 (batch i).2
    (batch j).2))
/-- Definitional unfolding of `empiricalDV`. -/
theorem empiricalDV_def (g : α → β → ℝ) (K : ℕ) (batch : Fin K → α × β) (i : Fin K) : empiricalDV
    g K batch i = -Real.log ((1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (contrastScore g (batch i).1
    (batch i).2 (batch j).2)) := (rfl)
/-- Evaluation of `empiricalDV` in terms of `g`. -/
@[simp, grind =]
theorem empiricalDV_apply (g : α → β → ℝ) (K : ℕ) (batch : Fin K → α × β) (i : Fin K) :
    empiricalDV g K batch i = -Real.log ((1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (g (batch i).1
    (batch j).2 - g (batch i).1 (batch i).2)) := (rfl)
/-- Algebraic decomposition of `empiricalDV` as positive score minus log-mean normalizer. -/
theorem empiricalDV_eq_sub_log_mean (g : α → β → ℝ) {K : ℕ} (hK : 1 ≤ K) (batch : Fin K → α × β)
    (i : Fin K) : empiricalDV g K batch i = g (batch i).1 (batch i).2 - Real.log ((1 / (K : ℝ)) *
    ∑ j : Fin K, Real.exp (g (batch i).1 (batch j).2)) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hsum_pos := Finset.sum_pos (fun j _ ↦ Real.exp_pos (g (batch i).1 (batch j).2))
    ⟨i, Finset.mem_univ i⟩
  rw [empiricalDV_apply, show ((1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (g (batch i).1 (batch j).2 -
    g (batch i).1 (batch i).2)) = ((1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (g (batch i).1
    (batch j).2)) / Real.exp (g (batch i).1 (batch i).2) from by
      simp_rw [Real.exp_sub, ← Finset.sum_div, mul_div_assoc],
    Real.log_div (mul_pos (one_div_pos.mpr hK_pos) hsum_pos).ne' (Real.exp_pos _).ne',
    Real.log_exp]; ring
/-- Fenchel–Donsker–Varadhan (`FDV`) objective (Eq. (9), lines 847–848), taking `gStop` for the
stop-gradient denominator and `g` for the active numerator. -/
noncomputable def empiricalFDV (g gStop : α → β → ℝ) (K : ℕ) (batch : Fin K → α × β) (i : Fin K) :
    ℝ := empiricalDV gStop K batch i + (∑ j : Fin K, Real.exp (contrastScore g (batch i).1 (batch
    i).2 (batch j).2)) / (∑ j : Fin K, Real.exp (contrastScore gStop (batch i).1 (batch i).2
    (batch j).2)) - 1
/-- Definitional unfolding of `empiricalFDV`. -/
theorem empiricalFDV_def (g gStop : α → β → ℝ) (K : ℕ) (batch : Fin K → α × β) (i : Fin K) :
    empiricalFDV g gStop K batch i = empiricalDV gStop K batch i + (∑ j : Fin K, Real.exp
    (contrastScore g (batch i).1 (batch i).2 (batch j).2)) / (∑ j : Fin K, Real.exp (contrastScore
    gStop (batch i).1 (batch i).2 (batch j).2)) - 1 := (rfl)
/-- Pointwise evaluation of `empiricalFDV`. -/
@[simp, grind =]
theorem empiricalFDV_apply (g gStop : α → β → ℝ) (K : ℕ) (batch : Fin K → α × β) (i : Fin K) :
    empiricalFDV g gStop K batch i = empiricalDV gStop K batch i + (∑ j : Fin K, Real.exp (g
    (batch i).1 (batch j).2 - g (batch i).1 (batch i).2)) / (∑ j : Fin K, Real.exp (gStop (batch
    i).1 (batch j).2 - gStop (batch i).1 (batch i).2)) - 1 := (rfl)
/-- Forward evaluation identity: when `gStop = g` and `1 ≤ K`, `empiricalFDV g g = empiricalDV g`.
-/
theorem empiricalFDV_self_eq_empiricalDV (g : α → β → ℝ) {K : ℕ} (_hK : 1 ≤ K) (batch : Fin K → α
    × β) (i : Fin K) : empiricalFDV g g K batch i = empiricalDV g K batch i := by
  have hsum_pos := Finset.sum_pos (fun j _ ↦ Real.exp_pos (g (batch i).1 (batch j).2 - g (batch
    i).1 (batch i).2)) ⟨i, Finset.mem_univ i⟩
  rw [empiricalFDV_apply, div_self hsum_pos.ne', add_sub_cancel_right]
/-- Gradient relation between `empiricalFDV` (stop-gradient at `g θ₀`, loss-minimization sign) and
`empiricalDV`: the derivative of `θ ↦ empiricalFDV (g θ) (g θ₀)` at `θ₀` negates that of `DV`. -/
theorem hasDerivAt_empiricalFDV_eq_neg_empiricalDV (g : ℝ → α → β → ℝ) {K : ℕ} (hK : 1 ≤ K) (batch
    : Fin K → α × β) (i : Fin K) {θ₀ : ℝ} {g' : α → β → ℝ} (hg : ∀ y, HasDerivAt (fun θ ↦ g θ
    (batch i).1 y) (g' (batch i).1 y) θ₀) : ∃ d : ℝ, HasDerivAt (fun θ ↦ empiricalDV (g θ) K batch
    i) d θ₀ ∧ HasDerivAt (fun θ ↦ empiricalFDV (g θ) (g θ₀) K batch i) (-d) θ₀ := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  let c : ℝ → Fin K → ℝ := fun θ j ↦ g θ (batch i).1 (batch j).2 - g θ (batch i).1 (batch i).2
  let c' : Fin K → ℝ := fun j ↦ g' (batch i).1 (batch j).2 - g' (batch i).1 (batch i).2
  let S0 : ℝ := ∑ j : Fin K, Real.exp (c θ₀ j)
  let S' : ℝ := ∑ j : Fin K, Real.exp (c θ₀ j) * c' j
  have hS0_pos : 0 < S0 := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩
  have hS_deriv : HasDerivAt (fun θ ↦ ∑ j : Fin K, Real.exp (c θ j)) S' θ₀ :=
    HasDerivAt.fun_sum fun j _ ↦ ((hg (batch j).2).sub (hg (batch i).2)).exp
  refine ⟨-(S' / S0), ?_, ?_⟩
  · have hlog := ((Real.hasDerivAt_log (mul_pos (one_div_pos.mpr hK_pos) hS0_pos).ne').comp θ₀
      (hS_deriv.const_mul (1 / (K : ℝ)))).neg
    have hd : HasDerivAt (fun θ ↦ empiricalDV (g θ) K batch i) (-(((1 / (K : ℝ)) * S0)⁻¹ * ((1 /
      (K : ℝ)) * S'))) θ₀ := hlog.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ by
        simp only [empiricalDV_apply, c, Pi.neg_apply, Function.comp_apply])
    convert hd using 1; field_simp [hK_pos.ne', hS0_pos.ne']
  · have hfdv := ((hasDerivAt_const θ₀ (empiricalDV (g θ₀) K batch i)).add
      (hS_deriv.div_const S0)).sub (hasDerivAt_const θ₀ (1 : ℝ))
    have hfdv' : HasDerivAt (fun θ ↦ empiricalFDV (g θ) (g θ₀) K batch i) (0 + S' / S0 - 0) θ₀ :=
      hfdv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ by
        simp only [empiricalFDV_apply, c, S0, Pi.sub_apply, Pi.add_apply])
    simpa only [zero_add, sub_zero, neg_neg] using hfdv'

/-- Ascent-aligned Fenchel–Donsker–Varadhan (`FDV`) surrogate obtained from Eq. (9) by replacing
`+` with `-` before the normalized exponential ratio so that maximizing `repairedEmpiricalFDV`
matches both the value and the exact gradient of `empiricalDV` at the stop-gradient point. -/
noncomputable def repairedEmpiricalFDV (g gStop : α → β → ℝ) (K : ℕ) (batch : Fin K → α × β)
    (i : Fin K) : ℝ :=
  empiricalDV gStop K batch i - ((∑ j : Fin K, Real.exp (contrastScore g (batch i).1 (batch i).2
    (batch j).2)) / (∑ j : Fin K, Real.exp (contrastScore gStop (batch i).1 (batch i).2
    (batch j).2)) - 1)

/-- Definitional unfolding of `repairedEmpiricalFDV`. -/
theorem repairedEmpiricalFDV_def (g gStop : α → β → ℝ) (K : ℕ) (batch : Fin K → α × β)
    (i : Fin K) :
    repairedEmpiricalFDV g gStop K batch i = empiricalDV gStop K batch i -
      ((∑ j : Fin K, Real.exp (contrastScore g (batch i).1 (batch i).2 (batch j).2)) /
        (∑ j : Fin K, Real.exp (contrastScore gStop (batch i).1 (batch i).2 (batch j).2)) - 1) :=
  (rfl)

/-- Pointwise evaluation of `repairedEmpiricalFDV`. -/
@[simp, grind =]
theorem repairedEmpiricalFDV_apply (g gStop : α → β → ℝ) (K : ℕ) (batch : Fin K → α × β)
    (i : Fin K) :
    repairedEmpiricalFDV g gStop K batch i = empiricalDV gStop K batch i -
      ((∑ j : Fin K, Real.exp (g (batch i).1 (batch j).2 - g (batch i).1 (batch i).2)) /
        (∑ j : Fin K, Real.exp (gStop (batch i).1 (batch j).2 - gStop (batch i).1 (batch i).2)) -
        1) :=
  (rfl)

/-- Forward evaluation identity: when `gStop = g` and `1 ≤ K`, `repairedEmpiricalFDV g g` agrees
with `empiricalDV g`. -/
theorem repairedEmpiricalFDV_self_eq_empiricalDV (g : α → β → ℝ) {K : ℕ} (_hK : 1 ≤ K)
    (batch : Fin K → α × β) (i : Fin K) :
    repairedEmpiricalFDV g g K batch i = empiricalDV g K batch i := by
  have hsum_pos := Finset.sum_pos (fun j _ ↦ Real.exp_pos (g (batch i).1 (batch j).2 - g (batch
    i).1 (batch i).2)) ⟨i, Finset.mem_univ i⟩
  rw [repairedEmpiricalFDV_apply, div_self hsum_pos.ne', sub_self, sub_zero]

/-- Exact gradient agreement between `repairedEmpiricalFDV` (stop-gradient at `g θ₀`) and
`empiricalDV`: the derivative of `θ ↦ repairedEmpiricalFDV (g θ) (g θ₀)` at `θ₀` equals that of
`empiricalDV`. -/
theorem hasDerivAt_repairedEmpiricalFDV_eq_empiricalDV (g : ℝ → α → β → ℝ) {K : ℕ} (hK : 1 ≤ K)
    (batch : Fin K → α × β) (i : Fin K) {θ₀ : ℝ} {g' : α → β → ℝ}
    (hg : ∀ y, HasDerivAt (fun θ ↦ g θ (batch i).1 y) (g' (batch i).1 y) θ₀) :
    ∃ d : ℝ, HasDerivAt (fun θ ↦ empiricalDV (g θ) K batch i) d θ₀ ∧
      HasDerivAt (fun θ ↦ repairedEmpiricalFDV (g θ) (g θ₀) K batch i) d θ₀ := by
  obtain ⟨d, hdv, hfdv⟩ := hasDerivAt_empiricalFDV_eq_neg_empiricalDV g hK batch i hg
  refine ⟨d, hdv, ?_⟩
  have hrep : HasDerivAt (fun θ ↦ 2 * empiricalDV (g θ₀) K batch i -
      empiricalFDV (g θ) (g θ₀) K batch i) (0 - (-d)) θ₀ :=
    (hasDerivAt_const θ₀ (2 * empiricalDV (g θ₀) K batch i)).sub hfdv
  have hcongr : (fun θ ↦ 2 * empiricalDV (g θ₀) K batch i - empiricalFDV (g θ) (g θ₀) K batch i) =
      fun θ ↦ repairedEmpiricalFDV (g θ) (g θ₀) K batch i := by
    funext θ
    simp only [empiricalFDV_apply, repairedEmpiricalFDV_apply]
    ring
  simpa only [hcongr, zero_sub, neg_neg] using hrep
end EmpiricalDefs

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
/-- Nguyen–Wainwright–Jordan (`NWJ`) mutual information lower bound. -/
noncomputable def nwjLowerBound (ρ : Measure (α × β)) (g : α → β → ℝ) : ℝ := ∫ z : α × β, g z.1
    z.2 ∂ρ - ∫ x : α, Real.exp (-1) * (∫ y', Real.exp (g x y') ∂ρ.snd) ∂ρ.fst
/-- Definitional unfolding of `nwjLowerBound`. -/
theorem nwjLowerBound_def (ρ : Measure (α × β)) (g : α → β → ℝ) : nwjLowerBound ρ g = ∫ z : α × β,
    g z.1 z.2 ∂ρ - ∫ x : α, Real.exp (-1) * (∫ y', Real.exp (g x y') ∂ρ.snd) ∂ρ.fst := (rfl)
/-- Pointwise evaluation of `nwjLowerBound`. -/
@[simp, grind =]
theorem nwjLowerBound_apply (ρ : Measure (α × β)) (g : α → β → ℝ) : nwjLowerBound ρ g = ∫ z : α ×
    β, g z.1 z.2 ∂ρ - ∫ x : α, Real.exp (-1) * (∫ y', Real.exp (g x y') ∂ρ.snd) ∂ρ.fst := (rfl)
/-- Product-measure form of `nwjLowerBound` matching Table 1. -/
theorem nwjLowerBound_eq_prod (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g : α → β → ℝ)
    (hExpProd : Integrable (fun z : α × β ↦ Real.exp (g z.1 z.2)) (ρ.fst.prod ρ.snd)) :
    nwjLowerBound ρ g = ∫ z : α × β, g z.1 z.2 ∂ρ - ∫ z : α × β, Real.exp (g z.1 z.2 - 1)
    ∂(ρ.fst.prod ρ.snd) := by
  rw [nwjLowerBound_def, integral_prod _ ((hExpProd.const_mul (Real.exp (-1))).congr
    (ae_of_all _ fun z ↦ by dsimp only; rw [← Real.exp_add, neg_add_eq_sub]))]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [show (fun y' : β ↦ Real.exp (g x y' - 1)) = fun y' ↦ Real.exp (-1) * Real.exp (g x y') from
    funext fun y' ↦ by rw [← Real.exp_add, neg_add_eq_sub], integral_const_mul]
/-- The `NWJ` bound is bounded above by the `UBA` bound: $I_{\mathrm{NWJ}} \le I_{\mathrm{UBA}}$.
-/
theorem nwjLowerBound_le_ubaLowerBound (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g : α → β →
    ℝ) (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd) (hZ_int : Integrable (fun x
    : α ↦ ∫ y', Real.exp (g x y') ∂ρ.snd) ρ.fst) (hLogInt : Integrable (fun x : α ↦ Real.log (∫
    y', Real.exp (g x y') ∂ρ.snd)) ρ.fst) : nwjLowerBound ρ g ≤ ubaLowerBound ρ g := by
  rw [nwjLowerBound_def, ubaLowerBound_def]
  have hle : ∫ x : α, Real.log (∫ y', Real.exp (g x y') ∂ρ.snd) ∂ρ.fst ≤ ∫ x : α, Real.exp (-1) *
    (∫ y', Real.exp (g x y') ∂ρ.snd) ∂ρ.fst := by
    refine integral_mono hLogInt (hZ_int.const_mul (Real.exp (-1))) fun x ↦ ?_
    have hZ := integral_exp_pos (hExpInt x)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hZ (Real.exp_pos 1))
    rw [Real.log_div hZ.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
    rw [Real.exp_neg, inv_mul_eq_div]; linarith
  linarith
/-- The `NWJ` bound lower-bounds mutual information. -/
theorem ofReal_nwjLowerBound_le_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g : α →
    β → ℝ) (hg : Measurable (Function.uncurry g)) (hgInt : Integrable (fun z : α × β ↦ g z.1 z.2)
    ρ) (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd) (hZ_int : Integrable (fun x
    : α ↦ ∫ y', Real.exp (g x y') ∂ρ.snd) ρ.fst) (hLogInt : Integrable (fun x : α ↦ Real.log (∫
    y', Real.exp (g x y') ∂ρ.snd)) ρ.fst) : ENNReal.ofReal (nwjLowerBound ρ g) ≤ mutualInfo ρ :=
    (ENNReal.ofReal_le_ofReal (nwjLowerBound_le_ubaLowerBound ρ g hExpInt hZ_int hLogInt)).trans
    (ofReal_ubaLowerBound_le_mutualInfo ρ g hg hgInt hExpInt hLogInt)
/-- Tightness of `NWJ` at the self-normalized optimal critic $g^*(x, y) = 1 + \log
\frac{\mathrm{d}\rho}{\mathrm{d}(\rho_1 \otimes \rho_2)}(x, y)$. -/
theorem nwjLowerBound_eq_toReal_mutualInfo_of_rnDeriv (ρ : Measure (α × β)) [IsProbabilityMeasure
    ρ] {r : α → β → ℝ} (hr_pos : ∀ x y, 0 < r x y) (hr_ae : ∀ᵐ z ∂(ρ.fst.prod ρ.snd), r z.1 z.2 =
    (ρ.rnDeriv (ρ.fst.prod ρ.snd) z).toReal) (hfin : mutualInfo ρ ≠ ⊤) : nwjLowerBound ρ (fun x y
    ↦ 1 + Real.log (r x y)) = (mutualInfo ρ).toReal := by
  let μProd := ρ.fst.prod ρ.snd; rw [mutualInfo_def] at hfin ⊢
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.1 hfin
  have hllr_eq : (fun z : α × β ↦ Real.log (r z.1 z.2)) =ᵐ[ρ] llr ρ μProd := by
    filter_upwards [hac.ae_le hr_ae] with z hz; rw [llr_def, hz]
  have h1 : ∫ z : α × β, (1 + Real.log (r z.1 z.2)) ∂ρ = 1 + (klDiv ρ μProd).toReal := by
    rw [integral_add (integrable_const 1) ((integrable_congr hllr_eq).2 hllr), integral_const,
      probReal_univ, smul_eq_mul, mul_one, integral_congr_ae hllr_eq, toReal_klDiv hac hllr]
    dsimp only [μProd]; simp only [probReal_univ, add_sub_cancel_right]
  have hmarg : ∀ᵐ x ∂ρ.fst, Real.exp (-1) * (∫ y' : β, Real.exp (1 + Real.log (r x y')) ∂ρ.snd) =
    1 := by
    filter_upwards [ae_snd_integral_rnDeriv_eq_one' ρ hac, Measure.ae_ae_of_ae_prod hr_ae] with x
      hx_one hx_eq
    rw [show (fun y' : β ↦ Real.exp (1 + Real.log (r x y'))) = fun y' ↦ Real.exp 1 * r x y' from
        funext fun y' ↦ by rw [Real.exp_add, Real.exp_log (hr_pos x y')],
      integral_const_mul, integral_congr_ae hx_eq, hx_one, mul_one, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero]
  rw [nwjLowerBound_def, h1, integral_congr_ae hmarg, integral_const, probReal_univ, smul_eq_mul,
    mul_one, add_sub_cancel_left]
/-- Tractable Unnormalized Barber–Agakov (`TUBA`) mutual information lower bound (Poole et al.
2019; Section 2.3 line 853, corrected sign `- u(x)`). -/
noncomputable def tubaLowerBound (ρ : Measure (α × β)) (g : α → β → ℝ) (u : α → ℝ) : ℝ := ∫ z : α
    × β, (g z.1 z.2 - u z.1 + 1 - Real.exp (-u z.1) * ∫ y', Real.exp (g z.1 y') ∂ρ.snd) ∂ρ
/-- Definitional unfolding of `tubaLowerBound`. -/
theorem tubaLowerBound_def (ρ : Measure (α × β)) (g : α → β → ℝ) (u : α → ℝ) : tubaLowerBound ρ g
    u = ∫ z : α × β, (g z.1 z.2 - u z.1 + 1 - Real.exp (-u z.1) * ∫ y', Real.exp (g z.1 y')
    ∂ρ.snd) ∂ρ := (rfl)
/-- Pointwise evaluation of `tubaLowerBound`. -/
@[simp, grind =]
theorem tubaLowerBound_apply (ρ : Measure (α × β)) (g : α → β → ℝ) (u : α → ℝ) : tubaLowerBound ρ
    g u = ∫ z : α × β, (g z.1 z.2 - u z.1 + 1 - Real.exp (-u z.1) * ∫ y', Real.exp (g z.1 y')
    ∂ρ.snd) ∂ρ := (rfl)
/-- Parameterizing `FLO`'s auxiliary critic as $u(x, y) = -g(x, y) + s(x)$ recovers `TUBA`
(Section 2.3, line 853). -/
theorem floLowerBound_tuba_eq (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g : α → β → ℝ) (s :
    α → ℝ) (hInt : Integrable (fun z : α × β ↦ g z.1 z.2 - s z.1 - Real.exp (-s z.1) * ∫ y',
    Real.exp (g z.1 y') ∂ρ.snd) ρ) : floLowerBound ρ g (fun x y ↦ -g x y + s x) = tubaLowerBound ρ
    g s := by
  have heq : (fun z : α × β ↦ -((-g z.1 z.2 + s z.1) + Real.exp (-(-g z.1 z.2 + s z.1)) *
    contrastNormalizer ρ.snd g z.1 z.2)) = fun z : α × β ↦ g z.1 z.2 - s z.1 - Real.exp (-s z.1) *
    ∫ y', Real.exp (g z.1 y') ∂ρ.snd := by
    ext z; rw [contrastNormalizer_apply]; simp_rw [Real.exp_sub, integral_div]
    rw [show -(-g z.1 z.2 + s z.1) = g z.1 z.2 + (-s z.1) by ring, Real.exp_add]
    field_simp [(Real.exp_pos (g z.1 z.2)).ne']; ring
  rw [floLowerBound_def, heq, tubaLowerBound_def, add_comm (1 : ℝ)]
  have h1 := integral_add hInt (integrable_const (1 : ℝ))
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  rw [← h1]; exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; ring)
/-- Setting `u ≡ 1` in `tubaLowerBound` recovers `nwjLowerBound`. -/
theorem nwjLowerBound_eq_tubaLowerBound_one (ρ : Measure (α × β)) (g : α → β → ℝ) (hgInt :
    Integrable (fun z : α × β ↦ g z.1 z.2) ρ) (hZ_int : Integrable (fun x : α ↦ ∫ y', Real.exp (g
    x y') ∂ρ.snd) ρ.fst) : tubaLowerBound ρ g (fun _ ↦ 1) = nwjLowerBound ρ g := by
  rw [tubaLowerBound_def, show (fun z : α × β ↦ g z.1 z.2 - (1 : ℝ) + 1 - Real.exp (-(1 : ℝ)) * ∫
    y', Real.exp (g z.1 y') ∂ρ.snd) = fun z : α × β ↦ g z.1 z.2 - Real.exp (-1) * ∫ y', Real.exp
    (g z.1 y') ∂ρ.snd from funext fun _ ↦ by ring,
    integral_sub hgInt ((integrable_comp_fst' hZ_int).const_mul (Real.exp (-1))),
    integral_const_mul, integral_comp_fst' hZ_int, ← integral_const_mul, nwjLowerBound_def]
/-- `tubaLowerBound ρ g u ≤ ubaLowerBound ρ g`. -/
theorem tubaLowerBound_le_ubaLowerBound (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g : α → β
    → ℝ) (u : α → ℝ) (htInt : Integrable (fun z : α × β ↦ g z.1 z.2 - u z.1 + 1 - Real.exp (-u
    z.1) * ∫ y', Real.exp (g z.1 y') ∂ρ.snd) ρ) (hgInt : Integrable (fun z : α × β ↦ g z.1 z.2) ρ)
    (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd) (hLogInt : Integrable (fun x :
    α ↦ Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)) ρ.fst) : tubaLowerBound ρ g u ≤ ubaLowerBound ρ
    g := by
  rw [tubaLowerBound_def, ubaLowerBound_def, ← integral_comp_fst' hLogInt, ← integral_sub hgInt
    (integrable_comp_fst' hLogInt)]
  refine integral_mono htInt (hgInt.sub (integrable_comp_fst' hLogInt)) fun z ↦ ?_
  have h := Real.add_one_le_exp (Real.log (∫ y', Real.exp (g z.1 y') ∂ρ.snd) - u z.1)
  rw [Real.exp_sub, Real.exp_log (integral_exp_pos (hExpInt z.1)), div_eq_mul_inv, mul_comm _
    (Real.exp (u z.1))⁻¹, ← Real.exp_neg] at h; linarith
/-- Optimal baseline `u*(x) = log ∫ exp(g(x, y')) dρ₂(y')` in `tubaLowerBound` attains
`ubaLowerBound ρ g`. -/
theorem tubaLowerBound_optimal_eq_ubaLowerBound (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g
    : α → β → ℝ) (hgInt : Integrable (fun z : α × β ↦ g z.1 z.2) ρ) (hExpInt : ∀ x, Integrable
    (fun y' ↦ Real.exp (g x y')) ρ.snd) (hLogInt : Integrable (fun x : α ↦ Real.log (∫ y',
    Real.exp (g x y') ∂ρ.snd)) ρ.fst) : tubaLowerBound ρ g (fun x ↦ Real.log (∫ y', Real.exp (g x
    y') ∂ρ.snd)) = ubaLowerBound ρ g := by
  rw [tubaLowerBound_def, show (fun z : α × β ↦ g z.1 z.2 - Real.log (∫ y', Real.exp (g z.1 y')
    ∂ρ.snd) + 1 - Real.exp (-Real.log (∫ y', Real.exp (g z.1 y') ∂ρ.snd)) * ∫ y', Real.exp (g z.1
    y') ∂ρ.snd) = fun z : α × β ↦ g z.1 z.2 - Real.log (∫ y', Real.exp (g z.1 y') ∂ρ.snd) from
    funext fun z ↦ by
      have hZ := integral_exp_pos (hExpInt z.1)
      rw [Real.exp_neg, Real.exp_log hZ, inv_mul_cancel₀ hZ.ne']; ring,
    integral_sub hgInt (integrable_comp_fst' hLogInt), integral_comp_fst' hLogInt,
    ubaLowerBound_def]
/-- `tubaLowerBound` lower-bounds mutual information. -/
theorem ofReal_tubaLowerBound_le_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (g : α
    → β → ℝ) (u : α → ℝ) (hg : Measurable (Function.uncurry g)) (htInt : Integrable (fun z : α × β
    ↦ g z.1 z.2 - u z.1 + 1 - Real.exp (-u z.1) * ∫ y', Real.exp (g z.1 y') ∂ρ.snd) ρ) (hgInt :
    Integrable (fun z : α × β ↦ g z.1 z.2) ρ) (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x
    y')) ρ.snd) (hLogInt : Integrable (fun x : α ↦ Real.log (∫ y', Real.exp (g x y') ∂ρ.snd))
    ρ.fst) : ENNReal.ofReal (tubaLowerBound ρ g u) ≤ mutualInfo ρ := (ENNReal.ofReal_le_ofReal
    (tubaLowerBound_le_ubaLowerBound ρ g u htInt hgInt hExpInt hLogInt)).trans
    (ofReal_ubaLowerBound_le_mutualInfo ρ g hg hgInt hExpInt hLogInt)
end NWJTUBAFDV

section JSD
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Jensen–Shannon divergence discriminator objective from Table 1 (line 803). -/
noncomputable def jsdDiscObj (ρ : Measure (α × β)) (g : α → β → ℝ) : ℝ := ∫ z : α × β, Real.log
    (Real.sigmoid (g z.1 z.2)) ∂ρ + ∫ z : α × β, Real.log (Real.sigmoid (-g z.1 z.2)) ∂(ρ.fst.prod
    ρ.snd)
/-- Definitional unfolding of `jsdDiscObj`. -/
theorem jsdDiscObj_def (ρ : Measure (α × β)) (g : α → β → ℝ) : jsdDiscObj ρ g = ∫ z : α × β,
    Real.log (Real.sigmoid (g z.1 z.2)) ∂ρ + ∫ z : α × β, Real.log (Real.sigmoid (-g z.1 z.2))
    ∂(ρ.fst.prod ρ.snd) := (rfl)
/-- Pointwise evaluation of `jsdDiscObj`. -/
@[simp, grind =]
theorem jsdDiscObj_apply (ρ : Measure (α × β)) (g : α → β → ℝ) : jsdDiscObj ρ g = ∫ z : α × β,
    Real.log (Real.sigmoid (g z.1 z.2)) ∂ρ + ∫ z : α × β, Real.log (Real.sigmoid (-g z.1 z.2))
    ∂(ρ.fst.prod ρ.snd) := (rfl)

private lemma pointwise_jsd_ineq {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 2) : u *
    Real.log (Real.sigmoid t) + v * Real.log (Real.sigmoid (-t)) ≤ u * Real.log u + v * Real.log v
    - 2 * Real.log 2 := by
  have hs0 := Real.sigmoid_pos t; have hs1 := Real.sigmoid_pos (-t); have hneg := Real.sigmoid_neg t
  rcases hu.eq_or_lt with rfl | hu_pos
  · have : v = 2 := by linarith
    subst this; have := Real.log_nonpos hs1.le (Real.sigmoid_le_one (-t))
    simp only [zero_mul, zero_add, Real.log_zero, mul_zero]; linarith
  rcases hv.eq_or_lt with rfl | hv_pos
  · have : u = 2 := by linarith
    subst this; have := Real.log_nonpos hs0.le (Real.sigmoid_le_one t)
    simp only [zero_mul, add_zero, Real.log_zero, mul_zero]; linarith
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (mul_pos two_pos hs0)
    hu_pos)) hu
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (mul_pos two_pos hs1)
    hv_pos)) hv
  rw [Real.log_div (mul_pos two_pos hs0).ne' hu_pos.ne', Real.log_mul two_ne_zero hs0.ne',
    show u * (2 * Real.sigmoid t / u - 1) = 2 * Real.sigmoid t - u by field_simp [hu_pos.ne']] at h1
  rw [Real.log_div (mul_pos two_pos hs1).ne' hv_pos.ne', Real.log_mul two_ne_zero hs1.ne', show v
    * (2 * Real.sigmoid (-t) / v - 1) = 2 * Real.sigmoid (-t) - v by field_simp [hv_pos.ne']] at h2
  have huv_log : u * Real.log 2 + v * Real.log 2 = 2 * Real.log 2 := by rw [← add_mul, huv]
  linarith
private lemma jsd_midpoint_setup (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    let ν := ρ.fst.prod ρ.snd; let m : Measure (α × β) := (2⁻¹ : ℝ≥0) • ρ + (2⁻¹ : ℝ≥0) • ν
    IsProbabilityMeasure m ∧ ρ ≪ m ∧ ν ≪ m ∧ (∀ᵐ z ∂m, (ρ.rnDeriv m z).toReal + (ν.rnDeriv m
    z).toReal = 2) ∧ Integrable (fun z : α × β ↦ (ρ.rnDeriv m z).toReal * Real.log (ρ.rnDeriv m
    z).toReal) m ∧ Integrable (fun z : α × β ↦ (ν.rnDeriv m z).toReal * Real.log (ν.rnDeriv m
    z).toReal) m ∧ 2 * (jensenShannonDiv ρ ν).toReal - 2 * Real.log 2 = ∫ z : α × β, ((ρ.rnDeriv m
    z).toReal * Real.log (ρ.rnDeriv m z).toReal + (ν.rnDeriv m z).toReal * Real.log (ν.rnDeriv m
    z).toReal - 2 * Real.log 2) ∂m := by
  intro ν m; have hhalf_ne : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
  have hm_prob : IsProbabilityMeasure m := ⟨by
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, ← add_smul]; norm_num⟩
  have hρm : ρ ≪ m := (Measure.absolutelyContinuous_smul hhalf_ne).trans
    (Measure.absolutelyContinuous_of_le fun s ↦ by simp [m, add_apply])
  have hνm : ν ≪ m := (Measure.absolutelyContinuous_smul hhalf_ne).trans
    (Measure.absolutelyContinuous_of_le fun s ↦ by simp [m, add_apply])
  have huv_ae : ∀ᵐ z ∂m, (ρ.rnDeriv m z).toReal + (ν.rnDeriv m z).toReal = 2 := by
    filter_upwards [Measure.rnDeriv_add' ((2⁻¹ : ℝ≥0) • ρ) ((2⁻¹ : ℝ≥0) • ν) m,
      Measure.rnDeriv_smul_left' ρ m (2⁻¹ : ℝ≥0), Measure.rnDeriv_smul_left' ν m (2⁻¹ : ℝ≥0),
      m.rnDeriv_self, Measure.rnDeriv_lt_top ρ m, Measure.rnDeriv_lt_top ν m] with z hadd hρs hνs
      hself hρlt hνlt
    have h1 := congrArg ENNReal.toReal (show ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ρ.rnDeriv m z + ((2⁻¹ : ℝ≥0) :
      ℝ≥0∞) * ν.rnDeriv m z = 1 by
      have h0 : ((2⁻¹ : ℝ≥0) • ρ + (2⁻¹ : ℝ≥0) • ν).rnDeriv m z = 1 := hself
      rwa [hadd, Pi.add_apply, hρs, hνs, Pi.smul_apply, Pi.smul_apply] at h0)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hρlt.ne) (ENNReal.mul_ne_top
      ENNReal.coe_ne_top hνlt.ne), ENNReal.toReal_mul, ENNReal.toReal_mul] at h1
    simp only [ENNReal.toReal_one, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_ofNat] at h1
    linarith
  have hklρ_ne_top : klDiv ρ m ≠ ⊤ := fun htop ↦ jensenShannonDiv_ne_top (top_le_iff.mp <| by
    have hle : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv ρ m ≤ jensenShannonDiv ρ ν := by
      rw [jensenShannonDiv_def]; exact le_self_add
    rwa [htop, ENNReal.mul_top hhalf_ne] at hle)
  have hklν_ne_top : klDiv ν m ≠ ⊤ := fun htop ↦ jensenShannonDiv_ne_top (top_le_iff.mp <| by
    have hle : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv ν m ≤ jensenShannonDiv ρ ν := by
      rw [jensenShannonDiv_def]; exact le_add_self
    rwa [htop, ENNReal.mul_top hhalf_ne] at hle)
  have hllrρ := (klDiv_ne_top_iff.1 hklρ_ne_top).2; have hllrν := (klDiv_ne_top_iff.1 hklν_ne_top).2
  have hu_log := (integrable_rnDeriv_mul_log_iff hρm).2 hllrρ
  have hv_log := (integrable_rnDeriv_mul_log_iff hνm).2 hllrν
  refine ⟨hm_prob, hρm, hνm, huv_ae, hu_log, hv_log, ?_⟩
  have hjsd : 2 * (jensenShannonDiv ρ ν).toReal = (klDiv ρ m).toReal + (klDiv ν m).toReal := by
    rw [jensenShannonDiv_def, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hklρ_ne_top)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hklν_ne_top), ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp only [ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_ofNat]; ring
  rw [hjsd, toReal_klDiv hρm hllrρ, toReal_klDiv hνm hllrν]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [← integral_rnDeriv_mul_log hρm, ← integral_rnDeriv_mul_log hνm, ← integral_add hu_log hv_log]
  have hsub := integral_sub (hu_log.add hv_log) (integrable_const (2 * Real.log 2) (μ := m))
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hsub; exact hsub.symm
/-- Universal Jensen–Shannon upper bound on `jsdDiscObj`. -/
theorem jsdDiscObj_le_two_mul_jensenShannonDiv_sub (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (g : α → β → ℝ) (hInt₁ : Integrable (fun z : α × β ↦ Real.log (Real.sigmoid (g z.1 z.2))) ρ)
    (hInt₂ : Integrable (fun z : α × β ↦ Real.log (Real.sigmoid (-g z.1 z.2))) (ρ.fst.prod ρ.snd))
    : jsdDiscObj ρ g ≤ 2 * (jensenShannonDiv ρ (ρ.fst.prod ρ.snd)).toReal - 2 * Real.log 2 := by
  obtain ⟨_, hρm, hνm, huv_ae, hu_log, hv_log, hrhs⟩ := jsd_midpoint_setup ρ
  have hu_int := (integrable_toReal_rnDeriv_mul_iff hρm).2 hInt₁
  have hv_int := (integrable_toReal_rnDeriv_mul_iff hνm).2 hInt₂
  rw [jsdDiscObj_def, ← integral_toReal_rnDeriv_mul hρm, ← integral_toReal_rnDeriv_mul hνm, ←
    integral_add hu_int hv_int, hrhs]
  refine integral_mono_ae (hu_int.add hv_int) ((hu_log.add hv_log).sub (integrable_const (2 *
    Real.log 2))) (huv_ae.mono fun z hz ↦
      pointwise_jsd_ineq ENNReal.toReal_nonneg ENNReal.toReal_nonneg hz)
/-- Variational characterization of `jsdDiscObj` over bounded measurable critics `g`. -/
theorem iSup_jsdDiscObj_eq_two_mul_jensenShannonDiv (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    : (⨆ g : {g : α → β → ℝ // Measurable (Function.uncurry g) ∧ ∃ C, ∀ x y, |g x y| ≤ C},
    jsdDiscObj ρ g.1) = 2 * (jensenShannonDiv ρ (ρ.fst.prod ρ.snd)).toReal - 2 * Real.log 2 := by
  set ν := ρ.fst.prod ρ.snd; set m : Measure (α × β) := (2⁻¹ : ℝ≥0) • ρ + (2⁻¹ : ℝ≥0) • ν
  obtain ⟨hm_prob, hρm, hνm, huv_ae, hu_log, hv_log, hrhs⟩ := jsd_midpoint_setup ρ
  have hbdd_int : ∀ (g : α → β → ℝ), Measurable (Function.uncurry g) → (∃ C, ∀ x y, |g x y| ≤ C) →
    Integrable (fun z : α × β ↦ Real.log (Real.sigmoid (g z.1 z.2))) ρ ∧ Integrable (fun z : α × β
    ↦ Real.log (Real.sigmoid (-g z.1 z.2))) ν := fun g hg ⟨C, hC⟩ ↦ by
    have hbd : ∀ t : ℝ, |t| ≤ C → |Real.log (Real.sigmoid t)| ≤ Real.log (1 + Real.exp C) := fun t
      ht ↦ by
        rw [abs_of_nonpos (Real.log_nonpos (Real.sigmoid_pos t).le (Real.sigmoid_le_one t)),
          Real.sigmoid_def, Real.log_inv, neg_neg]
        exact Real.log_le_log (by positivity)
          (by linarith [Real.exp_le_exp.2 (neg_le.mp (abs_le.mp ht).1)])
    exact ⟨integrable_of_abs_le' (continuous_sigmoid.measurable.comp hg).log fun z ↦ hbd _ (hC _
      _), integrable_of_abs_le' (continuous_sigmoid.measurable.comp hg.neg).log fun z ↦ hbd _
      (by rw [abs_neg]; exact hC _ _)⟩
  have hle_rhs : ∀ g : {g : α → β → ℝ // Measurable (Function.uncurry g) ∧ ∃ C, ∀ x y, |g x y| ≤
    C}, jsdDiscObj ρ g.1 ≤ 2 * (jensenShannonDiv ρ ν).toReal - 2 * Real.log 2 := fun g ↦
    jsdDiscObj_le_two_mul_jensenShannonDiv_sub ρ g.1 (hbdd_int g.1 g.2.1 g.2.2).1 (hbdd_int g.1
    g.2.1 g.2.2).2
  have hne : Nonempty {g : α → β → ℝ // Measurable (Function.uncurry g) ∧
      ∃ C, ∀ x y, |g x y| ≤ C} := ⟨⟨fun _ _ ↦ 0, measurable_const, ⟨0, fun _ _ ↦ by simp⟩⟩⟩
  refine le_antisymm (ciSup_le hle_rhs) ?_
  set u : α × β → ℝ := fun z ↦ min (max (ρ.rnDeriv m z).toReal 0) 2
  have hu_meas : Measurable u := ((Measure.measurable_rnDeriv ρ m).ennreal_toReal.max
    measurable_const).min measurable_const
  have hu_bd : ∀ z, 0 ≤ u z ∧ u z ≤ 2 := fun z ↦ ⟨le_min (le_max_right _ _) (by norm_num),
    min_le_right _ _⟩
  set v : α × β → ℝ := fun z ↦ 2 - u z
  have hv_bd : ∀ z, 0 ≤ v z ∧ v z ≤ 2 :=
    fun z ↦ ⟨by linarith [(hu_bd z).2], by linarith [(hu_bd z).1]⟩
  have huv_eq : ∀ᵐ z ∂m, u z = (ρ.rnDeriv m z).toReal ∧ v z = (ν.rnDeriv m z).toReal := by
    filter_upwards [huv_ae] with z hz
    have hz' : (ρ.rnDeriv m z).toReal + (ν.rnDeriv m z).toReal = 2 := hz
    have hueq : u z = (ρ.rnDeriv m z).toReal := by
      simp only [u, max_eq_left ENNReal.toReal_nonneg, min_eq_left
        (by linarith [ENNReal.toReal_nonneg (a := ν.rnDeriv m z)] : (ρ.rnDeriv m z).toReal ≤ 2)]
    exact ⟨hueq, by change 2 - u z = _; linarith⟩
  let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let gSeq : ℕ → α → β → ℝ := fun n x y ↦ Real.log ((u (x, y) + eps n) / (v (x, y) + eps n))
  have hg_meas : ∀ n, Measurable (Function.uncurry (gSeq n)) := fun n ↦ ((hu_meas.add
    measurable_const).div ((measurable_const.sub hu_meas).add measurable_const)).log
  have hg_bd : ∀ n, ∃ C, ∀ x y, |gSeq n x y| ≤ C := fun n ↦ ⟨Real.log ((2 + eps n) / eps n),
    fun x y ↦ by
      have he_pos : 0 < eps n := by positivity
      refine abs_le.2 ⟨?_, Real.log_le_log (div_pos (by linarith [(hu_bd (x, y)).1]) (by linarith
        [(hv_bd (x, y)).1])) (div_le_div₀ (by positivity) (by linarith [(hu_bd (x, y)).2]) he_pos
        (by linarith [(hv_bd (x, y)).1]))⟩
      rw [← Real.log_inv, inv_div]
      exact Real.log_le_log (div_pos he_pos (by positivity)) (div_le_div₀ (by positivity) (by
        linarith [(hu_bd (x, y)).1]) (by linarith [(hv_bd (x, y)).1])
        (by linarith [(hv_bd (x, y)).2]))⟩
  have hsig_pos : ∀ n z, Real.sigmoid (gSeq n z.1 z.2) = (u z + eps n) / (2 + 2 * eps n) := fun n
    z ↦ by
      have ha : 0 < u z + eps n := by linarith [(hu_bd z).1, (by positivity : 0 < eps n)]
      have hb : 0 < v z + eps n := by linarith [(hv_bd z).1, (by positivity : 0 < eps n)]
      have huv2 : u z + v z = 2 := by simp only [v]; ring
      rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos ha hb), inv_div,
        one_add_div ha.ne', inv_div, show u z + eps n + (v z + eps n) = 2 + 2 * eps n by linarith]
  have hsig_neg : ∀ n z, Real.sigmoid (-gSeq n z.1 z.2) = (v z + eps n) / (2 + 2 * eps n) := fun n
    z ↦ by
      have huv2 : u z + v z = 2 := by simp only [v]; ring
      rw [Real.sigmoid_neg, hsig_pos, one_sub_div (by positivity : (2 : ℝ) + 2 * eps n ≠ 0),
        show 2 + 2 * eps n - (u z + eps n) = v z + eps n by linarith]
  let F : ℕ → α × β → ℝ := fun n z ↦ u z * Real.log (Real.sigmoid (gSeq n z.1 z.2)) + v z *
    Real.log (Real.sigmoid (-gSeq n z.1 z.2))
  let Flim : α × β → ℝ := fun z ↦ u z * Real.log (u z) + v z * Real.log (v z) - 2 * Real.log 2
  let bound : α × β → ℝ := fun z ↦ (|u z * Real.log (u z)| + |v z * Real.log (v z)|) + 4 *
    Real.log 4
  have hterm_bd : ∀ (x : ℝ), 0 ≤ x → x ≤ 2 → ∀ e, 0 < e → e ≤ 1 → |x * Real.log ((x + e) / (2 + 2
    * e))| ≤ |x * Real.log x| + 2 * Real.log 4 := fun x hx0 hx2 e he0 he1 ↦ by
      rcases hx0.eq_or_lt with rfl | hx_pos
      · simp only [zero_mul, abs_zero]; positivity
      have hlog_neg : Real.log ((x + e) / (2 + 2 * e)) ≤ 0 := Real.log_nonpos (div_pos (by
        positivity) (by positivity)).le ((div_le_one (by positivity)).2 (by linarith))
      have hdiv : x / 4 ≤ (x + e) / (2 + 2 * e) := (div_le_div_of_nonneg_right (by linarith)
        (by norm_num)).trans (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith))
      have hlog_lo : Real.log x - Real.log 4 ≤ Real.log ((x + e) / (2 + 2 * e)) := by
        have := Real.log_le_log (div_pos hx_pos (by norm_num)) hdiv
        rwa [Real.log_div hx_pos.ne' (by norm_num)] at this
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx0 hlog_neg), neg_mul_eq_mul_neg]
      calc x * -Real.log ((x + e) / (2 + 2 * e))
          ≤ x * (-Real.log x + Real.log 4) := mul_le_mul_of_nonneg_left (by linarith) hx0
        _ = -(x * Real.log x) + x * Real.log 4 := by ring
        _ ≤ |x * Real.log x| + 2 * Real.log 4 :=
            add_le_add (neg_le_abs _)
              (mul_le_mul_of_nonneg_right hx2 (Real.log_nonneg (by norm_num)))
  have hF_bd : ∀ n, ∀ᵐ z ∂m, ‖F n z‖ ≤ bound z := fun n ↦ ae_of_all _ fun z ↦ by
    have he1 : eps n ≤ 1 := div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      (by positivity)
    rw [Real.norm_eq_abs]; dsimp only [F, bound]; rw [hsig_pos, hsig_neg]
    linarith [hterm_bd (u z) (hu_bd z).1 (hu_bd z).2 (eps n) (by positivity) he1, hterm_bd (v z)
      (hv_bd z).1 (hv_bd z).2 (eps n) (by positivity) he1, abs_add_le (u z * Real.log ((u z + eps
      n) / (2 + 2 * eps n))) (v z * Real.log ((v z + eps n) / (2 + 2 * eps n)))]
  have heps_tend : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hF_tend : ∀ z, Tendsto (fun n ↦ F n z) atTop (𝓝 (Flim z)) := fun z ↦ by
    have hterm_tend : ∀ x : ℝ, 0 ≤ x → Tendsto (fun n ↦ x * Real.log ((x + eps n) / (2 + 2 * eps
      n))) atTop (𝓝 (x * Real.log x - x * Real.log 2)) := fun x hx0 ↦ by
      rcases hx0.eq_or_lt with rfl | hx_pos
      · simp only [zero_mul, sub_zero]; exact tendsto_const_nhds
      · have hratio : Tendsto (fun n ↦ (x + eps n) / (2 + 2 * eps n)) atTop (𝓝 (x / 2)) := by
          have h1 : Tendsto (fun n ↦ (x + eps n) / (2 + 2 * eps n)) atTop (𝓝 ((x + 0) / (2 + 2 *
            0))) := (tendsto_const_nhds.add heps_tend).div (tendsto_const_nhds.add
            (heps_tend.const_mul 2)) (by norm_num)
          simpa only [add_zero, mul_zero] using h1
        have hlog := ((Real.continuousAt_log (div_pos hx_pos two_pos).ne').tendsto.comp
          hratio).const_mul x
        rwa [Real.log_div hx_pos.ne' two_ne_zero, mul_sub] at hlog
    rw [show Flim z = (u z * Real.log (u z) - u z * Real.log 2) + (v z * Real.log (v z) - v z *
        Real.log 2) from by dsimp only [Flim, v]; ring,
      show (fun n ↦ F n z) = fun n ↦ u z * Real.log ((u z + eps n) / (2 + 2 * eps n)) + v z *
        Real.log ((v z + eps n) / (2 + 2 * eps n)) from
        funext fun n ↦ by simp only [F, hsig_pos, hsig_neg]]
    exact (hterm_tend (u z) (hu_bd z).1).add (hterm_tend (v z) (hv_bd z).1)
  have hint_tend : Tendsto (fun n ↦ ∫ z : α × β, F n z ∂m) atTop (𝓝 (∫ z : α × β, Flim z ∂m)) :=
    tendsto_integral_of_dominated_convergence bound (fun n ↦ ((hu_meas.mul
    ((continuous_sigmoid.measurable.comp (hg_meas n)).log)).add ((measurable_const.sub
    hu_meas).mul ((continuous_sigmoid.measurable.comp (hg_meas
    n).neg).log))).aestronglyMeasurable) (((hu_log.abs.congr (huv_eq.mono fun z h ↦ by
      dsimp only; rw [h.1])).add (hv_log.abs.congr (huv_eq.mono fun z h ↦ by
        dsimp only; rw [h.2]))).add (integrable_const _)) hF_bd (ae_of_all _ hF_tend)
  have hF_jsd : ∀ n, ∫ z : α × β, F n z ∂m = jsdDiscObj ρ (gSeq n) := fun n ↦ by
    obtain ⟨hI₁, hI₂⟩ := hbdd_int (gSeq n) (hg_meas n) (hg_bd n)
    have hcongr : ∫ z : α × β, F n z ∂m = ∫ z : α × β,
        (ρ.rnDeriv m z).toReal * Real.log (Real.sigmoid (gSeq n z.1 z.2)) +
        (ν.rnDeriv m z).toReal * Real.log (Real.sigmoid (-gSeq n z.1 z.2)) ∂m := by
      refine integral_congr_ae (huv_eq.mono fun z ⟨huz, hvz⟩ ↦ ?_)
      dsimp only [F]
      rw [huz, hvz]
    rw [hcongr, integral_add ((integrable_toReal_rnDeriv_mul_iff hρm).2 hI₁)
      ((integrable_toReal_rnDeriv_mul_iff hνm).2 hI₂), integral_toReal_rnDeriv_mul hρm,
      integral_toReal_rnDeriv_mul hνm, jsdDiscObj_def]
  simp_rw [hF_jsd] at hint_tend
  have hFlim_eq : ∫ z : α × β, Flim z ∂m = 2 * (jensenShannonDiv ρ ν).toReal - 2 * Real.log 2 := by
    have hcongr : ∫ z : α × β, Flim z ∂m = ∫ z : α × β,
        (ρ.rnDeriv m z).toReal * Real.log (ρ.rnDeriv m z).toReal +
        (ν.rnDeriv m z).toReal * Real.log (ν.rnDeriv m z).toReal - 2 * Real.log 2 ∂m := by
      refine integral_congr_ae (huv_eq.mono fun z ⟨huz, hvz⟩ ↦ ?_)
      dsimp only [Flim]
      rw [huz, hvz]
    rw [hcongr]
    exact hrhs.symm
  rw [hFlim_eq] at hint_tend
  exact le_of_tendsto hint_tend (Filter.Eventually.of_forall fun n ↦ le_ciSup (f := fun g : {g : α
    → β → ℝ // Measurable (Function.uncurry g) ∧ ∃ C, ∀ x y, |g x y| ≤ C} ↦ jsdDiscObj ρ g.1)
      ⟨_, by rintro y ⟨g, rfl⟩; exact hle_rhs g⟩ ⟨gSeq n, hg_meas n, hg_bd n⟩)
end JSD

end Papers.arxiv_2107_01131
