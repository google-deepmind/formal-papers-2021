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

public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2106_03783.ConditionalKLAndGraphicalModels
public import Papers.arxiv_2106_03783.LossAndRegularizationRemarks
public import Papers.arxiv_2106_03783.PointwiseJSD

import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Cross-Entropy Evaluation Metric, IRM Gap, and Joint Non-Vacuity (`arXiv:2106.03783v2`)

This module formalizes the Section 4.1 conditional cross-entropy decomposition of KL predictive
errors, the Appendix F.3 relationship between the sufficiency criterion and Invariant Risk
Minimization (IRM) conditional-mean invariance (including a concrete counterexample to the
converse), and joint non-vacuity witnesses for Propositions 1–5 and Appendices B.5 and D of
Federici, Tomioka, and Forré, *"An Information-theoretic Approach to Distribution Shifts"*
(`arXiv:2106.03783v2`), using standard Lean axioms.

## Main declarations

* `condCrossEntropyReal`, `condCrossEntropyReal_def`,
  `toReal_condKlDivRV_eq_condCrossEntropyReal_sub_condEntropyRVReal`,
  `toReal_trainError_eq_condCrossEntropyReal_sub_condEntropyRVReal`,
  `toReal_testError_eq_condCrossEntropyReal_sub_condEntropyRVReal`: Section 4.1 cross-entropy
  decomposition
  $\mathrm{KL}(p_{Y|X} \Vert q_{Y|X}) = \mathrm{CE}(p_{Y|X} \Vert q_{Y|X}) - H(Y \mid X)$.
* `CondMeanInvariant`, `CondMeanInvariant_def`, `Fin3MeanInvariant`, `Fin3MeanInvariant_def`,
  `condMeanInvariant_of_suffReg_eq_zero`, `fin3MeanInvariant_of_suffReg_eq_zero`,
  `exists_irmOptimal_not_suff`: Appendix F.3 sufficiency implies conditional-mean invariance,
  with concrete counterexample to the converse.
* `non_vacuity_framework_props`, `non_vacuity_criteria`, `non_vacuity_sufficient_statistic`:
  joint non-vacuity witnesses for Propositions 1–5 and Appendices B.5 and D.

## Source correspondence

* Section 4.1 (`sections/neurips/experiments.tex:59-67`): `condCrossEntropyReal`,
  `toReal_*_eq_condCrossEntropyReal_sub_condEntropyRVReal`.
* Appendix F.3 (`sections/neurips/appendix.tex:654`): `CondMeanInvariant`, `Fin3MeanInvariant`,
  `*_of_suffReg_eq_zero`, `exists_irmOptimal_not_suff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_03783

/-! ### Section 4.1: Cross-entropy evaluation metric -/

section EvaluationMetric

/-- **Section 4.1 conditional cross-entropy**:
$\mathrm{CE}(p_{Y|X} \Vert q_{Y|X}) = -\sum_{x, y} p(x, y) \log q(y \mid x)$ on finite spaces. -/
def condCrossEntropyReal {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    (X : Ω → α) (Y : Ω → β) (μ : Measure Ω) (q : Kernel α β) : ℝ :=
  - ∑ x : α, ∑ y : β, (μ.map fun ω ↦ (X ω, Y ω)).real {(x, y)} * Real.log ((q x).real {y})

/-- Definitional unfolding of `condCrossEntropyReal`. -/
theorem condCrossEntropyReal_def {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    (X : Ω → α) (Y : Ω → β) (μ : Measure Ω) (q : Kernel α β) :
    condCrossEntropyReal X Y μ q =
      - ∑ x : α, ∑ y : β, (μ.map fun ω ↦ (X ω, Y ω)).real {(x, y)} * Real.log ((q x).real {y}) :=
  by rfl

/-- **Section 4.1 cross-entropy decomposition**: on finite spaces under full support of `q` on the
joint support of `(X, Y)`, the conditional KL divergence decomposes as conditional cross-entropy
minus conditional Shannon entropy:
$\mathrm{KL}(p_{Y|X} \Vert q_{Y|X}) = \mathrm{CE}(p_{Y|X} \Vert q_{Y|X}) - H(Y \mid X)$. -/
theorem toReal_condKlDivRV_eq_condCrossEntropyReal_sub_condEntropyRVReal
    {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (q : Kernel α β) [IsMarkovKernel q]
    (hq : ∀ x y, μ.map (fun ω ↦ (X ω, Y ω)) {(x, y)} ≠ 0 → q x {y} ≠ 0) :
    (condKlDivRV X Y μ q).toReal = condCrossEntropyReal X Y μ q - condEntropyRVReal Y X μ := by
  let μXY : Measure (α × β) := μ.map fun ω ↦ (X ω, Y ω)
  let R : Measure (α × β) := (μ.map X) ⊗ₘ q
  have hμXY_prob : IsProbabilityMeasure μXY :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance
  have hX_prob : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have hR_prob : IsProbabilityMeasure R := inferInstance
  have hR_ne (x : α) (y : β) (hxy : μXY {(x, y)} ≠ 0) : R {(x, y)} ≠ 0 := by
    have hXne : (μ.map X) {x} ≠ 0 := by
      intro h0; apply hxy
      rw [Measure.map_apply_of_aemeasurable (hX.prodMk hY) (measurableSet_singleton (x, y))]
      rw [Measure.map_apply_of_aemeasurable hX (measurableSet_singleton x)] at h0
      exact measure_mono_null (fun ω hω ↦ by simp_all) h0
    rw [show R {(x, y)} = (μ.map X) {x} * q x {y} from compProd_singleton (μ.map X) q x y]
    exact mul_ne_zero hXne (hq x y hxy)
  have hac : μXY ≪ R := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun p hp ↦ by_contra fun hp0 ↦ ?_
    exact (hR_ne p.1 p.2 hp0) (measure_mono_null
      (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hp)) hs)
  rw [condKlDivRV_eq_klDiv_compProd hX hY,
    toReal_klDiv_of_measure_eq hac (by simp [measure_univ]),
    integral_fintype Integrable.of_finite, Fintype.sum_prod_type, condCrossEntropyReal_def,
    condEntropyRVReal_def, condEntropyReal_def]
  have hsnd : (μ.map fun ω ↦ (Y ω, X ω)).snd = μ.map X := Measure.snd_map_prodMk₀ hY hX
  have hmap_yx (x : α) (y : β) : (μ.map fun ω ↦ (Y ω, X ω)).real {(y, x)} = μXY.real {(x, y)} := by
    have hswap : (μ.map fun ω ↦ (Y ω, X ω)) = μXY.map Prod.swap := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hX.prodMk hY)]; rfl
    rw [hswap, Measure.real, Measure.map_apply measurable_swap (measurableSet_singleton (y, x)),
      show Prod.swap ⁻¹' ({(y, x)} : Set (β × α)) = {(x, y)} by ext ⟨a, b⟩; simp [and_comm],
      ← Measure.real]
  rw [hsnd]
  simp_rw [← Finset.sum_neg_distrib]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hmap_yx x y, smul_eq_mul]
  by_cases h0 : μXY {(x, y)} = 0
  · have h0' : (μ.map fun ω ↦ (X ω, Y ω)) {(x, y)} = 0 := h0
    simp [Measure.real, h0, h0']
  · have hRxy := hR_ne x y h0
    have hXne : (μ.map X) {x} ≠ 0 := by
      intro h0'; apply h0
      rw [Measure.map_apply_of_aemeasurable (hX.prodMk hY) (measurableSet_singleton _)]
      rw [Measure.map_apply_of_aemeasurable hX (measurableSet_singleton _)] at h0'
      exact measure_mono_null (fun ω hω ↦ by simp_all) h0'
    have h_pos : 0 < μXY.real {(x, y)} := ENNReal.toReal_pos h0 (measure_ne_top _ _)
    have hX_pos : 0 < (μ.map X).real {x} := ENNReal.toReal_pos hXne (measure_ne_top _ _)
    have hq_pos : 0 < (q x).real {y} := ENNReal.toReal_pos (hq x y h0) (measure_ne_top _ _)
    have hR_real : R.real {(x, y)} = (μ.map X).real {x} * (q x).real {y} := by
      rw [Measure.real, compProd_singleton (μ.map X) q x y, ENNReal.toReal_mul]; rfl
    rw [Measure.llr_eq_log_real_div_real_singleton μXY R (x, y) hRxy (measure_ne_top R _), hR_real,
      Real.log_div h_pos.ne' (mul_pos hX_pos hq_pos).ne', Real.log_mul hX_pos.ne' hq_pos.ne',
      Real.log_div hX_pos.ne' h_pos.ne']
    ring

/-- **Section 4.1 training cross-entropy decomposition**:
`trainError` equals training conditional cross-entropy minus training conditional entropy. -/
theorem toReal_trainError_eq_condCrossEntropyReal_sub_condEntropyRVReal
    {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (q : Kernel α β) [IsMarkovKernel q] (hT : P (T ⁻¹' {true}) ≠ 0)
    (hq : ∀ x y, (trainMeasure T P).map (fun ω ↦ (X ω, Y ω)) {(x, y)} ≠ 0 → q x {y} ≠ 0) :
    (trainError X Y T P q).toReal =
      condCrossEntropyReal X Y (trainMeasure T P) q -
        condEntropyRVReal Y X (trainMeasure T P) := by
  have : IsProbabilityMeasure (trainMeasure T P) := isProbabilityMeasure_trainMeasure hT
  rw [trainError_def]
  exact toReal_condKlDivRV_eq_condCrossEntropyReal_sub_condEntropyRVReal
    (hX.mono_ac (trainMeasure_ac T P)) (hY.mono_ac (trainMeasure_ac T P)) q hq

/-- **Section 4.1 test cross-entropy decomposition**:
`testError` equals test conditional cross-entropy minus test conditional entropy. -/
theorem toReal_testError_eq_condCrossEntropyReal_sub_condEntropyRVReal
    {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (q : Kernel α β) [IsMarkovKernel q] (hT : P (T ⁻¹' {false}) ≠ 0)
    (hq : ∀ x y, (testMeasure T P).map (fun ω ↦ (X ω, Y ω)) {(x, y)} ≠ 0 → q x {y} ≠ 0) :
    (testError X Y T P q).toReal =
      condCrossEntropyReal X Y (testMeasure T P) q -
        condEntropyRVReal Y X (testMeasure T P) := by
  have : IsProbabilityMeasure (testMeasure T P) := isProbabilityMeasure_testMeasure hT
  rw [testError_def]
  exact toReal_condKlDivRV_eq_condCrossEntropyReal_sub_condEntropyRVReal
    (hX.mono_ac (testMeasure_ac T P)) (hY.mono_ac (testMeasure_ac T P)) q hq

end EvaluationMetric

/-! ### Appendix F.3: IRM optimality and sufficiency gap -/

section AppendixF3

/-- **Appendix F.3 conditional-mean invariance (IRM-optimality)**: with respect to `φ : β → ℝ` on
the training distribution `trainMeasure T P`, the conditional expectation
$\mathbb{E}_{t=1}[\varphi(Y) \mid Z, E]$ equals $\mathbb{E}_{t=1}[\varphi(Y) \mid Z]$ a.e. -/
def CondMeanInvariant {Ω α β ε ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace ε] [MeasurableSpace ζ]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (E : Ω → ε) (T : Ω → Bool)
    (P : Measure Ω) (qZX : Kernel α ζ) [IsMarkovKernel qZX] (φ : β → ℝ) : Prop :=
  let Pe := encMeasure (trainMeasure T P) X hX qZX
  ∀ᵐ q ∂(Pe.map fun p ↦ (p.2, E p.1)),
    ∫ y, φ y ∂(condDistrib (Y ∘ Prod.fst) (fun p ↦ (p.2, E p.1)) Pe q) =
      ∫ y, φ y ∂(condDistrib (Y ∘ Prod.fst) Prod.snd Pe q.1)

/-- Definitional unfolding of `CondMeanInvariant`. -/
theorem CondMeanInvariant_def {Ω α β ε ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace ε] [MeasurableSpace ζ]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (E : Ω → ε) (T : Ω → Bool)
    (P : Measure Ω) (qZX : Kernel α ζ) [IsMarkovKernel qZX] (φ : β → ℝ) :
    CondMeanInvariant X hX Y E T P qZX φ ↔
      let Pe := encMeasure (trainMeasure T P) X hX qZX
      ∀ᵐ q ∂(Pe.map fun p ↦ (p.2, E p.1)),
        ∫ y, φ y ∂(condDistrib (Y ∘ Prod.fst) (fun p ↦ (p.2, E p.1)) Pe q) =
          ∫ y, φ y ∂(condDistrib (Y ∘ Prod.fst) Prod.snd Pe q.1) := by
  rfl

/-- **Appendix F.3 finite conditional-mean invariance**: for `Y : Ω → Fin 3`, the conditional
expectations $\mathbb{E}_{t=1}[Y \mid Z = z, E = e]$ agree across all supported environments `e`
at each latent code `z`. -/
def Fin3MeanInvariant {Ω α ε ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace ε] [MeasurableSpace ζ]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → Fin 3) (E : Ω → ε) (T : Ω → Bool)
    (P : Measure Ω) (qZX : Kernel α ζ) [IsMarkovKernel qZX] : Prop :=
  let Pe := encMeasure (trainMeasure T P) X hX qZX
  ∀ (z : ζ) (e₀ e₁ : ε),
    Pe.map (fun p ↦ (p.2, E p.1)) {(z, e₀)} ≠ 0 →
    Pe.map (fun p ↦ (p.2, E p.1)) {(z, e₁)} ≠ 0 →
      ∫ y : Fin 3, (y : ℝ) ∂(condDistrib (Y ∘ Prod.fst) (fun p ↦ (p.2, E p.1)) Pe (z, e₀)) =
        ∫ y : Fin 3, (y : ℝ) ∂(condDistrib (Y ∘ Prod.fst) (fun p ↦ (p.2, E p.1)) Pe (z, e₁))

/-- Definitional unfolding of `Fin3MeanInvariant`. -/
theorem Fin3MeanInvariant_def {Ω α ε ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace ε] [MeasurableSpace ζ]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → Fin 3) (E : Ω → ε) (T : Ω → Bool)
    (P : Measure Ω) (qZX : Kernel α ζ) [IsMarkovKernel qZX] :
    Fin3MeanInvariant X hX Y E T P qZX ↔
      let Pe := encMeasure (trainMeasure T P) X hX qZX
      ∀ (z : ζ) (e₀ e₁ : ε),
        Pe.map (fun p ↦ (p.2, E p.1)) {(z, e₀)} ≠ 0 →
        Pe.map (fun p ↦ (p.2, E p.1)) {(z, e₁)} ≠ 0 →
          ∫ y : Fin 3, (y : ℝ) ∂(condDistrib (Y ∘ Prod.fst) (fun p ↦ (p.2, E p.1)) Pe (z, e₀)) =
            ∫ y : Fin 3, (y : ℝ) ∂(condDistrib (Y ∘ Prod.fst) (fun p ↦ (p.2, E p.1)) Pe (z, e₁)) :=
  by rfl

/-- **Appendix F.3 forward implication**: training sufficiency
($\mathcal{R}_{\mathrm{suff}}(q_{Z|X}) = 0$) implies `CondMeanInvariant` for every `φ : β → ℝ`.
-/
theorem condMeanInvariant_of_suffReg_eq_zero {Ω α β ε ζ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace ε] [StandardBorelSpace ε] [Nonempty ε] [MeasurableSpace ζ]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (E : Ω → ε) (T : Ω → Bool)
    (P : Measure Ω) [IsFiniteMeasure P] (hY : AEMeasurable Y P) (hE : AEMeasurable E P)
    (qZX : Kernel α ζ) [IsMarkovKernel qZX] (φ : β → ℝ)
    (hsuff : suffReg X hX Y E T P qZX = 0) :
    CondMeanInvariant X hX Y E T P qZX φ := by
  rw [CondMeanInvariant_def]; dsimp only
  by_cases hT0 : P (T ⁻¹' {true}) = 0
  · simp [encMeasure_train_eq_zero hX qZX hT0]
  · have : IsProbabilityMeasure (trainMeasure T P) := isProbabilityMeasure_trainMeasure hT0
    let Pe := encMeasure (trainMeasure T P) X hX qZX
    have hqmp := quasiMeasurePreserving_fst_encMeasure (trainMeasure T P) X hX qZX
    have hY_Pe : AEMeasurable (Y ∘ Prod.fst) Pe :=
      (hY.mono_ac (trainMeasure_ac T P)).comp_quasiMeasurePreserving hqmp
    have hE_Pe : AEMeasurable (E ∘ Prod.fst) Pe :=
      (hE.mono_ac (trainMeasure_ac T P)).comp_quasiMeasurePreserving hqmp
    have hZ_Pe : AEMeasurable (Prod.snd : Ω × ζ → ζ) Pe := measurable_snd.aemeasurable
    have hZE_Pe : AEMeasurable (fun p : Ω × ζ ↦ (p.2, E p.1)) Pe := hZ_Pe.prodMk hE_Pe
    rw [suffReg_def] at hsuff
    have hmap := (condMutualInfoRV_eq_zero_iff_map_eq hY_Pe hE_Pe hZ_Pe).mp hsuff
    let κY := condDistrib (Y ∘ Prod.fst) Prod.snd Pe
    let κE := condDistrib (E ∘ Prod.fst) Prod.snd Pe
    let ψ : ζ × (β × ε) ≃ᵐ (ζ × ε) × β :=
      { toEquiv :=
          { toFun := fun r ↦ ((r.1, r.2.2), r.2.1)
            invFun := fun q ↦ (q.1.1, (q.2, q.1.2))
            left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
        measurable_toFun := (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
        measurable_invFun := measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd) }
    have hcomp : Pe.map (fun p ↦ ((p.2, E p.1), (Y ∘ Prod.fst) p)) =
        (Pe.map fun p ↦ (p.2, E p.1)) ⊗ₘ (κY.comap Prod.fst measurable_fst) := by
      have hL : Pe.map (fun p ↦ ((p.2, E p.1), (Y ∘ Prod.fst) p)) =
          (Pe.map fun p ↦ (p.2, ((Y ∘ Prod.fst) p, (E ∘ Prod.fst) p))).map ψ := by
        rw [AEMeasurable.map_map_of_aemeasurable ψ.measurable.aemeasurable
          (hZ_Pe.prodMk (hY_Pe.prodMk hE_Pe))]; rfl
      rw [hL, hmap]
      ext s hs
      rw [Measure.map_apply ψ.measurable hs, Measure.compProd_apply (ψ.measurable hs),
        Measure.compProd_apply hs, show Pe.map (fun p ↦ (p.2, E p.1)) = (Pe.map Prod.snd) ⊗ₘ κE
          from (compProd_map_condDistrib hZ_Pe hE_Pe).symm,
        Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left hs)]
      refine lintegral_congr fun z ↦ ?_
      rw [Kernel.prod_apply, Measure.prod_apply_symm (measurable_prodMk_left (ψ.measurable hs))]
      refine lintegral_congr fun e ↦ ?_
      rw [Kernel.comap_apply]; rfl
    filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hZE_Pe hY_Pe hcomp] with q hq
    rw [hq, Kernel.comap_apply]

/-- **Appendix F.3 forward implication (finite `Fin 3` specialization)**: training sufficiency
implies `Fin3MeanInvariant`. -/
theorem fin3MeanInvariant_of_suffReg_eq_zero {Ω α ε ζ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace ε]
    [StandardBorelSpace ε] [Nonempty ε] [MeasurableSpace ζ]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → Fin 3) (E : Ω → ε) (T : Ω → Bool)
    (P : Measure Ω) [IsFiniteMeasure P] (hY : AEMeasurable Y P) (hE : AEMeasurable E P)
    (qZX : Kernel α ζ) [IsMarkovKernel qZX]
    (hsuff : suffReg X hX Y E T P qZX = 0) :
    Fin3MeanInvariant X hX Y E T P qZX := by
  have hae := condMeanInvariant_of_suffReg_eq_zero X hX Y E T P hY hE qZX
    (fun y : Fin 3 ↦ (y : ℝ)) hsuff
  rw [CondMeanInvariant_def] at hae; dsimp only at hae
  rw [Fin3MeanInvariant_def]; dsimp only
  intro z e₀ e₁ he₀ he₁
  have hpt (e : ε) (he : ((encMeasure (trainMeasure T P) X hX qZX).map
      (fun p ↦ (p.2, E p.1))) {(z, e)} ≠ 0) :
      ∫ y : Fin 3, (y : ℝ) ∂(condDistrib (Y ∘ Prod.fst) (fun p ↦ (p.2, E p.1))
        (encMeasure (trainMeasure T P) X hX qZX) (z, e)) =
      ∫ y : Fin 3, (y : ℝ) ∂(condDistrib (Y ∘ Prod.fst) Prod.snd
        (encMeasure (trainMeasure T P) X hX qZX) z) := by
    by_contra hne
    exact he (measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hae))
  exact (hpt e₀ he₀).trans (hpt e₁ he₁).symm

private def irmWitnessW (ω : (Bool × Fin 3) × Bool) : ℝ :=
  match ω.1 with
  | (false, 1) => 1 / 4
  | (true, 0) => 1 / 8
  | (true, 2) => 1 / 8
  | _ => 0

private def irmWitnessPMF : PMF ((Bool × Fin 3) × Bool) :=
  mkFintypePMF irmWitnessW
    (fun ⟨⟨e, y⟩, _⟩ ↦ by cases e <;> fin_cases y <;> norm_num [irmWitnessW])
    (by simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, irmWitnessW]
        norm_num)

private lemma integral_fin3_condDistrib {Ω Vspace : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Vspace] [MeasurableSingletonClass Vspace]
    {μ : Measure Ω} [IsFiniteMeasure μ] {U : Ω → Fin 3} {V : Ω → Vspace}
    (hU : AEMeasurable U μ) (hV : AEMeasurable V μ) {v : Vspace} (hv : μ.map V {v} ≠ 0) :
    ∫ y : Fin 3, (y : ℝ) ∂(condDistrib U V μ v) =
      ((μ.map (fun ω ↦ (V ω, U ω))).real {(v, 1)} +
        2 * (μ.map (fun ω ↦ (V ω, U ω))).real {(v, 2)}) / (μ.map V).real {v} := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, Nat.one_mod, Nat.cast_one,
    smul_eq_mul, mul_one, Nat.mod_eq_of_lt (by decide : 2 < 3), Nat.cast_ofNat]
  have hv_pos : (μ.map V).real {v} ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hv, measure_ne_top _ _⟩
  have h1 := congrArg ENNReal.toReal (compProd_condDistrib_singleton hV hU v 1)
  have h2 := congrArg ENNReal.toReal (compProd_condDistrib_singleton hV hU v 2)
  rw [ENNReal.toReal_mul] at h1 h2
  change (μ.map (fun ω ↦ (V ω, U ω))).real {(v, 1)} =
      (μ.map V).real {v} * (condDistrib U V μ v).real {1} at h1
  change (μ.map (fun ω ↦ (V ω, U ω))).real {(v, 2)} =
      (μ.map V).real {v} * (condDistrib U V μ v).real {2} at h2
  field_simp [hv_pos]; linarith

/-- **Appendix F.3 converse counterexample**: IRM-optimality (`CondMeanInvariant` and
`Fin3MeanInvariant`) does not imply sufficiency: there exists a distribution with
$0 < \alpha(T; P)$ and an encoder `qZX` satisfying both `CondMeanInvariant` and
`Fin3MeanInvariant` while $0 < \mathcal{R}_{\mathrm{suff}}(q_{Z|X})$. -/
theorem exists_irmOptimal_not_suff :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Bool × Fin 3) (hX : Measurable X) (Y : Ω → Fin 3) (E T : Ω → Bool)
      (qZX : Kernel (Bool × Fin 3) Bool) (_ : IsMarkovKernel qZX),
      Measurable Y ∧ Measurable E ∧ Measurable T ∧
      0 < selectionMinWeight T P ∧
      CondMeanInvariant X hX Y E T P qZX (fun y ↦ (y : ℝ)) ∧
      Fin3MeanInvariant X hX Y E T P qZX ∧
      0 < suffReg X hX Y E T P qZX := by
  let X : (Bool × Fin 3) × Bool → Bool × Fin 3 := Prod.fst
  let E : (Bool × Fin 3) × Bool → Bool := fun ω ↦ ω.1.1
  let Y : (Bool × Fin 3) × Bool → Fin 3 := fun ω ↦ ω.1.2
  let T : (Bool × Fin 3) × Bool → Bool := Prod.snd
  let qZX : Kernel (Bool × Fin 3) Bool := Kernel.deterministic (fun _ ↦ false) measurable_const
  have hm (b : Bool) : irmWitnessPMF.toMeasure (T ⁻¹' {b}) = (2⁻¹ : ℝ≥0∞) := by
    have hreal : irmWitnessPMF.toMeasure.real (T ⁻¹' {b}) = ((2⁻¹ : ℝ≥0) : ℝ) := by
      rw [pmf_real_pre₁]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, irmWitnessPMF,
        mkFintypePMF_real, T, irmWitnessW]
      cases b <;> norm_num
    simpa [ENNReal.coe_inv] using measure_eq_of_real_eq hreal
  have hsel : 0 < selectionMinWeight T irmWitnessPMF.toMeasure := by
    rw [selectionMinWeight_def, hm false, hm true, min_self]; norm_num
  have : IsProbabilityMeasure (trainMeasure T irmWitnessPMF.toMeasure) :=
    isProbabilityMeasure_trainMeasure (by rw [hm true]; norm_num)
  let Pe := encMeasure (trainMeasure T irmWitnessPMF.toMeasure) X measurable_fst qZX
  have hsuff_pos : 0 < suffReg X measurable_fst Y E T irmWitnessPMF.toMeasure qZX := by
    have hmap_yze :
        (encMeasure (trainMeasure T irmWitnessPMF.toMeasure) X measurable_fst qZX).map
          (fun p ↦ (Prod.snd p, ((Y ∘ Prod.fst) p, (E ∘ Prod.fst) p))) =
        (trainMeasure T irmWitnessPMF.toMeasure).map (fun ω ↦ (false, (Y ω, E ω))) :=
      map_encMeasure_deterministic (trainMeasure T irmWitnessPMF.toMeasure) X measurable_fst
        (fun _ ↦ false) measurable_const (fun ω z ↦ (z, (Y ω, E ω))) Measurable.of_discrete
    rw [suffReg_def, condMutualInfoRV_eq_of_map_eq hmap_yze]
    refine condMutualInfoRV_pos_of_fintype_witness Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable aemeasurable_const 1 false false ?_
    simp only [show (fun _ : (Bool × Fin 3) × Bool ↦ false) ⁻¹' {false} = Set.univ by
        ext ω; simp,
      Set.inter_univ, probReal_univ]
    simp only [trainMeasure_def, cond_pmf_real_pre₂, cond_pmf_real_pre₁,
      Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three,
      irmWitnessPMF, mkFintypePMF_real, Y, E, T, irmWitnessW]
    norm_num
  have hZE_zero (e : Bool) : Pe.map (fun p ↦ (p.2, E p.1)) {(true, e)} = 0 := by
    rw [show Pe = encMeasure (trainMeasure T irmWitnessPMF.toMeasure) X measurable_fst qZX
        from rfl,
      map_encMeasure_deterministic _ X measurable_fst (fun _ ↦ false) measurable_const
        (fun ω z ↦ (z, E ω)) Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      show (fun ω ↦ (false, E ω)) ⁻¹' {(true, e)} = ∅ by ext ω; simp, measure_empty]
  have hZE_pos (e : Bool) : Pe.map (fun p ↦ (p.2, E p.1)) {(false, e)} ≠ 0 := by
    intro h0
    have hr : (Pe.map (fun p ↦ (p.2, E p.1))).real {(false, e)} = 0 := by
      rw [Measure.real, h0, ENNReal.toReal_zero]
    rw [show Pe = encMeasure (trainMeasure T irmWitnessPMF.toMeasure) X measurable_fst qZX
        from rfl,
      map_encMeasure_det_singleton_real _ X measurable_fst (fun _ ↦ false) measurable_const
        (fun ω z ↦ (z, E ω)) Measurable.of_discrete (false, e),
      trainMeasure_def, cond_pmf_real_pre] at hr
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, irmWitnessPMF,
      mkFintypePMF_real, T, E, irmWitnessW] at hr
    cases e <;> norm_num at hr
  have hZ_pos : Pe.map Prod.snd {false} ≠ 0 := by
    rw [show Pe = encMeasure (trainMeasure T irmWitnessPMF.toMeasure) X measurable_fst qZX
        from rfl,
      map_encMeasure_deterministic _ X measurable_fst (fun _ ↦ false) measurable_const
        (fun _ z ↦ z) measurable_snd,
      Measure.map_const, measure_univ, one_smul, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  have hY_Pe : AEMeasurable (Y ∘ Prod.fst) Pe := Measurable.of_discrete.aemeasurable
  have hZE_Pe : AEMeasurable (fun p : ((Bool × Fin 3) × Bool) × Bool ↦ (p.2, E p.1)) Pe :=
    (measurable_snd.prodMk ((Measurable.of_discrete (f := E)).comp measurable_fst)).aemeasurable
  have hmean_ZE (e : Bool) :
      ∫ y : Fin 3, (y : ℝ) ∂(condDistrib (Y ∘ Prod.fst) (fun p ↦ (p.2, E p.1)) Pe (false, e)) =
        1 := by
    rw [integral_fin3_condDistrib hY_Pe hZE_Pe (hZE_pos e)]
    change ((Pe.map (fun p ↦ ((p.2, E p.1), Y p.1))).real {((false, e), 1)} +
        2 * (Pe.map (fun p ↦ ((p.2, E p.1), Y p.1))).real {((false, e), 2)}) /
      (Pe.map (fun p ↦ (p.2, E p.1))).real {(false, e)} = 1
    rw [map_encMeasure_det_singleton_real _ X measurable_fst (fun _ ↦ false) measurable_const
        (fun ω z ↦ ((z, E ω), Y ω)) Measurable.of_discrete ((false, e), 1),
      map_encMeasure_det_singleton_real _ X measurable_fst (fun _ ↦ false) measurable_const
        (fun ω z ↦ ((z, E ω), Y ω)) Measurable.of_discrete ((false, e), 2),
      map_encMeasure_det_singleton_real _ X measurable_fst (fun _ ↦ false) measurable_const
        (fun ω z ↦ (z, E ω)) Measurable.of_discrete (false, e),
      trainMeasure_def, cond_pmf_real_pre, cond_pmf_real_pre, cond_pmf_real_pre]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, irmWitnessPMF,
      mkFintypePMF_real, T, E, Y, irmWitnessW]
    cases e <;> norm_num
  have hmean_Z : ∫ y : Fin 3, (y : ℝ) ∂(condDistrib (Y ∘ Prod.fst) Prod.snd Pe false) = 1 := by
    rw [integral_fin3_condDistrib hY_Pe measurable_snd.aemeasurable hZ_pos]
    change ((Pe.map (fun p ↦ (p.2, Y p.1))).real {(false, 1)} +
        2 * (Pe.map (fun p ↦ (p.2, Y p.1))).real {(false, 2)}) /
      (Pe.map (fun p ↦ p.2)).real {false} = 1
    rw [map_encMeasure_det_singleton_real _ X measurable_fst (fun _ ↦ false) measurable_const
        (fun ω z ↦ (z, Y ω)) Measurable.of_discrete (false, 1),
      map_encMeasure_det_singleton_real _ X measurable_fst (fun _ ↦ false) measurable_const
        (fun ω z ↦ (z, Y ω)) Measurable.of_discrete (false, 2),
      map_encMeasure_det_singleton_real _ X measurable_fst (fun _ ↦ false) measurable_const
        (fun _ z ↦ z) measurable_snd false,
      trainMeasure_def, cond_pmf_real_pre, cond_pmf_real_pre, cond_pmf_real_pre]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, irmWitnessPMF,
      mkFintypePMF_real, T, Y, irmWitnessW]
    norm_num
  have hcmi_inv : CondMeanInvariant X measurable_fst Y E T irmWitnessPMF.toMeasure qZX
      (fun y ↦ (y : ℝ)) := by
    rw [CondMeanInvariant_def]; dsimp only
    rw [ae_iff_fintype_singleton]
    rintro ⟨z, e⟩ hze
    cases z
    · exact (hmean_ZE e).trans hmean_Z.symm
    · exact absurd (hZE_zero e) hze
  have hfin3_inv : Fin3MeanInvariant X measurable_fst Y E T irmWitnessPMF.toMeasure qZX := by
    rw [Fin3MeanInvariant_def]; dsimp only
    intro z e₀ e₁ he₀ _
    cases z
    · exact (hmean_ZE e₀).trans (hmean_ZE e₁).symm
    · exact absurd (hZE_zero e₀) he₀
  exact ⟨(Bool × Fin 3) × Bool, inferInstance, irmWitnessPMF.toMeasure, inferInstance, X,
    measurable_fst, Y, E, T, qZX, inferInstance, Measurable.of_discrete, Measurable.of_discrete,
    measurable_snd, hsel, hcmi_inv, hfin3_inv, hsuff_pos⟩

end AppendixF3

/-! ### Joint non-vacuity witnesses -/

section NonVacuity

private def nonVac1W (ω : Bool × Bool) : ℝ :=
  match ω with
  | (false, false) => 1 / 2
  | (false, true) => 1 / 8
  | (true, false) => 1 / 4
  | (true, true) => 1 / 8

private def nonVac1PMF : PMF (Bool × Bool) :=
  mkFintypePMF nonVac1W (fun ⟨y, t⟩ ↦ by cases y <;> cases t <;> norm_num [nonVac1W])
    (by simp only [Fintype.sum_prod_type, Fintype.sum_bool, nonVac1W]; norm_num)

private lemma cond_nonVac1_pos (b : Bool) (z : Bool) :
    0 < ((ProbabilityTheory.cond nonVac1PMF.toMeasure (Prod.snd ⁻¹' {b})).map
      (fun ω : Bool × Bool ↦ (ω.1 == ω.2))) {z} := by
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton z)]
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  have hr : (ProbabilityTheory.cond nonVac1PMF.toMeasure (Prod.snd ⁻¹' {b})).real
      {ω : Bool × Bool | (ω.1 == ω.2) = z} = 0 := by
    rw [Measure.real, show {ω : Bool × Bool | (ω.1 == ω.2) = z} =
        (fun ω : Bool × Bool ↦ (ω.1 == ω.2)) ⁻¹' {z} from rfl, h0, ENNReal.toReal_zero]
  rw [cond_pmf_real_pre] at hr
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, nonVac1PMF, mkFintypePMF_real,
    nonVac1W] at hr
  cases b <;> cases z <;> norm_num at hr

/-- **Joint non-vacuity witness for Propositions 1–3 and Appendix B.5**: constructs a single
non-degenerate probability space and deterministic encoder satisfying all hypotheses of
`prop_ood_error`, `trainError_inducedModel_*`, `testError_inducedModel_*`, `prop_uebound_pointwise`,
and `condMutualInfoRV_eq_iInf_encLatentKlDiv` with $0 < \alpha < 1/2$, $I(Y; T \mid X) > 0$,
and `trainError = 0 < testError`. -/
theorem non_vacuity_framework_props :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y T : Ω → Bool) (hX : Measurable X) (qZX qYZ : Kernel Bool Bool)
      (_ : IsMarkovKernel qZX) (_ : IsMarkovKernel qYZ),
      Measurable Y ∧ Measurable T ∧
      0 < selectionMinWeight T P ∧ selectionMinWeight T P < 2⁻¹ ∧
      0 < condMutualInfoRV Y T X P ∧
      trainError X Y T P (inducedModel qZX qYZ) = 0 ∧
      0 < testError X Y T P (inducedModel qZX qYZ) ∧
      (selectionMaxWeight T P)⁻¹ * condMutualInfoRV Y T X P ≤
        trainError X Y T P (inducedModel qZX qYZ) +
          testError X Y T P (inducedModel qZX qYZ) ∧
      trainError X Y T P (inducedModel qZX qYZ) =
        condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
            (encMeasure (trainMeasure T P) X hX qZX) +
          condKlDiv ((encMeasure (trainMeasure T P) X hX qZX).map Prod.snd)
            (condDistrib (Y ∘ Prod.fst) Prod.snd (encMeasure (trainMeasure T P) X hX qZX)) qYZ ∧
      (∀ z : Bool,
        jensenShannonDiv (condDistrib Y X (testMeasure T P) z) (qYZ z) ≤
          (((2 * pointwiseSelectionMinWeight X T P z)⁻¹ * sampleCondMutualInfo Y T X P z) ^
              (2⁻¹ : ℝ) +
            ((2⁻¹ : ℝ≥0∞) * klDiv (condDistrib Y X (trainMeasure T P) z) (qYZ z)) ^
              (2⁻¹ : ℝ)) ^ 2) ∧
      condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX) =
        ⨅ (q' : Kernel Bool Bool) (_ : IsMarkovKernel q'),
          encLatentKlDiv X hX Y P qZX q' := by
  let X : Bool × Bool → Bool := fun ω ↦ (ω.1 == ω.2)
  let qZX : Kernel Bool Bool := Kernel.deterministic id measurable_id
  let qYZ : Kernel Bool Bool := condDistrib (Prod.fst ∘ Prod.fst) Prod.snd
    (encMeasure (trainMeasure Prod.snd nonVac1PMF.toMeasure) X Measurable.of_discrete qZX)
  have hf : nonVac1PMF.toMeasure.real ((Prod.snd : Bool × Bool → Bool) ⁻¹' {false}) =
      ((3 / 4 : ℝ≥0) : ℝ) := by
    rw [pmf_real_pre₁]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, nonVac1PMF, mkFintypePMF_real, nonVac1W]
    norm_num
  have ht : nonVac1PMF.toMeasure.real ((Prod.snd : Bool × Bool → Bool) ⁻¹' {true}) =
      ((1 / 4 : ℝ≥0) : ℝ) := by
    rw [pmf_real_pre₁]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, nonVac1PMF, mkFintypePMF_real, nonVac1W]
    norm_num
  have hsel := selectionMinWeight_pos_lt_half (a := (3 / 4 : ℝ≥0)) (b := (1 / 4 : ℝ≥0))
    (by norm_num) (by norm_num) (by norm_num) hf ht
  have hcmi_pos : 0 < condMutualInfoRV Prod.fst Prod.snd X nonVac1PMF.toMeasure := by
    refine condMutualInfoRV_pos_of_fintype_witness measurable_fst.aemeasurable
      measurable_snd.aemeasurable Measurable.of_discrete.aemeasurable false false false ?_
    simp only [pmf_real_pre₁, pmf_real_pre₂, pmf_real_pre₃, Fintype.sum_prod_type,
      Fintype.sum_bool, nonVac1PMF, mkFintypePMF_real, X, nonVac1W]
    norm_num
  have htr_eq := trainError_inducedModel_deterministic_eq_decomposition X Measurable.of_discrete
    Prod.fst Prod.snd nonVac1PMF.toMeasure measurable_fst.aemeasurable id measurable_id qYZ
  have htr0 : trainError X Prod.fst Prod.snd nonVac1PMF.toMeasure (inducedModel qZX qYZ) = 0 := by
    rw [htr_eq, lossless_encoder_condMutualInfoRV_eq_zero X Measurable.of_discrete Prod.fst
      (trainMeasure Prod.snd nonVac1PMF.toMeasure)
      (measurable_fst.aemeasurable.mono_ac (trainMeasure_ac _ _)) id measurable_id
      Function.injective_id, condKlDiv_self, add_zero]
  have hte_pos := testError_pos_of_condMutualInfoRV_pos_of_trainError_eq_zero
    Measurable.of_discrete.aemeasurable measurable_fst.aemeasurable measurable_snd
    (inducedModel qZX qYZ) hcmi_pos htr0
  have hueb (z : Bool) := prop_uebound_pointwise (P := nonVac1PMF.toMeasure)
    (Z := X) (Y := Prod.fst) (T := Prod.snd)
    Measurable.of_discrete measurable_fst measurable_snd qYZ
    (by rw [trainMeasure_def]; exact cond_nonVac1_pos true z)
    (by rw [testMeasure_def]; exact cond_nonVac1_pos false z)
  exact ⟨Bool × Bool, inferInstance, nonVac1PMF.toMeasure, inferInstance, X, Prod.fst, Prod.snd,
    Measurable.of_discrete, qZX, qYZ, inferInstance, inferInstance, measurable_fst, measurable_snd,
    hsel.1, hsel.2, hcmi_pos, htr0, hte_pos,
    prop_ood_error Measurable.of_discrete.aemeasurable measurable_fst.aemeasurable measurable_snd
      (inducedModel qZX qYZ),
    htr_eq, hueb, condMutualInfoRV_eq_iInf_encLatentKlDiv X Measurable.of_discrete Prod.fst
      nonVac1PMF.toMeasure measurable_fst.aemeasurable qZX⟩

private def fin4UniformPMF : PMF (Fin 4) :=
  mkFintypePMF (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) (fun _ ↦ by norm_num) (by simp)

private def nonVacCritPMF : PMF ((Bool × Bool) × Fin 4) :=
  prodPMF indepWitnessBasePMF fin4UniformPMF

private lemma nonVacCritPMF_real (ω : (Bool × Bool) × Fin 4) :
    (nonVacCritPMF ω).toReal = indepWitnessBaseW ω.1 * (1 / 4 : ℝ) := by
  rw [nonVacCritPMF, prodPMF_real_apply, indepWitnessBasePMF_def, fin4UniformPMF,
    mkFintypePMF_real]

private lemma nonVacCrit_miEY_pos :
    0 < mutualInfoRV (fun ω : (Bool × Bool) × Fin 4 ↦ ω.1.1) (fun ω ↦ ω.1.2)
      nonVacCritPMF.toMeasure := by
  refine mutualInfoRV_pos_of_fintype_witness Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable (measurableSet_singleton false)
    (measurableSet_singleton false) ?_
  simp only [pmf_real_pre₁, pmf_real_pre₂, Fintype.sum_prod_type, Fintype.sum_bool,
    Fin.sum_univ_four, nonVacCritPMF_real, indepWitnessBaseW_def]
  norm_num

/-- **Joint non-vacuity witness for Propositions 4 and 5**: constructs a non-degenerate
probability space `(Ω, P)` with `N ⟂ᵢ[P] (X, (Y, E))`, `Y ⟂ᵢ[P] T`, `0 < α(T; P) < 1/2`,
`0 < I(E; Y)`, and a non-constant encoder `qZX` instantiating both `prop_suff_encMeasure` and
`prop_sep_encMeasure_of_indepFun`. -/
theorem non_vacuity_criteria :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Bool × Bool) (hX : Measurable X) (Y E T : Ω → Bool) (N : Ω → Fin 4)
      (f : Bool × Fin 4 → Bool) (qZX : Kernel (Bool × Bool) Bool) (_ : IsMarkovKernel qZX),
      Measurable Y ∧ Measurable E ∧ Measurable N ∧ Measurable f ∧
      T = (fun ω ↦ f (E ω, N ω)) ∧
      (N ⟂ᵢ[P] fun ω ↦ (X ω, (Y ω, E ω))) ∧
      (Y ⟂ᵢ[P] T) ∧
      0 < selectionMinWeight T P ∧ selectionMinWeight T P < 2⁻¹ ∧
      0 < mutualInfoRV E Y P ∧
      qZX (false, false) ≠ qZX (true, false) ∧
      condMutualInfoRV (Y ∘ Prod.fst) (T ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX) ≤
        condMutualInfoRV (Y ∘ Prod.fst) (E ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX) ∧
      condMutualInfoRV (Y ∘ Prod.fst) (T ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX) ≤
        condMutualInfoRV (E ∘ Prod.fst) Prod.snd (Y ∘ Prod.fst) (encMeasure P X hX qZX) := by
  let E : (Bool × Bool) × Fin 4 → Bool := fun ω ↦ ω.1.1
  let Y : (Bool × Bool) × Fin 4 → Bool := fun ω ↦ ω.1.2
  let N : (Bool × Bool) × Fin 4 → Fin 4 := Prod.snd
  let f : Bool × Fin 4 → Bool := fun p ↦ if p.1 then decide (p.2 = 0) else decide (p.2 = 1)
  let T : (Bool × Bool) × Fin 4 → Bool := fun ω ↦ f (E ω, N ω)
  let qZX : Kernel (Bool × Bool) Bool := Kernel.deterministic Prod.fst measurable_fst
  have hindN : N ⟂ᵢ[nonVacCritPMF.toMeasure] fun ω ↦ (Prod.fst ω, (Y ω, E ω)) :=
    indepFun_snd_comp_fst indepWitnessBasePMF fin4UniformPMF (fun q ↦ (q, (q.2, q.1)))
      Measurable.of_discrete
  have hYT : Y ⟂ᵢ[nonVacCritPMF.toMeasure] T := by
    refine indepFun_of_real_eq Measurable.of_discrete Measurable.of_discrete fun y t ↦ ?_
    simp only [pmf_real_pre₁, pmf_real_pre₂, Fintype.sum_prod_type, Fintype.sum_bool,
      Fin.sum_univ_four, nonVacCritPMF_real, T, f, E, Y, N, indepWitnessBaseW_def]
    cases y <;> cases t <;> norm_num
  have hsel := selectionMinWeight_pos_lt_half (T := T) (P := nonVacCritPMF.toMeasure)
    (a := (3 / 4 : ℝ≥0)) (b := (1 / 4 : ℝ≥0))
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [pmf_real_pre₁]
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four, nonVacCritPMF_real,
          T, f, E, N, indepWitnessBaseW_def]; norm_num)
    (by rw [pmf_real_pre₁]
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four, nonVacCritPMF_real,
          T, f, E, N, indepWitnessBaseW_def]; norm_num)
  have hq_nonconst : qZX (false, false) ≠ qZX (true, false) := fun heq ↦ by
    have h0 := congrArg (fun m : Measure Bool ↦ m {false}) heq
    simp [qZX, Kernel.deterministic_apply] at h0
  have hsuff := prop_suff_encMeasure measurable_fst Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable measurable_snd.aemeasurable qZX
    (Measurable.of_discrete : Measurable f) rfl hindN
  let fSep : Bool × Bool × Fin 4 → Bool := fun q ↦ f (q.1, q.2.2)
  have hsep := prop_sep_encMeasure_of_indepFun measurable_fst Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable measurable_snd.aemeasurable qZX
    (Measurable.of_discrete : Measurable fSep) rfl hindN hYT
  exact ⟨(Bool × Bool) × Fin 4, inferInstance, nonVacCritPMF.toMeasure, inferInstance, Prod.fst,
    measurable_fst, Y, E, T, N, f, qZX, inferInstance, Measurable.of_discrete,
    Measurable.of_discrete, measurable_snd, Measurable.of_discrete, rfl, hindN, hYT, hsel.1,
    hsel.2, nonVacCrit_miEY_pos, hq_nonconst, hsuff, hsep⟩

/-- **Joint non-vacuity witness for Appendix D sufficient-statistic invariance**: constructs a
non-degenerate space `(Ω, P)` with `0 < I(X; Y)`, non-injective `g : Bool × Bool → Bool`,
distinct non-constant `(Y, E, T)`, `I(X; (Y, E) | g ∘ X) = 0`, and non-constant `qZhat`,
instantiating the Appendix D invariance theorems and regularizer `*_comap` identities. -/
theorem non_vacuity_sufficient_statistic :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Bool × Bool) (hX : Measurable X) (Y E T : Ω → Bool)
      (g : Bool × Bool → Bool) (hg : Measurable g) (qZhat : Kernel Bool Bool)
      (_ : IsMarkovKernel qZhat),
      Measurable Y ∧ Measurable E ∧ Measurable T ∧
      ¬ Function.Injective g ∧
      qZhat false ≠ qZhat true ∧
      0 < mutualInfoRV X Y P ∧
      condMutualInfoRV X (fun ω ↦ (Y ω, E ω)) (g ∘ X) P = 0 ∧
      condMutualInfoRV Y E X P = condMutualInfoRV Y E (g ∘ X) P ∧
      mutualInfoRV X Y P = mutualInfoRV (g ∘ X) Y P ∧
      ibReg X hX T P (qZhat.comap g hg) = ibReg (g ∘ X) (hg.comp hX) T P qZhat ∧
      indepReg X hX E T P (qZhat.comap g hg) = indepReg (g ∘ X) (hg.comp hX) E T P qZhat ∧
      suffReg X hX Y E T P (qZhat.comap g hg) = suffReg (g ∘ X) (hg.comp hX) Y E T P qZhat ∧
      sepReg X hX Y E T P (qZhat.comap g hg) = sepReg (g ∘ X) (hg.comp hX) Y E T P qZhat := by
  let X : (Bool × Bool) × Fin 4 → Bool × Bool := fun ω ↦ (ω.1.1, decide (ω.2 = 0))
  let Y : (Bool × Bool) × Fin 4 → Bool := fun ω ↦ ω.1.2
  let E : (Bool × Bool) × Fin 4 → Bool := fun ω ↦ ω.1.1
  let T : (Bool × Bool) × Fin 4 → Bool := fun ω ↦ if E ω then decide (ω.2 = 0) else decide (ω.2 = 1)
  let g : Bool × Bool → Bool := Prod.fst
  let qZhat : Kernel Bool Bool := Kernel.deterministic id measurable_id
  have hg_not_inj : ¬ Function.Injective g := fun hinj ↦ by
    have : (false, false) = (false, true) := hinj rfl; cases this
  have hq_nonconst : qZhat false ≠ qZhat true := fun heq ↦ by
    have h0 := congrArg (fun m : Measure Bool ↦ m {false}) heq
    simp [qZhat, Kernel.deterministic_apply] at h0
  have hsuff_stat :
      condMutualInfoRV X (fun ω ↦ (Y ω, E ω)) (g ∘ X) nonVacCritPMF.toMeasure = 0 := by
    have hgX : g ∘ X = E := rfl
    rw [hgX, condMutualInfoRV_comm Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    exact condMutualInfoRV_eq_zero_of_indepFun_of_comp Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable measurable_snd.aemeasurable
      (g := fun p : Bool × Fin 4 ↦ (p.1, decide (p.2 = 0))) Measurable.of_discrete
      (indepFun_snd_comp_fst indepWitnessBasePMF fin4UniformPMF
        (fun q : Bool × Bool ↦ ((q.2, q.1), q.1)) Measurable.of_discrete)
  have hmi_eq : mutualInfoRV X Y nonVacCritPMF.toMeasure =
      mutualInfoRV (g ∘ X) Y nonVacCritPMF.toMeasure :=
    mutualInfoRV_eq_of_sufficient_stat_target Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable measurable_fst rfl
      hsuff_stat
  have hmiXY_pos : 0 < mutualInfoRV X Y nonVacCritPMF.toMeasure := by
    rw [hmi_eq]; exact nonVacCrit_miEY_pos
  exact ⟨(Bool × Bool) × Fin 4, inferInstance, nonVacCritPMF.toMeasure, inferInstance, X,
    Measurable.of_discrete, Y, E, T, g, measurable_fst, qZhat, inferInstance,
    Measurable.of_discrete, Measurable.of_discrete, Measurable.of_discrete, hg_not_inj, hq_nonconst,
    hmiXY_pos, hsuff_stat,
    condMutualInfoRV_target_env_eq_of_sufficient_stat Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable measurable_fst rfl
      hsuff_stat,
    hmi_eq,
    ibReg_comap X Measurable.of_discrete measurable_fst T nonVacCritPMF.toMeasure qZhat,
    indepReg_comap X Measurable.of_discrete measurable_fst E T nonVacCritPMF.toMeasure qZhat,
    suffReg_comap X Measurable.of_discrete measurable_fst Y E T nonVacCritPMF.toMeasure qZhat,
    sepReg_comap X Measurable.of_discrete measurable_fst Y E T nonVacCritPMF.toMeasure qZhat⟩

end NonVacuity

end Papers.arxiv_2106_03783
