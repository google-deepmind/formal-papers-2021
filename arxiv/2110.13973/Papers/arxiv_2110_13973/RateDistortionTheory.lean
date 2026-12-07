module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilip Arumugam, Benjamin Van Roy, "The
   Value of Information When Deciding What to Learn", arXiv:2110.13973 (v1),
   https://arxiv.org/abs/2110.13973. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13973.Defs
public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Probability.Independence.Conditional

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Kernel.Composition.ParallelComp
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Measure-Theoretic Rate-Distortion Theory and Finite-Alphabet Bridges

Formalization of the measure-theoretic information-theoretic background identities, general
structural properties of the measure-theoretic rate-distortion function $\mathcal{R}(D)$ and
Lagrangian dual intercept $\mathcal{F}(\beta)$, conditional-independence mutual-information
monotonicity for histories given the environment, and finite-alphabet bridges to single-letter
discrete rate-distortion theory for `arXiv:2110.13973v1` (*The Value of Information When Deciding
What to Learn*, Dilip Arumugam and Benjamin Van Roy), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_13973.fact_rn_chain`, `Papers.arxiv_2110_13973.fact_rn_chain_prob`,
  `Papers.arxiv_2110_13973.fact_gibbs`, `Papers.arxiv_2110_13973.fact_mi_inf`.
- `Papers.arxiv_2110_13973.mem_rdJointSet_iff_prod_univ`,
  `Papers.arxiv_2110_13973.mutualInfoRV_le_of_condIndepFun`,
  `Papers.arxiv_2110_13973.mutualInfoRV_le_of_condMutualInfoRVReal_eq_zero`,
  `Papers.arxiv_2110_13973.mem_rdConstrainedSet_iff_expectedDistortionENNReal_le`.
- `Papers.arxiv_2110_13973.measureRateDistortion_nonneg`,
  `Papers.arxiv_2110_13973.measureRateDistortionReal_nonneg`,
  `Papers.arxiv_2110_13973.rdConstrainedSet_mono`,
  `Papers.arxiv_2110_13973.measureRateDistortion_anti`,
  `Papers.arxiv_2110_13973.measureRateDistortionReal_anti`,
  `Papers.arxiv_2110_13973.measureRateDistortion_mix_le`,
  `Papers.arxiv_2110_13973.convexOn_measureRateDistortionReal`,
  `Papers.arxiv_2110_13973.mutualInfo_eq_klDiv_of_mem_rdJointSet`,
  `Papers.arxiv_2110_13973.rdDualObjective_eq_iInf_klDiv`,
  `Papers.arxiv_2110_13973.rdDualObjective_mono`,
  `Papers.arxiv_2110_13973.concaveOn_rdDualObjectiveReal_sub`.
- `Papers.arxiv_2110_13973.measureRateDistortion_toMeasure_eq_ofReal_rateDistortion`,
  `Papers.arxiv_2110_13973.measureRateDistortionReal_toMeasure_eq_rateDistortion`,
  `Papers.arxiv_2110_13973.rdDualObjectiveReal_toMeasure_eq_rdDualInf`.

## Source correspondence

In `neurips_arxiv.tex` (`arXiv:2110.13973v1`):
- Appendix B (`Fact 1`, `Fact 2`, `Fact 3`, lines 425–449): `fact_rn_chain`,
  `fact_rn_chain_prob`, `fact_gibbs`, `fact_mi_inf`.
- Section 2.3 (`Eq. (1)`, `Eq. (2)`, lines 170–190):
  `mem_rdJointSet_iff_prod_univ`, `mutualInfoRV_le_of_condIndepFun`,
  `mutualInfoRV_le_of_condMutualInfoRVReal_eq_zero`,
  `mem_rdConstrainedSet_iff_expectedDistortionENNReal_le`, `measureRateDistortion_nonneg`,
  `measureRateDistortionReal_nonneg`, `rdConstrainedSet_mono`, `measureRateDistortion_anti`,
  `measureRateDistortionReal_anti`, `measureRateDistortion_mix_le`,
  `convexOn_measureRateDistortionReal`, `mutualInfo_eq_klDiv_of_mem_rdJointSet`,
  `rdDualObjective_eq_iInf_klDiv`, `rdDualObjective_mono`, `concaveOn_rdDualObjectiveReal_sub`,
  `measureRateDistortion_toMeasure_eq_ofReal_rateDistortion`,
  `measureRateDistortionReal_toMeasure_eq_rateDistortion`,
  `rdDualObjectiveReal_toMeasure_eq_rdDualInf`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2110_13973

/-! ### Measure-Theoretic Radon–Nikodym, Gibbs, and Variational Mutual-Information Facts -/

section BackgroundFacts

/-- Chain rule for Radon–Nikodym derivatives on $\sigma$-finite measures: if $\nu \ll \mu$ and
$\mu \ll \rho$, then $\nu \ll \rho$, the Radon–Nikodym derivative satisfies
$\frac{d\nu}{d\rho} = \frac{d\nu}{d\mu} \frac{d\mu}{d\rho}$ $\rho$-almost everywhere in `ℝ≥0∞`,
and the real-valued projections satisfy the same product identity $\rho$-almost everywhere. -/
theorem fact_rn_chain {Ω : Type*} [MeasurableSpace Ω] (μ ν ρ : Measure Ω)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] (hνμ : ν ≪ μ) (hμρ : μ ≪ ρ) :
    ν ≪ ρ ∧ (ν.rnDeriv ρ =ᵐ[ρ] ν.rnDeriv μ * μ.rnDeriv ρ) ∧
      ((fun ω ↦ (ν.rnDeriv ρ ω).toReal) =ᵐ[ρ]
        fun ω ↦ (ν.rnDeriv μ ω).toReal * (μ.rnDeriv ρ ω).toReal) := by
  refine ⟨hνμ.trans hμρ, (Measure.rnDeriv_mul_rnDeriv hνμ).symm, ?_⟩
  filter_upwards [(Measure.rnDeriv_mul_rnDeriv (κ := ρ) hνμ).symm] with ω hω
  rw [hω, Pi.mul_apply, ENNReal.toReal_mul]

/-- Probability-measure specialization of the Radon–Nikodym chain rule for probability measures
$\mu, \nu, \rho$ on $(\Omega, \mathcal{F})$. -/
theorem fact_rn_chain_prob {Ω : Type*} [MeasurableSpace Ω] (μ ν ρ : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hνμ : ν ≪ μ) (hμρ : μ ≪ ρ) :
    ν ≪ ρ ∧ (ν.rnDeriv ρ =ᵐ[ρ] ν.rnDeriv μ * μ.rnDeriv ρ) ∧
      ((fun ω ↦ (ν.rnDeriv ρ ω).toReal) =ᵐ[ρ]
        fun ω ↦ (ν.rnDeriv μ ω).toReal * (μ.rnDeriv ρ ω).toReal) :=
  fact_rn_chain μ ν ρ hνμ hμρ

/-- Gibbs' inequality for Kullback–Leibler divergence: for any two probability measures $P, Q$ on
$(\Omega, \mathcal{F})$, $D_{\mathrm{KL}}(P \parallel Q) \ge 0$ in both `ℝ≥0∞` and `ℝ`,
$D_{\mathrm{KL}}(P \parallel Q) = 0 \iff P = Q$, and whenever $P \ll Q$ with integrable
log-likelihood ratio, $0 \le \int \log(\frac{dP}{dQ}) \, dP = D_{\mathrm{KL}}(P \parallel Q)$. -/
theorem fact_gibbs {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    0 ≤ InformationTheory.klDiv P Q ∧
      0 ≤ (InformationTheory.klDiv P Q).toReal ∧
      (InformationTheory.klDiv P Q = 0 ↔ P = Q) ∧
      (P ≪ Q → Integrable (llr P Q) P →
        0 ≤ ∫ ω, llr P Q ω ∂P ∧ (InformationTheory.klDiv P Q).toReal = ∫ ω, llr P Q ω ∂P) := by
  refine ⟨zero_le, ENNReal.toReal_nonneg, InformationTheory.klDiv_eq_zero_iff, fun hPQ _ ↦ ?_⟩
  have h1 := InformationTheory.toReal_klDiv_of_measure_eq hPQ (by rw [measure_univ, measure_univ])
  exact ⟨h1 ▸ ENNReal.toReal_nonneg, h1⟩

/-- Variational characterization of mutual information as an infimum over product probability
measures: for any joint probability measure $P_{XY}$ on $\alpha \times \beta$, the mutual
information $\mathbb{I}(P_{XY})$ is the minimum of $D_{\mathrm{KL}}(P_{XY} \parallel M_X \times
M_Y)$ over all pairs of probability measures $(M_X, M_Y)$, attained at the marginals
$(P_{XY}.\mathrm{fst}, P_{XY}.\mathrm{snd})$. -/
theorem fact_mi_inf {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P_XY : Measure (α × β)) [IsProbabilityMeasure P_XY] :
    InformationTheory.mutualInfo P_XY =
        (⨅ (M_X : Measure α) (_ : IsProbabilityMeasure M_X)
          (M_Y : Measure β) (_ : IsProbabilityMeasure M_Y),
          InformationTheory.klDiv P_XY (M_X.prod M_Y)) ∧
      IsLeast
        {v : ℝ≥0∞ | ∃ (M_X : Measure α) (M_Y : Measure β),
          IsProbabilityMeasure M_X ∧ IsProbabilityMeasure M_Y ∧
            v = InformationTheory.klDiv P_XY (M_X.prod M_Y)}
        (InformationTheory.mutualInfo P_XY) := by
  have hle : ∀ (M_X : Measure α) (M_Y : Measure β),
      IsProbabilityMeasure M_X → IsProbabilityMeasure M_Y →
        InformationTheory.mutualInfo P_XY ≤ InformationTheory.klDiv P_XY (M_X.prod M_Y) := by
    intro M_X M_Y _ _; rw [InformationTheory.klDiv_prod_eq_mutualInfo_add]
    exact le_self_add.trans le_self_add
  refine ⟨le_antisymm (le_iInf₂ fun M_X hX ↦ le_iInf₂ fun M_Y hY ↦ hle M_X M_Y hX hY) ?_, ?_⟩
  · refine iInf₂_le_of_le P_XY.fst inferInstance (iInf₂_le_of_le P_XY.snd inferInstance ?_)
    rw [InformationTheory.mutualInfo_def]
  · refine ⟨⟨P_XY.fst, P_XY.snd, inferInstance, inferInstance, InformationTheory.mutualInfo_def _⟩,
      fun _ ⟨M_X, M_Y, hX, hY, hrfl⟩ ↦ hrfl ▸ hle M_X M_Y hX hY⟩

end BackgroundFacts

/-! ### Structural Properties of Measure-Theoretic Rate-Distortion and Dual Objectives -/

section BasicProperties

variable {Θ Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]

/-- Cylinder-rectangle characterization of `rdJointSet`: a joint measure $\rho$ on
$\Theta \times \Xi$ belongs to `rdJointSet P_E` if and only if $\rho$ is a probability measure and
$\rho(A \times \Xi) = P_E(A)$ for every measurable set $A \subseteq \Theta$. -/
theorem mem_rdJointSet_iff_prod_univ {P_E : Measure Θ} {ρ : Measure (Θ × Ξ)} :
    ρ ∈ rdJointSet P_E ↔
      IsProbabilityMeasure ρ ∧
        ∀ A : Set Θ, MeasurableSet A → ρ (A ×ˢ Set.univ) = P_E A := by
  rw [mem_rdJointSet_iff, Measure.ext_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun A hA ↦ ?_
  rw [Measure.fst_apply hA, ← Set.prod_univ]

/-- Conditional-independence data-processing bound on standard Borel spaces: if a learning target
$\chi$ and history $H$ are conditionally independent given the environment $E$ ($\chi \perp_P H
\mid E$), then no history offers more mutual information about $\chi$ than $E$:
$I_P(\chi; H) \le I_P(\chi; E)$. -/
theorem mutualInfoRV_le_of_condIndepFun {Ω Η : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Η] [StandardBorelSpace Ξ] [Nonempty Ξ] [StandardBorelSpace Η] [Nonempty Η]
    {P : Measure Ω} [IsProbabilityMeasure P] {χ : Ω → Ξ} {H : Ω → Η} {E : Ω → Θ}
    (hχ : Measurable χ) (hH : Measurable H) (hE : Measurable E) (hind : χ ⟂ᵢ[E, hE; P] H) :
    InformationTheory.mutualInfoRV χ H P ≤ InformationTheory.mutualInfoRV χ E P := by
  let κ : Kernel (Θ × Ξ) (Η × Ξ) := condDistrib H E P ∥ₖ Kernel.id
  have hjoint : κ ∘ₘ P.map (fun ω ↦ (E ω, χ ω)) = P.map (fun ω ↦ (H ω, χ ω)) := by
    have h3 := (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hH hχ hE).mp
      hind.symm
    have hsnd : (P.map fun ω ↦ (E ω, H ω, χ ω)).map Prod.snd = P.map fun ω ↦ (H ω, χ ω) := by
      rw [Measure.map_map measurable_snd (hE.prodMk (hH.prodMk hχ))]; rfl
    rw [← compProd_map_condDistrib hE.aemeasurable hχ.aemeasurable, Measure.compProd_eq_comp_prod,
      Measure.comp_assoc, Kernel.parallelComp_comp_prod, Kernel.comp_id, Kernel.id_comp, ← hsnd,
      h3, ← Measure.deterministic_comp_eq_map measurable_snd, Measure.comp_assoc,
      Kernel.deterministic_comp_eq_map, ← Kernel.snd_eq, Kernel.snd_prod]
  have hprod : κ ∘ₘ ((P.map fun ω ↦ (E ω, χ ω)).fst.prod (P.map fun ω ↦ (E ω, χ ω)).snd) =
      (P.map fun ω ↦ (H ω, χ ω)).fst.prod (P.map fun ω ↦ (H ω, χ ω)).snd := by
    rw [Measure.fst_map_prodMk₀ hE.aemeasurable hχ.aemeasurable,
      Measure.snd_map_prodMk₀ hE.aemeasurable hχ.aemeasurable,
      Measure.fst_map_prodMk₀ hH.aemeasurable hχ.aemeasurable,
      Measure.snd_map_prodMk₀ hH.aemeasurable hχ.aemeasurable,
      Measure.parallelComp_comp_prod, condDistrib_comp_map hE.aemeasurable hH.aemeasurable,
      Measure.id_comp]
  have _ : IsProbabilityMeasure (P.map fun ω ↦ (E ω, χ ω)) :=
    ⟨by rw [Measure.map_apply (hE.prodMk hχ) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  rw [InformationTheory.mutualInfoRV_comm hχ.aemeasurable hH.aemeasurable,
    InformationTheory.mutualInfoRV_comm hχ.aemeasurable hE.aemeasurable,
    InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def,
    InformationTheory.mutualInfo_def, InformationTheory.mutualInfo_def, ← hprod, ← hjoint]
  exact InformationTheory.klDiv_comp_right_le _ _ κ

/-- Finite-alphabet conditional-mutual-information data-processing bound: on any probability space
$(\Omega, P)$, when discrete random variables $\chi, H, E$ satisfy
`InformationTheory.condMutualInfoRVReal χ H E P = 0`, we have $I_P(\chi; H) \le I_P(\chi; E)$. -/
theorem mutualInfoRV_le_of_condMutualInfoRVReal_eq_zero {Ω Η : Type*} [MeasurableSpace Ω]
    [Fintype Θ] [MeasurableSingletonClass Θ] [Fintype Ξ] [MeasurableSingletonClass Ξ]
    [Fintype Η] [MeasurableSpace Η] [MeasurableSingletonClass Η]
    {P : Measure Ω} [IsProbabilityMeasure P] {χ : Ω → Ξ} {H : Ω → Η} {E : Ω → Θ}
    (hχ : AEMeasurable χ P) (hH : AEMeasurable H P) (hE : AEMeasurable E P)
    (hmarkov : InformationTheory.condMutualInfoRVReal χ H E P = 0) :
    InformationTheory.mutualInfoRV χ H P ≤ InformationTheory.mutualInfoRV χ E P := by
  have h1 := InformationTheory.condMutualInfoRVReal_eq_cond_sub hχ hH hE
  have h2 := InformationTheory.condEntropyRVReal_le_comp_right hχ (hH.prodMk hE) measurable_fst
  change InformationTheory.condEntropyRVReal χ (fun ω ↦ (H ω, E ω)) P ≤
    InformationTheory.condEntropyRVReal χ H P at h2
  have htr : (InformationTheory.mutualInfoRV χ H P).toReal ≤
      (InformationTheory.mutualInfoRV χ E P).toReal := by
    rw [InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hχ hH,
      InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hχ hE]
    linarith
  rw [← ENNReal.ofReal_toReal (InformationTheory.mutualInfoRV_ne_top_of_fintype χ H P),
    ← ENNReal.ofReal_toReal (InformationTheory.mutualInfoRV_ne_top_of_fintype χ E P)]
  exact ENNReal.ofReal_le_ofReal htr

/-- For a measurable nonnegative distortion function $d \ge 0$ and threshold $D \ge 0$, a joint
distribution $\rho \in \Lambda$ lies in `rdConstrainedSet P_E d D` if and only if its extended
expected distortion satisfies `expectedDistortionENNReal ρ d ≤ ENNReal.ofReal D`. -/
theorem mem_rdConstrainedSet_iff_expectedDistortionENNReal_le
    {P_E : Measure Θ} {d : Θ × Ξ → ℝ} {D : ℝ} {ρ : Measure (Θ × Ξ)}
    (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) (hD : 0 ≤ D) :
    ρ ∈ rdConstrainedSet P_E d D ↔
      ρ ∈ rdJointSet P_E ∧ expectedDistortionENNReal ρ d ≤ ENNReal.ofReal D := by
  rw [mem_rdConstrainedSet_iff]
  refine ⟨fun ⟨hρ, hint, hle⟩ ↦ ⟨hρ, ?_⟩, fun ⟨hρ, hle⟩ ↦ ⟨hρ, ?_⟩⟩
  · rw [expectedDistortionENNReal_eq_ofReal hint (Filter.Eventually.of_forall hd_nn)]
    exact ENNReal.ofReal_le_ofReal hle
  · have hint : Integrable d ρ :=
      (lintegral_ofReal_ne_top_iff_integrable hd_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall hd_nn)).mp <| by
        rw [← expectedDistortionENNReal_def]; exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
    refine ⟨hint, ?_⟩
    rwa [expectedDistortionENNReal_eq_ofReal hint (Filter.Eventually.of_forall hd_nn),
      ENNReal.ofReal_le_ofReal_iff hD] at hle

/-- Nonnegativity of `measureRateDistortion` in `ℝ≥0∞`. -/
theorem measureRateDistortion_nonneg (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (D : ℝ) :
    0 ≤ measureRateDistortion P_E d D := zero_le

/-- Nonnegativity of `measureRateDistortionReal` in `ℝ`. -/
theorem measureRateDistortionReal_nonneg (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (D : ℝ) :
    0 ≤ measureRateDistortionReal P_E d D := by
  rw [measureRateDistortionReal_def]; exact ENNReal.toReal_nonneg

/-- Monotonicity of `rdConstrainedSet` in the distortion threshold `D`. -/
theorem rdConstrainedSet_mono (P_E : Measure Θ) (d : Θ × Ξ → ℝ) {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) :
    rdConstrainedSet P_E d D₁ ⊆ rdConstrainedSet P_E d D₂ :=
  fun _ hρ ↦ by rw [mem_rdConstrainedSet_iff] at hρ ⊢; exact ⟨hρ.1, hρ.2.1, hρ.2.2.trans hD⟩

/-- Antitonicity (nonincreasing monotonicity) of `measureRateDistortion` in `D`. -/
theorem measureRateDistortion_anti (P_E : Measure Θ) (d : Θ × Ξ → ℝ) {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) :
    measureRateDistortion P_E d D₂ ≤ measureRateDistortion P_E d D₁ := by
  rw [measureRateDistortion_def, measureRateDistortion_def]
  exact biInf_mono (rdConstrainedSet_mono P_E d hD)

/-- Antitonicity of `measureRateDistortionReal` on the domain where `measureRateDistortion ≠ ⊤`. -/
theorem measureRateDistortionReal_anti {P_E : Measure Θ} {d : Θ × Ξ → ℝ} {D₁ D₂ : ℝ}
    (hfin : measureRateDistortion P_E d D₁ ≠ ⊤) (hD : D₁ ≤ D₂) :
    measureRateDistortionReal P_E d D₂ ≤ measureRateDistortionReal P_E d D₁ := by
  rw [measureRateDistortionReal_def, measureRateDistortionReal_def]
  exact ENNReal.toReal_mono hfin (measureRateDistortion_anti P_E d hD)

private lemma mix_mem_rdJointSet {P_E : Measure Θ} {ρ₁ ρ₂ : Measure (Θ × Ξ)}
    (hρ₁ : ρ₁ ∈ rdJointSet P_E) (hρ₂ : ρ₂ ∈ rdJointSet P_E) {a b : ℝ≥0} (hab : a + b = 1) :
    (a • ρ₁ + b • ρ₂) ∈ rdJointSet P_E := by
  obtain ⟨_, hfst₁⟩ := mem_rdJointSet_iff.mp hρ₁
  obtain ⟨_, hfst₂⟩ := mem_rdJointSet_iff.mp hρ₂
  have _ : IsProbabilityMeasure ρ₁ := (mem_rdJointSet_iff.mp hρ₁).1
  have _ : IsProbabilityMeasure ρ₂ := (mem_rdJointSet_iff.mp hρ₂).1
  rw [mem_rdJointSet_iff]
  refine ⟨⟨by simp [← ENNReal.coe_add, hab]⟩, ?_⟩
  rw [Measure.fst, Measure.map_add _ _ measurable_fst,
    Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_fst.aemeasurable, ← Measure.fst, ← Measure.fst,
    hfst₁, hfst₂, ← add_smul, hab, one_smul]

private lemma mutualInfo_smul_add_le {ρ₁ ρ₂ : Measure (Θ × Ξ)}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] (hfst : ρ₁.fst = ρ₂.fst)
    {a b : ℝ≥0} (hab : a + b = 1) :
    InformationTheory.mutualInfo (a • ρ₁ + b • ρ₂) ≤
      a * InformationTheory.mutualInfo ρ₁ + b * InformationTheory.mutualInfo ρ₂ := by
  have hfst_mix : (a • ρ₁ + b • ρ₂).fst = ρ₁.fst := by
    rw [Measure.fst, Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable, ← Measure.fst, ← Measure.fst,
      ← hfst, ← add_smul, hab, one_smul]
  have hsnd_mix : (a • ρ₁ + b • ρ₂).snd = a • ρ₁.snd + b • ρ₂.snd := by
    rw [Measure.snd, Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable, ← Measure.snd, ← Measure.snd]
  rw [InformationTheory.mutualInfo_def, InformationTheory.mutualInfo_def,
    InformationTheory.mutualInfo_def, hfst_mix, hsnd_mix, ← hfst, Measure.prod_add,
    Measure.prod_smul_right, Measure.prod_smul_right]
  exact InformationTheory.klDiv_smul_add_smul_le_add hab

private lemma expectedDistortionMeasure_smul_add {ρ₁ ρ₂ : Measure (Θ × Ξ)}
    {d : Θ × Ξ → ℝ} (h₁ : Integrable d ρ₁) (h₂ : Integrable d ρ₂) (a b : ℝ≥0) :
    Integrable d (a • ρ₁ + b • ρ₂) ∧
      expectedDistortionMeasure (a • ρ₁ + b • ρ₂) d =
        (a : ℝ) * expectedDistortionMeasure ρ₁ d + (b : ℝ) * expectedDistortionMeasure ρ₂ d := by
  refine ⟨h₁.smul_measure_nnreal.add_measure h₂.smul_measure_nnreal, ?_⟩
  rw [expectedDistortionMeasure_def, expectedDistortionMeasure_def, expectedDistortionMeasure_def,
    integral_add_measure h₁.smul_measure_nnreal h₂.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def,
    smul_eq_mul, smul_eq_mul]

/-- Convexity of `measureRateDistortion` in `ℝ≥0∞` on arbitrary measurable spaces: for any weights
$a, b \in \mathbb{R}_{\ge 0}$ with $a + b = 1$ and distortion levels $D_1, D_2 \in \mathbb{R}$,
$\mathcal{R}(a D_1 + b D_2) \le a \mathcal{R}(D_1) + b \mathcal{R}(D_2)$. -/
theorem measureRateDistortion_mix_le (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (D₁ D₂ : ℝ)
    {a b : ℝ≥0} (hab : a + b = 1) :
    measureRateDistortion P_E d ((a : ℝ) * D₁ + (b : ℝ) * D₂) ≤
      a * measureRateDistortion P_E d D₁ + b * measureRateDistortion P_E d D₂ := by
  rcases eq_or_ne a 0 with rfl | ha; · simp [show b = 1 by simpa using hab]
  rcases eq_or_ne b 0 with rfl | hb; · simp [show a = 1 by simpa using hab]
  by_cases h₁ : measureRateDistortion P_E d D₁ = ⊤; · simp [h₁, ha]
  by_cases h₂ : measureRateDistortion P_E d D₂ = ⊤; · simp [h₂, hb]
  have hpair : ∀ ρ₁ ∈ rdConstrainedSet P_E d D₁, ∀ ρ₂ ∈ rdConstrainedSet P_E d D₂,
      measureRateDistortion P_E d ((a : ℝ) * D₁ + (b : ℝ) * D₂) ≤
        a * InformationTheory.mutualInfo ρ₁ + b * InformationTheory.mutualInfo ρ₂ := by
    intro ρ₁ hρ₁ ρ₂ hρ₂
    obtain ⟨hj₁, hint₁, hd₁⟩ := mem_rdConstrainedSet_iff.mp hρ₁
    obtain ⟨hj₂, hint₂, hd₂⟩ := mem_rdConstrainedSet_iff.mp hρ₂
    obtain ⟨_, hfst₁⟩ := mem_rdJointSet_iff.mp hj₁
    obtain ⟨_, hfst₂⟩ := mem_rdJointSet_iff.mp hj₂
    have _ : IsProbabilityMeasure ρ₁ := (mem_rdJointSet_iff.mp hj₁).1
    have _ : IsProbabilityMeasure ρ₂ := (mem_rdJointSet_iff.mp hj₂).1
    obtain ⟨hint_mix, hdist_mix⟩ := expectedDistortionMeasure_smul_add hint₁ hint₂ a b
    have hmem_mix : (a • ρ₁ + b • ρ₂) ∈ rdConstrainedSet P_E d ((a : ℝ) * D₁ + (b : ℝ) * D₂) := by
      rw [mem_rdConstrainedSet_iff]
      exact ⟨mix_mem_rdJointSet hj₁ hj₂ hab, hint_mix, hdist_mix ▸ add_le_add
        (mul_le_mul_of_nonneg_left hd₁ a.coe_nonneg) (mul_le_mul_of_nonneg_left hd₂ b.coe_nonneg)⟩
    rw [measureRateDistortion_def]
    exact (biInf_le _ hmem_mix).trans (mutualInfo_smul_add_le (hfst₁.trans hfst₂.symm) hab)
  rw [measureRateDistortion_def (D := D₂), ENNReal.mul_iInf_of_ne (by simp [hb])
    ENNReal.coe_ne_top, ENNReal.add_iInf]
  refine le_iInf fun ρ₂ ↦ ?_
  by_cases hm₂ : ρ₂ ∈ rdConstrainedSet P_E d D₂
  · simp only [iInf_pos hm₂]
    rw [measureRateDistortion_def (D := D₁), ENNReal.mul_iInf_of_ne (by simp [ha])
      ENNReal.coe_ne_top, ENNReal.iInf_add]
    refine le_iInf fun ρ₁ ↦ ?_
    by_cases hm₁ : ρ₁ ∈ rdConstrainedSet P_E d D₁
    · simp only [iInf_pos hm₁]; exact hpair ρ₁ hm₁ ρ₂ hm₂
    · simp [hm₁, ha]
  · simp [hm₂, hb]

/-- Convexity of `measureRateDistortionReal` on its finite domain
`{D : ℝ | measureRateDistortion P_E d D ≠ ⊤}`. -/
theorem convexOn_measureRateDistortionReal (P_E : Measure Θ) (d : Θ × Ξ → ℝ) :
    ConvexOn ℝ {D : ℝ | measureRateDistortion P_E d D ≠ ⊤} (measureRateDistortionReal P_E d) := by
  refine ⟨fun D₁ h₁ D₂ h₂ a b ha hb hab ↦ ?_, fun D₁ h₁ D₂ h₂ a b ha hb hab ↦ ?_⟩
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top h₁,
      ENNReal.mul_ne_top ENNReal.coe_ne_top h₂⟩)
      (measureRateDistortion_mix_le P_E d D₁ D₂ (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (Subtype.ext hab))
  · let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩
    have hle := measureRateDistortion_mix_le P_E d D₁ D₂ (a := a') (b := b') (Subtype.ext hab)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top h₁, ENNReal.mul_ne_top ENNReal.coe_ne_top h₂⟩) hle
    rw [measureRateDistortionReal_def, measureRateDistortionReal_def,
      measureRateDistortionReal_def]
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top h₁)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top h₂), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.coe_toReal] at htr

/-- Kullback–Leibler divergence representation of `mutualInfo` for couplings in `rdJointSet P_E`:
$\mathbb{I}(\rho) = D_{\mathrm{KL}}(\rho \parallel P_E \times \rho.\mathrm{snd})$. -/
theorem mutualInfo_eq_klDiv_of_mem_rdJointSet {P_E : Measure Θ} {ρ : Measure (Θ × Ξ)}
    (hρ : ρ ∈ rdJointSet P_E) :
    InformationTheory.mutualInfo ρ = InformationTheory.klDiv ρ (P_E.prod ρ.snd) := by
  rw [InformationTheory.mutualInfo_def, (mem_rdJointSet_iff.mp hρ).2]

/-- Kullback–Leibler representation of the Lagrangian dual intercept:
$\mathcal{F}(\beta) = \inf_{\rho \in \Lambda} (D_{\mathrm{KL}}(\rho \parallel P_E \times
\rho.\mathrm{snd}) + \beta \mathbb{E}_\rho[d])$. -/
theorem rdDualObjective_eq_iInf_klDiv (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (β : ℝ) :
    rdDualObjective P_E d β =
      ⨅ ρ ∈ rdJointSet P_E,
        (InformationTheory.klDiv ρ (P_E.prod ρ.snd) +
          ENNReal.ofReal β * expectedDistortionENNReal ρ d) := by
  rw [rdDualObjective_def]
  exact iInf_congr fun ρ ↦ iInf_congr fun hρ ↦ by rw [mutualInfo_eq_klDiv_of_mem_rdJointSet hρ]

/-- Monotonicity of `rdDualObjective` in the inverse-temperature parameter $\beta$. -/
theorem rdDualObjective_mono (P_E : Measure Θ) (d : Θ × Ξ → ℝ) :
    Monotone (rdDualObjective P_E d) :=
  fun _ _ hβ ↦ by
    rw [rdDualObjective_def, rdDualObjective_def]
    exact iInf₂_mono fun _ _ ↦ add_le_add_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal hβ) _) _

/-- Concavity of the dual line value $\beta \mapsto \mathcal{F}(\beta) - \beta D$ on the finite
domain $\{\beta \ge 0 \mid \mathcal{F}(\beta) \ne \top\}$. -/
theorem concaveOn_rdDualObjectiveReal_sub (P_E : Measure Θ) (d : Θ × Ξ → ℝ) (D : ℝ) :
    ConcaveOn ℝ {β : ℝ | 0 ≤ β ∧ rdDualObjective P_E d β ≠ ⊤}
      (fun β ↦ rdDualObjectiveReal P_E d β - β * D) := by
  have hfin_comb {β₁ β₂ a b : ℝ} (hfin₁ : rdDualObjective P_E d β₁ ≠ ⊤)
      (hfin₂ : rdDualObjective P_E d β₂ ≠ ⊤) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      rdDualObjective P_E d (a * β₁ + b * β₂) ≠ ⊤ := by
    have hmax : a * β₁ + b * β₂ ≤ max β₁ β₂ := by
      calc a * β₁ + b * β₂ ≤ a * max β₁ β₂ + b * max β₁ β₂ :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
        _ = max β₁ β₂ := by rw [← add_mul, hab, one_mul]
    have hfin_max : rdDualObjective P_E d (max β₁ β₂) ≠ ⊤ := by
      rcases max_choice β₁ β₂ with h | h <;> rw [h] <;> assumption
    exact ne_top_of_le_ne_top hfin_max (rdDualObjective_mono P_E d hmax)
  refine ⟨fun β₁ ⟨hβ₁, hfin₁⟩ β₂ ⟨hβ₂, hfin₂⟩ a b ha hb hab ↦
    ⟨by positivity, hfin_comb hfin₁ hfin₂ ha hb hab⟩,
    fun β₁ ⟨hβ₁, hfin₁⟩ β₂ ⟨hβ₂, hfin₂⟩ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h_enn : ENNReal.ofReal a * rdDualObjective P_E d β₁ +
      ENNReal.ofReal b * rdDualObjective P_E d β₂ ≤
      rdDualObjective P_E d (a * β₁ + b * β₂) := by
    rw [rdDualObjective_def (β := a * β₁ + b * β₂)]
    refine le_iInf₂ fun ρ hρ ↦ ?_
    have h1 : rdDualObjective P_E d β₁ ≤
        InformationTheory.mutualInfo ρ + ENNReal.ofReal β₁ * expectedDistortionENNReal ρ d := by
      rw [rdDualObjective_def]; exact biInf_le _ hρ
    have h2 : rdDualObjective P_E d β₂ ≤
        InformationTheory.mutualInfo ρ + ENNReal.ofReal β₂ * expectedDistortionENNReal ρ d := by
      rw [rdDualObjective_def]; exact biInf_le _ hρ
    calc ENNReal.ofReal a * rdDualObjective P_E d β₁ + ENNReal.ofReal b * rdDualObjective P_E d β₂
        ≤ ENNReal.ofReal a * (InformationTheory.mutualInfo ρ +
            ENNReal.ofReal β₁ * expectedDistortionENNReal ρ d) +
          ENNReal.ofReal b * (InformationTheory.mutualInfo ρ +
            ENNReal.ofReal β₂ * expectedDistortionENNReal ρ d) :=
          add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)
      _ = (ENNReal.ofReal a + ENNReal.ofReal b) * InformationTheory.mutualInfo ρ +
          (ENNReal.ofReal a * ENNReal.ofReal β₁ + ENNReal.ofReal b * ENNReal.ofReal β₂) *
            expectedDistortionENNReal ρ d := by ring
      _ = InformationTheory.mutualInfo ρ +
          ENNReal.ofReal (a * β₁ + b * β₂) * expectedDistortionENNReal ρ d := by
          rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul,
            ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
            ← ENNReal.ofReal_add (mul_nonneg ha hβ₁) (mul_nonneg hb hβ₂)]
  have htr := ENNReal.toReal_mono (hfin_comb hfin₁ hfin₂ ha hb hab) h_enn
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₁)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₂),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb, ← rdDualObjectiveReal_def, ← rdDualObjectiveReal_def,
    ← rdDualObjectiveReal_def] at htr
  linarith [show a * (rdDualObjectiveReal P_E d β₁ - β₁ * D) +
      b * (rdDualObjectiveReal P_E d β₂ - β₂ * D) =
    (a * rdDualObjectiveReal P_E d β₁ + b * rdDualObjectiveReal P_E d β₂) -
      (a * β₁ + b * β₂) * D by ring]

end BasicProperties

/-! ### Finite-Alphabet Bridges to Discrete Single-Letter Rate-Distortion -/

section FiniteAlphabetBridge

private lemma channelJointPMF_toMeasure_mem_rdJointSet {Θ Ξ : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ξ] (p : PMF Θ) (W : DiscreteChannel Θ Ξ) :
    (channelJointPMF p W).toMeasure ∈ rdJointSet p.toMeasure := by
  rw [mem_rdJointSet_iff, Measure.fst, PMF.toMeasure_map _ _ measurable_fst,
    map_fst_channelJointPMF]
  exact ⟨inferInstance, rfl⟩

private lemma exists_channel_of_mem_rdJointSet {Θ Ξ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    [Finite Θ] [Finite Ξ] [Nonempty Ξ] {p : PMF Θ} {ρ : Measure (Θ × Ξ)}
    (hρ : ρ ∈ rdJointSet p.toMeasure) :
    ∃ W : DiscreteChannel Θ Ξ, (channelJointPMF p W).toMeasure = ρ := by
  classical
  let _ : Fintype Θ := Fintype.ofFinite Θ; let _ : Fintype Ξ := Fintype.ofFinite Ξ
  obtain ⟨_, hfst⟩ := mem_rdJointSet_iff.mp hρ
  have _ : IsProbabilityMeasure ρ := (mem_rdJointSet_iff.mp hρ).1
  obtain ⟨y₀⟩ := ‹Nonempty Ξ›
  let W : DiscreteChannel Θ Ξ := fun e ↦
    if hp : p e = 0 then PMF.pure y₀
    else PMF.ofFintype (fun x ↦ ρ {(e, x)} / p e) (by
      have hrow : ∑ x : Ξ, ρ {(e, x)} = p e := by
        rw [← p.toMeasure_apply_singleton e (measurableSet_singleton e), ← hfst,
          Measure.fst_apply (measurableSet_singleton e),
          show Prod.fst ⁻¹' ({e} : Set Θ) = ((({e} : Finset Θ) ×ˢ Finset.univ :
            Finset (Θ × Ξ)) : Set (Θ × Ξ)) by ext ⟨e', x'⟩; simp [eq_comm],
          ← sum_measure_singleton, Finset.sum_product, Finset.sum_singleton]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hrow]
      exact ENNReal.mul_inv_cancel hp (p.apply_ne_top e))
  refine ⟨W, (PMF.toMeasure_eq_iff_eq_toPMF (channelJointPMF p W) ρ).mpr ?_⟩
  ext ⟨e, x⟩
  rw [channelJointPMF_apply, Measure.toPMF_apply]; dsimp only [W]
  split_ifs with hp
  · rw [hp, zero_mul, eq_comm, ← nonpos_iff_eq_zero]
    exact (measure_mono (s := {(e, x)}) (t := Prod.fst ⁻¹' {e}) (by simp)).trans_eq <| by
      rw [← Measure.fst_apply (measurableSet_singleton e), hfst,
        p.toMeasure_apply_singleton e (measurableSet_singleton e), hp]
  · rw [PMF.ofFintype_apply, mul_comm, ENNReal.div_mul_cancel hp (p.apply_ne_top e)]

variable {Θ Ξ : Type*} [Fintype Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
  [Fintype Ξ] [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]

private lemma expectedDistortionMeasure_channelJointPMF_toMeasure (p : PMF Θ)
    (W : DiscreteChannel Θ Ξ) (d : Θ → Ξ → ℝ) :
    expectedDistortionMeasure (channelJointPMF p W).toMeasure (fun z ↦ d z.1 z.2) =
      expectedDistortion p W d := by
  rw [expectedDistortionMeasure_def, PMF.integral_eq_sum, expectedDistortion_eq_sum_channelJointPMF]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _

private lemma mutualInfo_channelJointPMF_toMeasure_eq (p : PMF Θ) (W : DiscreteChannel Θ Ξ) :
    InformationTheory.mutualInfo (channelJointPMF p W).toMeasure =
      ENNReal.ofReal (channelMutualInfoNat p W) := by
  rw [← toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat,
    ENNReal.ofReal_toReal (mutualInfo_ne_top_of_fintype _)]

/-- Finite-alphabet rate-distortion bridge (`ℝ≥0∞`): on finite measurable singleton alphabets,
when `(rdFeasibleChannels p d D).Nonempty`, `measureRateDistortion p.toMeasure` coincides with
`ENNReal.ofReal (rateDistortion p d D)`. -/
theorem measureRateDistortion_toMeasure_eq_ofReal_rateDistortion (p : PMF Θ)
    (d : Θ → Ξ → ℝ) {D : ℝ} (hfeas : (rdFeasibleChannels p d D).Nonempty) :
    measureRateDistortion p.toMeasure (fun z ↦ d z.1 z.2) D =
      ENNReal.ofReal (rateDistortion p d D) := by
  obtain ⟨W₀, hW₀⟩ := hfeas
  obtain ⟨e₀, _⟩ := p.support_nonempty; obtain ⟨x₀, _⟩ := (W₀ e₀).support_nonempty
  have : Nonempty Ξ := ⟨x₀⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨W_opt, hW_opt_feas, hW_opt_eq⟩ := rateDistortion_attained ⟨W₀, hW₀⟩
    rw [measureRateDistortion_def, ← hW_opt_eq, ← mutualInfo_channelJointPMF_toMeasure_eq]
    refine biInf_le _ ?_
    rw [mem_rdConstrainedSet_iff, expectedDistortionMeasure_channelJointPMF_toMeasure]
    exact ⟨channelJointPMF_toMeasure_mem_rdJointSet p W_opt, Integrable.of_finite, hW_opt_feas⟩
  · rw [measureRateDistortion_def]
    refine le_iInf₂ fun ρ hρ ↦ ?_
    obtain ⟨hj, _, hdist⟩ := mem_rdConstrainedSet_iff.mp hρ
    obtain ⟨W, rfl⟩ := exists_channel_of_mem_rdJointSet hj
    rw [expectedDistortionMeasure_channelJointPMF_toMeasure] at hdist
    rw [mutualInfo_channelJointPMF_toMeasure_eq]
    exact ENNReal.ofReal_le_ofReal (rateDistortion_le_of_mem_rdFeasibleChannels hdist)

/-- Finite-alphabet rate-distortion bridge (`ℝ`): on finite measurable singleton alphabets, when
`(rdFeasibleChannels p d D).Nonempty`, `measureRateDistortionReal` equals `rateDistortion`. -/
theorem measureRateDistortionReal_toMeasure_eq_rateDistortion (p : PMF Θ)
    (d : Θ → Ξ → ℝ) {D : ℝ} (hfeas : (rdFeasibleChannels p d D).Nonempty) :
    measureRateDistortionReal p.toMeasure (fun z ↦ d z.1 z.2) D = rateDistortion p d D := by
  rw [measureRateDistortionReal_def,
    measureRateDistortion_toMeasure_eq_ofReal_rateDistortion p d hfeas,
    ENNReal.toReal_ofReal (rateDistortion_nonneg hfeas)]

/-- Finite-alphabet dual objective bridge (`ℝ`): on nonempty finite measurable singleton
alphabets, for $d \ge 0$ and $\beta \ge 0$, `rdDualObjectiveReal` equals `rdDualInf`. -/
theorem rdDualObjectiveReal_toMeasure_eq_rdDualInf [Nonempty Ξ] (p : PMF Θ)
    {d : Θ → Ξ → ℝ} (hd : ∀ e x, 0 ≤ d e x) {β : ℝ} (hβ : 0 ≤ β) :
    rdDualObjectiveReal p.toMeasure (fun z ↦ d z.1 z.2) β = rdDualInf p d β := by
  have hlag (W : DiscreteChannel Θ Ξ) :
      InformationTheory.mutualInfo (channelJointPMF p W).toMeasure +
        ENNReal.ofReal β * expectedDistortionENNReal (channelJointPMF p W).toMeasure
          (fun z ↦ d z.1 z.2) = ENNReal.ofReal (rdLagrangian p d β W) := by
    rw [mutualInfo_channelJointPMF_toMeasure_eq,
      expectedDistortionENNReal_eq_ofReal Integrable.of_finite
        (Filter.Eventually.of_forall fun z ↦ hd z.1 z.2),
      expectedDistortionMeasure_channelJointPMF_toMeasure, ← ENNReal.ofReal_mul hβ,
      ← ENNReal.ofReal_add (channelMutualInfoNat_nonneg p W)
        (mul_nonneg hβ (expectedDistortion_nonneg p W hd)), ← rdLagrangian_def]
  have heq : rdDualObjective p.toMeasure (fun z ↦ d z.1 z.2) β =
      ENNReal.ofReal (rdDualInf p d β) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨W_opt, hW_opt⟩ := rdDualInf_attained p d β
      rw [rdDualObjective_def, ← hW_opt, ← hlag W_opt]
      exact biInf_le _ (channelJointPMF_toMeasure_mem_rdJointSet p W_opt)
    · rw [rdDualObjective_def]
      refine le_iInf₂ fun ρ hρ ↦ ?_
      obtain ⟨W, rfl⟩ := exists_channel_of_mem_rdJointSet hρ
      rw [hlag W]; exact ENNReal.ofReal_le_ofReal (rdDualInf_le p d β W)
  obtain ⟨W_opt, hW_opt⟩ := rdDualInf_attained p d β
  rw [rdDualObjectiveReal_def, heq, ENNReal.toReal_ofReal (hW_opt ▸ rdLagrangian_nonneg p hd hβ _)]

end FiniteAlphabetBridge

end Papers.arxiv_2110_13973

end

end
