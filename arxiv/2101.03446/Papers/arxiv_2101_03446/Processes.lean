module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Foster, Terry Lyons, Harald
   Oberhauser, "The shifted ODE method for underdamped Langevin MCMC", arXiv:2101.03446 (v2),
   https://arxiv.org/abs/2101.03446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03446.OUIntegrals
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlow
public import TauCeti.Probability.BrownianMotion.Filtered

import TauCeti.Probability.BrownianMotion.RunningMaximum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Filtered Multivariate Brownian Motion, Running Maxima, and Increment Conditioning

Formalizes the Section 2 filtered probability setup (`(\Omega, \mathcal{F}, \P; \{\mathcal{F}_t\})`)
for Foster–Lyons–Oberhauser (`arXiv:2101.03446`):

* `IsFilteredBrownianVec`: standard `d`-dimensional Brownian motion adapted to `ℱ` whose
  future increments `u ↦ W_{s+u} - W_s` are independent of `ℱ_s`, together with the natural
  filtration construction `isFilteredBrownianVec_natural` and unconditional existence with any
  prescribed initial law `μ₀` (`exists_isFilteredBrownianVec_with_init`).
* `brownianRunningMax` and `memLp_brownianRunningMax`: finite `L^p` moments (`1 ≤ p < ∞`) for
  the running maximum on `[0, T]` via exponential martingales.
* Conditioning and independence relative to `ℱ_s` for `W_{s,t}`, `H_{s,t}`, `K_{s,t}`,
  `B_{s,t,r}`, and `\widetilde{B}_{s,t,r}`, giving `condLpNorm =ᵐ[P] lpNorm` and zero
  conditional expectations for centered Gaussian increments.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section FilteredBrownianVec

/-- A filtered `d`-dimensional standard Brownian motion `W : ℝ → Ω → Euc d` relative to
`ℱ : Filtration ℝ≥0 mΩ`: it is an `IsStandardBrownianVec`, `W t` is `ℱ t`-strongly measurable for
every `t : ℝ≥0`, and the entire future increment path `u ↦ W (s + u) - W s` (`u ≥ 0`) is
independent of `ℱ s` under `P`. -/
structure IsFilteredBrownianVec {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ → Ω → Euc d) (P : Measure Ω) : Prop extends
    IsStandardBrownianVec W P where
  adapted : ∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (W t)
  indep_shift : ∀ s : ℝ≥0,
    Indep (MeasurableSpace.comap (fun ω (u : ℝ≥0) ↦ W ((s + u : ℝ≥0) : ℝ) ω - W s ω)
      inferInstance) (ℱ s) P

lemma IsFilteredBrownianVec.isProbabilityMeasure {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) : IsProbabilityMeasure P :=
  hW.toIsStandardBrownianVec.isProbabilityMeasure

lemma IsFilteredBrownianVec.coord_filtered {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) (i : Fin d) :
    IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω i) P where
  toIsPreBrownianReal := hW.coord_preBrownian i
  adapted t :=
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable
      (hW.adapted t)).measurable
  indep_sub s t hst := by
    refine indep_of_indep_of_le_left (hW.indep_shift s) ?_
    have heq : (fun ω ↦ W (t : ℝ) ω i - W (s : ℝ) ω i) =
        (fun f : ℝ≥0 → Euc d ↦ f (t - s) i) ∘
          fun ω (u : ℝ≥0) ↦ W ((s + u : ℝ≥0) : ℝ) ω - W (s : ℝ) ω := by
      ext ω
      have hcoe : (t : ℝ) = (s : ℝ) + ((t - s : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sub hst]
        ring
      change W (t : ℝ) ω i - W (s : ℝ) ω i = W ((s + (t - s) : ℝ≥0) : ℝ) ω i - W (s : ℝ) ω i
      rw [NNReal.coe_add, ← hcoe]
    change MeasurableSpace.comap (fun ω ↦ W (t : ℝ) ω i - W (s : ℝ) ω i) inferInstance ≤ _
    rw [heq, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono (Measurable.comap_le ?_)
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (measurable_pi_apply _)

lemma IsFilteredBrownianVec.indep_comp_shift {d : ℕ} {Ω α : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) (s : ℝ≥0)
    {g : (ℝ≥0 → Euc d) → α} (hg : Measurable g) :
    Indep (MeasurableSpace.comap (fun ω ↦ g (fun u : ℝ≥0 ↦ W ((s + u : ℝ≥0) : ℝ) ω - W s ω))
      inferInstance) (ℱ s) P := by
  refine indep_of_indep_of_le_left (hW.indep_shift s) ?_
  let sh : Ω → (ℝ≥0 → Euc d) := fun ω u ↦ W ((s + u : ℝ≥0) : ℝ) ω - W s ω
  have hcomp : (fun ω ↦ g (sh ω)) = g ∘ sh := rfl
  change MeasurableSpace.comap (g ∘ sh) inferInstance ≤ MeasurableSpace.comap sh inferInstance
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

lemma IsFilteredBrownianVec.indepFun_comp_shift {d : ℕ} {Ω α β : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) (s : ℝ≥0)
    {g : (ℝ≥0 → Euc d) → α} (hg : Measurable g)
    {ξ : Ω → β} (hξ : Measurable[ℱ s] ξ) :
    IndepFun (fun ω ↦ g (fun u : ℝ≥0 ↦ W ((s + u : ℝ≥0) : ℝ) ω - W s ω)) ξ P := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (hW.indep_comp_shift s hg) hξ.comap_le

private lemma comap_coordPi_gen {Ω α : Type*} {d : ℕ} (F : Ω → (Fin d → α))
    [MeasurableSpace α] :
    MeasurableSpace.comap F inferInstance =
      MeasurableSpace.generateFrom {E | ∃ A : Fin d → Set α,
        (∀ i, MeasurableSet (A i)) ∧ E = F ⁻¹' (Set.univ.pi A)} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · have hcomap : MeasurableSpace.comap F MeasurableSpace.pi =
        ⨆ i : Fin d, MeasurableSpace.comap (fun ω ↦ F ω i) inferInstance := by
      have hpi : (MeasurableSpace.pi : MeasurableSpace (Fin d → α)) =
          ⨆ i : Fin d, MeasurableSpace.comap (fun g : Fin d → α ↦ g i) inferInstance := rfl
      rw [hpi, MeasurableSpace.comap_iSup]
      refine iSup_congr fun i ↦ ?_
      rw [MeasurableSpace.comap_comp]
      rfl
    rw [hcomap]
    refine iSup_le fun i ↦ ?_
    rintro E ⟨Ai, hAi, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨Function.update (fun _ ↦ Set.univ) i Ai, fun j ↦ ?_, ?_⟩
    · by_cases hji : j = i
      · subst hji; simpa using hAi
      · simp [Function.update_of_ne hji]
    · ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
      constructor
      · intro hω j
        by_cases hji : j = i
        · subst hji; simpa using hω
        · simp [Function.update_of_ne hji]
      · intro hω; simpa using hω i
  · rintro _ ⟨A, hA, rfl⟩
    exact ⟨Set.univ.pi A, MeasurableSet.univ_pi hA, rfl⟩

private lemma isPiSystem_coordPi {Ω α : Type*} {d : ℕ} (F : Ω → (Fin d → α))
    [MeasurableSpace α] :
    IsPiSystem {E | ∃ A : Fin d → Set α,
      (∀ i, MeasurableSet (A i)) ∧ E = F ⁻¹' (Set.univ.pi A)} := by
  rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ _
  refine ⟨fun i ↦ A₁ i ∩ A₂ i, fun i ↦ (hA₁ i).inter (hA₂ i), ?_⟩
  ext ω; simp [Set.mem_pi, forall_and]

/-- Natural filtration construction: every `IsStandardBrownianVec W P` is an
`IsFilteredBrownianVec` with respect to its natural filtration on `ℝ≥0`. -/
theorem isFilteredBrownianVec_natural {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsStandardBrownianVec W P) :
    IsFilteredBrownianVec
      (Filtration.natural (fun (t : ℝ≥0) ω ↦ W t ω)
        fun t ↦ (hW.measurable_eval t).stronglyMeasurable) W P := by
  classical
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let ℱ := Filtration.natural (fun (t : ℝ≥0) ω ↦ W (t : ℝ) ω)
    fun t ↦ (hW.measurable_eval t).stronglyMeasurable
  refine ⟨hW, Filtration.stronglyAdapted_natural _, fun s ↦ ?_⟩
  rw [Filtration.natural_eq_comap]
  let S : Ω → (Fin d → (ℝ≥0 → ℝ)) := fun ω i u ↦ W ((s + u : ℝ≥0) : ℝ) ω i - W (s : ℝ) ω i
  let Q : Ω → (Fin d → (Set.Iic s → ℝ)) := fun ω i (t : Set.Iic s) ↦ W (t : ℝ) ω i
  have hS_eq : MeasurableSpace.comap
      (fun ω (u : ℝ≥0) ↦ W ((s + u : ℝ≥0) : ℝ) ω - W (s : ℝ) ω) inferInstance =
      MeasurableSpace.comap S inferInstance := by
    have hcomp : S = (fun f : ℝ≥0 → Euc d ↦ fun i u ↦ f u i) ∘
        fun ω (u : ℝ≥0) ↦ W ((s + u : ℝ≥0) : ℝ) ω - W (s : ℝ) ω := rfl
    have hcomp' : (fun ω (u : ℝ≥0) ↦ W ((s + u : ℝ≥0) : ℝ) ω - W (s : ℝ) ω) =
        (fun g : Fin d → (ℝ≥0 → ℝ) ↦ fun u ↦ WithLp.toLp 2 (fun i ↦ g i u)) ∘ S := by
      ext ω u i; rfl
    refine le_antisymm ?_ ?_
    · rw [hcomp', ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (Measurable.comap_le (Measurable.of_eval fun u ↦
        (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
          (Measurable.of_eval fun i ↦ (measurable_pi_apply u).comp (measurable_pi_apply i))))
    · rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (Measurable.comap_le (Measurable.of_eval fun i ↦
        Measurable.of_eval fun u ↦
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (measurable_pi_apply u)))
  have hQ_eq : MeasurableSpace.comap
      (fun ω (t : Set.Iic s) ↦ W (t : ℝ) ω) inferInstance =
      MeasurableSpace.comap Q inferInstance := by
    have hcomp : Q = (fun f : Set.Iic s → Euc d ↦ fun i t ↦ f t i) ∘
        fun ω (t : Set.Iic s) ↦ W (t : ℝ) ω := rfl
    have hcomp' : (fun ω (t : Set.Iic s) ↦ W (t : ℝ) ω) =
        (fun g : Fin d → (Set.Iic s → ℝ) ↦ fun t ↦ WithLp.toLp 2 (fun i ↦ g i t)) ∘ Q := by
      ext ω t i; rfl
    refine le_antisymm ?_ ?_
    · rw [hcomp', ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (Measurable.comap_le (Measurable.of_eval fun t ↦
        (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
          (Measurable.of_eval fun i ↦ (measurable_pi_apply t).comp (measurable_pi_apply i))))
    · rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (Measurable.comap_le (Measurable.of_eval fun i ↦
        Measurable.of_eval fun t ↦
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (measurable_pi_apply t)))
  rw [hS_eq, hQ_eq]
  have hmS : Measurable S := Measurable.of_eval fun i ↦ Measurable.of_eval fun u ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW.measurable_eval _)).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW.measurable_eval _))
  have hmQ : Measurable Q := Measurable.of_eval fun i ↦ Measurable.of_eval fun t ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW.measurable_eval _)
  refine IndepSets.indep hmS.comap_le hmQ.comap_le (isPiSystem_coordPi S) (isPiSystem_coordPi Q)
    (comap_coordPi_gen S) (comap_coordPi_gen Q) ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  let φS : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun f u ↦ f (s + u) - f s
  let φQ : (ℝ≥0 → ℝ) → (Set.Iic s → ℝ) := fun f t ↦ f t.1
  have hφS_m : Measurable φS := Measurable.of_eval fun u ↦
    (measurable_pi_apply (s + u)).sub (measurable_pi_apply s)
  have hφQ_m : Measurable φQ := Measurable.of_eval fun t ↦ measurable_pi_apply t.1
  let SA (i : Fin d) : Set Ω := {ω | (fun u : ℝ≥0 ↦ W (u : ℝ) ω i) ∈ φS ⁻¹' A i}
  let QB (i : Fin d) : Set Ω := {ω | (fun u : ℝ≥0 ↦ W (u : ℝ) ω i) ∈ φQ ⁻¹' B i}
  have hSA_eq : S ⁻¹' (Set.univ.pi A) = ⋂ i : Fin d, SA i := by
    ext ω; dsimp [SA, φS, S]; simp [Set.mem_pi]
  have hQB_eq : Q ⁻¹' (Set.univ.pi B) = ⋂ i : Fin d, QB i := by
    ext ω; dsimp [QB, φQ, Q]; simp [Set.mem_pi]
  have hSAB_eq : S ⁻¹' (Set.univ.pi A) ∩ Q ⁻¹' (Set.univ.pi B) = ⋂ i : Fin d, (SA i ∩ QB i) := by
    ext ω; dsimp [SA, QB, φS, φQ, S, Q]; simp [Set.mem_pi, forall_and]
  have hcoord := hW.coord_indep
  rw [iIndepFun_iff] at hcoord
  have h_mS : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      MeasurableSet[MeasurableSpace.comap (fun ω (u : ℝ≥0) ↦ W (u : ℝ) ω i) inferInstance]
        (SA i) :=
    fun i _ ↦ ⟨φS ⁻¹' A i, hφS_m (hA i), rfl⟩
  have h_mQ : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      MeasurableSet[MeasurableSpace.comap (fun ω (u : ℝ≥0) ↦ W (u : ℝ) ω i) inferInstance]
        (QB i) :=
    fun i _ ↦ ⟨φQ ⁻¹' B i, hφQ_m (hB i), rfl⟩
  have h_mSQ : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      MeasurableSet[MeasurableSpace.comap (fun ω (u : ℝ≥0) ↦ W (u : ℝ) ω i) inferInstance]
        (SA i ∩ QB i) :=
    fun i hi ↦ (h_mS i hi).inter (h_mQ i hi)
  have hp1 := hcoord Finset.univ h_mS
  have hp2 := hcoord Finset.univ h_mQ
  have hp12 := hcoord Finset.univ h_mSQ
  simp only [Finset.mem_univ, Set.iInter_true] at hp1 hp2 hp12
  rw [hSAB_eq, hSA_eq, hQB_eq, hp1, hp2, hp12, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hind_i := (hW.coord_preBrownian i).indepFun_shift s
  have hSA_i : SA i = (fun ω u ↦ W ((s + u : ℝ≥0) : ℝ) ω i - W (s : ℝ) ω i) ⁻¹' A i := rfl
  have hQB_i : QB i = (fun ω (t : Set.Iic s) ↦ W (t : ℝ) ω i) ⁻¹' B i := rfl
  rw [hSA_i, hQB_i]
  exact hind_i.measure_inter_preimage_eq_mul (A i) (B i) (hA i) (hB i)

/-- Unconditional existence of a filtered probability space `(Ω, P, ℱ)` carrying an initial
state `Z₀ ~ μ₀` (`ℱ₀`-measurable) and an independent filtered standard `d`-dimensional Brownian
motion `W`. -/
theorem exists_isFilteredBrownianVec_with_init (d : ℕ) (μ₀ : Measure (Euc2 d))
    [IsProbabilityMeasure μ₀] :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (ℱ : Filtration ℝ≥0 mΩ) (Z₀ : Ω → Euc2 d) (W : ℝ → Ω → Euc d),
      HasLaw Z₀ μ₀ P ∧ Measurable[ℱ 0] Z₀ ∧ IsFilteredBrownianVec ℱ W P := by
  obtain ⟨Ω₀, mΩ₀, P₀, W₀, hW₀⟩ := exists_isStandardBrownianVec d
  let _ : MeasurableSpace Ω₀ := mΩ₀
  have hP₀ : IsProbabilityMeasure P₀ := hW₀.isProbabilityMeasure
  let hFW₀ := isFilteredBrownianVec_natural hW₀
  let ℱ₀ := Filtration.natural (fun (t : ℝ≥0) ω ↦ W₀ (t : ℝ) ω)
    fun t ↦ (hW₀.measurable_eval t).stronglyMeasurable
  let P : Measure (Euc2 d × Ω₀) := μ₀.prod P₀
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Euc2 d × Ω₀)) :=
    { seq := fun t ↦ (inferInstance : MeasurableSpace (Euc2 d)).comap Prod.fst ⊔
          (ℱ₀ t).comap Prod.snd
      mono' := fun s t hst ↦ sup_le_sup_left (MeasurableSpace.comap_mono (ℱ₀.mono hst)) _
      le' := fun t ↦ sup_le measurable_fst.comap_le
        ((MeasurableSpace.comap_mono (ℱ₀.le t)).trans measurable_snd.comap_le) }
  let Z₀ : Euc2 d × Ω₀ → Euc2 d := Prod.fst
  let W : ℝ → Euc2 d × Ω₀ → Euc d := fun t p ↦ W₀ t p.2
  have hZ₀_law : HasLaw Z₀ μ₀ P := ⟨measurable_fst.aemeasurable, by
    change Measure.map Prod.fst (μ₀.prod P₀) = μ₀
    rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hZ₀_meas : Measurable[ℱ 0] Z₀ := measurable_iff_comap_le.mpr le_sup_left
  refine ⟨Euc2 d × Ω₀, inferInstance, P, ℱ, Z₀, W, hZ₀_law, hZ₀_meas, ?_⟩
  refine ⟨⟨fun p ↦ hW₀.init_zero p.2, fun p ↦ hW₀.continuous_path p.2,
    fun t ↦ (hW₀.measurable_eval t).comp measurable_snd, fun i ↦ ⟨fun I ↦ ?_⟩, ?_⟩, ?_, ?_⟩
  · have hmp : MeasurePreserving Prod.snd P P₀ := measurePreserving_snd
    exact ((hW₀.coord_preBrownian i).hasLaw I).comp hmp.hasLaw
  · have hmp : MeasurePreserving Prod.snd P P₀ := measurePreserving_snd
    have hm_coord : ∀ i : Fin d, Measurable (fun (η : Ω₀) (t : ℝ≥0) ↦ W₀ (t : ℝ) η i) :=
      fun i ↦ Measurable.of_eval fun t ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW₀.measurable_eval t)
    change iIndepFun (fun i ↦ (fun (η : Ω₀) (t : ℝ≥0) ↦ W₀ (t : ℝ) η i) ∘ Prod.snd) P
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ ((hm_coord i).comp measurable_snd).aemeasurable]
    have hlhs : P.map (fun p (i : Fin d) (t : ℝ≥0) ↦ W₀ (t : ℝ) p.2 i) =
        P₀.map (fun η (i : Fin d) (t : ℝ≥0) ↦ W₀ (t : ℝ) η i) := by
      rw [← hmp.map_eq, Measure.map_map (Measurable.of_eval hm_coord) measurable_snd]; rfl
    change P.map (fun p (i : Fin d) (t : ℝ≥0) ↦ W₀ (t : ℝ) p.2 i) = _
    rw [hlhs, hW₀.coord_indep.map_fun_eq_pi_map fun i ↦ (hm_coord i).aemeasurable]
    congr 1; funext i; rw [← hmp.map_eq, Measure.map_map (hm_coord i) measurable_snd]
  · intro t
    exact (hFW₀.adapted t).comp_measurable (comap_measurable Prod.snd |>.mono le_sup_right le_rfl)
  · intro s
    let S₀ : Ω₀ → (ℝ≥0 → Euc d) := fun η u ↦ W₀ ((s + u : ℝ≥0) : ℝ) η - W₀ (s : ℝ) η
    have hS₀_meas : Measurable S₀ := Measurable.of_eval fun u ↦
      (hW₀.measurable_eval _).sub (hW₀.measurable_eval _)
    let mS : MeasurableSpace (Euc2 d × Ω₀) :=
      MeasurableSpace.comap (S₀ ∘ Prod.snd) inferInstance
    let p₁ : Set (Set (Euc2 d × Ω₀)) :=
      {E | ∃ C : Set (ℝ≥0 → Euc d), MeasurableSet C ∧ E = Set.univ ×ˢ (S₀ ⁻¹' C)}
    let p₂ : Set (Set (Euc2 d × Ω₀)) := {E | ∃ A : Set (Euc2 d), ∃ B : Set Ω₀,
      MeasurableSet A ∧ MeasurableSet[ℱ₀ s] B ∧ E = A ×ˢ B}
    have hp₁_pi : IsPiSystem p₁ := by
      rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ _
      exact ⟨C₁ ∩ C₂, hC₁.inter hC₂, Set.ext fun ⟨x, η⟩ ↦ by simp⟩
    have hp₂_pi : IsPiSystem p₂ := by
      rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
      exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, Set.prod_inter_prod⟩
    have hp₁_gen : mS = MeasurableSpace.generateFrom p₁ := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · rintro E ⟨C, hC, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨C, hC, Set.ext fun ⟨x, η⟩ ↦ by simp⟩
      · rintro _ ⟨C, hC, rfl⟩
        exact ⟨C, hC, Set.ext fun ⟨x, η⟩ ↦ by simp⟩
    have hp₂_gen : ℱ s = MeasurableSpace.generateFrom p₂ := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · refine sup_le ?_ ?_
        · rintro E ⟨A, hA, rfl⟩
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨A, Set.univ, hA, MeasurableSet.univ, Set.ext fun ⟨x, η⟩ ↦ by simp⟩
        · rintro E ⟨B, hB, rfl⟩
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨Set.univ, B, MeasurableSet.univ, hB, Set.ext fun ⟨x, η⟩ ↦ by simp⟩
      · rintro _ ⟨A, B, hA, hB, rfl⟩
        have heq : A ×ˢ B = (Prod.fst ⁻¹' A) ∩ (Prod.snd ⁻¹' B) :=
          Set.ext fun ⟨x, η⟩ ↦ by simp
        have hL : (inferInstance : MeasurableSpace (Euc2 d)).comap Prod.fst ≤ ℱ s := le_sup_left
        have hR : (ℱ₀ s).comap Prod.snd ≤ ℱ s := le_sup_right
        rw [heq]
        exact (hL _ ⟨A, hA, rfl⟩).inter (hR _ ⟨B, hB, rfl⟩)
    refine IndepSets.indep (hS₀_meas.comp measurable_snd).comap_le (ℱ.le s)
      hp₁_pi hp₂_pi hp₁_gen hp₂_gen ?_
    rw [IndepSets_iff]
    rintro _ _ ⟨C, hC, rfl⟩ ⟨A, B, hA, hB, rfl⟩
    have hinter : (Set.univ ×ˢ (S₀ ⁻¹' C)) ∩ (A ×ˢ B) = A ×ˢ (S₀ ⁻¹' C ∩ B) :=
      Set.ext fun ⟨x, η⟩ ↦ by simp; tauto
    have hmC : MeasurableSet[MeasurableSpace.comap S₀ inferInstance] (S₀ ⁻¹' C) := ⟨C, hC, rfl⟩
    have hind_0 := (Indep_iff _ _ _).mp (hFW₀.indep_shift s) (S₀ ⁻¹' C) B hmC hB
    change P ((Set.univ ×ˢ (S₀ ⁻¹' C)) ∩ (A ×ˢ B)) = P (Set.univ ×ˢ (S₀ ⁻¹' C)) * P (A ×ˢ B)
    rw [hinter, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, hind_0, measure_univ,
      one_mul]
    ring

end FilteredBrownianVec

section RunningMaxMoments

/-- Measurable running-maximum envelope of `W` on `[0, T]` defined as the rational supremum
in `ℝ≥0∞` (converted to `ℝ`), bounding `‖W s ω‖` for all `s ∈ [0, T]` when `W` has continuous
paths. -/
noncomputable def brownianRunningMaxENN {d : ℕ} {Ω : Type*} (W : ℝ → Ω → Euc d) (T : ℝ)
    (ω : Ω) : ℝ≥0∞ :=
  ∑ i : Fin d, ⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W q.1 ω i|

/-- Real-valued measurable running-maximum envelope of `W` on `[0, T]`. -/
noncomputable def brownianRunningMax {d : ℕ} {Ω : Type*} (W : ℝ → Ω → Euc d) (T : ℝ) (ω : Ω) :
    ℝ :=
  (brownianRunningMaxENN W T ω).toReal

private lemma measurable_brownianRunningMax {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ → Ω → Euc d} (hW_m : ∀ t, Measurable (W t)) (T : ℝ) :
    Measurable (brownianRunningMax W T) := by
  refine Measurable.ennreal_toReal (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  refine Measurable.iSup fun q ↦ ?_
  exact (continuous_abs.measurable.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
      (hW_m q.1))).ennreal_ofReal

private lemma brownianRunningMaxENN_lt_top {d : ℕ} {Ω : Type*}
    {W : ℝ → Ω → Euc d} (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {T : ℝ} (_hT : 0 ≤ T) (ω : Ω) :
    brownianRunningMaxENN W T ω < ∞ := by
  rw [brownianRunningMaxENN, ENNReal.sum_lt_top]
  intro i _
  have hcont : ContinuousOn (fun s ↦ |W s ω i|) (Icc 0 T) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp (hW_cont ω)).abs).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine lt_of_le_of_lt (iSup_le fun q ↦ @ENNReal.ofReal_le_ofReal _ (max M 0) ?_)
    ENNReal.ofReal_lt_top
  have hqM := hM q.1 q.2
  rw [Real.norm_of_nonneg (abs_nonneg _)] at hqM
  exact hqM.trans (le_max_left M 0)

lemma norm_le_brownianRunningMax {d : ℕ} {Ω : Type*}
    {W : ℝ → Ω → Euc d} (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {T : ℝ} (hT : 0 ≤ T) (ω : Ω) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖W s ω‖ ≤ brownianRunningMax W T ω := by
  have hlt : brownianRunningMaxENN W T ω < ∞ := brownianRunningMaxENN_lt_top hW_cont hT ω
  have h_sum_norm : ‖W s ω‖ ≤ ∑ i : Fin d, |W s ω i| := by
    have hsq : ‖W s ω‖ ^ 2 ≤ (∑ i : Fin d, |W s ω i|) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin d, ‖W s ω i‖ ^ 2
          = ∑ i : Fin d, |W s ω i| ^ 2 := by simp [Real.norm_eq_abs]
        _ ≤ (∑ i : Fin d, |W s ω i|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
    exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  have hcoord : ∀ i : Fin d, ENNReal.ofReal |W s ω i| ≤
      ⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W q.1 ω i| := fun i ↦ by
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0
      simpa only [Rat.cast_zero] using
        le_iSup (fun q : {q : ℚ // (q : ℝ) ∈ Icc 0 0} ↦ ENNReal.ofReal |W q.1 ω i|)
          ⟨0, ⟨by norm_num, by norm_num⟩⟩
    · have hcont : Continuous (fun r ↦ ENNReal.ofReal |W r ω i|) :=
        ENNReal.continuous_ofReal.comp
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp (hW_cont ω) |>.abs)
      have hmem : ∀ n : ℕ, ∃ q : ℚ, (q : ℝ) ∈ Icc 0 T ∧ |s - q| < 1 / ((n : ℝ) + 1) := by
        intro n
        let ε := 1 / ((n : ℝ) + 2)
        have hε : 0 < ε := by positivity
        let a := max 0 (s - ε)
        let b := min T (s + ε)
        have hab : a < b := max_lt (lt_min hTpos (by linarith [hs.1, hε]))
          (lt_min (by linarith [hs.2, hε]) (by linarith [hε]))
        obtain ⟨q, hq⟩ := exists_rat_btwn hab
        refine ⟨q, ⟨(le_max_left _ _).trans hq.1.le, hq.2.le.trans (min_le_left _ _)⟩, ?_⟩
        have hq1 : s - ε < q := (le_max_right _ _).trans_lt hq.1
        have hq2 : (q : ℝ) < s + ε := hq.2.trans_le (min_le_right _ _)
        rw [abs_sub_lt_iff]
        have hlt12 : ε < 1 / ((n : ℝ) + 1) := by dsimp [ε]; gcongr; linarith
        constructor <;> linarith
      choose qn hqn_mem hqn_dist using hmem
      have htend_q : Tendsto (fun n ↦ (qn n : ℝ)) atTop (𝓝 s) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, abs_sub_comm]
        have h1 : 1 / ((n : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have : (N : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith [(div_lt_iff₀ hε).mp hN]
        exact (hqn_dist n).trans h1
      exact le_of_tendsto (hcont.continuousAt.tendsto.comp htend_q)
        (Eventually.of_forall fun n ↦
          le_iSup (fun q : {q : ℚ // (q : ℝ) ∈ Icc 0 T} ↦ ENNReal.ofReal |W q.1 ω i|)
            ⟨qn n, hqn_mem n⟩)
  have hENN : ENNReal.ofReal ‖W s ω‖ ≤ brownianRunningMaxENN W T ω := by
    calc ENNReal.ofReal ‖W s ω‖
        ≤ ENNReal.ofReal (∑ i : Fin d, |W s ω i|) := ENNReal.ofReal_le_ofReal h_sum_norm
      _ = ∑ i : Fin d, ENNReal.ofReal |W s ω i| :=
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _
      _ ≤ brownianRunningMaxENN W T ω := Finset.sum_le_sum fun i _ ↦ hcoord i
  calc ‖W s ω‖ = (ENNReal.ofReal ‖W s ω‖).toReal := (ENNReal.toReal_ofReal (norm_nonneg _)).symm
    _ ≤ (brownianRunningMaxENN W T ω).toReal := ENNReal.toReal_mono hlt.ne hENN

private lemma coord_rpow_le_exp_martingale (x q T p : ℝ) (hqT : q ≤ T) (hp : 0 < p) :
    |x| ^ p ≤ (p ^ p * Real.exp (T / 2)) *
      (Real.exp (1 * x - 1 ^ 2 * q / 2) + Real.exp ((-1) * x - (-1) ^ 2 * q / 2)) := by
  have hpow_le : |x| ^ p ≤ p ^ p * Real.exp |x| := by
    have hexp_ge : |x| / p ≤ Real.exp (|x| / p) := by
      have h1 := Real.add_one_le_exp (|x| / p - 1)
      have h2 := Real.exp_le_exp.mpr (by linarith : |x| / p - 1 ≤ |x| / p)
      linarith
    calc |x| ^ p
        = p ^ p * (|x| / p) ^ p := by
          rw [Real.div_rpow (abs_nonneg _) hp.le,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hp p).ne']
      _ ≤ p ^ p * (Real.exp (|x| / p)) ^ p := by gcongr
      _ = p ^ p * Real.exp |x| := by
          rw [← Real.exp_mul, div_mul_cancel₀ _ hp.ne']
  have hexp_abs : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases abs_choice x with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hex1 : Real.exp x = Real.exp (q / 2) * Real.exp (1 * x - 1 ^ 2 * q / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hex2 : Real.exp (-x) = Real.exp (q / 2) * Real.exp ((-1) * x - (-1) ^ 2 * q / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hqT_half : Real.exp (q / 2) ≤ Real.exp (T / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hmart_le : Real.exp x + Real.exp (-x) ≤ Real.exp (T / 2) *
      (Real.exp (1 * x - 1 ^ 2 * q / 2) + Real.exp ((-1) * x - (-1) ^ 2 * q / 2)) := by
    rw [hex1, hex2, ← mul_add]
    exact mul_le_mul_of_nonneg_right hqT_half (by positivity)
  calc |x| ^ p ≤ p ^ p * Real.exp |x| := hpow_le
    _ ≤ p ^ p * (Real.exp (T / 2) *
        (Real.exp (1 * x - 1 ^ 2 * q / 2) + Real.exp ((-1) * x - (-1) ^ 2 * q / 2))) :=
        mul_le_mul_of_nonneg_left (hexp_abs.trans hmart_le) (by positivity)
    _ = (p ^ p * Real.exp (T / 2)) *
        (Real.exp (1 * x - 1 ^ 2 * q / 2) + Real.exp ((-1) * x - (-1) ^ 2 * q / 2)) := by ring

private lemma lintegral_iSup_coord_pow_lt_top {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ → Ω → Euc d} {P : Measure Ω} (hW : IsStandardBrownianVec W P)
    {T : ℝ} (hT : 0 ≤ T) {p : ℝ} (hp : 1 ≤ p) (i : Fin d) :
    ∫⁻ ω, (⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W q.1 ω i|) ^ p ∂P < ∞ := by
  have hp_pos : 0 < p := by linarith
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hFW := isFilteredBrownianVec_natural hW
  have hfi := hFW.coord_filtered i
  let T' : ℝ≥0 := ⟨T, hT⟩
  have hcont_i :
      ∀ᵐ ω ∂P, ∀ t < T', ContinuousWithinAt (fun u : ℝ≥0 ↦ W (u : ℝ) ω i) (Ioi t) t :=
    ae_of_all P fun ω t _ ↦
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp (hW.continuous_path ω)).comp
        NNReal.continuous_coe).continuousAt.continuousWithinAt
  let Z1 (ω : Ω) : ℝ≥0∞ := ⨆ t ≤ T', ENNReal.ofReal
    (TauCeti.Probability.exponentialMartingale 1 (fun u ω ↦ W (u : ℝ) ω i) t ω)
  let Z2 (ω : Ω) : ℝ≥0∞ := ⨆ t ≤ T', ENNReal.ofReal
    (TauCeti.Probability.exponentialMartingale (-1) (fun u ω ↦ W (u : ℝ) ω i) t ω)
  let Z1q (ω : Ω) : ℝ≥0∞ := ⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal
    (Real.exp (1 * W q.1 ω i - 1 ^ 2 * (q.1 : ℝ) / 2))
  let Z2q (ω : Ω) : ℝ≥0∞ := ⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal
    (Real.exp ((-1) * W q.1 ω i - (-1) ^ 2 * (q.1 : ℝ) / 2))
  have hZ1q_le : ∀ ω, Z1q ω ≤ Z1 ω := fun ω ↦ iSup_le fun q ↦ by
    have hq0 : 0 ≤ (q.1 : ℝ) := q.2.1
    have hqT : (q.1 : ℝ) ≤ T := q.2.2
    let q' : ℝ≥0 := ⟨(q.1 : ℝ), hq0⟩
    have hq'T : q' ≤ T' := hqT
    have hm_eq : ENNReal.ofReal (Real.exp (1 * W q.1 ω i - 1 ^ 2 * (q.1 : ℝ) / 2)) =
        ENNReal.ofReal
          (TauCeti.Probability.exponentialMartingale 1 (fun u ω ↦ W (u : ℝ) ω i) q' ω) := by
      rw [TauCeti.Probability.exponentialMartingale_def]
      rfl
    rw [hm_eq]
    exact le_iSup₂ (f := fun t _ ↦ ENNReal.ofReal
      (TauCeti.Probability.exponentialMartingale 1 (fun u ω ↦ W (u : ℝ) ω i) t ω)) q' hq'T
  have hZ2q_le : ∀ ω, Z2q ω ≤ Z2 ω := fun ω ↦ iSup_le fun q ↦ by
    have hq0 : 0 ≤ (q.1 : ℝ) := q.2.1
    have hqT : (q.1 : ℝ) ≤ T := q.2.2
    let q' : ℝ≥0 := ⟨(q.1 : ℝ), hq0⟩
    have hq'T : q' ≤ T' := hqT
    have hm_eq : ENNReal.ofReal (Real.exp ((-1) * W q.1 ω i - (-1) ^ 2 * (q.1 : ℝ) / 2)) =
        ENNReal.ofReal
          (TauCeti.Probability.exponentialMartingale (-1) (fun u ω ↦ W (u : ℝ) ω i) q' ω) := by
      rw [TauCeti.Probability.exponentialMartingale_def]
      rfl
    rw [hm_eq]
    exact le_iSup₂ (f := fun t _ ↦ ENNReal.ofReal
      (TauCeti.Probability.exponentialMartingale (-1) (fun u ω ↦ W (u : ℝ) ω i) t ω)) q' hq'T
  have hZ1 : ∫⁻ ω, Z1q ω ∂P < ∞ :=
    (lintegral_mono hZ1q_le).trans_lt (hfi.lintegral_iSup_exponentialMartingale_lt_top hcont_i 1)
  have hZ2 : ∫⁻ ω, Z2q ω ∂P < ∞ :=
    (lintegral_mono hZ2q_le).trans_lt (hfi.lintegral_iSup_exponentialMartingale_lt_top hcont_i (-1))
  have hm_exp : ∀ (θ : ℝ) (q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}),
      Measurable (fun ω ↦ ENNReal.ofReal
        (Real.exp (θ * W q.1 ω i - θ ^ 2 * (q.1 : ℝ) / 2))) := fun θ q ↦
    Measurable.ennreal_ofReal
      ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
        (hW.measurable_eval q.1) |>.const_mul θ).sub measurable_const).exp)
  have hmZ1q : Measurable Z1q := Measurable.iSup fun q ↦ hm_exp 1 q
  let C : ℝ := p ^ p * Real.exp (T / 2)
  have hC_pos : 0 < C := by positivity
  have hbound : ∀ ω, (⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W q.1 ω i|) ^ p ≤
      ENNReal.ofReal C * (Z1q ω + Z2q ω) := by
    intro ω
    have hsup : ⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W q.1 ω i| ≤
        (ENNReal.ofReal C * (Z1q ω + Z2q ω)) ^ (1 / p) := by
      refine iSup_le fun q ↦ ?_
      have htot := coord_rpow_le_exp_martingale (W q.1 ω i) q.1 T p q.2.2 hp_pos
      have hENN_pow : (ENNReal.ofReal |W q.1 ω i|) ^ p ≤ ENNReal.ofReal C * (Z1q ω + Z2q ω) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
        refine (ENNReal.ofReal_le_ofReal htot).trans ?_
        rw [ENNReal.ofReal_mul hC_pos.le,
          ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left
          (add_le_add
            (le_iSup (fun q : {q : ℚ // (q : ℝ) ∈ Icc 0 T} ↦ ENNReal.ofReal
              (Real.exp (1 * W q.1 ω i - 1 ^ 2 * (q.1 : ℝ) / 2))) q)
            (le_iSup (fun q : {q : ℚ // (q : ℝ) ∈ Icc 0 T} ↦ ENNReal.ofReal
              (Real.exp ((-1) * W q.1 ω i - (-1) ^ 2 * (q.1 : ℝ) / 2))) q))
          zero_le
      calc ENNReal.ofReal |W q.1 ω i|
          = ((ENNReal.ofReal |W q.1 ω i|) ^ p) ^ (1 / p) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
        _ ≤ (ENNReal.ofReal C * (Z1q ω + Z2q ω)) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hENN_pow (by positivity)
    calc (⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W q.1 ω i|) ^ p
        ≤ ((ENNReal.ofReal C * (Z1q ω + Z2q ω)) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow hsup hp_pos.le
      _ = ENNReal.ofReal C * (Z1q ω + Z2q ω) := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  calc ∫⁻ ω, (⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W q.1 ω i|) ^ p ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal C * (Z1q ω + Z2q ω) ∂P := lintegral_mono hbound
    _ = ENNReal.ofReal C * ∫⁻ ω, (Z1q ω + Z2q ω) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal C * (∫⁻ ω, Z1q ω ∂P + ∫⁻ ω, Z2q ω ∂P) := by
        rw [lintegral_add_left hmZ1q]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hZ1, hZ2⟩)

private lemma ennreal_fin_sum_rpow_le {d : ℕ} (S : Fin d → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (∑ i : Fin d, S i) ^ p ≤ (d : ℝ≥0∞) ^ p * ∑ i : Fin d, S i ^ p := by
  have hsum_le : ∑ i : Fin d, S i ≤ (d : ℝ≥0∞) * (∑ j : Fin d, S j ^ p) ^ (1 / p) := by
    calc ∑ i : Fin d, S i
        ≤ ∑ _i : Fin d, (∑ j : Fin d, S j ^ p) ^ (1 / p) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : S i ^ p ≤ ∑ j : Fin d, S j ^ p :=
            Finset.single_le_sum (f := fun j ↦ S j ^ p) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
          calc S i = (S i ^ p) ^ (1 / p) := by
                rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
            _ ≤ (∑ j : Fin d, S j ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow h1 (by positivity)
      _ = (d : ℝ≥0∞) * (∑ j : Fin d, S j ^ p) ^ (1 / p) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  calc (∑ i : Fin d, S i) ^ p
      ≤ ((d : ℝ≥0∞) * (∑ j : Fin d, S j ^ p) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow hsum_le hp.le
    _ = (d : ℝ≥0∞) ^ p * ∑ j : Fin d, S j ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp.ne', ENNReal.rpow_one]

private lemma measurable_coordSupPow {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ → Ω → Euc d} (hW_m : ∀ t, Measurable (W t)) (T p : ℝ) (i : Fin d) :
    Measurable (fun ω ↦
      (⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W (q.1 : ℝ) ω i|) ^ p) := by
  refine Measurable.pow_const (Measurable.iSup fun q ↦ ?_) p
  exact (continuous_abs.measurable.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
      (hW_m (q.1 : ℝ)))).ennreal_ofReal

/-- Finite `L^p` moments (`1 ≤ p < ∞`) of the running maximum `brownianRunningMax W T` for any
standard `d`-dimensional Brownian motion `W`. -/
theorem memLp_brownianRunningMax {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ → Ω → Euc d} {P : Measure Ω} (hW : IsStandardBrownianVec W P)
    {T : ℝ} (hT : 0 ≤ T) {p : ℝ} (hp : 1 ≤ p) :
    MemLp (brownianRunningMax W T) (ENNReal.ofReal p) P := by
  have hp_pos : 0 < p := by linarith
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hm : AEStronglyMeasurable (brownianRunningMax W T) P :=
    (measurable_brownianRunningMax hW.measurable_eval T).aestronglyMeasurable
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hep : eLpNorm (brownianRunningMax W T) (ENNReal.ofReal p) P =
      (∫⁻ ω, ‖brownianRunningMax W T ω‖ₑ ^ p ∂P) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hm,
      ENNReal.toReal_ofReal hp_pos.le]
  rw [memLp_iff, hep]
  have hle_sum : ∀ ω, ‖brownianRunningMax W T ω‖ₑ ^ p ≤
      ENNReal.ofReal ((max (d : ℝ) 1) ^ p) * ∑ i : Fin d,
        (⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W q.1 ω i|) ^ p := by
    intro ω
    have hrm_le : ‖brownianRunningMax W T ω‖ₑ ≤ brownianRunningMaxENN W T ω := by
      rw [brownianRunningMax, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    have hpow_le : (brownianRunningMaxENN W T ω) ^ p ≤
        (d : ℝ≥0∞) ^ p * ∑ i : Fin d,
          (⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W q.1 ω i|) ^ p := by
      rw [brownianRunningMaxENN]
      exact ennreal_fin_sum_rpow_le
        (fun i ↦ ⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W q.1 ω i|) hp_pos
    have hcast_le : (d : ℝ≥0∞) ≤ ENNReal.ofReal (max (d : ℝ) 1) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    have hd_le : (d : ℝ≥0∞) ^ p ≤ ENNReal.ofReal ((max (d : ℝ) 1) ^ p) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le]
      exact ENNReal.rpow_le_rpow hcast_le hp_pos.le
    calc ‖brownianRunningMax W T ω‖ₑ ^ p
        ≤ (brownianRunningMaxENN W T ω) ^ p := ENNReal.rpow_le_rpow hrm_le hp_pos.le
      _ ≤ (d : ℝ≥0∞) ^ p * ∑ i : Fin d,
            (⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W q.1 ω i|) ^ p := hpow_le
      _ ≤ ENNReal.ofReal ((max (d : ℝ) 1) ^ p) * ∑ i : Fin d,
            (⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W q.1 ω i|) ^ p :=
          mul_le_mul_of_nonneg_right hd_le zero_le
  have hsum_int : ∫⁻ ω, ∑ i : Fin d,
        (⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W q.1 ω i|) ^ p ∂P =
      ∑ i : Fin d, ∫⁻ ω,
        (⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W q.1 ω i|) ^ p ∂P :=
    lintegral_finsetSum Finset.univ fun i _ ↦ measurable_coordSupPow hW.measurable_eval T p i
  have hconst_int : ∫⁻ ω, ENNReal.ofReal ((max (d : ℝ) 1) ^ p) * ∑ i : Fin d,
        (⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W q.1 ω i|) ^ p ∂P =
      ENNReal.ofReal ((max (d : ℝ) 1) ^ p) * ∑ i : Fin d, ∫⁻ ω,
        (⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W q.1 ω i|) ^ p ∂P := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hsum_int]
  have hfin : ∑ i : Fin d, ∫⁻ ω,
        (⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W q.1 ω i|) ^ p ∂P < ∞ :=
    ENNReal.sum_lt_top.mpr fun i _ ↦ lintegral_iSup_coord_pow_lt_top hW hT hp i
  have h_int_lt_top : ∫⁻ ω, ‖brownianRunningMax W T ω‖ₑ ^ p ∂P < ∞ := by
    calc ∫⁻ ω, ‖brownianRunningMax W T ω‖ₑ ^ p ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal ((max (d : ℝ) 1) ^ p) * ∑ i : Fin d,
            (⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W q.1 ω i|) ^ p ∂P :=
          lintegral_mono hle_sum
      _ = ENNReal.ofReal ((max (d : ℝ) 1) ^ p) * ∑ i : Fin d, ∫⁻ ω,
            (⨆ q : {q : ℚ // (q : ℝ) ∈ Icc 0 T}, ENNReal.ofReal |W q.1 ω i|) ^ p ∂P := hconst_int
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) h_int_lt_top.ne

end RunningMaxMoments

section IncrementConditioning

private noncomputable def shiftRiemannWeight (ψ : ℝ → ℝ) (h : ℝ) (N : ℕ) (g : ℝ≥0 → ℝ) : ℝ :=
  (h / (N + 1 : ℝ)) * ∑ k ∈ Finset.range (N + 1),
    ψ ((k : ℝ) * (h / (N + 1 : ℝ))) * g ((k : ℝ) * (h / (N + 1 : ℝ))).toNNReal

private noncomputable def shiftPathInt {d : ℕ} (ψ : ℝ → ℝ) (h : ℝ) (f : ℝ≥0 → Euc d) : Euc d :=
  WithLp.toLp 2 fun i ↦ EReal.toReal (Filter.limsup
    (fun N : ℕ ↦ ((shiftRiemannWeight ψ h N (fun u ↦ f u i) : ℝ) : EReal)) atTop)

private lemma measurable_shiftPathInt {d : ℕ} (ψ : ℝ → ℝ) (h : ℝ) :
    Measurable (shiftPathInt (d := d) ψ h) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ ?_)
  refine measurable_ereal_toReal.comp (Measurable.limsup fun N ↦ ?_)
  refine measurable_coe_real_ereal.comp
    (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ?_))
  refine measurable_const.mul ?_
  exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (measurable_pi_apply _)

private lemma shiftPathInt_eq_integral {d : ℕ} {ψ : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hψ : ContinuousOn ψ (Icc 0 h)) {w : ℝ → Euc d} (hw : Continuous w) (s : ℝ) :
    shiftPathInt ψ h (fun u : ℝ≥0 ↦ w (s + u) - w s) =
      ∫ u in (0 : ℝ)..h, ψ u • (w (s + u) - w s) := by
  ext i
  have hw_cont : ContinuousOn (fun u ↦ w (s + u) i - w s i) (Icc 0 h) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      ((hw.comp (continuous_const.add continuous_id)).sub continuous_const)).continuousOn
  have hprod : ContinuousOn (fun u ↦ ψ u * (w (s + u) i - w s i)) (Icc 0 h) := hψ.mul hw_cont
  have htend := tendsto_riemannSum_integral hh hprod
  have hseq : (fun N : ℕ ↦ shiftRiemannWeight ψ h N (fun u ↦ (w (s + u) - w s) i)) =
      fun N : ℕ ↦ ((h - 0) / (N + 1 : ℝ)) • ∑ k ∈ Finset.range (N + 1),
        (fun u ↦ ψ u * (w (s + u) i - w s i)) (0 + (k : ℝ) * ((h - 0) / (N + 1 : ℝ))) := by
    ext N
    simp only [shiftRiemannWeight, sub_zero, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnn : 0 ≤ (k : ℝ) * (h / (N + 1 : ℝ)) := by positivity
    simp [Real.coe_toNNReal _ hnn]
  have hlim_ereal : Tendsto
      (fun N : ℕ ↦ ((shiftRiemannWeight ψ h N (fun u ↦ (w (s + u) - w s) i) : ℝ) : EReal)) atTop
      (𝓝 ((∫ u in (0 : ℝ)..h, ψ u * (w (s + u) i - w s i) : ℝ) : EReal)) :=
    (EReal.continuous_coe_iff.2 continuous_id |>.tendsto _).comp (hseq ▸ htend)
  have hL_eval : shiftPathInt ψ h (fun u : ℝ≥0 ↦ w (s + u) - w s) i =
      ∫ u in (0 : ℝ)..h, ψ u * (w (s + u) i - w s i) := by
    change EReal.toReal (Filter.limsup
      (fun N : ℕ ↦ ((shiftRiemannWeight ψ h N (fun u ↦ (w (s + u) - w s) i) : ℝ) : EReal))
      atTop) = _
    rw [hlim_ereal.limsup_eq, EReal.toReal_coe]
  let Li : Euc d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
  have hcont_vec : ContinuousOn (fun u ↦ ψ u • (w (s + u) - w s)) (Icc 0 h) :=
    hψ.smul ((hw.comp (continuous_const.add continuous_id)).sub continuous_const).continuousOn
  have hLi_int := Li.intervalIntegral_comp_comm
    (hcont_vec.intervalIntegrable_of_Icc (μ := volume) hh.le)
  have hR_eval : (∫ u in (0 : ℝ)..h, ψ u • (w (s + u) - w s)) i =
      ∫ u in (0 : ℝ)..h, ψ u * (w (s + u) i - w s i) := by
    change Li (∫ u in (0 : ℝ)..h, ψ u • (w (s + u) - w s)) = _
    rw [← hLi_int]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp [Li, smul_eq_mul]
  exact hL_eval.trans hR_eval.symm

lemma IsFilteredBrownianVec.condExp_of_indep_shift {d : ℕ} {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) (s : ℝ≥0)
    {g : (ℝ≥0 → Euc d) → E} (hg : Measurable g) :
    P[fun ω ↦ g (fun u : ℝ≥0 ↦ W ((s + u : ℝ≥0) : ℝ) ω - W s ω) | ℱ s] =ᵐ[P]
      fun _ ↦ ∫ ω', g (fun u : ℝ≥0 ↦ W ((s + u : ℝ≥0) : ℝ) ω' - W s ω') ∂P := by
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let shift : Ω → (ℝ≥0 → Euc d) := fun ω u ↦ W ((s + u : ℝ≥0) : ℝ) ω - W s ω
  have hshift_m : Measurable shift := Measurable.of_eval fun u ↦
    (hW.measurable_eval _).sub (hW.measurable_eval _)
  let m₁ := MeasurableSpace.comap (fun ω ↦ g (shift ω)) inferInstance
  have hm₁ : m₁ ≤ mΩ := (hg.comp hshift_m).comap_le
  have hsm₁ : StronglyMeasurable[m₁] (fun ω ↦ g (shift ω)) :=
    (comap_measurable (fun ω ↦ g (shift ω))).stronglyMeasurable
  exact condExp_indep_eq hm₁ (ℱ.le s) hsm₁ (hW.indep_comp_shift s hg)

lemma IsFilteredBrownianVec.condLpNorm_of_indep_shift {d : ℕ} {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) (s : ℝ≥0) {p : ℝ}
    {g : (ℝ≥0 → Euc d) → E} (hg : Measurable g) :
    condLpNorm P (ℱ s) p (fun ω ↦ g (fun u : ℝ≥0 ↦ W ((s + u : ℝ≥0) : ℝ) ω - W s ω)) =ᵐ[P]
      fun _ ↦ lpNorm P p (fun ω ↦ g (fun u : ℝ≥0 ↦ W ((s + u : ℝ≥0) : ℝ) ω - W s ω)) := by
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let gNorm : (ℝ≥0 → Euc d) → ℝ := fun f ↦ ‖g f‖ ^ p
  have hgNorm_m : Measurable gNorm := (hg.norm).pow_const p
  have hce := hW.condExp_of_indep_shift s hgNorm_m
  filter_upwards [hce] with ω hω
  change (max 0 (P[fun ω' ↦ ‖g (fun u : ℝ≥0 ↦ W ((s + u : ℝ≥0) : ℝ) ω' - W s ω')‖ ^ p |
    ℱ s] ω)) ^ (1 / p) =
    (∫ ω', ‖g (fun u : ℝ≥0 ↦ W ((s + u : ℝ≥0) : ℝ) ω' - W s ω')‖ ^ p ∂P) ^ (1 / p)
  rw [hω, max_eq_right (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]

private lemma brownianH_eq_shiftPathInt {d : ℕ} {w : ℝ → Euc d} (hw : Continuous w) {s t : ℝ}
    (hst : s < t) :
    brownianH w s t =
      (t - s)⁻¹ • shiftPathInt (fun _ ↦ 1) (t - s) (fun u : ℝ≥0 ↦ w (s + u) - w s) -
        (1 / 2 : ℝ) • (w t - w s) := by
  have hh : 0 < t - s := sub_pos.mpr hst
  rw [shiftPathInt_eq_integral hh continuousOn_const hw s, brownianH_def]
  have heq : ∫ r in s..t, (w r - w s) - ((r - s) / (t - s)) • (w t - w s) =
      (∫ u in (0 : ℝ)..(t - s), w (s + u) - w s) - ((t - s) / 2) • (w t - w s) := by
    have hcont1 : Continuous (fun r ↦ w r - w s) := hw.sub continuous_const
    have hcont2 : Continuous (fun r ↦ ((r - s) / (t - s)) • (w t - w s)) :=
      ((continuous_id.sub continuous_const).div_const _).smul continuous_const
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable s t)
      (hcont2.intervalIntegrable s t)]
    congr 1
    · have hsh := intervalIntegral.integral_comp_add_left (fun r ↦ w r - w s) s
        (a := 0) (b := t - s)
      simpa using hsh.symm
    · rw [intervalIntegral.integral_smul_const]
      have hlin : ∫ r in s..t, (r - s) / (t - s) = (t - s) / 2 := by
        have hid := intervalIntegral.integral_comp_sub_right (fun x ↦ x / (t - s)) s
          (a := s) (b := t)
        simp only [sub_self] at hid
        rw [hid, intervalIntegral.integral_div, integral_id]
        field_simp [hh.ne']
        ring
      rw [hlin]
  have hhalf : (t - s)⁻¹ * ((t - s) / 2) = 1 / 2 := by field_simp [hh.ne']
  simp only [one_div, one_smul]
  rw [heq, smul_sub, smul_smul, hhalf]
  simp only [one_div]

private lemma brownianK_eq_shiftPathInt {d : ℕ} {w : ℝ → Euc d} (hw : Continuous w) {s t : ℝ}
    (hst : s < t) :
    brownianK w s t =
      ((t - s) ^ 2)⁻¹ • shiftPathInt (fun u ↦ (t - s) / 2 - u) (t - s)
          (fun u : ℝ≥0 ↦ w (s + u) - w s) +
        (1 / 12 : ℝ) • (w t - w s) := by
  have hh : 0 < t - s := sub_pos.mpr hst
  have hpsi : ContinuousOn (fun u : ℝ ↦ (t - s) / 2 - u) (Icc 0 (t - s)) := by fun_prop
  rw [shiftPathInt_eq_integral hh hpsi hw s, brownianK_def]
  have heq : ∫ r in s..t, ((1 / 2 : ℝ) * (t - s) - (r - s)) •
        ((w r - w s) - ((r - s) / (t - s)) • (w t - w s)) =
      (∫ u in (0 : ℝ)..(t - s), ((t - s) / 2 - u) • (w (s + u) - w s)) +
        ((1 / 12 : ℝ) * (t - s) ^ 2) • (w t - w s) := by
    have hcont1 : Continuous (fun r ↦ ((t - s) / 2 - (r - s)) • (w r - w s)) :=
      (continuous_const.sub (continuous_id.sub continuous_const)).smul (hw.sub continuous_const)
    have hcont2 : Continuous (fun r ↦
        (((1 / 2 : ℝ) * (t - s) - (r - s)) * ((r - s) / (t - s))) • (w t - w s)) := by
      fun_prop
    have hcoef : (1 / 2 : ℝ) * (t - s) = (t - s) / 2 := by ring
    have hpt : (fun r ↦ ((1 / 2 : ℝ) * (t - s) - (r - s)) •
          ((w r - w s) - ((r - s) / (t - s)) • (w t - w s))) =
        fun r ↦ ((t - s) / 2 - (r - s)) • (w r - w s) -
          (((1 / 2 : ℝ) * (t - s) - (r - s)) * ((r - s) / (t - s))) • (w t - w s) := by
      ext r; rw [smul_sub, smul_smul, hcoef]
    rw [hpt, intervalIntegral.integral_sub (hcont1.intervalIntegrable s t)
      (hcont2.intervalIntegrable s t), sub_eq_add_neg]
    congr 1
    · have hsh := intervalIntegral.integral_comp_add_left
          (fun r ↦ ((t - s) / 2 - (r - s)) • (w r - w s)) s (a := 0) (b := t - s)
      simpa [add_sub_cancel_left] using hsh.symm
    · rw [intervalIntegral.integral_smul_const, ← neg_smul]
      congr 1
      have hid := intervalIntegral.integral_comp_sub_right
        (fun u ↦ ((1 / 2 : ℝ) * (t - s) - u) * (u / (t - s))) s (a := s) (b := t)
      simp only [sub_self] at hid
      rw [hid]
      have hpoly : ∫ u in (0 : ℝ)..(t - s), ((1 / 2 : ℝ) * (t - s) - u) * (u / (t - s)) =
          -((1 / 12 : ℝ) * (t - s) ^ 2) := by
        have hderiv : ∀ u ∈ uIcc (0 : ℝ) (t - s),
            HasDerivAt (fun x ↦ (1 / 4 : ℝ) * x ^ 2 - (1 / (3 * (t - s))) * x ^ 3)
              (((1 / 2 : ℝ) * (t - s) - u) * (u / (t - s))) u := fun u _ ↦ by
          have d2 := (hasDerivAt_pow 2 u).const_mul (1 / 4 : ℝ)
          have d3 := (hasDerivAt_pow 3 u).const_mul (1 / (3 * (t - s)))
          convert d2.sub d3 using 1
          field_simp [hh.ne']; ring
        have hi_poly : Continuous (fun u ↦ ((1 / 2 : ℝ) * (t - s) - u) * (u / (t - s))) := by
          fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hi_poly.intervalIntegrable 0 (t - s))]
        field_simp [hh.ne']; ring
      rw [hpoly, neg_neg]
  have hinv : ((t - s) ^ 2)⁻¹ * ((1 / 12 : ℝ) * (t - s) ^ 2) = 1 / 12 := by
    field_simp [hh.ne']
  rw [one_div, heq, smul_add, smul_smul, hinv]

lemma IsFilteredBrownianVec.indep_brownianH {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ brownianH (fun r ↦ W r ω) s t) inferInstance)
      (ℱ s.toNNReal) P := by
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp only [brownianH_self, MeasurableSpace.comap_const]; exact indep_bot_left _
  · let g : (ℝ≥0 → Euc d) → Euc d := fun f ↦
      (t - s)⁻¹ • shiftPathInt (fun _ ↦ 1) (t - s) f - (1 / 2 : ℝ) • f (t - s).toNNReal
    have hg : Measurable g :=
      ((measurable_shiftPathInt (fun _ ↦ 1) (t - s)).const_smul (t - s)⁻¹).sub
        ((measurable_pi_apply (t - s).toNNReal).const_smul (1 / 2 : ℝ))
    have heq : (fun ω ↦ brownianH (fun r ↦ W r ω) s t) =
        fun ω ↦ g (fun u : ℝ≥0 ↦ W ((s.toNNReal + u : ℝ≥0) : ℝ) ω - W s.toNNReal ω) := by
      ext ω
      rw [brownianH_eq_shiftPathInt (hW.continuous_path ω) hlt]
      have hsc : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs
      have htc : ((t - s).toNNReal : ℝ) = t - s := Real.coe_toNNReal (t - s) (sub_nonneg.2 hlt.le)
      have hadd : s + (t - s) = t := by ring
      simp only [g, NNReal.coe_add, hsc, htc, hadd]
    rw [heq]
    exact hW.indep_comp_shift s.toNNReal hg

lemma IsFilteredBrownianVec.indep_brownianK {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ brownianK (fun r ↦ W r ω) s t) inferInstance)
      (ℱ s.toNNReal) P := by
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp only [brownianK_self, MeasurableSpace.comap_const]; exact indep_bot_left _
  · let g : (ℝ≥0 → Euc d) → Euc d := fun f ↦
      ((t - s) ^ 2)⁻¹ • shiftPathInt (fun u ↦ (t - s) / 2 - u) (t - s) f +
        (1 / 12 : ℝ) • f (t - s).toNNReal
    have hg : Measurable g :=
      ((measurable_shiftPathInt (fun u ↦ (t - s) / 2 - u) (t - s)).const_smul
          ((t - s) ^ 2)⁻¹).add ((measurable_pi_apply (t - s).toNNReal).const_smul (1 / 12 : ℝ))
    have heq : (fun ω ↦ brownianK (fun r ↦ W r ω) s t) =
        fun ω ↦ g (fun u : ℝ≥0 ↦ W ((s.toNNReal + u : ℝ≥0) : ℝ) ω - W s.toNNReal ω) := by
      ext ω
      rw [brownianK_eq_shiftPathInt (hW.continuous_path ω) hlt]
      have hsc : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs
      have htc : ((t - s).toNNReal : ℝ) = t - s := Real.coe_toNNReal (t - s) (sub_nonneg.2 hlt.le)
      have hadd : s + (t - s) = t := by ring
      simp only [g, NNReal.coe_add, hsc, htc, hadd]
    rw [heq]
    exact hW.indep_comp_shift s.toNNReal hg

private noncomputable def shiftedBridgeShiftFun {d : ℕ} (s t r : ℝ) (f : ℝ≥0 → Euc d) : Euc d :=
  (f (r - s).toNNReal - ((r - s) / (t - s)) • f (t - s).toNNReal) +
    ((12 : ℝ) * ((r - s) / (t - s))) •
      (((t - s) ^ 2)⁻¹ • shiftPathInt (fun u ↦ (t - s) / 2 - u) (t - s) f +
        (1 / 12 : ℝ) • f (t - s).toNNReal)

private lemma measurable_shiftedBridgeShiftFun {d : ℕ} (s t r : ℝ) :
    Measurable (shiftedBridgeShiftFun (d := d) s t r) := by
  have hm1 : Measurable (fun f : ℝ≥0 → Euc d ↦
      f (r - s).toNNReal - ((r - s) / (t - s)) • f (t - s).toNNReal) :=
    (measurable_pi_apply (r - s).toNNReal).sub
      ((measurable_pi_apply (t - s).toNNReal).const_smul ((r - s) / (t - s)))
  have hm2 : Measurable (fun f : ℝ≥0 → Euc d ↦
      ((t - s) ^ 2)⁻¹ • shiftPathInt (fun u ↦ (t - s) / 2 - u) (t - s) f +
        (1 / 12 : ℝ) • f (t - s).toNNReal) :=
    ((measurable_shiftPathInt (fun u ↦ (t - s) / 2 - u) (t - s)).const_smul
      ((t - s) ^ 2)⁻¹).add ((measurable_pi_apply (t - s).toNNReal).const_smul (1 / 12 : ℝ))
  exact hm1.add (hm2.const_smul ((12 : ℝ) * ((r - s) / (t - s))))

private lemma shiftedBrownianBridge_eq_shiftFun {d : ℕ} {w : ℝ → Euc d} (hw : Continuous w)
    {s t r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (_hrt : r ≤ t) (hlt : s < t) :
    shiftedBrownianBridge w s t r =
      shiftedBridgeShiftFun s t r
        (fun u : ℝ≥0 ↦ w ((s.toNNReal + u : ℝ≥0) : ℝ) - w s.toNNReal) := by
  rw [shiftedBrownianBridge_def, brownianBridgePiecewise_def, brownianK_eq_shiftPathInt hw hlt]
  have hsc : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs
  have hrc : ((r - s).toNNReal : ℝ) = r - s := Real.coe_toNNReal (r - s) (sub_nonneg.2 hsr)
  have htc : ((t - s).toNNReal : ℝ) = t - s := Real.coe_toNNReal (t - s) (sub_nonneg.2 hlt.le)
  have har : s + (r - s) = r := by ring
  have hat : s + (t - s) = t := by ring
  simp only [shiftedBridgeShiftFun, NNReal.coe_add, hsc, hrc, htc, har, hat]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma IsFilteredBrownianVec.indep_shiftedBrownianBridge {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {s t r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) :
    Indep
      (MeasurableSpace.comap (fun ω ↦ shiftedBrownianBridge (fun u ↦ W u ω) s t r) inferInstance)
      (ℱ s.toNNReal) P := by
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  rcases eq_or_lt_of_le (hsr.trans hrt) with rfl | hlt
  · have hsr' : r = s := le_antisymm hrt hsr
    subst hsr'
    simp only [shiftedBrownianBridge_self_left, MeasurableSpace.comap_const]
    exact indep_bot_left _
  · have heq : (fun ω ↦ shiftedBrownianBridge (fun u ↦ W u ω) s t r) =
        fun ω ↦ shiftedBridgeShiftFun s t r
          (fun u : ℝ≥0 ↦ W ((s.toNNReal + u : ℝ≥0) : ℝ) ω - W s.toNNReal ω) := by
      funext ω
      exact shiftedBrownianBridge_eq_shiftFun (hW.continuous_path ω) hs hsr hrt hlt
    rw [heq]
    exact hW.indep_comp_shift s.toNNReal (measurable_shiftedBridgeShiftFun s t r)

lemma IsFilteredBrownianVec.condLpNorm_brownianH_add_K_eq {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {p : ℝ} (hp : 0 < p) :
    condLpNorm P (ℱ s.toNNReal) p
        (fun ω ↦ brownianH (fun r ↦ W r ω) s t + (6 : ℝ) • brownianK (fun r ↦ W r ω) s t) =ᵐ[P]
      fun _ ↦ lpNorm P p
        (fun ω ↦ brownianH (fun r ↦ W r ω) s t + (6 : ℝ) • brownianK (fun r ↦ W r ω) s t) := by
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp only [brownianH_self, brownianK_self, smul_zero, add_zero, lpNorm_zero P hp]
    exact condLpNorm_const_of_stronglyMeasurable (ℱ.le _) hp stronglyMeasurable_const
      (integrable_const _) |>.trans (ae_of_all P fun _ ↦ norm_zero)
  · let g : (ℝ≥0 → Euc d) → Euc d := fun f ↦
      ((t - s)⁻¹ • shiftPathInt (fun _ ↦ 1) (t - s) f - (1 / 2 : ℝ) • f (t - s).toNNReal) +
        (6 : ℝ) • (((t - s) ^ 2)⁻¹ • shiftPathInt (fun u ↦ (t - s) / 2 - u) (t - s) f +
          (1 / 12 : ℝ) • f (t - s).toNNReal)
    have hg : Measurable g :=
      (((measurable_shiftPathInt (fun _ ↦ 1) (t - s)).const_smul (t - s)⁻¹).sub
        ((measurable_pi_apply (t - s).toNNReal).const_smul (1 / 2 : ℝ))).add
        ((((measurable_shiftPathInt (fun u ↦ (t - s) / 2 - u) (t - s)).const_smul
            ((t - s) ^ 2)⁻¹).add
          ((measurable_pi_apply (t - s).toNNReal).const_smul (1 / 12 : ℝ))).const_smul (6 : ℝ))
    have heq :
        (fun ω ↦ brownianH (fun r ↦ W r ω) s t + (6 : ℝ) • brownianK (fun r ↦ W r ω) s t) =
        fun ω ↦ g (fun u : ℝ≥0 ↦ W ((s.toNNReal + u : ℝ≥0) : ℝ) ω - W s.toNNReal ω) := by
      ext ω
      rw [brownianH_eq_shiftPathInt (hW.continuous_path ω) hlt,
        brownianK_eq_shiftPathInt (hW.continuous_path ω) hlt]
      have hsc : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs
      have htc : ((t - s).toNNReal : ℝ) = t - s := Real.coe_toNNReal (t - s) (sub_nonneg.2 hlt.le)
      have hat : s + (t - s) = t := by ring
      simp only [g, NNReal.coe_add, hsc, htc, hat]
    rw [heq]
    exact hW.condLpNorm_of_indep_shift s.toNNReal hg

lemma IsFilteredBrownianVec.condLpNorm_shiftedBrownianBridge_eq {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {s t r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t)
    {p : ℝ} (hp : 0 < p) :
    condLpNorm P (ℱ s.toNNReal) p (fun ω ↦ shiftedBrownianBridge (fun u ↦ W u ω) s t r) =ᵐ[P]
      fun _ ↦ lpNorm P p (fun ω ↦ shiftedBrownianBridge (fun u ↦ W u ω) s t r) := by
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  rcases eq_or_lt_of_le (hsr.trans hrt) with rfl | hlt
  · have hsr' : r = s := le_antisymm hrt hsr
    subst hsr'
    simp only [shiftedBrownianBridge_self_left, lpNorm_zero P hp]
    exact condLpNorm_const_of_stronglyMeasurable (ℱ.le _) hp stronglyMeasurable_const
      (integrable_const _) |>.trans (ae_of_all P fun _ ↦ norm_zero)
  · have heq : (fun ω ↦ shiftedBrownianBridge (fun u ↦ W u ω) s t r) =
        fun ω ↦ shiftedBridgeShiftFun s t r
          (fun u : ℝ≥0 ↦ W ((s.toNNReal + u : ℝ≥0) : ℝ) ω - W s.toNNReal ω) := by
      funext ω
      exact shiftedBrownianBridge_eq_shiftFun (hW.continuous_path ω) hs hsr hrt hlt
    rw [heq]
    exact hW.condLpNorm_of_indep_shift s.toNNReal (measurable_shiftedBridgeShiftFun s t r)

end IncrementConditioning

end Papers.arxiv_2101_03446
