module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Ju, Tianshi Chen, Biqiang Mu, Lennart
   Ljung, "Tutorial on Asymptotic Properties of Regularized Least Squares Estimator for Finite
   Impulse Response Model", arXiv:2112.10319, https://arxiv.org/abs/2112.10319. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yue Ju, Tianshi Chen, Biqiang Mu, and
Lennart Ljung, "A Tutorial on Asymptotic Properties of Regularized Least Squares Estimator
for Finite Impulse Response Model", arXiv:2112.10319 (v2), https://arxiv.org/abs/2112.10319.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2112_10319.FilteredWhiteNoise
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Input-Noise Independence Coupling and Pairwise-vs-Joint Sharpness

This module formalizes the global product-space independence coupling between the input/innovation
process and the measurement noise on $(\Omega \times \Omega, P \otimes P)$, together with the
sharpness counterexample separating pairwise coordinate independence from mutual vector
independence in Assumption 3 of `arXiv:2112.10319v2`.

## Main declarations

- `FIRLeastSquares.prodInputLift`, `FIRLeastSquares.prodNoiseLift`,
  `FIRLeastSquares.indepFun_prodInputLift_prodNoiseLift`,
  `FIRLeastSquares.isIndependentFIRInputNoise_prod`,
  `FIRLeastSquares.IsFIRInputProcess.prodLift`, `FIRLeastSquares.IsFIRNoiseProcess.prodLift`,
  `FIRLeastSquares.HasBoundedEighthMoments.prodLift`,
  `FIRLeastSquares.HasBoundedSixteenthMoments.prodLift`:
  global product-space lifts and preservation of all standing FIR assumptions under $P \otimes P$.
- `FIRLeastSquares.identDistrib_firWindow_prod`,
  `FIRLeastSquares.identDistrib_firDesignNoiseOutput_prod`:
  exact distributional equivalence between finite-horizon windows $(\Phi, V, Y)$ on
  $(\Omega, P)$ and their globally independent lifts on $(\Omega \times \Omega, P \otimes P)$.
- `FIRLeastSquares.exists_pairwise_indep_not_joint_indep_counterexample`:
  sharpness witness separating pairwise coordinate independence from joint input-noise
  independence (`n = 3`).

## Source correspondence

- Section II, Assumption 3 (`\label{asp:independence between input and noise}`, line 242):
  `prodInputLift`, `prodNoiseLift`, `indepFun_prodInputLift_prodNoiseLift`,
  `isIndependentFIRInputNoise_prod`, `IsFIRInputProcess.prodLift`, `IsFIRNoiseProcess.prodLift`,
  `HasBoundedEighthMoments.prodLift`, `HasBoundedSixteenthMoments.prodLift`,
  `identDistrib_firWindow_prod`, `identDistrib_firDesignNoiseOutput_prod`,
  `exists_pairwise_indep_not_joint_indep_counterexample`.

## Formalization Notes

1. **Section II, Assumption 3 (`\label{asp:independence between input and noise}`, line 242)**:
   The parenthetical clause writes `"which means that for i = 1 - n, ..., N - 1 and
   j = 1, ..., N, u(i) and v(j) are independent"`, which clarifies that mutual independence of
   the finite vectors $\{u(t)\}_{t=1-n}^{N-1}$ and $\{v(t)\}_{t=1}^N$ is strictly stronger than
   pairwise coordinate independence (`exists_pairwise_indep_not_joint_indep_counterexample`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2112_10319.FIRLeastSquares

/-! ### 1. Product-space global-independence coupling -/

section CouplingAndSharpness

/-- Product-space lift of a process onto the first coordinate of $\Omega \times \Omega$. -/
def prodInputLift {Ω : Type*} (x : ℤ → Ω → ℝ) (t : ℤ) (p : Ω × Ω) : ℝ :=
  x t p.1

lemma prodInputLift_def {Ω : Type*} (x : ℤ → Ω → ℝ) :
    prodInputLift x = fun t p ↦ x t p.1 := rfl

@[simp, grind =]
lemma prodInputLift_apply {Ω : Type*} (x : ℤ → Ω → ℝ) (t : ℤ) (p : Ω × Ω) :
    prodInputLift x t p = x t p.1 := rfl

/-- Product-space lift of a process onto the second coordinate of $\Omega \times \Omega$. -/
def prodNoiseLift {Ω : Type*} (v : ℤ → Ω → ℝ) (t : ℤ) (p : Ω × Ω) : ℝ :=
  v t p.2

lemma prodNoiseLift_def {Ω : Type*} (v : ℤ → Ω → ℝ) :
    prodNoiseLift v = fun t p ↦ v t p.2 := rfl

@[simp, grind =]
lemma prodNoiseLift_apply {Ω : Type*} (v : ℤ → Ω → ℝ) (t : ℤ) (p : Ω × Ω) :
    prodNoiseLift v t p = v t p.2 := rfl

private lemma iIndepFun_comp_measurePreserving {Ω Ω' ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {P' : Measure Ω'} {f : ∀ i, Ω' → β i} {π : Ω → Ω'}
    (hπ : MeasurePreserving π P P') (hf : ∀ i, AEMeasurable (f i) P')
    (hind : iIndepFun f P') :
    iIndepFun (fun i ω ↦ f i (π ω)) P := by
  have hmk : iIndepFun (fun i ↦ (hf i).mk (f i)) P' :=
    hind.congr fun i ↦ (hf i).ae_eq_mk
  have hcomp : iIndepFun (fun i ω ↦ (hf i).mk (f i) (π ω)) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hmk ⊢
    intro S sets hsets
    have hpre_inter : (⋂ i ∈ S, (fun ω ↦ (hf i).mk (f i) (π ω)) ⁻¹' sets i) =
        π ⁻¹' (⋂ i ∈ S, (hf i).mk (f i) ⁻¹' sets i) := by
      ext ω; simp
    have hmeas_inter : MeasurableSet (⋂ i ∈ S, (hf i).mk (f i) ⁻¹' sets i) :=
      MeasurableSet.biInter S.countable_toSet fun i hi ↦
        (hf i).measurable_mk (hsets i hi)
    rw [hpre_inter, hπ.measure_preimage hmeas_inter.nullMeasurableSet, hmk S hsets]
    exact Finset.prod_congr rfl fun i hi ↦
      (hπ.measure_preimage ((hf i).measurable_mk (hsets i hi)).nullMeasurableSet).symm
  refine hcomp.congr fun i ↦ ?_
  have hf' : AEMeasurable (f i) (Measure.map π P) := by rw [hπ.map_eq]; exact hf i
  exact (ae_eq_comp hπ.measurable.aemeasurable (by rw [hπ.map_eq]; exact (hf i).ae_eq_mk)).symm

private lemma identDistrib_comp_fst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : Type*} [MeasurableSpace γ] {f : Ω → γ}
    (hf : AEMeasurable f P) :
    IdentDistrib (fun p : Ω × Ω ↦ f p.1) f (P.prod P) P := by
  have hπ : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  have hf' : AEMeasurable f (Measure.map Prod.fst (P.prod P)) := by
    rw [hπ.map_eq]; exact hf
  refine ⟨hf'.comp_measurable measurable_fst, hf, ?_⟩
  rw [← Function.comp_def, ← AEMeasurable.map_map_of_aemeasurable hf'
    measurable_fst.aemeasurable, hπ.map_eq]

private lemma identDistrib_comp_snd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : Type*} [MeasurableSpace γ] {f : Ω → γ}
    (hf : AEMeasurable f P) :
    IdentDistrib (fun p : Ω × Ω ↦ f p.2) f (P.prod P) P := by
  have hπ : MeasurePreserving Prod.snd (P.prod P) P := measurePreserving_snd
  have hf' : AEMeasurable f (Measure.map Prod.snd (P.prod P)) := by
    rw [hπ.map_eq]; exact hf
  refine ⟨hf'.comp_measurable measurable_snd, hf, ?_⟩
  rw [← Function.comp_def, ← AEMeasurable.map_map_of_aemeasurable hf'
    measurable_snd.aemeasurable, hπ.map_eq]

/-- Global independence on $\Omega \times \Omega$: the entire lifted input and innovation
processes $(\tilde{e}, \tilde{u})$ on the first coordinate are independent of the entire lifted
noise process $\tilde{v}$ on the second coordinate under $P \otimes P$. -/
theorem indepFun_prodInputLift_prodNoiseLift {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e u v : ℤ → Ω → ℝ}
    (he : ∀ t : ℤ, AEMeasurable (e t) P) (hu : ∀ t : ℤ, AEMeasurable (u t) P)
    (hv : ∀ t : ℤ, AEMeasurable (v t) P) :
    IndepFun (fun p : Ω × Ω ↦ (fun t : ℤ ↦ prodInputLift e t p, fun t : ℤ ↦ prodInputLift u t p))
      (fun p : Ω × Ω ↦ fun t : ℤ ↦ prodNoiseLift v t p) (P.prod P) :=
  indepFun_prod₀ ((AEMeasurable.of_eval he).prodMk (AEMeasurable.of_eval hu))
    (AEMeasurable.of_eval hv)

/-- Under `P.prod P`, the lifted processes `prodInputLift u` and `prodNoiseLift v` satisfy
`IsIndependentFIRInputNoise n` for every model order $n$. -/
theorem isIndependentFIRInputNoise_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) {u v : ℤ → Ω → ℝ}
    (hu : ∀ t : ℤ, AEMeasurable (u t) P) (hv : ∀ t : ℤ, AEMeasurable (v t) P) :
    IsIndependentFIRInputNoise n (prodInputLift u) (prodNoiseLift v) (P.prod P) := fun N ↦
  indepFun_prod₀ (AEMeasurable.of_eval fun (i : Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1)) ↦ hu i.1)
    (AEMeasurable.of_eval fun (j : Set.Icc (1 : ℤ) (N : ℤ)) ↦ hv j.1)

/-- Lifting an `IsFIRInputProcess` to the first coordinate of $(\Omega \times \Omega, P \otimes P)$
preserves `IsFIRInputProcess`. -/
theorem IsFIRInputProcess.prodLift {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {h : ℕ → ℝ}
    {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    IsFIRInputProcess n h (prodInputLift e) (prodInputLift u) σ_e_sq (P.prod P) := by
  have hπ : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  have hid : ∀ t : ℤ, IdentDistrib (prodInputLift e t) (e t) (P.prod P) P := fun t ↦
    identDistrib_comp_fst (hu.aemeasurable_innov t)
  obtain ⟨δ, hδ, C, hC, hmom⟩ := hu.bounded_moment_four_add
  refine
    { summable_abs_filter := hu.summable_abs_filter
      input_eq := fun t p ↦ hu.input_eq t p.1
      indep_innov := iIndepFun_comp_measurePreserving (π := Prod.fst) hπ
        hu.aemeasurable_innov hu.indep_innov
      identDistrib_innov := fun t ↦ ((hid t).trans (hu.identDistrib_innov t)).trans (hid 0).symm
      aemeasurable_innov := fun t ↦ (hid t).aemeasurable_fst
      mean_zero_innov := fun t ↦ by rw [(hid t).integral_eq, hu.mean_zero_innov t]
      sigma_pos := hu.sigma_pos
      sq_integral_innov := fun t ↦ by rw [(hid t).sq.integral_eq, hu.sq_integral_innov t]
      bounded_moment_four_add := ⟨δ, hδ, C, hC, fun t ↦ by
        refine ⟨(hid t).symm.memLp_snd (hmom t).1, ?_⟩
        have habs : IdentDistrib (fun p : Ω × Ω ↦ |prodInputLift e t p| ^ (4 + δ))
            (fun ω : Ω ↦ |e t ω| ^ (4 + δ)) (P.prod P) P :=
          (hid t).comp ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable)
        rw [habs.integral_eq]
        exact (hmom t).2⟩
      posDef_cov := hu.posDef_cov }

/-- Lifting an `IsFIRNoiseProcess` to the second coordinate of
$(\Omega \times \Omega, P \otimes P)$ preserves `IsFIRNoiseProcess`. -/
theorem IsFIRNoiseProcess.prodLift {Ω : Type*} [MeasurableSpace Ω] {v : ℤ → Ω → ℝ}
    {σ_sq : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hv : IsFIRNoiseProcess v σ_sq P) :
    IsFIRNoiseProcess (prodNoiseLift v) σ_sq (P.prod P) := by
  have hπ : MeasurePreserving Prod.snd (P.prod P) P := measurePreserving_snd
  have hid : ∀ t : ℤ, IdentDistrib (prodNoiseLift v t) (v t) (P.prod P) P := fun t ↦
    identDistrib_comp_snd (hv.aemeasurable_noise t)
  obtain ⟨δ, hδ, C, hC, hmom⟩ := hv.bounded_moment_four_add
  refine
    { indep_noise := iIndepFun_comp_measurePreserving (π := Prod.snd) hπ
        hv.aemeasurable_noise hv.indep_noise
      identDistrib_noise := fun t ↦ ((hid t).trans (hv.identDistrib_noise t)).trans (hid 1).symm
      aemeasurable_noise := fun t ↦ (hid t).aemeasurable_fst
      mean_zero_noise := fun t ↦ by rw [(hid t).integral_eq, hv.mean_zero_noise t]
      sigma_pos := hv.sigma_pos
      sq_integral_noise := fun t ↦ by rw [(hid t).sq.integral_eq, hv.sq_integral_noise t]
      bounded_moment_four_add := ⟨δ, hδ, C, hC, fun t ↦ by
        refine ⟨(hid t).symm.memLp_snd (hmom t).1, ?_⟩
        have habs : IdentDistrib (fun p : Ω × Ω ↦ |prodNoiseLift v t p| ^ (4 + δ))
            (fun ω : Ω ↦ |v t ω| ^ (4 + δ)) (P.prod P) P :=
          (hid t).comp ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable)
        rw [habs.integral_eq]
        exact (hmom t).2⟩ }

/-- Lifting `HasBoundedEighthMoments` to $(\Omega \times \Omega, P \otimes P)$ preserves
`HasBoundedEighthMoments`. -/
theorem HasBoundedEighthMoments.prodLift {Ω : Type*} [MeasurableSpace Ω]
    {e v : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h8 : HasBoundedEighthMoments e v P) :
    HasBoundedEighthMoments (prodInputLift e) (prodNoiseLift v) (P.prod P) := by
  obtain ⟨⟨Ce, hCe, he⟩, ⟨Cv, hCv, hv⟩⟩ := h8
  refine ⟨⟨Ce, hCe, fun t ↦ ?_⟩, ⟨Cv, hCv, fun t ↦ ?_⟩⟩
  · have hid := identDistrib_comp_fst (he t).1.aemeasurable
    refine ⟨hid.symm.memLp_snd (he t).1, ?_⟩
    have hpow : IdentDistrib (fun p : Ω × Ω ↦ (prodInputLift e t p) ^ 8)
        (fun ω : Ω ↦ (e t ω) ^ 8) (P.prod P) P := hid.comp (continuous_pow 8).measurable
    rw [hpow.integral_eq]
    exact (he t).2
  · have hid := identDistrib_comp_snd (hv t).1.aemeasurable
    refine ⟨hid.symm.memLp_snd (hv t).1, ?_⟩
    have hpow : IdentDistrib (fun p : Ω × Ω ↦ (prodNoiseLift v t p) ^ 8)
        (fun ω : Ω ↦ (v t ω) ^ 8) (P.prod P) P := hid.comp (continuous_pow 8).measurable
    rw [hpow.integral_eq]
    exact (hv t).2

/-- Lifting `HasBoundedSixteenthMoments` to $(\Omega \times \Omega, P \otimes P)$ preserves
`HasBoundedSixteenthMoments`. -/
theorem HasBoundedSixteenthMoments.prodLift {Ω : Type*} [MeasurableSpace Ω]
    {e v : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h16 : HasBoundedSixteenthMoments e v P) :
    HasBoundedSixteenthMoments (prodInputLift e) (prodNoiseLift v) (P.prod P) := by
  obtain ⟨⟨Ce, hCe, he⟩, ⟨Cv, hCv, hv⟩⟩ := h16
  refine ⟨⟨Ce, hCe, fun t ↦ ?_⟩, ⟨Cv, hCv, fun t ↦ ?_⟩⟩
  · have hid := identDistrib_comp_fst (he t).1.aemeasurable
    refine ⟨hid.symm.memLp_snd (he t).1, ?_⟩
    have hpow : IdentDistrib (fun p : Ω × Ω ↦ (prodInputLift e t p) ^ 16)
        (fun ω : Ω ↦ (e t ω) ^ 16) (P.prod P) P := hid.comp (continuous_pow 16).measurable
    rw [hpow.integral_eq]
    exact (he t).2
  · have hid := identDistrib_comp_snd (hv t).1.aemeasurable
    refine ⟨hid.symm.memLp_snd (hv t).1, ?_⟩
    have hpow : IdentDistrib (fun p : Ω × Ω ↦ (prodNoiseLift v t p) ^ 16)
        (fun ω : Ω ↦ (v t ω) ^ 16) (P.prod P) P := hid.comp (continuous_pow 16).measurable
    rw [hpow.integral_eq]
    exact (hv t).2

/-- **Product-space coupling identity (`identDistrib_firWindow_prod`)**: under
`IsIndependentFIRInputNoise n u v P`, for every sample size $N$, the finite-horizon window
$(\{u(i)\}_{i=1-n}^{N-1}, \{v(j)\}_{j=1}^N)$ on $(\Omega, P)$ has the **exact same joint
distribution** as its globally independent product-space lift on $(\Omega \times \Omega, P \otimes
P)$. Consequently, any distributional or moment property of $(\Phi, V, Y)$ at horizon $N$ may be
evaluated on the globally independent product space. -/
theorem identDistrib_firWindow_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {u v : ℤ → Ω → ℝ}
    (hu : ∀ t : ℤ, AEMeasurable (u t) P) (hv : ∀ t : ℤ, AEMeasurable (v t) P)
    (hind : IsIndependentFIRInputNoise n u v P) (N : ℕ) :
    IdentDistrib
      (fun ω : Ω ↦ (fun i : Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1) ↦ u i ω,
        fun j : Set.Icc (1 : ℤ) (N : ℤ) ↦ v j ω))
      (fun p : Ω × Ω ↦ (fun i : Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1) ↦ prodInputLift u i p,
        fun j : Set.Icc (1 : ℤ) (N : ℤ) ↦ prodNoiseLift v j p))
      P (P.prod P) := by
  let U : Ω → (Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1) → ℝ) := fun ω i ↦ u i ω
  let V : Ω → (Set.Icc (1 : ℤ) (N : ℤ) → ℝ) := fun ω j ↦ v j ω
  have hU : AEMeasurable U P := AEMeasurable.of_eval fun i ↦ hu i.1
  have hV : AEMeasurable V P := AEMeasurable.of_eval fun j ↦ hv j.1
  have hidU := identDistrib_comp_fst hU
  have hidV := identDistrib_comp_snd hV
  refine ⟨hU.prodMk hV, hidU.aemeasurable_fst.prodMk hidV.aemeasurable_fst, ?_⟩
  have h1 : P.map (fun ω ↦ (U ω, V ω)) = (P.map U).prod (P.map V) :=
    (hind N).map_prod_eq_prod_map_map hU hV
  have h2 : (P.prod P).map (fun p : Ω × Ω ↦ (U p.1, V p.2)) =
      ((P.prod P).map (fun p ↦ U p.1)).prod ((P.prod P).map (fun p ↦ V p.2)) :=
    (indepFun_prod₀ hU hV).map_prod_eq_prod_map_map hidU.aemeasurable_fst hidV.aemeasurable_fst
  have h12 : P.map (fun ω ↦ (U ω, V ω)) =
      (P.prod P).map (fun p : Ω × Ω ↦ (U p.1, V p.2)) := by
    rw [h1, h2, hidU.map_eq, hidV.map_eq]
  exact h12

/-- Corollary of `identDistrib_firWindow_prod`: under `IsIndependentFIRInputNoise n u v P`, the
joint law of $(\Phi, V, Y)$ at any horizon $N$ coincides with the joint law of $(\tilde{\Phi},
\tilde{V}, \tilde{Y})$ on $(\Omega \times \Omega, P \otimes P)$. -/
theorem identDistrib_firDesignNoiseOutput_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {u v : ℤ → Ω → ℝ} (θ₀ : Fin n → ℝ)
    (hu : ∀ t : ℤ, AEMeasurable (u t) P) (hv : ∀ t : ℤ, AEMeasurable (v t) P)
    (hind : IsIndependentFIRInputNoise n u v P) (N : ℕ) :
    IdentDistrib
      (fun ω : Ω ↦ ((fun t j ↦ firDesignMatrix n N u ω t j), firNoiseVec N v ω,
        firOutputVec n N u v θ₀ ω))
      (fun p : Ω × Ω ↦ ((fun t j ↦ firDesignMatrix n N (prodInputLift u) p t j),
        firNoiseVec N (prodNoiseLift v) p,
        firOutputVec n N (prodInputLift u) (prodNoiseLift v) θ₀ p))
      P (P.prod P) := by
  let Φ_map : ((Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1) → ℝ) × (Set.Icc (1 : ℤ) (N : ℤ) → ℝ)) →
      (Fin N → Fin n → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) := fun pair ↦
    let M : Matrix (Fin N) (Fin n) ℝ := Matrix.of fun (t : Fin N) (j : Fin n) ↦
      if hneg : ((t : ℤ) - (j : ℤ)) < 0 then 0 else
        if hmem : ((t : ℤ) - (j : ℤ)) ∈ Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1) then
          pair.1 ⟨(t : ℤ) - (j : ℤ), hmem⟩
        else 0
    let Vv : Fin N → ℝ := fun t : Fin N ↦
      pair.2 ⟨(t : ℤ) + 1, ⟨by omega, by have := t.isLt; omega⟩⟩
    ((fun t j ↦ M t j), Vv, M *ᵥ θ₀ + Vv)
  have hΦ_meas : Measurable Φ_map := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · refine Measurable.of_eval fun t ↦ Measurable.of_eval fun j ↦ ?_
      dsimp only [Matrix.of_apply]
      split_ifs
      · exact measurable_const
      · exact (measurable_pi_apply _).comp measurable_fst
      · exact measurable_const
    · exact Measurable.of_eval fun t ↦ (measurable_pi_apply _).comp measurable_snd
    · refine Measurable.add ?_ (Measurable.of_eval fun t ↦
        (measurable_pi_apply _).comp measurable_snd)
      refine Measurable.of_eval fun t ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      dsimp only [Matrix.of_apply]
      split_ifs
      · exact measurable_const
      · exact Measurable.mul_const
          (@measurable_pi_apply (Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1)) (fun _ ↦ ℝ) _ _
            |>.comp measurable_fst) (θ₀ j)
      · exact measurable_const
  have hcomp := (identDistrib_firWindow_prod hu hv hind N).comp hΦ_meas
  rcases eq_or_ne n 0 with rfl | hn0
  · have hleft : (fun ω : Ω ↦ ((fun t j ↦ firDesignMatrix 0 N u ω t j), firNoiseVec N v ω,
        firOutputVec 0 N u v θ₀ ω)) =
        Φ_map ∘ fun ω : Ω ↦ (fun i : Set.Icc (1 - (0 : ℤ)) ((N : ℤ) - 1) ↦ u i ω,
          fun j : Set.Icc (1 : ℤ) (N : ℤ) ↦ v j ω) := by
      ext ω
      · exact Fin.elim0 ‹_›
      · simp [Φ_map, firNoiseVec_apply]
      · simp [Φ_map, firOutputVec_apply, firNoiseVec_apply, Matrix.mulVec, dotProduct]
    have hright : (fun p : Ω × Ω ↦ ((fun t j ↦ firDesignMatrix 0 N (prodInputLift u) p t j),
        firNoiseVec N (prodNoiseLift v) p,
        firOutputVec 0 N (prodInputLift u) (prodNoiseLift v) θ₀ p)) =
        Φ_map ∘ fun p : Ω × Ω ↦ (fun i : Set.Icc (1 - (0 : ℤ)) ((N : ℤ) - 1) ↦ prodInputLift u i p,
          fun j : Set.Icc (1 : ℤ) (N : ℤ) ↦ prodNoiseLift v j p) := by
      ext p
      · exact Fin.elim0 ‹_›
      · simp [Φ_map, firNoiseVec_apply]
      · simp [Φ_map, firOutputVec_apply, firNoiseVec_apply, Matrix.mulVec, dotProduct]
    rw [hleft, hright]
    exact hcomp
  · have hcheck : ∀ {Ω₀ : Type _} (u₀ v₀ : ℤ → Ω₀ → ℝ) (ω₀ : Ω₀),
        Φ_map (fun i : Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1) ↦ u₀ i ω₀,
          fun j : Set.Icc (1 : ℤ) (N : ℤ) ↦ v₀ j ω₀) =
          ((fun t j ↦ firDesignMatrix n N u₀ ω₀ t j), firNoiseVec N v₀ ω₀,
            firOutputVec n N u₀ v₀ θ₀ ω₀) := by
      intro Ω₀ u₀ v₀ ω₀
      let M₀ : Matrix (Fin N) (Fin n) ℝ := Matrix.of fun (t : Fin N) (j : Fin n) ↦
        if ((t : ℤ) - (j : ℤ)) < 0 then (0 : ℝ) else
          if hmem : ((t : ℤ) - (j : ℤ)) ∈ Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1) then
            u₀ ((t : ℤ) - (j : ℤ)) ω₀
          else 0
      have hM_eq : M₀ = firDesignMatrix n N u₀ ω₀ := by
        ext t j
        simp only [M₀, Matrix.of_apply, firDesignMatrix_apply, prewindowedInput_apply]
        split_ifs with hneg hmem
        · rfl
        · rfl
        · exfalso
          apply hmem
          refine ⟨by omega, ?_⟩
          have ht : (t : ℕ) < N := t.isLt
          omega
      change ((fun t j ↦ M₀ t j), (fun t : Fin N ↦ v₀ ((t : ℤ) + 1) ω₀),
          M₀ *ᵥ θ₀ + (fun t : Fin N ↦ v₀ ((t : ℤ) + 1) ω₀)) =
        ((fun t j ↦ firDesignMatrix n N u₀ ω₀ t j), firNoiseVec N v₀ ω₀,
          firOutputVec n N u₀ v₀ θ₀ ω₀)
      rw [hM_eq]
      rfl
    have hleft : (fun ω : Ω ↦ ((fun t j ↦ firDesignMatrix n N u ω t j), firNoiseVec N v ω,
        firOutputVec n N u v θ₀ ω)) =
        Φ_map ∘ fun ω : Ω ↦ (fun i : Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1) ↦ u i ω,
          fun j : Set.Icc (1 : ℤ) (N : ℤ) ↦ v j ω) :=
      funext fun ω ↦ (hcheck (Ω₀ := Ω) u v ω).symm
    have hright : (fun p : Ω × Ω ↦ ((fun t j ↦ firDesignMatrix n N (prodInputLift u) p t j),
        firNoiseVec N (prodNoiseLift v) p,
        firOutputVec n N (prodInputLift u) (prodNoiseLift v) θ₀ p)) =
        Φ_map ∘ fun p : Ω × Ω ↦ (fun i : Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1) ↦ prodInputLift u i p,
          fun j : Set.Icc (1 : ℤ) (N : ℤ) ↦ prodNoiseLift v j p) :=
      funext fun p ↦ (hcheck (Ω₀ := Ω × Ω) (prodInputLift u) (prodNoiseLift v) p).symm
    rw [hleft, hright]
    exact hcomp

/-! ### 2. Sharpness of Assumption 3 (Pairwise vs. Joint Independence) -/

private def radSign (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma measurable_radSign : Measurable radSign := Measurable.of_discrete

private lemma neg_radSign_xor (b₁ b₂ : Bool) :
    -radSign (xor b₁ b₂) = radSign b₁ * radSign b₂ := by
  cases b₁ <;> cases b₂ <;> norm_num [radSign]

private lemma fairCoinMeasure_preimage_xor_right (a : Bool) (s : Set Bool) :
    fairCoinMeasure ((fun b : Bool ↦ xor a b) ⁻¹' s) = fairCoinMeasure s := by
  classical
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  cases a
  · have heq : (fun b : Bool ↦ xor false b) ⁻¹' s = s := by ext b; simp
    rw [heq]
  · have heq : (fun b : Bool ↦ xor true b) ⁻¹' s = Bool.not ⁻¹' s := by ext b; cases b <;> simp
    rw [heq, fairCoinMeasure_def, bernoulliMeasure_apply _ hs,
      bernoulliMeasure_apply _ (Measurable.of_discrete hs)]
    by_cases ht_in : true ∈ s <;> by_cases hf_in : false ∈ s <;> simp [ht_in, hf_in]
    · norm_num [unitInterval.symm]
    · norm_num [unitInterval.symm]

private lemma indepFun_xor_of_indepFun_fairCoin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : Type*} [MeasurableSpace γ]
    {W : Ω → γ} {A B : Ω → Bool}
    (hW : Measurable W) (hA : Measurable A) (hB : Measurable B)
    (hB_map : P.map B = fairCoinMeasure)
    (hind : IndepFun (fun ω ↦ (W ω, A ω)) B P) :
    IndepFun W (fun ω ↦ xor (A ω) (B ω)) P ∧
      P.map (fun ω ↦ xor (A ω) (B ω)) = fairCoinMeasure := by
  have hprod := hind.map_prod_eq_prod_map_map (hW.prodMk hA).aemeasurable hB.aemeasurable
  have hxor_q : Measurable (fun q : (γ × Bool) × Bool ↦ xor q.1.2 q.2) :=
    (Measurable.of_discrete (f := fun p : Bool × Bool ↦ xor p.1 p.2)).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hAB_meas : Measurable (fun ω ↦ xor (A ω) (B ω)) :=
    (Measurable.of_discrete (f := fun p : Bool × Bool ↦ xor p.1 p.2)).comp (hA.prodMk hB)
  have hmap_xor : P.map (fun ω ↦ xor (A ω) (B ω)) = fairCoinMeasure := by
    ext s hs
    rw [Measure.map_apply hAB_meas hs]
    have hpre : (fun ω ↦ xor (A ω) (B ω)) ⁻¹' s =
        (fun ω ↦ ((W ω, A ω), B ω)) ⁻¹' ((fun q : (γ × Bool) × Bool ↦ xor q.1.2 q.2) ⁻¹' s) := rfl
    have hq_meas : MeasurableSet ((fun q : (γ × Bool) × Bool ↦ xor q.1.2 q.2) ⁻¹' s) :=
      hs.preimage hxor_q
    rw [hpre, ← Measure.map_apply ((hW.prodMk hA).prodMk hB) hq_meas, hprod, hB_map,
      Measure.prod_apply hq_meas]
    have hslice : ∀ p : γ × Bool,
        fairCoinMeasure (Prod.mk p ⁻¹' ((fun q : (γ × Bool) × Bool ↦ xor q.1.2 q.2) ⁻¹' s)) =
          fairCoinMeasure s := fun p ↦ fairCoinMeasure_preimage_xor_right p.2 s
    simp_rw [hslice]
    rw [lintegral_const, Measure.map_apply (hW.prodMk hA) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  refine ⟨?_, hmap_xor⟩
  classical
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s₁ s₂ hs₁ hs₂
  let CSet : Set ((γ × Bool) × Bool) :=
    ((Prod.fst ∘ Prod.fst) ⁻¹' s₁) ∩ ((fun q : (γ × Bool) × Bool ↦ xor q.1.2 q.2) ⁻¹' s₂)
  have hCSet_meas : MeasurableSet CSet :=
    (hs₁.preimage (measurable_fst.comp measurable_fst)).inter (hs₂.preimage hxor_q)
  have hpre : (fun ω ↦ ((W ω, A ω), B ω)) ⁻¹' CSet =
      (W ⁻¹' s₁) ∩ ((fun ω ↦ xor (A ω) (B ω)) ⁻¹' s₂) := by ext ω; simp [CSet]
  rw [← hpre, ← Measure.map_apply ((hW.prodMk hA).prodMk hB) hCSet_meas, hprod, hB_map,
    Measure.prod_apply hCSet_meas]
  have hslice : ∀ p : γ × Bool,
      fairCoinMeasure (Prod.mk p ⁻¹' CSet) =
        (if p.1 ∈ s₁ then fairCoinMeasure s₂ else 0) := by
    intro p
    by_cases hp : p.1 ∈ s₁
    · simp only [hp, ↓reduceIte]
      have hp_eq : Prod.mk p ⁻¹' CSet = (fun b : Bool ↦ xor p.2 b) ⁻¹' s₂ := by
        ext b; simp [CSet, hp]
      rw [hp_eq, fairCoinMeasure_preimage_xor_right p.2 s₂]
    · simp only [hp, ↓reduceIte]
      have hp_eq : Prod.mk p ⁻¹' CSet = ∅ := by ext b; simp [CSet, hp]
      rw [hp_eq, measure_empty]
  simp_rw [hslice]
  have hind_ind : (fun p : γ × Bool ↦ if p.1 ∈ s₁ then fairCoinMeasure s₂ else 0) =
      (Prod.fst ⁻¹' s₁).indicator (fun _ ↦ fairCoinMeasure s₂) := by
    ext p; by_cases hp : p.1 ∈ s₁ <;> simp [hp]
  rw [hind_ind, lintegral_indicator (hs₁.preimage measurable_fst), lintegral_const,
    Measure.restrict_apply_univ, Measure.map_apply (hW.prodMk hA) (hs₁.preimage measurable_fst)]
  have hpre1 : (fun ω ↦ (W ω, A ω)) ⁻¹' (Prod.fst ⁻¹' s₁) = W ⁻¹' s₁ := rfl
  have hpre2 : P ((fun ω ↦ xor (A ω) (B ω)) ⁻¹' s₂) = fairCoinMeasure s₂ := by
    rw [← Measure.map_apply hAB_meas hs₂, hmap_xor]
  rw [hpre1, ← hpre2, mul_comm]

/-- **Sharpness of Assumption 3 (Erratum 1 counterexample)**: for $n = 3$, there exist a
probability space $(\Omega, P)$, unit impulse filter $h(k) = \mathbf{1}_{k=0}$, input/innovation
$u = e$, and measurement noise $v$ such that:
1. `IsFIRInputProcess 3 h e u 1 P`, `IsFIRNoiseProcess v 1 P`, and
   `HasBoundedSixteenthMoments e v P` all hold;
2. For **every** pair $(i, j) \in \mathbb{Z} \times \mathbb{Z}$, $u(i)$ and $v(j)$ are pairwise
   independent (`IndepFun (u i) (v j) P`);
3. Yet `IsIndependentFIRInputNoise 3 u v P` fails (already at $N = 1$), and
   $\mathbb{E}[u(t - 1) u(t - 2) v(t)] = 1 \neq 0$ for all $t \in \mathbb{Z}$ (breaking cross-moment
   orthogonality). -/
theorem exists_pairwise_indep_not_joint_indep_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (h : ℕ → ℝ) (e u v : ℤ → Ω → ℝ),
      @IsProbabilityMeasure Ω mΩ P ∧
      @IsFIRInputProcess Ω mΩ 3 h e u 1 P ∧
      @IsFIRNoiseProcess Ω mΩ v 1 P ∧
      @HasBoundedSixteenthMoments Ω mΩ e v P ∧
      (∀ i j : ℤ, @IndepFun Ω ℝ ℝ mΩ _ _ (u i) (v j) P) ∧
      ¬ @IsIndependentFIRInputNoise Ω mΩ 3 u v P ∧
      (∀ t : ℤ, ∫ ω, u (t - 1) ω * u (t - 2) ω * v t ω ∂P = 1) := by
  let Ω := ℤ → Bool
  let P : Measure Ω := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
  let h : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let e : ℤ → Ω → ℝ := fun t ω ↦ radSign (ω t)
  let u : ℤ → Ω → ℝ := e
  let v : ℤ → Ω → ℝ := fun t ω ↦ -radSign (xor (ω (t - 1)) (ω (t - 2)))
  have hcoord_indep : iIndepFun (fun (idx : ℤ) (ω : Ω) ↦ ω idx) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℤ ↦ fairCoinMeasure)
  have hcoord_map : ∀ idx : ℤ, P.map (fun ω : Ω ↦ ω idx) = fairCoinMeasure := fun idx ↦
    Measure.infinitePi_map_eval (fun _ : ℤ ↦ fairCoinMeasure) idx
  have he_meas : ∀ t : ℤ, Measurable (e t) := fun t ↦
    measurable_radSign.comp (measurable_pi_apply t)
  have hv_xor_meas : ∀ t : ℤ, Measurable (fun ω : Ω ↦ xor (ω (t - 1)) (ω (t - 2))) := fun t ↦ by
    have h1 : Measurable (fun ω : Ω ↦ (ω (t - 1), ω (t - 2))) :=
      (measurable_pi_apply (t - 1)).prodMk (measurable_pi_apply (t - 2))
    have h2 : Measurable (fun p : Bool × Bool ↦ xor p.1 p.2) := Measurable.of_discrete
    exact h2.comp h1
  have hv_meas : ∀ t : ℤ, Measurable (v t) := fun t ↦
    measurable_neg.comp (measurable_radSign.comp (hv_xor_meas t))
  have hv_xor_map : ∀ t : ℤ, P.map (fun ω : Ω ↦ xor (ω (t - 1)) (ω (t - 2))) = fairCoinMeasure := by
    intro t
    have h12 : IndepFun (fun ω : Ω ↦ ω (t - 2)) (fun ω : Ω ↦ ω (t - 1)) P :=
      hcoord_indep.indepFun (by omega)
    have hind_t : IndepFun (fun ω : Ω ↦ ((), ω (t - 2))) (fun ω : Ω ↦ ω (t - 1)) P :=
      h12.comp (measurable_const.prodMk measurable_id) measurable_id
    have hcomm : (fun ω : Ω ↦ xor (ω (t - 1)) (ω (t - 2))) =
        fun ω : Ω ↦ xor (ω (t - 2)) (ω (t - 1)) := by ext ω; exact Bool.xor_comm _ _
    rw [hcomm]
    exact (indepFun_xor_of_indepFun_fairCoin measurable_const (measurable_pi_apply (t - 2))
      (measurable_pi_apply (t - 1)) (hcoord_map (t - 1)) hind_t).2
  have hneg_rad_fair : fairCoinMeasure.map (fun b ↦ -radSign b) = fairCoinMeasure.map radSign := by
    classical
    have hcomp : (fun b : Bool ↦ -radSign b) = radSign ∘ Bool.not := by
      ext b; cases b <;> norm_num [radSign]
    have hnot_map : fairCoinMeasure.map Bool.not = fairCoinMeasure := by
      ext s hs
      rw [Measure.map_apply (Measurable.of_discrete (f := Bool.not)) hs, fairCoinMeasure_def,
        bernoulliMeasure_apply _ hs, bernoulliMeasure_apply _ (Measurable.of_discrete hs)]
      by_cases ht_in : true ∈ s <;> by_cases hf_in : false ∈ s <;> simp [ht_in, hf_in]
      · norm_num [unitInterval.symm]
      · norm_num [unitInterval.symm]
    have hnot_meas : Measurable Bool.not := Measurable.of_discrete
    rw [hcomp, ← Measure.map_map measurable_radSign hnot_meas, hnot_map]
  have he_map : ∀ t : ℤ, P.map (e t) = fairCoinMeasure.map radSign := fun t ↦ by
    have hcomp : e t = radSign ∘ (fun ω : Ω ↦ ω t) := rfl
    rw [hcomp, ← Measure.map_map measurable_radSign (measurable_pi_apply t), hcoord_map]
  have hv_map : ∀ t : ℤ, P.map (v t) = fairCoinMeasure.map radSign := fun t ↦ by
    have hcomp : v t = (fun b ↦ -radSign b) ∘ (fun ω : Ω ↦ xor (ω (t - 1)) (ω (t - 2))) := rfl
    have hneg_rad_meas : Measurable (fun b : Bool ↦ -radSign b) :=
      measurable_neg.comp measurable_radSign
    rw [hcomp, ← Measure.map_map hneg_rad_meas (hv_xor_meas t),
      hv_xor_map t, hneg_rad_fair]
  have he_indep : iIndepFun e P :=
    hcoord_indep.comp (fun _ ↦ radSign) fun _ ↦ measurable_radSign
  have hv_indep : iIndepFun v P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    classical
    induction S using Finset.induction_on_max with
    | empty => simp
    | @insert m S hmax ih =>
      have hm_notin : m ∉ S := fun hmS ↦ lt_irrefl m (hmax m hmS)
      rw [Finset.prod_insert hm_notin]
      have hsets_S : ∀ i ∈ S, MeasurableSet (sets i) :=
        fun i hi ↦ hsets i (Finset.mem_insert_of_mem hi)
      have hsets_m : MeasurableSet (sets m) := hsets m (Finset.mem_insert_self m S)
      have hinter_eq : (⋂ i ∈ insert m S, v i ⁻¹' sets i) =
          (v m ⁻¹' sets m) ∩ (⋂ i ∈ S, v i ⁻¹' sets i) := by ext ω; simp
      rw [hinter_eq]
      let B_S : Set ℤ := insert (m - 2) (⋃ i ∈ (S : Set ℤ), {i - 1, i - 2})
      let B_m : Set ℤ := {m - 1}
      have hdisj : Disjoint B_S B_m := by
        rw [Set.disjoint_singleton_right]
        simp only [B_S, Set.mem_insert_iff, Set.mem_iUnion, Finset.mem_coe, Set.mem_singleton_iff]
        push Not
        refine ⟨by omega, fun i hiS ↦ ?_⟩
        have him : i < m := hmax i hiS
        exact ⟨by omega, by omega⟩
      let W : Ω → (S → ℝ) := fun ω i ↦ v i.1 ω
      have hWA_block : Measurable[TauCeti.Probability.blockSigma (fun idx (ω : Ω) ↦ ω idx) B_S]
          (fun ω : Ω ↦ (W ω, ω (m - 2))) := by
        let _ : MeasurableSpace Ω :=
          TauCeti.Probability.blockSigma (fun idx (ω : Ω) ↦ ω idx) B_S
        refine Measurable.prodMk ?_ ?_
        · refine Measurable.of_eval fun i ↦ ?_
          have hi1 : i.1 - 1 ∈ B_S :=
            Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ⟨i.1, i.2, by simp⟩)
          have hi2 : i.1 - 2 ∈ B_S :=
            Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ⟨i.1, i.2, by simp⟩)
          have hm1 : Measurable (fun ω : Ω ↦ ω (i.1 - 1)) :=
            TauCeti.Probability.measurable_blockSigma_of_mem
              (Z := fun idx (ω : Ω) ↦ ω idx) (S := B_S) hi1
          have hm2 : Measurable (fun ω : Ω ↦ ω (i.1 - 2)) :=
            TauCeti.Probability.measurable_blockSigma_of_mem
              (Z := fun idx (ω : Ω) ↦ ω idx) (S := B_S) hi2
          have hg : Measurable (fun p : Bool × Bool ↦ -radSign (xor p.1 p.2)) :=
            Measurable.of_discrete
          exact hg.comp (hm1.prodMk hm2)
        · exact TauCeti.Probability.measurable_blockSigma_of_mem
            (Z := fun idx (ω : Ω) ↦ ω idx) (S := B_S) (Set.mem_insert _ _)
      have hBm_block : Measurable[TauCeti.Probability.blockSigma (fun idx (ω : Ω) ↦ ω idx) B_m]
          (fun ω : Ω ↦ ω (m - 1)) :=
        TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun idx (ω : Ω) ↦ ω idx) (S := B_m) (by simp [B_m])
      have hind_WAB : IndepFun (fun ω : Ω ↦ (W ω, ω (m - 2))) (fun ω : Ω ↦ ω (m - 1)) P :=
        TauCeti.Probability.indepFun_of_measurable_blockSigma
          (hcoord_indep.precomp Subtype.val_injective)
          (fun idx _ ↦ measurable_pi_apply idx) hdisj hWA_block hBm_block
      have hW_plain : Measurable W := Measurable.of_eval fun i ↦ hv_meas i.1
      have hind_Wv : IndepFun W (v m) P := by
        have hx := (indepFun_xor_of_indepFun_fairCoin hW_plain
          (measurable_pi_apply (m - 2)) (measurable_pi_apply (m - 1))
          (hcoord_map (m - 1)) hind_WAB).1
        have hv_eq : v m = (fun b ↦ -radSign b) ∘ (fun ω : Ω ↦ xor (ω (m - 2)) (ω (m - 1))) := by
          ext ω; simp [v, Bool.xor_comm]
        rw [hv_eq]
        exact hx.comp measurable_id (measurable_neg.comp measurable_radSign)
      let EvS : Set (S → ℝ) := Set.pi Set.univ fun i : S ↦ sets i.1
      have hEvS_meas : MeasurableSet EvS := MeasurableSet.univ_pi fun i ↦ hsets_S i.1 i.2
      have hpre_S : W ⁻¹' EvS = ⋂ i ∈ S, v i ⁻¹' sets i := by ext ω; simp [W, EvS]
      rw [← hpre_S, Set.inter_comm,
        hind_Wv.measure_inter_preimage_eq_mul _ _ hEvS_meas hsets_m, mul_comm, hpre_S, ih hsets_S]
  have hpair_indep : ∀ i j : ℤ, IndepFun (u i) (v j) P := by
    intro i j
    by_cases hij : i = j - 1
    · subst hij
      have h12 : IndepFun (fun ω : Ω ↦ ω (j - 1)) (fun ω : Ω ↦ ω (j - 2)) P :=
        hcoord_indep.indepFun (by omega)
      have hind_12 : IndepFun (fun ω : Ω ↦ (u (j - 1) ω, ω (j - 1))) (fun ω : Ω ↦ ω (j - 2)) P :=
        h12.comp ((measurable_radSign).prodMk measurable_id) measurable_id
      have hx := (indepFun_xor_of_indepFun_fairCoin (he_meas (j - 1))
        (measurable_pi_apply (j - 1)) (measurable_pi_apply (j - 2))
        (hcoord_map (j - 2)) hind_12).1
      exact hx.comp measurable_id (measurable_neg.comp measurable_radSign)
    · let B_i : Set ℤ := {i, j - 2}
      let B_j : Set ℤ := {j - 1}
      have hdisj : Disjoint B_i B_j := by
        rw [Set.disjoint_singleton_right]
        simp only [B_i, Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      have hBi_block : Measurable[TauCeti.Probability.blockSigma (fun idx (ω : Ω) ↦ ω idx) B_i]
          (fun ω : Ω ↦ (u i ω, ω (j - 2))) := by
        let _ : MeasurableSpace Ω :=
          TauCeti.Probability.blockSigma (fun idx (ω : Ω) ↦ ω idx) B_i
        have hmi : Measurable (fun ω : Ω ↦ ω i) :=
          TauCeti.Probability.measurable_blockSigma_of_mem
            (Z := fun idx (ω : Ω) ↦ ω idx) (S := B_i) (Set.mem_insert i {j - 2})
        have hmj : Measurable (fun ω : Ω ↦ ω (j - 2)) :=
          TauCeti.Probability.measurable_blockSigma_of_mem
            (Z := fun idx (ω : Ω) ↦ ω idx) (S := B_i)
            (Set.mem_insert_of_mem i (Set.mem_singleton (j - 2)))
        exact (measurable_radSign.comp hmi).prodMk hmj
      have hBj_block : Measurable[TauCeti.Probability.blockSigma (fun idx (ω : Ω) ↦ ω idx) B_j]
          (fun ω : Ω ↦ ω (j - 1)) :=
        TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun idx (ω : Ω) ↦ ω idx) (S := B_j) (by simp [B_j])
      have hind_ij : IndepFun (fun ω : Ω ↦ (u i ω, ω (j - 2))) (fun ω : Ω ↦ ω (j - 1)) P :=
        TauCeti.Probability.indepFun_of_measurable_blockSigma
          (hcoord_indep.precomp Subtype.val_injective)
          (fun idx _ ↦ measurable_pi_apply idx) hdisj hBi_block hBj_block
      have hx := (indepFun_xor_of_indepFun_fairCoin (he_meas i)
        (measurable_pi_apply (j - 2)) (measurable_pi_apply (j - 1))
        (hcoord_map (j - 1)) hind_ij).1
      have hv_eq : v j = (fun b ↦ -radSign b) ∘ (fun ω : Ω ↦ xor (ω (j - 2)) (ω (j - 1))) := by
        ext ω; simp [v, Bool.xor_comm]
      rw [hv_eq]
      exact hx.comp measurable_id (measurable_neg.comp measurable_radSign)
  have hmean_rad : ∫ b : Bool, radSign b ∂fairCoinMeasure = 0 := by
    rw [integral_fairCoinMeasure]
    norm_num [radSign]
  have he_abs : ∀ t : ℤ, ∀ ω : Ω, |e t ω| = 1 := fun t ω ↦ by
    dsimp only [e, radSign]
    cases ω t <;> norm_num
  have hv_abs : ∀ t : ℤ, ∀ ω : Ω, |v t ω| = 1 := fun t ω ↦ by
    dsimp only [v, radSign]
    cases xor (ω (t - 1)) (ω (t - 2)) <;> norm_num
  have he_mean : ∀ t : ℤ, ∫ ω, e t ω ∂P = 0 := fun t ↦ by
    have hid : IdentDistrib (e t) radSign P fairCoinMeasure :=
      ⟨(he_meas t).aemeasurable, measurable_radSign.aemeasurable, he_map t⟩
    rw [hid.integral_eq, hmean_rad]
  have hv_mean : ∀ t : ℤ, ∫ ω, v t ω ∂P = 0 := fun t ↦ by
    have hid : IdentDistrib (v t) radSign P fairCoinMeasure :=
      ⟨(hv_meas t).aemeasurable, measurable_radSign.aemeasurable, hv_map t⟩
    rw [hid.integral_eq, hmean_rad]
  have he_sq : ∀ t : ℤ, ∫ ω, (e t ω) ^ 2 ∂P = 1 := fun t ↦ by
    have hpt : ∀ ω : Ω, (e t ω) ^ 2 = 1 := fun ω ↦ by rw [← sq_abs, he_abs t ω, one_pow]
    simp_rw [hpt]; simp
  have hv_sq : ∀ t : ℤ, ∫ ω, (v t ω) ^ 2 ∂P = 1 := fun t ↦ by
    have hpt : ∀ ω : Ω, (v t ω) ^ 2 = 1 := fun ω ↦ by rw [← sq_abs, hv_abs t ω, one_pow]
    simp_rw [hpt]; simp
  have hcross_one : ∀ t : ℤ, ∫ ω, u (t - 1) ω * u (t - 2) ω * v t ω ∂P = 1 := fun t ↦ by
    have hpt : ∀ ω : Ω, u (t - 1) ω * u (t - 2) ω * v t ω = 1 := fun ω ↦ by
      dsimp only [u, e, v]
      rw [neg_radSign_xor]
      cases ω (t - 1) <;> cases ω (t - 2) <;> norm_num [radSign]
    simp_rw [hpt]; simp
  have hnot_joint : ¬ IsIndependentFIRInputNoise 3 u v P := by
    intro hjoint
    have hN1 := hjoint 1
    have h0_mem : (0 : ℤ) ∈ Set.Icc (1 - ((3 : ℕ) : ℤ)) (((1 : ℕ) : ℤ) - 1) := by
      simp only [Set.mem_Icc]; norm_num
    have hm1_mem : (-1 : ℤ) ∈ Set.Icc (1 - ((3 : ℕ) : ℤ)) (((1 : ℕ) : ℤ) - 1) := by
      simp only [Set.mem_Icc]; norm_num
    have h1_mem : (1 : ℤ) ∈ Set.Icc (1 : ℤ) ((1 : ℕ) : ℤ) := by
      simp only [Set.mem_Icc]; norm_num
    let φ : (Set.Icc (1 - ((3 : ℕ) : ℤ)) (((1 : ℕ) : ℤ) - 1) → ℝ) → ℝ := fun f ↦
      f ⟨0, h0_mem⟩ * f ⟨-1, hm1_mem⟩
    let ψ : (Set.Icc (1 : ℤ) ((1 : ℕ) : ℤ) → ℝ) → ℝ := fun g ↦ g ⟨1, h1_mem⟩
    have hφ_meas : Measurable φ :=
      (@measurable_pi_apply (Set.Icc (1 - ((3 : ℕ) : ℤ)) (((1 : ℕ) : ℤ) - 1))
        (fun _ ↦ ℝ) _ ⟨0, h0_mem⟩).mul
        (@measurable_pi_apply (Set.Icc (1 - ((3 : ℕ) : ℤ)) (((1 : ℕ) : ℤ) - 1))
          (fun _ ↦ ℝ) _ ⟨-1, hm1_mem⟩)
    have hψ_meas : Measurable ψ :=
      @measurable_pi_apply (Set.Icc (1 : ℤ) ((1 : ℕ) : ℤ)) (fun _ ↦ ℝ) _ ⟨1, h1_mem⟩
    have hind_prod : IndepFun (fun ω : Ω ↦ u 0 ω * u (-1) ω) (v 1) P :=
      hN1.comp hφ_meas hψ_meas
    have hint0 : ∫ ω, (u 0 ω * u (-1) ω) * v 1 ω ∂P = 0 := by
      rw [hind_prod.integral_fun_mul_eq_mul_integral
        ((he_meas 0).mul (he_meas (-1))).aestronglyMeasurable
        (hv_meas 1).aestronglyMeasurable, hv_mean 1, mul_zero]
    have hint1 := hcross_one 1
    norm_num at hint1
    linarith
  have hh_abs : Summable (fun k : ℕ ↦ |h k|) := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk
    simp [h, hk]
  have hu_causal : ∀ t : ℤ, ∀ ω : Ω, u t ω = causalLinearProcess h e t ω := fun t ω ↦ by
    rw [causalLinearProcess_apply, tsum_eq_single 0]
    · simp [h, u]
    · intro k hk; simp [h, hk]
  have hFIR_u : IsFIRInputProcess 3 h e u 1 P :=
    { summable_abs_filter := hh_abs
      input_eq := hu_causal
      indep_innov := he_indep
      identDistrib_innov := fun t ↦ ⟨(he_meas t).aemeasurable, (he_meas 0).aemeasurable,
        by rw [he_map t, he_map 0]⟩
      aemeasurable_innov := fun t ↦ (he_meas t).aemeasurable
      mean_zero_innov := he_mean
      sigma_pos := zero_lt_one
      sq_integral_innov := he_sq
      bounded_moment_four_add := ⟨1, zero_lt_one, 1, zero_lt_one, fun t ↦ by
        refine ⟨MemLp.of_bound (he_meas t).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, he_abs t ω]), ?_⟩
        simp_rw [he_abs t, Real.one_rpow]; simp⟩
      posDef_cov := posDef_inputCovMatrix_of_zero_ne_zero 3 zero_lt_one hh_abs (by simp [h]) }
  have hFIR_v : IsFIRNoiseProcess v 1 P :=
    { indep_noise := hv_indep
      identDistrib_noise := fun t ↦ ⟨(hv_meas t).aemeasurable, (hv_meas 1).aemeasurable,
        by rw [hv_map t, hv_map 1]⟩
      aemeasurable_noise := fun t ↦ (hv_meas t).aemeasurable
      mean_zero_noise := hv_mean
      sigma_pos := zero_lt_one
      sq_integral_noise := hv_sq
      bounded_moment_four_add := ⟨1, zero_lt_one, 1, zero_lt_one, fun t ↦ by
        refine ⟨MemLp.of_bound (hv_meas t).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, hv_abs t ω]), ?_⟩
        simp_rw [hv_abs t, Real.one_rpow]; simp⟩ }
  have h16 : HasBoundedSixteenthMoments e v P :=
    { bounded_innov := ⟨1, zero_lt_one, fun t ↦ by
        refine ⟨MemLp.of_bound (he_meas t).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, he_abs t ω]), ?_⟩
        have hpt : ∀ ω : Ω, (e t ω) ^ 16 = 1 := fun ω ↦ by
          have : Even 16 := by decide
          rw [← this.pow_abs, he_abs t ω, one_pow]
        simp_rw [hpt]; simp⟩
      bounded_noise := ⟨1, zero_lt_one, fun t ↦ by
        refine ⟨MemLp.of_bound (hv_meas t).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, hv_abs t ω]), ?_⟩
        have hpt : ∀ ω : Ω, (v t ω) ^ 16 = 1 := fun ω ↦ by
          have : Even 16 := by decide
          rw [← this.pow_abs, hv_abs t ω, one_pow]
        simp_rw [hpt]; simp⟩ }
  exact ⟨Ω, inferInstance, P, h, e, u, v, inferInstance, hFIR_u, hFIR_v, h16, hpair_indep,
    hnot_joint, hcross_one⟩

end CouplingAndSharpness

end Papers.arxiv_2112_10319.FIRLeastSquares
