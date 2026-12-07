module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cella, Ryan Martin, "Direct and
   approximately valid probabilistic inference on a class of statistical functionals",
   arXiv:2112.10232 (v2), https://arxiv.org/abs/2112.10232, DOI:
   https://doi.org/10.1016/j.ijar.2022.09.011. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2112_10232.BootstrapDefs
public import Papers.arxiv_2112_10232.ExactValidity

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.SampleMean

/-!
# Bootstrap Generalized IM: Asymptotic Validity, Monte Carlo Concentration, and Marginals

Formalizes Sections 3.3 and 3.4 (`Revision1.tex` L386–485) of `arXiv:2112.10232v2` under standard
Lean axioms: contour remainder and Kolmogorov bounds (`\label{eq:remainder}`), Theorem 1
(`\label{thm:validity}`) establishing asymptotic $\mathrm{Unif}(0, 1)$ convergence in distribution
and equivalent upper/lower `limsup` validity bounds, $(1 - \alpha)$ plausibility-region coverage
(`\label{eq:plausint}`), conditional unbiasedness and $O(B^{-1})$ second-moment concentration of
`mcBootContour` (`\label{eq:MCplaus}`, `\label{algo:conformal}`) plus joint sample-and-MC validity
as $B_m \to \infty$, marginal bootstrap validity, and a Gaussian witness (`gaussianReal 0 1`).

## Main declarations

- `Papers.arxiv_2112_10232.bootContour_sub_oracleContour_eq`,
  `Papers.arxiv_2112_10232.abs_bootContour_sub_oracleContour_le_kolmogorovCdfDist`,
  `Papers.arxiv_2112_10232.tendsto_measureReal_abs_bootContour_sub_oracleContour`
- `Papers.arxiv_2112_10232.limsup_upper_le_iff_conjugateCapacity`,
  `Papers.arxiv_2112_10232.tendstoInDistribution_bootContour`,
  `Papers.arxiv_2112_10232.limsup_bootUpperProb_measureReal_le`,
  `Papers.arxiv_2112_10232.limsup_bootLowerProb_measureReal_gt_le`,
  `Papers.arxiv_2112_10232.tendsto_bootPlausibilityRegion_mem_measureReal`
- `Papers.arxiv_2112_10232.mcReplicateLaw`, `Papers.arxiv_2112_10232.integral_mcBootContour`,
  `Papers.arxiv_2112_10232.integral_sq_mcBootContour_sub_le`,
  `Papers.arxiv_2112_10232.jointMcSampleLaw`,
  `Papers.arxiv_2112_10232.tendstoInDistribution_mcBootContour`,
  `Papers.arxiv_2112_10232.tendsto_mcBootPlausibilityRegion_mem_measureReal`,
  `Papers.arxiv_2112_10232.gaussianAbsBootstrapValid`

## Source correspondence

- `Revision1.tex` `\label{eq:MCplaus}`, `\label{algo:conformal}` (L386–431),
  `\label{thm:validity}`, `\label{eq:remainder}` (L453–474), and `\label{eq:plausint}` (L476–483).
-/

public section

namespace Papers.arxiv_2112_10232

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-- Uniform Lebesgue measure restricted to $[0, 1]$ is a probability measure. -/
scoped instance instIsProbabilityMeasureVolumeRestrictIcc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Icc]⟩

private lemma nullSingletonClass_volume_restrict_Icc :
    NullSingletonClass (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨fun x ↦ le_bot_iff.mp ((Measure.restrict_apply_le _ {x}).trans_eq (measure_singleton x))⟩
private lemma cdf_volume_restrict_Icc_of_mem {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) α = α := by
  rw [cdf_eq_real, measureReal_restrict_apply measurableSet_Iic]
  have hinter : Set.Iic α ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 α := by
    ext u; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨huα, h0, _⟩ ↦ ⟨h0, huα⟩, fun ⟨h0, huα⟩ ↦ ⟨huα, h0, huα.trans hα.2⟩⟩
  rw [hinter, Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hα.1]
private lemma tendsto_measureReal_le_of_tendstoInDistribution_Icc {Ω : ℕ → Type*}
    [∀ m, MeasurableSpace (Ω m)] {P_m : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P_m m)]
    {X : (m : ℕ) → Ω m → ℝ} (hX : ∀ m, Measurable (X m))
    (htd : TendstoInDistribution X atTop (id : ℝ → ℝ) P_m (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ (P_m m).real {ω | X m ω ≤ α}) atTop (𝓝 α) := by
  have : NullSingletonClass ((volume.restrict (Set.Icc (0 : ℝ) 1)).map (id : ℝ → ℝ)) := by
    rw [Measure.map_id]; exact nullSingletonClass_volume_restrict_Icc
  have hcdf := htd.tendsto_cdf α
  rw [Measure.map_id, cdf_volume_restrict_Icc_of_mem hα] at hcdf
  exact hcdf.congr fun m ↦ by rw [cdf_eq_real, map_measureReal_apply (hX m) measurableSet_Iic]; rfl
private lemma tendsto_measureReal_gt_of_tendstoInDistribution_Icc {Ω : ℕ → Type*}
    [∀ m, MeasurableSpace (Ω m)] {P_m : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P_m m)]
    {X : (m : ℕ) → Ω m → ℝ} (hX : ∀ m, Measurable (X m))
    (htd : TendstoInDistribution X atTop (id : ℝ → ℝ) P_m (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ (P_m m).real {ω | α < X m ω}) atTop (𝓝 (1 - α)) := by
  refine (tendsto_const_nhds.sub
    (tendsto_measureReal_le_of_tendstoInDistribution_Icc hX htd hα)).congr fun m ↦ ?_
  have hcompl : {ω : Ω m | α < X m ω} = {ω : Ω m | X m ω ≤ α}ᶜ := by ext; simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_le (hX m) measurable_const)]
private lemma limsup_measureReal_mono {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P_m : (m : ℕ) → Measure (Ω m)) [∀ m, IsProbabilityMeasure (P_m m)]
    {E F : (m : ℕ) → Set (Ω m)} (hsub : ∀ m, E m ⊆ F m) :
    Filter.limsup (fun m ↦ (P_m m).real (E m)) atTop ≤
      Filter.limsup (fun m ↦ (P_m m).real (F m)) atTop :=
  Filter.limsup_le_limsup (Eventually.of_forall fun m ↦ measureReal_mono (hsub m))
    (Filter.isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun _ ↦ measureReal_nonneg))
    (Filter.isBoundedUnder_of ⟨1, fun _ ↦ measureReal_le_one⟩)
private lemma liminf_measureReal_mono {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P_m : (m : ℕ) → Measure (Ω m)) [∀ m, IsProbabilityMeasure (P_m m)]
    {E F : (m : ℕ) → Set (Ω m)} (hsub : ∀ m, E m ⊆ F m) :
    Filter.liminf (fun m ↦ (P_m m).real (E m)) atTop ≤
      Filter.liminf (fun m ↦ (P_m m).real (F m)) atTop :=
  Filter.liminf_le_liminf (Eventually.of_forall fun m ↦ measureReal_mono (hsub m))
    (Filter.isBoundedUnder_of ⟨0, fun _ ↦ measureReal_nonneg⟩)
    (Filter.isCoboundedUnder_ge_of_eventually_le atTop
      (Eventually.of_forall fun _ ↦ measureReal_le_one))

section FiniteSample

variable {Z Θ Φ : Type*}

/-! ### 1. Remainder decomposition and Kolmogorov error bound -/

/-- Exact remainder identity between `bootContour` and `oracleContour`. -/
theorem bootContour_sub_oracleContour_eq [MeasurableSpace Z] {n : ℕ} [NeZero n] (P : Measure Z)
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (θ : Θ) (z : Fin n → Z)
    (ϑ : Θ) : bootContour T T_boot z ϑ - oracleContour P T θ z ϑ =
      pivotCdf P T θ (T z ϑ) - bootPivotCdf T_boot z (T z ϑ) := by
  rw [bootContour_apply, oracleContour_apply]; ring

/-- Pointwise contour error bound via the Kolmogorov distance `kolmogorovCdfDist`. -/
theorem abs_bootContour_sub_oracleContour_le_kolmogorovCdfDist [MeasurableSpace Z] {n : ℕ}
    [NeZero n] (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (θ : Θ) (z : Fin n → Z) (ϑ : Θ) :
    |bootContour T T_boot z ϑ - oracleContour P T θ z ϑ| ≤
      kolmogorovCdfDist (pivotCdf P T θ) (bootPivotCdf T_boot z) := by
  rw [bootContour_sub_oracleContour_eq, pivotCdf_def, bootPivotCdf_def, kolmogorovCdfDist_def]
  exact le_csSup (bddAbove_range_abs_cdf_sub (pivotLaw P T θ) (bootPivotLaw T_boot z)) ⟨T z ϑ, rfl⟩

/-- Under `IsBootstrapConsistent P T T_boot θ`, the contour remainder converges to $0$ in
$P^{m+1}$-probability. -/
theorem tendsto_measureReal_abs_bootContour_sub_oracleContour [MeasurableSpace Z] {P : Measure Z}
    [IsProbabilityMeasure P] {T : (m : ℕ) → (Fin (m + 1) → Z) → Θ → ℝ}
    {T_boot : (m : ℕ) → (Fin (m + 1) → Z) → (Fin (m + 1) → ℕ) → ℝ} {θ : Θ}
    (hcons : IsBootstrapConsistent P T T_boot θ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m : ℕ ↦ (sampleLaw P (m + 1)).real
      {z | ε ≤ |bootContour (T m) (T_boot m) z θ - oracleContour P (T m) θ z θ|}) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono fun z hz ↦ le_trans hz
    (abs_bootContour_sub_oracleContour_le_kolmogorovCdfDist P (T m) (T_boot m) θ z θ))
    (isBootstrapConsistent_iff.mp hcons ε hε)

/-! ### 2. Asymptotic validity equivalences and algebraic identities -/

/-- Equivalence between asymptotic upper-probability validity on $\theta \in A$ and conjugate
lower-probability validity on $\theta \notin A$ across all $\alpha \in [0, 1]$. -/
theorem limsup_upper_le_iff_conjugateCapacity {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P_m : (m : ℕ) → Measure (Ω m)) [∀ m, IsProbabilityMeasure (P_m m)]
    (uPi : (m : ℕ) → Ω m → Set Θ → ℝ) (θ : Θ) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ (A : Set Θ), θ ∈ A →
      Filter.limsup (fun m ↦ (P_m m).real {z | uPi m z A ≤ α}) atTop ≤ α) ↔
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ (A : Set Θ), θ ∉ A →
      Filter.limsup (fun m ↦ (P_m m).real {z | 1 - α < conjugateCapacity (uPi m z) A})
        atTop ≤ α) := by
  refine ⟨fun hup α hα A hθ ↦ ?_, fun hlow α hα A hθ ↦ ?_⟩
  · refine (limsup_measureReal_mono P_m fun m z hz ↦ ?_).trans (hup α hα Aᶜ hθ)
    simp only [mem_ofPred_eq, conjugateCapacity_apply] at hz ⊢; linarith
  · rcases eq_or_lt_of_le hα.2 with rfl | hα_lt
    · exact Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_eventually_le atTop
        (Eventually.of_forall fun _ ↦ measureReal_nonneg))
        (Eventually.of_forall fun _ ↦ measureReal_le_one)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set β : ℝ := min 1 (α + ε)
      have hβ : β ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_min zero_le_one (by linarith [hα.1]), min_le_left 1 (α + ε)⟩
      have hlt : α < β := lt_min hα_lt (lt_add_of_pos_right α hε)
      have hmono := limsup_measureReal_mono P_m (E := fun m ↦ {z | uPi m z A ≤ α})
        (F := fun m ↦ {z | 1 - β < conjugateCapacity (uPi m z) Aᶜ}) fun m z hz ↦ by
          simp only [mem_ofPred_eq, conjugateCapacity_apply, compl_compl] at hz ⊢; linarith
      exact (hmono.trans (hlow β hβ Aᶜ (not_notMem.mpr hθ))).trans (min_le_right 1 (α + ε))

/-- Collapse of `{z | ∃ A ∋ θ, bootUpperProb T T_boot z A ≤ α}` to `{z | bootContour ≤ α}`. -/
theorem setOf_exists_mem_and_bootUpperProb_le {n : ℕ} [NeZero n] (T : (Fin n → Z) → Θ → ℝ)
    (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (θ : Θ) (α : ℝ) :
    {z : Fin n → Z | ∃ A : Set Θ, θ ∈ A ∧ bootUpperProb T T_boot z A ≤ α} =
      {z : Fin n → Z | bootContour T T_boot z θ ≤ α} := by
  simp_rw [bootUpperProb_apply]
  exact setOf_exists_mem_and_possibilityMeasure_le (bddAbove_range_bootContour T T_boot) θ α

/-- Duality between singleton `bootUpperProb` rejection and `contourPlausibilityRegion`. -/
theorem setOf_bootUpperProb_singleton_le_eq_notMem {n : ℕ} [NeZero n] (T : (Fin n → Z) → Θ → ℝ)
    (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (ϑ : Θ) (α : ℝ) :
    {z : Fin n → Z | bootUpperProb T T_boot z {ϑ} ≤ α} =
      {z : Fin n → Z | ϑ ∉ contourPlausibilityRegion (bootContour T T_boot) α z} := by
  ext z; simp [bootUpperProb_apply]

/-- Extension-principle preimage commutation for `marginalBootUpperProb` along $\varphi$. -/
theorem marginalBootUpperProb_eq_preimage {n : ℕ} [NeZero n] (T : (Fin n → Z) → Θ → ℝ)
    (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (φ : Θ → Φ) (z : Fin n → Z) (C : Set Φ) :
    marginalBootUpperProb T T_boot φ z C = bootUpperProb T T_boot z (φ ⁻¹' C) := by
  rw [marginalBootUpperProb_apply, marginalBootContour_def,
    possibilityMeasure_marginalContour (bootContour_nonneg T T_boot z)
      (bddAbove_range_bootContour T T_boot z), ← bootUpperProb_apply]

/-- Extension-principle preimage commutation for `marginalBootLowerProb` along $\varphi$. -/
theorem marginalBootLowerProb_eq_preimage {n : ℕ} [NeZero n] (T : (Fin n → Z) → Θ → ℝ)
    (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (φ : Θ → Φ) (z : Fin n → Z) (C : Set Φ) :
    marginalBootLowerProb T T_boot φ z C = bootLowerProb T T_boot z (φ ⁻¹' C) := by
  rw [marginalBootLowerProb_apply, marginalBootContour_def,
    conjugateCapacity_possibilityMeasure_marginalContour (bootContour_nonneg T T_boot z)
      (bddAbove_range_bootContour T T_boot z), ← bootLowerProb_apply]

/-! ### 3. Monte Carlo bootstrap concentration, plausibility regions, and marginal IMs -/

/-- Product law $(P_{\mathrm{boot}})^{\otimes B}$ of $B$ independent multinomial count vectors. -/
noncomputable def mcReplicateLaw (n B : ℕ) [NeZero n] : Measure (Fin B → Fin n → ℕ) :=
  Measure.pi fun _ : Fin B ↦ multinomialBootLaw n
lemma mcReplicateLaw_def (n B : ℕ) [NeZero n] :
    mcReplicateLaw n B = Measure.pi fun _ : Fin B ↦ multinomialBootLaw n := by rfl

/-- `mcReplicateLaw n B` is unconditionally a probability measure for all $n \ge 1$ and $B$. -/
instance instIsProbabilityMeasureMcReplicateLaw (n B : ℕ) [NeZero n] :
    IsProbabilityMeasure (mcReplicateLaw n B) := by rw [mcReplicateLaw_def]; infer_instance

private lemma indicator_one_mem_Icc {α : Type*} (S : Set α) (x : α) :
    S.indicator (1 : α → ℝ) x ∈ Set.Icc (0 : ℝ) 1 := by by_cases h : x ∈ S <;> simp [h]
private lemma bddAbove_range_mcBootContour {n B : ℕ} (T : (Fin n → Z) → Θ → ℝ)
    (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (z : Fin n → Z) (ξ : Fin B → Fin n → ℕ) :
    BddAbove (Set.range (mcBootContour T T_boot z ξ)) := ⟨1, by
  rintro _ ⟨ϑ, rfl⟩; rw [mcBootContour_apply]
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  · calc (B : ℝ)⁻¹ * ∑ b : Fin B, (if T z ϑ < T_boot z (ξ b) then (1 : ℝ) else 0)
        ≤ (B : ℝ)⁻¹ * ∑ _b : Fin B, (1 : ℝ) := by gcongr with b; split_ifs <;> norm_num
      _ = 1 := by simp [Nat.cast_ne_zero.mpr hB]⟩
private lemma memLp_pi_indicator_eval {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} {S : Set α} (hS : MeasurableSet S) (i : Fin N) :
    MemLp (fun ω : Fin N → α ↦ S.indicator (1 : α → ℝ) (ω i)) 2 (Measure.pi fun _ : Fin N ↦ μ) :=
  MemLp.of_bound ((measurable_const.indicator hS).comp (measurable_pi_apply i)).aestronglyMeasurable
    1 (Eventually.of_forall fun ω ↦ by by_cases h : ω i ∈ S <;> simp [h])
private lemma integral_pi_indicator_eval {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} {S : Set α} (hS : MeasurableSet S) (i : Fin N) :
    ∫ ω : Fin N → α, S.indicator (1 : α → ℝ) (ω i) ∂(Measure.pi fun _ : Fin N ↦ μ) = μ.real S := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable
      (measurable_const.indicator hS).aestronglyMeasurable,
    (measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq, integral_indicator_one hS]
private lemma integral_pi_indicator_avg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (N : ℕ) [NeZero N] {S : Set α} (hS : MeasurableSet S) :
    ∫ ω : Fin N → α, ((N : ℝ)⁻¹ * ∑ i : Fin N, S.indicator (1 : α → ℝ) (ω i))
      ∂(Measure.pi fun _ : Fin N ↦ μ) = μ.real S := by
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ (memLp_pi_indicator_eval μ hS i).integrable one_le_two]
  simp_rw [integral_pi_indicator_eval μ hS]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
private lemma integral_sq_pi_indicator_avg_sub_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (N : ℕ) [NeZero N] {S : Set α} (hS : MeasurableSet S) :
    ∫ ω : Fin N → α, (((N : ℝ)⁻¹ * ∑ i : Fin N, S.indicator (1 : α → ℝ) (ω i)) - μ.real S) ^ 2
      ∂(Measure.pi fun _ : Fin N ↦ μ) ≤ (N : ℝ)⁻¹ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne N))
  set π : Measure (Fin N → α) := Measure.pi fun _ : Fin N ↦ μ
  let X : Fin N → (Fin N → α) → ℝ := fun i ω ↦ S.indicator (1 : α → ℝ) (ω i)
  have hX_lp (i : Fin N) : MemLp (X i) 2 π := memLp_pi_indicator_eval μ hS i
  have hindep : Pairwise fun i j : Fin N ↦ X i ⟂ᵢ[π] X j := fun i j hij ↦
    (iIndepFun_pi (X := fun _ : Fin N ↦ S.indicator (1 : α → ℝ)) (μ := fun _ : Fin N ↦ μ)
      fun _ ↦ (measurable_const.indicator hS).aemeasurable).indepFun hij
  have hγ (i : Fin N) : ∫ ω, ‖X i ω - μ.real S‖ ^ 2 ∂π ≤ 1 := by
    refine (integral_mono (((hX_lp i).sub (memLp_const _)).integrable_norm_pow two_ne_zero)
      (integrable_const (1 : ℝ)) fun ω ↦ ?_).trans_eq (by simp [probReal_univ])
    have ⟨hi0, hi1⟩ := indicator_one_mem_Icc S (ω i)
    have hp0 : 0 ≤ μ.real S := measureReal_nonneg; have hp1 : μ.real S ≤ 1 := measureReal_le_one
    rw [Real.norm_eq_abs, sq_abs]; dsimp [X]; nlinarith
  simpa only [Real.norm_eq_abs, sq_abs, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin,
    smul_eq_mul, one_div] using TauCeti.integral_norm_finiteMean_sub_sq_le_of_forall_le hX_lp
    (integral_pi_indicator_eval μ hS) hindep hγ
private lemma measureReal_pi_indicator_avg_sub_ge_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (N : ℕ) [NeZero N] {S : Set α} (hS : MeasurableSet S)
    {ε : ℝ} (hε : 0 < ε) : (Measure.pi fun _ : Fin N ↦ μ).real
      {ω : Fin N → α |
        ε ≤ |((N : ℝ)⁻¹ * ∑ i : Fin N, S.indicator (1 : α → ℝ) (ω i)) - μ.real S|} ≤
      (N : ℝ)⁻¹ / ε ^ 2 := by
  set π : Measure (Fin N → α) := Measure.pi fun _ : Fin N ↦ μ
  let f : (Fin N → α) → ℝ :=
    fun ω ↦ ((N : ℝ)⁻¹ * ∑ i : Fin N, S.indicator (1 : α → ℝ) (ω i)) - μ.real S
  have hf_meas : Measurable f := (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.indicator hS).comp (measurable_pi_apply i))).sub_const _
  have hf_int : Integrable (fun ω ↦ ‖f ω‖ ^ 2) π :=
    Integrable.of_bound (hf_meas.norm.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        have h0 : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, S.indicator (1 : α → ℝ) (ω i) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ (indicator_one_mem_Icc S (ω i)).1)
        have h1 : (N : ℝ)⁻¹ * ∑ i : Fin N, S.indicator (1 : α → ℝ) (ω i) ≤ 1 :=
          (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦
            (indicator_one_mem_Icc S (ω i)).2) (by positivity)).trans_eq
            (by simp [Nat.cast_ne_zero.mpr (NeZero.ne N)])
        have hp0 : 0 ≤ μ.real S := measureReal_nonneg; have hp1 : μ.real S ≤ 1 := measureReal_le_one
        simp only [Real.norm_eq_abs, abs_pow, sq_abs]; dsimp [f]; nlinarith)
  have hreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (TauCeti.meas_ge_le_integral_norm_sq_div_sq hf_int hε)).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun ω ↦ sq_nonneg _) (sq_nonneg ε)))
  simp only [Real.norm_eq_abs, sq_abs] at hreal
  exact hreal.trans (div_le_div_of_nonneg_right (integral_sq_pi_indicator_avg_sub_le μ N hS)
    (sq_nonneg ε))
private lemma mcBootContour_eq_indicator_avg {n B : ℕ} (T : (Fin n → Z) → Θ → ℝ)
    (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (z : Fin n → Z) (ξ : Fin B → Fin n → ℕ) (ϑ : Θ) :
    mcBootContour T T_boot z ξ ϑ =
      (B : ℝ)⁻¹ * ∑ b : Fin B, {w : Fin n → ℕ | T z ϑ < T_boot z w}.indicator 1 (ξ b) := by
  rw [mcBootContour_apply]; refine congrArg ((B : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun b _ ↦ ?_)
  by_cases h : T z ϑ < T_boot z (ξ b) <;> simp [h]

/-- Conditional unbiasedness of `mcBootContour` under `mcReplicateLaw n B` for $B \ge 1$. -/
theorem integral_mcBootContour {n B : ℕ} [NeZero n] [NeZero B] (T : (Fin n → Z) → Θ → ℝ)
    (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (z : Fin n → Z) (ϑ : Θ) :
    ∫ ξ, mcBootContour T T_boot z ξ ϑ ∂mcReplicateLaw n B = bootContour T T_boot z ϑ := by
  simp_rw [mcBootContour_eq_indicator_avg, mcReplicateLaw_def, bootContour_eq_measureReal_gt]
  exact integral_pi_indicator_avg (multinomialBootLaw n) B
    (measurable_of_countable (T_boot z) measurableSet_Ioi)

/-- Conditional second-moment concentration $\le B^{-1}$ of `mcBootContour` around `bootContour`. -/
theorem integral_sq_mcBootContour_sub_le {n B : ℕ} [NeZero n] [NeZero B] (T : (Fin n → Z) → Θ → ℝ)
    (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (z : Fin n → Z) (ϑ : Θ) :
    ∫ ξ, (mcBootContour T T_boot z ξ ϑ - bootContour T T_boot z ϑ) ^ 2 ∂mcReplicateLaw n B ≤
      (B : ℝ)⁻¹ := by
  simp_rw [mcBootContour_eq_indicator_avg, mcReplicateLaw_def, bootContour_eq_measureReal_gt]
  exact integral_sq_pi_indicator_avg_sub_le (multinomialBootLaw n) B
    (measurable_of_countable (T_boot z) measurableSet_Ioi)

/-- Conditional Chebyshev tail bound $\le B^{-1} / \varepsilon^2$ for `mcBootContour`. -/
theorem mcReplicateLaw_abs_mcBootContour_sub_ge_le {n B : ℕ} [NeZero n] [NeZero B]
    (T : (Fin n → Z) → Θ → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (z : Fin n → Z) (ϑ : Θ)
    {ε : ℝ} (hε : 0 < ε) : (mcReplicateLaw n B).real
      {ξ : Fin B → Fin n → ℕ | ε ≤ |mcBootContour T T_boot z ξ ϑ - bootContour T T_boot z ϑ|} ≤
      (B : ℝ)⁻¹ / ε ^ 2 := by
  simp_rw [mcBootContour_eq_indicator_avg, mcReplicateLaw_def, bootContour_eq_measureReal_gt]
  exact measureReal_pi_indicator_avg_sub_ge_le (multinomialBootLaw n) B
    (measurable_of_countable (T_boot z) measurableSet_Ioi) hε

/-- Joint product law $P^n \otimes P_{\mathrm{boot}}^{\otimes B}$ of sample and MC replicates. -/
noncomputable def jointMcSampleLaw [MeasurableSpace Z] (P : Measure Z) (n B : ℕ) [NeZero n] :
    Measure ((Fin n → Z) × (Fin B → Fin n → ℕ)) := (sampleLaw P n).prod (mcReplicateLaw n B)
lemma jointMcSampleLaw_def [MeasurableSpace Z] (P : Measure Z) (n B : ℕ) [NeZero n] :
    jointMcSampleLaw P n B = (sampleLaw P n).prod (mcReplicateLaw n B) := by rfl

/-- `jointMcSampleLaw P n B` is a probability measure whenever $P$ is and $n \ge 1$. -/
instance instIsProbabilityMeasureJointMcSampleLaw [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] (n B : ℕ) [NeZero n] :
    IsProbabilityMeasure (jointMcSampleLaw P n B) := by rw [jointMcSampleLaw_def]; infer_instance

private lemma measurable_uncurry_boot [MeasurableSpace Z] {n : ℕ}
    {T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ}
    (hT_boot : ∀ ξ : Fin n → ℕ, Measurable fun z : Fin n → Z ↦ T_boot z ξ) :
    Measurable fun p : (Fin n → Z) × (Fin n → ℕ) ↦ T_boot p.1 p.2 := fun S hS ↦ by
  have heq : (fun p : (Fin n → Z) × (Fin n → ℕ) ↦ T_boot p.1 p.2) ⁻¹' S =
      ⋃ ξ : Fin n → ℕ, ({z : Fin n → Z | T_boot z ξ ∈ S} ×ˢ ({ξ} : Set (Fin n → ℕ))) := by
    ext ⟨z, ξ₀⟩; simp only [mem_preimage, mem_iUnion, mem_prod, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨ξ₀, h, rfl⟩, fun ⟨_, h, hξ⟩ ↦ hξ ▸ h⟩
  rw [heq]; exact MeasurableSet.iUnion fun ξ ↦ (hT_boot ξ hS).prod (measurableSet_singleton ξ)

/-- Joint measurability of $(z, \xi) \mapsto \hat\pi^{\mathrm{boot}}_z(\vartheta)$. -/
theorem measurable_mcBootContour [MeasurableSpace Z] {n B : ℕ} {T : (Fin n → Z) → Θ → ℝ}
    {T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ} {ϑ : Θ} (hT : Measurable fun z : Fin n → Z ↦ T z ϑ)
    (hT_boot : ∀ w : Fin n → ℕ, Measurable fun z : Fin n → Z ↦ T_boot z w) :
    Measurable fun p : (Fin n → Z) × (Fin B → Fin n → ℕ) ↦ mcBootContour T T_boot p.1 p.2 ϑ := by
  have hfun : (fun p : (Fin n → Z) × (Fin B → Fin n → ℕ) ↦ mcBootContour T T_boot p.1 p.2 ϑ) =
      fun p ↦ (B : ℝ)⁻¹ * ∑ b : Fin B, if T p.1 ϑ < T_boot p.1 (p.2 b) then (1 : ℝ) else 0 :=
    funext fun p ↦ mcBootContour_apply T T_boot p.1 p.2 ϑ
  rw [hfun]; refine measurable_const.mul (Finset.measurable_sum Finset.univ fun b _ ↦ ?_)
  have hb : Measurable fun p : (Fin n → Z) × (Fin B → Fin n → ℕ) ↦ T_boot p.1 (p.2 b) :=
    (measurable_uncurry_boot hT_boot).comp
      (measurable_fst.prodMk ((measurable_pi_apply b).comp measurable_snd))
  exact Measurable.ite (measurableSet_lt (hT.comp measurable_fst) hb)
    measurable_const measurable_const

/-- Unconditional Fubini tail bound for the Monte Carlo error under `jointMcSampleLaw P n B`. -/
theorem jointMcSampleLaw_abs_mcBootContour_sub_ge_le [MeasurableSpace Z] {P : Measure Z}
    [IsProbabilityMeasure P] {n B : ℕ} [NeZero n] [NeZero B] {T : (Fin n → Z) → Θ → ℝ}
    {T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ} {ϑ : Θ} (hT : Measurable fun z : Fin n → Z ↦ T z ϑ)
    (hT_boot : ∀ w : Fin n → ℕ, Measurable fun z : Fin n → Z ↦ T_boot z w) {ε : ℝ} (hε : 0 < ε) :
    (jointMcSampleLaw P n B).real
      {p | ε ≤ |mcBootContour T T_boot p.1 p.2 ϑ - bootContour T T_boot p.1 ϑ|} ≤
      (B : ℝ)⁻¹ / ε ^ 2 := by
  let Ωp := (Fin n → Z) × (Fin B → Fin n → ℕ)
  set E : Set Ωp := {p | ε ≤ |mcBootContour T T_boot p.1 p.2 ϑ - bootContour T T_boot p.1 ϑ|}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (((measurable_mcBootContour hT hT_boot).sub
      ((measurable_bootContour hT hT_boot).comp measurable_fst)).norm)
  have hf_int : Integrable (E.indicator (1 : Ωp → ℝ))
      ((sampleLaw P n).prod (mcReplicateLaw n B)) := (integrable_const (1 : ℝ)).indicator hE
  rw [← integral_indicator_one hE, jointMcSampleLaw_def, integral_prod _ hf_int]
  refine (integral_mono hf_int.integral_prod_left (integrable_const ((B : ℝ)⁻¹ / ε ^ 2))
    fun z ↦ ?_).trans_eq (by simp [probReal_univ])
  have hS_z : MeasurableSet
      {ξ : Fin B → Fin n → ℕ | ε ≤ |mcBootContour T T_boot z ξ ϑ - bootContour T T_boot z ϑ|} :=
    measurableSet_le measurable_const (measurable_of_countable _)
  change ∫ ξ, {ξ | ε ≤ |mcBootContour T T_boot z ξ ϑ - bootContour T T_boot z ϑ|}.indicator
    (1 : (Fin B → Fin n → ℕ) → ℝ) ξ ∂mcReplicateLaw n B ≤ _
  rw [integral_indicator_one hS_z]; exact mcReplicateLaw_abs_mcBootContour_sub_ge_le T T_boot z ϑ hε

end FiniteSample

section AsymptoticValidity

variable {Z Θ : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]
  {T : (m : ℕ) → (Fin (m + 1) → Z) → Θ → ℝ}
  {T_boot : (m : ℕ) → (Fin (m + 1) → Z) → (Fin (m + 1) → ℕ) → ℝ} {θ : Θ}
  (hT : ∀ m : ℕ, Measurable fun z : Fin (m + 1) → Z ↦ T m z θ)
  (hT_boot : ∀ (m : ℕ) (ξ : Fin (m + 1) → ℕ), Measurable fun z : Fin (m + 1) → Z ↦ T_boot m z ξ)
  [∀ m : ℕ, NullSingletonClass (pivotLaw P (T m) θ)] (hcons : IsBootstrapConsistent P T T_boot θ)
include hT hT_boot hcons

/-- Asymptotic uniformity: under atomless exact pivot laws and `IsBootstrapConsistent`,
`bootContour` at $\theta$ converges in distribution to $\mathrm{Unif}(0, 1)$. -/
theorem tendstoInDistribution_bootContour :
    TendstoInDistribution (fun m z ↦ bootContour (T m) (T_boot m) z θ) atTop (id : ℝ → ℝ)
      (fun m ↦ sampleLaw P (m + 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have horacle : TendstoInDistribution (fun m z ↦ oracleContour P (T m) θ z θ) atTop (id : ℝ → ℝ)
      (fun m ↦ sampleLaw P (m + 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    refine ⟨fun m ↦ ?_, measurable_id.aemeasurable,
      tendsto_const_nhds.congr fun m ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
    · have hfun : (fun z ↦ oracleContour P (T m) θ z θ) =
          (fun t : ℝ ↦ 1 - cdf (pivotLaw P (T m) θ) t) ∘ fun z ↦ T m z θ := by
        ext z; rw [Function.comp_apply, oracleContour_apply, pivotCdf_def]
      rw [hfun]
      exact ((measurable_const.sub (monotone_cdf _).measurable).comp (hT m)).aemeasurable
    · change (volume.restrict (Set.Icc (0 : ℝ) 1)).map (id : ℝ → ℝ) =
        (sampleLaw P (m + 1)).map (fun z ↦ oracleContour P (T m) θ z θ)
      rw [Measure.map_id, map_oracleContour_eq_volume_restrict (hT m).aemeasurable]
  refine tendstoInDistribution_of_tendsto_measure_dist_ge horacle
    (fun m ↦ (measurable_bootContour (hT m) (hT_boot m)).aemeasurable) fun ε hε ↦ ?_
  simpa only [Real.dist_eq] using tendsto_measureReal_abs_bootContour_sub_oracleContour hcons ε hε

/-- Exact sublevel convergence $(P^{m+1})^{\mathrm{r}}\{\pi^{\mathrm{boot}}_{Z^{m+1}}(\theta) \le
\alpha\} \to \alpha$ for $\alpha \in [0, 1]$. -/
theorem tendsto_bootContour_measureReal_le {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ (sampleLaw P (m + 1)).real
      {z | bootContour (T m) (T_boot m) z θ ≤ α}) atTop (𝓝 α) :=
  tendsto_measureReal_le_of_tendstoInDistribution_Icc
    (fun m ↦ measurable_bootContour (hT m) (hT_boot m))
    (tendstoInDistribution_bootContour hT hT_boot hcons) hα

/-- Asymptotic upper-probability validity: for $\alpha \in [0, 1]$ and $A \ni \theta$,
$\limsup_{m \to \infty} (P^{m+1})^{\mathrm{r}}\{\overline{\Pi}^{\mathrm{boot}}(A) \le \alpha\}
\le \alpha$. -/
theorem limsup_bootUpperProb_measureReal_le {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {A : Set Θ}
    (hθ : θ ∈ A) : Filter.limsup (fun m : ℕ ↦ (sampleLaw P (m + 1)).real
      {z | bootUpperProb (T m) (T_boot m) z A ≤ α}) atTop ≤ α :=
  (limsup_measureReal_mono (fun m ↦ sampleLaw P (m + 1)) fun m z hz ↦
    (apply_le_possibilityMeasure (bddAbove_image_of_bddAbove_range
      (bddAbove_range_bootContour (T m) (T_boot m) z) A) hθ).trans
      (by rwa [← bootUpperProb_apply])).trans_eq
    (tendsto_bootContour_measureReal_le hT hT_boot hcons hα).limsup_eq

/-- Asymptotic conjugate lower-probability validity: for $\alpha \in [0, 1]$ and $A \not\ni \theta$,
$\limsup_{m \to \infty} (P^{m+1})^{\mathrm{r}}\{1 - \alpha < \underline{\Pi}^{\mathrm{boot}}(A)\}
\le \alpha$. -/
theorem limsup_bootLowerProb_measureReal_gt_le {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {A : Set Θ}
    (hθ : θ ∉ A) : Filter.limsup (fun m : ℕ ↦ (sampleLaw P (m + 1)).real
      {z | 1 - α < bootLowerProb (T m) (T_boot m) z A}) atTop ≤ α := by
  have heq (m : ℕ) (z : Fin (m + 1) → Z) : bootLowerProb (T m) (T_boot m) z A =
      conjugateCapacity (bootUpperProb (T m) (T_boot m) z) A := by
    rw [bootLowerProb_apply, bootUpperProb_def]
  simp_rw [heq]
  exact (limsup_upper_le_iff_conjugateCapacity (fun m ↦ sampleLaw P (m + 1))
    (fun m ↦ bootUpperProb (T m) (T_boot m)) θ).mp
    (fun _ hβ _ hB ↦ limsup_bootUpperProb_measureReal_le hT hT_boot hcons hβ hB) α hα A hθ

/-- Strong uniform post-data asymptotic limit across all true assertions $A \ni \theta$. -/
theorem tendsto_exists_bootUpperProb_measureReal_le {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ (sampleLaw P (m + 1)).real
      {z | ∃ A : Set Θ, θ ∈ A ∧ bootUpperProb (T m) (T_boot m) z A ≤ α}) atTop (𝓝 α) := by
  simp_rw [setOf_exists_mem_and_bootUpperProb_le]
  exact tendsto_bootContour_measureReal_le hT hT_boot hcons hα

/-- Exact bootstrap plausibility-region nominal $(1 - \alpha)$ coverage limit. -/
theorem tendsto_bootPlausibilityRegion_mem_measureReal {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ (sampleLaw P (m + 1)).real
      {z | θ ∈ contourPlausibilityRegion (bootContour (T m) (T_boot m)) α z})
      atTop (𝓝 (1 - α)) := by
  simp_rw [mem_contourPlausibilityRegion_iff]
  exact tendsto_measureReal_gt_of_tendstoInDistribution_Icc
    (fun m ↦ measurable_bootContour (hT m) (hT_boot m))
    (tendstoInDistribution_bootContour hT hT_boot hcons) hα

/-- Joint sample-and-Monte-Carlo asymptotic uniformity under `jointMcSampleLaw P (m + 1) (B m)`. -/
theorem tendstoInDistribution_mcBootContour {B : ℕ → ℕ} [∀ m : ℕ, NeZero (B m)]
    (hB : Tendsto B atTop atTop) : TendstoInDistribution
      (fun m (p : (Fin (m + 1) → Z) × (Fin (B m) → Fin (m + 1) → ℕ)) ↦
        mcBootContour (T m) (T_boot m) p.1 p.2 θ)
      atTop (id : ℝ → ℝ) (fun m ↦ jointMcSampleLaw P (m + 1) (B m))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hboot_joint : TendstoInDistribution
      (fun m (p : (Fin (m + 1) → Z) × (Fin (B m) → Fin (m + 1) → ℕ)) ↦
        bootContour (T m) (T_boot m) p.1 θ)
      atTop (id : ℝ → ℝ) (fun m ↦ jointMcSampleLaw P (m + 1) (B m))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    refine ⟨fun m ↦ ((measurable_bootContour (hT m) (hT_boot m)).comp measurable_fst).aemeasurable,
      measurable_id.aemeasurable, (tendstoInDistribution_bootContour hT hT_boot hcons).tendsto.congr
      fun m ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
    change (sampleLaw P (m + 1)).map (fun z ↦ bootContour (T m) (T_boot m) z θ) =
      (jointMcSampleLaw P (m + 1) (B m)).map ((fun z ↦ bootContour (T m) (T_boot m) z θ) ∘ Prod.fst)
    rw [jointMcSampleLaw_def, ← Measure.map_map (measurable_bootContour (hT m) (hT_boot m))
      measurable_fst, (measurePreserving_fst (μ := sampleLaw P (m + 1))
        (ν := mcReplicateLaw (m + 1) (B m))).map_eq]
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hboot_joint
    (fun m ↦ (measurable_mcBootContour (hT m) (hT_boot m)).aemeasurable) fun ε hε ↦ ?_
  have hinv : Tendsto (fun m : ℕ ↦ ((B m : ℝ)⁻¹) / ε ^ 2) atTop (𝓝 0) := by
    simpa [zero_div] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hB)).div_const (ε ^ 2)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hinv
  simpa only [Real.dist_eq] using
    jointMcSampleLaw_abs_mcBootContour_sub_ge_le (P := P) (B := B m) (hT m) (hT_boot m) hε

/-- Joint sample-and-Monte-Carlo nominal $(1 - \alpha)$ plausibility-region coverage limit. -/
theorem tendsto_mcBootPlausibilityRegion_mem_measureReal {B : ℕ → ℕ} [∀ m : ℕ, NeZero (B m)]
    (hB : Tendsto B atTop atTop) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ (jointMcSampleLaw P (m + 1) (B m)).real
      {p : (Fin (m + 1) → Z) × (Fin (B m) → Fin (m + 1) → ℕ) |
        θ ∈ {ϑ : Θ | α < mcBootContour (T m) (T_boot m) p.1 p.2 ϑ}}) atTop (𝓝 (1 - α)) :=
  tendsto_measureReal_gt_of_tendstoInDistribution_Icc
    (fun m ↦ measurable_mcBootContour (hT m) (hT_boot m))
    (tendstoInDistribution_mcBootContour hT hT_boot hcons hB) hα

/-- Asymptotic upper-probability validity for `marginalBootUpperProb` on $C \ni \varphi(\theta)$. -/
theorem limsup_marginalBootUpperProb_measureReal_le {Φ : Type*} (φ : Θ → Φ)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {C : Set Φ} (hφ : φ θ ∈ C) :
    Filter.limsup (fun m : ℕ ↦ (sampleLaw P (m + 1)).real
      {z | marginalBootUpperProb (T m) (T_boot m) φ z C ≤ α}) atTop ≤ α := by
  simp_rw [marginalBootUpperProb_eq_preimage]
  exact limsup_bootUpperProb_measureReal_le hT hT_boot hcons hα hφ

/-- Asymptotic lower-probability validity for `marginalBootLowerProb` on $C \not\ni
\varphi(\theta)$. -/
theorem limsup_marginalBootLowerProb_measureReal_gt_le {Φ : Type*} (φ : Θ → Φ)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {C : Set Φ} (hφ : φ θ ∉ C) :
    Filter.limsup (fun m : ℕ ↦ (sampleLaw P (m + 1)).real
      {z | 1 - α < marginalBootLowerProb (T m) (T_boot m) φ z C}) atTop ≤ α := by
  simp_rw [marginalBootLowerProb_eq_preimage]
  exact limsup_bootLowerProb_measureReal_gt_le hT hT_boot hcons hα hφ

/-- Asymptotic nominal coverage $\liminf \ge 1 - \alpha$ for marginal bootstrap plausibility
regions. -/
theorem liminf_marginalBootPlausibilityRegion_mem_measureReal_ge {Φ : Type*} (φ : Θ → Φ)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ Filter.liminf (fun m : ℕ ↦ (sampleLaw P (m + 1)).real
      {z | φ θ ∈ contourPlausibilityRegion (marginalBootContour (T m) (T_boot m) φ) α z})
      atTop := by
  rw [← (tendsto_bootPlausibilityRegion_mem_measureReal hT hT_boot hcons hα).liminf_eq]
  refine liminf_measureReal_mono (fun m ↦ sampleLaw P (m + 1)) fun m z hz ↦ ?_
  rw [mem_ofPred_eq, mem_contourPlausibilityRegion_iff] at hz ⊢; rw [marginalBootContour_apply]
  exact hz.trans_le (le_marginalContour_apply (bddAbove_range_bootContour (T m) (T_boot m) z) φ θ)

/-- Joint sample-and-MC asymptotic nominal coverage $\liminf \ge 1 - \alpha$ for marginal
plausibility regions. -/
theorem liminf_marginalMcBootPlausibilityRegion_mem_measureReal_ge {Φ : Type*} (φ : Θ → Φ)
    {B : ℕ → ℕ} [∀ m : ℕ, NeZero (B m)] (hB : Tendsto B atTop atTop)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ Filter.liminf (fun m : ℕ ↦ (jointMcSampleLaw P (m + 1) (B m)).real
      {p | φ θ ∈ contourPlausibilityRegion
        (fun q ↦ marginalMcBootContour (T m) (T_boot m) φ q.1 q.2) α p}) atTop := by
  rw [← (tendsto_mcBootPlausibilityRegion_mem_measureReal hT hT_boot hcons hB hα).liminf_eq]
  refine liminf_measureReal_mono (fun m ↦ jointMcSampleLaw P (m + 1) (B m)) fun m p hp ↦ ?_
  rw [mem_ofPred_eq, mem_ofPred_eq] at hp
  rw [mem_ofPred_eq, mem_contourPlausibilityRegion_iff, marginalMcBootContour_apply]
  exact hp.trans_le (le_marginalContour_apply
    (bddAbove_range_mcBootContour (T m) (T_boot m) p.1 p.2) φ θ)

end AsymptoticValidity

/-! ### 4. Intended-domain non-vacuity witness on $\mathbb{R}$ (`gaussianReal 0 1`, $\theta = 0$) -/

/-- Absolute first-coordinate discrepancy $T_m(z, \vartheta) = |z_0 - \vartheta|$. -/
def absFirstDiscrepancy (m : ℕ) (z : Fin (m + 1) → ℝ) (ϑ : ℝ) : ℝ := |z 0 - ϑ|
lemma absFirstDiscrepancy_def (m : ℕ) :
    absFirstDiscrepancy m = fun (z : Fin (m + 1) → ℝ) (ϑ : ℝ) ↦ |z 0 - ϑ| := by rfl
@[simp, grind =] lemma absFirstDiscrepancy_apply (m : ℕ) (z : Fin (m + 1) → ℝ) (ϑ : ℝ) :
    absFirstDiscrepancy m z ϑ = |z 0 - ϑ| := by rfl

/-- Modular index selector $\sum_{j \in \mathrm{Fin}(n + 1)} \xi_j \cdot j$ in `Fin (n + 1)`. -/
def multinomialIdx {n : ℕ} (ξ : Fin (n + 1) → ℕ) : Fin (n + 1) := ∑ j : Fin (n + 1), ξ j • j
lemma multinomialIdx_def {n : ℕ} :
    multinomialIdx (n := n) = fun ξ : Fin (n + 1) → ℕ ↦ ∑ j : Fin (n + 1), ξ j • j := by rfl
@[simp, grind =] lemma multinomialIdx_apply {n : ℕ} (ξ : Fin (n + 1) → ℕ) :
    multinomialIdx ξ = ∑ j : Fin (n + 1), ξ j • j := by rfl

/-- Multinomial bootstrap discrepancy $|z_{\mathrm{multinomialIdx}(\xi)}|$ on `Fin (m + 1) → ℝ`. -/
def absMultinomialBootDiscrepancy (m : ℕ) (z : Fin (m + 1) → ℝ) (ξ : Fin (m + 1) → ℕ) : ℝ :=
  |z (multinomialIdx ξ)|
lemma absMultinomialBootDiscrepancy_def (m : ℕ) :
    absMultinomialBootDiscrepancy m =
      fun (z : Fin (m + 1) → ℝ) (ξ : Fin (m + 1) → ℕ) ↦ |z (multinomialIdx ξ)| := by rfl
@[simp, grind =] lemma absMultinomialBootDiscrepancy_apply (m : ℕ) (z : Fin (m + 1) → ℝ)
    (ξ : Fin (m + 1) → ℕ) : absMultinomialBootDiscrepancy m z ξ = |z (multinomialIdx ξ)| := by rfl

private lemma pivotLaw_absFirstDiscrepancy_zero (P : Measure ℝ) [IsProbabilityMeasure P] (m : ℕ) :
    pivotLaw P (absFirstDiscrepancy m) 0 = P.map abs := by
  have heval : (sampleLaw P (m + 1)).map (fun f : Fin (m + 1) → ℝ ↦ f 0) = P := by
    rw [sampleLaw_def]; exact (measurePreserving_eval (fun _ : Fin (m + 1) ↦ P) 0).map_eq
  have hcomp : (fun z : Fin (m + 1) → ℝ ↦ absFirstDiscrepancy m z 0) =
      abs ∘ fun f : Fin (m + 1) → ℝ ↦ f 0 := by ext z; simp [absFirstDiscrepancy_apply]
  have hm0 : Measurable (fun f : Fin (m + 1) → ℝ ↦ f 0) := measurable_pi_apply 0
  rw [pivotLaw_def, hcomp, ← Measure.map_map continuous_abs.measurable hm0, heval]
private lemma nullSingletonClass_map_abs {ν : Measure ℝ} [NullSingletonClass ν] :
    NullSingletonClass (ν.map abs) := ⟨fun t ↦ by
  rw [Measure.map_apply continuous_abs.measurable (measurableSet_singleton t)]
  refine measure_mono_null (t := {t} ∪ {-t}) (fun x hx ↦ ?_)
    (measure_union_null (measure_singleton _) (measure_singleton _))
  simp only [mem_preimage, mem_singleton_iff, mem_union] at hx ⊢
  exact (abs_cases x).elim (fun ⟨h1, _⟩ ↦ Or.inl (h1 ▸ hx)) (fun ⟨h1, _⟩ ↦ Or.inr (by linarith))⟩

/-- `pivotLaw (gaussianReal 0 1) (absFirstDiscrepancy m) 0` is atomless for every $m$. -/
instance instNullSingletonClassPivotLawGaussianAbs (m : ℕ) :
    NullSingletonClass (pivotLaw (gaussianReal 0 1) (absFirstDiscrepancy m) 0) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [pivotLaw_absFirstDiscrepancy_zero]; exact nullSingletonClass_map_abs

private lemma bootPivotCdf_absMultinomialBootDiscrepancy_eq (m : ℕ) (z : Fin (m + 1) → ℝ) (t : ℝ) :
    bootPivotCdf (absMultinomialBootDiscrepancy m) z t =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + 1), {x : ℝ | |x| ≤ t}.indicator 1 (z j) := by
  classical
  let g : Fin (m + 1) → ℝ := fun j ↦ {x : ℝ | |x| ≤ t}.indicator 1 (z j)
  let ψ : (Fin (m + 1) × (Fin m → Fin (m + 1))) ≃ (Fin (m + 1) → Fin (m + 1)) :=
    Fin.consEquiv fun _ : Fin (m + 1) ↦ Fin (m + 1)
  have hsum : ∑ k : Fin (m + 1) → Fin (m + 1), g (∑ i : Fin (m + 1), k i) =
      ((Fintype.card (Fin m → Fin (m + 1)) : ℕ) : ℝ) * ∑ j : Fin (m + 1), g j := by
    rw [← Equiv.sum_comp ψ, Fintype.sum_prod_type_right]
    have hinner (r : Fin m → Fin (m + 1)) :
        (∑ a : Fin (m + 1), g (∑ i : Fin (m + 1), ψ (a, r) i)) = ∑ j : Fin (m + 1), g j := by
      have harg (a : Fin (m + 1)) : (∑ i : Fin (m + 1), ψ (a, r) i) = a + ∑ i : Fin m, r i := by
        rw [Fin.sum_univ_succ]; simp [ψ]
      simp_rw [harg]; exact Equiv.sum_comp (Equiv.addRight (∑ i : Fin m, r i)) g
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : ((Fintype.card (Fin (m + 1) → Fin (m + 1)) : ℕ) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * ((Fintype.card (Fin m → Fin (m + 1)) : ℕ) : ℝ) := by
    have hc := Fintype.card_congr ψ
    rw [Fintype.card_prod, Fintype.card_fin] at hc; exact_mod_cast hc.symm
  have hpos_m : ((Fintype.card (Fin m → Fin (m + 1)) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrc (k : Fin (m + 1) → Fin (m + 1)) :
      multinomialIdx (resampleCount k) = ∑ i : Fin (m + 1), k i := by
    rw [multinomialIdx_apply]; exact (sum_comp_eq_sum_resampleCount_smul k id).symm
  rw [bootPivotCdf_eq_sum]
  have hbody : (∑ k : Fin (m + 1) → Fin (m + 1),
      if absMultinomialBootDiscrepancy m z (resampleCount k) ≤ t then (1 : ℝ) else 0) =
      ∑ k : Fin (m + 1) → Fin (m + 1), g (∑ i : Fin (m + 1), k i) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [absMultinomialBootDiscrepancy_apply, hrc]; dsimp [g]
      by_cases h : |z (∑ i, k i)| ≤ t <;> simp [h]
  rw [hbody, hsum, hcard, mul_inv, mul_assoc, inv_mul_cancel_left₀ hpos_m]

/-- Uniform Kolmogorov bootstrap consistency of `(gaussianReal 0 1, absFirstDiscrepancy,
absMultinomialBootDiscrepancy, 0)` on $\mathbb{R}$. -/
theorem isBootstrapConsistent_gaussianReal_abs :
    IsBootstrapConsistent (gaussianReal 0 1) absFirstDiscrepancy
      absMultinomialBootDiscrepancy 0 := by
  rw [isBootstrapConsistent_iff]; intro ε hε
  set ν : Measure ℝ := (gaussianReal 0 1).map abs
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff continuous_abs.measurable.aemeasurable).mpr inferInstance
  have : NullSingletonClass ν := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact nullSingletonClass_map_abs
  have hpivot (m : ℕ) : (pivotCdf (gaussianReal 0 1) (absFirstDiscrepancy m) 0 : ℝ → ℝ) = cdf ν :=
    by rw [pivotCdf_def, pivotLaw_absFirstDiscrepancy_zero]
  let η : ℝ := ε / 3; have hη : 0 < η := by positivity
  obtain ⟨r, grid, hgrid⟩ := exists_kolmogorovCdfDist_grid_bound (monotone_cdf ν)
    (Measure.continuous_cdf_of_noAtoms ν) (tendsto_cdf_atBot (μ := ν))
    (tendsto_cdf_atTop (μ := ν)) hη
  have hsum_zero : Tendsto (fun m : ℕ ↦
      ∑ _l : Fin (r + 2), (((m + 1 : ℕ) : ℝ)⁻¹ / η ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ)⁻¹) / η ^ 2) atTop (𝓝 0) := by
      simpa [zero_div] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).div_const (η ^ 2)
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin (r + 2))) fun _ _ ↦ h1
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hsum_zero
  have hsub : {z : Fin (m + 1) → ℝ |
      ε ≤ kolmogorovCdfDist (pivotCdf (gaussianReal 0 1) (absFirstDiscrepancy m) 0)
        (bootPivotCdf (absMultinomialBootDiscrepancy m) z)} ⊆
      ⋃ l ∈ (Finset.univ : Finset (Fin (r + 2))),
        {z | η ≤ |bootPivotCdf (absMultinomialBootDiscrepancy m) z (grid l) - cdf ν (grid l)|} := by
    intro z hz; rw [mem_ofPred_eq, hpivot m, kolmogorovCdfDist_comm] at hz
    simp only [Finset.mem_univ, mem_iUnion, exists_true_left, mem_ofPred_eq]
    by_contra! hall
    have hle := hgrid (bootPivotCdf (absMultinomialBootDiscrepancy m) z)
      (by rw [bootPivotCdf_def]; exact monotone_cdf _)
      (fun x ↦ by rw [bootPivotCdf_def]; exact (isCdf_cdf _).mem_Icc x) (fun l ↦ (hall l).le)
    dsimp [η] at hle; linarith
  refine ((measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le Finset.univ _)).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  have hS : MeasurableSet {x : ℝ | |x| ≤ grid l} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hH_val : cdf ν (grid l) = (gaussianReal 0 1).real {x : ℝ | |x| ≤ grid l} := by
    dsimp [ν]; rw [cdf_eq_real, map_measureReal_apply continuous_abs.measurable measurableSet_Iic]
    rfl
  rw [sampleLaw_def, hH_val]
  simpa only [bootPivotCdf_absMultinomialBootDiscrepancy_eq] using
    measureReal_pi_indicator_avg_sub_ge_le (gaussianReal 0 1) (m + 1) hS hη

/-- Intended-domain joint non-vacuity witness on $\mathbb{R}$: `P = gaussianReal 0 1` at
$\theta = 0$ jointly satisfies all hypotheses of `tendstoInDistribution_bootContour` and achieves
asymptotic $\mathrm{Unif}(0, 1)$ contour convergence and $(1 - \alpha)$ region coverage. -/
theorem gaussianAbsBootstrapValid :
    IsProbabilityMeasure (gaussianReal 0 1) ∧
    (∀ m : ℕ, Measurable fun z : Fin (m + 1) → ℝ ↦ absFirstDiscrepancy m z 0) ∧
    (∀ (m : ℕ) (ξ : Fin (m + 1) → ℕ),
      Measurable fun z : Fin (m + 1) → ℝ ↦ absMultinomialBootDiscrepancy m z ξ) ∧
    (∀ m : ℕ, NullSingletonClass (pivotLaw (gaussianReal 0 1) (absFirstDiscrepancy m) 0)) ∧
    IsBootstrapConsistent (gaussianReal 0 1) absFirstDiscrepancy absMultinomialBootDiscrepancy 0 ∧
    TendstoInDistribution
      (fun m z ↦ bootContour (absFirstDiscrepancy m) (absMultinomialBootDiscrepancy m) z 0)
      atTop (id : ℝ → ℝ) (fun m ↦ sampleLaw (gaussianReal 0 1) (m + 1))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun m : ℕ ↦ (sampleLaw (gaussianReal 0 1) (m + 1)).real
        {z | (0 : ℝ) ∈ contourPlausibilityRegion
          (bootContour (absFirstDiscrepancy m) (absMultinomialBootDiscrepancy m)) α z})
        atTop (𝓝 (1 - α))) := by
  have hT (m : ℕ) : Measurable fun z : Fin (m + 1) → ℝ ↦ absFirstDiscrepancy m z 0 := by
    rw [absFirstDiscrepancy_def]
    exact continuous_abs.measurable.comp ((measurable_pi_apply 0).sub_const 0)
  have hT_boot (m : ℕ) (ξ : Fin (m + 1) → ℕ) :
      Measurable fun z : Fin (m + 1) → ℝ ↦ absMultinomialBootDiscrepancy m z ξ := by
    rw [absMultinomialBootDiscrepancy_def]
    exact continuous_abs.measurable.comp (measurable_pi_apply (multinomialIdx ξ))
  have hcons := isBootstrapConsistent_gaussianReal_abs
  exact ⟨inferInstance, hT, hT_boot, instNullSingletonClassPivotLawGaussianAbs, hcons,
    tendstoInDistribution_bootContour hT hT_boot hcons, fun α hα ↦
      tendsto_bootPlausibilityRegion_mem_measureReal hT hT_boot hcons hα⟩

end Papers.arxiv_2112_10232
