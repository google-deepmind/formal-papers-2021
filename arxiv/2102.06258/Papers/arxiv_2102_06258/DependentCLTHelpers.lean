module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G. Hart, Kevin R. Olding, A. M. G.
   Cox, Olga Isupova, J. H. P. Dawes, "Using Echo State Networks to Approximate Value Functions
   for Control", arXiv:2102.06258 (v2), https://arxiv.org/abs/2102.06258. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MDependentProcess
public import PaperLib.Probability.Ergodic.StationaryProcess
public import PaperLib.Statistics.TimeSeries.Mixing
public import PaperLib.Statistics.TimeSeries.MixingMoments
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2102_06258.Defs

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.TimeSeries.MixingCLT
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Bridging Helpers for Stationary $m$-Dependent and $\alpha$-Mixing CLTs

Internal bridging lemmas connecting `Papers.arxiv_2102_06258.IsStationaryProcess` on
`SeqSpace d = (ℝ^d)^ℤ` to `PaperLib`'s two-sided `m`-dependent CLT (`MultivariateMDependent`)
and one-sided Billingsley $\alpha$-mixing CLT (`MixingCLT`, `MixingMoments`).
-/

open MeasureTheory Filter Topology ProbabilityTheory PaperLib.ProbabilityTheory
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2102_06258

public section

variable {d : ℕ}

private lemma measurePreserving_timeShift_zpow_aux {μ : Measure (SeqSpace d)}
    (hstat : IsStationaryProcess μ) (m : ℤ) : MeasurePreserving (timeShift d ^ m) μ μ := by
  have hmp : MeasurePreserving (timeShift d) μ μ := isStationaryProcess_iff.mp hstat
  let e : SeqSpace d ≃ᵐ SeqSpace d := (timeShift d).toMeasurableEquiv
  have he : MeasurePreserving e μ μ := hmp
  have hsymm : MeasurePreserving (timeShift d).symm μ μ := he.symm
  induction m using Int.induction_on with
  | zero =>
    have h0 : ⇑(timeShift d ^ (0 : ℤ)) = id := by
      funext z j; simp only [timeShift_zpow_apply, add_zero, id_eq]
    rw [h0]; exact MeasurePreserving.id μ
  | succ k ih =>
    have hcomp :
        ⇑(timeShift d ^ ((k : ℤ) + 1)) = ⇑(timeShift d) ∘ ⇑(timeShift d ^ (k : ℤ)) := by
      funext z j
      simp only [Function.comp_apply, timeShift_apply, timeShift_zpow_apply]
      congr 1; ring
    rw [hcomp]; exact hmp.comp ih
  | pred k ih =>
    have hcomp :
        ⇑(timeShift d ^ (-(k : ℤ) - 1)) = ⇑(timeShift d).symm ∘ ⇑(timeShift d ^ (-(k : ℤ))) := by
      funext z j
      simp only [Function.comp_apply, timeShift_symm_apply, timeShift_zpow_apply]
      congr 1; ring
    rw [hcomp]; exact hsymm.comp ih

private lemma identDistrib_eval_aux {μ : Measure (SeqSpace d)}
    (hstat : IsStationaryProcess μ) (m : ℤ) :
    IdentDistrib (fun z : SeqSpace d ↦ z m) (fun z : SeqSpace d ↦ z 0) μ μ := by
  have hmp := measurePreserving_timeShift_zpow_aux hstat m
  have hcomp : (fun z : SeqSpace d ↦ z m) = (fun z : SeqSpace d ↦ z 0) ∘ ⇑(timeShift d ^ m) := by
    funext z; simp only [Function.comp_apply, timeShift_zpow_apply, zero_add]
  refine ⟨(measurable_pi_apply m).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
  rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) hmp.measurable, hmp.map_eq]

/-! ### $m$-Dependent Bridging Lemmas -/

lemma isIntStationaryProcess_shifted_centered {μ : Measure (SeqSpace d)}
    (hstat : IsStationaryProcess μ) (i : ℤ) (c : EuclideanSpace ℝ (Fin d)) :
    IsIntStationaryProcess (fun (t : ℤ) (z : SeqSpace d) ↦ z (i + t - 1) - c) μ := by
  rw [isIntStationaryProcess_iff]
  have hmeas : ∀ t : ℤ,
      Measurable (fun z : SeqSpace d ↦ z (i + t - 1) - c) := fun t ↦
    (measurable_pi_apply (i + t - 1)).sub measurable_const
  refine ⟨fun t ↦ (hmeas t).aemeasurable, ?_⟩
  let g : SeqSpace d → SeqSpace d := fun z t ↦ z (i + t - 1) - c
  have hmp_shift : MeasurePreserving (timeShift d ^ (i - 1)) μ μ :=
    measurePreserving_timeShift_zpow_aux hstat (i - 1)
  have hg_comp : g = (fun y : SeqSpace d ↦ fun t : ℤ ↦ y t - c) ∘ ⇑(timeShift d ^ (i - 1)) := by
    funext z t
    simp only [g, Function.comp_apply, timeShift_zpow_apply]
    have hidx : t + (i - 1) = i + t - 1 := by ring
    rw [hidx]
  have hsub_meas : Measurable (fun (y : SeqSpace d) (t : ℤ) ↦ y t - c) :=
    Measurable.of_eval fun t ↦ (measurable_pi_apply t).sub measurable_const
  have hsub_comm :
      intShift (EuclideanSpace ℝ (Fin d)) ∘ (fun (y : SeqSpace d) (t : ℤ) ↦ y t - c) =
        (fun (y : SeqSpace d) (t : ℤ) ↦ y t - c) ∘ ⇑(timeShift d) := by
    funext y t
    simp [intShift, timeShift_apply]
  have hmap_eq : μ.map g = μ.map (fun (y : SeqSpace d) (t : ℤ) ↦ y t - c) := by
    rw [hg_comp, ← Measure.map_map hsub_meas hmp_shift.measurable, hmp_shift.map_eq]
  rw [show (fun (z : SeqSpace d) (t : ℤ) ↦ z (i + t - 1) - c) = g from rfl, hmap_eq]
  refine ⟨measurable_intShift, ?_⟩
  rw [Measure.map_map measurable_intShift hsub_meas, hsub_comm,
    ← Measure.map_map hsub_meas (isStationaryProcess_iff.mp hstat).measurable,
    (isStationaryProcess_iff.mp hstat).map_eq]

lemma isMDependentProcess_shifted_centered {μ : Measure (SeqSpace d)} {m : ℕ}
    (hmdep : IsMDependentProcess (fun k : ℤ ↦ fun z : SeqSpace d ↦ z k) μ m)
    (i : ℤ) (c : EuclideanSpace ℝ (Fin d)) :
    IsMDependentProcess (fun (t : ℤ) (z : SeqSpace d) ↦ z (i + t - 1) - c) μ m := by
  rw [isMDependentProcess_iff]
  intro a b c' d' hab hcd hsep
  let X₀ : ℤ → SeqSpace d → EuclideanSpace ℝ (Fin d) := fun k z ↦ z k
  let X₁ : ℤ → SeqSpace d → EuclideanSpace ℝ (Fin d) := fun t z ↦ z (i + t - 1) - c
  have hsub (u v : ℤ) :
      TauCeti.Probability.blockSigma X₁ (Set.Icc u v) ≤
        TauCeti.Probability.blockSigma X₀ (Set.Icc (u + (i - 1)) (v + (i - 1))) := by
    rw [TauCeti.Probability.blockSigma_le_iff]
    intro t ht
    simp only [Set.mem_Icc] at ht
    have ht' : i + t - 1 ∈ Set.Icc (u + (i - 1)) (v + (i - 1)) :=
      Set.mem_Icc.mpr ⟨by omega, by omega⟩
    have hm1 : Measurable[TauCeti.Probability.blockSigma X₀ (Set.Icc (u + (i - 1)) (v + (i - 1)))]
        (X₀ (i + t - 1)) :=
      TauCeti.Probability.measurable_blockSigma_of_mem ht'
    exact hm1.sub measurable_const
  exact indep_of_indep_of_le
    (hmdep.indep_blockSigma (a := a + (i - 1)) (b := b + (i - 1))
      (c := c' + (i - 1)) (d := d' + (i - 1)) (by omega) (by omega) (by omega))
    (hsub a b) (hsub c' d')

lemma cov_shifted_centered_eq {μ : Measure (SeqSpace d)} [IsProbabilityMeasure μ]
    (hstat : IsStationaryProcess μ) (hLp : MemLp (fun z : SeqSpace d ↦ z 0) 2 μ)
    (i r : ℤ) (c : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    cov[fun z : SeqSpace d ↦ (z (i + r - 1) - c) a,
        fun z : SeqSpace d ↦ (z (i + (0 : ℤ) - 1) - c) b; μ] =
      cov[fun z : SeqSpace d ↦ z r a, fun z : SeqSpace d ↦ z 0 b; μ] := by
  have ha_sub :
      (fun z : SeqSpace d ↦ (z (i + r - 1) - c) a) =
        fun z ↦ z (i + r - 1) a - c a := by ext z; simp
  have hb_sub :
      (fun z : SeqSpace d ↦ (z (i + (0 : ℤ) - 1) - c) b) =
        fun z ↦ z (i - 1) b - c b := by ext z; simp
  have hint_a : Integrable (fun z : SeqSpace d ↦ z (i + r - 1) a) μ :=
    ((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp'
      ((identDistrib_eval_aux hstat (i + r - 1)).memLp_iff.mpr hLp)).integrable one_le_two
  have hint_b : Integrable (fun z : SeqSpace d ↦ z (i - 1) b) μ :=
    ((EuclideanSpace.proj b : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp'
      ((identDistrib_eval_aux hstat (i - 1)).memLp_iff.mpr hLp)).integrable one_le_two
  rw [ha_sub, hb_sub, covariance_sub_const_left hint_a, covariance_sub_const_right hint_b]
  have hmp := measurePreserving_timeShift_zpow_aux hstat (i - 1)
  let ψ : SeqSpace d → ℝ × ℝ := fun z ↦ (z r a, z 0 b)
  have hψ : Measurable ψ :=
    ((EuclideanSpace.proj a).continuous.measurable.comp (measurable_pi_apply r)).prodMk
      ((EuclideanSpace.proj b).continuous.measurable.comp (measurable_pi_apply 0))
  have hid : IdentDistrib (fun z : SeqSpace d ↦ (z (i + r - 1) a, z (i - 1) b)) ψ μ μ := by
    refine ⟨((hψ.comp hmp.measurable).aemeasurable).congr (ae_of_all μ fun z ↦ ?_),
      hψ.aemeasurable, ?_⟩
    · simp only [Function.comp_apply, ψ, timeShift_zpow_apply]
      have hr : r + (i - 1) = i + r - 1 := by ring
      have h0 : 0 + (i - 1) = i - 1 := by ring
      rw [hr, h0]
    · have hcomp :
          (fun z : SeqSpace d ↦ (z (i + r - 1) a, z (i - 1) b)) =
            ψ ∘ ⇑(timeShift d ^ (i - 1)) := by
        funext z
        simp only [Function.comp_apply, ψ, timeShift_zpow_apply]
        have hr : r + (i - 1) = i + r - 1 := by ring
        have h0 : 0 + (i - 1) = i - 1 := by ring
        rw [hr, h0]
      rw [hcomp, ← Measure.map_map hψ hmp.measurable, hmp.map_eq]
  rw [← covariance_map_fun continuous_fst.measurable.aestronglyMeasurable
      continuous_snd.measurable.aestronglyMeasurable hid.aemeasurable_fst,
    hid.map_eq,
    covariance_map_fun continuous_fst.measurable.aestronglyMeasurable
      continuous_snd.measurable.aestronglyMeasurable hid.aemeasurable_snd]

lemma sum_Icc_shifted_centered_eq_sum_range (ℓ : ℕ) (i : ℤ)
    (c : EuclideanSpace ℝ (Fin d)) (z : SeqSpace d) :
    ∑ t ∈ Finset.Icc (1 : ℤ) (ℓ : ℤ), (z (i + t - 1) - c) =
      ∑ k ∈ Finset.range ℓ, (z (i + (k : ℤ)) - c) := by
  refine (Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ) + 1) ?_ ?_ ?_ ?_).symm
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ h; omega
  · intro t ht
    rw [Finset.mem_Icc] at ht
    refine ⟨(t - 1).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    omega
  · intro k _; congr 2; ring

/-! ### $\alpha$-Mixing Bridging Lemmas -/

/-- Centered scalar directional projection along `u` of the `i`-shifted process. -/
@[expose]
noncomputable def shiftedInnerProcess {d : ℕ} (μ : Measure (SeqSpace d)) (i : ℤ)
    (u : EuclideanSpace ℝ (Fin d)) : ℕ → SeqSpace d → ℝ :=
  fun k z ↦ ⟪z (i + (k : ℤ)) - ∫ z', z' i ∂μ, u⟫

@[simp]
lemma shiftedInnerProcess_apply {d : ℕ} (μ : Measure (SeqSpace d)) (i : ℤ)
    (u : EuclideanSpace ℝ (Fin d)) (k : ℕ) (z : SeqSpace d) :
    shiftedInnerProcess μ i u k z = ⟪z (i + (k : ℤ)) - ∫ z', z' i ∂μ, u⟫ :=
  rfl

lemma measurable_shiftedInnerProcess {μ : Measure (SeqSpace d)} (i : ℤ)
    (u : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Measurable (shiftedInnerProcess μ i u k) :=
  ((continuous_id.sub continuous_const).inner continuous_const).measurable.comp
    (measurable_pi_apply (i + (k : ℤ)))

lemma isStationaryProcess_shiftedInnerProcess {μ : Measure (SeqSpace d)}
    (hstat : IsStationaryProcess μ) (i : ℤ) (u : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.IsStationaryProcess (shiftedInnerProcess μ i u) μ := by
  let g : SeqSpace d → ℝ := fun z ↦ ⟪z i - ∫ z', z' i ∂μ, u⟫
  have hg : Measurable g :=
    ((continuous_id.sub continuous_const).inner continuous_const).measurable.comp
      (measurable_pi_apply i)
  have horb := isStationaryProcess_orbit (isStationaryProcess_iff.mp hstat) hg
  have heq : (fun (k : ℕ) (z : SeqSpace d) ↦ g ((⇑(timeShift d))^[k] z)) =
      shiftedInnerProcess μ i u := by
    funext k z
    simp [g, shiftedInnerProcess, timeShift_iterate_apply]
  rwa [heq] at horb

lemma memLp_shiftedInnerProcess_zero {μ : Measure (SeqSpace d)} [IsProbabilityMeasure μ]
    (hstat : IsStationaryProcess μ) {p : ℝ≥0∞}
    (hLp : MemLp (fun z : SeqSpace d ↦ z 0) p μ) (i : ℤ)
    (u : EuclideanSpace ℝ (Fin d)) :
    MemLp (shiftedInnerProcess μ i u 0) p μ := by
  have hi : MemLp (fun z : SeqSpace d ↦ z i) p μ :=
    (identDistrib_eval_aux hstat i).memLp_iff.mpr hLp
  have hsub : MemLp (fun z : SeqSpace d ↦ z i - ∫ z', z' i ∂μ) p μ :=
    hi.sub (memLp_const _)
  have hcomp : shiftedInnerProcess μ i u 0 =
      ⇑(innerSL ℝ u) ∘ (fun z : SeqSpace d ↦ z i - ∫ z', z' i ∂μ) := by
    ext z
    simp [shiftedInnerProcess, real_inner_comm]
  rw [hcomp]
  exact (innerSL ℝ u).comp_memLp' hsub

lemma integral_shiftedInnerProcess_zero {μ : Measure (SeqSpace d)} [IsProbabilityMeasure μ]
    (hstat : IsStationaryProcess μ) (hLp : MemLp (fun z : SeqSpace d ↦ z 0) 2 μ)
    (i : ℤ) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ z, shiftedInnerProcess μ i u 0 z ∂μ = 0 := by
  have hi : Integrable (fun z : SeqSpace d ↦ z i) μ :=
    ((identDistrib_eval_aux hstat i).memLp_iff.mpr hLp).integrable one_le_two
  have hsub : Integrable (fun z : SeqSpace d ↦ z i - ∫ z', z' i ∂μ) μ :=
    hi.sub (integrable_const _)
  have hcomp : shiftedInnerProcess μ i u 0 =
      fun z ↦ innerSL ℝ u (z i - ∫ z', z' i ∂μ) := by
    ext z; simp [shiftedInnerProcess, real_inner_comm]
  rw [hcomp, (innerSL ℝ u).integral_comp_comm hsub, integral_sub hi (integrable_const _)]
  simp

lemma natProcessAlphaMixing_shiftedInnerProcess_le {μ : Measure (SeqSpace d)}
    [IsFiniteMeasure μ] (i : ℤ) (u : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    natProcessAlphaMixing (shiftedInnerProcess μ i u) μ n ≤
      processAlphaMixing (fun k : ℤ ↦ fun z : SeqSpace d ↦ z k) μ n := by
  refine natProcessAlphaMixing_le_iff.mpr fun t ↦ ?_
  let X₀ : ℤ → SeqSpace d → EuclideanSpace ℝ (Fin d) := fun k z ↦ z k
  have hleft : natPastSigma (shiftedInnerProcess μ i u) t ≤ pastSigma X₀ (i + (t : ℤ)) := by
    refine sSup_le ?_
    rintro _ ⟨s, hs, rfl⟩
    have hm : Measurable[pastSigma X₀ (i + (t : ℤ))] (X₀ (i + (s : ℤ))) :=
      measurable_pastSigma_of_le X₀ (by omega)
    have hcomp : shiftedInnerProcess μ i u s =
        (fun x ↦ ⟪x - ∫ z', z' i ∂μ, u⟫) ∘ X₀ (i + (s : ℤ)) := rfl
    rw [hcomp]
    exact (((continuous_id.sub continuous_const).inner continuous_const).measurable.comp
      hm).comap_le
  have hright :
      natFutureSigma (shiftedInnerProcess μ i u) (t + n) ≤
        futureSigma X₀ ((i + (t : ℤ)) + (n : ℤ)) := by
    refine sSup_le ?_
    rintro _ ⟨s, hs, rfl⟩
    have hm : Measurable[futureSigma X₀ ((i + (t : ℤ)) + (n : ℤ))] (X₀ (i + (s : ℤ))) :=
      measurable_futureSigma_of_le X₀ (by omega)
    have hcomp : shiftedInnerProcess μ i u s =
        (fun x ↦ ⟪x - ∫ z', z' i ∂μ, u⟫) ∘ X₀ (i + (s : ℤ)) := rfl
    rw [hcomp]
    exact (((continuous_id.sub continuous_const).inner continuous_const).measurable.comp
      hm).comap_le
  exact (alphaMixing_mono hleft hright).trans
    (alphaMixing_pastSigma_futureSigma_le X₀ μ (i + (t : ℤ)) n)

lemma natProcessAlphaMixing_shiftedInnerProcess_isBigO {μ : Measure (SeqSpace d)}
    [IsFiniteMeasure μ] (i : ℤ) (u : EuclideanSpace ℝ (Fin d))
    (hα : (processAlphaMixing (fun k : ℤ ↦ fun z : SeqSpace d ↦ z k) μ) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ)) :
    (natProcessAlphaMixing (shiftedInnerProcess μ i u) μ) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ) := by
  refine Asymptotics.IsBigO.trans ?_ hα
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
  rw [one_mul, Real.norm_of_nonneg (natProcessAlphaMixing_nonneg _ _ _),
    Real.norm_of_nonneg (processAlphaMixing_nonneg _ _ _)]
  exact natProcessAlphaMixing_shiftedInnerProcess_le i u n

lemma summable_rpow_of_alphaMixing_isBigO {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hf : f =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ)) :
    Summable fun k : ℕ ↦ (f k) ^ (1 - 2 / (12 : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := hf.exists_pos
  rw [Asymptotics.isBigOWith_iff, eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  have hsum_tail : Summable fun k : ℕ ↦ ((C : ℝ) * (k : ℝ) ^ (-5 : ℝ)) ^ (1 - 2 / (12 : ℝ)) := by
    have hconst : Summable fun k : ℕ ↦
        (C : ℝ) ^ (1 - 2 / (12 : ℝ)) * (k : ℝ) ^ ((-25 / 6 : ℝ)) := by
      refine Summable.mul_left _ ?_
      refine (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 25 / 6)).congr fun k ↦ ?_
      rw [← Real.rpow_neg (Nat.cast_nonneg k)]
      norm_num
    refine hconst.congr fun k ↦ ?_
    rw [Real.mul_rpow (le_of_lt hC_pos) (Real.rpow_nonneg (Nat.cast_nonneg k) _),
      ← Real.rpow_mul (Nat.cast_nonneg k)]
    congr 2; norm_num
  refine (summable_nat_add_iff N).mp ?_
  refine (hsum_tail.comp_injective (fun a b h ↦ by dsimp at h; omega :
      Function.Injective (fun k : ℕ ↦ k + N))).of_nonneg_of_le
    (fun k ↦ Real.rpow_nonneg (hf_nn _) _) (fun k ↦ ?_)
  have hk := hN (k + N) (Nat.le_add_left N k)
  rw [Real.norm_of_nonneg (hf_nn _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hk
  exact Real.rpow_le_rpow (hf_nn _) hk (by norm_num)

lemma summable_abs_cov_coord_succ_of_alphaMixing {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] (hstat : IsStationaryProcess μ)
    (hLp12 : MemLp (fun z : SeqSpace d ↦ z 0) 12 μ)
    (hα : (processAlphaMixing (fun k : ℤ ↦ fun z : SeqSpace d ↦ z k) μ) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ))
    (a b : Fin d) :
    Summable fun k : ℕ ↦
      |cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) b; μ]| := by
  let X₀ : ℤ → SeqSpace d → EuclideanSpace ℝ (Fin d) := fun k z ↦ z k
  have hX₀_meas : ∀ s : ℤ, Measurable (X₀ s) := fun s ↦ measurable_pi_apply s
  have h12_eq : (ENNReal.ofReal (12 : ℝ) : ℝ≥0∞) = 12 := by norm_num
  have ha_Lp : MemLp (fun z : SeqSpace d ↦ z 0 a) (ENNReal.ofReal 12) μ := by
    rw [h12_eq]
    exact (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' hLp12
  have hb0_Lp : MemLp (fun z : SeqSpace d ↦ z 0 b) (ENNReal.ofReal 12) μ := by
    rw [h12_eq]
    exact (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' hLp12
  let C : ℝ :=
    10 * (eLpNorm (fun z : SeqSpace d ↦ z 0 a) (ENNReal.ofReal 12) μ).toReal *
      (eLpNorm (fun z : SeqSpace d ↦ z 0 b) (ENNReal.ofReal 12) μ).toReal
  have hsum_α : Summable fun k : ℕ ↦
      (processAlphaMixing X₀ μ (k + 1)) ^ (1 - 2 / (12 : ℝ)) := by
    exact (summable_rpow_of_alphaMixing_isBigO (processAlphaMixing_nonneg X₀ μ) hα).comp_injective
      Nat.succ_injective
  refine (hsum_α.mul_left C).of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
  have hk_ident :
      IdentDistrib (fun z : SeqSpace d ↦ z ((k : ℤ) + 1) b)
        (fun z : SeqSpace d ↦ z 0 b) μ μ :=
    (identDistrib_eval_aux hstat ((k : ℤ) + 1)).comp (EuclideanSpace.proj b).continuous.measurable
  have hkb_Lp : MemLp (fun z : SeqSpace d ↦ z ((k : ℤ) + 1) b) (ENNReal.ofReal 12) μ :=
    hk_ident.memLp_iff.mpr hb0_Lp
  have hkb_norm :
      (eLpNorm (fun z : SeqSpace d ↦ z ((k : ℤ) + 1) b) (ENNReal.ofReal 12) μ).toReal =
        (eLpNorm (fun z : SeqSpace d ↦ z 0 b) (ENNReal.ofReal 12) μ).toReal := by
    rw [hk_ident.eLpNorm_eq]
  have ha_sm : StronglyMeasurable[pastSigma X₀ 0] (fun z : SeqSpace d ↦ z 0 a) :=
    ((EuclideanSpace.proj a).continuous.measurable.comp
      (measurable_pastSigma_self X₀ 0)).stronglyMeasurable
  have hb_sm :
      StronglyMeasurable[futureSigma X₀ ((0 : ℤ) + ((k + 1 : ℕ) : ℤ))]
        (fun z : SeqSpace d ↦ z ((k : ℤ) + 1) b) := by
    have hidx : (0 : ℤ) + ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    rw [hidx]
    exact ((EuclideanSpace.proj b).continuous.measurable.comp
      (measurable_futureSigma_self X₀ ((k : ℤ) + 1))).stronglyMeasurable
  have hdav := abs_covariance_le_ten_mul_alphaMixing_rpow_self
    (pastSigma_le hX₀_meas 0) (futureSigma_le hX₀_meas ((0 : ℤ) + ((k + 1 : ℕ) : ℤ)))
    (by norm_num : (2 : ℝ) < 12) ha_sm hb_sm ha_Lp hkb_Lp
  rw [hkb_norm] at hdav
  have hα_le :
      alphaMixing (pastSigma X₀ 0) (futureSigma X₀ ((0 : ℤ) + ((k + 1 : ℕ) : ℤ))) μ ≤
        processAlphaMixing X₀ μ (k + 1) :=
    alphaMixing_pastSigma_futureSigma_le X₀ μ 0 (k + 1)
  have hα_nn :
      0 ≤ alphaMixing (pastSigma X₀ 0) (futureSigma X₀ ((0 : ℤ) + ((k + 1 : ℕ) : ℤ))) μ :=
    alphaMixing_nonneg _ _ μ
  have hrpow_le :
      (alphaMixing (pastSigma X₀ 0) (futureSigma X₀ ((0 : ℤ) + ((k + 1 : ℕ) : ℤ))) μ) ^
          (1 - 2 / (12 : ℝ)) ≤
        (processAlphaMixing X₀ μ (k + 1)) ^ (1 - 2 / (12 : ℝ)) :=
    Real.rpow_le_rpow hα_nn hα_le (by norm_num)
  have hCa_nn : 0 ≤ 10 * (eLpNorm (fun z : SeqSpace d ↦ z 0 a) (ENNReal.ofReal 12) μ).toReal :=
    mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  have hCb_nn : 0 ≤ (eLpNorm (fun z : SeqSpace d ↦ z 0 b) (ENNReal.ofReal 12) μ).toReal :=
    ENNReal.toReal_nonneg
  calc |cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) b; μ]|
      ≤ 10 * (alphaMixing (pastSigma X₀ 0)
            (futureSigma X₀ ((0 : ℤ) + ((k + 1 : ℕ) : ℤ))) μ) ^ (1 - 2 / (12 : ℝ)) *
          (eLpNorm (fun z : SeqSpace d ↦ z 0 a) (ENNReal.ofReal 12) μ).toReal *
          (eLpNorm (fun z : SeqSpace d ↦ z 0 b) (ENNReal.ofReal 12) μ).toReal := hdav
    _ ≤ 10 * (processAlphaMixing X₀ μ (k + 1)) ^ (1 - 2 / (12 : ℝ)) *
          (eLpNorm (fun z : SeqSpace d ↦ z 0 a) (ENNReal.ofReal 12) μ).toReal *
          (eLpNorm (fun z : SeqSpace d ↦ z 0 b) (ENNReal.ofReal 12) μ).toReal := by
        gcongr
    _ = C * (processAlphaMixing X₀ μ (k + 1)) ^ (1 - 2 / (12 : ℝ)) := by
        dsimp only [C]; ring

lemma summable_cov_coord_succ_of_alphaMixing {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] (hstat : IsStationaryProcess μ)
    (hLp12 : MemLp (fun z : SeqSpace d ↦ z 0) 12 μ)
    (hα : (processAlphaMixing (fun k : ℤ ↦ fun z : SeqSpace d ↦ z k) μ) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ))
    (a b : Fin d) :
    Summable fun k : ℕ ↦
      cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) b; μ] :=
  (summable_abs_cov_coord_succ_of_alphaMixing hstat hLp12 hα a b).of_abs

private lemma cov_shifted_coord_eq {μ : Measure (SeqSpace d)}
    (hstat : IsStationaryProcess μ) (i : ℤ) (k : ℕ) (a b : Fin d) :
    cov[fun z : SeqSpace d ↦ z i a, fun z : SeqSpace d ↦ z (i + (k : ℤ)) b; μ] =
      cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z (k : ℤ) b; μ] := by
  have hmp := measurePreserving_timeShift_zpow_aux hstat i
  let ψ : SeqSpace d → ℝ × ℝ := fun z ↦ (z 0 a, z (k : ℤ) b)
  have hψ : Measurable ψ :=
    ((EuclideanSpace.proj a).continuous.measurable.comp (measurable_pi_apply 0)).prodMk
      ((EuclideanSpace.proj b).continuous.measurable.comp (measurable_pi_apply (k : ℤ)))
  have hid :
      IdentDistrib (fun z : SeqSpace d ↦ (z i a, z (i + (k : ℤ)) b)) ψ μ μ := by
    refine ⟨((hψ.comp hmp.measurable).aemeasurable).congr (ae_of_all μ fun z ↦ ?_),
      hψ.aemeasurable, ?_⟩
    · simp only [Function.comp_apply, ψ, timeShift_zpow_apply, zero_add]
      rw [add_comm (k : ℤ) i]
    · have hcomp :
          (fun z : SeqSpace d ↦ (z i a, z (i + (k : ℤ)) b)) = ψ ∘ ⇑(timeShift d ^ i) := by
        funext z
        simp only [Function.comp_apply, ψ, timeShift_zpow_apply, zero_add]
        rw [add_comm (k : ℤ) i]
      rw [hcomp, ← Measure.map_map hψ hmp.measurable, hmp.map_eq]
  rw [← covariance_map_fun continuous_fst.measurable.aestronglyMeasurable
      continuous_snd.measurable.aestronglyMeasurable hid.aemeasurable_fst,
    hid.map_eq,
    covariance_map_fun continuous_fst.measurable.aestronglyMeasurable
      continuous_snd.measurable.aestronglyMeasurable hid.aemeasurable_snd]

private lemma cov_shiftedInnerProcess_eq {μ : Measure (SeqSpace d)} [IsProbabilityMeasure μ]
    (hstat : IsStationaryProcess μ) (hLp2 : MemLp (fun z : SeqSpace d ↦ z 0) 2 μ)
    (i : ℤ) (u : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    cov[shiftedInnerProcess μ i u 0, shiftedInnerProcess μ i u k; μ] =
      ∑ a : Fin d, ∑ b : Fin d,
        u a * u b * cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z (k : ℤ) b; μ] := by
  have hmem_i : ∀ m : ℤ, MemLp (fun z : SeqSpace d ↦ z m) 2 μ := fun m ↦
    (identDistrib_eval_aux hstat m).memLp_iff.mpr hLp2
  have hcoord : ∀ (m : ℤ) (a : Fin d),
      MemLp (fun z : SeqSpace d ↦ z m a - (∫ z', z' i ∂μ) a) 2 μ := fun m a ↦
    ((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp'
      (hmem_i m)).sub (memLp_const _)
  have hY_mem : ∀ m : ℕ, MemLp (shiftedInnerProcess μ i u m) 2 μ := fun m ↦ by
    have hsub : MemLp (fun z : SeqSpace d ↦ z (i + (m : ℤ)) - ∫ z', z' i ∂μ) 2 μ :=
      (hmem_i (i + (m : ℤ))).sub (memLp_const _)
    have hcomp : shiftedInnerProcess μ i u m =
        ⇑(innerSL ℝ u) ∘ (fun z : SeqSpace d ↦ z (i + (m : ℤ)) - ∫ z', z' i ∂μ) := by
      ext z; simp [shiftedInnerProcess, real_inner_comm]
    rw [hcomp]; exact (innerSL ℝ u).comp_memLp' hsub
  have hY_eq : ∀ m : ℕ, shiftedInnerProcess μ i u m =
      fun z ↦ ∑ a : Fin d, u a * (z (i + (m : ℤ)) a - (∫ z', z' i ∂μ) a) := fun m ↦ by
    ext z
    simp only [shiftedInnerProcess, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      PiLp.sub_apply]
  rw [hY_eq 0,
    covariance_fun_sum_left (fun a ↦ by simpa using (hcoord i a).const_mul (u a)) (hY_mem k)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hY_eq k,
    covariance_fun_sum_right (fun b ↦ (hcoord (i + (k : ℤ)) b).const_mul (u b))
      (by simpa using (hcoord i a).const_mul (u a))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  simp only [Nat.cast_zero, add_zero]
  have hint_a : Integrable (fun z : SeqSpace d ↦ z i a) μ :=
    ((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp'
      (hmem_i i)).integrable one_le_two
  have hint_b : Integrable (fun z : SeqSpace d ↦ z (i + (k : ℤ)) b) μ :=
    ((EuclideanSpace.proj b : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp'
      (hmem_i (i + (k : ℤ)))).integrable one_le_two
  rw [covariance_sub_const_left hint_a, covariance_sub_const_right hint_b,
    cov_shifted_coord_eq hstat i k a b]
  ring

lemma dotProduct_alphaMixingCovMatrix_mulVec_eq {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] (hstat : IsStationaryProcess μ)
    (hLp12 : MemLp (fun z : SeqSpace d ↦ z 0) 12 μ)
    (hα : (processAlphaMixing (fun k : ℤ ↦ fun z : SeqSpace d ↦ z k) μ) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ))
    (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ a b : Fin d,
      S a b =
        cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z 0 b; μ] +
          ∑' k : ℕ, cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) b; μ] +
          ∑' k : ℕ, cov[fun z : SeqSpace d ↦ z 0 b, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) a; μ])
    (i : ℤ) (u : EuclideanSpace ℝ (Fin d)) :
    u.ofLp ⬝ᵥ S.mulVec u.ofLp =
      Var[shiftedInnerProcess μ i u 0; μ] +
        2 * ∑' k : ℕ, cov[shiftedInnerProcess μ i u 0, shiftedInnerProcess μ i u (k + 1); μ] := by
  have hLp2 : MemLp (fun z : SeqSpace d ↦ z 0) 2 μ :=
    hLp12.mono_exponent (by norm_num)
  have hsum : ∀ a b : Fin d, Summable fun k : ℕ ↦
      u a * u b * cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) b; μ] :=
    fun a b ↦ (summable_cov_coord_succ_of_alphaMixing hstat hLp12 hα a b).mul_left _
  have htsum_eq :
      (∑ a : Fin d, ∑ b : Fin d, u a * u b *
          ∑' k : ℕ, cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) b; μ]) =
        ∑' k : ℕ, cov[shiftedInnerProcess μ i u 0, shiftedInnerProcess μ i u (k + 1); μ] := by
    have h1 :
        (∑ a : Fin d, ∑ b : Fin d, u a * u b *
            ∑' k : ℕ, cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) b; μ]) =
          ∑ a : Fin d, ∑' k : ℕ, ∑ b : Fin d, u a * u b *
            cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) b; μ] := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [← tsum_mul_left]
      exact (Summable.tsum_finsetSum (fun b _ ↦ hsum a b)).symm
    have hsum_a : ∀ a ∈ (Finset.univ : Finset (Fin d)),
        Summable fun k : ℕ ↦ ∑ b : Fin d, u a * u b *
          cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) b; μ] :=
      fun a _ ↦ summable_sum fun b _ ↦ hsum a b
    rw [h1, ← Summable.tsum_finsetSum hsum_a]
    refine tsum_congr fun k ↦ ?_
    rw [cov_shiftedInnerProcess_eq hstat hLp2 i u (k + 1)]
    rfl
  have htsum_comm :
      (∑ a : Fin d, ∑ b : Fin d, u a * u b *
          ∑' k : ℕ, cov[fun z : SeqSpace d ↦ z 0 b, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) a; μ]) =
        ∑' k : ℕ, cov[shiftedInnerProcess μ i u 0, shiftedInnerProcess μ i u (k + 1); μ] := by
    rw [Finset.sum_comm]
    simpa only [mul_comm (u _) (u _)] using htsum_eq
  have hvar :
      (∑ a : Fin d, ∑ b : Fin d, u a * u b *
          cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z 0 b; μ]) =
        Var[shiftedInnerProcess μ i u 0; μ] := by
    rw [← covariance_self
        (memLp_shiftedInnerProcess_zero hstat hLp2 i u).aemeasurable,
      cov_shiftedInnerProcess_eq hstat hLp2 i u 0]
    simp only [Nat.cast_zero]
  calc u.ofLp ⬝ᵥ S.mulVec u.ofLp
      = ∑ a : Fin d, ∑ b : Fin d, u a * u b * S a b := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ a : Fin d, ∑ b : Fin d, u a * u b *
            cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z 0 b; μ]) +
          (∑ a : Fin d, ∑ b : Fin d, u a * u b *
            ∑' k : ℕ, cov[fun z : SeqSpace d ↦ z 0 a,
              fun z : SeqSpace d ↦ z ((k : ℤ) + 1) b; μ]) +
          (∑ a : Fin d, ∑ b : Fin d, u a * u b *
            ∑' k : ℕ, cov[fun z : SeqSpace d ↦ z 0 b,
              fun z : SeqSpace d ↦ z ((k : ℤ) + 1) a; μ]) := by
          simp_rw [hS, mul_add, Finset.sum_add_distrib]
    _ = Var[shiftedInnerProcess μ i u 0; μ] +
          2 * ∑' k : ℕ, cov[shiftedInnerProcess μ i u 0, shiftedInnerProcess μ i u (k + 1); μ] := by
          rw [hvar, htsum_eq, htsum_comm]; ring

lemma posSemidef_alphaMixingCovMatrix_aux {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] (hstat : IsStationaryProcess μ)
    (hLp12 : MemLp (fun z : SeqSpace d ↦ z 0) 12 μ)
    (hα : (processAlphaMixing (fun k : ℤ ↦ fun z : SeqSpace d ↦ z k) μ) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ))
    (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ a b : Fin d,
      S a b =
        cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z 0 b; μ] +
          ∑' k : ℕ, cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) b; μ] +
          ∑' k : ℕ, cov[fun z : SeqSpace d ↦ z 0 b, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) a; μ]) :
    S.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian.ext_iff]
    intro a b
    simp only [star_trivial]
    rw [hS b a, hS a b, covariance_comm]
    ring
  · intro x
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    let Y := shiftedInnerProcess μ 0 u
    have hY_stat := isStationaryProcess_shiftedInnerProcess hstat 0 u
    have hY_meas : ∀ k, Measurable (Y k) := measurable_shiftedInnerProcess 0 u
    have hY_Lp12 : MemLp (Y 0) (ENNReal.ofReal 12) μ := by
      rw [show (ENNReal.ofReal 12 : ℝ≥0∞) = 12 by norm_num]
      exact memLp_shiftedInnerProcess_zero hstat hLp12 0 u
    have hY_sum : Summable fun k : ℕ ↦ (natProcessAlphaMixing Y μ k) ^ (1 - 2 / (12 : ℝ)) :=
      summable_rpow_of_alphaMixing_isBigO (natProcessAlphaMixing_nonneg Y μ)
        (natProcessAlphaMixing_shiftedInnerProcess_isBigO 0 u hα)
    have htend :=
      PaperLib.ProbabilityTheory.IsStationaryProcess.tendsto_variance_sum_range_div_of_alphaMixing
        hY_stat hY_meas (by norm_num : (2 : ℝ) < 12) hY_Lp12 hY_sum
    have hquad := dotProduct_alphaMixingCovMatrix_mulVec_eq hstat hLp12 hα S hS 0 u
    change u.ofLp ⬝ᵥ S.mulVec u.ofLp = _ at hquad
    simp only [star_trivial]
    change 0 ≤ u.ofLp ⬝ᵥ S.mulVec u.ofLp
    rw [hquad]
    exact ge_of_tendsto htend (Eventually.of_forall fun N ↦
      div_nonneg (variance_nonneg _ μ) (Nat.cast_nonneg N))

lemma tendstoInDistribution_shiftedInnerProcess_of_alphaMixing {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] (hstat : IsStationaryProcess μ)
    (hLp12 : MemLp (fun z : SeqSpace d ↦ z 0) 12 μ)
    (hα : (processAlphaMixing (fun k : ℤ ↦ fun z : SeqSpace d ↦ z k) μ) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ))
    (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ a b : Fin d,
      S a b =
        cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z 0 b; μ] +
          ∑' k : ℕ, cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) b; μ] +
          ∑' k : ℕ, cov[fun z : SeqSpace d ↦ z 0 b, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) a; μ])
    (hS_pos : S.PosSemidef) (i : ℤ) (u : EuclideanSpace ℝ (Fin d)) :
    TendstoInDistribution
      (fun (N : ℕ) (z : SeqSpace d) ↦
        (Real.sqrt (N : ℝ))⁻¹ * ∑ k ∈ Finset.range N, shiftedInnerProcess μ i u k z)
      atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 (NNReal.mk (u.ofLp ⬝ᵥ S.mulVec u.ofLp)
        (hS_pos.dotProduct_mulVec_nonneg u.ofLp))) := by
  let _ : IsProbabilityMeasure
      (gaussianReal 0 (NNReal.mk (u.ofLp ⬝ᵥ S.mulVec u.ofLp)
        (hS_pos.dotProduct_mulVec_nonneg u.ofLp))) :=
    instIsProbabilityMeasureGaussianReal _ _
  let Y := shiftedInnerProcess μ i u
  have hY_stat := isStationaryProcess_shiftedInnerProcess hstat i u
  have hY_meas : ∀ k, Measurable (Y k) := measurable_shiftedInnerProcess i u
  have hLp2 : MemLp (fun z : SeqSpace d ↦ z 0) 2 μ := hLp12.mono_exponent (by norm_num)
  have hY_mean : ∫ z, Y 0 z ∂μ = 0 := integral_shiftedInnerProcess_zero hstat hLp2 i u
  have hY_Lp12 : MemLp (Y 0) 12 μ := memLp_shiftedInnerProcess_zero hstat hLp12 i u
  have hY_Lp12' : MemLp (Y 0) (ENNReal.ofReal 12) μ := by
    rwa [show (ENNReal.ofReal 12 : ℝ≥0∞) = 12 by norm_num]
  have hY_α : (natProcessAlphaMixing Y μ) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ) :=
    natProcessAlphaMixing_shiftedInnerProcess_isBigO i u hα
  have hquad := dotProduct_alphaMixingCovMatrix_mulVec_eq hstat hLp12 hα S hS i u
  have hv_nn : 0 ≤ u.ofLp ⬝ᵥ S.mulVec u.ofLp := hS_pos.dotProduct_mulVec_nonneg u.ofLp
  by_cases hv_pos : 0 < u.ofLp ⬝ᵥ S.mulVec u.ofLp
  · let γ : ℝ := Real.sqrt (u.ofLp ⬝ᵥ S.mulVec u.ofLp)
    have hγ_pos : 0 < γ := Real.sqrt_pos.mpr hv_pos
    have hγ_sq : γ ^ 2 = Var[Y 0; μ] + 2 * ∑' k : ℕ, cov[Y 0, Y (k + 1); μ] := by
      rw [← hquad]; exact Real.sq_sqrt hv_nn
    have hclt := hY_stat.tendstoInDistribution_sum_range_div_of_alphaMixing hY_meas hY_mean
      hY_Lp12 hY_α hγ_pos hγ_sq (HasLaw.id (μ := gaussianReal 0 1))
    have hscaled := hclt.continuous_comp (continuous_const.mul continuous_id :
      Continuous fun x : ℝ ↦ γ * x)
    have hscaled' :
        TendstoInDistribution
          (fun (N : ℕ) (z : SeqSpace d) ↦
            (Real.sqrt (N : ℝ))⁻¹ * ∑ k ∈ Finset.range N, Y k z)
          atTop (fun x : ℝ ↦ γ * x) (fun _ ↦ μ) (gaussianReal 0 1) := by
      convert hscaled using 1
      · ext N z
        dsimp only [Function.comp_apply]
        change (Real.sqrt (N : ℝ))⁻¹ * ∑ k ∈ Finset.range N, Y k z =
          γ * ((∑ k ∈ Finset.range N, Y k z) / (γ * Real.sqrt (N : ℝ)))
        rw [mul_div_assoc', mul_div_mul_left _ _ hγ_pos.ne', div_eq_inv_mul]
      · ext x; rfl
    have hlaw : HasLaw (fun x : ℝ ↦ γ * x)
        (gaussianReal 0 (NNReal.mk (u.ofLp ⬝ᵥ S.mulVec u.ofLp) hv_nn)) (gaussianReal 0 1) := by
      refine ⟨(continuous_const.mul continuous_id).aemeasurable, ?_⟩
      exact TauCeti.Probability.gaussianReal_zero_one_map_const_mul γ (Real.sq_sqrt hv_nn)
    refine ⟨hscaled'.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hmap_eq :
        (⟨(gaussianReal 0 1).map (fun x : ℝ ↦ γ * x), inferInstance⟩ : ProbabilityMeasure ℝ) =
          ⟨(gaussianReal 0 (NNReal.mk (u.ofLp ⬝ᵥ S.mulVec u.ofLp) hv_nn)).map id,
            inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (by simp [hlaw.map_eq])
    exact hmap_eq ▸ hscaled'.tendsto
  · have hv_zero : u.ofLp ⬝ᵥ S.mulVec u.ofLp = 0 :=
      le_antisymm (not_lt.mp hv_pos) hv_nn
    have hY_sum : Summable fun k : ℕ ↦ (natProcessAlphaMixing Y μ k) ^ (1 - 2 / (12 : ℝ)) :=
      summable_rpow_of_alphaMixing_isBigO (natProcessAlphaMixing_nonneg Y μ) hY_α
    have htend_var :=
      PaperLib.ProbabilityTheory.IsStationaryProcess.tendsto_variance_sum_range_div_of_alphaMixing
        hY_stat hY_meas (by norm_num : (2 : ℝ) < 12) hY_Lp12' hY_sum
    rw [← hquad, hv_zero] at htend_var
    let W : ℕ → SeqSpace d → ℝ := fun N z ↦
      (Real.sqrt (N : ℝ))⁻¹ * ∑ k ∈ Finset.range N, Y k z
    have hW_meas : ∀ N, Measurable (W N) := fun N ↦
      measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ hY_meas k)
    have hY_Lp2 : ∀ k, MemLp (Y k) 2 μ := fun k ↦
      (hY_stat.identDistrib_coord k).memLp_iff.mpr (memLp_shiftedInnerProcess_zero hstat hLp2 i u)
    have hW_Lp2 : ∀ N, MemLp (W N) 2 μ := fun N ↦
      (memLp_finsetSum (Finset.range N) fun k _ ↦ hY_Lp2 k).const_mul _
    have hW_mean : ∀ N, ∫ z, W N z ∂μ = 0 := fun N ↦ by
      simp only [W]
      rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
        (hY_Lp2 k).integrable one_le_two]
      have hYk_mean : ∀ k, ∫ z, Y k z ∂μ = 0 := fun k ↦ by
        rw [(hY_stat.identDistrib_coord k).integral_eq, hY_mean]
      simp [hYk_mean]
    have hW_sq_eq : ∀ᶠ N in atTop,
        (∫ z, (W N z) ^ 2 ∂μ) = Var[fun z ↦ ∑ k ∈ Finset.range N, Y k z; μ] / (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hvar_W : Var[W N; μ] = ∫ z, (W N z) ^ 2 ∂μ := by
        rw [variance_eq_integral (hW_Lp2 N).aemeasurable, hW_mean N]; simp
      rw [← hvar_W]
      simp only [W]
      rw [show (fun z ↦ (Real.sqrt (N : ℝ))⁻¹ * ∑ k ∈ Finset.range N, Y k z) =
          (fun z ↦ (Real.sqrt (N : ℝ))⁻¹ * (fun z' ↦ ∑ k ∈ Finset.range N, Y k z') z) from rfl,
        variance_const_mul (Real.sqrt (N : ℝ))⁻¹ (fun z ↦ ∑ k ∈ Finset.range N, Y k z) μ,
        inv_pow, Real.sq_sqrt hN_pos.le, div_eq_inv_mul]
    have htend_sq : Tendsto (fun N ↦ ∫ z, (W N z) ^ 2 ∂μ) atTop (𝓝 0) :=
      htend_var.congr' (EventuallyEq.symm hW_sq_eq)
    have hdist : ∀ ε : ℝ, 0 < ε →
        Tendsto (fun N ↦ μ.real {z | ε ≤ dist (W N z) 0}) atTop (𝓝 0) := by
      intro ε hε
      have hle : ∀ N, μ.real {z | ε ≤ dist (W N z) 0} ≤ (ε ^ 2)⁻¹ * ∫ z, (W N z) ^ 2 ∂μ := by
        intro N
        have hset : {z | ε ≤ dist (W N z) 0} = {z | ε ^ 2 ≤ (W N z) ^ 2} := by
          ext z
          simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero]
          constructor
          · intro h
            simpa [sq_abs] using pow_le_pow_left₀ hε.le h 2
          · intro h
            by_contra hlt
            have hlt' := pow_lt_pow_left₀ (not_le.mp hlt) (abs_nonneg _) (by norm_num : 2 ≠ 0)
            rw [sq_abs] at hlt'
            linarith
        rw [hset]
        have hint : Integrable (fun z ↦ (W N z) ^ 2) μ := (hW_Lp2 N).integrable_sq
        have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun z ↦ sq_nonneg (W N z))
          hint (ε ^ 2)
        have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
        rw [← le_div_iff₀' hε2, div_eq_inv_mul] at hmark
        simpa [Measure.real] using hmark
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using htend_sq.const_mul (ε ^ 2)⁻¹) (fun _ ↦ measureReal_nonneg) hle
    have hconst0 : TendstoInDistribution (fun (_ : ℕ) (_ : SeqSpace d) ↦ (0 : ℝ)) atTop
        (id : ℝ → ℝ) (fun _ ↦ μ)
        (gaussianReal 0 (NNReal.mk (u.ofLp ⬝ᵥ S.mulVec u.ofLp) hv_nn)) := by
      have hv_sub : NNReal.mk (u.ofLp ⬝ᵥ S.mulVec u.ofLp) hv_nn = 0 := by
        ext; exact hv_zero
      refine ⟨fun _ ↦ measurable_const.aemeasurable, aemeasurable_id, ?_⟩
      have hconst_law : ∀ N : ℕ,
          (⟨μ.map (fun _ : SeqSpace d ↦ (0 : ℝ)), inferInstance⟩ : ProbabilityMeasure ℝ) =
            ⟨(gaussianReal 0 (NNReal.mk (u.ofLp ⬝ᵥ S.mulVec u.ofLp) hv_nn)).map id,
              inferInstance⟩ := fun _ ↦
        ProbabilityMeasure.toMeasure_injective (by simp [hv_sub])
      have hfun :
          (fun _ : ℕ ↦ (⟨μ.map (fun _ : SeqSpace d ↦ (0 : ℝ)), inferInstance⟩ :
            ProbabilityMeasure ℝ)) =
            fun _ ↦ ⟨(gaussianReal 0 (NNReal.mk (u.ofLp ⬝ᵥ S.mulVec u.ofLp) hv_nn)).map id,
              inferInstance⟩ := funext hconst_law
      rw [hfun]
      exact tendsto_const_nhds
    exact tendstoInDistribution_of_tendsto_measure_dist_ge hconst0
      (fun N ↦ (hW_meas N).aemeasurable) hdist

end

end Papers.arxiv_2102_06258
