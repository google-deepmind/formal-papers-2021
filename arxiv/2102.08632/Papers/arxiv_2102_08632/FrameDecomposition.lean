module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Goyal, Dhiraj Patel, Sivananthan
   Sampath, "Random Sampling in Reproducing Kernel Subspace of Mixed Lebesgue Spaces",
   arXiv:2102.08632 (v2), https://arxiv.org/abs/2102.08632, DOI: https://doi.org/10.1002/mma.8821.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08632.SchurFrame

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Decay Kernel Integrability and Frame Decomposition

Integrability and measurability bounds for decaying regular kernels (`HasKernelDecay`,
`IsRegularKernel`) and the Jiang–Sun [JS] frame decomposition for `reproducingSubspace n K p q`.

## Main declarations

* `Papers.«arxiv-2102.08632».aemeasurable_kernelOsc_of_continuous`,
  `Papers.«arxiv-2102.08632».eWnorm_lt_top_of_hasKernelDecay`,
  `Papers.«arxiv-2102.08632».sup_kernel_mixedNorm_lt_top`: oscillation measurability and
  uniform `‖K‖_W`, `L^{p', q'}`, and `L^{p, q}` bounds under `HasKernelDecay`.
* `Papers.«arxiv-2102.08632».integral_integralOp_eq`,
  `Papers.«arxiv-2102.08632».isIdempotentKernel_conjExp`: symmetry and dual idempotency of `T`.
* `Papers.«arxiv-2102.08632».exists_frameDecomposition`: grid `(x, y)`, step `η < 2 / n`, and
  dual frame `ψ` (`Random.tex:122-162`, eqs. `(3)`–`(4)`; no source discrepancies in this module).
-/

public section

namespace Papers.arxiv_2102_08632

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

section DecayKernel

/-- When `K` is jointly continuous, the oscillation modulus `kernelOsc n K ε` is jointly
measurable (as a supremum of continuous, hence lower semicontinuous, functions). -/
theorem measurable_kernelOsc_of_continuous {n : ℕ}
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    (hK : Continuous (Function.uncurry K)) (ε : ℝ) :
    Measurable (Function.uncurry (kernelOsc n K ε)) := by
  rw [show Function.uncurry (kernelOsc n K ε) = fun p ↦
      ⨆ z' : {u : (Fin n → ℝ) × ℝ // ‖u‖ < ε}, ⨆ w' : {v : (Fin n → ℝ) × ℝ // ‖v‖ < ε},
        ‖Function.uncurry K (p.1 + z'.1, p.2 + w'.1) - Function.uncurry K p‖ₑ by
    ext ⟨z, w⟩; simp [kernelOsc_def]]
  exact (lowerSemicontinuous_iSup fun _ ↦ lowerSemicontinuous_iSup fun _ ↦
    ((hK.comp ((continuous_fst.add continuous_const).prodMk
      (continuous_snd.add continuous_const))).sub hK).eNorm.lowerSemicontinuous).measurable

/-- When `K` is jointly continuous, `kernelOsc n K ε` is jointly a.e. measurable for `ε > 0`. -/
theorem aemeasurable_kernelOsc_of_continuous {n : ℕ}
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    (hK : Continuous (Function.uncurry K)) {ε : ℝ} (_hε : 0 < ε) :
    AEMeasurable (Function.uncurry (kernelOsc n K ε))
      (((volume : Measure (Fin n → ℝ)).prod volume).prod
        ((volume : Measure (Fin n → ℝ)).prod volume)) :=
  (measurable_kernelOsc_of_continuous hK ε).aemeasurable

/-- Every kernel satisfying `IsRegularKernel n K` has `K z` continuous almost everywhere (and
hence `AEStronglyMeasurable (K z)`) for every `z`. -/
theorem aestronglyMeasurable_kernel_apply_of_isRegularKernel {n : ℕ}
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    (hreg : IsRegularKernel n K) (z : (Fin n → ℝ) × ℝ) :
    AEStronglyMeasurable (K z) ((volume : Measure (Fin n → ℝ)).prod volume) := by
  classical
  set f := K z; set μ : Measure ((Fin n → ℝ) × ℝ) := (volume : Measure (Fin n → ℝ)).prod volume
  have hnull_ab (a b : ℚ) (hab : a < b) :
      μ (closure {w | f w ≤ (a : ℝ)} ∩ closure {w | (b : ℝ) ≤ f w}) = 0 := by
    set S := closure {w | f w ≤ (a : ℝ)} ∩ closure {w | (b : ℝ) ≤ f w}
    have hSm : MeasurableSet S := (isClosed_closure.inter isClosed_closure).measurableSet
    set c : ℝ≥0∞ := ENNReal.ofReal (((b : ℝ) - a) / 2)
    have hle (ε : ℝ) (hε : 0 < ε) : c * μ S ≤ eWnorm n (kernelOsc n K ε) := by
      have hpt {w} (hw : w ∈ S) : c ≤ kernelOsc n K ε z w := by
        obtain ⟨w₁, hw₁, hd₁⟩ := Metric.mem_closure_iff.1 hw.1 ε hε
        obtain ⟨w₂, hw₂, hd₂⟩ := Metric.mem_closure_iff.1 hw.2 ε hε
        have htri := abs_sub_le (f w₂) (f w) (f w₁); rw [abs_sub_comm (f w) (f w₁)] at htri
        have hsum : (b : ℝ) - a ≤ |f w₂ - f w| + |f w₁ - f w| :=
          (sub_le_sub hw₂ hw₁).trans ((le_abs_self _).trans htri)
        have hhost {u} (hu : dist w u < ε) (hle' : ((b : ℝ) - a) / 2 ≤ |f u - f w|) :
            c ≤ kernelOsc n K ε z w := (ENNReal.ofReal_le_ofReal hle').trans <| by
          rw [← Real.eNorm_eq_ofReal_abs]; exact enorm_sub_le_kernelOsc (K := K) (z := z)
            (by simpa [norm_zero] using hε) (by simpa only [dist_comm w u, dist_eq_norm] using hu)
        by_cases h1 : ((b : ℝ) - a) / 2 ≤ |f w₂ - f w| <;>
          [exact hhost hd₂ h1; exact hhost hd₁ (by linarith)]
      calc c * μ S = ∫⁻ t, ∫⁻ s, S.indicator (fun _ ↦ c) (s, t) ∂volume ∂volume := by
            rw [← lintegral_indicator_const hSm c,
              lintegral_prod _ (measurable_const.indicator hSm).aemeasurable,
              lintegral_lintegral_swap (f := fun s t ↦ S.indicator (fun _ ↦ c) (s, t))
                (measurable_const.indicator hSm).aemeasurable]
        _ ≤ ∫⁻ t, ∫⁻ s, kernelOsc n K ε (z.1, z.2) (s, t) ∂volume ∂volume :=
            lintegral_mono fun t ↦ lintegral_mono fun s ↦ by
              by_cases hm : (s, t) ∈ S <;> [simpa [hm] using hpt hm; simp [hm]]
        _ ≤ ∫⁻ t, eW0Norm volume (fun x' s' ↦ kernelOsc n K ε (x', z.2) (s', t)) ∂volume :=
            lintegral_mono fun t ↦ (le_iSup (fun x' ↦
              ∫⁻ s, kernelOsc n K ε (x', z.2) (s, t) ∂volume) z.1).trans (le_max_left _ _)
        _ ≤ eWnorm n (kernelOsc n K ε) := (le_iSup (fun y' ↦ ∫⁻ t, eW0Norm volume
              (fun x' s' ↦ kernelOsc n K ε (x', y') (s', t)) ∂volume) z.2).trans (le_max_left _ _)
    have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos (sub_pos.2 (by exact_mod_cast hab)))).ne'
    exact (mul_eq_zero.1 (le_antisymm (ge_of_tendsto hreg.2.2
      (eventually_nhdsWithin_iff.2 (Eventually.of_forall hle))) bot_le)).resolve_left hc0
  set N : Set ((Fin n → ℝ) × ℝ) := ⋃ p : {p : ℚ × ℚ // p.1 < p.2},
    closure {w | f w ≤ (p.1.1 : ℝ)} ∩ closure {w | (p.1.2 : ℝ) ≤ f w}
  have hNm : MeasurableSet N :=
    MeasurableSet.iUnion fun _ ↦ (isClosed_closure.inter isClosed_closure).measurableSet
  have hcont {w} (hw : w ∉ N) : ContinuousAt f w := Metric.continuousAt_iff.2 fun δ hδ ↦ by
    obtain ⟨a₁, _, ha₁⟩ := exists_rat_btwn (sub_lt_self (f w) (half_pos hδ))
    obtain ⟨b₂, hb₂, _⟩ := exists_rat_btwn (lt_add_of_pos_right (f w) (half_pos hδ))
    obtain ⟨a, ha_lt, ha_gt⟩ := exists_rat_btwn ha₁
    obtain ⟨b, hb_lt, hb_gt⟩ := exists_rat_btwn hb₂
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (isClosed_closure.isOpen_compl.inter isClosed_closure.isOpen_compl) w
      ⟨fun hm ↦ hw <| Set.mem_iUnion.2 ⟨⟨(a₁, a), by exact_mod_cast ha_lt⟩, hm,
        subset_closure ha_gt.le⟩, fun hm ↦ hw <| Set.mem_iUnion.2
        ⟨⟨(b, b₂), by exact_mod_cast hb_gt⟩, subset_closure hb_lt.le, hm⟩⟩
    refine ⟨ε, hε, fun {u} hu ↦ ?_⟩
    have hu1 : (a₁ : ℝ) < f u := by by_contra! h; exact (hball hu).1 (subset_closure h)
    have hu2 : f u < (b₂ : ℝ) := by by_contra! h; exact (hball hu).2 (subset_closure h)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  set g : (Fin n → ℝ) × ℝ → ℝ := fun w ↦ if w ∈ N then 0 else f w
  refine ⟨g, (measurable_of_isOpen fun U hU ↦ ?_).stronglyMeasurable, ?_⟩
  · rw [show g ⁻¹' U = (if (0 : ℝ) ∈ U then N else ∅) ∪ (interior (f ⁻¹' U) ∩ Nᶜ) by
      ext w; by_cases hw : w ∈ N
      · by_cases h0 : (0 : ℝ) ∈ U <;> simp [g, hw, h0]
      · simp [g, hw, show w ∈ interior (f ⁻¹' U) ↔ f w ∈ U from
          ⟨fun h ↦ interior_subset (s := f ⁻¹' U) h,
           fun h ↦ mem_interior_iff_mem_nhds.2 ((hcont hw).preimage_mem_nhds (hU.mem_nhds h))⟩]]
    refine MeasurableSet.union ?_ (isOpen_interior.measurableSet.inter hNm.compl)
    split_ifs <;> [exact hNm; exact MeasurableSet.empty]
  · rw [EventuallyEq, ae_iff]
    exact measure_mono_null (fun w hw ↦ by by_contra hwn; simp [g, show w ∉ N from hwn] at hw)
      (measure_iUnion_null fun p : {p : ℚ × ℚ // p.1 < p.2} ↦ hnull_ab p.1.1 p.1.2 p.2)

private theorem kernel_decay_bounds {n : ℕ} {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} {c α β : ℝ} (hdec : HasKernelDecay n K p q c α β) :
    (0 < c ∧ (n : ℝ) < α ∧ (1 : ℝ) < β) ∧ ∀ x s y t, ‖K (x, y) (s, t)‖ₑ ≤ ENNReal.ofReal c *
      ENNReal.ofReal ((1 + ‖x - s‖) ^ (-α)) * ENNReal.ofReal ((1 + |y - t|) ^ (-β)) := by
  obtain ⟨hc, hα, hβ, hbd⟩ := hdec; have h2 : 0 ≤ (conjExp q)⁻¹.toReal := ENNReal.toReal_nonneg
  have h1 : 0 ≤ (n : ℝ) * (conjExp p)⁻¹.toReal := by positivity
  have h3 : 0 ≤ (n : ℝ) * (conjExp q)⁻¹.toReal := by positivity
  have hα' : (n : ℝ) < α := by linarith
  refine ⟨⟨hc, hα', by linarith [Nat.cast_nonneg (α := ℝ) n]⟩, fun x s y t ↦ ?_⟩
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hc.le,
    ← ENNReal.ofReal_mul (mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _))]
  refine ENNReal.ofReal_le_ofReal ((hbd x y s t).trans ?_)
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
    ← div_eq_mul_inv, ← div_eq_mul_inv, div_div]
  exact div_le_div_of_nonneg_left hc.le (by positivity) (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) (add_le_add_right (norm_le_l1Norm (x - s)) 1)
      ((Nat.cast_nonneg n).trans hα'.le)) (by positivity))
private theorem lintegral_one_add_norm_rpow_lt_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {γ : ℝ} (hγ : (Module.finrank ℝ E : ℝ) < γ) :
    ∫⁻ s : E, ENNReal.ofReal ((1 + ‖s‖) ^ (-γ)) ∂μ < ∞ := by
  rw [lintegral_congr fun s : E ↦ (Real.eNorm_of_nonneg (by positivity :
      0 ≤ (1 + ‖s‖) ^ (-γ))).symm, ← hasFiniteIntegral_iff_eNorm]
  exact (integrable_one_add_norm (μ := μ) hγ).hasFiniteIntegral
private theorem eLpNorm_one_add_norm_sub_lt_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {γ : ℝ} (hγ : (Module.finrank ℝ E : ℝ) < γ)
    {r : ℝ≥0∞} (hr : 1 ≤ r) :
    ∃ C < ∞, ∀ x : E, eLpNorm (fun s : E ↦ (1 + ‖x - s‖) ^ (-γ)) r μ ≤ C := by
  have hcont (x : E) : Continuous fun s : E ↦ (1 + ‖x - s‖) ^ (-γ) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  rcases eq_or_ne r ∞ with rfl | hrtop
  · refine ⟨1, ENNReal.one_lt_top, fun x ↦ ?_⟩
    rw [eLpNorm_exponent_top (hcont x).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun s ↦ ?_)
    rw [Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_le_one]
    simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (le_add_of_nonneg_right (norm_nonneg _))
      (neg_nonpos.2 ((Nat.cast_nonneg _).trans hγ.le))
  have hr_ge : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrtop hr
  have hγr : (Module.finrank ℝ E : ℝ) < γ * r.toReal := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  refine ⟨(∫⁻ s : E, ENNReal.ofReal ((1 + ‖s‖) ^ (-(γ * r.toReal))) ∂μ) ^ (1 / r.toReal),
    ENNReal.rpow_lt_top_of_nonneg (by positivity) (lintegral_one_add_norm_rpow_lt_top hγr).ne,
    fun x ↦ le_of_eq ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hr).ne' hrtop
      (hcont x).aestronglyMeasurable,
    show (fun s : E ↦ ‖(1 + ‖x - s‖) ^ (-γ)‖ₑ ^ r.toReal) =
      fun s : E ↦ ENNReal.ofReal ((1 + ‖s - x‖) ^ (-(γ * r.toReal))) from funext fun s ↦ by
        rw [norm_sub_rev x s, Real.eNorm_of_nonneg (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity),
          ← Real.rpow_mul (by positivity), neg_mul],
    lintegral_sub_right_eq_self (fun s : E ↦ ENNReal.ofReal ((1 + ‖s‖) ^ (-(γ * r.toReal)))) x]
private theorem lintegral_mul_one_add_norm_sub_eq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (a : ℝ≥0∞) (x : E) (γ : ℝ) :
    ∫⁻ s : E, a * ENNReal.ofReal ((1 + ‖s - x‖) ^ (-γ)) ∂μ =
      a * ∫⁻ s : E, ENNReal.ofReal ((1 + ‖s‖) ^ (-γ)) ∂μ := by
  have hm : Measurable fun s : E ↦ ENNReal.ofReal ((1 + ‖s - x‖) ^ (-γ)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).measurable
  rw [lintegral_const_mul a hm,
    lintegral_sub_right_eq_self (fun u : E ↦ ENNReal.ofReal ((1 + ‖u‖) ^ (-γ))) x]

/-- Decaying kernels satisfy `eWnorm n (fun z w ↦ ‖K z w‖ₑ) < ∞`. -/
theorem eWnorm_lt_top_of_hasKernelDecay {n : ℕ} {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} {c α β : ℝ} (hdec : HasKernelDecay n K p q c α β) :
    eWnorm n (fun z w ↦ ‖K z w‖ₑ) < ∞ := by
  obtain ⟨⟨_, hα, hβ⟩, hKbd⟩ := kernel_decay_bounds hdec
  set Ix : ℝ≥0∞ := ∫⁻ s : Fin n → ℝ, ENNReal.ofReal ((1 + ‖s‖) ^ (-α)) ∂volume
  set Iy : ℝ≥0∞ := ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ (-β)) ∂volume
  have hIx : Ix < ∞ :=
    lintegral_one_add_norm_rpow_lt_top (by simpa [Module.finrank_fin_fun] using hα)
  have hIy : Iy < ∞ := by
    simpa [Iy, Real.norm_eq_abs] using lintegral_one_add_norm_rpow_lt_top
      (μ := (volume : Measure ℝ)) (by simpa [Module.finrank_self] using hβ)
  have hW0x (y t : ℝ) : eW0Norm (volume : Measure (Fin n → ℝ)) (fun x s ↦ ‖K (x, y) (s, t)‖ₑ) ≤
      ENNReal.ofReal c * ENNReal.ofReal ((1 + |y - t|) ^ (-β)) * Ix := by
    rw [eW0Norm_def]; refine max_le (iSup_le fun x ↦ ?_) (iSup_le fun s ↦ ?_)
    · exact (lintegral_mono fun s' ↦ (hKbd x s' y t).trans_eq
        (by rw [norm_sub_rev x s']; ring)).trans_eq (lintegral_mul_one_add_norm_sub_eq _ x α)
    · exact (lintegral_mono fun x' ↦ (hKbd x' s y t).trans_eq
        (by ring)).trans_eq (lintegral_mul_one_add_norm_sub_eq _ s α)
  have hWy (f : ℝ → ℝ → ℝ≥0∞) (hf : ∀ u v, f u v ≤ ENNReal.ofReal c * Ix *
      ENNReal.ofReal ((1 + ‖v - u‖) ^ (-β))) (u : ℝ) :
      ∫⁻ v, f u v ∂volume ≤ ENNReal.ofReal c * Ix * Iy :=
    (lintegral_mono (hf u)).trans_eq (by
      have h := lintegral_mul_one_add_norm_sub_eq (μ := (volume : Measure ℝ))
        (ENNReal.ofReal c * Ix) u β
      simpa [Iy, Real.norm_eq_abs] using h)
  rw [eWnorm_def, eW0Norm_def]
  exact (max_le (iSup_le <| hWy _ fun y t ↦ (hW0x y t).trans_eq
      (by rw [Real.norm_eq_abs, abs_sub_comm y]; ring))
    (iSup_le <| hWy _ fun t y ↦ (hW0x y t).trans_eq (by rw [Real.norm_eq_abs]; ring))).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIx) hIy)
private theorem exists_kernel_section_bound {n : ℕ}
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ} {p q r₁ r₂ : ℝ≥0∞} {c α β : ℝ}
    (hdec : HasKernelDecay n K p q c α β) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    ∃ M < ∞, ∀ z, AEStronglyMeasurable (K z) ((volume : Measure (Fin n → ℝ)).prod volume) →
      MemMixedFun n (K z) r₁ r₂ ∧ eMixedFunNorm n (K z) r₁ r₂ ≤ M := by
  obtain ⟨⟨hc, hα, hβ⟩, hKbd⟩ := kernel_decay_bounds hdec
  obtain ⟨Cx, hCx, hCx_le⟩ := eLpNorm_one_add_norm_sub_lt_top
    (μ := (volume : Measure (Fin n → ℝ))) (by simpa [Module.finrank_fin_fun] using hα) hr₁
  obtain ⟨Cy, hCy, hCy_le⟩ := eLpNorm_one_add_norm_sub_lt_top
    (μ := (volume : Measure ℝ)) (by simpa [Module.finrank_self] using hβ) hr₂
  have hMlt : ENNReal.ofReal c * Cx * Cy < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCx) hCy
  refine ⟨ENNReal.ofReal c * Cx * Cy, hMlt, fun ⟨x, y⟩ hKxy ↦ ?_⟩
  have hle : eMixedFunNorm n (K (x, y)) r₁ r₂ ≤ ENNReal.ofReal c * Cx * Cy := by
    rw [eMixedFunNorm_def]
    refine (eMixedLpNorm_mono_enorm_ae
      (g := fun w : (Fin n → ℝ) × ℝ ↦ (c * (1 + ‖x - w.1‖) ^ (-α)) * (1 + |y - w.2|) ^ (-β))
      hKxy (Eventually.of_forall fun ⟨s, t⟩ ↦ (hKbd x s y t).trans_eq (by
        rw [Real.eNorm_of_nonneg (mul_nonneg (mul_nonneg hc.le (by positivity)) (by positivity)),
          ENNReal.ofReal_mul (mul_nonneg hc.le (by positivity)), ENNReal.ofReal_mul hc.le]))
      r₁ r₂).trans ?_
    rw [eMixedLpNorm_prod_mul (u := fun s ↦ c * (1 + ‖x - s‖) ^ (-α))
        (v := fun t : ℝ ↦ (1 + |y - t|) ^ (-β))
        (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).aestronglyMeasurable
        r₁ r₂,
      show eLpNorm (fun s ↦ c * (1 + ‖x - s‖) ^ (-α)) r₁ volume =
          ENNReal.ofReal c * eLpNorm (fun s ↦ (1 + ‖x - s‖) ^ (-α)) r₁ volume from by
        change eLpNorm (c • fun s ↦ (1 + ‖x - s‖) ^ (-α)) r₁ volume = _
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hc.le], mul_assoc, mul_assoc]
    exact mul_le_mul_right (mul_le_mul' (hCx_le x)
      (by simpa only [Real.norm_eq_abs] using hCy_le y)) _
  rw [memMixedFun_iff, memMixedLp_iff, ← eMixedFunNorm_def]
  exact ⟨⟨hKxy, hle.trans_lt hMlt⟩, hle⟩

/-- Uniform `L^{r₁, r₂}` bound for kernel sections `K z` under `HasKernelDecay` and pointwise
section `AEStronglyMeasurable`. -/
theorem eMixedFunNorm_kernel_apply_le_of_hasKernelDecay {n : ℕ}
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ} {p q r₁ r₂ : ℝ≥0∞} {c α β : ℝ}
    (hdec : HasKernelDecay n K p q c α β) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hKsec : ∀ z, AEStronglyMeasurable (K z) ((volume : Measure (Fin n → ℝ)).prod volume)) :
    ∃ M < ∞, ∀ z, MemMixedFun n (K z) r₁ r₂ ∧ eMixedFunNorm n (K z) r₁ r₂ ≤ M := by
  obtain ⟨M, hM, hbound⟩ := exists_kernel_section_bound hdec hr₁ hr₂
  exact ⟨M, hM, fun z ↦ hbound z (hKsec z)⟩

/-- Under `HasKernelDecay` and `IsRegularKernel`, every kernel section `K z` belongs uniformly
to both `L^{p', q'}` and `L^{p, q}`. -/
theorem sup_kernel_mixedNorm_lt_top {n : ℕ} {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β : ℝ}
    (hdec : HasKernelDecay n K p q c α β) (hreg : IsRegularKernel n K) :
    (∃ M < ∞, ∀ z, MemMixedFun n (K z) (conjExp p) (conjExp q) ∧
        eMixedFunNorm n (K z) (conjExp p) (conjExp q) ≤ M) ∧
      (∃ M' < ∞, ∀ z, MemMixedFun n (K z) p q ∧ eMixedFunNorm n (K z) p q ≤ M') :=
  ⟨eMixedFunNorm_kernel_apply_le_of_hasKernelDecay hdec (one_le_conjExp hp) (one_le_conjExp hq)
      (aestronglyMeasurable_kernel_apply_of_isRegularKernel hreg),
   eMixedFunNorm_kernel_apply_le_of_hasKernelDecay hdec hp hq
      (aestronglyMeasurable_kernel_apply_of_isRegularKernel hreg)⟩

/-- Almost-everywhere version of `sup_kernel_mixedNorm_lt_top` requiring only joint
`AEStronglyMeasurable (Function.uncurry K)` (without `IsRegularKernel`). -/
theorem sup_kernel_mixedNorm_lt_top_ae {n : ℕ} {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β : ℝ} (hdec : HasKernelDecay n K p q c α β)
    (hK : AEStronglyMeasurable (Function.uncurry K)
      (((volume : Measure (Fin n → ℝ)).prod volume).prod
        ((volume : Measure (Fin n → ℝ)).prod volume))) :
    ∃ M < ∞, ∃ M' < ∞, ∀ᵐ z ∂((volume : Measure (Fin n → ℝ)).prod volume),
      (MemMixedFun n (K z) (conjExp p) (conjExp q) ∧
          eMixedFunNorm n (K z) (conjExp p) (conjExp q) ≤ M) ∧
        (MemMixedFun n (K z) p q ∧ eMixedFunNorm n (K z) p q ≤ M') := by
  obtain ⟨M, hM, hB₁⟩ := exists_kernel_section_bound hdec (one_le_conjExp hp) (one_le_conjExp hq)
  obtain ⟨M', hM', hB₂⟩ := exists_kernel_section_bound hdec hp hq
  refine ⟨M, hM, M', hM', (Measure.ae_ae_of_ae_prod hK.ae_eq_mk).mono fun z hz ↦ ?_⟩
  have hKz : AEStronglyMeasurable (K z) ((volume : Measure (Fin n → ℝ)).prod volume) :=
    (hK.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left).aestronglyMeasurable.congr
      (hz.mono fun _ h ↦ h.symm)
  exact ⟨hB₁ z hKz, hB₂ z hKz⟩

end DecayKernel

section FrameDecomposition

private abbrev Pt (n : ℕ) := (Fin n → ℝ) × ℝ
private abbrev Idx (n : ℕ) := (Fin n → ℤ) × ℤ
private noncomputable abbrev measR (n : ℕ) : Measure (Pt n) :=
  (volume : Measure (Fin n → ℝ)).prod volume
private noncomputable abbrev sc2 (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n + 1 : ℤ))
private noncomputable abbrev gExp (n : ℕ) (r₁ r₂ : ℝ≥0∞) : ℝ :=
  1 / r₂.toReal + (n : ℝ) / r₁.toReal - (n + 1 : ℝ)
private noncomputable abbrev gExp' (n : ℕ) (r₁ r₂ : ℝ≥0∞) : ℝ :=
  -(1 / r₂.toReal) - (n : ℝ) / r₁.toReal
private noncomputable abbrev qInd (n : ℕ) (η : ℝ) (idx : Idx n) : Pt n → ℝ :=
  (gridQ n η idx).indicator fun _ ↦ 1
private lemma MemMixedFun.aesm {n : ℕ} {f : Pt n → ℝ} {r₁ r₂ : ℝ≥0∞}
    (hf : MemMixedFun n f r₁ r₂) : AEStronglyMeasurable f (measR n) :=
  ((memMixedFun_iff _ _ _ _).1 hf).1
private lemma MemMixedFun.norm_lt {n : ℕ} {f : Pt n → ℝ} {r₁ r₂ : ℝ≥0∞}
    (hf : MemMixedFun n f r₁ r₂) : eMixedFunNorm n f r₁ r₂ < ∞ :=
  ((memMixedFun_iff _ _ _ _).1 hf).eMixedLpNorm_lt_top
private lemma MemMixedFun.sub' {n : ℕ} {f g : Pt n → ℝ} {r₁ r₂ : ℝ≥0∞} (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (hf : MemMixedFun n f r₁ r₂) (hg : MemMixedFun n g r₁ r₂) :
    MemMixedFun n (fun z ↦ f z - g z) r₁ r₂ :=
  (memMixedFun_iff _ _ _ _).2 (((memMixedFun_iff _ _ _ _).1 hf).sub hr₁ hr₂
    ((memMixedFun_iff _ _ _ _).1 hg))
private lemma MemMixedFun.smul' {n : ℕ} {f : Pt n → ℝ} {r₁ r₂ : ℝ≥0∞} (c : ℝ)
    (hf : MemMixedFun n f r₁ r₂) : MemMixedFun n (c • f) r₁ r₂ :=
  (memMixedFun_iff _ _ _ _).2 (((memMixedFun_iff _ _ _ _).1 hf).const_smul c)
private lemma memMixedFun_kernel_sec {n : ℕ} {K : Pt n → Pt n → ℝ} {p q r₁ r₂ : ℝ≥0∞}
    {c α β : ℝ} (hdec : HasKernelDecay n K p q c α β) (hreg : IsRegularKernel n K)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (z : Pt n) : MemMixedFun n (K z) r₁ r₂ :=
  ((eMixedFunNorm_kernel_apply_le_of_hasKernelDecay hdec hr₁ hr₂
    (aestronglyMeasurable_kernel_apply_of_isRegularKernel hreg)).choose_spec.2 z).1
private lemma eMixedLpNorm_enorm_eq {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν)) (r₁ r₂ : ℝ≥0∞) :
    eMixedLpNorm (fun z ↦ ‖f z‖ₑ) r₁ r₂ μ ν = eMixedLpNorm f r₁ r₂ μ ν := by
  simpa using eMixedLpNorm_enorm_rpow hf one_pos r₁ r₂
private lemma rpow_grid_cancel {n : ℕ} {η : ℝ} (hη : 0 < η) (r₁ r₂ : ℝ≥0∞) :
    η ^ gExp n r₁ r₂ * η ^ gExp' n r₁ r₂ = η ^ (-(n + 1 : ℝ)) := by
  rw [← Real.rpow_add hη]; congr 1; simp only [gExp, gExp']; ring
private lemma enorm_two_zpow_neg_le_one (n : ℕ) : ‖sc2 n‖ₑ ≤ 1 := by
  rw [sc2, Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_le_one, zpow_neg]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
private lemma mem_cube_of_two_mul_max_le {n : ℕ} {x : Fin n → ℝ} {y M : ℝ}
    (h : 2 * max ‖x‖ |y| ≤ M) : (x, y) ∈ cube n M M := by
  rw [mem_cube_iff, mem_boxSpace_iff, mem_boxTime_iff]; refine ⟨fun k ↦ ?_, ?_⟩
  · have hk : |x k| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x k
    have hl := abs_le.1 (show |x k| ≤ M / 2 by linarith [le_max_left ‖x‖ |y|])
    exact ⟨by linarith, hl.2⟩
  · have hl := abs_le.1 (show |y| ≤ M / 2 by linarith [le_max_right ‖x‖ |y|])
    exact ⟨by linarith, hl.2⟩
private lemma summable_of_tsum_enorm_ne_top {ι : Type*} {f : ι → ℝ} (hf : ∑' i, ‖f i‖ₑ ≠ ∞) :
    Summable f := by
  refine Summable.of_norm (summable_of_sum_le (c := (∑' i, ‖f i‖ₑ).toReal)
    (fun i ↦ norm_nonneg (f i)) fun s ↦ ?_)
  rw [show ∑ i ∈ s, ‖f i‖ = (∑ i ∈ s, ‖f i‖ₑ).toReal by
    rw [ENNReal.toReal_sum fun _ _ ↦ eNorm_ne_top]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]]
  exact ENNReal.toReal_mono hf (CompleteLattice.summable.sum_le_tsum s (fun _ _ ↦ zero_le))
private lemma lintegral_mul_le_eMixedLpNorm_mul {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {f g : α × β → ℝ≥0∞} (hf : AEMeasurable f (μ.prod ν)) (hg : AEMeasurable g (μ.prod ν)) :
    ∫⁻ z, f z * g z ∂(μ.prod ν) ≤
      eMixedLpNorm f p q μ ν * eMixedLpNorm g (conjExp p) (conjExp q) μ ν := by
  have hprod : AEStronglyMeasurable (fun z ↦ f z * g z) (μ.prod ν) :=
    (hf.mul hg).aestronglyMeasurable
  rw [show ∫⁻ z, f z * g z ∂(μ.prod ν) = eMixedLpNorm (fun z ↦ f z * g z) 1 1 μ ν by
      rw [eMixedLpNorm_eq_eLpNorm_prod hprod 1,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top hprod]; simp,
    eMixedLpNorm_def, eMixedLpNorm_def, eMixedLpNorm_def]
  have hp' := holderConjugate_conjExp hp; have hq' := holderConjugate_conjExp hq
  refine (eLpNorm_mono_eNorm_ae (hprod.eLpNorm_prod_left (q := 1)) ?_).trans
    (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal
      (hf.aestronglyMeasurable.eLpNorm_prod_left (q := p))
      (hg.aestronglyMeasurable.eLpNorm_prod_left (q := conjExp p)))
  filter_upwards [hf.aestronglyMeasurable.prodMk_right,
    hg.aestronglyMeasurable.prodMk_right] with t hft hgt
  rw [eNorm_eq_self]; exact eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal hft hgt
private lemma memMixedFun_indicator_subset_cube {n : ℕ} {N : ℝ} {D : Set (Pt n)}
    (hD : MeasurableSet D) (hsub : D ⊆ cube n N N) (r₁ r₂ : ℝ≥0∞) :
    MemMixedFun n (D.indicator fun _ ↦ (1 : ℝ)) r₁ r₂ := by
  set M := max N 0; have hsub' : D ⊆ boxSpace n M ×ˢ boxTime M := fun ⟨x, y⟩ hmem ↦ by
    have h' := hsub hmem; rw [mem_cube_iff, mem_boxSpace_iff, mem_boxTime_iff] at h'
    exact ⟨mem_boxSpace_iff.2 fun k ↦ ⟨by linarith [(h'.1 k).1, le_max_left N 0],
      by linarith [(h'.1 k).2, le_max_left N 0]⟩, mem_boxTime_iff.2
      ⟨by linarith [h'.2.1, le_max_left N 0], by linarith [h'.2.2, le_max_left N 0]⟩⟩
  have hmeas : AEStronglyMeasurable (D.indicator fun _ ↦ (1 : ℝ)) (measR n) :=
    aestronglyMeasurable_const.indicator hD
  refine (memMixedFun_iff _ _ _ _).2 ⟨hmeas, ((eMixedLpNorm_mono_enorm_ae
    (g := (boxSpace n M ×ˢ boxTime M).indicator fun _ ↦ (1 : ℝ)) hmeas
    (Eventually.of_forall fun z ↦ by by_cases hz : z ∈ D <;> [simp [hz, hsub' hz]; simp [hz]])
    r₁ r₂).trans (eMixedLpNorm_indicator_prod_le (measurableSet_boxSpace n M)
    (measurableSet_boxTime M) r₁ r₂)).trans_lt ?_⟩
  rw [volume_boxSpace (le_max_right N 0), volume_boxTime M]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
    ENNReal.ofReal_lt_top.ne) (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
    ENNReal.ofReal_lt_top.ne)
private lemma eLpNorm_lintegral_count_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] {f : α → ℕ → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) {r : ℝ≥0∞}
    (hr : 1 ≤ r) : eLpNorm (fun x ↦ ∫⁻ k : ℕ, f x k ∂Measure.count) r μ ≤
      ∫⁻ k : ℕ, eLpNorm (fun x ↦ f x k) r μ ∂Measure.count := by
  have hmeasL : AEStronglyMeasurable (fun x ↦ ∫⁻ k : ℕ, f x k ∂Measure.count) μ :=
    (hf.lintegral_prod_right' (ν := Measure.count)).aestronglyMeasurable
  have hfk (k : ℕ) : AEStronglyMeasurable (fun x ↦ f x k) μ :=
    (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  rcases eq_or_ne r ∞ with rfl | hrtop
  · rw [eLpNorm_exponent_top hmeasL]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ((ae_all_iff.2 fun k ↦ by
      have := ae_le_eLpNormEssSup (f := fun x ↦ f x k) (μ := μ)
      simpa only [eNorm_eq_self, ← eLpNorm_exponent_top (hfk k)] using this).mono fun _ hx ↦ by
      rw [eNorm_eq_self]; exact lintegral_mono hx)
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop hmeasL]; simp only [eNorm_eq_self]
  refine (TauCeti.lintegral_Lp_lintegral_le hf.aemeasurable
    (by simpa using ENNReal.toReal_mono hrtop hr)).trans_eq (lintegral_congr fun k ↦ ?_)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop (hfk k)]; simp only [eNorm_eq_self]
private lemma eMixedLpNorm_tsum_nat_le {n : ℕ} {g : ℕ → Pt n → ℝ} {r₁ r₂ : ℝ≥0∞}
    (hg : ∀ k, AEStronglyMeasurable (g k) (measR n)) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    eMixedLpNorm (fun z ↦ ∑' k : ℕ, ‖g k z‖ₑ) r₁ r₂ volume volume ≤
      ∑' k : ℕ, eMixedFunNorm n (g k) r₁ r₂ := by
  set G' : Pt n × ℕ → ℝ≥0∞ := fun p ↦ ‖(hg p.2).mk (g p.2) p.1‖ₑ
  have hG'm : Measurable G' := fun s hs ↦ by
    rw [show G' ⁻¹' s = ⋃ k : ℕ, ((fun z ↦ ‖(hg k).mk (g k) z‖ₑ) ⁻¹' s) ×ˢ {k} by
      ext ⟨z, k⟩; simp [G']]
    exact MeasurableSet.iUnion fun k ↦
      ((hg k).measurable_mk.eNorm hs).prod (measurableSet_singleton k)
  have hcongr_k (k : ℕ) : (fun z ↦ ‖g k z‖ₑ) =ᵐ[measR n] fun z ↦ G' (z, k) :=
    (hg k).ae_eq_mk.mono fun z hz ↦ by simp only [G', hz]
  have htsum_ae : (fun z ↦ ∑' k : ℕ, ‖g k z‖ₑ) =ᵐ[measR n]
      fun z ↦ ∫⁻ k : ℕ, G' (z, k) ∂Measure.count := (ae_all_iff.2 hcongr_k).mono fun z hz ↦ by
    dsimp only; rw [lintegral_count]; exact tsum_congr hz
  rw [eMixedLpNorm_congr_ae htsum_ae, eMixedLpNorm_def]
  have hL : AEStronglyMeasurable (fun z ↦ ∫⁻ k : ℕ, G' (z, k) ∂Measure.count) (measR n) :=
    (hG'm.lintegral_prod_right' (ν := Measure.count)).aestronglyMeasurable
  refine (eLpNorm_mono_eNorm hL.eLpNorm_prod_left
    (g := fun y ↦ ∫⁻ k : ℕ, eLpNorm (fun x ↦ G' ((x, y), k)) r₁ volume ∂Measure.count) fun y ↦ by
      simpa only [eNorm_eq_self] using eLpNorm_lintegral_count_le (f := fun x k ↦ G' ((x, y), k))
        (hG'm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)) hr₁).trans ?_
  have hsm : Measurable fun p : (ℝ × ℕ) ↦ eLpNorm (fun x : Fin n → ℝ ↦ G' ((x, p.1), p.2))
      r₁ volume := (hG'm.comp ((measurable_snd.prodMk measurable_fst.fst).prodMk
    measurable_fst.snd)).eLpNorm_prod_right
  refine (eLpNorm_lintegral_count_le hsm hr₂).trans_eq (by
    rw [lintegral_count]; refine tsum_congr fun k ↦ ?_
    change eMixedLpNorm (fun z ↦ G' (z, k)) r₁ r₂ volume volume = eMixedFunNorm n (g k) r₁ r₂
    rw [eMixedFunNorm_def, ← eMixedLpNorm_congr_ae (hcongr_k k), eMixedLpNorm_enorm_eq (hg k)])
private lemma integrable_mul_conjExp {n : ℕ} {r₁ r₂ : ℝ≥0∞} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {f g : Pt n → ℝ} (hf : MemMixedFun n f r₁ r₂)
    (hg : MemMixedFun n g (conjExp r₁) (conjExp r₂)) : Integrable (fun z ↦ f z * g z) (measR n) :=
  @MemMixedLp.integrable_mul (Fin n → ℝ) ℝ _ _ volume volume _ _ ℝ _
    r₁ (conjExp r₁) r₂ (conjExp r₂) (holderConjugate_conjExp hr₁) (holderConjugate_conjExp hr₂)
    f g ((memMixedFun_iff _ _ _ _).1 hf) ((memMixedFun_iff _ _ _ _).1 hg)
private lemma integrable_kernel_mul_of_memMixedFun {n : ℕ} {K : Pt n → Pt n → ℝ}
    {p q r₁ r₂ : ℝ≥0∞} {c α β : ℝ} (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {f : Pt n → ℝ} (hf : MemMixedFun n f r₁ r₂) (z : Pt n) :
    Integrable (fun w ↦ K z w * f w) (measR n) :=
  integrable_mul_conjExp (one_le_conjExp hr₁) (one_le_conjExp hr₂)
    (memMixedFun_kernel_sec hdec hreg (one_le_conjExp hr₁) (one_le_conjExp hr₂) z)
    (by rwa [conjExp_conjExp hr₁, conjExp_conjExp hr₂])
private lemma abs_integralOp_le_of_memMixedFun {n : ℕ} {K : Pt n → Pt n → ℝ}
    {p q r₁ r₂ : ℝ≥0∞} {c α β : ℝ} (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ f : Pt n → ℝ, MemMixedFun n f r₁ r₂ → ∀ z,
      |integralOp n K f z| ≤ M₀ * mixedFunNorm n f r₁ r₂ := by
  obtain ⟨M, hM, hKz⟩ := eMixedFunNorm_kernel_apply_le_of_hasKernelDecay hdec
    (one_le_conjExp hr₁) (one_le_conjExp hr₂)
    (aestronglyMeasurable_kernel_apply_of_isRegularKernel hreg)
  refine ⟨M.toReal, ENNReal.toReal_nonneg, fun f hf z ↦ ?_⟩; rw [integralOp_def]
  have hpair := @abs_integral_mul_le_mixedLpNorm_mul (Fin n → ℝ) ℝ _ _ volume volume _ _
    (conjExp r₁) r₁ (conjExp r₂) r₂ (holderConjugate_conjExp hr₁).symm
    (holderConjugate_conjExp hr₂).symm (K z) f
    ((memMixedFun_iff _ _ _ _).1 (hKz z).1) ((memMixedFun_iff _ _ _ _).1 hf)
  rw [← mixedFunNorm_def (f := K z), ← mixedFunNorm_def (f := f)] at hpair
  exact hpair.trans (mul_le_mul_of_nonneg_right (by
    rw [mixedFunNorm_def, mixedLpNorm_def, ← eMixedFunNorm_def]
    exact ENNReal.toReal_mono hM.ne (hKz z).2) (mixedFunNorm_nonneg _ _ _ _))

/-- Symmetry of `integralOp n K` with respect to the `L^{p, q}` / `L^{p', q'}` pairing when `K` is
symmetric, decaying, and regular. -/
theorem integral_integralOp_eq {n : ℕ} {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q r₁ r₂ : ℝ≥0∞} {c α β : ℝ} (hsym : IsSymmetricKernel n K)
    (hdec : HasKernelDecay n K p q c α β) (hreg : IsRegularKernel n K)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) {f g : (Fin n → ℝ) × ℝ → ℝ}
    (hf : MemMixedFun n f r₁ r₂) (hg : MemMixedFun n g (conjExp r₁) (conjExp r₂)) :
    ∫ z, integralOp n K f z * g z ∂((volume : Measure (Fin n → ℝ)).prod volume) =
      ∫ w, f w * integralOp n K g w ∂((volume : Measure (Fin n → ℝ)).prod volume) := by
  have hK := hreg.1
  have hF_meas : AEStronglyMeasurable (fun z ↦ ∫⁻ w, ‖K z w‖ₑ * ‖f w‖ₑ ∂measR n) (measR n) := by
    refine ⟨_, ((hK.measurable_mk.eNorm.mul (hf.aesm.measurable_mk.eNorm.comp
      measurable_snd)).lintegral_prod_right' (ν := measR n)).stronglyMeasurable, ?_⟩
    filter_upwards [Measure.ae_ae_of_ae_prod hK.ae_eq_mk] with z hz
    refine lintegral_congr_ae ?_; filter_upwards [hz, hf.aesm.ae_eq_mk] with w hzw hfw
    change ‖K z w‖ₑ * ‖f w‖ₑ = ‖hK.mk _ (z, w)‖ₑ * ‖hf.aesm.mk f w‖ₑ
    change K z w = hK.mk _ (z, w) at hzw; rw [hzw, hfw]
  have hF_norm :
      eMixedLpNorm (fun z ↦ ∫⁻ w, ‖K z w‖ₑ * ‖f w‖ₑ ∂measR n) r₁ r₂ volume volume < ∞ := by
    have hS := eMixedLpNorm_lintegral_mul_le (μ₁ := (volume : Measure (Fin n → ℝ)))
      (μ₂ := (volume : Measure ℝ)) (H := fun z w ↦ ‖K z w‖ₑ) hK.eNorm hf.aesm.eNorm hr₁ hr₂
    rw [eMixedLpNorm_enorm_eq hf.aesm, ← eMixedFunNorm_def] at hS
    exact hS.trans_lt (ENNReal.mul_lt_top (eWnorm_lt_top_of_hasKernelDecay hdec) hf.norm_lt)
  have hprod_int : Integrable (fun q : Pt n × Pt n ↦ K q.1 q.2 * f q.2 * g q.1)
      ((measR n).prod (measR n)) := by
    have hmeas : AEStronglyMeasurable (fun q : Pt n × Pt n ↦ K q.1 q.2 * f q.2 * g q.1)
        ((measR n).prod (measR n)) := (hK.mul hf.aesm.comp_snd).mul hg.aesm.comp_fst
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hmeas.eNorm,
      show (fun z ↦ ∫⁻ w, ‖K z w * f w * g z‖ₑ ∂measR n) =
        fun z ↦ (∫⁻ w, ‖K z w‖ₑ * ‖f w‖ₑ ∂measR n) * ‖g z‖ₑ from funext fun z ↦ by
          simp_rw [eNorm_mul]; exact lintegral_mul_const' _ _ eNorm_ne_top]
    have hpair := lintegral_mul_le_eMixedLpNorm_mul hr₁ hr₂ hF_meas.aemeasurable hg.aesm.eNorm
    rw [eMixedLpNorm_enorm_eq hg.aesm, ← eMixedFunNorm_def] at hpair
    exact hpair.trans_lt (ENNReal.mul_lt_top hF_norm hg.norm_lt)
  calc ∫ z, integralOp n K f z * g z ∂measR n
      = ∫ z, ∫ w, K z w * f w * g z ∂measR n ∂measR n := integral_congr_ae
          (Eventually.of_forall fun z ↦ by dsimp only; rw [integralOp_def, ← integral_mul_const])
    _ = ∫ w, ∫ z, K z w * f w * g z ∂measR n ∂measR n :=
        integral_integral_swap (f := fun z w ↦ K z w * f w * g z) hprod_int
    _ = ∫ w, f w * integralOp n K g w ∂measR n := integral_congr_ae (Eventually.of_forall fun w ↦
        by dsimp only; rw [integralOp_def, ← integral_const_mul]
           exact integral_congr_ae (Eventually.of_forall fun z ↦ by
             dsimp only; rw [hsym w z]; ring))

/-- Almost-everywhere reproducing identity `T(K z) =ᵐ K z` on `L^{p', q'}` sections, deduced
from `IsIdempotentKernel n K p q` and symmetry. -/
theorem integralOp_kernel_ae_eq {n : ℕ} {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β : ℝ} (hsym : IsSymmetricKernel n K)
    (hdec : HasKernelDecay n K p q c α β) (hreg : IsRegularKernel n K)
    (hIdem : IsIdempotentKernel n K p q) (z : (Fin n → ℝ) × ℝ) :
    integralOp n K (K z) =ᵐ[(volume : Measure (Fin n → ℝ)).prod volume] K z := by
  have hKz := memMixedFun_kernel_sec hdec hreg (one_le_conjExp hp) (one_le_conjExp hq) z
  have hTKz := memMixedFun_integralOp hreg.1 (eWnorm_lt_top_of_hasKernelDecay hdec) hKz
    (one_le_conjExp hp) (one_le_conjExp hq)
  have hres (N : ℕ) :
      (fun w ↦ integralOp n K (K z) w - K z w) =ᵐ[(measR n).restrict (cube n N N)] 0 := by
    have hint : IntegrableOn (fun w ↦ integralOp n K (K z) w - K z w) (cube n N N) (measR n) := by
      rw [← integrable_indicator_iff (measurableSet_cube n N N)]
      exact (integrable_mul_conjExp hp hq
        (memMixedFun_indicator_subset_cube (measurableSet_cube n N N) Subset.rfl p q)
        (hTKz.sub' (one_le_conjExp hp) (one_le_conjExp hq) hKz)).congr
        (Eventually.of_forall fun w ↦ by by_cases hw : w ∈ cube n N N <;> simp [hw])
    refine hint.ae_eq_zero_of_forall_setIntegral_eq_zero fun B hBm _ ↦ ?_
    rw [Measure.restrict_restrict hBm]; have hBCm := hBm.inter (measurableSet_cube n N N)
    set g : Pt n → ℝ := (B ∩ cube n N N).indicator fun _ ↦ (1 : ℝ)
    have hg := memMixedFun_indicator_subset_cube hBCm Set.inter_subset_right p q
    have hcomm (u : Pt n → ℝ) : integralOp n K u z = ∫ w, u w * K z w ∂measR n := by
      rw [integralOp_def]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [← integral_indicator hBCm, integral_congr_ae (Eventually.of_forall fun w ↦ by
      change (B ∩ cube n N N).indicator (fun w ↦ integralOp n K (K z) w - K z w) w =
        g w * integralOp n K (K z) w - g w * K z w
      by_cases hw : w ∈ B ∩ cube n N N <;> simp [g, hw]),
      integral_sub (integrable_mul_conjExp hp hq hg hTKz) (integrable_mul_conjExp hp hq hg hKz),
      ← integral_integralOp_eq hsym hdec hreg hp hq hg hKz, ← hcomm, (hIdem g hg).2 z, hcomm,
      sub_self]
  have huniv : (⋃ N : ℕ, cube n N N) = Set.univ := Set.eq_univ_iff_forall.2 fun ⟨x, y⟩ ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * max ‖x‖ |y|)
    exact Set.mem_iUnion.2 ⟨N, mem_cube_of_two_mul_max_le hN.le⟩
  have hzero : (fun w ↦ integralOp n K (K z) w - K z w) =ᵐ[measR n] 0 := by
    rw [← Measure.restrict_univ (μ := measR n), ← huniv]
    exact (ae_restrict_iUnion_iff (fun N : ℕ ↦ cube n N N) _).2 hres
  exact hzero.mono fun _ hw ↦ sub_eq_zero.1 hw

/-- Under `IsSymmetricKernel`, `HasKernelDecay`, `IsRegularKernel`, and `IsIdempotentKernel` on
`L^{p, q}`, `T = integralOp n K` is also idempotent on the dual space `L^{p', q'}`. -/
theorem isIdempotentKernel_conjExp {n : ℕ} {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β : ℝ} (hsym : IsSymmetricKernel n K)
    (hdec : HasKernelDecay n K p q c α β) (hreg : IsRegularKernel n K)
    (hIdem : IsIdempotentKernel n K p q) :
    IsIdempotentKernel n K (conjExp p) (conjExp q) := fun h hh ↦
  ⟨memMixedFun_integralOp hreg.1 (eWnorm_lt_top_of_hasKernelDecay hdec) hh
      (one_le_conjExp hp) (one_le_conjExp hq), fun z ↦
    (integral_integralOp_eq hsym hdec hreg hp hq (memMixedFun_kernel_sec hdec hreg hp hq z)
      hh).symm.trans (integral_congr_ae ((integralOp_kernel_ae_eq hp hq hsym hdec hreg hIdem
        z).mono fun _ hw ↦ by dsimp only; rw [hw]))⟩

private noncomputable def boxDual (n : ℕ) (p q : ℝ≥0∞) (η : ℝ) (idx : Idx n) (w : Pt n) : ℝ :=
  sc2 n * η ^ gExp n p q * qInd n η idx w
private noncomputable def boxAvgOp (n : ℕ) (η : ℝ) (f : Pt n → ℝ) (w : Pt n) : ℝ :=
  ∑' idx : Idx n,
    sc2 n * η ^ (-(n + 1 : ℝ)) * (∫ u in gridQ n η idx, f u ∂measR n) * qInd n η idx w
private noncomputable def frameOp (n : ℕ) (K : Pt n → Pt n → ℝ) (η : ℝ) (f : Pt n → ℝ)
    (z : Pt n) : ℝ := integralOp n K (boxAvgOp n η f) z
private lemma memMixedFun_gridQ_indicator {n : ℕ} {η : ℝ} (hη : 0 < η) (idx : Idx n)
    (r₁ r₂ : ℝ≥0∞) : MemMixedFun n (qInd n η idx) r₁ r₂ := by
  set M : ℝ := 2 * (‖(gridX n η idx.1, gridY η idx.2)‖ + η / 2)
  refine memMixedFun_indicator_subset_cube (N := M) (measurableSet_gridQ n η idx)
    (fun z hz ↦ ?_) r₁ r₂
  rw [cube_eq_closedBall_of_eq n (by positivity), Metric.mem_closedBall, dist_zero_right]
  rw [gridQ_def, Metric.mem_closedBall, dist_eq_norm] at hz
  linarith [norm_le_norm_sub_add z (gridX n η idx.1, gridY η idx.2),
    show M / 2 = ‖(gridX n η idx.1, gridY η idx.2)‖ + η / 2 by dsimp only [M]; ring]
private lemma memMixedFun_boxDual {n : ℕ} (p q : ℝ≥0∞) {η : ℝ} (hη : 0 < η) (idx : Idx n)
    (r₁ r₂ : ℝ≥0∞) : MemMixedFun n (boxDual n p q η idx) r₁ r₂ :=
  (memMixedFun_gridQ_indicator hη idx r₁ r₂).smul' (sc2 n * η ^ gExp n p q)
private lemma integrableOn_gridQ_of_memMixedFun {n : ℕ} {r₁ r₂ : ℝ≥0∞} (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) {η : ℝ} (hη : 0 < η) {f : Pt n → ℝ} (hf : MemMixedFun n f r₁ r₂)
    (idx : Idx n) : IntegrableOn f (gridQ n η idx) (measR n) := by
  rw [← integrable_indicator_iff (measurableSet_gridQ n η idx)]
  exact (integrable_mul_conjExp hr₁ hr₂ hf
    (memMixedFun_gridQ_indicator hη idx (conjExp r₁) (conjExp r₂))).congr
    (Eventually.of_forall fun w ↦ by by_cases hw : w ∈ gridQ n η idx <;> simp [qInd, hw])
private lemma frameAtom_eq_smul_integralOp_boxDual {n : ℕ} {K : Pt n → Pt n → ℝ}
    (hsym : IsSymmetricKernel n K) (p q : ℝ≥0∞) {η : ℝ} (hη : 0 < η) (idx : Idx n) (z : Pt n) :
    frameAtom n K p q η (gridX n η idx.1, gridY η idx.2) z =
      ((2 : ℝ) ^ (n + 1 : ℤ) * η ^ ((n + 1 : ℝ) - 2 / q.toReal - 2 * (n : ℝ) / p.toReal)) *
        integralOp n K (boxDual n p q η idx) z := by
  rw [frameAtom_def, ← gridQ_def, integralOp_def,
    show (fun w ↦ K z w * boxDual n p q η idx w) =
      fun w ↦ (sc2 n * η ^ gExp n p q) * (gridQ n η idx).indicator (fun w ↦ K w z) w from
      funext fun w ↦ by
        unfold boxDual qInd; by_cases hw : w ∈ gridQ n η idx
        · simp only [Set.indicator_of_mem hw, mul_one, hsym z w]; ring
        · simp [hw],
    integral_const_mul, integral_indicator (measurableSet_gridQ n η idx), ← mul_assoc]
  congr 1; have h2 : (2 : ℝ) ^ (n + 1 : ℤ) * sc2 n = 1 := by
    rw [sc2, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
  have hηe : η ^ ((n + 1 : ℝ) - 2 / q.toReal - 2 * (n : ℝ) / p.toReal) * η ^ gExp n p q =
      η ^ gExp' n p q := by rw [← Real.rpow_add hη]; congr 1; simp only [gExp, gExp']; ring
  calc η ^ gExp' n p q
      = ((2 : ℝ) ^ (n + 1 : ℤ) * sc2 n) *
          (η ^ ((n + 1 : ℝ) - 2 / q.toReal - 2 * (n : ℝ) / p.toReal) * η ^ gExp n p q) := by
        rw [h2, hηe, one_mul]
    _ = _ := by ring
private lemma measurable_tsum_gridQ {n : ℕ} {η : ℝ} (c : Idx n → ℝ) :
    Measurable fun w : Pt n ↦ ∑' idx : Idx n, c idx * qInd n η idx w :=
  Measurable.tsum fun idx ↦
    measurable_const.mul (measurable_const.indicator (measurableSet_gridQ n η idx))
private lemma ennreal_rpow_split (a : ℝ≥0∞) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    0 ≤ 1 - r.toReal⁻¹ ∧ a ^ (1 - r.toReal⁻¹) * a ^ r.toReal⁻¹ = a := by
  have h1 : 0 ≤ 1 - r.toReal⁻¹ := by
    rcases eq_or_ne r ∞ with rfl | htop; · simp
    exact sub_nonneg.2 (inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono htop hr))
  refine ⟨h1, ?_⟩
  rcases eq_or_lt_of_le (by positivity : 0 ≤ r.toReal⁻¹) with h0 | hpos; · rw [← h0]; simp
  rcases eq_or_lt_of_le h1 with h2 | hpos2; · rw [show r.toReal⁻¹ = 1 by linarith]; simp
  rcases eq_or_ne a 0 with rfl | ha0; · simp [hpos, hpos2]
  rcases eq_or_ne a ∞ with rfl | hat; · simp [hpos, hpos2]
  rw [← ENNReal.rpow_add _ _ ha0 hat, sub_add_cancel, ENNReal.rpow_one]
private lemma ennreal_schur_factor (C u v : ℝ≥0∞) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    0 ≤ 1 - r.toReal⁻¹ ∧ (C * u) ^ (1 - r.toReal⁻¹) * (C * v) ^ r.toReal⁻¹ =
      C * (u ^ (1 - r.toReal⁻¹) * v ^ r.toReal⁻¹) := by
  obtain ⟨h0, hC⟩ := ennreal_rpow_split C hr; refine ⟨h0, ?_⟩
  rw [ENNReal.mul_rpow_of_nonneg C _ h0, ENNReal.mul_rpow_of_nonneg C _ (by positivity),
    show C ^ (1 - r.toReal⁻¹) * u ^ (1 - r.toReal⁻¹) * (C ^ r.toReal⁻¹ * v ^ r.toReal⁻¹) =
      (C ^ (1 - r.toReal⁻¹) * C ^ r.toReal⁻¹) * (u ^ (1 - r.toReal⁻¹) * v ^ r.toReal⁻¹) by ring,
    hC]
private noncomputable abbrev yBall (η : ℝ) (j : ℤ) : Set ℝ :=
  Metric.closedBall (gridY η j) (η / 2)
private lemma gridQ_schur_slices {n : ℕ} {η : ℝ} (hη : 0 < η) :
    (∀ i j t, ∫⁻ s, (gridQ n η (i, j)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, t) ∂volume =
        (yBall η j).indicator (fun _ ↦ ENNReal.ofReal (η ^ n)) t) ∧
      (∀ j s t, ∑' i, (gridQ n η (i, j)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, t) ≤
        (yBall η j).indicator (fun _ ↦ (3 : ℝ≥0∞) ^ n) t) ∧
      (∀ (C : ℝ≥0∞) j, ∫⁻ t, (yBall η j).indicator (fun _ ↦ C) t ∂volume ≤ C * ENNReal.ofReal η) ∧
      (∀ (C : ℝ≥0∞) t, ∑' j, (yBall η j).indicator (fun _ ↦ C) t ≤ C * 3) := by
  classical
  have hslice (i : Fin n → ℤ) (j : ℤ) (t : ℝ) :
      (fun s ↦ (gridQ n η (i, j)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, t)) =
        if t ∈ yBall η j then (Metric.closedBall (gridX n η i) (η / 2)).indicator 1 else 0 := by
    ext s; rw [gridQ_eq_prod]; by_cases ht : t ∈ yBall η j <;>
      by_cases hs : s ∈ Metric.closedBall (gridX n η i) (η / 2) <;> simp [ht, hs]
  refine ⟨fun i j t ↦ ?_, fun j s t ↦ ?_, fun C j ↦ ?_, fun C t ↦ ?_⟩
  · rw [hslice]; split_ifs with ht
    · have hvol : (volume : Measure (Fin n → ℝ)) (Metric.closedBall (gridX n η i) (η / 2)) =
          ENNReal.ofReal (η ^ n) := by
        have h := volume_gridQ hη (i, 0)
        rw [gridQ_eq_prod, Measure.prod_prod, Real.volume_closedBall,
          mul_div_cancel₀ _ two_ne_zero, pow_succ, ENNReal.ofReal_mul (pow_nonneg hη.le n)] at h
        exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.2 hη).ne' ENNReal.ofReal_ne_top).1
          (by simpa [mul_comm] using h)
      rw [lintegral_indicator_one Metric.isClosed_closedBall.measurableSet,
        Set.indicator_of_mem ht, hvol]
    · simp only [Set.indicator_of_notMem ht]; exact lintegral_zero
  · simp_rw [show ∀ i, (gridQ n η (i, j)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, t) =
        (if t ∈ yBall η j then (Metric.closedBall (gridX n η i) (η / 2)).indicator 1
        else 0) s from fun i ↦ congrFun (hslice i j t) s]
    split_ifs with ht; · rw [Set.indicator_of_mem ht]; exact tsum_gridQ_space_le hη s
    simp [ht]
  · rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet,
      Real.volume_closedBall, mul_div_cancel₀ _ two_ne_zero]
  · simp_rw [show ∀ j, (yBall η j).indicator (fun _ ↦ C) t =
        C * (yBall η j).indicator (fun _ ↦ 1) t from fun j ↦ by
          by_cases ht : t ∈ yBall η j <;> simp [ht], ENNReal.tsum_mul_left]
    gcongr; exact tsum_gridQ_time_le hη t
private lemma gridQ_ind_prod_rpow {η : ℝ} {r : ℝ≥0∞} (hr : 1 ≤ r) (a b : ℝ≥0∞) (j : ℤ) (t : ℝ) :
    ((yBall η j).indicator (fun _ ↦ a) t) ^ (1 - r.toReal⁻¹) *
      ((yBall η j).indicator (fun _ ↦ b) t) ^ r.toReal⁻¹ =
      (yBall η j).indicator (fun _ ↦ a ^ (1 - r.toReal⁻¹) * b ^ r.toReal⁻¹) t := by
  by_cases ht : t ∈ yBall η j; · simp [ht]
  simp only [Set.indicator_of_notMem ht]
  rcases eq_or_ne r ∞ with rfl | htop; · simp
  rw [ENNReal.zero_rpow_of_pos (inv_pos.2 (ENNReal.toReal_pos
    (zero_lt_one.trans_le hr).ne' htop)), mul_zero]
private lemma gridQ_const_bound {n : ℕ} {η e a₁ a₂ b₁ b₂ : ℝ} (hη : 0 < η)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : b₁ ≤ 1) (hb₂ : b₂ ≤ 1)
    (hsum : e + ((n : ℝ) * a₁ + a₂) = 0) :
    ENNReal.ofReal (η ^ e) * (ENNReal.ofReal (η ^ n) ^ a₁ * ENNReal.ofReal η ^ a₂) *
      (((3 : ℝ≥0∞) ^ n) ^ b₁ * (3 : ℝ≥0∞) ^ b₂) ≤ (3 : ℝ≥0∞) ^ (n + 1) := by
  rw [show ENNReal.ofReal (η ^ e) * (ENNReal.ofReal (η ^ n) ^ a₁ * ENNReal.ofReal η ^ a₂) = 1
      from by
    rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hη.le n) ha₁,
      ENNReal.ofReal_rpow_of_nonneg hη.le ha₂,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hη.le n) _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hη.le _), ← Real.rpow_natCast η n,
      ← Real.rpow_mul hη.le, ← Real.rpow_add hη, ← Real.rpow_add hη,
      hsum, Real.rpow_zero, ENNReal.ofReal_one], one_mul]
  exact (mul_le_mul'
    ((ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hb₁).trans_eq
      (ENNReal.rpow_one _))
    ((ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hb₂).trans_eq
      (ENNReal.rpow_one _))).trans_eq (pow_succ _ _).symm
private lemma eMixedLpNorm_const_mul_ennreal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {f : α × β → ℝ≥0∞}
    (hf : Measurable f) (κ r₁ r₂ : ℝ≥0∞) :
    eMixedLpNorm (fun z ↦ κ * f z) r₁ r₂ μ ν = κ * eMixedLpNorm f r₁ r₂ μ ν := by
  rw [eMixedLpNorm_def, eMixedLpNorm_def, show (fun y ↦ eLpNorm (fun x ↦ κ * f (x, y)) r₁ μ) =
      fun y ↦ κ * eLpNorm (fun x ↦ f (x, y)) r₁ μ from funext fun y ↦ eLpNorm_const_mul_ennreal
        (hf.comp measurable_prodMk_right).aestronglyMeasurable,
    eLpNorm_const_mul_ennreal hf.aestronglyMeasurable.eLpNorm_prod_left]
private lemma eMixedSeq_boxAvg_le {n : ℕ} {η : ℝ} (hη : 0 < η) {r₁ r₂ : ℝ≥0∞}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) {f : Pt n → ℝ} (hf : AEStronglyMeasurable f (measR n)) :
    eMixedSeqNorm (fun idx : Idx n ↦ η ^ gExp n r₁ r₂ * ∫ u in gridQ n η idx, f u ∂measR n)
      r₁ r₂ ≤ (3 : ℝ≥0∞) ^ (n + 1) * eMixedFunNorm n f r₁ r₂ := by
  set κ : ℝ≥0∞ := ENNReal.ofReal (η ^ gExp n r₁ r₂)
  set H : Idx n → Pt n → ℝ≥0∞ := fun idx u ↦ (gridQ n η idx).indicator (fun _ ↦ 1) u
  have h1 (idx) : ‖η ^ gExp n r₁ r₂ * ∫ u in gridQ n η idx, f u ∂measR n‖ₑ ≤
      κ * ∫⁻ u, H idx u * ‖f u‖ₑ ∂measR n := by
    rw [eNorm_mul, Real.eNorm_of_nonneg (Real.rpow_nonneg hη.le _)]; gcongr
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    rw [← lintegral_indicator (measurableSet_gridQ n η idx)]
    exact lintegral_congr fun u ↦ by by_cases hu : u ∈ gridQ n η idx <;> simp [H, hu]
  rw [eMixedSeqNorm_def, eMixedFunNorm_def]
  have hmono := (eMixedLpNorm_mono_enorm_ae (g := fun idx ↦ κ * ∫⁻ u, H idx u * ‖f u‖ₑ ∂measR n)
    AEMeasurable.of_discrete.aestronglyMeasurable
    (Eventually.of_forall fun idx ↦ by simpa only [eNorm_eq_self] using h1 idx) r₁ r₂).trans_eq
    (eMixedLpNorm_const_mul_ennreal (μ := Measure.count) (ν := Measure.count)
      (measurable_of_countable _) κ r₁ r₂)
  obtain ⟨hSl, hSt, hTl, hTt⟩ := gridQ_schur_slices (n := n) hη
  set C₁ : ℝ≥0∞ := ENNReal.ofReal (η ^ n) ^ (1 - r₁.toReal⁻¹) * ((3 : ℝ≥0∞) ^ n) ^ r₁.toReal⁻¹
  have hS := eMixedSeq_integral_mul_le (ν₁ := (volume : Measure (Fin n → ℝ)))
    (ν₂ := (volume : Measure ℝ)) (H := H)
    (fun idx ↦ (measurable_const.indicator (measurableSet_gridQ n η idx)).aemeasurable)
    hf.eNorm hr₁ hr₂ (A₂ := C₁ * ENNReal.ofReal η) (B₂ := C₁ * 3)
    (A₁ := fun j t ↦ (yBall η j).indicator (fun _ ↦ ENNReal.ofReal (η ^ n)) t)
    (B₁ := fun j t ↦ (yBall η j).indicator (fun _ ↦ (3 : ℝ≥0∞) ^ n) t)
    (fun j ↦ Eventually.of_forall fun t i ↦ (hSl i j t).le)
    (fun j ↦ Eventually.of_forall fun t ↦ Eventually.of_forall fun s ↦ hSt j s t)
    (fun j ↦ by simp_rw [gridQ_ind_prod_rpow hr₁]; exact hTl C₁ j)
    (Eventually.of_forall fun t ↦ by simp_rw [gridQ_ind_prod_rpow hr₁]; exact hTt C₁ t)
  rw [eMixedLpNorm_enorm_eq hf] at hS
  refine hmono.trans ((mul_le_mul_right hS κ).trans ?_); rw [← mul_assoc]; gcongr
  obtain ⟨h1r0, _⟩ := ennreal_rpow_split 1 hr₁
  obtain ⟨h2r0, hfac⟩ := ennreal_schur_factor C₁ (ENNReal.ofReal η) 3 hr₂
  rw [hfac, show κ * (C₁ * (ENNReal.ofReal η ^ (1 - r₂.toReal⁻¹) * (3 : ℝ≥0∞) ^ r₂.toReal⁻¹)) =
    κ * (ENNReal.ofReal (η ^ n) ^ (1 - r₁.toReal⁻¹) * ENNReal.ofReal η ^ (1 - r₂.toReal⁻¹)) *
      (((3 : ℝ≥0∞) ^ n) ^ r₁.toReal⁻¹ * (3 : ℝ≥0∞) ^ r₂.toReal⁻¹) by dsimp only [C₁]; ring]
  exact gridQ_const_bound hη h1r0 h2r0 (by linarith) (by linarith)
    (by simp only [gExp, div_eq_mul_inv]; ring)
private lemma eMixedFunNorm_tsum_gridQ_le {n : ℕ} {η : ℝ} (hη : 0 < η) {r₁ r₂ : ℝ≥0∞}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (c : Idx n → ℝ) :
    eMixedFunNorm n (fun w ↦ ∑' idx : Idx n, c idx * η ^ gExp' n r₁ r₂ * qInd n η idx w) r₁ r₂ ≤
      (3 : ℝ≥0∞) ^ (n + 1) * eMixedSeqNorm c r₁ r₂ := by
  set κ : ℝ≥0∞ := ENNReal.ofReal (η ^ gExp' n r₁ r₂)
  set H : Pt n → Idx n → ℝ≥0∞ := fun z idx ↦ (gridQ n η idx).indicator (fun _ ↦ 1) z
  have hpt (w) : ‖∑' idx, c idx * η ^ gExp' n r₁ r₂ * qInd n η idx w‖ₑ ≤
      κ * ∑' idx, H w idx * ‖c idx‖ₑ := by
    obtain ⟨S, hS⟩ := gridQ_mem_finset hη w
    rw [tsum_eq_sum (s := S) fun idx hi ↦ by
        rw [qInd, Set.indicator_of_notMem (fun hm ↦ hi (hS idx hm)), mul_zero],
      tsum_eq_sum (s := S) fun idx hi ↦ by
        dsimp only [H]; rw [Set.indicator_of_notMem (fun hm ↦ hi (hS idx hm)), zero_mul],
      Finset.mul_sum]
    refine (eNorm_sum_le S _).trans (Finset.sum_le_sum fun idx _ ↦ ?_)
    by_cases hw : w ∈ gridQ n η idx
    · simp only [H, qInd, Set.indicator_of_mem hw, mul_one, one_mul, eNorm_mul,
        Real.eNorm_of_nonneg (Real.rpow_nonneg hη.le _), mul_comm]; exact le_rfl
    · simp [H, qInd, hw]
  rw [eMixedFunNorm_def, eMixedSeqNorm_def]
  have hsm : Measurable fun w ↦ ∑' idx, H w idx * ‖c idx‖ₑ := Measurable.tsum fun idx ↦
    (measurable_const.indicator (measurableSet_gridQ n η idx)).mul measurable_const
  have hmono := (eMixedLpNorm_mono_enorm_ae (g := fun w ↦ κ * ∑' idx, H w idx * ‖c idx‖ₑ)
    (measurable_tsum_gridQ (η := η) (fun idx ↦ c idx * η ^ gExp' n r₁ r₂)).aestronglyMeasurable
    (Eventually.of_forall fun w ↦ by simpa only [eNorm_eq_self] using hpt w) r₁ r₂).trans_eq
    (eMixedLpNorm_const_mul_ennreal (μ := volume) (ν := volume) hsm κ r₁ r₂)
  obtain ⟨hSl, hSt, hTl, hTt⟩ := gridQ_schur_slices (n := n) hη
  set C₁ : ℝ≥0∞ := ((3 : ℝ≥0∞) ^ n) ^ (1 - r₁.toReal⁻¹) * ENNReal.ofReal (η ^ n) ^ r₁.toReal⁻¹
  have hS := eMixedLpNorm_tsum_mul_le (μ₁ := (volume : Measure (Fin n → ℝ)))
    (μ₂ := (volume : Measure ℝ)) (H := H)
    (fun idx ↦ (measurable_const.indicator (measurableSet_gridQ n η idx)).aemeasurable)
    (fun idx ↦ ‖c idx‖ₑ) hr₁ hr₂ (A₂ := C₁ * 3) (B₂ := C₁ * ENNReal.ofReal η)
    (A₁ := fun y j ↦ (yBall η j).indicator (fun _ ↦ (3 : ℝ≥0∞) ^ n) y)
    (B₁ := fun y j ↦ (yBall η j).indicator (fun _ ↦ ENNReal.ofReal (η ^ n)) y)
    (fun j ↦ Eventually.of_forall fun y ↦ Eventually.of_forall fun x ↦ hSt j x y)
    (fun j ↦ Eventually.of_forall fun y i ↦ (hSl i j y).le)
    (Eventually.of_forall fun y ↦ by simp_rw [gridQ_ind_prod_rpow hr₁]; exact hTt C₁ y)
    (fun j ↦ by simp_rw [gridQ_ind_prod_rpow hr₁]; exact hTl C₁ j)
  rw [eMixedLpNorm_enorm_eq (AEMeasurable.of_discrete.aestronglyMeasurable (f := c))] at hS
  refine hmono.trans ((mul_le_mul_right hS κ).trans ?_); rw [← mul_assoc]; gcongr
  obtain ⟨_, hfac⟩ := ennreal_schur_factor C₁ 3 (ENNReal.ofReal η) hr₂
  rw [hfac, show κ * (C₁ * ((3 : ℝ≥0∞) ^ (1 - r₂.toReal⁻¹) * ENNReal.ofReal η ^ r₂.toReal⁻¹)) =
    κ * (ENNReal.ofReal (η ^ n) ^ r₁.toReal⁻¹ * ENNReal.ofReal η ^ r₂.toReal⁻¹) *
      (((3 : ℝ≥0∞) ^ n) ^ (1 - r₁.toReal⁻¹) * (3 : ℝ≥0∞) ^ (1 - r₂.toReal⁻¹)) by
        dsimp only [C₁]; ring]
  exact gridQ_const_bound hη (by positivity) (by positivity)
    (sub_le_self 1 (by positivity)) (sub_le_self 1 (by positivity))
    (by simp only [gExp', div_eq_mul_inv]; ring)
private lemma memMixedFun_boxAvgOp {n : ℕ} {η : ℝ} (hη : 0 < η) {r₁ r₂ : ℝ≥0∞}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) {f : Pt n → ℝ} (hf : MemMixedFun n f r₁ r₂) :
    MemMixedFun n (boxAvgOp n η f) r₁ r₂ := by
  set c : Idx n → ℝ := fun idx ↦ sc2 n * η ^ gExp n r₁ r₂ * ∫ u in gridQ n η idx, f u ∂measR n
  have hmeas : AEStronglyMeasurable (boxAvgOp n η f) (measR n) :=
    (measurable_tsum_gridQ (η := η) _).aestronglyMeasurable
  refine (memMixedFun_iff _ _ _ _).2 ⟨hmeas, ?_⟩
  rw [← eMixedFunNorm_def, show boxAvgOp n η f =
      fun w ↦ ∑' idx, c idx * η ^ gExp' n r₁ r₂ * qInd n η idx w from funext fun _ ↦
    tsum_congr fun _ ↦ by dsimp only [c]; rw [← rpow_grid_cancel (n := n) hη r₁ r₂]; ring]
  have hc_le : eMixedSeqNorm c r₁ r₂ ≤ (3 : ℝ≥0∞) ^ (n + 1) * eMixedFunNorm n f r₁ r₂ :=
    (eMixedLpNorm_mono_enorm_ae AEMeasurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun idx ↦ by
        simp only [c, mul_assoc, eNorm_mul]
        exact (mul_le_mul_left (enorm_two_zpow_neg_le_one n) _).trans (by rw [one_mul]))
      r₁ r₂).trans (eMixedSeq_boxAvg_le hη hr₁ hr₂ hf.aesm)
  exact ((eMixedFunNorm_tsum_gridQ_le hη hr₁ hr₂ c).trans
    (mul_le_mul_right hc_le _)).trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num))
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) hf.norm_lt))
private lemma eMixedFunNorm_sub_frameOp_le {n : ℕ} {K : Pt n → Pt n → ℝ}
    {p q r₁ r₂ : ℝ≥0∞} {c α β η ε : ℝ} (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hη : 0 < η) (hηε : η < ε) {f : Pt n → ℝ} (hf : f ∈ reproducingSubspace n K r₁ r₂) :
    eMixedFunNorm n (fun z ↦ f z - frameOp n K η f z) r₁ r₂ ≤
      eWnorm n (fun z w ↦ ‖K z w‖ₑ) * eWnorm n (kernelOsc n K ε) * eMixedFunNorm n f r₁ r₂ := by
  have hQmem := memMixedFun_boxAvgOp hη hr₁ hr₂ hf.1; have hdiff_m := hf.1.aesm.sub hQmem.aesm
  have hηinv : η ^ (-(n + 1 : ℝ)) * η ^ (n + 1) = 1 := by
    rw [← Real.rpow_natCast η (n + 1), ← Real.rpow_add hη,
      show -(n + 1 : ℝ) + ((n + 1 : ℕ) : ℝ) = 0 by push_cast; ring, Real.rpow_zero]
  have hpt_ae : ∀ᵐ w ∂measR n,
      ‖f w - boxAvgOp n η f w‖ₑ ≤ ∫⁻ v, kernelOsc n K ε w v * ‖f v‖ₑ ∂measR n := by
    filter_upwards [tsum_gridQ_ae (n := n) hη] with w hw
    obtain ⟨S, hS⟩ := gridQ_mem_finset hη w
    set wt : Idx n → ℝ := fun idx ↦ sc2 n * qInd n η idx w
    have hsum1 : ∑ idx ∈ S, wt idx = 1 := (tsum_eq_sum (s := S) fun idx hi ↦ by
      dsimp only [wt, qInd]
      rw [Set.indicator_of_notMem (fun hm ↦ hi (hS idx hm)), mul_zero]).symm.trans hw
    have hosc (idx) (hwQ : w ∈ gridQ n η idx) :
        ‖η ^ (-(n + 1 : ℝ)) * ∫ u in gridQ n η idx, (f w - f u) ∂measR n‖ₑ ≤
          ∫⁻ v, kernelOsc n K ε w v * ‖f v‖ₑ ∂measR n := by
      have hfu (u) (huQ : u ∈ gridQ n η idx) :
          ‖f w - f u‖ₑ ≤ ∫⁻ v, kernelOsc n K ε w v * ‖f v‖ₑ ∂measR n := by
        have hdist : ‖u - w‖ < ε := by
          rw [gridQ_def, Metric.mem_closedBall, dist_eq_norm] at hwQ huQ
          have htri := norm_sub_le (u - (gridX n η idx.1, gridY η idx.2))
            (w - (gridX n η idx.1, gridY η idx.2))
          simp only [sub_sub_sub_cancel_right] at htri; linarith
        rw [← hf.2 w, ← hf.2 u, integralOp_def, integralOp_def,
          ← integral_sub (integrable_kernel_mul_of_memMixedFun hdec hreg hr₁ hr₂ hf.1 w)
            (integrable_kernel_mul_of_memMixedFun hdec hreg hr₁ hr₂ hf.1 u)]
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun v ↦ ?_)
        rw [← sub_mul, eNorm_mul]; gcongr; rw [eNorm_sub_rev]
        exact enorm_sub_le_kernelOsc hdist (by simpa [norm_zero] using hη.trans hηε)
      rw [eNorm_mul, Real.eNorm_of_nonneg (Real.rpow_nonneg hη.le _)]
      refine (mul_le_mul_right ((eNorm_integral_le_lintegral_eNorm _).trans
        (setLIntegral_mono_ae' (measurableSet_gridQ n η idx)
          (Eventually.of_forall hfu))) _).trans ?_
      rw [setLIntegral_const, volume_gridQ hη idx, ← mul_assoc,
        mul_comm (ENNReal.ofReal (η ^ (-(n + 1 : ℝ)))), mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hη.le _), hηinv, ENNReal.ofReal_one, mul_one]
    have hnn (idx) : 0 ≤ wt idx :=
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w)
    conv_lhs => rw [show f w = ∑ idx ∈ S, wt idx * f w by rw [← Finset.sum_mul, hsum1, one_mul],
      show boxAvgOp n η f w = ∑ idx ∈ S, wt idx *
        (η ^ (-(n + 1 : ℝ)) * ∫ u in gridQ n η idx, f u ∂measR n) from by
        unfold boxAvgOp; rw [tsum_eq_sum (s := S) fun idx hi ↦ by
          rw [qInd, Set.indicator_of_notMem (fun hm ↦ hi (hS idx hm)), mul_zero]]
        exact Finset.sum_congr rfl fun idx _ ↦ by dsimp only [wt]; ring]
    rw [← Finset.sum_sub_distrib, show ∑ idx ∈ S, (wt idx * f w - wt idx *
        (η ^ (-(n + 1 : ℝ)) * ∫ u in gridQ n η idx, f u ∂measR n)) =
      ∑ idx ∈ S, wt idx * (η ^ (-(n + 1 : ℝ)) * ∫ u in gridQ n η idx, (f w - f u) ∂measR n) from
      Finset.sum_congr rfl fun idx _ ↦ by
        rw [← mul_sub]; congr 1
        rw [integral_sub (integrableOn_const (by rw [volume_gridQ hη idx]; exact
            ENNReal.ofReal_lt_top.ne)) (integrableOn_gridQ_of_memMixedFun hr₁ hr₂ hη hf.1 idx),
          setIntegral_const, smul_eq_mul, Measure.real, volume_gridQ hη idx,
          ENNReal.toReal_ofReal (pow_nonneg hη.le _), mul_sub, ← mul_assoc, hηinv, one_mul]]
    refine (eNorm_sum_le S _).trans ((Finset.sum_le_sum
      (g := fun idx ↦ ENNReal.ofReal (wt idx) * ∫⁻ v, kernelOsc n K ε w v * ‖f v‖ₑ ∂measR n)
      fun idx _ ↦ by
        rw [eNorm_mul, Real.eNorm_of_nonneg (hnn idx)]
        by_cases hwQ : w ∈ gridQ n η idx <;>
          [exact mul_le_mul_right (hosc idx hwQ) _; simp [wt, qInd, hwQ]]).trans_eq ?_)
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun idx _ ↦ hnn idx),
      hsum1, ENNReal.ofReal_one, one_mul]
  have hsub_Q : eMixedFunNorm n (fun w ↦ f w - boxAvgOp n η f w) r₁ r₂ ≤
      eWnorm n (kernelOsc n K ε) * eMixedFunNorm n f r₁ r₂ := by
    rw [eMixedFunNorm_def, eMixedFunNorm_def]
    refine (eMixedLpNorm_mono_enorm_ae (g := fun w ↦ ∫⁻ v, kernelOsc n K ε w v * ‖f v‖ₑ ∂measR n)
      hdiff_m (hpt_ae.mono fun w hw ↦ by simpa only [Pi.sub_apply, eNorm_eq_self] using hw)
      r₁ r₂).trans ?_
    have hS := eMixedLpNorm_lintegral_mul_le (μ₁ := (volume : Measure (Fin n → ℝ)))
      (μ₂ := (volume : Measure ℝ)) (hreg.2.1 ε (hη.trans hηε)) hf.1.aesm.eNorm hr₁ hr₂
    rwa [eMixedLpNorm_enorm_eq hf.1.aesm] at hS
  rw [show (fun z ↦ f z - frameOp n K η f z) =
      integralOp n K (fun w ↦ f w - boxAvgOp n η f w) from funext fun z ↦ by
    rw [frameOp, ← hf.2 z, integralOp_def, integralOp_def, integralOp_def]; simp only [mul_sub]
    exact (integral_sub (integrable_kernel_mul_of_memMixedFun hdec hreg hr₁ hr₂ hf.1 z)
      (integrable_kernel_mul_of_memMixedFun hdec hreg hr₁ hr₂ hQmem z)).symm]
  refine (eMixedFunNorm_integralOp_le hreg.1 hdiff_m hr₁ hr₂).trans ?_
  rw [mul_assoc]; exact mul_le_mul_right hsub_Q _
private lemma lintegral_enorm_const_gridQ_mul {n : ℕ} (η : ℝ) (idx : Idx n) (a : ℝ)
    (g : Pt n → ℝ) : ∫⁻ w, ‖a * qInd n η idx w * g w‖ₑ ∂measR n =
      ‖a‖ₑ * ∫⁻ w in gridQ n η idx, ‖g w‖ₑ ∂measR n := by
  rw [show (fun w ↦ ‖a * qInd n η idx w * g w‖ₑ) =
      (gridQ n η idx).indicator (fun w ↦ ‖a‖ₑ * ‖g w‖ₑ) from
      funext fun w ↦ by by_cases hw : w ∈ gridQ n η idx <;> simp [qInd, hw, eNorm_mul],
    lintegral_indicator (measurableSet_gridQ n η idx), lintegral_const_mul' _ _ eNorm_ne_top]
private lemma boxAvgOp_tsum_ne_top {n : ℕ} {η : ℝ} (hη : 0 < η) {r₁ r₂ : ℝ≥0∞}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) {f g : Pt n → ℝ} (hf : MemMixedFun n f r₁ r₂)
    (hg : MemMixedFun n g (conjExp r₁) (conjExp r₂)) :
    ∑' idx : Idx n, ∫⁻ w, ‖sc2 n * η ^ (-(n + 1 : ℝ)) * (∫ u in gridQ n η idx, f u ∂measR n) *
        qInd n η idx w * g w‖ₑ ∂measR n ≠ ∞ := by
  have hexp : -(n + 1 : ℝ) = gExp n r₁ r₂ + gExp n (conjExp r₁) (conjExp r₂) := by
    have h1 := inv_toReal_add_conjExp hr₁; have h2 := inv_toReal_add_conjExp hr₂
    rw [ENNReal.toReal_inv, ENNReal.toReal_inv] at h1 h2; simp only [gExp, div_eq_mul_inv]
    linarith [show (n : ℝ) * r₁.toReal⁻¹ + (n : ℝ) * (conjExp r₁).toReal⁻¹ = (n : ℝ) by
      rw [← mul_add, h1, mul_one]]
  have hterm (idx) : ∫⁻ w, ‖sc2 n * η ^ (-(n + 1 : ℝ)) * (∫ u in gridQ n η idx, f u ∂measR n) *
        qInd n η idx w * g w‖ₑ ∂measR n =
      ENNReal.ofReal (sc2 n) * (‖η ^ gExp n r₁ r₂ * ∫ u in gridQ n η idx, f u ∂measR n‖ₑ *
        ‖η ^ gExp n (conjExp r₁) (conjExp r₂) * ∫ u in gridQ n η idx, |g u| ∂measR n‖ₑ) := by
    rw [lintegral_enorm_const_gridQ_mul, show ∫⁻ w in gridQ n η idx, ‖g w‖ₑ ∂measR n =
        ‖∫ u in gridQ n η idx, |g u| ∂measR n‖ₑ from by
      have hgi := (integrableOn_gridQ_of_memMixedFun
        (one_le_conjExp hr₁) (one_le_conjExp hr₂) hη hg idx).abs
      rw [Real.eNorm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      exact lintegral_congr fun u ↦ Real.eNorm_eq_ofReal_abs (g u)]
    simp only [eNorm_mul, Real.eNorm_of_nonneg (by positivity : 0 ≤ sc2 n),
      Real.eNorm_of_nonneg (Real.rpow_nonneg hη.le _)]
    rw [hexp, Real.rpow_add hη, ENNReal.ofReal_mul (Real.rpow_nonneg hη.le _)]; ring
  simp_rw [hterm, ENNReal.tsum_mul_left]; refine (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_).ne
  rw [show ∑' idx : Idx n, ‖η ^ gExp n r₁ r₂ * ∫ u in gridQ n η idx, f u ∂measR n‖ₑ *
        ‖η ^ gExp n (conjExp r₁) (conjExp r₂) * ∫ u in gridQ n η idx, |g u| ∂measR n‖ₑ =
      ∫⁻ idx, ‖η ^ gExp n r₁ r₂ * ∫ u in gridQ n η idx, f u ∂measR n‖ₑ *
        ‖η ^ gExp n (conjExp r₁) (conjExp r₂) * ∫ u in gridQ n η idx, |g u| ∂measR n‖ₑ
        ∂((Measure.count : Measure (Fin n → ℤ)).prod Measure.count) by
    rw [lintegral_prod _ AEMeasurable.of_discrete]; simp_rw [lintegral_count]; exact tsum_prod']
  have hgm : MemMixedFun n (fun u ↦ |g u|) (conjExp r₁) (conjExp r₂) :=
    (memMixedFun_iff _ _ _ _).2 ⟨hg.aesm.norm, (eMixedLpNorm_mono_enorm_ae hg.aesm.norm
      (Eventually.of_forall fun _ ↦ by simp) _ _).trans_lt hg.norm_lt⟩
  have hlt {s₁ s₂ : ℝ≥0∞} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) {h : Pt n → ℝ}
      (hh : MemMixedFun n h s₁ s₂) :
      eMixedLpNorm (fun idx : Idx n ↦ ‖η ^ gExp n s₁ s₂ * ∫ u in gridQ n η idx, h u ∂measR n‖ₑ)
        s₁ s₂ Measure.count Measure.count < ∞ := by
    rw [eMixedLpNorm_enorm_eq AEMeasurable.of_discrete.aestronglyMeasurable, ← eMixedSeqNorm_def]
    exact (eMixedSeq_boxAvg_le hη hs₁ hs₂ hh.aesm).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) hh.norm_lt)
  exact (lintegral_mul_le_eMixedLpNorm_mul hr₁ hr₂
    (AEMeasurable.of_discrete (μ := (Measure.count : Measure (Fin n → ℤ)).prod Measure.count))
    AEMeasurable.of_discrete).trans_lt (ENNReal.mul_lt_top
      (hlt hr₁ hr₂ hf) (hlt (one_le_conjExp hr₁) (one_le_conjExp hr₂) hgm))
private lemma integral_boxAvgOp_mul_eq_tsum {n : ℕ} {η : ℝ} (hη : 0 < η) {r₁ r₂ : ℝ≥0∞}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) {f g : Pt n → ℝ} (hf : MemMixedFun n f r₁ r₂)
    (hg : MemMixedFun n g (conjExp r₁) (conjExp r₂)) :
    ∫ w, boxAvgOp n η f w * g w ∂measR n = ∑' idx : Idx n, sc2 n * η ^ (-(n + 1 : ℝ)) *
        (∫ u in gridQ n η idx, f u ∂measR n) * (∫ w in gridQ n η idx, g w ∂measR n) := by
  set φ : Idx n → Pt n → ℝ := fun idx w ↦ sc2 n * η ^ (-(n + 1 : ℝ)) *
    (∫ u in gridQ n η idx, f u ∂measR n) * qInd n η idx w * g w
  rw [show (fun w ↦ boxAvgOp n η f w * g w) = fun w ↦ ∑' idx, φ idx w from
      funext fun _ ↦ by unfold boxAvgOp; rw [tsum_mul_right],
    integral_tsum (f := φ) (fun idx ↦ (aestronglyMeasurable_const.mul
      (aestronglyMeasurable_const.indicator (measurableSet_gridQ n η idx))).mul hg.aesm)
      (boxAvgOp_tsum_ne_top hη hr₁ hr₂ hf hg)]
  exact tsum_congr fun idx ↦ by
    rw [show φ idx = fun w ↦ (sc2 n * η ^ (-(n + 1 : ℝ)) * (∫ u in gridQ n η idx, f u ∂measR n)) *
        (gridQ n η idx).indicator g w from funext fun w ↦ by
          dsimp only [φ, qInd]; by_cases hw : w ∈ gridQ n η idx <;> simp [hw],
      integral_const_mul, integral_indicator (measurableSet_gridQ n η idx)]
private lemma integral_boxAvgOp_eq {n : ℕ} {η : ℝ} (hη : 0 < η) {r₁ r₂ : ℝ≥0∞}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) {f g : Pt n → ℝ} (hf : MemMixedFun n f r₁ r₂)
    (hg : MemMixedFun n g (conjExp r₁) (conjExp r₂)) :
    ∫ w, boxAvgOp n η f w * g w ∂measR n = ∫ w, f w * boxAvgOp n η g w ∂measR n := by
  rw [integral_boxAvgOp_mul_eq_tsum hη hr₁ hr₂ hf hg,
    show (fun w ↦ f w * boxAvgOp n η g w) = fun w ↦ boxAvgOp n η g w * f w from
      funext fun _ ↦ mul_comm _ _,
    integral_boxAvgOp_mul_eq_tsum hη (one_le_conjExp hr₁) (one_le_conjExp hr₂) hg
      (by rwa [conjExp_conjExp hr₁, conjExp_conjExp hr₂])]
  exact tsum_congr fun _ ↦ by ring
private lemma integral_mul_boxDual {n : ℕ} (p q : ℝ≥0∞) (η : ℝ) (idx : Idx n) (g : Pt n → ℝ) :
    ∫ w, g w * boxDual n p q η idx w ∂measR n =
      (sc2 n * η ^ gExp n p q) * ∫ u in gridQ n η idx, g u ∂measR n := by
  rw [show (fun w ↦ g w * boxDual n p q η idx w) = fun w ↦
      (sc2 n * η ^ gExp n p q) * (gridQ n η idx).indicator g w from funext fun w ↦ by
      unfold boxDual qInd; by_cases hw : w ∈ gridQ n η idx <;> [simp [hw]; simp [hw]]; ring,
    integral_const_mul, integral_indicator (measurableSet_gridQ n η idx)]
private lemma hasSum_frameOp {n : ℕ} {K : Pt n → Pt n → ℝ} {p q r₁ r₂ : ℝ≥0∞} {c α β η : ℝ}
    (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hη : 0 < η)
    {g : Pt n → ℝ} (hg : MemMixedFun n g r₁ r₂) (z : Pt n) :
    HasSum (fun idx : Idx n ↦ (∫ w, g w * boxDual n p q η idx w ∂measR n) *
        frameAtom n K p q η (gridX n η idx.1, gridY η idx.2) z) (frameOp n K η g z) := by
  have hKz := memMixedFun_kernel_sec hdec hreg (one_le_conjExp hr₁) (one_le_conjExp hr₂) z
  have hterm (idx) : (∫ w, g w * boxDual n p q η idx w ∂measR n) *
        frameAtom n K p q η (gridX n η idx.1, gridY η idx.2) z =
      sc2 n * η ^ (-(n + 1 : ℝ)) * (∫ u in gridQ n η idx, g u ∂measR n) *
        (∫ w in gridQ n η idx, K z w ∂measR n) := by
    rw [integral_mul_boxDual, frameAtom_def, ← gridQ_def,
      setIntegral_congr_fun (measurableSet_gridQ n η idx) fun w _ ↦ hsym w z,
      ← rpow_grid_cancel (n := n) hη p q]; ring
  rw [show frameOp n K η g z = ∑' idx, (∫ w, g w * boxDual n p q η idx w ∂measR n) *
      frameAtom n K p q η (gridX n η idx.1, gridY η idx.2) z from by
    simp_rw [hterm]; rw [frameOp, integralOp_def, show (fun w ↦ K z w * boxAvgOp n η g w) =
      fun w ↦ boxAvgOp n η g w * K z w from funext fun _ ↦ mul_comm _ _]
    exact integral_boxAvgOp_mul_eq_tsum hη hr₁ hr₂ hg hKz]
  refine (summable_of_tsum_enorm_ne_top (ne_top_of_le_ne_top
    (boxAvgOp_tsum_ne_top hη hr₁ hr₂ hg hKz) (tsum_le_tsum fun idx ↦ ?_))).hasSum
  rw [hterm, lintegral_enorm_const_gridQ_mul, eNorm_mul]
  exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
private noncomputable def remOp (n : ℕ) (K : Pt n → Pt n → ℝ) (η : ℝ) (f : Pt n → ℝ)
    (z : Pt n) : ℝ := f z - frameOp n K η f z
private noncomputable def neumannOp (n : ℕ) (K : Pt n → Pt n → ℝ) (η : ℝ) (f : Pt n → ℝ)
    (z : Pt n) : ℝ := ∑' k : ℕ, (remOp n K η)^[k] f z
private lemma neumannOp_props {n : ℕ} {K : Pt n → Pt n → ℝ} {p q r₁ r₂ : ℝ≥0∞} {c α β η ε : ℝ}
    (hdec : HasKernelDecay n K p q c α β) (hreg : IsRegularKernel n K) (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (hIdem : IsIdempotentKernel n K r₁ r₂) (hη : 0 < η) (hηε : η < ε)
    (hcontr : eWnorm n (fun z w ↦ ‖K z w‖ₑ) * eWnorm n (kernelOsc n K ε) ≤ 2⁻¹)
    {f : Pt n → ℝ} (hf : f ∈ reproducingSubspace n K r₁ r₂) :
    (∀ k, (remOp n K η)^[k] f ∈ reproducingSubspace n K r₁ r₂ ∧
        eMixedFunNorm n ((remOp n K η)^[k] f) r₁ r₂ ≤
          (2⁻¹ : ℝ≥0∞) ^ k * eMixedFunNorm n f r₁ r₂) ∧
      neumannOp n K η f ∈ reproducingSubspace n K r₁ r₂ ∧
      eMixedFunNorm n (neumannOp n K η f) r₁ r₂ ≤ 2 * eMixedFunNorm n f r₁ r₂ ∧
      (∀ z, frameOp n K η (neumannOp n K η f) z = f z) ∧
      (∀ g, MemMixedFun n g (conjExp r₁) (conjExp r₂) →
        ∫ z, neumannOp n K η f z * g z ∂measR n =
          ∑' k : ℕ, ∫ z, (remOp n K η)^[k] f z * g z ∂measR n) := by
  have hrem {u} (hu : u ∈ reproducingSubspace n K r₁ r₂) :
      remOp n K η u ∈ reproducingSubspace n K r₁ r₂ ∧
        eMixedFunNorm n (remOp n K η u) r₁ r₂ ≤ 2⁻¹ * eMixedFunNorm n u r₁ r₂ := by
    have hU := hIdem (boxAvgOp n η u) (memMixedFun_boxAvgOp hη hr₁ hr₂ hu.1)
    refine ⟨⟨hu.1.sub' hr₁ hr₂ hU.1, fun z ↦ ?_⟩,
      (eMixedFunNorm_sub_frameOp_le hdec hreg hr₁ hr₂ hη hηε hu).trans (mul_le_mul_left hcontr _)⟩
    change integralOp n K (fun w ↦ u w - integralOp n K (boxAvgOp n η u) w) z =
      u z - integralOp n K (boxAvgOp n η u) z
    rw [integralOp_def, show (fun w ↦ K z w * (u w - integralOp n K (boxAvgOp n η u) w)) =
        fun w ↦ K z w * u w - K z w * integralOp n K (boxAvgOp n η u) w from
        funext fun _ ↦ mul_sub _ _ _,
      integral_sub (integrable_kernel_mul_of_memMixedFun hdec hreg hr₁ hr₂ hu.1 z)
        (integrable_kernel_mul_of_memMixedFun hdec hreg hr₁ hr₂ hU.1 z),
      ← integralOp_def, ← integralOp_def, hu.2 z, hU.2 z]
  have hiter (k : ℕ) : (remOp n K η)^[k] f ∈ reproducingSubspace n K r₁ r₂ ∧
      eMixedFunNorm n ((remOp n K η)^[k] f) r₁ r₂ ≤
        (2⁻¹ : ℝ≥0∞) ^ k * eMixedFunNorm n f r₁ r₂ := by
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      rw [Function.iterate_succ_apply']; obtain ⟨hmk, hbk⟩ := hrem ih.1
      exact ⟨hmk, hbk.trans ((mul_le_mul_right ih.2 _).trans_eq (by rw [← mul_assoc, pow_succ']))⟩
  obtain ⟨M₀, hM₀, hpt_bd⟩ := abs_integralOp_le_of_memMixedFun hdec hreg hr₁ hr₂
  have hsumm (z) : Summable fun k : ℕ ↦ (remOp n K η)^[k] f z := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ M₀ * mixedFunNorm n f r₁ r₂ * (1 / 2) ^ k)
      ((summable_geometric_two).mul_left _) fun k ↦ ?_
    rw [Real.norm_eq_abs, ← (hiter k).1.2 z]
    refine (hpt_bd _ (hiter k).1.1 z).trans (by
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hM₀
      simp only [mixedFunNorm_def, mixedLpNorm_def, ← eMixedFunNorm_def]
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
        hf.1.norm_lt.ne) (hiter k).2).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow]; simp [mul_comm])
  have hNmeas : AEStronglyMeasurable (neumannOp n K η f) (measR n) :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun N ↦ Finset.aestronglyMeasurable_sum (Finset.range N) fun k _ ↦ (hiter k).1.1.aesm)
      (Eventually.of_forall fun z ↦ by
        unfold neumannOp; simpa only [Finset.sum_apply] using (hsumm z).hasSum.tendsto_sum_nat)
  have hNnorm : eMixedFunNorm n (neumannOp n K η f) r₁ r₂ ≤ 2 * eMixedFunNorm n f r₁ r₂ := by
    rw [eMixedFunNorm_def]
    refine ((eMixedLpNorm_mono_enorm_ae (g := fun z ↦ ∑' k, ‖(remOp n K η)^[k] f z‖ₑ) hNmeas
      (Eventually.of_forall fun z ↦ by rw [eNorm_eq_self]; exact eNorm_tsum_le_tsum_eNorm)
      r₁ r₂).trans (eMixedLpNorm_tsum_nat_le (fun k ↦ (hiter k).1.1.aesm) hr₁ hr₂)).trans
      ((tsum_le_tsum fun k ↦ (hiter k).2).trans_eq
        (by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]))
  have hNmem : MemMixedFun n (neumannOp n K η f) r₁ r₂ := (memMixedFun_iff _ _ _ _).2 ⟨hNmeas, by
    rw [← eMixedFunNorm_def]
    exact hNnorm.trans_lt (ENNReal.mul_lt_top (by norm_num) hf.1.norm_lt)⟩
  have hint_tsum (g) (hg : MemMixedFun n g (conjExp r₁) (conjExp r₂)) :
      ∫ z, neumannOp n K η f z * g z ∂measR n =
        ∑' k : ℕ, ∫ z, (remOp n K η)^[k] f z * g z ∂measR n := by
    rw [show (fun z ↦ neumannOp n K η f z * g z) = fun z ↦ ∑' k, (remOp n K η)^[k] f z * g z from
      funext fun _ ↦ by unfold neumannOp; exact tsum_mul_right.symm]
    refine integral_tsum (fun k ↦ (hiter k).1.1.aesm.mul hg.aesm)
      ((tsum_le_tsum (f := fun k : ℕ ↦ ∫⁻ z, ‖(remOp n K η)^[k] f z * g z‖ₑ ∂measR n)
        (g := fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ k *
          (eMixedFunNorm n f r₁ r₂ * eMixedFunNorm n g (conjExp r₁) (conjExp r₂)))
        fun k ↦ ?_).trans_lt ?_).ne
    · simp_rw [eNorm_mul]
      refine (lintegral_mul_le_eMixedLpNorm_mul hr₁ hr₂ (hiter k).1.1.aesm.eNorm
        hg.aesm.eNorm).trans ?_
      rw [eMixedLpNorm_enorm_eq (hiter k).1.1.aesm, eMixedLpNorm_enorm_eq hg.aesm,
        ← eMixedFunNorm_def, ← eMixedFunNorm_def, ← mul_assoc]
      exact mul_le_mul_left (hiter k).2 _
    · rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
      exact ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top hf.1.norm_lt hg.norm_lt)
  have hKz (z) := memMixedFun_kernel_sec hdec hreg (one_le_conjExp hr₁) (one_le_conjExp hr₂) z
  refine ⟨hiter, ⟨hNmem, fun z ↦ ?_⟩, hNnorm, fun z ↦ ?_, hint_tsum⟩
  · rw [integralOp_def, show (fun w ↦ K z w * neumannOp n K η f w) =
        fun w ↦ neumannOp n K η f w * K z w from funext fun _ ↦ mul_comm _ _, hint_tsum _ (hKz z)]
    exact tsum_congr fun k ↦ by
      rw [show (fun w ↦ (remOp n K η)^[k] f w * K z w) = fun w ↦ K z w * (remOp n K η)^[k] f w
        from funext fun _ ↦ mul_comm _ _, ← integralOp_def, (hiter k).1.2 z]
  · rw [frameOp, integralOp_def, show (fun w ↦ K z w * boxAvgOp n η (neumannOp n K η f) w) =
        fun w ↦ boxAvgOp n η (neumannOp n K η f) w * K z w from funext fun _ ↦ mul_comm _ _,
      integral_boxAvgOp_eq hη hr₁ hr₂ hNmem (hKz z),
      hint_tsum _ (memMixedFun_boxAvgOp hη (one_le_conjExp hr₁) (one_le_conjExp hr₂) (hKz z))]
    simp_rw [show ∀ k : ℕ, ∫ w, (remOp n K η)^[k] f w * boxAvgOp n η (K z) w ∂measR n =
        (remOp n K η)^[k] f z - (remOp n K η)^[k + 1] f z from fun k ↦ by
      rw [← integral_boxAvgOp_eq hη hr₁ hr₂ (hiter k).1.1 (hKz z),
        show (fun w ↦ boxAvgOp n η ((remOp n K η)^[k] f) w * K z w) =
          fun w ↦ K z w * boxAvgOp n η ((remOp n K η)^[k] f) w from funext fun _ ↦ mul_comm _ _,
        ← integralOp_def, ← frameOp, Function.iterate_succ_apply', remOp]; ring]
    rw [(hsumm z).tsum_sub ((summable_nat_add_iff 1).2 (hsumm z)),
      (hsumm z).tsum_eq_zero_add]; simp
private lemma tendsto_eMixedSeqNorm_tail_cube {n : ℕ} {η : ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {c : Idx n → ℝ} (hc : eMixedSeqNorm c p q < ∞) :
    Tendsto (fun N : ℝ ↦ eMixedSeqNorm
        ({idx : Idx n | (gridX n η idx.1, gridY η idx.2) ∈ cube n N N}ᶜ.indicator c)
        p q) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'; have hpR := ENNReal.toReal_pos hp0 hptop
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'; have hqR := ENNReal.toReal_pos hq0 hqtop
  let cSet (N : ℝ) : Set (Idx n) := {idx | (gridX n η idx.1, gridY η idx.2) ∈ cube n N N}ᶜ
  let tail (N : ℝ) : Idx n → ℝ := (cSet N).indicator c
  have htail_le {M N : ℝ} (hMN : M ≤ N) (idx : Idx n) : ‖tail N idx‖ₑ ≤ ‖tail M idx‖ₑ := by
    by_cases hN : idx ∈ cSet N
    · have hM : idx ∈ cSet M := fun hm ↦ hN (by
        rw [Set.mem_ofPred_eq, mem_cube_iff, mem_boxSpace_iff, mem_boxTime_iff] at hm ⊢
        exact ⟨fun k ↦ ⟨by linarith [(hm.1 k).1], by linarith [(hm.1 k).2]⟩,
          ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩⟩)
      simp only [tail, Set.indicator_of_mem hN, Set.indicator_of_mem hM, le_rfl]
    · simp only [tail, Set.indicator_of_notMem hN, eNorm_zero, zero_le]
  have hanti : Antitone fun N : ℝ ↦ eMixedSeqNorm (tail N) p q := fun M N hMN ↦ by
    dsimp only; rw [eMixedSeqNorm_def, eMixedSeqNorm_def]
    exact eMixedLpNorm_mono_enorm_ae AEMeasurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall (htail_le hMN)) p q
  have hnat : Tendsto (fun m : ℕ ↦ eMixedSeqNorm (tail (m : ℝ)) p q) atTop (𝓝 0) := by
    let row (m : ℕ) (j : ℤ) : ℝ≥0∞ :=
      ∫⁻ i : Fin n → ℤ, ‖tail (m : ℝ) (i, j)‖ₑ ^ p.toReal ∂Measure.count
    have hEq (m : ℕ) : eMixedSeqNorm (tail (m : ℝ)) p q =
        (∫⁻ j : ℤ, row m j ^ (q.toReal / p.toReal) ∂Measure.count) ^ (1 / q.toReal) := by
      rw [eMixedSeqNorm_eq_tsum _ hp0 hptop hq0 hqtop, lintegral_count]
      congr 1; exact tsum_congr fun _ ↦ by dsimp only [row]; rw [lintegral_count]
    simp_rw [hEq]
    have h0fin : ∫⁻ j : ℤ, row 0 j ^ (q.toReal / p.toReal) ∂Measure.count ≠ ∞ := fun htop ↦ by
      have hle : (∫⁻ j : ℤ, row 0 j ^ (q.toReal / p.toReal) ∂Measure.count) ^ (1 / q.toReal) <
          ∞ := by
        rw [← hEq 0, eMixedSeqNorm_def]
        exact (eMixedLpNorm_mono_enorm_ae AEMeasurable.of_discrete.aestronglyMeasurable
          (Eventually.of_forall fun idx ↦ by
            by_cases h : idx ∈ cSet (0 : ℝ) <;> simp [tail, h]) p q).trans_lt hc
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hle; exact lt_irrefl _ hle
    have hrow (j : ℤ) : Tendsto (fun m : ℕ ↦ row m j) atTop (𝓝 0) := by
      have hfin_j : row 0 j ≠ ∞ := fun htop ↦ h0fin <| eq_top_iff.2 <| by
        rw [lintegral_count]; refine le_trans (by rw [htop, ENNReal.top_rpow_of_pos
          (div_pos hqR hpR)]) (le_tsum (f := fun j : ℤ ↦ row 0 j ^ (q.toReal / p.toReal)) j)
      rw [← (lintegral_zero : ∫⁻ _ : Fin n → ℤ, (0 : ℝ≥0∞) ∂Measure.count = 0)]
      refine lintegral_tendsto_of_tendsto_of_antitone (fun _ ↦ AEMeasurable.of_discrete)
        (Eventually.of_forall fun i a b hab ↦ ENNReal.rpow_le_rpow
          (htail_le (Nat.cast_le.2 hab) (i, j)) hpR.le) hfin_j (Eventually.of_forall fun i ↦ ?_)
      obtain ⟨M, hM⟩ := exists_nat_gt (2 * max ‖gridX n η i‖ |gridY η j|)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨M, fun m hm ↦ ?_⟩)
      have hmem' : (i, j) ∉ cSet (m : ℝ) :=
        Set.notMem_compl_iff.2 (mem_cube_of_two_mul_max_le (hM.le.trans (Nat.cast_le.2 hm)))
      simp only [tail, Set.indicator_of_notMem hmem', eNorm_zero, ENNReal.zero_rpow_of_pos hpR]
    have houter : Tendsto (fun m : ℕ ↦
        ∫⁻ j : ℤ, row m j ^ (q.toReal / p.toReal) ∂Measure.count) atTop (𝓝 0) := by
      rw [← (lintegral_zero : ∫⁻ _ : ℤ, (0 : ℝ≥0∞) ∂Measure.count = 0)]
      refine lintegral_tendsto_of_tendsto_of_antitone (fun _ ↦ AEMeasurable.of_discrete)
        (Eventually.of_forall fun j a b hab ↦ ENNReal.rpow_le_rpow (lintegral_mono fun i ↦
          ENNReal.rpow_le_rpow (htail_le (Nat.cast_le.2 hab) (i, j)) hpR.le) (by positivity))
        h0fin (Eventually.of_forall fun j ↦ ?_)
      have ht := ((ENNReal.continuous_rpow_const (y := q.toReal / p.toReal)).tendsto 0).comp
        (hrow j)
      rwa [ENNReal.zero_rpow_of_pos (div_pos hqR hpR)] at ht
    have ht := ((ENNReal.continuous_rpow_const (y := 1 / q.toReal)).tendsto 0).comp houter
    rwa [ENNReal.zero_rpow_of_pos (one_div_pos.2 hqR)] at ht
  refine tendsto_order.2 ⟨fun _ ha ↦ absurd ha not_lt_bot, fun b hb ↦ ?_⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hnat.eventually (gt_mem_nhds hb))
  exact eventually_atTop.2 ⟨(M : ℝ), fun N hN ↦ (hanti hN).trans_lt (hM M le_rfl)⟩

/-- Existence of a dual `(p, q)`-frame decomposition for `reproducingSubspace n K p q`: a
relatively separated grid `(x, y)` with gap `η < 2 / n`, finite density, and dual frame
`ψ ⊆ L^{p', q'}` giving pointwise and `mixedCubeNorm` expansions and two-sided `(p, q)`-frame
bounds for both `⟨f, ψ_γ⟩` and `⟨f, φ_γ⟩`. -/
theorem exists_frameDecomposition {n : ℕ} (hn : 0 < n)
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {c α β : ℝ} (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K p q) :
    ∃ (η : ℝ) (x : (Fin n → ℤ) → (Fin n → ℝ)) (y : ℤ → ℝ)
      (ψ : ((Fin n → ℤ) × ℤ) → (Fin n → ℝ) × ℝ → ℝ) (A B A' B' : ℝ)
      (S : ℝ → Finset ((Fin n → ℤ) × ℤ)),
      0 < η ∧ η < 2 / (n : ℝ) ∧ IsRelSeparated n x y η ∧ HasGap n x y η ∧ 1 ≤ gridDensity n x y ∧
      (∀ N idx, idx ∈ S N ↔ (x idx.1, y idx.2) ∈ cube n N N) ∧
      (∀ idx : (Fin n → ℤ) × ℤ, MemMixedFun n (frameAtom n K p q η (x idx.1, y idx.2)) p q) ∧
      (∀ idx, MemMixedFun n (ψ idx) (conjExp p) (conjExp q)) ∧
      0 < A ∧ 0 < B ∧ 0 < A' ∧ 0 < B' ∧ ∀ f ∈ reproducingSubspace n K p q,
        (∀ z, HasSum (fun idx ↦
          (∫ w, f w * ψ idx w ∂((volume : Measure (Fin n → ℝ)).prod volume)) *
            frameAtom n K p q η (x idx.1, y idx.2) z) (f z)) ∧
        (∀ R S₀ : ℝ, Tendsto (fun N : ℝ ↦ mixedCubeNorm n R S₀ (fun z ↦
            f z - ∑ idx ∈ S N,
              (∫ w, f w * ψ idx w ∂((volume : Measure (Fin n → ℝ)).prod volume)) *
                frameAtom n K p q η (x idx.1, y idx.2) z) p q) atTop (𝓝 0)) ∧
        (A * mixedFunNorm n f p q ≤
            mixedSeqNorm (fun idx ↦
              ∫ w, f w * ψ idx w ∂((volume : Measure (Fin n → ℝ)).prod volume)) p q ∧
          mixedSeqNorm (fun idx ↦
              ∫ w, f w * ψ idx w ∂((volume : Measure (Fin n → ℝ)).prod volume)) p q ≤
            B * mixedFunNorm n f p q) ∧
        (A' * mixedFunNorm n f p q ≤
            mixedSeqNorm (fun idx ↦ ∫ w, f w * frameAtom n K p q η (x idx.1, y idx.2) w
              ∂((volume : Measure (Fin n → ℝ)).prod volume)) p q ∧
          mixedSeqNorm (fun idx ↦ ∫ w, f w * frameAtom n K p q η (x idx.1, y idx.2) w
              ∂((volume : Measure (Fin n → ℝ)).prod volume)) p q ≤
            B' * mixedFunNorm n f p q) := by
  classical
  set CK : ℝ≥0∞ := eWnorm n fun z w ↦ ‖K z w‖ₑ
  have hCK : CK < ∞ := eWnorm_lt_top_of_hasKernelDecay hdec
  set δ : ℝ≥0∞ := min (2⁻¹ : ℝ≥0∞) ((2 * (CK + 1))⁻¹)
  have hδ : 0 < δ := lt_min (by norm_num) (ENNReal.inv_pos.2
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨hCK.ne, by norm_num⟩)))
  have hev := hreg.2.2.eventually (gt_mem_nhds hδ)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev; obtain ⟨r, hr, hr_bd⟩ := hev
  set ε : ℝ := min (r / 2) (2 / (n : ℝ))
  have hε : 0 < ε := lt_min (half_pos hr) (div_pos two_pos (Nat.cast_pos.2 hn))
  set η : ℝ := ε / 2; have hη : 0 < η := half_pos hε; have hηε : η < ε := half_lt_self hε
  have hosc_lt : eWnorm n (kernelOsc n K ε) < δ := hr_bd (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)) hε
  have hcontr : CK * eWnorm n (kernelOsc n K ε) ≤ 2⁻¹ :=
    (mul_le_mul' le_self_add (hosc_lt.le.trans (min_le_right _ _))).trans_eq (by
      rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        show (CK + 1) * (2⁻¹ * (CK + 1)⁻¹) = 2⁻¹ * ((CK + 1) * (CK + 1)⁻¹) by ring,
        ENNReal.mul_inv_cancel (by positivity) (ENNReal.add_ne_top.2 ⟨hCK.ne, by norm_num⟩),
        mul_one])
  have hIdem' := isIdempotentKernel_conjExp hp hq hsym hdec hreg hIdem
  set ψ : Idx n → Pt n → ℝ := fun idx ↦ neumannOp n K η (integralOp n K (boxDual n p q η idx))
  have hψ_sub (idx) : ψ idx ∈ reproducingSubspace n K (conjExp p) (conjExp q) :=
    (neumannOp_props hdec hreg (one_le_conjExp hp) (one_le_conjExp hq) hIdem' hη hηε hcontr
      (hIdem' _ (memMixedFun_boxDual p q hη idx (conjExp p) (conjExp q)))).2.1
  set κ₀ : ℝ := (2 : ℝ) ^ (n + 1 : ℤ) * η ^ ((n + 1 : ℝ) - 2 / q.toReal - 2 * (n : ℝ) / p.toReal)
  have hκ₀ : 0 < κ₀ := mul_pos (zpow_pos two_pos _) (Real.rpow_pos_of_pos hη _)
  set S : ℝ → Finset (Idx n) := fun N ↦ (finite_cube_grid hη N).toFinset
  have hwK : 0 ≤ wNorm n K := wNorm_nonneg n K; set B : ℝ := 2 * (3 : ℝ) ^ (n + 1)
  set A : ℝ := ((wNorm n K + 1) * (3 : ℝ) ^ (n + 1))⁻¹; set B' : ℝ := κ₀ * (3 : ℝ) ^ (n + 1)
  set A' : ℝ := κ₀ * (2 * (wNorm n K + 1) * (3 : ℝ) ^ (n + 1))⁻¹
  have hSmem (N idx) : idx ∈ S N ↔ (gridX n η idx.1, gridY η idx.2) ∈ cube n N N := by simp [S]
  have hatom_smul (idx) : frameAtom n K p q η (gridX n η idx.1, gridY η idx.2) =
      κ₀ • integralOp n K (boxDual n p q η idx) :=
    funext fun z ↦ frameAtom_eq_smul_integralOp_boxDual hsym p q hη idx z
  refine ⟨η, gridX n η, gridY η, ψ, A, B, A', B', S, hη, hηε.trans_le (min_le_right _ _),
    isRelSeparated_grid hη, hasGap_grid hn hη, (gridDensity_grid_bounds hη).1, hSmem, fun idx ↦ by
      rw [hatom_smul idx]; exact (hIdem _ (memMixedFun_boxDual p q hη idx p q)).1.smul' κ₀,
    fun idx ↦ (hψ_sub idx).1, by positivity, by positivity, by positivity, by positivity, ?_⟩
  let atom (idx : Idx n) : Pt n → ℝ := frameAtom n K p q η (gridX n η idx.1, gridY η idx.2)
  let cSet (N : ℝ) : Set (Idx n) := {idx | (gridX n η idx.1, gridY η idx.2) ∈ cube n N N}ᶜ
  have hrem_sym {u v} (hu : u ∈ reproducingSubspace n K p q)
      (hv : v ∈ reproducingSubspace n K (conjExp p) (conjExp q)) :
      ∫ w, remOp n K η u w * v w ∂measR n = ∫ w, u w * remOp n K η v w ∂measR n := by
    have hQu := memMixedFun_boxAvgOp hη hp hq hu.1
    have hQv := memMixedFun_boxAvgOp hη (one_le_conjExp hp) (one_le_conjExp hq) hv.1
    have hframe_sym : ∫ w, integralOp n K (boxAvgOp n η u) w * v w ∂measR n =
        ∫ w, u w * integralOp n K (boxAvgOp n η v) w ∂measR n :=
      (integral_integralOp_eq hsym hdec hreg hp hq hQu hv.1).trans <|
        (integral_congr_ae (Eventually.of_forall fun w ↦ by rw [hv.2 w])).trans <|
        (integral_boxAvgOp_eq hη hp hq hu.1 hv.1).trans <|
        (integral_congr_ae (Eventually.of_forall fun w ↦ by rw [hu.2 w])).trans
        (integral_integralOp_eq hsym hdec hreg hp hq hu.1 hQv)
    simp only [remOp, frameOp, sub_mul, mul_sub]
    rw [integral_sub (integrable_mul_conjExp hp hq hu.1 hv.1)
        (integrable_mul_conjExp hp hq (hIdem _ hQu).1 hv.1),
      integral_sub (integrable_mul_conjExp hp hq hu.1 hv.1)
        (integrable_mul_conjExp hp hq hu.1 (hIdem' _ hQv).1), hframe_sym]
  have hrem_iter_sym (k : ℕ) : ∀ {u v}, u ∈ reproducingSubspace n K p q →
      v ∈ reproducingSubspace n K (conjExp p) (conjExp q) →
      ∫ w, (remOp n K η)^[k] u w * v w ∂measR n = ∫ w, u w * (remOp n K η)^[k] v w ∂measR n := by
    induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ih =>
      intro u v hu hv; have hu1 : remOp n K η u ∈ reproducingSubspace n K p q := by
        simpa using ((neumannOp_props hdec hreg hp hq hIdem hη hηε hcontr hu).1 1).1
      rw [Function.iterate_succ_apply, ih hu1 hv, hrem_sym hu ((neumannOp_props hdec hreg
        (one_le_conjExp hp) (one_le_conjExp hq) hIdem' hη hηε hcontr hv).1 k).1]
      simp only [Function.iterate_succ_apply']
  have hbox_seq {g : Pt n → ℝ} (hg : MemMixedFun n g p q) :
      eMixedSeqNorm (fun idx ↦ ∫ w, g w * boxDual n p q η idx w ∂measR n) p q ≤
        (3 : ℝ≥0∞) ^ (n + 1) * eMixedFunNorm n g p q := by
    refine le_trans ?_ (eMixedSeq_boxAvg_le hη hp hq hg.aesm)
    rw [eMixedSeqNorm_def, eMixedSeqNorm_def]
    refine eMixedLpNorm_mono_enorm_ae AEMeasurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun idx ↦ by
        rw [integral_mul_boxDual, mul_assoc, eNorm_mul]
        exact (mul_le_mul_left (enorm_two_zpow_neg_le_one n) _).trans (by rw [one_mul])) p q
  have hframe_ebound {g : Pt n → ℝ} : eMixedFunNorm n (frameOp n K η g) p q ≤
      CK * (3 : ℝ≥0∞) ^ (n + 1) *
        eMixedSeqNorm (fun idx ↦ ∫ w, g w * boxDual n p q η idx w ∂measR n) p q := by
    change eMixedFunNorm n (integralOp n K (boxAvgOp n η g)) p q ≤ _
    rw [show boxAvgOp n η g = fun w ↦ ∑' idx, (∫ u, g u * boxDual n p q η idx u ∂measR n) *
        η ^ gExp' n p q * qInd n η idx w from funext fun _ ↦ tsum_congr fun _ ↦ by
          rw [integral_mul_boxDual, ← rpow_grid_cancel (n := n) hη p q]; ring]
    refine (eMixedFunNorm_integralOp_le hreg.1
      (measurable_tsum_gridQ (η := η) _).aestronglyMeasurable hp hq).trans ?_
    rw [mul_assoc]; exact mul_le_mul_right (eMixedFunNorm_tsum_gridQ_le hη hp hq _) CK
  have h3_ne : ((3 : ℝ≥0∞) ^ (n + 1)) ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
  have hCK3_ne : (CK + 1) * (3 : ℝ≥0∞) ^ (n + 1) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hCK.ne, ENNReal.one_ne_top⟩) h3_ne
  intro f hf; obtain ⟨_, hNsub, hNnorm, hNinv, hNint⟩ :=
    neumannOp_props hdec hreg hp hq hIdem hη hηε hcontr hf
  set cseq : Idx n → ℝ := fun idx ↦ ∫ w, f w * ψ idx w ∂measR n
  have hcoeff (idx) : cseq idx = ∫ w, neumannOp n K η f w * boxDual n p q η idx w ∂measR n := by
    have hT := hIdem' _ (memMixedFun_boxDual p q hη idx (conjExp p) (conjExp q))
    obtain ⟨_, _, _, _, hNint'⟩ :=
      neumannOp_props hdec hreg (one_le_conjExp hp) (one_le_conjExp hq) hIdem' hη hηε hcontr hT
    have hf' : MemMixedFun n f (conjExp (conjExp p)) (conjExp (conjExp q)) := by
      rw [conjExp_conjExp hp, conjExp_conjExp hq]; exact hf.1
    rw [show cseq idx = ∫ w, ψ idx w * f w ∂measR n from
        integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _),
      hNint' f hf', tsum_congr fun k ↦ by
        rw [show (fun w ↦ (remOp n K η)^[k] (integralOp n K (boxDual n p q η idx)) w * f w) =
            fun w ↦ f w * (remOp n K η)^[k] (integralOp n K (boxDual n p q η idx)) w from
            funext fun _ ↦ mul_comm _ _, ← hrem_iter_sym k hf hT],
      ← hNint _ hT.1, ← integral_integralOp_eq hsym hdec hreg hp hq hNsub.1
        (memMixedFun_boxDual p q hη idx (conjExp p) (conjExp q))]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by dsimp only; rw [hNsub.2 w])
  have hhasSum (z) : HasSum (fun idx ↦ cseq idx * atom idx z) (f z) := by
    rw [← hNinv z]; simpa only [hcoeff] using hasSum_frameOp hsym hdec hreg hp hq hη hNsub.1 z
  have hcseq_le : eMixedSeqNorm cseq p q ≤ 2 * (3 : ℝ≥0∞) ^ (n + 1) * eMixedFunNorm n f p q := by
    rw [show cseq = fun idx ↦ ∫ w, neumannOp n K η f w * boxDual n p q η idx w ∂measR n from
      funext hcoeff]
    exact ((hbox_seq hNsub.1).trans (mul_le_mul_right hNnorm _)).trans_eq (by ring)
  have hcseq_lt : eMixedSeqNorm cseq p q < ∞ := hcseq_le.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (by norm_num) (lt_top_iff_ne_top.2 h3_ne)) hf.1.norm_lt)
  have htail_tendsto (R S₀ : ℝ) : Tendsto (fun N : ℝ ↦ mixedCubeNorm n R S₀
      (fun z ↦ f z - ∑ idx ∈ S N, cseq idx * atom idx z) p q) atTop (𝓝 0) := by
    have htail_le (N : ℝ) : eMixedCubeNorm n R S₀
        (fun z ↦ f z - ∑ idx ∈ S N, cseq idx * atom idx z) p q ≤
        CK * (3 : ℝ≥0∞) ^ (n + 1) * eMixedSeqNorm ((cSet N).indicator cseq) p q := by
      set tc : Idx n → ℝ := (cSet N).indicator cseq
      have htc_le (idx) : ‖tc idx‖ₑ ≤ ‖cseq idx‖ₑ := by
        by_cases hm : idx ∈ cSet N <;> simp [tc, hm]
      set tw : Pt n → ℝ := fun w ↦ ∑' idx, tc idx * η ^ gExp' n p q * qInd n η idx w
      have htw_eq : (fun z ↦ f z - ∑ idx ∈ S N, cseq idx * atom idx z) = integralOp n K tw :=
        funext fun z ↦ by
          have hsub : f z - ∑ idx ∈ S N, cseq idx * atom idx z = ∑' idx, tc idx * atom idx z := by
            have hsplit := (hhasSum z).summable.sum_add_tsum_compl (s := S N)
            rw [(hhasSum z).tsum_eq, tsum_subtype (s := (S N : Set (Idx n))ᶜ)
              (f := fun idx ↦ cseq idx * atom idx z)] at hsplit
            have hm' (idx : Idx n) : idx ∈ cSet N ↔ idx ∉ S N := by simp [cSet, hSmem]
            have hcomp : ∑' idx, ((S N : Set (Idx n))ᶜ).indicator
                (fun idx ↦ cseq idx * atom idx z) idx = ∑' idx, tc idx * atom idx z :=
              tsum_congr fun idx ↦ by by_cases hmem : idx ∈ S N <;> simp [tc, hm', hmem]
            linarith
          have hKz := memMixedFun_kernel_sec hdec hreg (one_le_conjExp hp) (one_le_conjExp hq) z
          have htc_tsum : ∑' idx, ∫⁻ w, ‖tc idx * η ^ gExp' n p q * qInd n η idx w * K z w‖ₑ
              ∂measR n ≠ ∞ := by
            refine ne_top_of_le_ne_top (boxAvgOp_tsum_ne_top hη hp hq hNsub.1 hKz)
              (tsum_le_tsum fun idx ↦ lintegral_mono fun w ↦ ?_)
            have h1 := htc_le idx; rw [hcoeff idx, integral_mul_boxDual] at h1
            rw [show ‖sc2 n * η ^ (-(n + 1 : ℝ)) *
                (∫ u in gridQ n η idx, neumannOp n K η f u ∂measR n) * qInd n η idx w * K z w‖ₑ =
                ‖(sc2 n * η ^ gExp n p q * ∫ u in gridQ n η idx, neumannOp n K η f u ∂measR n) *
                  η ^ gExp' n p q * qInd n η idx w * K z w‖ₑ by
              congr 1; rw [← rpow_grid_cancel (n := n) hη p q]; ring]
            simp only [eNorm_mul] at h1 ⊢; gcongr
          rw [hsub, integralOp_def, show (fun w ↦ K z w * tw w) =
              fun w ↦ ∑' idx, tc idx * η ^ gExp' n p q * qInd n η idx w * K z w from
                funext fun _ ↦ by dsimp only [tw]; rw [mul_comm, tsum_mul_right],
            integral_tsum (f := fun idx w ↦ tc idx * η ^ gExp' n p q * qInd n η idx w * K z w)
              (fun idx ↦ (aestronglyMeasurable_const.mul (aestronglyMeasurable_const.indicator
                (measurableSet_gridQ n η idx))).mul hKz.aesm) htc_tsum]
          refine tsum_congr fun idx ↦ ?_
          rw [show (fun w ↦ tc idx * η ^ gExp' n p q * qInd n η idx w * K z w) =
              fun w ↦ (tc idx * η ^ gExp' n p q) * (gridQ n η idx).indicator (K z) w from
                funext fun w ↦ by by_cases hw : w ∈ gridQ n η idx <;> simp [qInd, hw],
            integral_const_mul, integral_indicator (measurableSet_gridQ n η idx)]
          dsimp only [atom]; rw [frameAtom_def, ← gridQ_def, mul_assoc,
            setIntegral_congr_fun (measurableSet_gridQ n η idx) fun w _ ↦ hsym w z]
      rw [htw_eq, eMixedCubeNorm_def]
      have htw_m : AEStronglyMeasurable tw (measR n) :=
        (measurable_tsum_gridQ (η := η) _).aestronglyMeasurable
      have hTtw_m : AEStronglyMeasurable (integralOp n K tw)
          ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))) :=
        (memMixedFun_integralOp hreg.1 hCK ((memMixedFun_iff _ _ _ _).2 ⟨htw_m, by
          rw [← eMixedFunNorm_def]
          exact (eMixedFunNorm_tsum_gridQ_le hη hp hq tc).trans_lt
            (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 h3_ne)
              ((eMixedLpNorm_mono_enorm_ae AEMeasurable.of_discrete.aestronglyMeasurable
                (Eventually.of_forall htc_le) p q).trans_lt hcseq_lt))⟩) hp hq).aesm.mono_measure
          (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
      refine (eMixedLpNorm_mono_measure hTtw_m Measure.restrict_le_self
        Measure.restrict_le_self p q).trans ?_
      rw [← eMixedFunNorm_def]; refine (eMixedFunNorm_integralOp_le hreg.1 htw_m hp hq).trans ?_
      rw [mul_assoc]; exact mul_le_mul_right (eMixedFunNorm_tsum_gridQ_le hη hp hq tc) CK
    have hlim := ENNReal.Tendsto.const_mul
      (tendsto_eMixedSeqNorm_tail_cube (η := η) hp hq hptop hqtop hcseq_lt)
      (a := CK * (3 : ℝ≥0∞) ^ (n + 1)) (Or.inr (ENNReal.mul_ne_top hCK.ne h3_ne))
    rw [mul_zero] at hlim
    have hR0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall htail_le))
    rw [ENNReal.toReal_zero] at hR0
    exact hR0.congr fun _ ↦ by
      simp only [Function.comp_apply, mixedCubeNorm_def, mixedLpNorm_def, ← eMixedCubeNorm_def]
  have hf_ne : eMixedFunNorm n f p q ≠ ∞ := hf.1.norm_lt.ne
  have hframe_cseq : A * mixedFunNorm n f p q ≤ mixedSeqNorm cseq p q ∧
      mixedSeqNorm cseq p q ≤ B * mixedFunNorm n f p q := by
    simp only [mixedFunNorm_def, mixedSeqNorm_def, mixedLpNorm_def,
      ← eMixedFunNorm_def, ← eMixedSeqNorm_def]; refine ⟨?_, ?_⟩
    · have hf_le : eMixedFunNorm n f p q ≤
          (CK + 1) * (3 : ℝ≥0∞) ^ (n + 1) * eMixedSeqNorm cseq p q := by
        rw [show f = frameOp n K η (neumannOp n K η f) from funext fun z ↦ (hNinv z).symm,
          show cseq = fun idx ↦ ∫ w, neumannOp n K η f w * boxDual n p q η idx w ∂measR n from
            funext hcoeff]
        exact hframe_ebound.trans (mul_le_mul_left (mul_le_mul_left le_self_add _) _)
      have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top hCK3_ne hcseq_lt.ne) hf_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add hCK.ne ENNReal.one_ne_top,
        ENNReal.toReal_one, ← wNorm_def, ENNReal.toReal_pow] at hR; norm_num at hR
      simpa [A] using (inv_mul_le_iff₀ (by positivity :
        0 < (wNorm n K + 1) * (3 : ℝ) ^ (n + 1))).2 hR
    · have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (by norm_num) h3_ne) hf_ne) hcseq_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow] at hR; simpa [B] using hR
  have hframe_atom : A' * mixedFunNorm n f p q ≤
        mixedSeqNorm (fun idx ↦ ∫ w, f w * atom idx w ∂measR n) p q ∧
      mixedSeqNorm (fun idx ↦ ∫ w, f w * atom idx w ∂measR n) p q ≤
        B' * mixedFunNorm n f p q := by
    set dseq : Idx n → ℝ := fun idx ↦ ∫ w, f w * boxDual n p q η idx w ∂measR n
    have hatom_eq : (fun idx ↦ ∫ w, f w * atom idx w ∂measR n) = κ₀ • dseq := funext fun idx ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, dseq]
      rw [show (fun w ↦ f w * atom idx w) =
          fun w ↦ κ₀ * (f w * integralOp n K (boxDual n p q η idx) w) from funext fun w ↦ by
            dsimp only [atom]; rw [hatom_smul idx, Pi.smul_apply, smul_eq_mul]; ring,
        integral_const_mul, ← integral_integralOp_eq hsym hdec hreg hp hq hf.1
          (memMixedFun_boxDual p q hη idx (conjExp p) (conjExp q))]
      exact congrArg (κ₀ * ·) (integral_congr_ae (Eventually.of_forall fun w ↦ by
        dsimp only; rw [hf.2 w]))
    rw [hatom_eq, mixedSeqNorm_def,
      mixedLpNorm_const_smul κ₀ AEMeasurable.of_discrete.aestronglyMeasurable,
      Real.norm_of_nonneg hκ₀.le, ← mixedSeqNorm_def]
    simp only [mixedFunNorm_def, mixedSeqNorm_def, mixedLpNorm_def,
      ← eMixedFunNorm_def, ← eMixedSeqNorm_def]
    have hd_le := hbox_seq hf.1; have hd_ne : eMixedSeqNorm dseq p q ≠ ∞ :=
      (hd_le.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 h3_ne) hf.1.norm_lt)).ne
    have hUf := (hIdem _ (memMixedFun_boxAvgOp hη hp hq hf.1)).1
    have htri : eMixedFunNorm n f p q ≤ eMixedFunNorm n (remOp n K η f) p q +
        eMixedFunNorm n (frameOp n K η f) p q := by
      rw [eMixedFunNorm_def, eMixedFunNorm_def, eMixedFunNorm_def]
      conv_lhs => rw [show f = remOp n K η f + frameOp n K η f from
        funext fun _ ↦ by simp [remOp]]
      exact eMixedLpNorm_add_le hp hq ((hf.1.aesm.sub hUf.aesm).add hUf.aesm)
    have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top (by norm_num) hf_ne, ENNReal.mul_ne_top hCK3_ne hd_ne⟩)
      (htri.trans (add_le_add
        ((eMixedFunNorm_sub_frameOp_le hdec hreg hp hq hη hηε hf).trans
          (mul_le_mul_left hcontr _))
        (hframe_ebound.trans (mul_le_mul_left (mul_le_mul_left le_self_add _) _))))
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) hf_ne)
        (ENNReal.mul_ne_top hCK3_ne hd_ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add hCK.ne ENNReal.one_ne_top, ENNReal.toReal_one, ← wNorm_def,
      ENNReal.toReal_pow] at hR; norm_num at hR
    have hU := ENNReal.toReal_mono (ENNReal.mul_ne_top h3_ne hf_ne) hd_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at hU; norm_num at hU
    exact ⟨by simpa [A', mul_assoc] using mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀
        (by positivity : 0 < 2 * (wNorm n K + 1) * (3 : ℝ) ^ (n + 1))).2 (by linarith)) hκ₀.le,
      by simpa [B', mul_assoc] using mul_le_mul_of_nonneg_left hU hκ₀.le⟩
  exact ⟨hhasSum, htail_tendsto, hframe_cseq, hframe_atom⟩
end FrameDecomposition
end Papers.arxiv_2102_08632
