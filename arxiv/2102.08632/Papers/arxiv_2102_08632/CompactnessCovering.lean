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

public import Papers.arxiv_2102_08632.FiniteDimApprox
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Equicontinuity, Concentration Bound, Total Boundedness, and Covering Numbers

Continuity of functions in `reproducingSubspace`, equicontinuity on bounded sets over `C_{R, S}`,
`L^{∞, ∞}(C_{R, S})` supremum identity, open-ball covering bounds in finite dimensions, repaired
Lemma 3.3 on `V^*(R, S, δ)`, total boundedness of `V(R, S, δ)`, and explicit internal covering
number bounds (`Random.tex`, Section 3).

## Main declarations

* `Papers.«arxiv-2102.08632».continuous_of_mem_reproducingSubspace`,
  `Papers.«arxiv-2102.08632».equicontinuous_reproducingSubspace_ball`,
  `Papers.«arxiv-2102.08632».mixedCubeNorm_top_top_eq_sSup`: continuity, equicontinuity on
  bounded sets in `reproducingSubspace`, and `L^{∞, ∞}(C_{R, S})` supremum identity.
* `Papers.«arxiv-2102.08632».prop3_2_openBall_covering`: open-ball covering bound
  `(2 r / r₁ + 1)^s` in finite-dimensional normed spaces (`Random.tex:285-287`).
* `Papers.«arxiv-2102.08632».lemma3_3_repaired`: `L^{∞, ∞}` bound on `V^*(R, S, δ)` with repaired
  `(1 - δ)⁻¹` denominator (`Random.tex:289-295`).
* `Papers.«arxiv-2102.08632».lemma3_4_totallyBounded`,
  `Papers.«arxiv-2102.08632».lemma3_4_totallyBounded_mixedCubeNorm`: total boundedness of
  `V(R, S, δ)` in `C(C_{R, S}, ℝ)` and `L^{∞, ∞}(C_{R, S})` (`Random.tex:296-298`).
* `Papers.«arxiv-2102.08632».mixedCubeNorm_le_mixedFunNorm`: restriction monotonicity on `C_{R, S}`.
* `Papers.«arxiv-2102.08632».remark3_5_covering_bound`: covering number bound for `V(R, S, δ)`
  via `V_N` (`Random.tex:299-319`).

## Source correspondence

* Section 3 (`Random.tex:285-319`): Proposition 3.2, Lemma 3.3, Lemma 3.4, Remark 3.5.

## Formalization notes

* Lemma 3.3 (`Random.tex:289-295`): repaired `(1 - δ)^{1/q}` denominator to `(1 - δ)`
  (`lemma3_3_repaired`).
* Remark 3.5 (`Random.tex:299-319`): repaired the `1 / (n + 2)` exponent in the `V_N` threshold
  and guarded `log(max 1 (8 D / ε))` (`remark3_5_covering_bound`).
-/

public section

namespace Papers.arxiv_2102_08632

open MeasureTheory Set Filter
open scoped BoundedContinuousFunction ENNReal NNReal Topology

private abbrev Pt (n : ℕ) := (Fin n → ℝ) × ℝ
private abbrev Idx (n : ℕ) := (Fin n → ℤ) × ℤ
private noncomputable abbrev measR (n : ℕ) : Measure (Pt n) :=
  (volume : Measure (Fin n → ℝ)).prod volume

section EquicontinuityAndSupNorm

private lemma abs_le_mixedSeqNorm {n : ℕ} {c : Idx n → ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    (hc : eMixedSeqNorm c p q ≠ ∞) (idx : Idx n) :
    |c idx| ≤ mixedSeqNorm c p q := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hqR : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hle : ‖c idx‖ₑ ≤ eMixedSeqNorm c p q := by
    rw [eMixedSeqNorm_eq_tsum c hp0 hptop hq0 hqtop]
    have hrow : ‖c idx‖ₑ ^ p.toReal ≤ ∑' i : Fin n → ℤ, ‖c (i, idx.2)‖ₑ ^ p.toReal :=
      le_tsum (f := fun i ↦ ‖c (i, idx.2)‖ₑ ^ p.toReal) idx.1
    have hpow : ‖c idx‖ₑ ^ q.toReal ≤
        (∑' i : Fin n → ℤ, ‖c (i, idx.2)‖ₑ ^ p.toReal) ^ (q.toReal / p.toReal) := by
      have h := ENNReal.rpow_le_rpow hrow (div_nonneg hqR.le hpR.le)
      rwa [← ENNReal.rpow_mul, mul_div_cancel₀ _ hpR.ne'] at h
    have hcol : ‖c idx‖ₑ ^ q.toReal ≤
        ∑' j : ℤ, (∑' i : Fin n → ℤ, ‖c (i, j)‖ₑ ^ p.toReal) ^ (q.toReal / p.toReal) :=
      hpow.trans (le_tsum
        (f := fun j ↦ (∑' i : Fin n → ℤ, ‖c (i, j)‖ₑ ^ p.toReal) ^ (q.toReal / p.toReal)) idx.2)
    have hfin := ENNReal.rpow_le_rpow hcol (one_div_nonneg.2 hqR.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hqR.ne', ENNReal.rpow_one] at hfin
  rw [mixedSeqNorm_def, mixedLpNorm_def, ← eMixedSeqNorm_def,
    ← ENNReal.toReal_ofReal (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
  exact ENNReal.toReal_mono hc hle

private lemma abs_frameAtom_sub_le_eWnorm_kernelOsc {n : ℕ} {K : Pt n → Pt n → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β : ℝ}
    (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hW : eWnorm n (kernelOsc n K ε) < ∞) (γ : Pt n) {z₁ z₂ : Pt n} (hz : dist z₁ z₂ < ε) :
    |frameAtom n K p q η γ z₁ - frameAtom n K p q η γ z₂| ≤
      η ^ (-(1 / q.toReal) - (n : ℝ) / p.toReal) * (eWnorm n (kernelOsc n K ε)).toReal := by
  have hQ_int (z : Pt n) : IntegrableOn (fun w ↦ K w z) (Metric.closedBall γ (η / 2))
      (measR n) := by
    set M : ℝ := 2 * (‖γ‖ + η / 2)
    have hM_ind :
        MemMixedFun n ((Metric.closedBall γ (η / 2)).indicator fun _ ↦ (1 : ℝ)) p q := by
      have hsub : Metric.closedBall γ (η / 2) ⊆ cube n M M := fun w hw ↦ by
        rw [cube_eq_closedBall_of_eq n (by positivity), Metric.mem_closedBall, dist_zero_right]
        rw [Metric.mem_closedBall, dist_eq_norm] at hw
        linarith [norm_le_norm_sub_add w γ, show M / 2 = ‖γ‖ + η / 2 by dsimp only [M]; ring]
      set MM := max M 0
      have hsub' : Metric.closedBall γ (η / 2) ⊆ boxSpace n MM ×ˢ boxTime MM :=
        fun ⟨x, y⟩ hmem ↦ by
          have h' := hsub hmem
          rw [mem_cube_iff, mem_boxSpace_iff, mem_boxTime_iff] at h'
          exact ⟨mem_boxSpace_iff.2 fun k ↦ ⟨by linarith [(h'.1 k).1, le_max_left M 0],
              by linarith [(h'.1 k).2, le_max_left M 0]⟩,
            mem_boxTime_iff.2 ⟨by linarith [h'.2.1, le_max_left M 0],
              by linarith [h'.2.2, le_max_left M 0]⟩⟩
      have hm : AEStronglyMeasurable
          ((Metric.closedBall γ (η / 2)).indicator fun _ ↦ (1 : ℝ)) (measR n) :=
        aestronglyMeasurable_const.indicator Metric.isClosed_closedBall.measurableSet
      refine (memMixedFun_iff _ _ _ _).2 ⟨hm, ((eMixedLpNorm_mono_enorm_ae
        (g := (boxSpace n MM ×ˢ boxTime MM).indicator fun _ ↦ (1 : ℝ)) hm
        (Eventually.of_forall fun w ↦ by
          by_cases hw : w ∈ Metric.closedBall γ (η / 2) <;> [simp [hw, hsub' hw]; simp [hw]])
        p q).trans (eMixedLpNorm_indicator_prod_le (measurableSet_boxSpace n MM)
        (measurableSet_boxTime MM) p q)).trans_lt ?_⟩
      rw [volume_boxSpace (le_max_right M 0), volume_boxTime MM]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
        ENNReal.ofReal_lt_top.ne) (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
        ENNReal.ofReal_lt_top.ne)
    have hKz := ((sup_kernel_mixedNorm_lt_top hp hq hdec hreg).1).choose_spec.2 z
    have hint : Integrable
        (fun w ↦ ((Metric.closedBall γ (η / 2)).indicator fun _ ↦ (1 : ℝ)) w * K z w)
        (measR n) :=
      @MemMixedLp.integrable_mul (Fin n → ℝ) ℝ _ _ volume volume _ _ ℝ _
        p (conjExp p) q (conjExp q) (holderConjugate_conjExp hp) (holderConjugate_conjExp hq)
        _ (K z) ((memMixedFun_iff _ _ _ _).1 hM_ind) ((memMixedFun_iff _ _ _ _).1 hKz.1)
    rw [← integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    refine hint.congr (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ Metric.closedBall γ (η / 2)
    · simp [hw, hsym z w]
    · simp [hw]
  have heq : frameAtom n K p q η γ z₁ - frameAtom n K p q η γ z₂ =
      η ^ (-(1 / q.toReal) - (n : ℝ) / p.toReal) *
        ∫ w in Metric.closedBall γ (η / 2), (K z₁ w - K z₂ w) ∂measR n := by
    rw [frameAtom_def, frameAtom_def, ← mul_sub, ← integral_sub (hQ_int z₁) (hQ_int z₂)]
    congr 1
    exact setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun w _ ↦ by
      rw [hsym w z₁, hsym w z₂]
  have hdiff_m : AEStronglyMeasurable (fun w ↦ K z₁ w - K z₂ w) (measR n) :=
    (aestronglyMeasurable_kernel_apply_of_isRegularKernel hreg z₁).sub
      (aestronglyMeasurable_kernel_apply_of_isRegularKernel hreg z₂)
  have hint_enorm : ∫⁻ w in Metric.closedBall γ (η / 2), ‖K z₁ w - K z₂ w‖ₑ ∂measR n ≤
      eWnorm n (kernelOsc n K ε) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    calc ∫⁻ w, ‖K z₁ w - K z₂ w‖ₑ ∂measR n
        = ∫⁻ t, ∫⁻ s, ‖K z₁ (s, t) - K z₂ (s, t)‖ₑ ∂volume ∂volume := by
          rw [lintegral_prod _ hdiff_m.eNorm, lintegral_lintegral_swap hdiff_m.eNorm]
      _ ≤ ∫⁻ t, ∫⁻ s, kernelOsc n K ε (z₂.1, z₂.2) (s, t) ∂volume ∂volume :=
          lintegral_mono fun t ↦ lintegral_mono fun s ↦
            enorm_sub_le_kernelOsc (by simpa only [dist_eq_norm] using hz)
              (by simpa [norm_zero] using hε)
      _ ≤ ∫⁻ t, eW0Norm volume (fun x' s' ↦ kernelOsc n K ε (x', z₂.2) (s', t)) ∂volume :=
          lintegral_mono fun t ↦ (le_iSup (fun x' ↦
            ∫⁻ s, kernelOsc n K ε (x', z₂.2) (s, t) ∂volume) z₂.1).trans (le_max_left _ _)
      _ ≤ eWnorm n (kernelOsc n K ε) := (le_iSup (fun y' ↦ ∫⁻ t, eW0Norm volume
            (fun x' s' ↦ kernelOsc n K ε (x', y') (s', t)) ∂volume) z₂.2).trans (le_max_left _ _)
  rw [heq, abs_mul, abs_of_nonneg (Real.rpow_nonneg hη.le _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hη.le _)
  rw [← ENNReal.toReal_ofReal (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
  exact ENNReal.toReal_mono hW.ne ((eNorm_integral_le_lintegral_eNorm _).trans hint_enorm)

private lemma continuous_frameAtom {n : ℕ} {K : Pt n → Pt n → ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β : ℝ} (hsym : IsSymmetricKernel n K)
    (hdec : HasKernelDecay n K p q c α β) (hreg : IsRegularKernel n K)
    {η : ℝ} (hη : 0 < η) (γ : Pt n) : Continuous (frameAtom n K p q η γ) := by
  rw [Metric.continuous_iff]
  intro z₀ δ hδ
  set fac : ℝ := η ^ (-(1 / q.toReal) - (n : ℝ) / p.toReal) + 1
  have hfac : 0 < fac := by positivity
  have hev := hreg.2.2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (div_pos hδ hfac)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hr_bd⟩ := hev
  set ε : ℝ := r / 2
  have hε : 0 < ε := half_pos hr
  have hW_lt : eWnorm n (kernelOsc n K ε) < ENNReal.ofReal (δ / fac) :=
    hr_bd (by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; exact half_lt_self hr) hε
  have hW_fin : eWnorm n (kernelOsc n K ε) < ∞ := lt_trans hW_lt ENNReal.ofReal_lt_top
  refine ⟨ε, hε, fun z hz ↦ ?_⟩
  rw [Real.dist_eq]
  have hbd := abs_frameAtom_sub_le_eWnorm_kernelOsc hp hq hsym hdec hreg hη hε hW_fin γ hz
  have hW_real : (eWnorm n (kernelOsc n K ε)).toReal < δ / fac :=
    (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hW_lt).trans_eq
      (ENNReal.toReal_ofReal (div_pos hδ hfac).le)
  refine hbd.trans_lt ?_
  calc η ^ (-(1 / q.toReal) - (n : ℝ) / p.toReal) * (eWnorm n (kernelOsc n K ε)).toReal
      ≤ fac * (eWnorm n (kernelOsc n K ε)).toReal :=
        mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
    _ < fac * (δ / fac) := mul_lt_mul_of_pos_left hW_real hfac
    _ = δ := mul_div_cancel₀ _ hfac.ne'

private lemma continuous_of_mem_finiteDimSubspace {n : ℕ} {K : Pt n → Pt n → ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β : ℝ} (hsym : IsSymmetricKernel n K)
    (hdec : HasKernelDecay n K p q c α β) (hreg : IsRegularKernel n K)
    {η N : ℝ} (hη : 0 < η) {x : (Fin n → ℤ) → (Fin n → ℝ)} {y : ℤ → ℝ}
    {g : Pt n → ℝ} (hg : g ∈ finiteDimSubspace n K p q η N x y) :
    Continuous g := by
  have hg' : g ∈ Submodule.span ℝ {f : Pt n → ℝ |
      ∃ i : Fin n → ℤ, ∃ j : ℤ,
        (x i, y j) ∈ cube n N N ∧ f = frameAtom n K p q η (x i, y j)} := hg
  refine Submodule.span_induction (p := fun g _ ↦ Continuous g) ?_ continuous_zero
    (fun _ _ _ _ ha hb ↦ ha.add hb) (fun a _ _ ha ↦ continuous_const.mul ha) hg'
  rintro _ ⟨i, j, _, rfl⟩
  exact continuous_frameAtom hp hq hsym hdec hreg hη (x i, y j)

/-- Bounded subsets of `reproducingSubspace n K p q` in `‖·‖_{L^{p, q}}` are equicontinuous on
every compact cube `C_{R, S}`. -/
theorem equicontinuous_reproducingSubspace_ball {n : ℕ} (hn : 0 < n)
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {c α β : ℝ} (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K p q) (R S₀ M_bound : ℝ)
    (hR : 0 ≤ R) (hS₀ : 0 ≤ S₀) (hM : 0 ≤ M_bound) :
    Equicontinuous (fun (f : {f : (Fin n → ℝ) × ℝ → ℝ // f ∈ reproducingSubspace n K p q ∧
      mixedFunNorm n f p q ≤ M_bound}) (z : cube n R S₀) ↦ f.1 z.1) := by
  obtain ⟨η, x, y, ψ, A, B, S, M₀, hη, _, _, _, _, _, _, _, hA, hB, hM₀, hframe, hlin⟩ :=
    lemma3_1_sup_linear hn hp hq hptop hqtop hsym hdec hreg hIdem
  obtain ⟨_, _, hUnif_le⟩ := abs_integralOp_le_uniform hp hq hdec hreg
  rw [Equicontinuous]
  simp_rw [Metric.equicontinuousAt_iff]
  intro z₀ δ hδ
  set M_cap : ℝ := M_bound + 1
  have hM_cap : 0 < M_cap := by positivity
  set N : ℝ := R + S₀ + 2 / (n : ℝ) + 2 * (3 * M₀ * M_cap / δ) ^ (1 / (n + 2 : ℝ)) + 1
  set U : ℝ := (N - R - S₀) / 2 - 1 / (n : ℝ)
  have hU_gt : (3 * M₀ * M_cap / δ) ^ (1 / (n + 2 : ℝ)) < U := by
    dsimp only [U, N]; ring_nf; linarith
  have hU_pos : 0 < U := lt_trans (Real.rpow_pos_of_pos (by positivity) _) hU_gt
  have htail_lt : M₀ * U ^ (-(n + 2 : ℝ)) * M_bound < δ / 3 := by
    have hn2 : (0 : ℝ) < n + 2 := by positivity
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hU_gt hn2
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hn2.ne', Real.rpow_one] at hpow
    have h1 : M₀ * U ^ (-(n + 2 : ℝ)) * M_cap < δ / 3 := by
      rw [Real.rpow_neg hU_pos.le, mul_assoc, mul_comm (U ^ (n + 2 : ℝ))⁻¹ M_cap, ← mul_assoc,
        ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hU_pos _)]
      rw [div_lt_iff₀ hδ] at hpow
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith : M_bound ≤ M_cap)
      (mul_nonneg hM₀.le (Real.rpow_nonneg hU_pos.le _))) h1
  set C_sum : ℝ := ((S N).card : ℝ) * B * M_cap *
    η ^ (-(1 / q.toReal) - (n : ℝ) / p.toReal) + 1
  have hC_sum : 0 < C_sum := by positivity
  have hev := hreg.2.2.eventually (gt_mem_nhds
    (ENNReal.ofReal_pos.2 (div_pos (div_pos hδ (by norm_num : (0 : ℝ) < 3)) hC_sum)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hr_bd⟩ := hev
  set ε : ℝ := r / 2
  have hε : 0 < ε := half_pos hr
  have hW_lt : eWnorm n (kernelOsc n K ε) < ENNReal.ofReal (δ / 3 / C_sum) :=
    hr_bd (by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; exact half_lt_self hr) hε
  have hW_fin : eWnorm n (kernelOsc n K ε) < ∞ := lt_trans hW_lt ENNReal.ofReal_lt_top
  refine ⟨ε, hε, fun z₁ hz₁ f ↦ ?_⟩
  have htail := (hlin R S₀ N hR hS₀ hU_pos f.1 f.2.1).1
  set cseq : Idx n → ℝ := fun idx ↦ ∫ w, f.1 w * ψ idx w ∂measR n
  have herr₁ : |f.1 z₁.1 - ∑ idx ∈ S N, cseq idx *
      frameAtom n K p q η (x idx.1, y idx.2) z₁.1| < δ / 3 :=
    (htail z₁.1 z₁.2).trans_lt ((mul_le_mul_of_nonneg_left f.2.2
      (mul_nonneg hM₀.le (Real.rpow_nonneg hU_pos.le _))).trans_lt htail_lt)
  have herr₀ : |f.1 z₀.1 - ∑ idx ∈ S N, cseq idx *
      frameAtom n K p q η (x idx.1, y idx.2) z₀.1| < δ / 3 :=
    (htail z₀.1 z₀.2).trans_lt ((mul_le_mul_of_nonneg_left f.2.2
      (mul_nonneg hM₀.le (Real.rpow_nonneg hU_pos.le _))).trans_lt htail_lt)
  have hcseq_ne : eMixedSeqNorm cseq p q ≠ ∞ := by
    rcases eq_or_lt_of_le (mixedFunNorm_nonneg n f.1 p q) with hf0 | hfpos
    · have hf_zero : ∀ w, f.1 w = 0 := fun w ↦ by
        have h0 : |integralOp n K f.1 w| ≤ 0 := by simpa [← hf0] using hUnif_le f.1 f.2.1.1 w
        rw [f.2.1.2 w] at h0
        exact abs_nonpos_iff.1 h0
      have hc0 : cseq = 0 := funext fun idx ↦ by simp [cseq, hf_zero]
      rw [hc0, eMixedSeqNorm_def, eMixedLpNorm_zero]
      exact ENNReal.zero_ne_top
    · intro htop
      have h0 : mixedSeqNorm cseq p q = 0 := by
        simp [mixedSeqNorm_def, mixedLpNorm_def, ← eMixedSeqNorm_def, htop]
      have hlow := (hframe f.1 f.2.1).2.1
      rw [h0] at hlow
      linarith [mul_pos hA hfpos]
  have hsum_c : ∑ idx ∈ S N, |cseq idx| ≤ ((S N).card : ℝ) * B * M_cap := by
    calc ∑ idx ∈ S N, |cseq idx|
        ≤ ∑ _idx ∈ S N, mixedSeqNorm cseq p q :=
          Finset.sum_le_sum fun idx _ ↦ abs_le_mixedSeqNorm hp hq hptop hqtop hcseq_ne idx
      _ = ((S N).card : ℝ) * mixedSeqNorm cseq p q := by simp
      _ ≤ ((S N).card : ℝ) * (B * mixedFunNorm n f.1 p q) :=
          mul_le_mul_of_nonneg_left (hframe f.1 f.2.1).2.2 (Nat.cast_nonneg _)
      _ ≤ ((S N).card : ℝ) * (B * M_cap) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [f.2.2]) hB.le)
            (Nat.cast_nonneg _)
      _ = ((S N).card : ℝ) * B * M_cap := by ring
  have hdiff_sum :
      |∑ idx ∈ S N, cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₁.1 -
        ∑ idx ∈ S N, cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₀.1| < δ / 3 := by
    have htri :
        |∑ idx ∈ S N, cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₁.1 -
          ∑ idx ∈ S N, cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₀.1| ≤
          ∑ idx ∈ S N, |cseq idx| *
            (η ^ (-(1 / q.toReal) - (n : ℝ) / p.toReal) * (eWnorm n (kernelOsc n K ε)).toReal) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun idx _ ↦ ?_)
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_frameAtom_sub_le_eWnorm_kernelOsc hp hq hsym hdec hreg hη hε hW_fin _ hz₁)
        (abs_nonneg _)
    rw [← Finset.sum_mul] at htri
    have hW_real : (eWnorm n (kernelOsc n K ε)).toReal < δ / 3 / C_sum :=
      (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hW_lt).trans_eq
        (ENNReal.toReal_ofReal (div_pos (div_pos hδ (by norm_num)) hC_sum).le)
    refine htri.trans_lt ?_
    calc (∑ idx ∈ S N, |cseq idx|) *
          (η ^ (-(1 / q.toReal) - (n : ℝ) / p.toReal) * (eWnorm n (kernelOsc n K ε)).toReal)
        ≤ (((S N).card : ℝ) * B * M_cap * η ^ (-(1 / q.toReal) - (n : ℝ) / p.toReal)) *
            (eWnorm n (kernelOsc n K ε)).toReal := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsum_c (Real.rpow_nonneg hη.le _)) ENNReal.toReal_nonneg
      _ ≤ C_sum * (eWnorm n (kernelOsc n K ε)).toReal :=
          mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
      _ < C_sum * (δ / 3 / C_sum) := mul_lt_mul_of_pos_left hW_real hC_sum
      _ = δ / 3 := mul_div_cancel₀ _ hC_sum.ne'
  rw [Real.dist_eq]
  have hsplit : f.1 z₁.1 - f.1 z₀.1 =
      (f.1 z₁.1 - ∑ idx ∈ S N, cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₁.1) +
      (∑ idx ∈ S N, cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₁.1 -
        ∑ idx ∈ S N, cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₀.1) -
      (f.1 z₀.1 - ∑ idx ∈ S N, cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₀.1) := by ring
  calc |f.1 z₀.1 - f.1 z₁.1|
      = |f.1 z₁.1 - f.1 z₀.1| := abs_sub_comm _ _
    _ = |(f.1 z₁.1 - ∑ idx ∈ S N, cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₁.1 +
          (∑ idx ∈ S N, cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₁.1 -
            ∑ idx ∈ S N, cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₀.1)) -
          (f.1 z₀.1 - ∑ idx ∈ S N,
            cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₀.1)| := by
        rw [hsplit]
    _ ≤ |f.1 z₁.1 - ∑ idx ∈ S N, cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₁.1 +
          (∑ idx ∈ S N, cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₁.1 -
            ∑ idx ∈ S N, cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₀.1)| +
          |f.1 z₀.1 - ∑ idx ∈ S N, cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₀.1| :=
        abs_sub _ _
    _ ≤ |f.1 z₁.1 - ∑ idx ∈ S N, cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₁.1| +
          |∑ idx ∈ S N, cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₁.1 -
            ∑ idx ∈ S N, cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₀.1| +
          |f.1 z₀.1 - ∑ idx ∈ S N, cseq idx * frameAtom n K p q η (x idx.1, y idx.2) z₀.1| :=
        by gcongr; exact abs_add_le _ _
    _ < δ / 3 + δ / 3 + δ / 3 := by linarith
    _ = δ := by ring

/-- Every function in `reproducingSubspace n K p q` is continuous on `(Fin n → ℝ) × ℝ`. -/
theorem continuous_of_mem_reproducingSubspace {n : ℕ} (hn : 0 < n)
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {c α β : ℝ} (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K p q)
    {f : (Fin n → ℝ) × ℝ → ℝ} (hf : f ∈ reproducingSubspace n K p q) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro z
  set R : ℝ := 2 * (‖z.1‖ + 1)
  set S₀ : ℝ := 2 * (|z.2| + 1)
  have hR : 0 ≤ R := by positivity
  have hS₀ : 0 ≤ S₀ := by positivity
  have hsub : Metric.closedBall z 1 ⊆ cube n R S₀ := fun w hw ↦ by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hw
    rw [mem_cube_iff, mem_boxSpace_iff, mem_boxTime_iff]
    refine ⟨fun k ↦ ?_, ?_⟩
    · have hk1 : |w.1 k - z.1 k| ≤ 1 := by
        simpa [Real.dist_eq] using (dist_pi_le_iff zero_le_one).1 hw.1 k
      have hk2 : |z.1 k| ≤ ‖z.1‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm z.1 k
      have hk : |w.1 k| ≤ R / 2 := by
        dsimp only [R]
        linarith [abs_sub_abs_le_abs_sub (w.1 k) (z.1 k)]
      exact ⟨by linarith [(abs_le.1 hk).1], (abs_le.1 hk).2⟩
    · have ht1 : |w.2 - z.2| ≤ 1 := by simpa [Real.dist_eq] using hw.2
      have ht : |w.2| ≤ S₀ / 2 := by
        dsimp only [S₀]
        linarith [abs_sub_abs_le_abs_sub w.2 z.2]
      exact ⟨by linarith [(abs_le.1 ht).1], (abs_le.1 ht).2⟩
  have hz_mem : z ∈ cube n R S₀ := hsub (Metric.mem_closedBall_self zero_le_one)
  have hequi := equicontinuous_reproducingSubspace_ball hn hp hq hptop hqtop hsym hdec hreg hIdem
    R S₀ (mixedFunNorm n f p q) hR hS₀ (mixedFunNorm_nonneg _ _ _ _)
  rw [Equicontinuous] at hequi
  simp_rw [Metric.equicontinuousAt_iff] at hequi
  rw [Metric.continuousAt_iff]
  intro δ hδ
  obtain ⟨ε, hε, hbd⟩ := hequi ⟨z, hz_mem⟩ δ hδ
  refine ⟨min ε 1, lt_min hε zero_lt_one, fun {w} hw ↦ ?_⟩
  have hw_mem : w ∈ cube n R S₀ := hsub (lt_of_lt_of_le hw (min_le_right _ _)).le
  simpa [dist_comm] using hbd ⟨w, hw_mem⟩ (lt_of_lt_of_le hw (min_le_left _ _))
    ⟨f, hf, le_rfl⟩

/-- For `0 < R`, `0 < S₀` and a continuous function `f`, `mixedCubeNorm n R S₀ f ∞ ∞` equals the
supremum `sSup ((fun z ↦ |f z|) '' cube n R S₀)`. -/
theorem mixedCubeNorm_top_top_eq_sSup {n : ℕ} {R S₀ : ℝ} (hR : 0 < R) (hS₀ : 0 < S₀)
    {f : (Fin n → ℝ) × ℝ → ℝ} (hf : Continuous f) :
    mixedCubeNorm n R S₀ f ∞ ∞ = sSup ((fun z ↦ |f z|) '' cube n R S₀) := by
  have hcomp : IsCompact (cube n R S₀) := isCompact_cube n R S₀
  have hne : (cube n R S₀).Nonempty := ⟨(0, 0), by
    rw [mem_cube_iff, mem_boxSpace_iff, mem_boxTime_iff]
    exact ⟨fun _ ↦ ⟨by simp; linarith, by simp; linarith⟩,
      ⟨by simp; linarith, by simp; linarith⟩⟩⟩
  have him_comp : IsCompact ((fun z ↦ |f z|) '' cube n R S₀) :=
    hcomp.image hf.abs
  have him_ne : ((fun z ↦ |f z|) '' cube n R S₀).Nonempty := hne.image _
  obtain ⟨z₀, hz₀, hz₀_max⟩ := hcomp.exists_isMaxOn hne hf.abs.continuousOn
  have hsSup : sSup ((fun z ↦ |f z|) '' cube n R S₀) = |f z₀| :=
    le_antisymm (csSup_le him_ne (by rintro _ ⟨z, hz, rfl⟩; exact hz₀_max hz))
      (le_csSup him_comp.bddAbove ⟨z₀, hz₀, rfl⟩)
  refine le_antisymm ?_ ?_
  · exact eMixedCubeNorm_le_of_bound hf.aestronglyMeasurable
      (le_trans (abs_nonneg _) (le_csSup him_comp.bddAbove ⟨z₀, hz₀, rfl⟩))
      (fun z hz ↦ le_csSup him_comp.bddAbove ⟨z, hz, rfl⟩)
  · rw [hsSup]
    rcases eq_or_lt_of_le (abs_nonneg (f z₀)) with h0 | hpos
    · rw [← h0]; exact mixedCubeNorm_nonneg _ _ _ _ _ _
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hε' : 0 < min (ε / 2) (|f z₀| / 2) := lt_min (half_pos hε) (half_pos hpos)
    set δ : ℝ := min (ε / 2) (|f z₀| / 2)
    have hδ_pos : 0 < δ := hε'
    have hsub_pos : 0 < |f z₀| - δ := by
      have : δ ≤ |f z₀| / 2 := min_le_right _ _
      linarith
    obtain ⟨r, hr, hr_bd⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (x := z₀)) δ hδ_pos
    set a : Fin n → ℝ := fun k ↦ max (-R / 2) (z₀.1 k - r / 2)
    set b : Fin n → ℝ := fun k ↦ min (R / 2) (z₀.1 k + r / 2)
    set c : ℝ := max (-S₀ / 2) (z₀.2 - r / 2)
    set d : ℝ := min (S₀ / 2) (z₀.2 + r / 2)
    have hz₀c := mem_cube_iff.1 hz₀
    have hab (k : Fin n) : a k < b k := by
      obtain ⟨hk1, hk2⟩ := Set.mem_Icc.1 (mem_boxSpace_iff.1 hz₀c.1 k)
      dsimp only [a, b]
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hcd : c < d := by
      obtain ⟨ht1, ht2⟩ := Set.mem_Icc.1 (mem_boxTime_iff.1 hz₀c.2)
      dsimp only [c, d]
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    set B : Set (Pt n) := (Set.pi Set.univ fun k ↦ Set.Ioo (a k) (b k)) ×ˢ Set.Ioo c d
    have hB_pos : 0 < measR n B := by
      have hvol_pi : (volume : Measure (Fin n → ℝ)) (Set.pi Set.univ fun k ↦ Set.Ioo (a k) (b k)) =
          ∏ k : Fin n, ENNReal.ofReal (b k - a k) := by
        have hv : (volume : Measure (Fin n → ℝ)) = Measure.pi fun _ ↦ volume := rfl
        rw [hv, Measure.pi_pi]
        simp [Real.volume_Ioo]
      rw [show B = _ from rfl, Measure.prod_prod, hvol_pi, Real.volume_Ioo]
      exact ENNReal.mul_pos (Finset.prod_ne_zero_iff.2 fun k _ ↦
          (ENNReal.ofReal_pos.2 (sub_pos.2 (hab k))).ne')
        (ENNReal.ofReal_pos.2 (sub_pos.2 hcd)).ne'
    have hB_sub : B ⊆ cube n R S₀ ∩ Metric.ball z₀ r := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
      rw [Set.mem_univ_pi] at hx
      refine ⟨mem_cube_iff.2 ⟨mem_boxSpace_iff.2 fun k ↦ ?_, mem_boxTime_iff.2 ?_⟩, ?_⟩
      · have hxk := hx k
        exact ⟨le_trans (le_max_left _ _) hxk.1.le, le_trans hxk.2.le (min_le_left _ _)⟩
      · exact ⟨le_trans (le_max_left _ _) hy.1.le, le_trans hy.2.le (min_le_left _ _)⟩
      · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨(dist_pi_lt_iff hr).2 fun k ↦ ?_, ?_⟩
        · have hxk := hx k
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [(lt_of_le_of_lt (le_max_right _ _) hxk.1)],
            by linarith [(lt_of_lt_of_le hxk.2 (min_le_right _ _))]⟩
        · rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [(lt_of_le_of_lt (le_max_right _ _) hy.1)],
            by linarith [(lt_of_lt_of_le hy.2 (min_le_right _ _))]⟩
    have hB_le : ENNReal.ofReal (|f z₀| - δ) ≤ eMixedCubeNorm n R S₀ f ∞ ∞ := by
      rw [eMixedCubeNorm_def]
      have hgm : AEStronglyMeasurable f
          ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))) :=
        hf.aestronglyMeasurable
      rw [eMixedLpNorm_eq_eLpNorm_prod hgm ∞, eLpNorm_exponent_top hgm]
      by_contra! hlt
      have hae : ∀ᵐ w ∂((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))),
          ‖f w‖ₑ < ENNReal.ofReal (|f z₀| - δ) :=
        ae_le_eLpNormEssSup.mono fun w hw ↦ hw.trans_lt hlt
      rw [Measure.prod_restrict, ← cube_def, ae_restrict_iff' (measurableSet_cube n R S₀)] at hae
      have hnull : (measR n) (B ∩ cube n R S₀) = 0 := by
        refine measure_mono_null (fun w hw ↦ ?_) (ae_iff.1 hae)
        have hball : w ∈ Metric.ball z₀ r := (hB_sub hw.1).2
        have hfw : |f w - f z₀| < δ := hr_bd hball
        have hge : |f z₀| - δ ≤ |f w| := by
          linarith [abs_sub_abs_le_abs_sub (f z₀) (f w), abs_sub_comm (f z₀) (f w)]
        simp only [Set.mem_ofPred_eq, not_forall, not_lt]
        refine ⟨hw.2, ?_⟩
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal hge
      have hB_inter : B ∩ cube n R S₀ = B :=
        Set.inter_eq_left.2 fun w hw ↦ (hB_sub hw).1
      rw [hB_inter] at hnull
      exact hB_pos.ne' hnull
    have hfin : eMixedCubeNorm n R S₀ f ∞ ∞ < ∞ := by
      have hbd_e : eMixedCubeNorm n R S₀ f ∞ ∞ ≤ ENNReal.ofReal |f z₀| := by
        have hae : AEStronglyMeasurable f
            ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))) :=
          hf.aestronglyMeasurable
        rw [eMixedCubeNorm_def, eMixedLpNorm_eq_eLpNorm_prod hae ∞]
        refine (eLpNorm_le_of_ae_bound (C := |f z₀|) hae ?_).trans_eq (by simp)
        rw [Measure.prod_restrict, ← cube_def]
        filter_upwards [ae_restrict_mem (measurableSet_cube n R S₀)] with z hz
        rw [Real.norm_eq_abs]
        exact hsSup ▸ le_csSup him_comp.bddAbove ⟨z, hz, rfl⟩
      exact hbd_e.trans_lt ENNReal.ofReal_lt_top
    have hreal := ENNReal.toReal_mono hfin.ne hB_le
    rw [ENNReal.toReal_ofReal hsub_pos.le, eMixedCubeNorm_def, ← mixedLpNorm_def,
      ← mixedCubeNorm_def] at hreal
    have : δ ≤ ε / 2 := min_le_left _ _
    linarith

end EquicontinuityAndSupNorm

section CoveringAndTotalBoundedness

/-- In a finite-dimensional real normed space `Y` of dimension `s`, the closed ball
`closedBall 0 r` (`r ≥ 0`) can be covered by at most `(2 * r / r₁ + 1)^s` open balls of radius
`r₁ > 0` centered in `closedBall 0 r`. -/
theorem prop3_2_openBall_covering {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {r r₁ : ℝ} (hr : 0 ≤ r) (hr₁ : 0 < r₁) :
    ∃ C : Finset Y, (C : Set Y) ⊆ Metric.closedBall 0 r ∧
      Metric.closedBall (0 : Y) r ⊆ ⋃ x ∈ C, Metric.ball x r₁ ∧
      (C.card : ℝ) ≤ (2 * r / r₁ + 1) ^ Module.finrank ℝ Y := by
  classical
  have hcard_bd : ∀ s : Finset Y, (s : Set Y) ⊆ Metric.closedBall 0 r →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r₁ ≤ dist x y) →
      (s.card : ℝ) ≤ (2 * r / r₁ + 1) ^ Module.finrank ℝ Y := by
    intro s hs_sub hs_sep
    have hseq : ∀ k : ℕ, (s.card : ℝ) ≤
        (1 + 2 * r / (r₁ * ((k : ℝ) + 1) / ((k : ℝ) + 2))) ^ Module.finrank ℝ Y := by
      intro k
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hratio_pos : 0 < r₁ * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by positivity
      have hratio_lt : r₁ * ((k : ℝ) + 1) / ((k : ℝ) + 2) < r₁ := by
        rw [div_lt_iff₀ hk2]
        nlinarith
      let δ : ℝ≥0 := ⟨r₁ * ((k : ℝ) + 1) / ((k : ℝ) + 2), hratio_pos.le⟩
      have hδ0 : δ ≠ 0 := Subtype.ext_iff.not.2 hratio_pos.ne'
      have hsep : Metric.IsSeparated δ (s : Set Y) := fun x hx y hy hxy ↦ by
        dsimp only
        rw [edist_dist]
        refine lt_of_lt_of_le ?_ (ENNReal.ofReal_le_ofReal (hs_sep x hx y hy hxy))
        refine ENNReal.coe_lt_coe.2 (NNReal.coe_lt_coe.1 ?_)
        dsimp only [δ]
        rw [Real.coe_toNNReal r₁ hr₁.le]
        exact hratio_lt
      exact TauCeti.card_le_of_isSeparated_of_subset_closedBall (r := ⟨r, hr⟩) hδ0 hsep hs_sub
    have htend : Tendsto (fun k : ℕ ↦
        (1 + 2 * r / (r₁ * ((k : ℝ) + 1) / ((k : ℝ) + 2))) ^ Module.finrank ℝ Y)
        atTop (𝓝 ((2 * r / r₁ + 1) ^ Module.finrank ℝ Y)) := by
      have hrat : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 + 1 / (k : ℝ)) / (1 + 2 / (k : ℝ)))
            atTop (𝓝 ((1 + 0) / (1 + 0))) :=
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).div
            (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
            (by norm_num)
        rw [add_zero, div_one] at h1
        refine h1.congr' (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp
      have hden : Tendsto (fun k : ℕ ↦ r₁ * ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 r₁) := by
        simpa [mul_div_assoc] using tendsto_const_nhds.mul hrat
      have hbase : Tendsto (fun k : ℕ ↦ 1 + 2 * r / (r₁ * ((k : ℝ) + 1) / ((k : ℝ) + 2)))
          atTop (𝓝 (1 + 2 * r / r₁)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div hden hr₁.ne')
      simpa [add_comm] using hbase.pow (Module.finrank ℝ Y)
    exact ge_of_tendsto htend (Eventually.of_forall hseq)
  let Kset : Set ℕ := {k : ℕ | ∃ s : Finset Y, (s : Set Y) ⊆ Metric.closedBall 0 r ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r₁ ≤ dist x y) ∧ s.card = k}
  have hK_ne : Kset.Nonempty :=
    ⟨0, ∅, by simp, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx), rfl⟩
  have hK_bdd : BddAbove Kset := ⟨Nat.ceil ((2 * r / r₁ + 1) ^ Module.finrank ℝ Y), by
    rintro k ⟨s, hs_sub, hs_sep, rfl⟩
    exact Nat.le_ceil _ |>.trans' (Nat.cast_le.1 (by
      exact_mod_cast (hcard_bd s hs_sub hs_sep).trans (Nat.le_ceil _)))⟩
  obtain ⟨C, hC_sub, hC_sep, hC_card⟩ := Nat.sSup_mem hK_ne hK_bdd
  refine ⟨C, hC_sub, fun y hy ↦ ?_, hcard_bd C hC_sub hC_sep⟩
  by_contra hnot
  simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop, not_exists, not_and, not_lt] at hnot
  have hy_notin : y ∉ C := fun hyC ↦ by linarith [hnot y hyC, dist_self y]
  have hmem_succ : (insert y C).card ∈ Kset := by
    refine ⟨insert y C, ?_, ?_, rfl⟩
    · intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hzC
      · exact hy
      · exact hC_sub hzC
    · intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with rfl | haC <;>
        rcases Finset.mem_insert.1 hb with rfl | hbC
      · exact absurd rfl hab
      · exact hnot b hbC
      · rw [dist_comm]; exact hnot a haC
      · exact hC_sep a haC b hbC hab
  have hle := le_csSup hK_bdd hmem_succ
  rw [Finset.card_insert_of_notMem hy_notin, hC_card] at hle
  omega

/-- Pointwise supremum bound `‖f‖_{L^{∞, ∞}(C_{R, S})} ≤ D ‖f‖_{L^{p, q}(C_{R, S})}` for
every `f ∈ V^*(R, S, δ)` (`δ < 1`), with `D = (sup_{C_{R, S}} ‖K(z, ·)‖_{L^{p', q'}}) / (1 - δ)`. -/
theorem lemma3_3_repaired {n : ℕ}
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β : ℝ} (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) {R S₀ δ : ℝ} (hδ : δ < 1) {f : (Fin n → ℝ) × ℝ → ℝ}
    (hf : f ∈ concentratedSet n K p q R S₀ δ) :
    mixedCubeNorm n R S₀ f ∞ ∞ ≤
      (sSup ((fun z ↦ mixedFunNorm n (K z) (conjExp p) (conjExp q)) '' cube n R S₀) /
        (1 - δ)) * mixedCubeNorm n R S₀ f p q := by
  have hδpos : 0 < 1 - δ := sub_pos.2 hδ
  obtain ⟨M, hM, hKz⟩ := (sup_kernel_mixedNorm_lt_top hp hq hdec hreg).1
  have hK_bdd :
      BddAbove ((fun z ↦ mixedFunNorm n (K z) (conjExp p) (conjExp q)) '' cube n R S₀) :=
    ⟨M.toReal, by
      rintro _ ⟨z, _, rfl⟩
      dsimp only
      rw [mixedFunNorm_def, mixedLpNorm_def, ← eMixedFunNorm_def]
      exact ENNReal.toReal_mono hM.ne (hKz z).2⟩
  set k_local : ℝ :=
    sSup ((fun z ↦ mixedFunNorm n (K z) (conjExp p) (conjExp q)) '' cube n R S₀)
  have hk_nn : 0 ≤ k_local := by
    by_cases hne :
        ((fun z ↦ mixedFunNorm n (K z) (conjExp p) (conjExp q)) '' cube n R S₀).Nonempty
    · obtain ⟨_, ⟨z, hz, rfl⟩⟩ := hne
      exact le_trans (mixedFunNorm_nonneg _ _ _ _) (le_csSup hK_bdd ⟨z, hz, rfl⟩)
    · dsimp only [k_local]
      rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
  have hf_le_full : mixedFunNorm n f p q ≤ mixedCubeNorm n R S₀ f p q / (1 - δ) :=
    (le_div_iff₀' hδpos).2 ((mem_concentratedSet_iff n K p q R S₀ δ).1 hf).2
  have hfV : f ∈ reproducingSubspace n K p q :=
    ((mem_concentratedSet_iff n K p q R S₀ δ).1 hf).1
  have hpt (z : Pt n) (hz : z ∈ cube n R S₀) :
      |f z| ≤ (k_local / (1 - δ)) * mixedCubeNorm n R S₀ f p q := by
    rw [← hfV.2 z, integralOp_def]
    have hpair := @abs_integral_mul_le_mixedLpNorm_mul (Fin n → ℝ) ℝ _ _ volume volume _ _
      (conjExp p) p (conjExp q) q (holderConjugate_conjExp hp).symm
      (holderConjugate_conjExp hq).symm (K z) f
      ((memMixedFun_iff _ _ _ _).1 (hKz z).1) ((memMixedFun_iff _ _ _ _).1 hfV.1)
    rw [← mixedFunNorm_def (f := K z), ← mixedFunNorm_def (f := f)] at hpair
    have hKz_le : mixedFunNorm n (K z) (conjExp p) (conjExp q) ≤ k_local :=
      le_csSup hK_bdd ⟨z, hz, rfl⟩
    calc |∫ w, K z w * f w ∂measR n|
        ≤ mixedFunNorm n (K z) (conjExp p) (conjExp q) * mixedFunNorm n f p q := hpair
      _ ≤ k_local * (mixedCubeNorm n R S₀ f p q / (1 - δ)) :=
          mul_le_mul hKz_le hf_le_full (mixedFunNorm_nonneg _ _ _ _) hk_nn
      _ = (k_local / (1 - δ)) * mixedCubeNorm n R S₀ f p q := by ring
  exact eMixedCubeNorm_le_of_bound ((memMixedFun_iff _ _ _ _).1 hfV.1).1
    (mul_nonneg (div_nonneg hk_nn hδpos.le) (mixedCubeNorm_nonneg _ _ _ _ _ _)) hpt

private noncomputable def toBcfOnCube {n : ℕ} {R S₀ : ℝ}
    (f : Pt n → ℝ) (hf : Continuous f) : (cube n R S₀) →ᵇ ℝ :=
  let : CompactSpace (cube n R S₀) := isCompact_iff_compactSpace.1 (isCompact_cube n R S₀)
  BoundedContinuousFunction.mkOfCompact
    ⟨fun z ↦ f z.1, continuousOn_iff_continuous_domRestrict.1 hf.continuousOn⟩

/-- The normalized concentrated set `V(R, S, δ)` is totally bounded in the space
`BoundedContinuousFunction (cube n R S) ℝ` under the uniform `L^{∞, ∞}(C_{R, S})` norm. -/
theorem lemma3_4_totallyBounded {n : ℕ} (hn : 0 < n)
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {c α β : ℝ} (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K p q) (R S₀ δ : ℝ)
    (hR : 0 ≤ R) (hS₀ : 0 ≤ S₀) :
    TotallyBounded {g : (cube n R S₀) →ᵇ ℝ |
      ∃ f ∈ unitConcentratedSet n K p q R S₀ δ, ∀ z : cube n R S₀, g z = f z.1} := by
  have : CompactSpace (cube n R S₀) := isCompact_iff_compactSpace.1 (isCompact_cube n R S₀)
  obtain ⟨M_unif, _, hUnif⟩ := abs_integralOp_le_uniform hp hq hdec hreg
  let A : Set ((cube n R S₀) →ᵇ ℝ) :=
    {g | ∃ f ∈ unitConcentratedSet n K p q R S₀ δ, ∀ z : cube n R S₀, g z = f z.1}
  have hin : ∀ g ∈ A, ∀ z : cube n R S₀, g z ∈ Set.Icc (-M_unif) M_unif := by
    rintro g ⟨f, hf, hgf⟩ z
    have hV : f ∈ reproducingSubspace n K p q :=
      ((mem_concentratedSet_iff n K p q R S₀ δ).1
        ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf).1).1
    have h1 : mixedFunNorm n f p q = 1 :=
      ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf).2
    have hbd : |f z.1| ≤ M_unif := by
      rw [← hV.2 z.1]
      simpa [h1] using hUnif f hV.1 z.1
    rw [hgf z]
    exact abs_le.1 hbd
  have hequi := equicontinuous_reproducingSubspace_ball hn hp hq hptop hqtop hsym hdec hreg hIdem
    R S₀ 1 hR hS₀ zero_le_one
  have hequiA : Equicontinuous (fun (g : A) (z : cube n R S₀) ↦ g.1 z) := by
    rw [Equicontinuous] at hequi ⊢
    simp_rw [Metric.equicontinuousAt_iff] at hequi ⊢
    intro z₀ δ' hδ'
    obtain ⟨ε, hε, hbd⟩ := hequi z₀ δ' hδ'
    refine ⟨ε, hε, fun z₁ hz₁ ⟨g, f, hf, hgf⟩ ↦ ?_⟩
    have hV : f ∈ reproducingSubspace n K p q :=
      ((mem_concentratedSet_iff n K p q R S₀ δ).1
        ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf).1).1
    have h1 : mixedFunNorm n f p q = 1 :=
      ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf).2
    simpa only [hgf] using hbd z₁ hz₁ ⟨f, hV, h1.le⟩
  have hcomp := BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M_unif) M_unif)
    isCompact_Icc A (fun g z hg ↦ hin g hg z) hequiA
  exact hcomp.totallyBounded.subset subset_closure

/-- Finite `ε`-net formulation of total boundedness for `V(R, S, δ)` in `L^{∞, ∞}(C_{R, S})`. -/
theorem lemma3_4_totallyBounded_mixedCubeNorm {n : ℕ} (hn : 0 < n)
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {c α β : ℝ} (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K p q) (R S₀ δ : ℝ)
    (hR : 0 ≤ R) (hS₀ : 0 ≤ S₀) :
    ∀ ε > 0, ∃ A : Finset ((Fin n → ℝ) × ℝ → ℝ),
      (A : Set ((Fin n → ℝ) × ℝ → ℝ)) ⊆ unitConcentratedSet n K p q R S₀ δ ∧
      ∀ f ∈ unitConcentratedSet n K p q R S₀ δ, ∃ g ∈ A,
        (∀ z ∈ cube n R S₀, |f z - g z| < ε) ∧ mixedCubeNorm n R S₀ (f - g) ∞ ∞ < ε := by
  classical
  intro ε hε
  let Bset : Set ((cube n R S₀) →ᵇ ℝ) :=
    {g | ∃ f ∈ unitConcentratedSet n K p q R S₀ δ, ∀ z : cube n R S₀, g z = f z.1}
  have htb := lemma3_4_totallyBounded hn hp hq hptop hqtop hsym hdec hreg hIdem R S₀ δ hR hS₀
  rw [Metric.totallyBounded_iff] at htb
  obtain ⟨t, ht_fin, ht_cov⟩ := htb (ε / 2) (half_pos hε)
  have hpick : ∀ b ∈ t, ∀ _hb : (Metric.ball b (ε / 2) ∩ Bset).Nonempty,
      ∃ f ∈ unitConcentratedSet n K p q R S₀ δ,
        ∀ z : cube n R S₀, dist (f z.1) (b z) < ε / 2 := by
    intro b _ ⟨g, hdist, ⟨f, hf, hgf⟩⟩
    refine ⟨f, hf, fun z ↦ ?_⟩
    rw [← hgf z]
    exact (BoundedContinuousFunction.dist_coe_le_dist z).trans_lt hdist
  let t_ne := ht_fin.toFinset.filter fun b ↦ (Metric.ball b (ε / 2) ∩ Bset).Nonempty
  choose pick hpick_mem hpick_dist using fun b : {b // b ∈ t_ne} ↦
    hpick b.1 (ht_fin.mem_toFinset.1 (Finset.mem_filter.1 b.2).1) (Finset.mem_filter.1 b.2).2
  let A : Finset (Pt n → ℝ) := (Finset.univ : Finset {b // b ∈ t_ne}).image pick
  refine ⟨A, ?_, fun f hf ↦ ?_⟩
  · intro g hg
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hg
    exact hpick_mem b
  · have hfV : f ∈ reproducingSubspace n K p q :=
      ((mem_concentratedSet_iff n K p q R S₀ δ).1
        ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf).1).1
    have hf_cont :=
      continuous_of_mem_reproducingSubspace hn hp hq hptop hqtop hsym hdec hreg hIdem hfV
    let gf : (cube n R S₀) →ᵇ ℝ := toBcfOnCube f hf_cont
    have hgf_mem : gf ∈ Bset := ⟨f, hf, fun _ ↦ rfl⟩
    obtain ⟨b, hb_t, hb_ball⟩ := Set.mem_iUnion₂.1 (ht_cov hgf_mem)
    have hb_ne : b ∈ t_ne := Finset.mem_filter.2
      ⟨ht_fin.mem_toFinset.2 hb_t, ⟨gf, hb_ball, hgf_mem⟩⟩
    let b' : {b // b ∈ t_ne} := ⟨b, hb_ne⟩
    have hpt_le : ∀ z ∈ cube n R S₀, |f z - pick b' z| < ε := fun z hz ↦ by
      have h1 : |f z - b ⟨z, hz⟩| < ε / 2 := by
        have hd := (BoundedContinuousFunction.dist_coe_le_dist ⟨z, hz⟩).trans_lt hb_ball
        rw [Real.dist_eq] at hd
        change |f z - b ⟨z, hz⟩| < ε / 2 at hd
        exact hd
      have h2 : |pick b' z - b ⟨z, hz⟩| < ε / 2 := hpick_dist b' ⟨z, hz⟩
      linarith [abs_sub_le (f z) (b ⟨z, hz⟩) (pick b' z), abs_sub_comm (b ⟨z, hz⟩) (pick b' z)]
    refine ⟨pick b', Finset.mem_image_of_mem _ (Finset.mem_univ _), hpt_le, ?_⟩
    have hgV : pick b' ∈ reproducingSubspace n K p q :=
      ((mem_concentratedSet_iff n K p q R S₀ δ).1
        ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 (hpick_mem b')).1).1
    have hg_cont := continuous_of_mem_reproducingSubspace hn hp hq hptop hqtop hsym hdec hreg
      hIdem hgV
    have hne_cube : (cube n R S₀).Nonempty := ⟨(0, 0), by
      rw [mem_cube_iff, mem_boxSpace_iff, mem_boxTime_iff]
      exact ⟨fun _ ↦ ⟨by simp; linarith, by simp; linarith⟩,
        ⟨by simp; linarith, by simp; linarith⟩⟩⟩
    obtain ⟨z₀, hz₀, hz₀_max⟩ :=
      (isCompact_cube n R S₀).exists_isMaxOn hne_cube (hf_cont.sub hg_cont).abs.continuousOn
    have hnorm_le := eMixedCubeNorm_le_of_bound (hf_cont.sub hg_cont).aestronglyMeasurable
      (abs_nonneg (f z₀ - pick b' z₀)) (fun z hz ↦ hz₀_max hz)
    exact hnorm_le.trans_lt (hpt_le z₀ hz₀)

private lemma pos_of_mem_unitConcentratedSet {n : ℕ} (hn : 0 < n) {K : Pt n → Pt n → ℝ}
    {p q : ℝ≥0∞} {R S₀ δ : ℝ} (hR : 0 ≤ R) (hS₀ : 0 ≤ S₀) (hδ : δ < 1) {f : Pt n → ℝ}
    (hf : f ∈ unitConcentratedSet n K p q R S₀ δ) :
    0 < R ∧ 0 < S₀ := by
  have h1 : mixedFunNorm n f p q = 1 :=
    ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf).2
  have hconc : (1 - δ) * 1 ≤ mixedCubeNorm n R S₀ f p q := by
    simpa [h1] using ((mem_concentratedSet_iff n K p q R S₀ δ).1
      ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf).1).2
  have hpos : 0 < mixedCubeNorm n R S₀ f p q := lt_of_lt_of_le (by linarith) hconc
  constructor
  · by_contra! hR0
    have hReq : R = 0 := le_antisymm hR0 hR
    have hvol : (volume : Measure (Fin n → ℝ)) (boxSpace n R) = 0 := by
      simp [hReq, hn.ne']
    have hm : (volume.restrict (boxSpace n R)) = 0 := Measure.restrict_eq_zero.2 hvol
    have hzero : mixedCubeNorm n R S₀ f p q = 0 := by
      rw [mixedCubeNorm_def, hm, mixedLpNorm_measure_zero_left]
    linarith
  · by_contra! hS0
    have hSeq : S₀ = 0 := le_antisymm hS0 hS₀
    have hvol : (volume : Measure ℝ) (boxTime S₀) = 0 := by simp [hSeq]
    have hm : (volume.restrict (boxTime S₀)) = 0 := Measure.restrict_eq_zero.2 hvol
    have hzero : mixedCubeNorm n R S₀ f p q = 0 := by
      rw [mixedCubeNorm_def, hm, mixedLpNorm_measure_zero_right]
    linarith

/-- Monotonicity of mixed norms under restriction to a cube `C_{R, S}`. -/
theorem mixedCubeNorm_le_mixedFunNorm {n : ℕ} {R S₀ : ℝ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {p q : ℝ≥0∞} (hf : MemMixedFun n f p q) :
    mixedCubeNorm n R S₀ f p q ≤ mixedFunNorm n f p q := by
  rw [mixedCubeNorm_def, mixedLpNorm_def, ← eMixedCubeNorm_def, eMixedCubeNorm_def,
    mixedFunNorm_def, mixedLpNorm_def, ← eMixedFunNorm_def, eMixedFunNorm_def]
  have hfm : AEStronglyMeasurable f
      ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))) :=
    ((memMixedFun_iff _ _ _ _).1 hf).1.mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  refine ENNReal.toReal_mono ((memMixedFun_iff _ _ _ _).1 hf).2.ne ?_
  exact eMixedLpNorm_mono_measure hfm Measure.restrict_le_self Measure.restrict_le_self p q

private lemma card_cube_grid_le {n : ℕ} {x : (Fin n → ℤ) → (Fin n → ℝ)} {y : ℤ → ℝ}
    (hdens : 1 ≤ gridDensity n x y) {N : ℝ} (hN : 0 ≤ N) {T : Finset (Idx n)}
    (hT : ∀ idx ∈ T, (x idx.1, y idx.2) ∈ cube n N N) :
    (T.card : ℝ) ≤ (N + 2) ^ (n + 1) * gridDensity n x y := by
  let a : ℤ := ⌊-N / 2 + 1 / 2⌋
  let b : ℤ := ⌊N / 2 + 1 / 2⌋
  have hIcc_card : ((Finset.Icc a b).card : ℝ) ≤ N + 2 := by
    rw [Int.card_Icc]
    have hnat : ((b + 1 - a).toNat : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by
        have hab_int : a ≤ b := Int.floor_mono (by linarith)
        omega)
    rw [hnat]
    have hb : (b : ℝ) ≤ N / 2 + 1 / 2 := Int.floor_le _
    have ha : -N / 2 + 1 / 2 - 1 < (a : ℝ) := by
      linarith [Int.lt_floor_add_one (-N / 2 + 1 / 2)]
    push_cast
    linarith
  let K_N : Finset (Idx n) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc a b) ×ˢ Finset.Icc a b
  have hK_card : (K_N.card : ℝ) ≤ (N + 2) ^ (n + 1) := by
    have heq : K_N.card = (Finset.Icc a b).card ^ (n + 1) := by
      simp [K_N, Fintype.card_piFinset, pow_succ]
    rw [heq, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hIcc_card (n + 1)
  let D_en : ℝ≥0∞ := ⨆ k : Idx n, ∑' p : Idx n,
    (Metric.closedBall (fun i ↦ (k.1 i : ℝ), (k.2 : ℝ)) (1 / 2 : ℝ)).indicator
      (fun _ ↦ (1 : ℝ≥0∞)) (x p.1, y p.2)
  have hD_eq : gridDensity n x y = D_en.toReal := rfl
  have hD_ne : D_en ≠ ∞ := fun htop ↦ by
    have h0 : gridDensity n x y = 0 := by simp [hD_eq, htop]
    linarith
  have hcenter (idx : Idx n) (hidx : idx ∈ T) :
      ∃ k ∈ K_N, (x idx.1, y idx.2) ∈
        Metric.closedBall (fun i ↦ (k.1 i : ℝ), (k.2 : ℝ)) (1 / 2 : ℝ) := by
    let k : Idx n := (fun r ↦ ⌊x idx.1 r + 1 / 2⌋, ⌊y idx.2 + 1 / 2⌋)
    have hmem := hT idx hidx
    rw [mem_cube_iff, mem_boxSpace_iff, mem_boxTime_iff] at hmem
    refine ⟨k, Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun r ↦ Finset.mem_Icc.2 ?_,
      Finset.mem_Icc.2 ?_⟩, ?_⟩
    · have hr := hmem.1 r
      exact ⟨Int.floor_mono (by linarith [hr.1]), Int.floor_mono (by linarith [hr.2])⟩
    · exact ⟨Int.floor_mono (by linarith [hmem.2.1]), Int.floor_mono (by linarith [hmem.2.2])⟩
    · rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_pi_le_iff (by norm_num)]
      refine ⟨fun r ↦ ?_, ?_⟩
      · rw [Real.dist_eq, abs_le]
        have h1 : (⌊x idx.1 r + 1 / 2⌋ : ℝ) ≤ x idx.1 r + 1 / 2 := Int.floor_le _
        have h2 : x idx.1 r + 1 / 2 < (⌊x idx.1 r + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        exact ⟨by linarith, by linarith⟩
      · rw [Real.dist_eq, abs_le]
        have h1 : (⌊y idx.2 + 1 / 2⌋ : ℝ) ≤ y idx.2 + 1 / 2 := Int.floor_le _
        have h2 : y idx.2 + 1 / 2 < (⌊y idx.2 + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        exact ⟨by linarith, by linarith⟩
  have hcard_en : (T.card : ℝ≥0∞) ≤ (K_N.card : ℝ≥0∞) * D_en := by
    calc (T.card : ℝ≥0∞) = ∑ _idx ∈ T, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ idx ∈ T, ∑ k ∈ K_N,
            (Metric.closedBall (fun i ↦ (k.1 i : ℝ), (k.2 : ℝ)) (1 / 2 : ℝ)).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) (x idx.1, y idx.2) := by
          refine Finset.sum_le_sum fun idx hidx ↦ ?_
          obtain ⟨k, hk, hball⟩ := hcenter idx hidx
          let g : Idx n → ℝ≥0∞ := fun k' ↦
            (Metric.closedBall (fun i ↦ (k'.1 i : ℝ), (k'.2 : ℝ)) (1 / 2 : ℝ)).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) (x idx.1, y idx.2)
          calc (1 : ℝ≥0∞) = g k := (Set.indicator_of_mem hball (fun _ ↦ (1 : ℝ≥0∞))).symm
            _ ≤ ∑ k' ∈ K_N, g k' := Finset.single_le_sum (f := g) (fun _ _ ↦ bot_le) hk
      _ = ∑ k ∈ K_N, ∑ idx ∈ T,
            (Metric.closedBall (fun i ↦ (k.1 i : ℝ), (k.2 : ℝ)) (1 / 2 : ℝ)).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) (x idx.1, y idx.2) := Finset.sum_comm
      _ ≤ ∑ k ∈ K_N, ∑' p : Idx n,
            (Metric.closedBall (fun i ↦ (k.1 i : ℝ), (k.2 : ℝ)) (1 / 2 : ℝ)).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) (x p.1, y p.2) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact (CompleteLattice.summable.sum_le_tsum T (fun _ _ ↦ bot_le))
      _ ≤ ∑ _k ∈ K_N, D_en := Finset.sum_le_sum fun k _ ↦ le_iSup (fun k' : Idx n ↦
          ∑' p : Idx n, (Metric.closedBall (fun i ↦ (k'.1 i : ℝ), (k'.2 : ℝ))
            (1 / 2 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x p.1, y p.2)) k
      _ = (K_N.card : ℝ≥0∞) * D_en := by simp
  have hcard_r := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top K_N.card) hD_ne)
    hcard_en
  rw [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← hD_eq] at hcard_r
  exact hcard_r.trans (mul_le_mul_of_nonneg_right hK_card (by linarith))

/-- Explicit internal `ε`-covering number bound for `V(R, S, δ)` in `L^{∞, ∞}(C_{R, S})` via
finite-dimensional approximation `V_N`. The constants `C₀, C₁, k` depend only on `n, p, q, K`
(not on `R, S, ε`). -/
theorem remark3_5_covering_bound {n : ℕ} (hn : 0 < n)
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {c α β : ℝ} (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K p q) {δ : ℝ} (hδ : δ < 1) :
    ∃ C₀ C₁ k : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 ≤ k ∧
      (∀ z, mixedFunNorm n (K z) (conjExp p) (conjExp q) ≤ k) ∧
      ∀ R S₀ : ℝ, 0 ≤ R → 0 ≤ S₀ →
        let D := sSup ((fun z ↦ mixedFunNorm n (K z) (conjExp p) (conjExp q)) '' cube n R S₀) /
          (1 - δ)
        D ≤ k / (1 - δ) ∧
        (∀ f ∈ unitConcentratedSet n K p q R S₀ δ,
          (∀ z ∈ cube n R S₀, |f z| ≤ D) ∧ mixedCubeNorm n R S₀ f ∞ ∞ ≤ D) ∧
        ∀ ε > 0, ∃ A : Finset ((Fin n → ℝ) × ℝ → ℝ),
          (A : Set ((Fin n → ℝ) × ℝ → ℝ)) ⊆ unitConcentratedSet n K p q R S₀ δ ∧
          (∀ f ∈ unitConcentratedSet n K p q R S₀ δ, ∃ g ∈ A,
            (∀ z ∈ cube n R S₀, |f z - g z| ≤ ε) ∧ mixedCubeNorm n R S₀ (f - g) ∞ ∞ ≤ ε) ∧
          (A.card : ℝ) ≤ Real.exp (C₀ * ((R + S₀ + 2) ^ (n + 1) +
            C₁ * ε ^ (-((n + 1 : ℝ) / (n + 2 : ℝ)))) * Real.log (max 1 (8 * D / ε))) := by
  classical
  obtain ⟨η, x, y, ψ, _, _, S, M₀, hη, _, _, _, hdens, hS, _, _, _, _, hM₀, _, hlin⟩ :=
    lemma3_1_sup_linear hn hp hq hptop hqtop hsym hdec hreg hIdem
  obtain ⟨M_ker, hM_ker, hKz⟩ := (sup_kernel_mixedNorm_lt_top hp hq hdec hreg).1
  set k : ℝ := M_ker.toReal
  have hk_nn : 0 ≤ k := ENNReal.toReal_nonneg
  have hKz_le (z : Pt n) : mixedFunNorm n (K z) (conjExp p) (conjExp q) ≤ k := by
    rw [mixedFunNorm_def, mixedLpNorm_def, ← eMixedFunNorm_def]
    exact ENNReal.toReal_mono hM_ker.ne (hKz z).2
  set C₀ : ℝ := (4 : ℝ) ^ (n + 1) * gridDensity n x y
  set C₁ : ℝ := (2 * (16 * M₀) ^ (1 / (n + 2 : ℝ))) ^ (n + 1)
  have hC₀ : 0 < C₀ := by positivity
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨C₀, C₁, k, hC₀, hC₁, hk_nn, hKz_le, fun R S₀ hR hS₀ ↦ ?_⟩
  have hδpos : 0 < 1 - δ := sub_pos.2 hδ
  set D := sSup ((fun z ↦ mixedFunNorm n (K z) (conjExp p) (conjExp q)) '' cube n R S₀) /
    (1 - δ)
  have hD_le : D ≤ k / (1 - δ) := by
    refine div_le_div_of_nonneg_right ?_ hδpos.le
    by_cases hne :
        ((fun z ↦ mixedFunNorm n (K z) (conjExp p) (conjExp q)) '' cube n R S₀).Nonempty
    · exact csSup_le hne (by rintro _ ⟨z, _, rfl⟩; exact hKz_le z)
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
      exact hk_nn
  have hV_bd : ∀ f ∈ unitConcentratedSet n K p q R S₀ δ,
      (∀ z ∈ cube n R S₀, |f z| ≤ D) ∧ mixedCubeNorm n R S₀ f ∞ ∞ ≤ D := by
    intro f hf
    have hconc := ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf).1
    have hfV := ((mem_concentratedSet_iff n K p q R S₀ δ).1 hconc).1
    have h1 := ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf).2
    have hcube_le := lemma3_3_repaired hp hq hdec hreg hδ hconc
    have hmix_le : mixedCubeNorm n R S₀ f p q ≤ 1 := by
      simpa [h1] using mixedCubeNorm_le_mixedFunNorm hfV.1
    have hD_nn : 0 ≤ D := div_nonneg (by
      by_cases hne :
          ((fun z ↦ mixedFunNorm n (K z) (conjExp p) (conjExp q)) '' cube n R S₀).Nonempty
      · obtain ⟨_, ⟨z, hz, rfl⟩⟩ := hne
        exact le_trans (mixedFunNorm_nonneg _ _ _ _)
          (le_csSup ⟨k, by rintro _ ⟨w, _, rfl⟩; exact hKz_le w⟩ ⟨z, hz, rfl⟩)
      · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]) hδpos.le
    have htop_le : mixedCubeNorm n R S₀ f ∞ ∞ ≤ D :=
      hcube_le.trans (mul_le_of_le_one_right hD_nn hmix_le)
    obtain ⟨hRpos, hSpos⟩ := pos_of_mem_unitConcentratedSet hn hR hS₀ hδ hf
    have hf_cont := continuous_of_mem_reproducingSubspace hn hp hq hptop hqtop hsym hdec hreg
      hIdem hfV
    have hsup_eq := mixedCubeNorm_top_top_eq_sSup hRpos hSpos hf_cont
    have him_bdd : BddAbove ((fun z ↦ |f z|) '' cube n R S₀) :=
      ((isCompact_cube n R S₀).image hf_cont.abs).bddAbove
    refine ⟨fun z hz ↦ ?_, htop_le⟩
    exact (le_csSup him_bdd ⟨z, hz, rfl⟩).trans (hsup_eq ▸ htop_le)
  refine ⟨hD_le, hV_bd, fun ε hε ↦ ?_⟩
  by_cases hVne : (unitConcentratedSet n K p q R S₀ δ).Nonempty
  · obtain ⟨f₀, hf₀⟩ := hVne
    have hD_pos : 0 < D := by
      have hD_nn : 0 ≤ D := le_trans (abs_nonneg (f₀ (0, 0))) ((hV_bd f₀ hf₀).1 (0, 0) (by
        rw [mem_cube_iff, mem_boxSpace_iff, mem_boxTime_iff]
        exact ⟨fun _ ↦ ⟨by simp; linarith, by simp; linarith⟩,
          ⟨by simp; linarith, by simp; linarith⟩⟩))
      refine lt_of_le_of_ne hD_nn fun hD0 ↦ ?_
      have h0 : ∀ z ∈ cube n R S₀, f₀ z = 0 := fun z hz ↦
        abs_nonpos_iff.1 ((hV_bd f₀ hf₀).1 z hz |>.trans (by linarith))
      have hm0 : mixedCubeNorm n R S₀ f₀ p q = 0 := by
        have h := mixedCubeNorm_le_vol_mul_top (p := p) (q := q) hR hS₀
          ((memMixedFun_iff _ _ _ _).1
            ((mem_concentratedSet_iff n K p q R S₀ δ).1
              ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf₀).1).1.1).1
          le_rfl (fun z hz ↦ by rw [h0 z hz, abs_zero])
        rw [zero_mul, zero_mul] at h
        exact le_antisymm h (mixedCubeNorm_nonneg _ _ _ _ _ _)
      have hconc := ((mem_concentratedSet_iff n K p q R S₀ δ).1
        ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf₀).1).2
      rw [((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf₀).2, mul_one, hm0] at hconc
      linarith
    have hexp_nn : 0 ≤ C₀ * ((R + S₀ + 2) ^ (n + 1) +
        C₁ * ε ^ (-((n + 1 : ℝ) / (n + 2 : ℝ)))) * Real.log (max 1 (8 * D / ε)) :=
      mul_nonneg (mul_nonneg hC₀.le (by positivity))
        (Real.log_nonneg (le_max_left 1 (8 * D / ε)))
    by_cases hbig : 2 * D ≤ ε
    · refine ⟨{f₀}, by simp [hf₀], fun f hf ↦ ?_, by
        simpa using Real.one_le_exp hexp_nn⟩
      refine ⟨f₀, Finset.mem_singleton_self f₀, fun z hz ↦ ?_, ?_⟩
      · have h1 := (hV_bd f hf).1 z hz
        have h2 := (hV_bd f₀ hf₀).1 z hz
        have htri := abs_sub_le (f z) 0 (f₀ z)
        rw [sub_zero, zero_sub, abs_neg] at htri
        linarith
      · have hmeas := (((memMixedFun_iff _ _ _ _).1
          ((mem_concentratedSet_iff n K p q R S₀ δ).1
            ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf).1).1.1).1).sub
          (((memMixedFun_iff _ _ _ _).1
            ((mem_concentratedSet_iff n K p q R S₀ δ).1
              ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf₀).1).1.1).1)
        exact eMixedCubeNorm_le_of_bound hmeas hε.le fun z hz ↦ by
          change |f z - f₀ z| ≤ ε
          have h1 := (hV_bd f hf).1 z hz
          have h2 := (hV_bd f₀ hf₀).1 z hz
          have htri := abs_sub_le (f z) 0 (f₀ z)
          rw [sub_zero, zero_sub, abs_neg] at htri
          linarith
    · push Not at hbig
      have hmax_eq : max 1 (8 * D / ε) = 8 * D / ε :=
        max_eq_right (by rw [le_div_iff₀ hε]; linarith)
      have hlog_pos : 0 < Real.log (8 * D / ε) :=
        Real.log_pos (by rw [one_lt_div hε]; linarith)
      set N : ℝ := R + S₀ + 2 + 2 * (16 * M₀ / ε) ^ (1 / (n + 2 : ℝ))
      have hN_ge2 : 2 ≤ N := by
        have : 0 ≤ 2 * (16 * M₀ / ε) ^ (1 / (n + 2 : ℝ)) := by positivity
        dsimp only [N]; linarith
      set U : ℝ := (N - R - S₀) / 2 - 1 / (n : ℝ)
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
      have h1n : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
      have hU_ge : (16 * M₀ / ε) ^ (1 / (n + 2 : ℝ)) ≤ U := by
        dsimp only [U, N]; linarith
      have hU_pos : 0 < U := lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) hU_ge
      have herr_le : M₀ * U ^ (-(n + 2 : ℝ)) ≤ ε / 16 := by
        have hn2 : (0 : ℝ) < n + 2 := by positivity
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hU_ge hn2.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hn2.ne', Real.rpow_one] at hpow
        rw [Real.rpow_neg hU_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hU_pos _)]
        rw [div_le_iff₀ hε] at hpow
        linarith
      have hS_card : ((S N).card : ℝ) ≤ C₀ * ((R + S₀ + 2) ^ (n + 1) +
          C₁ * ε ^ (-((n + 1 : ℝ) / (n + 2 : ℝ)))) := by
        have h1 := card_cube_grid_le hdens (by linarith : 0 ≤ N)
          (fun idx hidx ↦ (hS N idx).1 hidx)
        set a : ℝ := R + S₀ + 2
        set b : ℝ := 2 * (16 * M₀ / ε) ^ (1 / (n + 2 : ℝ))
        have ha : 0 ≤ a := by positivity
        have hb : 0 ≤ b := by positivity
        have hN2 : N + 2 ≤ 4 * max a b := by
          calc N + 2 ≤ 2 * N := by linarith
            _ = 2 * (a + b) := rfl
            _ ≤ 2 * (2 * max a b) := by linarith [le_max_left a b, le_max_right a b]
            _ = 4 * max a b := by ring
        have hpow_le : (N + 2) ^ (n + 1) ≤ 4 ^ (n + 1) * (a ^ (n + 1) + b ^ (n + 1)) := by
          calc (N + 2) ^ (n + 1) ≤ (4 * max a b) ^ (n + 1) :=
                pow_le_pow_left₀ (by linarith) hN2 (n + 1)
            _ = 4 ^ (n + 1) * (max a b) ^ (n + 1) := mul_pow _ _ _
            _ ≤ 4 ^ (n + 1) * (a ^ (n + 1) + b ^ (n + 1)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rcases le_total a b with hab | hba
                · rw [max_eq_right hab]; exact le_add_of_nonneg_left (pow_nonneg ha _)
                · rw [max_eq_left hba]; exact le_add_of_nonneg_right (pow_nonneg hb _)
        have hb_pow : b ^ (n + 1) = C₁ * ε ^ (-((n + 1 : ℝ) / (n + 2 : ℝ))) := by
          dsimp only [b, C₁]
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc, mul_pow]
          congr 1
          rw [← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul (by positivity),
            Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
          congr 1
          push_cast
          ring
        calc ((S N).card : ℝ) ≤ (N + 2) ^ (n + 1) * gridDensity n x y := h1
          _ ≤ (4 ^ (n + 1) * (a ^ (n + 1) + b ^ (n + 1))) * gridDensity n x y :=
              mul_le_mul_of_nonneg_right hpow_le (by linarith)
          _ = C₀ * ((R + S₀ + 2) ^ (n + 1) + C₁ * ε ^ (-((n + 1 : ℝ) / (n + 2 : ℝ)))) := by
              dsimp only [C₀, a]; rw [hb_pow]; ring
      let res : finiteDimSubspace n K p q η N x y →ₗ[ℝ] ((cube n R S₀) →ᵇ ℝ) :=
        { toFun := fun g ↦ toBcfOnCube g.1 (continuous_of_mem_finiteDimSubspace hp hq hsym hdec
            hreg hη g.2)
          map_add' := fun _ _ ↦ by ext z; rfl
          map_smul' := fun _ _ ↦ by ext z; rfl }
      let W : Submodule ℝ ((cube n R S₀) →ᵇ ℝ) := LinearMap.range res
      let T_gens : Finset (Pt n → ℝ) :=
        (S N).image (fun idx ↦ frameAtom n K p q η (x idx.1, y idx.2))
      have hVN_eq :
          finiteDimSubspace n K p q η N x y = Submodule.span ℝ (T_gens : Set (Pt n → ℝ)) := by
        have hVdef : finiteDimSubspace n K p q η N x y = Submodule.span ℝ
            {f : Pt n → ℝ | ∃ i : Fin n → ℤ, ∃ j : ℤ,
              (x i, y j) ∈ cube n N N ∧ f = frameAtom n K p q η (x i, y j)} := rfl
        rw [hVdef]
        congr 1
        ext g
        simp only [Finset.mem_coe, Finset.mem_image, T_gens, hS, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨i, j, hij, rfl⟩
          exact ⟨(i, j), hij, rfl⟩
        · rintro ⟨⟨i, j⟩, hij, rfl⟩
          exact ⟨i, j, hij, rfl⟩
      have hVN_fin : Module.Finite ℝ (finiteDimSubspace n K p q η N x y) := by
        rw [hVN_eq]
        exact FiniteDimensional.span_of_finite ℝ T_gens.finite_toSet
      have hVN_rk : Module.finrank ℝ (finiteDimSubspace n K p q η N x y) ≤ (S N).card := by
        rw [hVN_eq]
        exact (finrank_span_finset_le_card (R := ℝ) T_gens).trans Finset.card_image_le
      have hW_fin : FiniteDimensional ℝ W :=
        LinearMap.finiteDimensional_range res
      have hW_rk : Module.finrank ℝ W ≤ (S N).card :=
        (LinearMap.finrank_range_le res).trans hVN_rk
      obtain ⟨C, _, hC_cov, hC_card⟩ :=
        prop3_2_openBall_covering (Y := W) (r := D + ε / 16) (r₁ := 7 * ε / 16)
          (by positivity) (by positivity)
      have hratio_le : 2 * (D + ε / 16) / (7 * ε / 16) + 1 ≤ 8 * D / ε := by
        have h1 : 1 ≤ 2 * (D / ε) := by simpa [mul_div_assoc] using (one_le_div hε).2 hbig.le
        have h2 : 2 * (D + ε / 16) / (7 * ε / 16) + 1 = (32 / 7) * (D / ε) + 9 / 7 := by
          field_simp; ring
        rw [h2]
        linarith [show 8 * D / ε = 8 * (D / ε) by ring]
      have hC_exp : (C.card : ℝ) ≤ Real.exp (C₀ * ((R + S₀ + 2) ^ (n + 1) +
          C₁ * ε ^ (-((n + 1 : ℝ) / (n + 2 : ℝ)))) * Real.log (max 1 (8 * D / ε))) := by
        have h1 : (C.card : ℝ) ≤ (8 * D / ε) ^ Module.finrank ℝ W :=
          hC_card.trans (pow_le_pow_left₀ (by positivity) hratio_le _)
        have h2 : (8 * D / ε) ^ Module.finrank ℝ W ≤ (8 * D / ε) ^ (S N).card :=
          pow_le_pow_right₀ (by rw [le_div_iff₀ hε]; linarith) hW_rk
        have h3 : (8 * D / ε) ^ (S N).card =
            Real.exp (((S N).card : ℝ) * Real.log (8 * D / ε)) := by
          rw [← Real.rpow_natCast (8 * D / ε) (S N).card, Real.rpow_def_of_pos (by positivity),
            mul_comm]
        rw [hmax_eq]
        refine (h1.trans h2).trans (h3.le.trans (Real.exp_le_exp.2 ?_))
        exact mul_le_mul_of_nonneg_right hS_card hlog_pos.le
      let C_ne := C.filter fun w : W ↦
        ∃ f ∈ unitConcentratedSet n K p q R S₀ δ,
          ∀ z : cube n R S₀, |f z.1 - w.1 z| < ε / 2
      have hpick : ∀ w ∈ C_ne, ∃ f ∈ unitConcentratedSet n K p q R S₀ δ,
          ∀ z : cube n R S₀, |f z.1 - w.1 z| < ε / 2 := fun _ hw ↦ (Finset.mem_filter.1 hw).2
      choose pick hpick_mem hpick_dist using fun w : {w : W // w ∈ C_ne} ↦ hpick w.1 w.2
      let A : Finset (Pt n → ℝ) := (Finset.univ : Finset {w : W // w ∈ C_ne}).image pick
      refine ⟨A, ?_, fun f hf ↦ ?_, ?_⟩
      · intro g hg
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hg
        exact hpick_mem w
      · have hfV := ((mem_concentratedSet_iff n K p q R S₀ δ).1
          ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf).1).1
        have hf1 := ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf).2
        set fN : Pt n → ℝ := fun z ↦ ∑ idx ∈ S N, (∫ w, f w * ψ idx w ∂measR n) *
          frameAtom n K p q η (x idx.1, y idx.2) z
        have hfN_mem : fN ∈ finiteDimSubspace n K p q η N x y :=
          frameAtom_mem_finiteDimSubspace (fun idx hidx ↦ (hS N idx).1 hidx) _
        have htail_f := (hlin R S₀ N hR hS₀ hU_pos f hfV).1
        have herr_f (z : Pt n) (hz : z ∈ cube n R S₀) : |f z - fN z| ≤ ε / 16 := by
          have h := htail_f z hz
          rw [hf1, mul_one] at h
          exact h.trans herr_le
        let gW : W := ⟨res ⟨fN, hfN_mem⟩, ⟨⟨fN, hfN_mem⟩, rfl⟩⟩
        have hgW_ball : gW ∈ Metric.closedBall (0 : W) (D + ε / 16) := by
          rw [Metric.mem_closedBall, Subtype.dist_eq, Submodule.coe_zero, dist_zero_right]
          change ‖res ⟨fN, hfN_mem⟩‖ ≤ D + ε / 16
          rw [BoundedContinuousFunction.norm_le (by positivity)]
          intro z
          have h1 := (hV_bd f hf).1 z.1 z.2
          have h2 : |fN z.1 - f z.1| ≤ ε / 16 := by
            simpa [abs_sub_comm] using herr_f z.1 z.2
          have h3 := abs_sub_le (fN z.1) (f z.1) 0
          rw [sub_zero, sub_zero] at h3
          change |fN z.1| ≤ D + ε / 16
          linarith
        obtain ⟨w, hwC, hw_ball⟩ := Set.mem_iUnion₂.1 (hC_cov hgW_ball)
        have hw_dist (z : cube n R S₀) : |f z.1 - w.1 z| < ε / 2 := by
          have h1 : |f z.1 - fN z.1| ≤ ε / 16 := herr_f z.1 z.2
          have h2 : |fN z.1 - w.1 z| < 7 * ε / 16 := by
            have hd := (BoundedContinuousFunction.dist_coe_le_dist z).trans_lt
              (Metric.mem_ball.1 hw_ball)
            rw [Real.dist_eq] at hd
            change |fN z.1 - w.1 z| < 7 * ε / 16 at hd
            exact hd
          linarith [abs_sub_le (f z.1) (fN z.1) (w.1 z)]
        have hw_ne : w ∈ C_ne := Finset.mem_filter.2 ⟨hwC, ⟨f, hf, hw_dist⟩⟩
        let w' : {w : W // w ∈ C_ne} := ⟨w, hw_ne⟩
        refine ⟨pick w', Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z hz ↦ ?_, ?_⟩
        · have h1 := hw_dist ⟨z, hz⟩
          have h2 := hpick_dist w' ⟨z, hz⟩
          linarith [abs_sub_le (f z) (w.1 ⟨z, hz⟩) (pick w' z),
            abs_sub_comm (w.1 ⟨z, hz⟩) (pick w' z)]
        · have hmeas := ((memMixedFun_iff _ _ _ _).1 hfV.1).1.sub ((memMixedFun_iff _ _ _ _).1
            ((mem_concentratedSet_iff n K p q R S₀ δ).1
              ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 (hpick_mem w')).1).1.1).1
          exact eMixedCubeNorm_le_of_bound hmeas hε.le fun z hz ↦ by
            change |f z - pick w' z| ≤ ε
            have h1 := hw_dist ⟨z, hz⟩
            have h2 := hpick_dist w' ⟨z, hz⟩
            linarith [abs_sub_le (f z) (w.1 ⟨z, hz⟩) (pick w' z),
              abs_sub_comm (w.1 ⟨z, hz⟩) (pick w' z)]
      · have hcard_le : A.card ≤ C.card := by
          calc A.card ≤ (Finset.univ : Finset {w : W // w ∈ C_ne}).card := Finset.card_image_le
            _ = C_ne.card := by simp
            _ ≤ C.card := Finset.card_filter_le _ _
        exact (Nat.cast_le.2 hcard_le).trans hC_exp
  · rw [Set.not_nonempty_iff_eq_empty] at hVne
    refine ⟨∅, by simp, fun f hf ↦ False.elim (by simp [hVne] at hf), ?_⟩
    simpa using (Real.exp_pos _).le

end CoveringAndTotalBoundedness

end Papers.arxiv_2102_08632
