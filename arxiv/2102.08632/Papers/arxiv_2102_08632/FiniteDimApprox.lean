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

public import Papers.arxiv_2102_08632.FrameDecomposition

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Finite-Dimensional Approximation (`V_N`) and Tail Estimates

Uniform pointwise, `L^{∞, ∞}(C_{R, S})`, and `L^{p, q}(C_{R, S})` approximation of functions in
`reproducingSubspace n K p q` by finite-dimensional partial frame sums in `V_N`
(`Random.tex`, Section 3, Lemma 3.1).

## Main declarations

* `Papers.«arxiv-2102.08632».abs_integralOp_le_uniform`: uniform pointwise bound on `integralOp`.
* `Papers.«arxiv-2102.08632».eMixedCubeNorm_le_of_bound`,
  `Papers.«arxiv-2102.08632».mixedCubeNorm_le_vol_mul_top`: `L^{∞, ∞}` and `L^{p, q}` bounds on
  `cube n R S` from uniform pointwise bounds.
* `Papers.«arxiv-2102.08632».frameAtom_mem_finiteDimSubspace`: finite sums of frame atoms inside
  `C_{N, N}` belong to `V_N`.
* `Papers.«arxiv-2102.08632».lemma3_1_sup_linear`,
  `Papers.«arxiv-2102.08632».lemma3_1_sup_repaired`,
  `Papers.«arxiv-2102.08632».lemma3_1_repaired`: finite-dimensional approximation on `C_{R, S}`
  in `L^{∞, ∞}` and `L^{p, q}` with repaired `(M / ε)^{1/(n+2)}` threshold (`Random.tex:179-188`).

## Source correspondence

* Section 3 (`Random.tex:179-283`): Lemma 3.1.

## Formalization notes

* Lemma 3.1 (`Random.tex:179-188`): repaired by adding the missing `1 / (n + 2)` exponent on the
  constant factor and replacing `R^{n/q}` by `R^{n/p}` in the `L^{p, q}` volume factor
  (`lemma3_1_sup_repaired`, `lemma3_1_repaired`).
-/

public section

namespace Papers.arxiv_2102_08632

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

private abbrev Pt (n : ℕ) := (Fin n → ℝ) × ℝ
private abbrev Idx (n : ℕ) := (Fin n → ℤ) × ℤ
private noncomputable abbrev measR (n : ℕ) : Measure (Pt n) :=
  (volume : Measure (Fin n → ℝ)).prod volume

section KernelTailAndLemma3_1

/-- Uniform pointwise bound `|integralOp n K f z| ≤ M₀ * mixedFunNorm n f p q` for decaying
regular kernels. -/
theorem abs_integralOp_le_uniform {n : ℕ} {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β : ℝ} (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ f : ((Fin n → ℝ) × ℝ) → ℝ, MemMixedFun n f p q → ∀ z,
      |integralOp n K f z| ≤ M₀ * mixedFunNorm n f p q := by
  obtain ⟨M, hM, hKz⟩ := (sup_kernel_mixedNorm_lt_top hp hq hdec hreg).1
  refine ⟨M.toReal, ENNReal.toReal_nonneg, fun f hf z ↦ ?_⟩
  rw [integralOp_def]
  have hpair := @abs_integral_mul_le_mixedLpNorm_mul (Fin n → ℝ) ℝ _ _ volume volume _ _
    (conjExp p) p (conjExp q) q (holderConjugate_conjExp hp).symm
    (holderConjugate_conjExp hq).symm (K z) f
    ((memMixedFun_iff _ _ _ _).1 (hKz z).1) ((memMixedFun_iff _ _ _ _).1 hf)
  rw [← mixedFunNorm_def (f := K z), ← mixedFunNorm_def (f := f)] at hpair
  refine hpair.trans (mul_le_mul_of_nonneg_right ?_ (mixedFunNorm_nonneg _ _ _ _))
  rw [mixedFunNorm_def, mixedLpNorm_def, ← eMixedFunNorm_def]
  exact ENNReal.toReal_mono hM.ne (hKz z).2

private lemma tsum_mul_le_eMixedSeqNorm_mul {ι₁ ι₂ : Type*} [MeasurableSpace ι₁]
    [MeasurableSingletonClass ι₁] [Countable ι₁] [MeasurableSpace ι₂]
    [MeasurableSingletonClass ι₂] [Countable ι₂] {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (u v : ι₁ × ι₂ → ℝ≥0∞) :
    ∑' idx : ι₁ × ι₂, u idx * v idx ≤
      eMixedLpNorm u p q Measure.count Measure.count *
        eMixedLpNorm v (conjExp p) (conjExp q) Measure.count Measure.count := by
  have hprod : AEStronglyMeasurable (fun idx ↦ u idx * v idx)
      ((Measure.count : Measure ι₁).prod Measure.count) :=
    AEMeasurable.of_discrete.aestronglyMeasurable
  rw [show ∑' idx : ι₁ × ι₂, u idx * v idx =
      ∫⁻ idx, u idx * v idx ∂((Measure.count : Measure ι₁).prod Measure.count) by
        rw [lintegral_prod _ AEMeasurable.of_discrete]
        simp_rw [lintegral_count]
        exact tsum_prod',
    show ∫⁻ idx, u idx * v idx ∂((Measure.count : Measure ι₁).prod Measure.count) =
      eMixedLpNorm (fun idx ↦ u idx * v idx) 1 1 Measure.count Measure.count by
        rw [eMixedLpNorm_eq_eLpNorm_prod hprod 1,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top hprod]
        simp,
    eMixedLpNorm_def, eMixedLpNorm_def, eMixedLpNorm_def]
  have hp' := holderConjugate_conjExp hp
  have hq' := holderConjugate_conjExp hq
  refine (eLpNorm_mono_eNorm_ae (hprod.eLpNorm_prod_left (q := 1)) ?_).trans
    (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal
      (AEMeasurable.of_discrete.aestronglyMeasurable.eLpNorm_prod_left (q := p))
      (AEMeasurable.of_discrete.aestronglyMeasurable.eLpNorm_prod_left (q := conjExp p)))
  filter_upwards with t
  rw [eNorm_eq_self]
  exact eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal
    AEMeasurable.of_discrete.aestronglyMeasurable AEMeasurable.of_discrete.aestronglyMeasurable

private lemma eLpNorm_one_add_norm_sub_rpow_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {r : ℝ≥0∞} (hr : 1 ≤ r) {γ : ℝ}
    (hγ : (Module.finrank ℝ E : ℝ) * (r⁻¹).toReal < γ) :
    ∃ C < ∞, ∀ x : E, eLpNorm (fun s : E ↦ (1 + ‖x - s‖) ^ (-γ)) r μ ≤ C := by
  have hγ_nonneg : 0 ≤ γ :=
    le_trans (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) hγ.le
  have hcont (x : E) : Continuous fun s : E ↦ (1 + ‖x - s‖) ^ (-γ) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  rcases eq_or_ne r ∞ with rfl | hrtop
  · refine ⟨1, ENNReal.one_lt_top, fun x ↦ ?_⟩
    rw [eLpNorm_exponent_top (hcont x).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun s ↦ ?_)
    rw [Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_le_one]
    simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (le_add_of_nonneg_right (norm_nonneg _))
      (neg_nonpos.2 hγ_nonneg)
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  have hγr : (Module.finrank ℝ E : ℝ) < γ * r.toReal := by
    have hinv : (r⁻¹).toReal = 1 / r.toReal := by rw [ENNReal.toReal_inv, one_div]
    rw [hinv, mul_one_div] at hγ
    exact (div_lt_iff₀ hr_pos).1 hγ
  have hint : ∫⁻ s : E, ENNReal.ofReal ((1 + ‖s‖) ^ (-(γ * r.toReal))) ∂μ < ∞ := by
    rw [lintegral_congr fun s : E ↦ (Real.eNorm_of_nonneg (by positivity :
        0 ≤ (1 + ‖s‖) ^ (-(γ * r.toReal)))).symm, ← hasFiniteIntegral_iff_eNorm]
    exact (integrable_one_add_norm (μ := μ) hγr).hasFiniteIntegral
  refine ⟨(∫⁻ s : E, ENNReal.ofReal ((1 + ‖s‖) ^ (-(γ * r.toReal))) ∂μ) ^ (1 / r.toReal),
    ENNReal.rpow_lt_top_of_nonneg (by positivity) hint.ne, fun x ↦ le_of_eq ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop (hcont x).aestronglyMeasurable,
    show (fun s : E ↦ ‖(1 + ‖x - s‖) ^ (-γ)‖ₑ ^ r.toReal) =
      fun s : E ↦ ENNReal.ofReal ((1 + ‖s - x‖) ^ (-(γ * r.toReal))) from funext fun s ↦ by
        rw [norm_sub_rev x s, Real.eNorm_of_nonneg (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity),
          ← Real.rpow_mul (by positivity), neg_mul],
    lintegral_sub_right_eq_self (fun s : E ↦ ENNReal.ofReal ((1 + ‖s‖) ^ (-(γ * r.toReal)))) x]

private lemma inv_toReal_add_conjExp_inv {r : ℝ≥0∞} (hr : 1 ≤ r) :
    1 - (conjExp r).toReal⁻¹ = r.toReal⁻¹ := by
  have h := inv_toReal_add_conjExp hr
  rw [ENNReal.toReal_inv, ENNReal.toReal_inv] at h
  linarith

private lemma frameAtom_seq_schur_le {n : ℕ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {η : ℝ} (hη : 0 < η) {x : (Fin n → ℤ) → (Fin n → ℝ)} {y : ℤ → ℝ}
    (g : Pt n → ℝ≥0∞) (hg : AEMeasurable g (measR n)) (f : Idx n → ℝ)
    (hf : ∀ idx : Idx n, ‖f idx‖ₑ ≤
      ENNReal.ofReal (η ^ (-(1 / q.toReal) - (n : ℝ) / p.toReal)) *
        ∫⁻ w in Metric.closedBall (x idx.1, y idx.2) (η / 2), g w ∂measR n) :
    eMixedSeqNorm f (conjExp p) (conjExp q) ≤
      eRelSepBoundA n x η ^ (conjExp p).toReal⁻¹ *
        eRelSepBoundB y η ^ (conjExp q).toReal⁻¹ *
        eMixedLpNorm g (conjExp p) (conjExp q) volume volume := by
  set κ : ℝ≥0∞ := ENNReal.ofReal (η ^ (-(1 / q.toReal) - (n : ℝ) / p.toReal))
  set H : Idx n → Pt n → ℝ≥0∞ := fun idx w ↦
    (Metric.closedBall (x idx.1, y idx.2) (η / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) w
  have h1 (idx : Idx n) : ‖f idx‖ₑ ≤ κ * ∫⁻ w, H idx w * g w ∂measR n := by
    refine (hf idx).trans_eq (congrArg (κ * ·) ?_)
    rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    exact lintegral_congr fun w ↦ by
      by_cases hw : w ∈ Metric.closedBall (x idx.1, y idx.2) (η / 2) <;> simp [H, hw]
  have hconst :
      eMixedLpNorm (fun idx : Idx n ↦ κ * ∫⁻ w, H idx w * g w ∂measR n)
          (conjExp p) (conjExp q) Measure.count Measure.count =
        κ * eMixedLpNorm (fun idx : Idx n ↦ ∫⁻ w, H idx w * g w ∂measR n)
          (conjExp p) (conjExp q) Measure.count Measure.count := by
    rw [eMixedLpNorm_def, eMixedLpNorm_def]
    have hrow : ∀ j : ℤ,
        eLpNorm (fun i : Fin n → ℤ ↦ κ * ∫⁻ w, H (i, j) w * g w ∂measR n)
            (conjExp p) Measure.count =
          κ * eLpNorm (fun i : Fin n → ℤ ↦ ∫⁻ w, H (i, j) w * g w ∂measR n)
            (conjExp p) Measure.count := fun j ↦
      eLpNorm_const_mul_ennreal (measurable_of_countable _).aestronglyMeasurable
    simp_rw [hrow]
    exact eLpNorm_const_mul_ennreal (measurable_of_countable _).aestronglyMeasurable
  have hmono : eMixedSeqNorm f (conjExp p) (conjExp q) ≤
      κ * eMixedLpNorm (fun idx : Idx n ↦ ∫⁻ w, H idx w * g w ∂measR n)
        (conjExp p) (conjExp q) Measure.count Measure.count := by
    rw [eMixedSeqNorm_def]
    refine (eMixedLpNorm_mono_enorm_ae
      (g := fun idx : Idx n ↦ κ * ∫⁻ w, H idx w * g w ∂measR n)
      AEMeasurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun idx ↦ by simpa only [eNorm_eq_self] using h1 idx)
      (conjExp p) (conjExp q)).trans_eq hconst
  have hvolX (i : Fin n → ℤ) :
      (volume : Measure (Fin n → ℝ)) (Metric.closedBall (x i) (η / 2)) =
        ENNReal.ofReal (η ^ n) := by
    have hvol : (volume : Measure (Fin n → ℝ)) = Measure.pi fun _ ↦ volume := rfl
    rw [closedBall_pi _ (by positivity), hvol, Measure.pi_pi]
    simp only [Real.volume_closedBall, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_div_cancel₀ _ two_ne_zero, ← ENNReal.ofReal_pow hη.le]
  have hsubX (i : Fin n → ℤ) : Metric.closedBall (x i) (η / 2) ⊆ Metric.ball (x i) η :=
    Metric.closedBall_subset_ball (by linarith)
  have hsubY (j : ℤ) : Metric.closedBall (y j) (η / 2) ⊆ Metric.ball (y j) η :=
    Metric.closedBall_subset_ball (by linarith)
  set yBall : ℤ → Set ℝ := fun j ↦ Metric.closedBall (y j) (η / 2)
  have hprod (i : Fin n → ℤ) (j : ℤ) :
      Metric.closedBall (x i, y j) (η / 2) =
        Metric.closedBall (x i) (η / 2) ×ˢ yBall j :=
    (closedBall_prod_same (x i) (y j) (η / 2)).symm
  have hSl (i : Fin n → ℤ) (j : ℤ) (t : ℝ) :
      ∫⁻ s, H (i, j) (s, t) ∂volume ≤
        (yBall j).indicator (fun _ ↦ ENNReal.ofReal (η ^ n)) t := by
    by_cases ht : t ∈ yBall j
    · rw [Set.indicator_of_mem ht]
      have heq : (fun s ↦ H (i, j) (s, t)) =
          (Metric.closedBall (x i) (η / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext s
        dsimp only [H]
        rw [hprod]
        by_cases hs : s ∈ Metric.closedBall (x i) (η / 2) <;> simp [hs, ht]
      rw [heq, lintegral_indicator_const Metric.isClosed_closedBall.measurableSet (1 : ℝ≥0∞),
        one_mul, hvolX i]
    · have heq : (fun s ↦ H (i, j) (s, t)) = fun _ ↦ 0 := by
        ext s
        dsimp only [H]
        rw [hprod]
        simp [ht]
      rw [heq, lintegral_zero, Set.indicator_of_notMem ht]
  have hSt (j : ℤ) (t : ℝ) (s₀ : Fin n → ℝ) :
      ∑' i : Fin n → ℤ, H (i, j) (s₀, t) ≤
        (yBall j).indicator (fun _ ↦ eRelSepBoundA n x η) t := by
    by_cases ht : t ∈ yBall j
    · rw [Set.indicator_of_mem ht]
      refine (tsum_le_tsum fun i ↦ ?_).trans
        (le_iSup (fun z ↦ ∑' i, (Metric.ball (x i) η).indicator (fun _ ↦ (1 : ℝ≥0∞)) z) s₀)
      dsimp only [H]
      rw [hprod]
      by_cases hs : s₀ ∈ Metric.closedBall (x i) (η / 2)
      · simp [hs, ht, hsubX i hs]
      · simp [hs]
    · have heq : ∀ i, H (i, j) (s₀, t) = 0 := fun i ↦ by
        dsimp only [H]
        rw [hprod]
        simp [ht]
      simp_rw [heq]
      simp [ht]
  set C₁ : ℝ≥0∞ :=
    ENNReal.ofReal (η ^ n) ^ (1 - (conjExp p).toReal⁻¹) *
      eRelSepBoundA n x η ^ (conjExp p).toReal⁻¹
  have hp' := one_le_conjExp hp
  have hq' := one_le_conjExp hq
  have hind_rpow (a b : ℝ≥0∞) (j : ℤ) (t : ℝ) :
      ((yBall j).indicator (fun _ ↦ a) t) ^ (1 - (conjExp p).toReal⁻¹) *
        ((yBall j).indicator (fun _ ↦ b) t) ^ (conjExp p).toReal⁻¹ =
        (yBall j).indicator (fun _ ↦ a ^ (1 - (conjExp p).toReal⁻¹) *
          b ^ (conjExp p).toReal⁻¹) t := by
    by_cases ht : t ∈ yBall j
    · simp [ht]
    · simp only [Set.indicator_of_notMem ht]
      rcases eq_or_ne (conjExp p) ∞ with htop | htop
      · simp [htop]
      · rw [ENNReal.zero_rpow_of_pos (inv_pos.2 (ENNReal.toReal_pos
          (zero_lt_one.trans_le hp').ne' htop)), mul_zero]
  have hS := eMixedSeq_integral_mul_le (ν₁ := (volume : Measure (Fin n → ℝ)))
    (ν₂ := (volume : Measure ℝ)) (H := H)
    (fun idx ↦ (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).aemeasurable)
    hg hp' hq' (A₂ := C₁ * ENNReal.ofReal η) (B₂ := C₁ * eRelSepBoundB y η)
    (A₁ := fun j t ↦ (yBall j).indicator (fun _ ↦ ENNReal.ofReal (η ^ n)) t)
    (B₁ := fun j t ↦ (yBall j).indicator (fun _ ↦ eRelSepBoundA n x η) t)
    (fun j ↦ Eventually.of_forall fun t i ↦ hSl i j t)
    (fun j ↦ Eventually.of_forall fun t ↦ Eventually.of_forall fun s ↦ hSt j t s)
    (fun j ↦ by
      simp_rw [hind_rpow]
      rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet,
        Real.volume_closedBall, mul_div_cancel₀ _ two_ne_zero])
    (Eventually.of_forall fun t ↦ by
      simp_rw [hind_rpow]
      have hC1_eq (j : ℤ) : (yBall j).indicator (fun _ ↦ C₁) t =
          C₁ * (yBall j).indicator (fun _ ↦ 1) t := by
        by_cases ht : t ∈ yBall j <;> simp [ht]
      change ∑' j, (yBall j).indicator (fun _ ↦ C₁) t ≤ C₁ * eRelSepBoundB y η
      simp_rw [hC1_eq, ENNReal.tsum_mul_left]
      gcongr
      refine (tsum_le_tsum fun j ↦ ?_).trans
        (le_iSup (fun w ↦ ∑' j, (Metric.ball (y j) η).indicator (fun _ ↦ (1 : ℝ≥0∞)) w) t)
      by_cases ht : t ∈ yBall j
      · simp [ht, hsubY j ht]
      · simp [ht])
  refine hmono.trans ((mul_le_mul_of_nonneg_left hS zero_le).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  have h1q : 0 ≤ 1 - (conjExp q).toReal⁻¹ := by
    rw [inv_toReal_add_conjExp_inv hq]
    positivity
  have h1p : 1 - (conjExp p).toReal⁻¹ = 1 / p.toReal := by
    rw [inv_toReal_add_conjExp_inv hp, one_div]
  have h1q_eq : 1 - (conjExp q).toReal⁻¹ = 1 / q.toReal := by
    rw [inv_toReal_add_conjExp_inv hq, one_div]
  have hC₁_split : C₁ ^ (1 - (conjExp q).toReal⁻¹) * C₁ ^ (conjExp q).toReal⁻¹ = C₁ := by
    rcases eq_or_lt_of_le (by positivity : 0 ≤ (conjExp q).toReal⁻¹) with h0 | hpos
    · rw [← h0]; simp
    rcases eq_or_lt_of_le h1q with h2 | hpos2
    · rw [show (conjExp q).toReal⁻¹ = 1 by linarith]; simp
    rcases eq_or_ne C₁ 0 with hC0 | hC0
    · rw [hC0, ENNReal.zero_rpow_of_pos hpos2, ENNReal.zero_rpow_of_pos hpos, mul_zero]
    rcases eq_or_ne C₁ ∞ with hCt | hCt
    · rw [hCt, ENNReal.top_rpow_of_pos hpos2, ENNReal.top_rpow_of_pos hpos, ENNReal.top_mul_top]
    rw [← ENNReal.rpow_add _ _ hC0 hCt, sub_add_cancel, ENNReal.rpow_one]
  rw [ENNReal.mul_rpow_of_nonneg C₁ _ h1q, ENNReal.mul_rpow_of_nonneg C₁ _ (by positivity),
    show (C₁ ^ (1 - (conjExp q).toReal⁻¹) * ENNReal.ofReal η ^ (1 - (conjExp q).toReal⁻¹)) *
        (C₁ ^ (conjExp q).toReal⁻¹ * eRelSepBoundB y η ^ (conjExp q).toReal⁻¹) =
      (C₁ ^ (1 - (conjExp q).toReal⁻¹) * C₁ ^ (conjExp q).toReal⁻¹) *
        (ENNReal.ofReal η ^ (1 - (conjExp q).toReal⁻¹) *
          eRelSepBoundB y η ^ (conjExp q).toReal⁻¹) by ring,
    hC₁_split]
  have hη_cancel : κ * (ENNReal.ofReal (η ^ n) ^ (1 - (conjExp p).toReal⁻¹) *
      ENNReal.ofReal η ^ (1 - (conjExp q).toReal⁻¹)) = 1 := by
    rw [h1p, h1q_eq, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hη.le n) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hη.le (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hη.le n) _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hη.le _), ← Real.rpow_natCast η n,
      ← Real.rpow_mul hη.le, ← Real.rpow_add hη, ← Real.rpow_add hη]
    have hexp : -(1 / q.toReal) - (n : ℝ) / p.toReal +
        ((n : ℝ) * (1 / p.toReal) + 1 / q.toReal) = 0 := by ring
    rw [hexp, Real.rpow_zero, ENNReal.ofReal_one]
  exact le_of_eq (calc κ * (C₁ * (ENNReal.ofReal η ^ (1 - (conjExp q).toReal⁻¹) *
          eRelSepBoundB y η ^ (conjExp q).toReal⁻¹))
      = (κ * (ENNReal.ofReal (η ^ n) ^ (1 - (conjExp p).toReal⁻¹) *
          ENNReal.ofReal η ^ (1 - (conjExp q).toReal⁻¹))) *
        (eRelSepBoundA n x η ^ (conjExp p).toReal⁻¹ *
          eRelSepBoundB y η ^ (conjExp q).toReal⁻¹) := by dsimp only [C₁]; ring
    _ = eRelSepBoundA n x η ^ (conjExp p).toReal⁻¹ *
          eRelSepBoundB y η ^ (conjExp q).toReal⁻¹ := by rw [hη_cancel, one_mul])

private lemma norm_le_half_of_mem_boxSpace {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {u : Fin n → ℝ}
    (hu : u ∈ boxSpace n R) : ‖u‖ ≤ R / 2 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  have hk := (mem_boxSpace_iff.1 hu) k
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hk.1], hk.2⟩

/-- Uniform pointwise bound on `cube n R S₀` implies an `L^{∞, ∞}(C_{R, S₀})` norm bound. -/
theorem eMixedCubeNorm_le_of_bound {n : ℕ} {R S₀ : ℝ} {g : (Fin n → ℝ) × ℝ → ℝ}
    (hg : AEStronglyMeasurable g ((volume : Measure (Fin n → ℝ)).prod volume))
    {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ z ∈ cube n R S₀, |g z| ≤ M) :
    mixedCubeNorm n R S₀ g ∞ ∞ ≤ M := by
  rw [mixedCubeNorm_def, mixedLpNorm_def, ← eMixedCubeNorm_def, eMixedCubeNorm_def]
  have hsub : (volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀)) =
      (measR n).restrict (cube n R S₀) := by
    rw [cube_def, Measure.prod_restrict]
  have hgm : AEStronglyMeasurable g
      ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))) :=
    hg.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  have he : eMixedLpNorm g ∞ ∞
      (volume.restrict (boxSpace n R)) (volume.restrict (boxTime S₀)) ≤ ENNReal.ofReal M := by
    rw [eMixedLpNorm_eq_eLpNorm_prod hgm ∞]
    refine (eLpNorm_le_of_ae_bound (C := M) hgm ?_).trans_eq (by simp)
    rw [hsub]
    filter_upwards [ae_restrict_mem (measurableSet_cube n R S₀)] with z hz
    rw [Real.norm_eq_abs]
    exact hbd z hz
  exact ENNReal.toReal_le_of_le_ofReal hM he

/-- Uniform pointwise bound `|g| ≤ M` on `cube n R S₀` implies
`‖g‖_{L^{p, q}(C_{R, S₀})} ≤ M * R^(n/p) * S₀^(1/q)`. -/
theorem mixedCubeNorm_le_vol_mul_top {n : ℕ} {R S₀ : ℝ} (hR : 0 ≤ R)
    (hS₀ : 0 ≤ S₀) {p q : ℝ≥0∞} {g : (Fin n → ℝ) × ℝ → ℝ}
    (hg : AEStronglyMeasurable g ((volume : Measure (Fin n → ℝ)).prod volume))
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ z ∈ cube n R S₀, |g z| ≤ M) :
    mixedCubeNorm n R S₀ g p q ≤ M * R ^ ((n : ℝ) / p.toReal) * S₀ ^ (1 / q.toReal) := by
  rw [mixedCubeNorm_def, mixedLpNorm_def, ← eMixedCubeNorm_def, ← eMixedFunNormOn_cube_eq,
    eMixedFunNormOn_def]
  have hgm : AEStronglyMeasurable ((cube n R S₀).indicator g) (measR n) :=
    hg.indicator (measurableSet_cube n R S₀)
  have h1m : AEStronglyMeasurable ((cube n R S₀).indicator (fun _ ↦ (1 : ℝ))) (measR n) :=
    aestronglyMeasurable_const.indicator (measurableSet_cube n R S₀)
  have hmono := eMixedLpNorm_mono_enorm_ae hgm
    (g := M • (cube n R S₀).indicator (fun _ ↦ (1 : ℝ)))
    (Eventually.of_forall fun z ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, eNorm_mul, Real.eNorm_of_nonneg hM]
      by_cases hz : z ∈ cube n R S₀
      · simp only [Set.indicator_of_mem hz, eNorm_one, mul_one, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hbd z hz)
      · simp [hz]) p q
  rw [eMixedLpNorm_const_smul M h1m, Real.eNorm_of_nonneg hM, cube_def] at hmono
  have hind := eMixedLpNorm_indicator_prod_le (μ := (volume : Measure (Fin n → ℝ)))
    (ν := (volume : Measure ℝ)) (measurableSet_boxSpace n R) (measurableSet_boxTime S₀) p q
  have he : eMixedLpNorm ((cube n R S₀).indicator g) p q volume volume ≤
      ENNReal.ofReal (M * R ^ ((n : ℝ) / p.toReal) * S₀ ^ (1 / q.toReal)) := by
    refine hmono.trans ((mul_le_mul_of_nonneg_left hind zero_le).trans_eq ?_)
    rw [volume_boxSpace hR, volume_boxTime S₀,
      ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hR n) ENNReal.toReal_nonneg,
      ENNReal.ofReal_rpow_of_nonneg hS₀ ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hR n) _),
      ← ENNReal.ofReal_mul hM, ENNReal.toReal_inv, ENNReal.toReal_inv, ← one_div, ← one_div]
    congr 1
    rw [← Real.rpow_natCast R n, ← Real.rpow_mul hR, mul_one_div]
    ring
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg hM (Real.rpow_nonneg hR _)) (Real.rpow_nonneg hS₀ _)) he

private lemma frame_tail_pointwise_of_data {n : ℕ} (hn : 0 < n) {K : Pt n → Pt n → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β : ℝ}
    (hdec : HasKernelDecay n K p q c α β) (hreg : IsRegularKernel n K)
    {η : ℝ} (hη : 0 < η) (hηn : η < 2 / (n : ℝ))
    {x : (Fin n → ℤ) → (Fin n → ℝ)} {y : ℤ → ℝ} (hrel : IsRelSeparated n x y η)
    (ψ : Idx n → Pt n → ℝ) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (S : ℝ → Finset (Idx n))
    (hS : ∀ N idx, idx ∈ S N ↔ (x idx.1, y idx.2) ∈ cube n N N)
    (hExp : ∀ f ∈ reproducingSubspace n K p q,
      (∀ z, HasSum (fun idx ↦
        (∫ w, f w * ψ idx w ∂measR n) * frameAtom n K p q η (x idx.1, y idx.2) z) (f z)) ∧
      A * mixedFunNorm n f p q ≤ mixedSeqNorm (fun idx ↦ ∫ w, f w * ψ idx w ∂measR n) p q ∧
      mixedSeqNorm (fun idx ↦ ∫ w, f w * ψ idx w ∂measR n) p q ≤ B * mixedFunNorm n f p q) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ (R S₀ N : ℝ), 0 ≤ R → 0 ≤ S₀ → 0 < (N - R - S₀) / 2 - 1 / (n : ℝ) →
      ∀ f ∈ reproducingSubspace n K p q, ∀ z ∈ cube n R S₀,
        |f z - ∑ idx ∈ S N, (∫ w, f w * ψ idx w ∂measR n) *
          frameAtom n K p q η (x idx.1, y idx.2) z| ≤
          M₀ * ((N - R - S₀) / 2 - 1 / (n : ℝ)) ^ (-(n + 2 : ℝ)) *
            mixedFunNorm n f p q := by
  have ⟨hc, hα, hβ, hbd⟩ := hdec
  obtain ⟨_, _, hUnif_le⟩ := abs_integralOp_le_uniform hp hq hdec hreg
  have h1 : 0 ≤ (conjExp q)⁻¹.toReal := ENNReal.toReal_nonneg
  have h2 : 0 ≤ (n : ℝ) * (conjExp q)⁻¹.toReal := by positivity
  have hα_full : (Module.finrank ℝ (Fin n → ℝ) : ℝ) * ((conjExp p)⁻¹).toReal < α := by
    rw [Module.finrank_fin_fun]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hα_tail : (Module.finrank ℝ (Fin n → ℝ) : ℝ) * ((conjExp p)⁻¹).toReal < α - (n + 2) := by
    rw [Module.finrank_fin_fun]
    linarith
  have hβ_full : (Module.finrank ℝ ℝ : ℝ) * ((conjExp q)⁻¹).toReal < β := by
    rw [Module.finrank_self, Nat.cast_one, one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hβ_tail : (Module.finrank ℝ ℝ : ℝ) * ((conjExp q)⁻¹).toReal < β - (n + 2) := by
    rw [Module.finrank_self, Nat.cast_one, one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨Cx_full, hCx_full, hCx_full_le⟩ :=
    eLpNorm_one_add_norm_sub_rpow_le (μ := (volume : Measure (Fin n → ℝ)))
      (one_le_conjExp hp) hα_full
  obtain ⟨Cx_tail, hCx_tail, hCx_tail_le⟩ :=
    eLpNorm_one_add_norm_sub_rpow_le (μ := (volume : Measure (Fin n → ℝ)))
      (one_le_conjExp hp) hα_tail
  obtain ⟨Cy_full, hCy_full, hCy_full_le⟩ :=
    eLpNorm_one_add_norm_sub_rpow_le (μ := (volume : Measure ℝ))
      (one_le_conjExp hq) hβ_full
  obtain ⟨Cy_tail, hCy_tail, hCy_tail_le⟩ :=
    eLpNorm_one_add_norm_sub_rpow_le (μ := (volume : Measure ℝ))
      (one_le_conjExp hq) hβ_tail
  set KAB : ℝ≥0∞ := eRelSepBoundA n x η ^ (conjExp p).toReal⁻¹ *
    eRelSepBoundB y η ^ (conjExp q).toReal⁻¹
  have hKAB : KAB < ∞ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hrel.2.1.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hrel.2.2.ne)
  set MC : ℝ≥0∞ := KAB * ENNReal.ofReal c * (Cx_tail * Cy_full + Cx_full * Cy_tail)
  have hMC : MC < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hKAB ENNReal.ofReal_lt_top)
    (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hCx_tail hCy_full,
      ENNReal.mul_lt_top hCx_full hCy_tail⟩)
  set M₀ : ℝ := B * MC.toReal + 1
  refine ⟨M₀, by positivity, fun R S₀ N hR hS₀ hU f hf ⟨u, v⟩ huv ↦ ?_⟩
  set U : ℝ := (N - R - S₀) / 2 - 1 / (n : ℝ)
  change U > 0 at hU
  obtain ⟨hhasSum, hc_low, hc_bd⟩ := hExp f hf
  set cseq : Idx n → ℝ := fun idx ↦ ∫ w, f w * ψ idx w ∂measR n
  rcases eq_or_lt_of_le (mixedFunNorm_nonneg n f p q) with hf0 | hfpos
  · have hf_zero : ∀ z, f z = 0 := fun z ↦ by
      have h0 : |integralOp n K f z| ≤ 0 := by
        simpa [← hf0] using hUnif_le f hf.1 z
      rw [hf.2 z] at h0
      exact abs_nonpos_iff.1 h0
    have hc_zero : ∀ idx, cseq idx = 0 := fun idx ↦ by simp [cseq, hf_zero]
    simp [hf_zero, ← hf0]
  have hc_pos : 0 < mixedSeqNorm cseq p q := lt_of_lt_of_le (mul_pos hA hfpos) hc_low
  have hcseq_ne : eMixedSeqNorm cseq p q ≠ ∞ := fun htop ↦ by
    have h0 : mixedSeqNorm cseq p q = 0 := by
      simp [mixedSeqNorm_def, mixedLpNorm_def, ← eMixedSeqNorm_def, htop]
    linarith
  have hdiff_eq : f (u, v) - ∑ idx ∈ S N, cseq idx *
      frameAtom n K p q η (x idx.1, y idx.2) (u, v) =
      ∑' idx : ↑((S N : Set (Idx n))ᶜ), cseq idx.1 *
        frameAtom n K p q η (x idx.1.1, y idx.1.2) (u, v) := by
    have hsplit := (hhasSum (u, v)).summable.sum_add_tsum_compl (s := S N)
    rw [(hhasSum (u, v)).tsum_eq] at hsplit
    dsimp only [cseq]
    linarith
  let atomX : Idx n → ℝ := fun idx ↦
    if N / 2 < ‖x idx.1‖ then frameAtom n K p q η (x idx.1, y idx.2) (u, v) else 0
  let atomY : Idx n → ℝ := fun idx ↦
    if N / 2 < |y idx.2| then frameAtom n K p q η (x idx.1, y idx.2) (u, v) else 0
  have hle_split (idx : Idx n) :
      ((S N : Set (Idx n))ᶜ).indicator
        (fun i ↦ ‖cseq i * frameAtom n K p q η (x i.1, y i.2) (u, v)‖ₑ) idx ≤
        ‖cseq idx‖ₑ * (‖atomX idx‖ₑ + ‖atomY idx‖ₑ) := by
    by_cases hm : idx ∈ (S N : Set (Idx n))ᶜ
    · rw [Set.indicator_of_mem hm, eNorm_mul]
      have hnot : (x idx.1, y idx.2) ∉ cube n N N := fun hmem ↦ hm ((hS N idx).2 hmem)
      rw [mem_cube_iff, mem_boxSpace_iff, mem_boxTime_iff] at hnot
      have hor : N / 2 < ‖x idx.1‖ ∨ N / 2 < |y idx.2| := by
        by_contra! hle
        refine hnot ⟨fun k ↦ ?_, ?_⟩
        · have hk := abs_le.1 ((Real.norm_eq_abs (x idx.1 k) ▸
            norm_le_pi_norm (x idx.1) k).trans hle.1)
          exact ⟨by linarith [hk.1], hk.2⟩
        · have hk := abs_le.1 hle.2
          exact ⟨by linarith [hk.1], hk.2⟩
      rcases hor with hx | hy
      · rw [show atomX idx = frameAtom n K p q η (x idx.1, y idx.2) (u, v) from by simp [atomX, hx]]
        exact mul_le_mul_of_nonneg_left le_self_add zero_le
      · rw [show atomY idx = frameAtom n K p q η (x idx.1, y idx.2) (u, v) from by simp [atomY, hy]]
        exact mul_le_mul_of_nonneg_left le_add_self zero_le
    · simp [hm]
  have hKernel_bd (s : Fin n → ℝ) (t : ℝ) :
      ‖K (s, t) (u, v)‖ₑ ≤
        ENNReal.ofReal c * ENNReal.ofReal ((1 + ‖u - s‖) ^ (-α)) *
          ENNReal.ofReal ((1 + |v - t|) ^ (-β)) := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hc.le,
      ← ENNReal.ofReal_mul (mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _))]
    refine ENNReal.ofReal_le_ofReal ((hbd s t u v).trans ?_)
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      ← div_eq_mul_inv, ← div_eq_mul_inv, div_div, norm_sub_rev u s, abs_sub_comm v t]
    have hα_nn : 0 ≤ α := by
      have hp0 : 0 ≤ (conjExp p)⁻¹.toReal := ENNReal.toReal_nonneg
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_le_div_of_nonneg_left hc.le (by positivity)
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
        (add_le_add_right (norm_le_l1Norm (s - u)) 1) hα_nn) (by positivity))
  have hη2 : η / 2 < 1 / (n : ℝ) := by
    linarith [show (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]
  have hX_bd : eMixedSeqNorm atomX (conjExp p) (conjExp q) ≤
      KAB * ENNReal.ofReal c * ENNReal.ofReal (U ^ (-(n + 2 : ℝ))) * Cx_tail * Cy_full := by
    let gX : Pt n → ℝ≥0∞ := fun w ↦
      ENNReal.ofReal (c * U ^ (-(n + 2 : ℝ))) *
        ENNReal.ofReal ((1 + ‖u - w.1‖) ^ (-(α - (n + 2)))) *
        ENNReal.ofReal ((1 + |v - w.2|) ^ (-β))
    have hgX_m : AEMeasurable gX (measR n) := by
      have hm1 : Measurable fun w : Pt n ↦ ENNReal.ofReal ((1 + ‖u - w.1‖) ^ (-(α - (n + 2)))) :=
        ENNReal.continuous_ofReal.measurable.comp
          (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).measurable
      have hm2 : Measurable fun w : Pt n ↦ ENNReal.ofReal ((1 + |v - w.2|) ^ (-β)) :=
        ENNReal.continuous_ofReal.measurable.comp
          (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).measurable
      exact ((measurable_const.mul hm1).mul hm2).aemeasurable
    have hfX (idx : Idx n) : ‖atomX idx‖ₑ ≤
        ENNReal.ofReal (η ^ (-(1 / q.toReal) - (n : ℝ) / p.toReal)) *
          ∫⁻ w in Metric.closedBall (x idx.1, y idx.2) (η / 2), gX w ∂measR n := by
      by_cases hx : N / 2 < ‖x idx.1‖
      · rw [show atomX idx = frameAtom n K p q η (x idx.1, y idx.2) (u, v) from by simp [atomX, hx]]
        rw [frameAtom_def, eNorm_mul, Real.eNorm_of_nonneg (Real.rpow_nonneg hη.le _)]
        refine mul_le_mul_of_nonneg_left ((eNorm_integral_le_lintegral_eNorm _).trans
          (setLIntegral_mono_ae' Metric.isClosed_closedBall.measurableSet
            (Eventually.of_forall fun ⟨s, t⟩ hst ↦ ?_))) zero_le
        rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hst
        have hu_norm : ‖u‖ ≤ R / 2 := norm_le_half_of_mem_boxSpace hR (mem_cube_iff.1 huv).1
        have hus : U < ‖u - s‖ := by
          have htri : ‖x idx.1‖ ≤ ‖x idx.1 - s‖ + ‖s - u‖ + ‖u‖ := by
            calc ‖x idx.1‖ = ‖(x idx.1 - s) + (s - u) + u‖ := by
                  rw [sub_add_sub_cancel, sub_add_cancel]
              _ ≤ ‖(x idx.1 - s) + (s - u)‖ + ‖u‖ := norm_add_le _ _
              _ ≤ ‖x idx.1 - s‖ + ‖s - u‖ + ‖u‖ := by gcongr; exact norm_add_le _ _
          have hxs : ‖x idx.1 - s‖ ≤ η / 2 := by
            rw [dist_comm] at hst
            simpa only [dist_eq_norm] using hst.1
          rw [norm_sub_rev u s]
          dsimp only [U]
          linarith
        have hus1 : U ≤ 1 + ‖u - s‖ := by linarith
        have hrpow : (1 + ‖u - s‖) ^ (-α) ≤
            U ^ (-(n + 2 : ℝ)) * (1 + ‖u - s‖) ^ (-(α - (n + 2))) := by
          rw [show -α = -(n + 2 : ℝ) + -(α - (n + 2)) by ring, Real.rpow_add (by positivity)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hU hus1 (by linarith)) (by positivity)
        refine (hKernel_bd s t).trans ?_
        calc ENNReal.ofReal c * ENNReal.ofReal ((1 + ‖u - s‖) ^ (-α)) *
              ENNReal.ofReal ((1 + |v - t|) ^ (-β))
            ≤ ENNReal.ofReal c * ENNReal.ofReal (U ^ (-(n + 2 : ℝ)) *
                (1 + ‖u - s‖) ^ (-(α - (n + 2)))) * ENNReal.ofReal ((1 + |v - t|) ^ (-β)) := by
              gcongr
          _ = gX (s, t) := by
              dsimp only [gX]
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg hU.le _), ENNReal.ofReal_mul hc.le]
              ring
      · simp [atomX, hx]
    refine (frameAtom_seq_schur_le hp hq hη gX hgX_m atomX hfX).trans ?_
    have hnorm_gX : eMixedLpNorm gX (conjExp p) (conjExp q) volume volume ≤
        ENNReal.ofReal c * ENNReal.ofReal (U ^ (-(n + 2 : ℝ))) * Cx_tail * Cy_full := by
      have hm_u : Measurable fun s : Fin n → ℝ ↦
          ENNReal.ofReal ((1 + ‖u - s‖) ^ (-(α - (n + 2)))) :=
        ENNReal.continuous_ofReal.measurable.comp
          (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).measurable
      have hm_v : Measurable fun t : ℝ ↦ ENNReal.ofReal ((1 + |v - t|) ^ (-β)) :=
        ENNReal.continuous_ofReal.measurable.comp
          (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).measurable
      have heq_p : eMixedLpNorm gX (conjExp p) (conjExp q) volume volume =
          (ENNReal.ofReal (c * U ^ (-(n + 2 : ℝ))) *
            eLpNorm (fun s ↦ (1 + ‖u - s‖) ^ (-(α - (n + 2)))) (conjExp p) volume) *
            eLpNorm (fun t ↦ (1 + |v - t|) ^ (-β)) (conjExp q) volume := by
        rw [eMixedLpNorm_def]
        have hslice (t : ℝ) : eLpNorm (fun s ↦ gX (s, t)) (conjExp p) volume =
            (ENNReal.ofReal (c * U ^ (-(n + 2 : ℝ))) *
              eLpNorm (fun s ↦ (1 + ‖u - s‖) ^ (-(α - (n + 2)))) (conjExp p) volume) *
              ENNReal.ofReal ((1 + |v - t|) ^ (-β)) := by
          have heq' : (fun s ↦ gX (s, t)) = fun s ↦
              (ENNReal.ofReal (c * U ^ (-(n + 2 : ℝ))) *
                ENNReal.ofReal ((1 + |v - t|) ^ (-β))) *
                ENNReal.ofReal ((1 + ‖u - s‖) ^ (-(α - (n + 2)))) := funext fun s ↦ by
            dsimp only [gX]; ring
          have hm_u_real : AEStronglyMeasurable
              (fun s : Fin n → ℝ ↦ (1 + ‖u - s‖) ^ (-(α - (n + 2)))) volume :=
            (Continuous.rpow_const (by fun_prop) fun _ ↦
              Or.inl (by positivity)).aestronglyMeasurable
          rw [heq', eLpNorm_const_mul_ennreal hm_u.aestronglyMeasurable,
            show eLpNorm (fun s ↦ ENNReal.ofReal ((1 + ‖u - s‖) ^ (-(α - (n + 2)))))
                (conjExp p) volume =
              eLpNorm (fun s ↦ (1 + ‖u - s‖) ^ (-(α - (n + 2)))) (conjExp p) volume from
                le_antisymm
                  (eLpNorm_mono_eNorm_ae hm_u.aestronglyMeasurable (Eventually.of_forall fun s ↦ by
                    rw [eNorm_eq_self, Real.eNorm_of_nonneg (by positivity)]))
                  (eLpNorm_mono_eNorm_ae hm_u_real (Eventually.of_forall fun s ↦ by
                    rw [eNorm_eq_self, Real.eNorm_of_nonneg (by positivity)]))]
          ring
        simp_rw [hslice]
        have hm_v_real : AEStronglyMeasurable (fun t : ℝ ↦ (1 + |v - t|) ^ (-β)) volume :=
          (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).aestronglyMeasurable
        rw [eLpNorm_const_mul_ennreal hm_v.aestronglyMeasurable,
          show eLpNorm (fun t ↦ ENNReal.ofReal ((1 + |v - t|) ^ (-β))) (conjExp q) volume =
            eLpNorm (fun t ↦ (1 + |v - t|) ^ (-β)) (conjExp q) volume from
              le_antisymm
                (eLpNorm_mono_eNorm_ae hm_v.aestronglyMeasurable (Eventually.of_forall fun t ↦ by
                  rw [eNorm_eq_self, Real.eNorm_of_nonneg (by positivity)]))
                (eLpNorm_mono_eNorm_ae hm_v_real (Eventually.of_forall fun t ↦ by
                  rw [eNorm_eq_self, Real.eNorm_of_nonneg (by positivity)]))]
      rw [heq_p, ENNReal.ofReal_mul hc.le]
      have hCy := hCy_full_le v
      simp only [Real.norm_eq_abs] at hCy
      calc (ENNReal.ofReal c * ENNReal.ofReal (U ^ (-(n + 2 : ℝ))) *
            eLpNorm (fun s ↦ (1 + ‖u - s‖) ^ (-(α - (n + 2)))) (conjExp p) volume) *
            eLpNorm (fun t ↦ (1 + |v - t|) ^ (-β)) (conjExp q) volume
          ≤ (ENNReal.ofReal c * ENNReal.ofReal (U ^ (-(n + 2 : ℝ))) * Cx_tail) * Cy_full :=
            mul_le_mul' (mul_le_mul_of_nonneg_left (hCx_tail_le u) zero_le) hCy
        _ = ENNReal.ofReal c * ENNReal.ofReal (U ^ (-(n + 2 : ℝ))) * Cx_tail * Cy_full := by ring
    calc KAB * eMixedLpNorm gX (conjExp p) (conjExp q) volume volume
        ≤ KAB * (ENNReal.ofReal c * ENNReal.ofReal (U ^ (-(n + 2 : ℝ))) * Cx_tail * Cy_full) :=
          mul_le_mul_of_nonneg_left hnorm_gX zero_le
      _ = KAB * ENNReal.ofReal c * ENNReal.ofReal (U ^ (-(n + 2 : ℝ))) * Cx_tail * Cy_full := by
          ring
  have hY_bd : eMixedSeqNorm atomY (conjExp p) (conjExp q) ≤
      KAB * ENNReal.ofReal c * ENNReal.ofReal (U ^ (-(n + 2 : ℝ))) * Cx_full * Cy_tail := by
    let gY : Pt n → ℝ≥0∞ := fun w ↦
      ENNReal.ofReal (c * U ^ (-(n + 2 : ℝ))) *
        ENNReal.ofReal ((1 + ‖u - w.1‖) ^ (-α)) *
        ENNReal.ofReal ((1 + |v - w.2|) ^ (-(β - (n + 2))))
    have hgY_m : AEMeasurable gY (measR n) := by
      have hm1 : Measurable fun w : Pt n ↦ ENNReal.ofReal ((1 + ‖u - w.1‖) ^ (-α)) :=
        ENNReal.continuous_ofReal.measurable.comp
          (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).measurable
      have hm2 : Measurable fun w : Pt n ↦ ENNReal.ofReal ((1 + |v - w.2|) ^ (-(β - (n + 2)))) :=
        ENNReal.continuous_ofReal.measurable.comp
          (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).measurable
      exact ((measurable_const.mul hm1).mul hm2).aemeasurable
    have hfY (idx : Idx n) : ‖atomY idx‖ₑ ≤
        ENNReal.ofReal (η ^ (-(1 / q.toReal) - (n : ℝ) / p.toReal)) *
          ∫⁻ w in Metric.closedBall (x idx.1, y idx.2) (η / 2), gY w ∂measR n := by
      by_cases hy : N / 2 < |y idx.2|
      · rw [show atomY idx = frameAtom n K p q η (x idx.1, y idx.2) (u, v) from by simp [atomY, hy]]
        rw [frameAtom_def, eNorm_mul, Real.eNorm_of_nonneg (Real.rpow_nonneg hη.le _)]
        refine mul_le_mul_of_nonneg_left ((eNorm_integral_le_lintegral_eNorm _).trans
          (setLIntegral_mono_ae' Metric.isClosed_closedBall.measurableSet
            (Eventually.of_forall fun ⟨s, t⟩ hst ↦ ?_))) zero_le
        rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hst
        have hdist_t : |t - y idx.2| ≤ η / 2 := by simpa [Real.dist_eq] using hst.2
        have hv_abs : |v| ≤ S₀ / 2 := by
          have hv := mem_boxTime_iff.1 (mem_cube_iff.1 huv).2
          exact abs_le.2 ⟨by linarith [hv.1], hv.2⟩
        have hvt : U < |v - t| := by
          have htri : |y idx.2| ≤ |y idx.2 - t| + |t - v| + |v| := by
            have h1 := abs_add_le (y idx.2 - t + (t - v)) v
            have h2 := abs_add_le (y idx.2 - t) (t - v)
            rw [show y idx.2 - t + (t - v) + v = y idx.2 by ring] at h1
            linarith
          have hyt : |y idx.2 - t| ≤ η / 2 := by rwa [abs_sub_comm]
          rw [abs_sub_comm v t]
          dsimp only [U]
          linarith
        have hvt1 : U ≤ 1 + |v - t| := by linarith
        have hrpow : (1 + |v - t|) ^ (-β) ≤
            U ^ (-(n + 2 : ℝ)) * (1 + |v - t|) ^ (-(β - (n + 2))) := by
          rw [show -β = -(n + 2 : ℝ) + -(β - (n + 2)) by ring, Real.rpow_add (by positivity)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hU hvt1 (by linarith)) (by positivity)
        refine (hKernel_bd s t).trans ?_
        calc ENNReal.ofReal c * ENNReal.ofReal ((1 + ‖u - s‖) ^ (-α)) *
              ENNReal.ofReal ((1 + |v - t|) ^ (-β))
            ≤ ENNReal.ofReal c * ENNReal.ofReal ((1 + ‖u - s‖) ^ (-α)) *
                ENNReal.ofReal (U ^ (-(n + 2 : ℝ)) * (1 + |v - t|) ^ (-(β - (n + 2)))) := by
              gcongr
          _ = gY (s, t) := by
              dsimp only [gY]
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg hU.le _), ENNReal.ofReal_mul hc.le]
              ring
      · simp [atomY, hy]
    refine (frameAtom_seq_schur_le hp hq hη gY hgY_m atomY hfY).trans ?_
    have hnorm_gY : eMixedLpNorm gY (conjExp p) (conjExp q) volume volume ≤
        ENNReal.ofReal c * ENNReal.ofReal (U ^ (-(n + 2 : ℝ))) * Cx_full * Cy_tail := by
      have hm_u : Measurable fun s : Fin n → ℝ ↦ ENNReal.ofReal ((1 + ‖u - s‖) ^ (-α)) :=
        ENNReal.continuous_ofReal.measurable.comp
          (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).measurable
      have hm_v : Measurable fun t : ℝ ↦ ENNReal.ofReal ((1 + |v - t|) ^ (-(β - (n + 2)))) :=
        ENNReal.continuous_ofReal.measurable.comp
          (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).measurable
      have heq_p : eMixedLpNorm gY (conjExp p) (conjExp q) volume volume =
          (ENNReal.ofReal (c * U ^ (-(n + 2 : ℝ))) *
            eLpNorm (fun s ↦ (1 + ‖u - s‖) ^ (-α)) (conjExp p) volume) *
            eLpNorm (fun t ↦ (1 + |v - t|) ^ (-(β - (n + 2)))) (conjExp q) volume := by
        rw [eMixedLpNorm_def]
        have hslice (t : ℝ) : eLpNorm (fun s ↦ gY (s, t)) (conjExp p) volume =
            (ENNReal.ofReal (c * U ^ (-(n + 2 : ℝ))) *
              eLpNorm (fun s ↦ (1 + ‖u - s‖) ^ (-α)) (conjExp p) volume) *
              ENNReal.ofReal ((1 + |v - t|) ^ (-(β - (n + 2)))) := by
          have heq' : (fun s ↦ gY (s, t)) = fun s ↦
              (ENNReal.ofReal (c * U ^ (-(n + 2 : ℝ))) *
                ENNReal.ofReal ((1 + |v - t|) ^ (-(β - (n + 2))))) *
                ENNReal.ofReal ((1 + ‖u - s‖) ^ (-α)) := funext fun s ↦ by
            dsimp only [gY]; ring
          have hm_u_real : AEStronglyMeasurable (fun s : Fin n → ℝ ↦ (1 + ‖u - s‖) ^ (-α))
              volume :=
            (Continuous.rpow_const (by fun_prop) fun _ ↦
              Or.inl (by positivity)).aestronglyMeasurable
          rw [heq', eLpNorm_const_mul_ennreal hm_u.aestronglyMeasurable,
            show eLpNorm (fun s ↦ ENNReal.ofReal ((1 + ‖u - s‖) ^ (-α)))
                (conjExp p) volume =
              eLpNorm (fun s ↦ (1 + ‖u - s‖) ^ (-α)) (conjExp p) volume from
                le_antisymm
                  (eLpNorm_mono_eNorm_ae hm_u.aestronglyMeasurable (Eventually.of_forall fun s ↦ by
                    rw [eNorm_eq_self, Real.eNorm_of_nonneg (by positivity)]))
                  (eLpNorm_mono_eNorm_ae hm_u_real (Eventually.of_forall fun s ↦ by
                    rw [eNorm_eq_self, Real.eNorm_of_nonneg (by positivity)]))]
          ring
        simp_rw [hslice]
        have hm_v_real : AEStronglyMeasurable
            (fun t : ℝ ↦ (1 + |v - t|) ^ (-(β - (n + 2)))) volume :=
          (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).aestronglyMeasurable
        rw [eLpNorm_const_mul_ennreal hm_v.aestronglyMeasurable,
          show eLpNorm (fun t ↦ ENNReal.ofReal ((1 + |v - t|) ^ (-(β - (n + 2)))))
              (conjExp q) volume =
            eLpNorm (fun t ↦ (1 + |v - t|) ^ (-(β - (n + 2)))) (conjExp q) volume from
              le_antisymm
                (eLpNorm_mono_eNorm_ae hm_v.aestronglyMeasurable (Eventually.of_forall fun t ↦ by
                  rw [eNorm_eq_self, Real.eNorm_of_nonneg (by positivity)]))
                (eLpNorm_mono_eNorm_ae hm_v_real (Eventually.of_forall fun t ↦ by
                  rw [eNorm_eq_self, Real.eNorm_of_nonneg (by positivity)]))]
      rw [heq_p, ENNReal.ofReal_mul hc.le]
      have hCy := hCy_tail_le v
      simp only [Real.norm_eq_abs] at hCy
      calc (ENNReal.ofReal c * ENNReal.ofReal (U ^ (-(n + 2 : ℝ))) *
            eLpNorm (fun s ↦ (1 + ‖u - s‖) ^ (-α)) (conjExp p) volume) *
            eLpNorm (fun t ↦ (1 + |v - t|) ^ (-(β - (n + 2)))) (conjExp q) volume
          ≤ (ENNReal.ofReal c * ENNReal.ofReal (U ^ (-(n + 2 : ℝ))) * Cx_full) * Cy_tail :=
            mul_le_mul' (mul_le_mul_of_nonneg_left (hCx_full_le u) zero_le) hCy
        _ = ENNReal.ofReal c * ENNReal.ofReal (U ^ (-(n + 2 : ℝ))) * Cx_full * Cy_tail := by ring
    calc KAB * eMixedLpNorm gY (conjExp p) (conjExp q) volume volume
        ≤ KAB * (ENNReal.ofReal c * ENNReal.ofReal (U ^ (-(n + 2 : ℝ))) * Cx_full * Cy_tail) :=
          mul_le_mul_of_nonneg_left hnorm_gY zero_le
      _ = KAB * ENNReal.ofReal c * ENNReal.ofReal (U ^ (-(n + 2 : ℝ))) * Cx_full * Cy_tail := by
          ring
  have hXY_sum :
      eMixedLpNorm (fun idx ↦ ‖atomX idx‖ₑ + ‖atomY idx‖ₑ) (conjExp p) (conjExp q)
          Measure.count Measure.count ≤
        MC * ENNReal.ofReal (U ^ (-(n + 2 : ℝ))) := by
    have hadd := eMixedLpNorm_add_le (μ := (Measure.count : Measure (Fin n → ℤ)))
      (ν := (Measure.count : Measure ℤ)) (f := fun idx ↦ ‖atomX idx‖ₑ)
      (g := fun idx ↦ ‖atomY idx‖ₑ) (one_le_conjExp hp) (one_le_conjExp hq)
      AEMeasurable.of_discrete.aestronglyMeasurable
    have heqX : eMixedLpNorm (fun idx ↦ ‖atomX idx‖ₑ) (conjExp p) (conjExp q)
        Measure.count Measure.count = eMixedSeqNorm atomX (conjExp p) (conjExp q) := by
      rw [eMixedSeqNorm_def]
      exact le_antisymm
        (eMixedLpNorm_mono_enorm_ae AEMeasurable.of_discrete.aestronglyMeasurable
          (Eventually.of_forall fun idx ↦ by rw [eNorm_eq_self]) (conjExp p) (conjExp q))
        (eMixedLpNorm_mono_enorm_ae AEMeasurable.of_discrete.aestronglyMeasurable
          (Eventually.of_forall fun idx ↦ by rw [eNorm_eq_self]) (conjExp p) (conjExp q))
    have heqY : eMixedLpNorm (fun idx ↦ ‖atomY idx‖ₑ) (conjExp p) (conjExp q)
        Measure.count Measure.count = eMixedSeqNorm atomY (conjExp p) (conjExp q) := by
      rw [eMixedSeqNorm_def]
      exact le_antisymm
        (eMixedLpNorm_mono_enorm_ae AEMeasurable.of_discrete.aestronglyMeasurable
          (Eventually.of_forall fun idx ↦ by rw [eNorm_eq_self]) (conjExp p) (conjExp q))
        (eMixedLpNorm_mono_enorm_ae AEMeasurable.of_discrete.aestronglyMeasurable
          (Eventually.of_forall fun idx ↦ by rw [eNorm_eq_self]) (conjExp p) (conjExp q))
    rw [heqX, heqY] at hadd
    refine hadd.trans ((add_le_add hX_bd hY_bd).trans_eq ?_)
    dsimp only [MC]
    ring
  have htsum_bound :
      ‖f (u, v) - ∑ idx ∈ S N, cseq idx *
          frameAtom n K p q η (x idx.1, y idx.2) (u, v)‖ₑ ≤
        eMixedSeqNorm cseq p q * (MC * ENNReal.ofReal (U ^ (-(n + 2 : ℝ)))) := by
    rw [hdiff_eq]
    refine eNorm_tsum_le_tsum_eNorm.trans ?_
    have heq_sub : ∑' idx : ↑((S N : Set (Idx n))ᶜ),
          ‖cseq idx.1 * frameAtom n K p q η (x idx.1.1, y idx.1.2) (u, v)‖ₑ =
        ∑' idx : Idx n, ((S N : Set (Idx n))ᶜ).indicator
          (fun i ↦ ‖cseq i * frameAtom n K p q η (x i.1, y i.2) (u, v)‖ₑ) idx :=
      tsum_subtype (s := ((S N : Set (Idx n))ᶜ))
        (f := fun i ↦ ‖cseq i * frameAtom n K p q η (x i.1, y i.2) (u, v)‖ₑ)
    rw [heq_sub]
    refine (tsum_le_tsum hle_split).trans ?_
    refine (tsum_mul_le_eMixedSeqNorm_mul hp hq
      (fun idx ↦ ‖cseq idx‖ₑ) (fun idx ↦ ‖atomX idx‖ₑ + ‖atomY idx‖ₑ)).trans ?_
    rw [show eMixedLpNorm (fun idx ↦ ‖cseq idx‖ₑ) p q Measure.count Measure.count =
        eMixedSeqNorm cseq p q by
      rw [eMixedSeqNorm_def]
      exact le_antisymm
        (eMixedLpNorm_mono_enorm_ae AEMeasurable.of_discrete.aestronglyMeasurable
          (Eventually.of_forall fun idx ↦ by rw [eNorm_eq_self]) p q)
        (eMixedLpNorm_mono_enorm_ae AEMeasurable.of_discrete.aestronglyMeasurable
          (Eventually.of_forall fun idx ↦ by rw [eNorm_eq_self]) p q)]
    exact mul_le_mul_of_nonneg_left hXY_sum zero_le
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hcseq_ne (ENNReal.mul_ne_top hMC.ne ENNReal.ofReal_ne_top)) htsum_bound
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hU.le _),
    show (eMixedSeqNorm cseq p q).toReal = mixedSeqNorm cseq p q by
      rw [mixedSeqNorm_def, mixedLpNorm_def, eMixedSeqNorm_def]] at hreal
  refine hreal.trans ?_
  calc mixedSeqNorm cseq p q * (MC.toReal * U ^ (-(n + 2 : ℝ)))
      ≤ (B * mixedFunNorm n f p q) * (MC.toReal * U ^ (-(n + 2 : ℝ))) :=
        mul_le_mul_of_nonneg_right hc_bd
          (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hU.le _))
    _ = (B * MC.toReal) * U ^ (-(n + 2 : ℝ)) * mixedFunNorm n f p q := by ring
    _ ≤ M₀ * U ^ (-(n + 2 : ℝ)) * mixedFunNorm n f p q := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
          (Real.rpow_nonneg hU.le _)) (mixedFunNorm_nonneg _ _ _ _)

/-- Every finite linear combination of frame atoms centered inside `cube n N N` lies in `V_N`. -/
theorem frameAtom_mem_finiteDimSubspace {n : ℕ}
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ} {p q : ℝ≥0∞}
    {η N : ℝ} {x : (Fin n → ℤ) → (Fin n → ℝ)} {y : ℤ → ℝ} {T : Finset ((Fin n → ℤ) × ℤ)}
    (hT : ∀ idx ∈ T, (x idx.1, y idx.2) ∈ cube n N N) (c : (Fin n → ℤ) × ℤ → ℝ) :
    (fun z ↦ ∑ idx ∈ T, c idx * frameAtom n K p q η (x idx.1, y idx.2) z) ∈
      finiteDimSubspace n K p q η N x y := by
  have hfun : (fun z ↦ ∑ idx ∈ T, c idx * frameAtom n K p q η (x idx.1, y idx.2) z) =
      ∑ idx ∈ T, c idx • frameAtom n K p q η (x idx.1, y idx.2) := by
    ext z; simp
  rw [hfun]
  have hmem : ∑ idx ∈ T, c idx • frameAtom n K p q η (x idx.1, y idx.2) ∈ Submodule.span ℝ
      {f : Pt n → ℝ | ∃ i : Fin n → ℤ, ∃ j : ℤ,
        (x i, y j) ∈ cube n N N ∧ f = frameAtom n K p q η (x i, y j)} :=
    Submodule.sum_mem _ fun idx hidx ↦
      Submodule.smul_mem _ (c idx) (Submodule.subset_span ⟨idx.1, idx.2, hT idx hidx, rfl⟩)
  exact hmem

/-- Uniform pointwise and `L^{∞, ∞}(C_{R, S})` finite-dimensional approximation on
`reproducingSubspace n K p q`, linear in `‖f‖_{L^{p, q}}`. -/
theorem lemma3_1_sup_linear {n : ℕ} (hn : 0 < n)
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {c α β : ℝ} (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K p q) :
    ∃ (η : ℝ) (x : (Fin n → ℤ) → (Fin n → ℝ)) (y : ℤ → ℝ)
      (ψ : ((Fin n → ℤ) × ℤ) → ((Fin n → ℝ) × ℝ) → ℝ) (A B : ℝ)
      (S : ℝ → Finset ((Fin n → ℤ) × ℤ)) (M₀ : ℝ),
      0 < η ∧ η < 2 / (n : ℝ) ∧ IsRelSeparated n x y η ∧ HasGap n x y η ∧ 1 ≤ gridDensity n x y ∧
      (∀ N idx, idx ∈ S N ↔ (x idx.1, y idx.2) ∈ cube n N N) ∧
      (∀ idx : (Fin n → ℤ) × ℤ, MemMixedFun n (frameAtom n K p q η (x idx.1, y idx.2)) p q) ∧
      (∀ idx, MemMixedFun n (ψ idx) (conjExp p) (conjExp q)) ∧
      0 < A ∧ 0 < B ∧ 0 < M₀ ∧
      (∀ f ∈ reproducingSubspace n K p q,
        (∀ z, HasSum (fun idx ↦
          (∫ w, f w * ψ idx w ∂((volume : Measure (Fin n → ℝ)).prod volume)) *
            frameAtom n K p q η (x idx.1, y idx.2) z) (f z)) ∧
        A * mixedFunNorm n f p q ≤
          mixedSeqNorm (fun idx ↦
            ∫ w, f w * ψ idx w ∂((volume : Measure (Fin n → ℝ)).prod volume)) p q ∧
        mixedSeqNorm (fun idx ↦
            ∫ w, f w * ψ idx w ∂((volume : Measure (Fin n → ℝ)).prod volume)) p q ≤
          B * mixedFunNorm n f p q) ∧
      (∀ R S₀ N : ℝ, 0 ≤ R → 0 ≤ S₀ → 0 < (N - R - S₀) / 2 - 1 / (n : ℝ) →
        ∀ f ∈ reproducingSubspace n K p q,
          (∀ z ∈ cube n R S₀,
            |f z - ∑ idx ∈ S N,
                (∫ w, f w * ψ idx w ∂((volume : Measure (Fin n → ℝ)).prod volume)) *
                  frameAtom n K p q η (x idx.1, y idx.2) z| ≤
              M₀ * ((N - R - S₀) / 2 - 1 / (n : ℝ)) ^ (-(n + 2 : ℝ)) *
                mixedFunNorm n f p q) ∧
          mixedCubeNorm n R S₀ (fun z ↦ f z - ∑ idx ∈ S N,
                (∫ w, f w * ψ idx w ∂((volume : Measure (Fin n → ℝ)).prod volume)) *
                  frameAtom n K p q η (x idx.1, y idx.2) z) ∞ ∞ ≤
            M₀ * ((N - R - S₀) / 2 - 1 / (n : ℝ)) ^ (-(n + 2 : ℝ)) *
              mixedFunNorm n f p q) := by
  obtain ⟨η, x, y, ψ, A, B, _, _, S, hη, hηn, hrel, hgap, hdens, hS, hatom, hψ,
    hA, hB, _, _, hframe⟩ :=
    exists_frameDecomposition hn hp hq hptop hqtop hsym hdec hreg hIdem
  obtain ⟨M₀, hM₀, htail⟩ := frame_tail_pointwise_of_data hn hp hq hdec hreg hη hηn hrel
    ψ A B hA hB S hS (fun f hf ↦ ⟨(hframe f hf).1, (hframe f hf).2.2.1.1,
      (hframe f hf).2.2.1.2⟩)
  refine ⟨η, x, y, ψ, A, B, S, M₀, hη, hηn, hrel, hgap, hdens, hS, hatom, hψ, hA, hB, hM₀,
    fun f hf ↦ ⟨(hframe f hf).1, (hframe f hf).2.2.1.1, (hframe f hf).2.2.1.2⟩,
    fun R S₀ N hR hS₀ hU f hf ↦ ?_⟩
  have hpt := htail R S₀ N hR hS₀ hU f hf
  refine ⟨hpt, ?_⟩
  have hmeas : AEStronglyMeasurable (fun z ↦ f z - ∑ idx ∈ S N,
      (∫ w, f w * ψ idx w ∂measR n) * frameAtom n K p q η (x idx.1, y idx.2) z) (measR n) := by
    have hf_m := ((memMixedFun_iff _ _ _ _).1 hf.1).1
    have hsum_m : AEStronglyMeasurable (fun z ↦ ∑ idx ∈ S N,
        (∫ w, f w * ψ idx w ∂measR n) * frameAtom n K p q η (x idx.1, y idx.2) z) (measR n) := by
      rw [show (fun z ↦ ∑ idx ∈ S N,
          (∫ w, f w * ψ idx w ∂measR n) * frameAtom n K p q η (x idx.1, y idx.2) z) =
          ∑ idx ∈ S N, fun z ↦
            (∫ w, f w * ψ idx w ∂measR n) * frameAtom n K p q η (x idx.1, y idx.2) z from
        funext fun z ↦ (Finset.sum_apply z (S N) (fun idx z ↦
          (∫ w, f w * ψ idx w ∂measR n) * frameAtom n K p q η (x idx.1, y idx.2) z)).symm]
      exact Finset.aestronglyMeasurable_sum (S N) fun idx _ ↦
        (((memMixedFun_iff _ _ _ _).1 (hatom idx)).1).const_mul (∫ w, f w * ψ idx w ∂measR n)
    exact hf_m.sub hsum_m
  exact eMixedCubeNorm_le_of_bound hmeas
    (mul_nonneg (mul_nonneg hM₀.le (Real.rpow_nonneg hU.le _)) (mixedFunNorm_nonneg _ _ _ _))
    hpt

/-- Uniform `L^{∞, ∞}(C_{R, S})` finite-dimensional `V_N` approximation bound with the sharp
`(M₀ / ε)^{1 / (n + 2)}` threshold on `N`. -/
theorem lemma3_1_sup_repaired {n : ℕ} (hn : 0 < n)
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {c α β : ℝ} (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K p q) :
    ∃ (η : ℝ) (x : (Fin n → ℤ) → (Fin n → ℝ)) (y : ℤ → ℝ)
      (ψ : ((Fin n → ℤ) × ℤ) → ((Fin n → ℝ) × ℝ) → ℝ) (S : ℝ → Finset ((Fin n → ℤ) × ℤ)) (M₀ : ℝ),
      0 < η ∧ η < 2 / (n : ℝ) ∧ IsRelSeparated n x y η ∧ 1 ≤ gridDensity n x y ∧
      (∀ N idx, idx ∈ S N ↔ (x idx.1, y idx.2) ∈ cube n N N) ∧
      0 < M₀ ∧
      ∀ R S₀ N ε : ℝ, 0 ≤ R → 0 ≤ S₀ → 0 < ε →
        R + S₀ + 2 / (n : ℝ) + 2 * (M₀ / ε) ^ (1 / (n + 2 : ℝ)) < N →
        ∀ f ∈ reproducingSubspace n K p q, mixedFunNorm n f p q = 1 →
          (∀ z ∈ cube n R S₀,
            |f z - ∑ idx ∈ S N,
                (∫ w, f w * ψ idx w ∂((volume : Measure (Fin n → ℝ)).prod volume)) *
                  frameAtom n K p q η (x idx.1, y idx.2) z| < ε) ∧
          mixedCubeNorm n R S₀ (fun z ↦ f z - ∑ idx ∈ S N,
                (∫ w, f w * ψ idx w ∂((volume : Measure (Fin n → ℝ)).prod volume)) *
                  frameAtom n K p q η (x idx.1, y idx.2) z) ∞ ∞ < ε := by
  obtain ⟨η, x, y, ψ, _, _, S, M₀, hη, hηn, hrel, _, hdens, hS, _, _, _, _, hM₀, _, hlin⟩ :=
    lemma3_1_sup_linear hn hp hq hptop hqtop hsym hdec hreg hIdem
  refine ⟨η, x, y, ψ, S, M₀, hη, hηn, hrel, hdens, hS, hM₀,
    fun R S₀ N ε hR hS₀ hε hN f hf hfnorm ↦ ?_⟩
  set U : ℝ := (N - R - S₀) / 2 - 1 / (n : ℝ)
  have hU_gt : (M₀ / ε) ^ (1 / (n + 2 : ℝ)) < U := by
    dsimp only [U]
    linarith [show (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]
  have hU_pos : 0 < U := lt_trans (Real.rpow_pos_of_pos (div_pos hM₀ hε) _) hU_gt
  have hpow_gt : M₀ / ε < U ^ (n + 2 : ℝ) := by
    have hn2 : (0 : ℝ) < n + 2 := by positivity
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (div_pos hM₀ hε).le _) hU_gt hn2
    rwa [← Real.rpow_mul (div_pos hM₀ hε).le, one_div_mul_cancel hn2.ne', Real.rpow_one] at hpow
  have hlt : M₀ * U ^ (-(n + 2 : ℝ)) < ε := by
    rw [Real.rpow_neg hU_pos.le, ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hU_pos _)]
    rw [div_lt_iff₀ hε] at hpow_gt
    linarith
  obtain ⟨hpt, hcube⟩ := hlin R S₀ N hR hS₀ hU_pos f hf
  rw [hfnorm, mul_one] at hpt hcube
  exact ⟨fun z hz ↦ (hpt z hz).trans_lt hlt, hcube.trans_lt hlt⟩

/-- `L^{p, q}(C_{R, S})` finite-dimensional `V_N` approximation bound with the sharp
`(M₀ R^{n / p} S^{1 / q} / ε)^{1 / (n + 2)}` threshold on `N`. -/
theorem lemma3_1_repaired {n : ℕ} (hn : 0 < n)
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {c α β : ℝ} (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K p q) :
    ∃ (η : ℝ) (x : (Fin n → ℤ) → (Fin n → ℝ)) (y : ℤ → ℝ)
      (ψ : ((Fin n → ℤ) × ℤ) → ((Fin n → ℝ) × ℝ) → ℝ) (S : ℝ → Finset ((Fin n → ℤ) × ℤ)) (M₀ : ℝ),
      0 < η ∧ η < 2 / (n : ℝ) ∧ IsRelSeparated n x y η ∧ 1 ≤ gridDensity n x y ∧
      (∀ N idx, idx ∈ S N ↔ (x idx.1, y idx.2) ∈ cube n N N) ∧
      0 < M₀ ∧
      ∀ R S₀ N ε : ℝ, 0 ≤ R → 0 ≤ S₀ → 0 < ε →
        R + S₀ + 2 / (n : ℝ) +
          2 * (M₀ * R ^ ((n : ℝ) / p.toReal) * S₀ ^ (1 / q.toReal) / ε) ^ (1 / (n + 2 : ℝ)) < N →
        ∀ f ∈ reproducingSubspace n K p q, mixedFunNorm n f p q = 1 →
          mixedCubeNorm n R S₀ (fun z ↦ f z - ∑ idx ∈ S N,
                (∫ w, f w * ψ idx w ∂((volume : Measure (Fin n → ℝ)).prod volume)) *
                  frameAtom n K p q η (x idx.1, y idx.2) z) p q < ε := by
  obtain ⟨η, x, y, ψ, _, _, S, M₀, hη, hηn, hrel, _, hdens, hS, hatom, _, _, _, hM₀, _, hlin⟩ :=
    lemma3_1_sup_linear hn hp hq hptop hqtop hsym hdec hreg hIdem
  refine ⟨η, x, y, ψ, S, M₀, hη, hηn, hrel, hdens, hS, hM₀,
    fun R S₀ N ε hR hS₀ hε hN f hf hfnorm ↦ ?_⟩
  set vol : ℝ := R ^ ((n : ℝ) / p.toReal) * S₀ ^ (1 / q.toReal)
  have hvol_nn : 0 ≤ vol := mul_nonneg (Real.rpow_nonneg hR _) (Real.rpow_nonneg hS₀ _)
  set U : ℝ := (N - R - S₀) / 2 - 1 / (n : ℝ)
  have hU_gt : (M₀ * vol / ε) ^ (1 / (n + 2 : ℝ)) < U := by
    dsimp only [U, vol]
    rw [← mul_assoc M₀]
    linarith [show (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]
  have hU_pos : 0 < U := lt_of_le_of_lt (Real.rpow_nonneg (by positivity) _) hU_gt
  obtain ⟨hpt, _⟩ := hlin R S₀ N hR hS₀ hU_pos f hf
  rw [hfnorm, mul_one] at hpt
  have hmeas : AEStronglyMeasurable (fun z ↦ f z - ∑ idx ∈ S N,
      (∫ w, f w * ψ idx w ∂measR n) * frameAtom n K p q η (x idx.1, y idx.2) z) (measR n) := by
    have hf_m := ((memMixedFun_iff _ _ _ _).1 hf.1).1
    have hsum_m : AEStronglyMeasurable (fun z ↦ ∑ idx ∈ S N,
        (∫ w, f w * ψ idx w ∂measR n) * frameAtom n K p q η (x idx.1, y idx.2) z) (measR n) := by
      rw [show (fun z ↦ ∑ idx ∈ S N,
          (∫ w, f w * ψ idx w ∂measR n) * frameAtom n K p q η (x idx.1, y idx.2) z) =
          ∑ idx ∈ S N, fun z ↦
            (∫ w, f w * ψ idx w ∂measR n) * frameAtom n K p q η (x idx.1, y idx.2) z from
        funext fun z ↦ (Finset.sum_apply z (S N) (fun idx z ↦
          (∫ w, f w * ψ idx w ∂measR n) * frameAtom n K p q η (x idx.1, y idx.2) z)).symm]
      exact Finset.aestronglyMeasurable_sum (S N) fun idx _ ↦
        (((memMixedFun_iff _ _ _ _).1 (hatom idx)).1).const_mul (∫ w, f w * ψ idx w ∂measR n)
    exact hf_m.sub hsum_m
  have hcube := mixedCubeNorm_le_vol_mul_top (p := p) (q := q) hR hS₀ hmeas
    (mul_nonneg hM₀.le (Real.rpow_nonneg hU_pos.le _)) hpt
  refine hcube.trans_lt ?_
  have hrpow_lt : M₀ * U ^ (-(n + 2 : ℝ)) * vol < ε := by
    rcases eq_or_lt_of_le hvol_nn with hvol0 | hvol_pos
    · simpa [← hvol0, mul_assoc] using hε
    have hn2 : (0 : ℝ) < n + 2 := by positivity
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hU_gt hn2
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hn2.ne', Real.rpow_one] at hpow
    rw [Real.rpow_neg hU_pos.le, mul_assoc, mul_comm (U ^ (n + 2 : ℝ))⁻¹ vol, ← mul_assoc,
      ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hU_pos _)]
    rw [div_lt_iff₀ hε] at hpow
    linarith
  simpa only [vol, mul_assoc] using hrpow_lt

end KernelTailAndLemma3_1

end Papers.arxiv_2102_08632
