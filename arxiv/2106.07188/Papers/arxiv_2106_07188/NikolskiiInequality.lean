module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabdolla Akishev, "On exact estimates of
   the order of approximation of functions of several variables in the anisotropic
   Lorentz-Zygmund space", arXiv:2106.07188, https://arxiv.org/abs/2106.07188, DOI:
   https://doi.org/10.62918/hjma.v4i1.51. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalSpaces.MixedBesov.Basic
public import Papers.arxiv_2106_07188.DyadicBlocks

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Monomial

/-!
# Multivariate Periodic Nikol'skii Inequality in Anisotropic Lorentz–Zygmund Spaces

This module formalizes the iterated mixed Lebesgue norm `L^{r̄}(𝕋^m)`, its exact recursive duality,
the multivariate de la Vallée Poussin kernel and hybrid Young inequalities, and the multivariate
periodic Nikol'skii inequality from `L*_{p̄, ᾱ, τ̄}(𝕋^m)` into `L^{r̄}(𝕋^m)` for
`1 < p_j < r_j < ∞`, `1 < τ_j < ∞`, and `α_j ∈ ℝ`, under standard Lean axioms.

## Main declarations

* Iterated mixed Lebesgue norm (`eIteratedMixedLpNorm`): `eIteratedMixedLpNorm_fin_zero`,
  `eIteratedMixedLpNorm_succ`, `eIteratedMixedLpNorm_zero`, `eIteratedMixedLpNorm_mono`,
  `eIteratedMixedLpNorm_mono_ae`, `eIteratedMixedLpNorm_congr_ae`, `eIteratedMixedLpNorm_const_mul`,
  `eIteratedMixedLpNorm_const_mul_ne_top`, `measurable_eIteratedMixedLpNorm_prod`,
  `eIteratedMixedLpNorm_add_le`, `eIteratedMixedLpNorm_tsum_le`, `eIteratedMixedLpNorm_integral_le`.
* Iterated Chebyshev inequality: `decreasingRearrangement_le_rpow_lintegral`,
  `iteratedRearrangement_le_eIteratedMixedLpNorm`.
* Exact recursive `L^{r̄}` dualizer: `eIteratedMixedLpNorm_le_of_forall_lintegral_mul_le`.
* Multivariate de la Vallée Poussin kernel and hybrid Young bounds: `freqBox`,
  `dyadicShell_subset_freqBox`, `vpKernelMulti`, `eIteratedHybridLpNorm`,
  `iteratedRearrangement_le_eIteratedHybridLpNorm`, `eIteratedHybridLpNorm_vpKernelMulti_le`,
  `iteratedRearrangement_vpKernelMulti_le`.
* Multivariate periodic Nikol'skii inequality:
  `eIteratedMixedLpNorm_trigPoly_le_eAnisotropicLZNorm`, `eIteratedMixedLpNorm_dyadicBlock_le`.

## Source correspondence

Corresponds to the multivariate periodic Nikol'skii inequality in the anisotropic
Lorentz–Zygmund space used in Section 2 of G. Akishev, `arXiv:2106.07188v2`
(`main.tex`, lines 1239–1246).

## Formalization notes

None.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_07188

section PrivateHelpers

private noncomputable def snocMeasurableEquiv (X : Type*) [MeasurableSpace X] (m : ℕ) :
    X × (Fin m → X) ≃ᵐ (Fin (m + 1) → X) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) (Fin.last m)).symm

private lemma snocMeasurableEquiv_apply (X : Type*) [MeasurableSpace X] (m : ℕ)
    (p : X × (Fin m → X)) : snocMeasurableEquiv X m p = Fin.snoc p.2 p.1 :=
  Fin.insertNth_last' p.1 p.2

private lemma volume_preserving_snoc (X : Type*) [MeasureSpace X]
    [SigmaFinite (volume : Measure X)] (m : ℕ) :
    MeasurePreserving (snocMeasurableEquiv X m) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) (Fin.last m)).symm

private lemma measurable_snoc {X : Type*} [MeasurableSpace X] {m : ℕ} :
    Measurable (fun p : (Fin m → X) × X ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2) := by
  rw [show (fun p : (Fin m → X) × X ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2) =
      (snocMeasurableEquiv X m) ∘ Prod.swap by ext ⟨_, _⟩ i; simp [snocMeasurableEquiv_apply]]
  exact (snocMeasurableEquiv X m).measurable.comp measurable_swap

private lemma measurable_snoc_const {X : Type*} [MeasurableSpace X] {m : ℕ} (xLast : X) :
    Measurable (fun xInit : Fin m → X ↦ Fin.snoc (α := fun _ ↦ X) xInit xLast) :=
  measurable_snoc.comp (measurable_id.prodMk measurable_const)

private lemma measurable_snoc_swap {X : Type*} [MeasurableSpace X] {m : ℕ} :
    Measurable (fun p : X × (Fin m → X) ↦ Fin.snoc (α := fun _ ↦ X) p.2 p.1) :=
  measurable_snoc.comp measurable_swap

private lemma continuous_snoc {X : Type*} [TopologicalSpace X] {m : ℕ} :
    Continuous (fun p : (Fin m → X) × X ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2) :=
  continuous_pi fun i ↦ Fin.lastCases (by simp only [Fin.snoc_last]; fun_prop)
    (fun j ↦ by simp only [Fin.snoc_castSucc]; fun_prop) i

private lemma continuous_snoc_const {X : Type*} [TopologicalSpace X] {m : ℕ} (xLast : X) :
    Continuous (fun xInit : Fin m → X ↦ Fin.snoc (α := fun _ ↦ X) xInit xLast) :=
  continuous_snoc.comp (continuous_id.prodMk continuous_const)

private lemma continuous_snoc_swap {X : Type*} [TopologicalSpace X] {m : ℕ} :
    Continuous (fun p : X × (Fin m → X) ↦ Fin.snoc (α := fun _ ↦ X) p.2 p.1) :=
  continuous_snoc.comp continuous_swap

private lemma measurable_init {X : Type*} [MeasurableSpace X] {m : ℕ} :
    Measurable (Fin.init : (Fin (m + 1) → X) → (Fin m → X)) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castSucc i)

private lemma lintegral_snoc_eq {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    {m : ℕ} {f : (Fin (m + 1) → X) → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ x : Fin (m + 1) → X, f x =
      ∫⁻ xLast : X, ∫⁻ xInit : Fin m → X, f (Fin.snoc xInit xLast) := by
  have hmp := volume_preserving_snoc X m
  rw [← hmp.lintegral_comp_emb (snocMeasurableEquiv X m).measurableEmbedding,
    Measure.volume_eq_prod, lintegral_prod (fun a ↦ f (snocMeasurableEquiv X m a))
      (hf.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)]
  exact lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ by rw [snocMeasurableEquiv_apply]

private lemma ae_snoc_of_ae {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    {m : ℕ} {P : (Fin (m + 1) → X) → Prop} (hP : ∀ᵐ x : Fin (m + 1) → X, P x) :
    ∀ᵐ xLast : X, ∀ᵐ xInit : Fin m → X, P (Fin.snoc xInit xLast) :=
  Measure.ae_ae_of_ae_prod (p := fun q : X × (Fin m → X) ↦ P (Fin.snoc q.2 q.1))
    (((volume_preserving_snoc X m).quasiMeasurePreserving.ae hP).mono fun p hp ↦ by
      rwa [← snocMeasurableEquiv_apply])

private lemma rpow_one_div_cancel {a : ℝ≥0∞} {r : ℝ} (hr : r ≠ 0) : (a ^ r) ^ (1 / r) = a := by
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hr, ENNReal.rpow_one]

private lemma one_div_rpow_cancel {a : ℝ≥0∞} {r : ℝ} (hr : r ≠ 0) : (a ^ (1 / r)) ^ r = a := by
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hr, ENNReal.rpow_one]

private lemma rpow_iSup_nat (a : ℕ → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ n : ℕ, a n) ^ p = ⨆ n : ℕ, a n ^ p := by
  refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.rpow_le_rpow (le_iSup _ n) hp.le)
  have hle (n : ℕ) : a n ≤ (⨆ k : ℕ, a k ^ p) ^ (1 / p) := by
    simpa only [rpow_one_div_cancel hp.ne'] using
      ENNReal.rpow_le_rpow (le_iSup (fun k ↦ a k ^ p) n) (one_div_nonneg.2 hp.le)
  simpa only [one_div_rpow_cancel hp.ne'] using ENNReal.rpow_le_rpow (iSup_le hle) hp.le

private lemma lintegral_Lp_tsum_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    (hp : 1 ≤ p) {F : ℕ → α → ℝ≥0∞} (hF : ∀ n, Measurable (F n)) :
    (∫⁻ x, (∑' n, F n x) ^ p ∂μ) ^ (1 / p) ≤ ∑' n, (∫⁻ x, F n x ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let S : ℕ → α → ℝ≥0∞ := fun N x ↦ ∑ n ∈ Finset.range N, F n x
  have hS_meas (N : ℕ) : Measurable (S N) := Finset.measurable_sum _ fun n _ ↦ hF n
  have hS_mono : Monotone S := fun _ _ hmn _ ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hmn)
  have hfin (N : ℕ) :
      (∫⁻ x, S N x ^ p ∂μ) ^ (1 / p) ≤ ∑ n ∈ Finset.range N, (∫⁻ x, F n x ^ p ∂μ) ^ (1 / p) := by
    induction N with
    | zero => simp [S, hp0]
    | succ N ih =>
        rw [Finset.sum_range_succ, show S (N + 1) = S N + F N from
          funext fun _ ↦ Finset.sum_range_succ _ N]
        exact (ENNReal.lintegral_Lp_add_le (hS_meas N).aemeasurable (hF N).aemeasurable hp).trans
          (add_le_add ih le_rfl)
  have hbound (N : ℕ) : ∫⁻ x, S N x ^ p ∂μ ≤ (∑' n, (∫⁻ x, F n x ^ p ∂μ) ^ (1 / p)) ^ p := by
    have hsum := (hfin N).trans (ENNReal.tsum_eq_iSup_nat ▸ le_iSup (fun k ↦
      ∑ n ∈ Finset.range k, (∫⁻ x, F n x ^ p ∂μ) ^ (1 / p)) N)
    simpa only [one_div_rpow_cancel hp0.ne'] using ENNReal.rpow_le_rpow hsum hp0.le
  rw [show ∫⁻ x, (∑' n, F n x) ^ p ∂μ = ⨆ N : ℕ, ∫⁻ x, S N x ^ p ∂μ by
    rw [← lintegral_iSup (fun N ↦ (hS_meas N).pow_const p)
      (fun _ _ hmn x ↦ ENNReal.rpow_le_rpow (hS_mono hmn x) hp0.le)]
    exact lintegral_congr fun x ↦ by rw [ENNReal.tsum_eq_iSup_nat, rpow_iSup_nat _ hp0]]
  simpa only [rpow_one_div_cancel hp0.ne'] using
    ENNReal.rpow_le_rpow (iSup_le hbound) (one_div_nonneg.2 hp0.le)

private lemma holderConjugate_of_one_lt {r : ℝ} (hr : 1 < r) :
    r.HolderConjugate (r / (r - 1)) := by
  rw [Real.holderConjugate_iff]; refine ⟨hr, ?_⟩
  have hne : r - 1 ≠ 0 := sub_ne_zero.2 hr.ne'; field_simp; ring

private lemma rpow_mul_rpow_sub_one_inv {r : ℝ} (hr : 1 < r) {N : ℝ≥0∞} (hN0 : N ≠ 0)
    (hN_lt : N < ∞) : N ^ r * (N ^ (r - 1))⁻¹ = N := by
  have hr1 : 0 < r - 1 := sub_pos.2 hr
  have hadd : N ^ r = N * N ^ (r - 1) := by
    conv_lhs => rw [show r = 1 + (r - 1) by ring]
    rw [ENNReal.rpow_add_of_nonneg 1 (r - 1) zero_le_one hr1.le, ENNReal.rpow_one]
  rw [hadd, mul_assoc, ENNReal.mul_inv_cancel
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hN0) hN_lt.ne).ne'
    (ENNReal.rpow_lt_top_of_nonneg hr1.le hN_lt.ne).ne, mul_one]

private lemma lintegral_rpow_le_of_forall_lintegral_mul_le_bdd {r : ℝ} (hr : 1 < r)
    {u : UnitAddCircle → ℝ≥0∞} (hu : Measurable u) {B : ℝ≥0∞} (hB : B < ∞) (huB : ∀ x, u x ≤ B)
    {M : ℝ≥0∞}
    (hM : ∀ h : UnitAddCircle → ℝ≥0∞, Measurable h →
      ∫⁻ x, u x * h x ≤ M * (∫⁻ x, h x ^ (r / (r - 1))) ^ (1 / (r / (r - 1)))) :
    (∫⁻ x, u x ^ r) ^ (1 / r) ≤ M := by
  have hr0 : 0 < r := zero_lt_one.trans hr; have hr1 : 0 < r - 1 := sub_pos.2 hr
  set r' : ℝ := r / (r - 1); have hr'0 : 0 < r' := div_pos hr0 hr1
  have hmul_eq : (r - 1) * r' = r := by dsimp [r']; field_simp [hr1.ne']
  set N : ℝ≥0∞ := (∫⁻ x, u x ^ r) ^ (1 / r)
  rcases eq_or_ne N 0 with hN0 | hN0
  · rw [hN0]; exact zero_le
  have hN_lt : N < ∞ := by
    have hle : ∫⁻ x, u x ^ r ≤ B ^ r :=
      (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (huB x) hr0.le).trans_eq (by simp)
    exact (by simpa only [rpow_one_div_cancel hr0.ne'] using
      ENNReal.rpow_le_rpow hle (one_div_nonneg.2 hr0.le) : N ≤ B).trans_lt hB
  have hN_pow : ∫⁻ x, u x ^ r = N ^ r := (one_div_rpow_cancel hr0.ne').symm
  set h : UnitAddCircle → ℝ≥0∞ := fun x ↦ u x ^ (r - 1) / N ^ (r - 1)
  have hh_norm : (∫⁻ x, h x ^ r') ^ (1 / r') = 1 := by
    simp_rw [show ∀ x, h x ^ r' = u x ^ r * (N ^ r)⁻¹ from fun x ↦ by
      dsimp [h]; rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hr'0.le, ENNReal.inv_rpow,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hmul_eq]]
    rw [lintegral_mul_const _ (hu.pow_const r), hN_pow,
      ENNReal.mul_inv_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.2 hN0) hN_lt.ne).ne'
        (ENNReal.rpow_lt_top_of_nonneg hr0.le hN_lt.ne).ne, ENNReal.one_rpow]
  have huh : ∫⁻ x, u x * h x = N := by
    simp_rw [show ∀ x, u x * h x = u x ^ r * (N ^ (r - 1))⁻¹ from fun x ↦ by
      dsimp [h]; rw [div_eq_mul_inv, ← mul_assoc, show u x * u x ^ (r - 1) = u x ^ r by
        conv_rhs => rw [show r = 1 + (r - 1) by ring]
        rw [ENNReal.rpow_add_of_nonneg 1 (r - 1) zero_le_one hr1.le, ENNReal.rpow_one]]]
    rw [lintegral_mul_const _ (hu.pow_const r), hN_pow]
    exact rpow_mul_rpow_sub_one_inv hr hN0 hN_lt
  exact huh ▸ (hM h ((hu.pow_const _).div_const _)).trans_eq (by rw [hh_norm, mul_one])

private lemma lintegral_rpow_le_of_forall_lintegral_mul_le {r : ℝ} (hr : 1 < r)
    {u : UnitAddCircle → ℝ≥0∞} (hu : Measurable u) {M : ℝ≥0∞}
    (hM : ∀ h : UnitAddCircle → ℝ≥0∞, Measurable h →
      ∫⁻ x, u x * h x ≤ M * (∫⁻ x, h x ^ (r / (r - 1))) ^ (1 / (r / (r - 1)))) :
    (∫⁻ x, u x ^ r) ^ (1 / r) ≤ M := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  let uK : ℕ → UnitAddCircle → ℝ≥0∞ := fun k x ↦ min (u x) (k : ℝ≥0∞)
  have huK_meas (k : ℕ) : Measurable (uK k) := hu.min measurable_const
  have hpow_k (k : ℕ) : ∫⁻ x, uK k x ^ r ≤ M ^ r := by
    have hle := lintegral_rpow_le_of_forall_lintegral_mul_le_bdd hr (huK_meas k)
      (ENNReal.natCast_lt_top k) (fun _ ↦ min_le_right _ _) fun h hh ↦
      (lintegral_mono fun x ↦ mul_le_mul_left (min_le_left _ _) _).trans (hM h hh)
    simpa only [one_div_rpow_cancel hr0.ne'] using ENNReal.rpow_le_rpow hle hr0.le
  rw [show ∫⁻ x, u x ^ r = ⨆ k : ℕ, ∫⁻ x, uK k x ^ r by
    rw [← lintegral_iSup (fun k ↦ (huK_meas k).pow_const r) (fun _ _ hmn x ↦
      ENNReal.rpow_le_rpow (min_le_min_left _ (Nat.cast_le.2 hmn)) hr0.le)]
    refine lintegral_congr fun x ↦ ?_
    rw [show u x = ⨆ k : ℕ, uK k x by simp [uK, ← inf_iSup_eq, ENNReal.iSup_natCast],
      rpow_iSup_nat _ hr0]]
  simpa only [rpow_one_div_cancel hr0.ne'] using
    ENNReal.rpow_le_rpow (iSup_le hpow_k) (one_div_nonneg.2 hr0.le)

private lemma lintegral_Lp_integral_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SFinite ν] {r : ℝ} (hr : 1 ≤ r) {G : Ω × UnitAddCircle → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ x : UnitAddCircle, (∫⁻ y : Ω, G (y, x) ∂ν) ^ r) ^ (1 / r) ≤
      ∫⁻ y : Ω, (∫⁻ x : UnitAddCircle, G (y, x) ^ r) ^ (1 / r) ∂ν := by
  have hGswap : Measurable (Function.uncurry fun (x : UnitAddCircle) (y : Ω) ↦ G (y, x)) :=
    hG.comp (measurable_snd.prodMk measurable_fst)
  rcases eq_or_lt_of_le hr with rfl | hr1
  · simp only [ENNReal.rpow_one, one_div_one]
    exact (lintegral_lintegral_swap (f := fun x y ↦ G (y, x)) hGswap.aemeasurable).le
  · have hconj := holderConjugate_of_one_lt hr1
    refine lintegral_rpow_le_of_forall_lintegral_mul_le hr1 hG.lintegral_prod_left' fun h hh ↦ ?_
    have hswap : Measurable (Function.uncurry fun (x : UnitAddCircle) (y : Ω) ↦ G (y, x) * h x) :=
      hGswap.mul (hh.comp measurable_fst)
    calc ∫⁻ x : UnitAddCircle, (∫⁻ y : Ω, G (y, x) ∂ν) * h x
        = ∫⁻ x : UnitAddCircle, ∫⁻ y : Ω, G (y, x) * h x ∂ν :=
          lintegral_congr fun _ ↦ (lintegral_mul_const _
            (hG.comp (measurable_id.prodMk measurable_const))).symm
      _ = ∫⁻ y : Ω, (∫⁻ x : UnitAddCircle, G (y, x) * h x) ∂ν :=
          lintegral_lintegral_swap (f := fun x y ↦ G (y, x) * h x) hswap.aemeasurable
      _ ≤ ∫⁻ y : Ω, (∫⁻ x : UnitAddCircle, G (y, x) ^ r) ^ (1 / r) *
            (∫⁻ x : UnitAddCircle, h x ^ (r / (r - 1))) ^ (1 / (r / (r - 1))) ∂ν :=
          lintegral_mono fun _ ↦ ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
            (hG.comp (measurable_const.prodMk measurable_id)).aemeasurable hh.aemeasurable
      _ = (∫⁻ y : Ω, (∫⁻ x : UnitAddCircle, G (y, x) ^ r) ^ (1 / r) ∂ν) *
            (∫⁻ x : UnitAddCircle, h x ^ (r / (r - 1))) ^ (1 / (r / (r - 1))) :=
          lintegral_mul_const _ (((hG.pow_const r).lintegral_prod_right').pow_const (1 / r))

private lemma lintegral_le_rpow_one_div_of_prob {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {r : ℝ} (hr : 1 ≤ r) {φ : α → ℝ≥0∞}
    (hφ : AEMeasurable φ μ) : ∫⁻ x, φ x ∂μ ≤ (∫⁻ x, φ x ^ r ∂μ) ^ (1 / r) := by
  rcases eq_or_lt_of_le hr with rfl | hr1
  · simp
  · simpa using ENNReal.lintegral_mul_le_Lp_mul_Lq μ (holderConjugate_of_one_lt hr1) hφ
      (aemeasurable_const : AEMeasurable (fun _ : α ↦ (1 : ℝ≥0∞)) μ)

private lemma lowerSemicontinuous_rpow_const {α : Type*} [TopologicalSpace α] {f : α → ℝ≥0∞}
    (hf : LowerSemicontinuous f) {r : ℝ} (hr : 0 < r) :
    LowerSemicontinuous fun x ↦ f x ^ r := fun x c hc ↦ by
  have hc' : c ^ (1 / r) < f x := by
    simpa only [rpow_one_div_cancel hr.ne'] using ENNReal.rpow_lt_rpow hc (one_div_pos.2 hr)
  filter_upwards [hf x (c ^ (1 / r)) hc'] with y hy
  simpa only [one_div_rpow_cancel hr.ne'] using ENNReal.rpow_lt_rpow hy hr

private lemma lowerSemicontinuous_const_mul_ennreal {α : Type*} [TopologicalSpace α]
    (c : ℝ≥0∞) {f : α → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous fun x ↦ c * f x := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simpa using lowerSemicontinuous_const
  rcases eq_or_ne c ∞ with rfl | hctop
  · intro x b hb; rcases eq_or_ne (f x) 0 with hfx | hfx
    · simp [hfx] at hb
    · filter_upwards [hf x 0 (pos_iff_ne_zero.2 hfx)] with y hy
      rw [ENNReal.top_mul hy.ne']; exact hb.trans_le le_top
  · intro x b hb
    have hb' : b / c < f x := (ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hctop)).2 (mul_comm c _ ▸ hb)
    filter_upwards [hf x (b / c) hb'] with y hy
    exact mul_comm (f y) c ▸ (ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hctop)).1 hy

private lemma lowerSemicontinuous_lintegral_rpow_one_div {Ω : Type*} [TopologicalSpace Ω]
    [FirstCountableTopology Ω] {H : Ω × UnitAddCircle → ℝ≥0∞}
    (hH : LowerSemicontinuous H) {r : ℝ} (hr : 0 < r) :
    LowerSemicontinuous fun ω : Ω ↦ (∫⁻ x : UnitAddCircle, H (ω, x) ^ r) ^ (1 / r) := by
  have hHr := lowerSemicontinuous_rpow_const hH hr
  refine lowerSemicontinuous_rpow_const ?_ (one_div_pos.2 hr)
  rw [lowerSemicontinuous_iff_le_liminf]; intro ω₀
  calc ∫⁻ x, H (ω₀, x) ^ r
      ≤ ∫⁻ x, liminf (fun ω ↦ H (ω, x) ^ r) (𝓝 ω₀) := lintegral_mono fun x ↦
          (hHr.comp (continuous_id.prodMk continuous_const)).le_liminf ω₀
    _ ≤ liminf (fun ω ↦ ∫⁻ x, H (ω, x) ^ r) (𝓝 ω₀) :=
        lintegral_liminf_le fun ω ↦ (hHr.comp (continuous_const.prodMk continuous_id)).measurable

end PrivateHelpers

/-! ### Part 1: Iterated Mixed Lebesgue Norm -/

section IteratedMixedLp

/-- Iterated mixed Lebesgue norm `‖f‖_{L^{r̄}(𝕋^m)}` with finite positive exponents `r : Fin m → ℝ`,
integrating coordinate `0` innermost and coordinate `m - 1` outermost. -/
@[expose] def eIteratedMixedLpNorm :
    ∀ {m : ℕ}, (Fin m → ℝ) → (UnitAddTorus (Fin m) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, f => f Fin.elim0
  | m + 1, r, f =>
      (∫⁻ xLast : UnitAddCircle,
        eIteratedMixedLpNorm (Fin.init r) (fun xInit ↦ f (Fin.snoc xInit xLast)) ^
          r (Fin.last m)) ^ (1 / r (Fin.last m))

/-- Base-dimension evaluation of `eIteratedMixedLpNorm`. -/
@[simp, grind =] theorem eIteratedMixedLpNorm_fin_zero (r : Fin 0 → ℝ)
    (f : UnitAddTorus (Fin 0) → ℝ≥0∞) : eIteratedMixedLpNorm r f = f Fin.elim0 := rfl

/-- Recursive step of `eIteratedMixedLpNorm` peeling off the outermost coordinate `Fin.last m`. -/
theorem eIteratedMixedLpNorm_succ {m : ℕ} (r : Fin (m + 1) → ℝ)
    (f : UnitAddTorus (Fin (m + 1)) → ℝ≥0∞) :
    eIteratedMixedLpNorm r f =
      (∫⁻ xLast : UnitAddCircle,
        eIteratedMixedLpNorm (Fin.init r) (fun xInit ↦ f (Fin.snoc xInit xLast)) ^
          r (Fin.last m)) ^ (1 / r (Fin.last m)) := rfl

/-- The iterated mixed Lebesgue norm of `0` vanishes when all exponents are positive. -/
@[simp] theorem eIteratedMixedLpNorm_zero :
    ∀ {m : ℕ} {r : Fin m → ℝ}, (∀ j, 0 < r j) →
      eIteratedMixedLpNorm r (0 : UnitAddTorus (Fin m) → ℝ≥0∞) = 0
  | 0, _, _ => rfl
  | m + 1, r, hr => by
      rw [eIteratedMixedLpNorm_succ]
      have h0 (xLast : UnitAddCircle) :
          eIteratedMixedLpNorm (Fin.init r)
            (fun xInit ↦ (0 : UnitAddTorus (Fin (m + 1)) → ℝ≥0∞) (Fin.snoc xInit xLast)) = 0 :=
        eIteratedMixedLpNorm_zero fun j ↦ hr j.castSucc
      simp_rw [h0, ENNReal.zero_rpow_of_pos (hr (Fin.last m))]
      rw [lintegral_zero, ENNReal.zero_rpow_of_pos (one_div_pos.2 (hr (Fin.last m)))]

/-- Almost-everywhere monotonicity of `eIteratedMixedLpNorm` for nonnegative exponents. -/
theorem eIteratedMixedLpNorm_mono_ae :
    ∀ {m : ℕ} {r : Fin m → ℝ}, (∀ j, 0 ≤ r j) →
      {f₁ f₂ : UnitAddTorus (Fin m) → ℝ≥0∞} → f₁ ≤ᵐ[volume] f₂ →
      eIteratedMixedLpNorm r f₁ ≤ eIteratedMixedLpNorm r f₂
  | 0, _, _, _, _, h => by
      obtain ⟨y, hy⟩ := h.exists; simpa [Subsingleton.elim y Fin.elim0] using hy
  | m + 1, r, hr, f₁, f₂, h => by
      rw [eIteratedMixedLpNorm_succ, eIteratedMixedLpNorm_succ]
      refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (one_div_nonneg.2 (hr (Fin.last m)))
      filter_upwards [ae_snoc_of_ae h] with xLast hxLast
      exact ENNReal.rpow_le_rpow
        (eIteratedMixedLpNorm_mono_ae (fun j ↦ hr j.castSucc) hxLast) (hr (Fin.last m))

/-- Pointwise monotonicity of `eIteratedMixedLpNorm` for nonnegative exponents. -/
theorem eIteratedMixedLpNorm_mono {m : ℕ} {r : Fin m → ℝ} (hr : ∀ j, 0 ≤ r j)
    {f₁ f₂ : UnitAddTorus (Fin m) → ℝ≥0∞} (h : f₁ ≤ f₂) :
    eIteratedMixedLpNorm r f₁ ≤ eIteratedMixedLpNorm r f₂ :=
  eIteratedMixedLpNorm_mono_ae hr (ae_of_all _ h)

/-- Almost-everywhere congruence of `eIteratedMixedLpNorm`. -/
theorem eIteratedMixedLpNorm_congr_ae :
    ∀ {m : ℕ} (r : Fin m → ℝ) {f₁ f₂ : UnitAddTorus (Fin m) → ℝ≥0∞},
      f₁ =ᵐ[volume] f₂ → eIteratedMixedLpNorm r f₁ = eIteratedMixedLpNorm r f₂
  | 0, _, _, _, h => by
      obtain ⟨y, hy⟩ := h.exists; simpa [Subsingleton.elim y Fin.elim0] using hy
  | m + 1, r, f₁, f₂, h => by
      rw [eIteratedMixedLpNorm_succ, eIteratedMixedLpNorm_succ]
      congr 1; refine lintegral_congr_ae ?_
      filter_upwards [ae_snoc_of_ae h] with xLast hxLast
      rw [eIteratedMixedLpNorm_congr_ae (Fin.init r) hxLast]

/-- Parametric measurability of `eIteratedMixedLpNorm` over a measurable family. -/
theorem measurable_eIteratedMixedLpNorm_prod :
    ∀ {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (r : Fin m → ℝ)
      {F : Ω × UnitAddTorus (Fin m) → ℝ≥0∞}, Measurable F →
      Measurable fun ω : Ω ↦ eIteratedMixedLpNorm r fun x ↦ F (ω, x)
  | 0, _, _, _, F, hF => by
      simp only [eIteratedMixedLpNorm_fin_zero]
      exact hF.comp (measurable_id.prodMk measurable_const)
  | m + 1, Ω, _, r, F, hF => by
      have hF' : Measurable fun q : (Ω × UnitAddCircle) × UnitAddTorus (Fin m) ↦
          F (q.1.1, Fin.snoc q.2 q.1.2) :=
        hF.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snoc.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
      have hIH := measurable_eIteratedMixedLpNorm_prod (m := m) (Ω := Ω × UnitAddCircle)
        (Fin.init r) hF'
      simp_rw [eIteratedMixedLpNorm_succ]
      exact ((hIH.pow_const _).lintegral_prod_right').pow_const _

/-- Constant-multiple homogeneity of `eIteratedMixedLpNorm` for measurable `f` and
`∀ j, 0 < r j`. -/
theorem eIteratedMixedLpNorm_const_mul :
    ∀ {m : ℕ} {r : Fin m → ℝ}, (∀ j, 0 < r j) → (c : ℝ≥0∞) →
      {f : UnitAddTorus (Fin m) → ℝ≥0∞} → Measurable f →
      eIteratedMixedLpNorm r (fun x ↦ c * f x) = c * eIteratedMixedLpNorm r f
  | 0, _, _, _, _, _ => rfl
  | m + 1, r, hr, c, f, hf => by
      have hrL : 0 < r (Fin.last m) := hr (Fin.last m)
      have hU : Measurable fun xLast : UnitAddCircle ↦
          eIteratedMixedLpNorm (Fin.init r) (fun xInit ↦ f (Fin.snoc xInit xLast)) :=
        measurable_eIteratedMixedLpNorm_prod (Fin.init r) (hf.comp measurable_snoc_swap)
      rw [eIteratedMixedLpNorm_succ, eIteratedMixedLpNorm_succ]
      simp_rw [show ∀ xLast : UnitAddCircle,
          eIteratedMixedLpNorm (Fin.init r) (fun xInit ↦ c * f (Fin.snoc xInit xLast)) =
            c * eIteratedMixedLpNorm (Fin.init r) (fun xInit ↦ f (Fin.snoc xInit xLast)) from
        fun xLast ↦ eIteratedMixedLpNorm_const_mul (fun j ↦ hr j.castSucc) c
          (hf.comp (measurable_snoc_const xLast)), ENNReal.mul_rpow_of_nonneg _ _ hrL.le]
      rw [lintegral_const_mul _ (hU.pow_const _),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hrL.le), rpow_one_div_cancel hrL.ne']

/-- Constant-multiple homogeneity of `eIteratedMixedLpNorm` for finite constants `c ≠ ∞`. -/
theorem eIteratedMixedLpNorm_const_mul_ne_top :
    ∀ {m : ℕ} {r : Fin m → ℝ}, (∀ j, 0 < r j) → {c : ℝ≥0∞} → c ≠ ∞ →
      (f : UnitAddTorus (Fin m) → ℝ≥0∞) →
      eIteratedMixedLpNorm r (fun x ↦ c * f x) = c * eIteratedMixedLpNorm r f
  | 0, _, _, _, _, _ => rfl
  | m + 1, r, hr, c, hc, f => by
      have hrL : 0 < r (Fin.last m) := hr (Fin.last m)
      rw [eIteratedMixedLpNorm_succ, eIteratedMixedLpNorm_succ]
      simp_rw [show ∀ xLast : UnitAddCircle,
          eIteratedMixedLpNorm (Fin.init r) (fun xInit ↦ c * f (Fin.snoc xInit xLast)) =
            c * eIteratedMixedLpNorm (Fin.init r) (fun xInit ↦ f (Fin.snoc xInit xLast)) from
        fun _ ↦ eIteratedMixedLpNorm_const_mul_ne_top (fun j ↦ hr j.castSucc) hc _,
        ENNReal.mul_rpow_of_nonneg _ _ hrL.le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hrL.le hc),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hrL.le), rpow_one_div_cancel hrL.ne']

private lemma eIteratedMixedLpNorm_const :
    ∀ {m : ℕ} {r : Fin m → ℝ}, (∀ j, 0 < r j) → (c : ℝ≥0∞) →
      eIteratedMixedLpNorm r (fun _ ↦ c) = c
  | 0, _, _, _ => rfl
  | m + 1, r, hr, c => by
      have hrL : 0 < r (Fin.last m) := hr (Fin.last m)
      have hc : eIteratedMixedLpNorm (Fin.init r) (fun _ ↦ c) = c :=
        eIteratedMixedLpNorm_const (fun j ↦ hr j.castSucc) c
      rw [eIteratedMixedLpNorm_succ]
      simp_rw [hc]
      rw [lintegral_const, measure_univ, mul_one, rpow_one_div_cancel hrL.ne']

/-- Minkowski's triangle inequality for `eIteratedMixedLpNorm` when `∀ j, 1 ≤ r j`. -/
theorem eIteratedMixedLpNorm_add_le :
    ∀ {m : ℕ} {r : Fin m → ℝ}, (∀ j, 1 ≤ r j) →
      {f g : UnitAddTorus (Fin m) → ℝ≥0∞} → Measurable f → Measurable g →
      eIteratedMixedLpNorm r (f + g) ≤ eIteratedMixedLpNorm r f + eIteratedMixedLpNorm r g
  | 0, _, _, _, _, _, _ => le_rfl
  | m + 1, r, hr, f, g, hf, hg => by
      have hrL := hr (Fin.last m); have hrL0 : 0 ≤ r (Fin.last m) := zero_le_one.trans hrL
      have hUf := measurable_eIteratedMixedLpNorm_prod (Fin.init r) (hf.comp measurable_snoc_swap)
      have hUg := measurable_eIteratedMixedLpNorm_prod (Fin.init r) (hg.comp measurable_snoc_swap)
      rw [eIteratedMixedLpNorm_succ, eIteratedMixedLpNorm_succ, eIteratedMixedLpNorm_succ]
      exact (ENNReal.rpow_le_rpow (lintegral_mono fun xLast ↦ ENNReal.rpow_le_rpow
        (eIteratedMixedLpNorm_add_le (fun j ↦ hr j.castSucc)
          (hf.comp (measurable_snoc_const xLast)) (hg.comp (measurable_snoc_const xLast))) hrL0)
        (one_div_nonneg.2 hrL0)).trans
        (ENNReal.lintegral_Lp_add_le hUf.aemeasurable hUg.aemeasurable hrL)

/-- Countable Minkowski inequality for `eIteratedMixedLpNorm` when `∀ j, 1 ≤ r j`. -/
theorem eIteratedMixedLpNorm_tsum_le :
    ∀ {m : ℕ} {r : Fin m → ℝ}, (∀ j, 1 ≤ r j) →
      {F : ℕ → UnitAddTorus (Fin m) → ℝ≥0∞} → (∀ n, Measurable (F n)) →
      eIteratedMixedLpNorm r (fun x ↦ ∑' n, F n x) ≤ ∑' n, eIteratedMixedLpNorm r (F n)
  | 0, _, _, _, _ => le_rfl
  | m + 1, r, hr, F, hF => by
      have hrL := hr (Fin.last m); have hrL0 : 0 ≤ r (Fin.last m) := zero_le_one.trans hrL
      let G : ℕ → UnitAddCircle → ℝ≥0∞ := fun n xLast ↦
        eIteratedMixedLpNorm (Fin.init r) (fun xInit ↦ F n (Fin.snoc xInit xLast))
      have hG (n : ℕ) : Measurable (G n) :=
        measurable_eIteratedMixedLpNorm_prod (Fin.init r) ((hF n).comp measurable_snoc_swap)
      rw [eIteratedMixedLpNorm_succ]
      exact (ENNReal.rpow_le_rpow (lintegral_mono fun xLast ↦ ENNReal.rpow_le_rpow
        (eIteratedMixedLpNorm_tsum_le (fun j ↦ hr j.castSucc) fun n ↦
          (hF n).comp (measurable_snoc_const xLast)) hrL0) (one_div_nonneg.2 hrL0)).trans
        (lintegral_Lp_tsum_le hrL hG)

/-- Integral Minkowski inequality for `eIteratedMixedLpNorm` when `∀ j, 1 ≤ r j`. -/
theorem eIteratedMixedLpNorm_integral_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SFinite ν] :
    ∀ {m : ℕ} {r : Fin m → ℝ}, (∀ j, 1 ≤ r j) →
      {G : Ω → UnitAddTorus (Fin m) → ℝ≥0∞} → Measurable (Function.uncurry G) →
      eIteratedMixedLpNorm r (fun x ↦ ∫⁻ y, G y x ∂ν) ≤
        ∫⁻ y, eIteratedMixedLpNorm r (G y) ∂ν
  | 0, _, _, _, _ => le_rfl
  | m + 1, r, hr, G, hG => by
      have hrL := hr (Fin.last m); have hrL0 : 0 ≤ r (Fin.last m) := zero_le_one.trans hrL
      have hH_meas : Measurable fun p : Ω × UnitAddCircle ↦
          eIteratedMixedLpNorm (Fin.init r) (fun xInit ↦ G p.1 (Fin.snoc xInit p.2)) :=
        measurable_eIteratedMixedLpNorm_prod (Fin.init r)
          (F := fun q : (Ω × UnitAddCircle) × UnitAddTorus (Fin m) ↦
            G q.1.1 (Fin.snoc q.2 q.1.2))
          (hG.comp ((measurable_fst.comp measurable_fst).prodMk
            (measurable_snoc.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))))
      rw [eIteratedMixedLpNorm_succ]
      exact (ENNReal.rpow_le_rpow (lintegral_mono fun xLast ↦ ENNReal.rpow_le_rpow
        (eIteratedMixedLpNorm_integral_le (fun j ↦ hr j.castSucc)
          (G := fun y xInit ↦ G y (Fin.snoc xInit xLast))
          (hG.comp (measurable_fst.prodMk ((measurable_snoc_const xLast).comp measurable_snd))))
        hrL0) (one_div_nonneg.2 hrL0)).trans (lintegral_Lp_integral_le hrL hH_meas)

private lemma lintegral_le_eIteratedMixedLpNorm :
    ∀ {m : ℕ} {r : Fin m → ℝ}, (∀ j, 1 ≤ r j) →
      {f : UnitAddTorus (Fin m) → ℝ≥0∞} → Measurable f →
      ∫⁻ x, f x ≤ eIteratedMixedLpNorm r f
  | 0, _, _, f, _ => by
      rw [lintegral_unique, measure_univ, mul_one]
      simp [Subsingleton.elim (α := UnitAddTorus (Fin 0)) _ Fin.elim0]
  | m + 1, r, hr, f, hf => by
      have hU := measurable_eIteratedMixedLpNorm_prod (Fin.init r) (hf.comp measurable_snoc_swap)
      rw [lintegral_snoc_eq hf.aemeasurable, eIteratedMixedLpNorm_succ]
      exact (lintegral_mono fun xLast ↦ lintegral_le_eIteratedMixedLpNorm (fun j ↦ hr j.castSucc)
        (hf.comp (measurable_snoc_const xLast))).trans
        (lintegral_le_rpow_one_div_of_prob (hr (Fin.last m)) hU.aemeasurable)

end IteratedMixedLp

/-! ### Part 2: Iterated Chebyshev Inequality -/

section IteratedChebyshev

/-- Univariate Chebyshev rearrangement inequality: `g*(t) ≤ t^(-1/r) ‖g‖_{L^r(μ)}`. -/
theorem decreasingRearrangement_le_rpow_lintegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) {t r : ℝ} (ht : 0 < t)
    (hr : 0 < r) :
    μ.decreasingRearrangement g t ≤
      ENNReal.ofReal (t ^ (-(1 / r))) * (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) := by
  have hmarkov : ENNReal.ofReal t * μ.decreasingRearrangement g t ^ r ≤ ∫⁻ x, g x ^ r ∂μ := by
    calc ENNReal.ofReal t * μ.decreasingRearrangement g t ^ r
        = ∫⁻ _ in Ioc (0 : ℝ) t, μ.decreasingRearrangement g t ^ r := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
      _ ≤ ∫⁻ s in Ioc (0 : ℝ) t, μ.decreasingRearrangement g s ^ r :=
          setLIntegral_mono' measurableSet_Ioc fun _ hs ↦
            ENNReal.rpow_le_rpow (μ.antitone_decreasingRearrangement g hs.2) hr.le
      _ ≤ ∫⁻ s in Ioi (0 : ℝ), μ.decreasingRearrangement g s ^ r :=
          lintegral_mono_set Ioc_subset_Ioi_self
      _ = ∫⁻ x, g x ^ r ∂μ := μ.lintegral_rpow_decreasingRearrangement hg hr
  have h1 := ENNReal.rpow_le_rpow hmarkov (one_div_nonneg.2 hr.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hr.le), rpow_one_div_cancel hr.ne',
    ENNReal.ofReal_rpow_of_pos ht] at h1
  calc μ.decreasingRearrangement g t
      = ENNReal.ofReal (t ^ (-(1 / r))) *
          (ENNReal.ofReal (t ^ (1 / r)) * μ.decreasingRearrangement g t) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht,
          neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (t ^ (-(1 / r))) * (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) := mul_le_mul_right h1 _

private lemma iteratedRearrangement_le_eIteratedMixedLpNorm_meas :
    ∀ {m : ℕ} {r : Fin m → ℝ}, (∀ j, 0 < r j) →
      {f : UnitAddTorus (Fin m) → ℝ≥0∞} → Measurable f →
      {t : Fin m → ℝ} → (∀ j, 0 < t j) →
      iteratedRearrangement f t ≤
        (∏ j : Fin m, ENNReal.ofReal (t j ^ (-(1 / r j)))) * eIteratedMixedLpNorm r f
  | 0, _, _, _, _, _, _ => by simp
  | m + 1, r, hr, f, hf, t, ht => by
      let CInit : ℝ≥0∞ := ∏ j : Fin m, ENNReal.ofReal (t j.castSucc ^ (-(1 / r j.castSucc)))
      let U : UnitAddCircle → ℝ≥0∞ := fun xLast ↦
        eIteratedMixedLpNorm (Fin.init r) (fun xInit ↦ f (Fin.snoc xInit xLast))
      have hU : Measurable U :=
        measurable_eIteratedMixedLpNorm_prod (Fin.init r) (hf.comp measurable_snoc_swap)
      have hslice (xLast : UnitAddCircle) :
          iteratedRearrangement (fun xInit ↦ f (Fin.snoc xInit xLast)) (Fin.init t) ≤
            CInit * U xLast :=
        iteratedRearrangement_le_eIteratedMixedLpNorm_meas (fun j ↦ hr j.castSucc)
          (hf.comp (measurable_snoc_const xLast)) (fun j ↦ ht j.castSucc)
      rw [iteratedRearrangement_succ, Fin.prod_univ_castSucc]
      have hmono := ((volume : Measure UnitAddCircle).decreasingRearrangement_mono hslice
        (t (Fin.last m))).trans_eq
        ((volume : Measure UnitAddCircle).decreasingRearrangement_const_mul U CInit _)
      have hcheb := decreasingRearrangement_le_rpow_lintegral volume hU.aemeasurable
        (ht (Fin.last m)) (hr (Fin.last m))
      exact hmono.trans ((mul_le_mul_right hcheb CInit).trans_eq (mul_assoc _ _ _).symm)

/-- **Iterated Chebyshev inequality**: bounds `iteratedRearrangement f t` by
`(∏ j, t_j^(-1/r_j)) * ‖f‖_{L^{r̄}}`. -/
theorem iteratedRearrangement_le_eIteratedMixedLpNorm {m : ℕ} {r : Fin m → ℝ} (hr : ∀ j, 0 < r j)
    {f : UnitAddTorus (Fin m) → ℝ≥0∞} (hf : AEMeasurable f volume) {t : Fin m → ℝ}
    (ht : ∀ j, 0 < t j) :
    iteratedRearrangement f t ≤
      (∏ j : Fin m, ENNReal.ofReal (t j ^ (-(1 / r j)))) * eIteratedMixedLpNorm r f := by
  rw [iteratedRearrangement_congr_ae hf.ae_eq_mk,
    eIteratedMixedLpNorm_congr_ae r hf.ae_eq_mk]
  exact iteratedRearrangement_le_eIteratedMixedLpNorm_meas hr hf.measurable_mk ht

end IteratedChebyshev

/-! ### Part 3: Exact Recursive `L^{r̄}` Dualizer -/

section MixedLpDualizer

private lemma exists_measurable_dualizer :
    ∀ {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (r : Fin m → ℝ), (∀ j, 1 < r j) →
      {u : Ω × UnitAddTorus (Fin m) → ℝ≥0∞} → Measurable u →
      {B : ℝ≥0∞} → B < ∞ → (∀ ω x, u (ω, x) ≤ B) →
      ∃ h : Ω × UnitAddTorus (Fin m) → ℝ≥0∞, Measurable h ∧
        (∀ ω, eIteratedMixedLpNorm (fun j ↦ r j / (r j - 1)) (fun x ↦ h (ω, x)) ≤ 1) ∧
        (∀ ω, ∫⁻ x, u (ω, x) * h (ω, x) = eIteratedMixedLpNorm r (fun x ↦ u (ω, x)))
  | 0, _, _, _, _, u, _, _, _, _ =>
      ⟨fun _ ↦ 1, measurable_const, fun _ ↦ le_rfl, fun _ ↦ by
        rw [lintegral_unique, measure_univ, mul_one]
        simp [Subsingleton.elim (α := UnitAddTorus (Fin 0)) _ Fin.elim0]⟩
  | m + 1, Ω, _, r, hr, u, hu, B, hB, huB => by
      have hrL : 1 < r (Fin.last m) := hr (Fin.last m)
      have hrL0 : 0 < r (Fin.last m) := zero_lt_one.trans hrL
      have hrL1 : 0 < r (Fin.last m) - 1 := sub_pos.2 hrL
      set r' : Fin (m + 1) → ℝ := fun j ↦ r j / (r j - 1)
      have hr'pos : ∀ j, 0 < r' j := fun j ↦ div_pos (zero_lt_one.trans (hr j)) (sub_pos.2 (hr j))
      have hmul_eq : (r (Fin.last m) - 1) * r' (Fin.last m) = r (Fin.last m) := by
        dsimp [r']; field_simp [hrL1.ne']
      let uInit : (Ω × UnitAddCircle) × UnitAddTorus (Fin m) → ℝ≥0∞ :=
        fun p ↦ u (p.1.1, Fin.snoc p.2 p.1.2)
      have huInit : Measurable uInit := hu.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snoc.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
      obtain ⟨hInit, hhInit, hInit_norm, hInit_eq⟩ :=
        exists_measurable_dualizer (m := m) (Ω := Ω × UnitAddCircle) (Fin.init r)
          (fun j ↦ hr j.castSucc) huInit hB (fun q xInit ↦ huB q.1 (Fin.snoc xInit q.2))
      let U : Ω × UnitAddCircle → ℝ≥0∞ := fun p ↦
        eIteratedMixedLpNorm (Fin.init r) (fun xInit ↦ u (p.1, Fin.snoc xInit p.2))
      have hU : Measurable U := measurable_eIteratedMixedLpNorm_prod (Fin.init r) huInit
      let N : Ω → ℝ≥0∞ := fun ω ↦
        (∫⁻ xLast : UnitAddCircle, U (ω, xLast) ^ r (Fin.last m)) ^ (1 / r (Fin.last m))
      have hN : Measurable N := (hU.pow_const _).lintegral_prod_right'.pow_const _
      let w : Ω × UnitAddCircle → ℝ≥0∞ := fun p ↦
        if N p.1 = 0 then 0 else U p ^ (r (Fin.last m) - 1) / N p.1 ^ (r (Fin.last m) - 1)
      have hw : Measurable w :=
        Measurable.ite (measurableSet_eq.preimage (hN.comp measurable_fst)) measurable_const
          ((hU.pow_const _).div ((hN.comp measurable_fst).pow_const _))
      let h : Ω × UnitAddTorus (Fin (m + 1)) → ℝ≥0∞ := fun p ↦
        hInit ((p.1, p.2 (Fin.last m)), Fin.init p.2) * w (p.1, p.2 (Fin.last m))
      have hh : Measurable h :=
        (hhInit.comp ((measurable_fst.prodMk
          ((measurable_pi_apply (Fin.last m)).comp measurable_snd)).prodMk
          (measurable_init.comp measurable_snd))).mul
          (hw.comp (measurable_fst.prodMk ((measurable_pi_apply (Fin.last m)).comp measurable_snd)))
      have hN_lt (ω : Ω) : N ω < ∞ := by
        have hU_le (xLast : UnitAddCircle) : U (ω, xLast) ≤ B :=
          (eIteratedMixedLpNorm_mono (fun j ↦ (zero_lt_one.trans (hr j.castSucc)).le)
            (fun xInit ↦ huB ω (Fin.snoc xInit xLast))).trans_eq
            (eIteratedMixedLpNorm_const (fun j ↦ zero_lt_one.trans (hr j.castSucc)) B)
        have h1 : ∫⁻ xLast : UnitAddCircle, U (ω, xLast) ^ r (Fin.last m) ≤ B ^ r (Fin.last m) :=
          (lintegral_mono fun xLast ↦ ENNReal.rpow_le_rpow (hU_le xLast) hrL0.le).trans (by simp)
        exact (by simpa only [rpow_one_div_cancel hrL0.ne'] using
          ENNReal.rpow_le_rpow h1 (one_div_nonneg.2 hrL0.le) : N ω ≤ B).trans_lt hB
      have hN_pow (ω : Ω) : ∫⁻ xLast, U (ω, xLast) ^ r (Fin.last m) = N ω ^ r (Fin.last m) :=
        (one_div_rpow_cancel hrL0.ne').symm
      have hUr_meas (ω : Ω) : Measurable fun xLast : UnitAddCircle ↦
          U (ω, xLast) ^ r (Fin.last m) :=
        (hU.comp ((measurable_const (a := ω)).prodMk measurable_id)).pow_const _
      refine ⟨h, hh, fun ω ↦ ?_, fun ω ↦ ?_⟩
      · have hh_snoc (xLast : UnitAddCircle) :
            eIteratedMixedLpNorm (Fin.init r') (fun xInit ↦ h (ω, Fin.snoc xInit xLast)) ≤
              w (ω, xLast) := by
          have hhInit' : Measurable fun xInit : UnitAddTorus (Fin m) ↦
              hInit ((ω, xLast), xInit) :=
            hhInit.comp ((measurable_const (a := (ω, xLast))).prodMk measurable_id)
          rw [show (fun xInit : UnitAddTorus (Fin m) ↦ h (ω, Fin.snoc xInit xLast)) =
              fun xInit ↦ w (ω, xLast) * hInit ((ω, xLast), xInit) by
            ext xInit; dsimp only [h]; rw [Fin.init_snoc, Fin.snoc_last, mul_comm],
            eIteratedMixedLpNorm_const_mul (r := Fin.init r')
              (fun j ↦ hr'pos j.castSucc) (w (ω, xLast)) hhInit']
          exact mul_le_of_le_one_right zero_le (hInit_norm (ω, xLast))
        rw [eIteratedMixedLpNorm_succ]
        by_cases hN0 : N ω = 0
        · have hw0 (xLast : UnitAddCircle) : w (ω, xLast) = 0 := by simp [w, hN0]
          have h0 : ∫⁻ xLast, eIteratedMixedLpNorm (Fin.init r')
              (fun xInit ↦ h (ω, Fin.snoc xInit xLast)) ^ r' (Fin.last m) = 0 :=
            le_antisymm ((lintegral_mono fun xLast ↦
              ENNReal.rpow_le_rpow (hh_snoc xLast) (hr'pos _).le).trans (by
              simp [hw0, ENNReal.zero_rpow_of_pos (hr'pos _)])) zero_le
          rw [h0, ENNReal.zero_rpow_of_pos (one_div_pos.2 (hr'pos _))]; exact zero_le_one
        · have hint : ∫⁻ xLast, w (ω, xLast) ^ r' (Fin.last m) = 1 := by
            simp_rw [show ∀ xLast, w (ω, xLast) ^ r' (Fin.last m) =
                U (ω, xLast) ^ r (Fin.last m) * (N ω ^ r (Fin.last m))⁻¹ from fun xLast ↦ by
              simp only [w, hN0, ↓reduceIte, div_eq_mul_inv]
              rw [ENNReal.mul_rpow_of_nonneg _ _ (hr'pos _).le, ENNReal.inv_rpow,
                ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hmul_eq]]
            rw [lintegral_mul_const _ (hUr_meas ω), hN_pow ω, ENNReal.mul_inv_cancel
              (ENNReal.rpow_pos (pos_iff_ne_zero.2 hN0) (hN_lt ω).ne).ne'
              (ENNReal.rpow_lt_top_of_nonneg hrL0.le (hN_lt ω).ne).ne]
          refine (ENNReal.rpow_le_rpow (lintegral_mono fun xLast ↦
            ENNReal.rpow_le_rpow (hh_snoc xLast) (hr'pos _).le)
            (one_div_nonneg.2 (hr'pos _).le)).trans_eq ?_
          rw [hint, ENNReal.one_rpow]
      · have hlhs : ∫⁻ x, u (ω, x) * h (ω, x) =
            ∫⁻ xLast : UnitAddCircle, U (ω, xLast) * w (ω, xLast) := by
          have hm : Measurable fun x : UnitAddTorus (Fin (m + 1)) ↦ u (ω, x) * h (ω, x) :=
            (hu.comp ((measurable_const (a := ω)).prodMk measurable_id)).mul
              (hh.comp ((measurable_const (a := ω)).prodMk measurable_id))
          rw [lintegral_snoc_eq hm.aemeasurable]
          refine lintegral_congr fun xLast ↦ ?_
          have hpair_m : Measurable fun xInit : UnitAddTorus (Fin m) ↦
              uInit ((ω, xLast), xInit) * hInit ((ω, xLast), xInit) :=
            (huInit.comp ((measurable_const (a := (ω, xLast))).prodMk measurable_id)).mul
              (hhInit.comp ((measurable_const (a := (ω, xLast))).prodMk measurable_id))
          simp_rw [show ∀ xInit, u (ω, Fin.snoc xInit xLast) * h (ω, Fin.snoc xInit xLast) =
              (uInit ((ω, xLast), xInit) * hInit ((ω, xLast), xInit)) * w (ω, xLast) from
            fun xInit ↦ by dsimp only [uInit, h]; rw [Fin.init_snoc, Fin.snoc_last, mul_assoc]]
          rw [lintegral_mul_const _ hpair_m, hInit_eq (ω, xLast)]
        rw [hlhs, eIteratedMixedLpNorm_succ]; change _ = N ω
        by_cases hN0 : N ω = 0
        · have hw0 (xLast : UnitAddCircle) : w (ω, xLast) = 0 := by simp [w, hN0]
          simpa [hw0] using hN0.symm
        · simp_rw [show ∀ xLast, U (ω, xLast) * w (ω, xLast) =
              U (ω, xLast) ^ r (Fin.last m) * (N ω ^ (r (Fin.last m) - 1))⁻¹ from fun xLast ↦ by
            simp only [w, hN0, ↓reduceIte, div_eq_mul_inv, ← mul_assoc]
            congr 1; conv_rhs => rw [show r (Fin.last m) = 1 + (r (Fin.last m) - 1) by ring]
            rw [ENNReal.rpow_add_of_nonneg 1 (r (Fin.last m) - 1) zero_le_one hrL1.le,
              ENNReal.rpow_one]]
          rw [lintegral_mul_const _ (hUr_meas ω), hN_pow ω]
          exact rpow_mul_rpow_sub_one_inv hrL hN0 (hN_lt ω)

/-- **Exact recursive `L^{r̄}` duality**: if `u` pairs against every measurable `h` with
`∫⁻ u * h ≤ M * ‖h‖_{L^{r̄'}}`, then `‖u‖_{L^{r̄}} ≤ M`. -/
theorem eIteratedMixedLpNorm_le_of_forall_lintegral_mul_le {m : ℕ} {r : Fin m → ℝ}
    (hr : ∀ j, 1 < r j) {u : UnitAddTorus (Fin m) → ℝ≥0∞} (hu : Measurable u)
    (hbdd : ∃ B < ∞, ∀ x, u x ≤ B) {M : ℝ≥0∞}
    (hM : ∀ h : UnitAddTorus (Fin m) → ℝ≥0∞, Measurable h →
      ∫⁻ x, u x * h x ≤ M * eIteratedMixedLpNorm (fun j ↦ r j / (r j - 1)) h) :
    eIteratedMixedLpNorm r u ≤ M := by
  obtain ⟨B, hB, huB⟩ := hbdd
  obtain ⟨h, hh, hnorm, heq⟩ := exists_measurable_dualizer (m := m) (Ω := Unit) r hr
    (u := fun p ↦ u p.2) (hu.comp measurable_snd) hB (fun _ x ↦ huB x)
  calc eIteratedMixedLpNorm r u = ∫⁻ x, u x * h ((), x) := (heq ()).symm
    _ ≤ M * eIteratedMixedLpNorm (fun j ↦ r j / (r j - 1)) (fun x ↦ h ((), x)) :=
        hM (fun x ↦ h ((), x)) (hh.comp (measurable_const.prodMk measurable_id))
    _ ≤ M * 1 := mul_le_mul_right (hnorm ()) M
    _ = M := mul_one M

end MixedLpDualizer

/-! ### Part 4: Multivariate de la Vallée Poussin Kernel and Hybrid Young Bounds -/

section VPKernelAndHybridYoung

/-- Frequency box `{k ∈ ℤ^m | ∀ j, |k_j| ≤ 2^(s_j)}`. -/
@[expose] def freqBox {m : ℕ} (s : Fin m → ℕ) : Set (Fin m → ℤ) :=
  {k | ∀ j, |(k j : ℝ)| ≤ (2 : ℝ) ^ (s j)}

/-- Definitional unfolding of `freqBox`. -/
theorem freqBox_def {m : ℕ} (s : Fin m → ℕ) :
    freqBox s = {k | ∀ j, |(k j : ℝ)| ≤ (2 : ℝ) ^ (s j)} := rfl

/-- Membership characterization for `freqBox`. -/
@[simp, grind =] theorem mem_freqBox {m : ℕ} {s : Fin m → ℕ} {k : Fin m → ℤ} :
    k ∈ freqBox s ↔ ∀ j, |(k j : ℝ)| ≤ (2 : ℝ) ^ (s j) := Iff.rfl

/-- Every dyadic shell `dyadicShell s` is contained in `freqBox s`. -/
theorem dyadicShell_subset_freqBox {m : ℕ} (s : Fin m → ℕ) :
    (dyadicShell s : Set (Fin m → ℤ)) ⊆ freqBox s := fun k hk j ↦ by
  have hkj := (mem_dyadicShell1D.1 ((mem_dyadicShell.1 (Finset.mem_coe.1 hk)) j)).2
  simpa [zpow_natCast] using hkj.le

/-- Multivariate de la Vallée Poussin kernel `∏_j V_{2^{s_j}}(z_j)` on `UnitAddTorus (Fin m)`. -/
@[expose] def vpKernelMulti {m : ℕ} (s : Fin m → ℕ) (z : UnitAddTorus (Fin m)) : ℝ :=
  ∏ j : Fin m, UnitAddTorus.unitVPKernel (2 ^ s j) (z j)

/-- Definitional unfolding of `vpKernelMulti`. -/
theorem vpKernelMulti_def {m : ℕ} (s : Fin m → ℕ) (z : UnitAddTorus (Fin m)) :
    vpKernelMulti s z = ∏ j : Fin m, UnitAddTorus.unitVPKernel (2 ^ s j) (z j) := rfl

/-- Continuity of `vpKernelMulti s` on `UnitAddTorus (Fin m)`. -/
@[fun_prop] theorem continuous_vpKernelMulti {m : ℕ} (s : Fin m → ℕ) :
    Continuous (vpKernelMulti s) := by
  simp_rw [funext (vpKernelMulti_def s)]; fun_prop

private lemma measurable_vpKernelMulti_abs {m : ℕ} (s : Fin m → ℕ) :
    Measurable fun z : UnitAddTorus (Fin m) ↦ ENNReal.ofReal |vpKernelMulti s z| :=
  (ENNReal.continuous_ofReal.comp (continuous_vpKernelMulti s).abs).measurable

private lemma measurable_unitVPKernel_abs (s : ℕ) :
    Measurable fun u : UnitAddCircle ↦ ENNReal.ofReal |UnitAddTorus.unitVPKernel (2 ^ s) u| :=
  (ENNReal.continuous_ofReal.comp (UnitAddTorus.continuous_unitVPKernel (2 ^ s)).abs).measurable

private lemma cont_int {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup E] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Reproducing identity for trigonometric polynomials supported in `freqBox s` via convolution
with `vpKernelMulti s`. -/
theorem trigPoly_eq_integral_vpKernelMulti {m : ℕ} {s : Fin m → ℕ}
    {T : UnitAddTorus (Fin m) → ℂ} (hT : IsTrigPolySupportedIn (freqBox s) T)
    (x : UnitAddTorus (Fin m)) :
    T x = ∫ y : UnitAddTorus (Fin m), T y * (vpKernelMulti s (x - y) : ℂ) := by
  rcases (isTrigPolySupportedIn_def _ _).1 hT with ⟨F, c, hF, hT_eq⟩
  simp_rw [funext hT_eq, Finset.sum_mul]
  rw [integral_finsetSum F fun _ _ ↦ cont_int (by fun_prop)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [show (fun y : UnitAddTorus (Fin m) ↦
        (c k • UnitAddTorus.mFourier k y) * (vpKernelMulti s (x - y) : ℂ)) =
      fun y ↦ c k * ∏ j : Fin m,
        ((UnitAddTorus.unitVPKernel (2 ^ s j) (x j - y j) : ℂ) * fourier (k j) (y j)) from
    funext fun y ↦ by
      simp only [vpKernelMulti_def, Complex.ofReal_prod, Finset.prod_mul_distrib, smul_eq_mul,
        Pi.sub_apply]
      change c k * (∏ j, fourier (k j) (y j)) * _ = _; ring, integral_const_mul]
  congr 1
  change ∏ j : Fin m, fourier (k j) (x j) = ∫ y : Fin m → UnitAddCircle,
      ∏ j : Fin m, ((UnitAddTorus.unitVPKernel (2 ^ s j) (x j - y j) : ℂ) * fourier (k j) (y j))
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (j : Fin m) (t : UnitAddCircle) ↦
      (UnitAddTorus.unitVPKernel (2 ^ s j) (x j - t) : ℂ) * fourier (k j) t)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; symm
  rw [← integral_sub_left_eq_self
    (fun t : UnitAddCircle ↦
      (UnitAddTorus.unitVPKernel (2 ^ s j) (x j - t) : ℂ) * fourier (k j) t) volume (x j),
    show (fun u : UnitAddCircle ↦
        (UnitAddTorus.unitVPKernel (2 ^ s j) (x j - (x j - u)) : ℂ) * fourier (k j) (x j - u)) =
      fun u ↦ fourier (k j) (x j) *
        (fourier (-(k j)) u • (UnitAddTorus.unitVPKernel (2 ^ s j) u : ℂ)) from funext fun u ↦ by
      rw [sub_sub_cancel, fourier_apply, sub_eq_add_neg, zsmul_add, zsmul_neg,
        AddCircle.toCircle_add, ← neg_zsmul, Circle.coe_mul, ← fourier_apply,
        ← fourier_apply, smul_eq_mul]; ring,
    integral_const_mul,
    show (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle by
      simp [AddCircle.volume_eq_smul_haarAddCircle]]
  change fourier (k j) (x j) *
      fourierCoeff (fun u : UnitAddCircle ↦ (UnitAddTorus.unitVPKernel (2 ^ s j) u : ℂ)) (k j) = _
  have h1 : |(k j : ℝ)| ≤ ((2 ^ s j : ℕ) : ℝ) + 1 := by
    have := (mem_freqBox.1 (hF hk)) j; push_cast at this ⊢; linarith
  rw [UnitAddTorus.fourierCoeff_unitVPKernel_eq_one h1, mul_one]

/-- Pointwise extended-norm bound via the de la Vallée Poussin kernel. -/
theorem enorm_trigPoly_le_lintegral_vpKernelMulti {m : ℕ} {s : Fin m → ℕ}
    {T : UnitAddTorus (Fin m) → ℂ} (hT : IsTrigPolySupportedIn (freqBox s) T)
    (x : UnitAddTorus (Fin m)) :
    ‖T x‖ₑ ≤ ∫⁻ y : UnitAddTorus (Fin m), ‖T y‖ₑ * ENNReal.ofReal |vpKernelMulti s (x - y)| := by
  have hcont_T := hT.continuous
  have hnorm : ‖T x‖ ≤ ∫ y : UnitAddTorus (Fin m), ‖T y‖ * |vpKernelMulti s (x - y)| := by
    conv_lhs => rw [trigPoly_eq_integral_vpKernelMulti hT x]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hlin : ∫⁻ y : UnitAddTorus (Fin m), ‖T y‖ₑ * ENNReal.ofReal |vpKernelMulti s (x - y)| =
      ENNReal.ofReal (∫ y : UnitAddTorus (Fin m), ‖T y‖ * |vpKernelMulti s (x - y)|) := by
    rw [ofReal_integral_eq_lintegral_ofReal (cont_int (by fun_prop))
      (ae_of_all _ fun _ ↦ mul_nonneg (norm_nonneg _) (abs_nonneg _))]
    exact lintegral_congr fun y ↦ by rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  rw [← ofReal_norm, hlin]; exact ENNReal.ofReal_le_ofReal hnorm

/-- Fubini pairing inequality via `vpKernelMulti s`. -/
theorem lintegral_enorm_mul_le_lintegral_vpKernelMulti {m : ℕ} {s : Fin m → ℕ}
    {T : UnitAddTorus (Fin m) → ℂ} (hT : IsTrigPolySupportedIn (freqBox s) T)
    {h : UnitAddTorus (Fin m) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x : UnitAddTorus (Fin m), ‖T x‖ₑ * h x ≤
      ∫⁻ y : UnitAddTorus (Fin m),
        ‖T y‖ₑ * (∫⁻ x : UnitAddTorus (Fin m), h x * ENNReal.ofReal |vpKernelMulti s (x - y)|) := by
  have hcont_T := hT.continuous
  let K : UnitAddTorus (Fin m) × UnitAddTorus (Fin m) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal |vpKernelMulti s (p.1 - p.2)|
  have hK_meas : Measurable K := (measurable_vpKernelMulti_abs s).comp measurable_sub
  have hF_meas : Measurable (Function.uncurry fun x y : UnitAddTorus (Fin m) ↦
      ‖T y‖ₑ * (h x * K (x, y))) :=
    (hcont_T.eNorm.measurable.comp measurable_snd).mul ((hh.comp measurable_fst).mul hK_meas)
  calc ∫⁻ x, ‖T x‖ₑ * h x
      ≤ ∫⁻ x, (∫⁻ y, ‖T y‖ₑ * K (x, y)) * h x :=
        lintegral_mono fun x ↦ mul_le_mul_left (enorm_trigPoly_le_lintegral_vpKernelMulti hT x) _
    _ = ∫⁻ x, ∫⁻ y, ‖T y‖ₑ * (h x * K (x, y)) := lintegral_congr fun x ↦ by
        have hfx : Measurable fun y : UnitAddTorus (Fin m) ↦ ‖T y‖ₑ * K (x, y) :=
          hcont_T.eNorm.measurable.mul
            (hK_meas.comp ((measurable_const (a := x)).prodMk measurable_id))
        rw [← lintegral_mul_const _ hfx]
        exact lintegral_congr fun _ ↦ by rw [mul_assoc, mul_comm (K (x, _))]
    _ = ∫⁻ y, ∫⁻ x, ‖T y‖ₑ * (h x * K (x, y)) :=
        lintegral_lintegral_swap (f := fun x y ↦ ‖T y‖ₑ * (h x * K (x, y))) hF_meas.aemeasurable
    _ = ∫⁻ y, ‖T y‖ₑ * ∫⁻ x, h x * K (x, y) := lintegral_congr fun y ↦
        lintegral_const_mul _
          (hh.mul (hK_meas.comp (measurable_id.prodMk (measurable_const (a := y)))))

/-- Univariate `L^1` kernel bound `∫⁻ |V_{2^s}| ≤ 3`. -/
theorem lintegral_abs_unitVPKernel_le (s : ℕ) :
    ∫⁻ u : UnitAddCircle, ENNReal.ofReal |UnitAddTorus.unitVPKernel (2 ^ s) u| ≤ 3 := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (cont_int (UnitAddTorus.continuous_unitVPKernel (2 ^ s)).abs)
    (ae_of_all _ fun _ ↦ abs_nonneg _)]
  exact (ENNReal.ofReal_le_ofReal (UnitAddTorus.integral_abs_unitVPKernel_le (2 ^ s))).trans
    (by simp)

/-- Univariate `L^r` kernel bound `(∫⁻ |V_{2^s}|^r)^(1/r) ≤ 10 * 2^(s / r')`. -/
theorem lintegral_abs_unitVPKernel_rpow_le (s : ℕ) {r : ℝ} (hr : 1 < r) :
    (∫⁻ u : UnitAddCircle, ENNReal.ofReal |UnitAddTorus.unitVPKernel (2 ^ s) u| ^ r) ^ (1 / r) ≤
      ENNReal.ofReal (10 * (2 : ℝ) ^ ((s : ℝ) / (r / (r - 1)))) := by
  have hr0 : 0 < r := zero_lt_one.trans hr; have hr1 : 0 < r - 1 := sub_pos.2 hr
  set r' : ℝ := r / (r - 1)
  have hpt (u : UnitAddCircle) :
      ENNReal.ofReal |UnitAddTorus.unitVPKernel (2 ^ s) u| ^ r ≤
        ENNReal.ofReal ((10 * (2 : ℝ) ^ (s : ℝ)) ^ (r - 1)) *
          ENNReal.ofReal |UnitAddTorus.unitVPKernel (2 ^ s) u| := by
    have hsup : |UnitAddTorus.unitVPKernel (2 ^ s) u| ≤ 10 * (2 : ℝ) ^ (s : ℝ) := by
      have h1 := UnitAddTorus.abs_unitVPKernel_le (2 ^ s) u
      push_cast at h1; rw [Real.rpow_natCast]
      linarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := s)]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_lt_of_le (abs_nonneg (UnitAddTorus.unitVPKernel (2 ^ s) u)) with h0 | hpos
    · rw [← h0, Real.zero_rpow hr0.ne', mul_zero]
    · conv_lhs => rw [show r = (r - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hsup hr1.le) (abs_nonneg _)
  have hint : ∫⁻ u, ENNReal.ofReal |UnitAddTorus.unitVPKernel (2 ^ s) u| ^ r ≤
      ENNReal.ofReal ((10 * (2 : ℝ) ^ (s : ℝ)) ^ (r - 1) * 3) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul _ (measurable_unitVPKernel_abs s)]
    exact (mul_le_mul_right (lintegral_abs_unitVPKernel_le s) _).trans_eq
      (by rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by positivity)])
  refine (ENNReal.rpow_le_rpow hint (one_div_nonneg.2 hr0.le)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hr0.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp1 : (r - 1) * (1 / r) = 1 / r' := by dsimp [r']; field_simp [hr0.ne', hr1.ne']
  rw [Real.mul_rpow (by positivity) (by norm_num), ← Real.rpow_mul (by positivity), hexp1,
    Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul two_pos.le,
    show (s : ℝ) * (1 / r') = (s : ℝ) / r' by ring,
    show (10 : ℝ) ^ (1 / r') = (10 : ℝ) ^ (1 - 1 / r) by congr 1; dsimp [r']; field_simp]
  have h3 : (3 : ℝ) ^ (1 / r) ≤ (10 : ℝ) ^ (1 / r) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (one_div_nonneg.2 hr0.le)
  calc (10 : ℝ) ^ (1 - 1 / r) * (2 : ℝ) ^ ((s : ℝ) / r') * (3 : ℝ) ^ (1 / r)
      ≤ (10 : ℝ) ^ (1 - 1 / r) * (2 : ℝ) ^ ((s : ℝ) / r') * (10 : ℝ) ^ (1 / r) := by gcongr
    _ = ((10 : ℝ) ^ (1 - 1 / r) * (10 : ℝ) ^ (1 / r)) * (2 : ℝ) ^ ((s : ℝ) / r') := by ring
    _ = 10 * (2 : ℝ) ^ ((s : ℝ) / r') := by
        rw [← Real.rpow_add (by norm_num), show (1 - 1 / r) + 1 / r = 1 by ring, Real.rpow_one]

/-- Univariate Young inequality `L^q → L^q` for convolution with `|V_{2^s}|`. -/
theorem young_unitVPKernel_Lp_le (s : ℕ) {q : ℝ} (hq : 1 < q)
    {f : UnitAddCircle → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y : UnitAddCircle,
        (∫⁻ x : UnitAddCircle,
          f x * ENNReal.ofReal |UnitAddTorus.unitVPKernel (2 ^ s) (x - y)|) ^ q) ^ (1 / q) ≤
      3 * (∫⁻ x : UnitAddCircle, f x ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hconj := holderConjugate_of_one_lt hq
  set r : ℝ := q / (q - 1); have hr0 : 0 < r := hconj.symm.pos
  have h1_div : 1 / q + 1 / r = 1 := by simpa [one_div] using hconj.inv_add_inv_eq_one
  let K : UnitAddCircle → ℝ≥0∞ := fun u ↦ ENNReal.ofReal |UnitAddTorus.unitVPKernel (2 ^ s) u|
  have hK : Measurable K := measurable_unitVPKernel_abs s
  have hK_int (z : UnitAddCircle) : ∫⁻ w : UnitAddCircle, K (w - z) ≤ 3 := by
    rw [lintegral_sub_right_eq_self K z]; exact lintegral_abs_unitVPKernel_le s
  have hK_int' (z : UnitAddCircle) : ∫⁻ w : UnitAddCircle, K (z - w) ≤ 3 := by
    rw [lintegral_sub_left_eq_self K z]; exact lintegral_abs_unitVPKernel_le s
  have hpt (y : UnitAddCircle) :
      (∫⁻ x, f x * K (x - y)) ^ q ≤ (∫⁻ x, f x ^ q * K (x - y)) * (∫⁻ x, K (x - y)) ^ (q / r) := by
    simp_rw [show ∀ x, f x * K (x - y) = (f x * K (x - y) ^ (1 / q)) * K (x - y) ^ (1 / r) from
      fun x ↦ by rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / q) (1 / r)
        (one_div_nonneg.2 hq0.le) (one_div_nonneg.2 hr0.le), h1_div, ENNReal.rpow_one]]
    have hKy : Measurable fun x : UnitAddCircle ↦ K (x - y) :=
      hK.comp (measurable_id.sub (measurable_const (a := y)))
    have h1 := ENNReal.rpow_le_rpow (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
      (hf.mul (hKy.pow_const (1 / q))).aemeasurable (hKy.pow_const (1 / r)).aemeasurable) hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, one_div_rpow_cancel hq0.ne',
      ← ENNReal.rpow_mul, one_div_mul_eq_div] at h1
    refine h1.trans_eq ?_; congr 1
    · exact lintegral_congr fun x ↦ by
        rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, one_div_rpow_cancel hq0.ne']
    · congr 1; exact lintegral_congr fun x ↦ one_div_rpow_cancel hr0.ne'
  have hG_meas : Measurable fun p : UnitAddCircle × UnitAddCircle ↦ f p.1 ^ q * K (p.1 - p.2) :=
    ((hf.pow_const q).comp measurable_fst).mul (hK.comp (measurable_fst.sub measurable_snd))
  have hG_swap : Measurable (Function.uncurry fun (y x : UnitAddCircle) ↦ f x ^ q * K (x - y)) :=
    hG_meas.comp (measurable_snd.prodMk measurable_fst)
  have htot : ∫⁻ y, (∫⁻ x, f x * K (x - y)) ^ q ≤ (3 : ℝ≥0∞) ^ q * ∫⁻ x, f x ^ q := by
    calc ∫⁻ y, (∫⁻ x, f x * K (x - y)) ^ q
        ≤ ∫⁻ y, (∫⁻ x, f x ^ q * K (x - y)) * (3 : ℝ≥0∞) ^ (q / r) :=
          lintegral_mono fun y ↦ (hpt y).trans
            (mul_le_mul_right (ENNReal.rpow_le_rpow (hK_int y) (div_nonneg hq0.le hr0.le)) _)
      _ = (3 : ℝ≥0∞) ^ (q / r) * ∫⁻ y, ∫⁻ x, f x ^ q * K (x - y) := by
          rw [lintegral_mul_const _ hG_meas.lintegral_prod_left', mul_comm]
      _ = (3 : ℝ≥0∞) ^ (q / r) * ∫⁻ x, ∫⁻ y, f x ^ q * K (x - y) := by
          congr 1; exact lintegral_lintegral_swap
            (f := fun y x ↦ f x ^ q * K (x - y)) hG_swap.aemeasurable
      _ = (3 : ℝ≥0∞) ^ (q / r) * ∫⁻ x, f x ^ q * ∫⁻ y, K (x - y) := by
          congr 1; exact lintegral_congr fun x ↦
            lintegral_const_mul _ (hK.comp ((measurable_const (a := x)).sub measurable_id))
      _ ≤ (3 : ℝ≥0∞) ^ (q / r) * ∫⁻ x, f x ^ q * 3 :=
          mul_le_mul_right (lintegral_mono fun x ↦ mul_le_mul_right (hK_int' x) _) _
      _ = ((3 : ℝ≥0∞) ^ (q / r) * (3 : ℝ≥0∞) ^ (1 : ℝ)) * ∫⁻ x, f x ^ q := by
          rw [lintegral_mul_const _ (hf.pow_const q), mul_comm _ (3 : ℝ≥0∞),
            ENNReal.rpow_one, ← mul_assoc]
      _ = (3 : ℝ≥0∞) ^ q * ∫⁻ x, f x ^ q := by
          congr 1
          rw [← ENNReal.rpow_add_of_nonneg (q / r) 1 (div_nonneg hq0.le hr0.le) zero_le_one,
            show q / r + 1 = q * (1 / q + 1 / r) by rw [mul_add, mul_one_div_cancel hq0.ne']; ring,
            h1_div, mul_one]
  refine (ENNReal.rpow_le_rpow htot (one_div_nonneg.2 hq0.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq0.le), rpow_one_div_cancel hq0.ne']

/-- Univariate Young inequality `L^q → L^∞` for convolution with `|V_{2^s}|`. -/
theorem young_unitVPKernel_top_le (s : ℕ) {q : ℝ} (hq : 1 < q)
    {f : UnitAddCircle → ℝ≥0∞} (hf : Measurable f) (y : UnitAddCircle) :
    ∫⁻ x : UnitAddCircle, f x * ENNReal.ofReal |UnitAddTorus.unitVPKernel (2 ^ s) (x - y)| ≤
      ENNReal.ofReal (10 * (2 : ℝ) ^ ((s : ℝ) / q)) *
        (∫⁻ x : UnitAddCircle, f x ^ q) ^ (1 / q) := by
  have hconj := holderConjugate_of_one_lt hq; set r : ℝ := q / (q - 1)
  have hr : 1 < r := hconj.symm.lt
  have hq_eq : r / (r - 1) = q := by
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.2 hq.ne'
    have hr1 : r - 1 ≠ 0 := sub_ne_zero.2 hr.ne'; dsimp [r]; field_simp [hq1, hr1]; ring
  let K : UnitAddCircle → ℝ≥0∞ := fun u ↦ ENNReal.ofReal |UnitAddTorus.unitVPKernel (2 ^ s) u|
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hf.aemeasurable
    ((measurable_unitVPKernel_abs s).comp
      (measurable_id.sub (measurable_const (a := y)))).aemeasurable
  have hK_norm : (∫⁻ x : UnitAddCircle, K (x - y) ^ r) ^ (1 / r) ≤
      ENNReal.ofReal (10 * (2 : ℝ) ^ ((s : ℝ) / q)) := by
    rw [lintegral_sub_right_eq_self (fun u ↦ K u ^ r) y]
    simpa only [hq_eq] using lintegral_abs_unitVPKernel_rpow_le s hr
  exact hholder.trans ((mul_le_mul_right hK_norm _).trans_eq (mul_comm _ _))

/-- Hybrid mixed norm taking `⨆ x_j` on coordinates `j ∈ F` and `L^{r_j}` on `j ∉ F`. -/
@[expose] def eIteratedHybridLpNorm :
    ∀ {m : ℕ}, (Fin m → ℝ) → Finset (Fin m) → (UnitAddTorus (Fin m) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, _, g => g Fin.elim0
  | m + 1, r, F, g =>
      let FInit : Finset (Fin m) := F.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
      if Fin.last m ∈ F then
        ⨆ xLast : UnitAddCircle,
          eIteratedHybridLpNorm (Fin.init r) FInit (fun xInit ↦ g (Fin.snoc xInit xLast))
      else
        (∫⁻ xLast : UnitAddCircle,
          eIteratedHybridLpNorm (Fin.init r) FInit
            (fun xInit ↦ g (Fin.snoc xInit xLast)) ^ r (Fin.last m)) ^ (1 / r (Fin.last m))

/-- Base-dimension evaluation of `eIteratedHybridLpNorm`. -/
@[simp, grind =] theorem eIteratedHybridLpNorm_fin_zero (r : Fin 0 → ℝ) (F : Finset (Fin 0))
    (g : UnitAddTorus (Fin 0) → ℝ≥0∞) : eIteratedHybridLpNorm r F g = g Fin.elim0 := rfl

/-- Recursive step of `eIteratedHybridLpNorm`. -/
theorem eIteratedHybridLpNorm_succ {m : ℕ} (r : Fin (m + 1) → ℝ) (F : Finset (Fin (m + 1)))
    (g : UnitAddTorus (Fin (m + 1)) → ℝ≥0∞) :
    eIteratedHybridLpNorm r F g =
      let FInit : Finset (Fin m) := F.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
      if Fin.last m ∈ F then
        ⨆ xLast : UnitAddCircle,
          eIteratedHybridLpNorm (Fin.init r) FInit (fun xInit ↦ g (Fin.snoc xInit xLast))
      else
        (∫⁻ xLast : UnitAddCircle,
          eIteratedHybridLpNorm (Fin.init r) FInit
            (fun xInit ↦ g (Fin.snoc xInit xLast)) ^ r (Fin.last m)) ^ (1 / r (Fin.last m)) :=
  rfl

private lemma lowerSemicontinuous_eIteratedHybridLpNorm_prod :
    ∀ {m : ℕ} {Ω : Type*} [TopologicalSpace Ω] [FirstCountableTopology Ω]
      {r : Fin m → ℝ}, (∀ j, 0 < r j) → (F : Finset (Fin m)) →
      {G : Ω × UnitAddTorus (Fin m) → ℝ≥0∞} → LowerSemicontinuous G →
      LowerSemicontinuous fun ω : Ω ↦ eIteratedHybridLpNorm r F fun x ↦ G (ω, x)
  | 0, _, _, _, _, _, _, G, hG => by
      simp only [eIteratedHybridLpNorm_fin_zero]
      exact hG.comp (continuous_id.prodMk continuous_const)
  | m + 1, Ω, _, _, r, hr, F, G, hG => by
      have hG' : LowerSemicontinuous fun q : (Ω × UnitAddCircle) × UnitAddTorus (Fin m) ↦
          G (q.1.1, Fin.snoc q.2 q.1.2) :=
        hG.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_snoc.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
      have hIH := lowerSemicontinuous_eIteratedHybridLpNorm_prod (m := m) (Ω := Ω × UnitAddCircle)
        (fun j ↦ hr j.castSucc) (F.preimage Fin.castSucc (Fin.castSucc_injective m).injOn) hG'
      simp_rw [eIteratedHybridLpNorm_succ]
      by_cases hlast : Fin.last m ∈ F
      · simp only [hlast, ↓reduceIte]
        exact lowerSemicontinuous_iSup fun _ ↦ hIH.comp (continuous_id.prodMk continuous_const)
      · simp only [hlast, ↓reduceIte]
        exact lowerSemicontinuous_lintegral_rpow_one_div hIH (hr (Fin.last m))

private lemma lowerSemicontinuous_lintegral_vpKernelMulti {m : ℕ} (s : Fin m → ℕ)
    {h : UnitAddTorus (Fin m) → ℝ≥0∞} (hh : Measurable h) :
    LowerSemicontinuous fun y : UnitAddTorus (Fin m) ↦
      ∫⁻ x : UnitAddTorus (Fin m), h x * ENNReal.ofReal |vpKernelMulti s (x - y)| := by
  rw [lowerSemicontinuous_iff_le_liminf]; intro y₀
  have hK (x : UnitAddTorus (Fin m)) :
      LowerSemicontinuous fun y : UnitAddTorus (Fin m) ↦
        h x * ENNReal.ofReal |vpKernelMulti s (x - y)| :=
    lowerSemicontinuous_const_mul_ennreal (h x) (ENNReal.continuous_ofReal.comp
      ((continuous_vpKernelMulti s).comp
        (continuous_const.sub continuous_id)).abs).lowerSemicontinuous
  calc ∫⁻ x, h x * ENNReal.ofReal |vpKernelMulti s (x - y₀)|
      ≤ ∫⁻ x, liminf (fun y ↦ h x * ENNReal.ofReal |vpKernelMulti s (x - y)|) (𝓝 y₀) :=
        lintegral_mono fun x ↦ (hK x).le_liminf y₀
    _ ≤ liminf (fun y ↦ ∫⁻ x, h x * ENNReal.ofReal |vpKernelMulti s (x - y)|) (𝓝 y₀) :=
        lintegral_liminf_le fun y ↦
          hh.mul ((measurable_vpKernelMulti_abs s).comp (measurable_id.sub measurable_const))

private lemma decreasingRearrangement_le_iSup {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ≥0∞) (t : ℝ) : μ.decreasingRearrangement f t ≤ ⨆ x, f x := by
  refine le_of_forall_lt fun c hc ↦ ?_
  rw [Measure.lt_decreasingRearrangement_iff] at hc
  have hne : {y : α | c < f y}.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hc
  obtain ⟨y, hy⟩ := hne; exact hy.trans_le (le_iSup f y)

private lemma prod_compl_ite {n : ℕ} (G : Finset (Fin n)) (b : Fin n → ℝ≥0∞) :
    (∏ j ∈ Gᶜ, b j) = ∏ j : Fin n, if j ∈ G then 1 else b j := by
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
  exact Finset.prod_congr (by ext j; simp) fun _ _ ↦ rfl

private lemma prod_compl_castSucc {m : ℕ} (F : Finset (Fin (m + 1))) (a : Fin (m + 1) → ℝ≥0∞) :
    (∏ j ∈ Fᶜ, a j) =
      (∏ j ∈ (F.preimage Fin.castSucc (Fin.castSucc_injective m).injOn)ᶜ, a j.castSucc) *
        (if Fin.last m ∈ F then 1 else a (Fin.last m)) := by
  rw [prod_compl_ite F a, prod_compl_ite _ (fun j ↦ a j.castSucc), Fin.prod_univ_castSucc]
  exact congrArg (· * _) (Finset.prod_congr rfl fun j _ ↦ by simp only [Finset.mem_preimage])

/-- **Hybrid Chebyshev inequality**: bounds `iteratedRearrangement g t` by
`(∏ j ∈ Fᶜ, t_j^(-1/r'_j)) * eIteratedHybridLpNorm r' F g` for lower semicontinuous `g`. -/
theorem iteratedRearrangement_le_eIteratedHybridLpNorm :
    ∀ {m : ℕ} {r' : Fin m → ℝ}, (∀ j, 0 < r' j) → (F : Finset (Fin m)) →
      {g : UnitAddTorus (Fin m) → ℝ≥0∞} → LowerSemicontinuous g →
      {t : Fin m → ℝ} → (∀ j, 0 < t j) →
      iteratedRearrangement g t ≤
        (∏ j ∈ Fᶜ, ENNReal.ofReal (t j ^ (-(1 / r' j)))) * eIteratedHybridLpNorm r' F g
  | 0, _, _, F, _, _, _, _ => by
      simp [Subsingleton.elim (α := Finset (Fin 0)) Fᶜ ∅]
  | m + 1, r', hr', F, g, hg, t, ht => by
      let FInit : Finset (Fin m) := F.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
      let CInit : ℝ≥0∞ := ∏ j ∈ FInitᶜ, ENNReal.ofReal (t j.castSucc ^ (-(1 / r' j.castSucc)))
      let U : UnitAddCircle → ℝ≥0∞ := fun xLast ↦
        eIteratedHybridLpNorm (Fin.init r') FInit (fun xInit ↦ g (Fin.snoc xInit xLast))
      have hU_lsc : LowerSemicontinuous U :=
        lowerSemicontinuous_eIteratedHybridLpNorm_prod (Ω := UnitAddCircle)
          (fun j ↦ hr' j.castSucc) FInit (hg.comp continuous_snoc_swap)
      have hslice (xLast : UnitAddCircle) :
          iteratedRearrangement (fun xInit ↦ g (Fin.snoc xInit xLast)) (Fin.init t) ≤
            CInit * U xLast :=
        iteratedRearrangement_le_eIteratedHybridLpNorm (fun j ↦ hr' j.castSucc) FInit
          (hg.comp (continuous_snoc_const xLast)) (fun j ↦ ht j.castSucc)
      have hmono := ((volume : Measure UnitAddCircle).decreasingRearrangement_mono hslice
        (t (Fin.last m))).trans_eq
        ((volume : Measure UnitAddCircle).decreasingRearrangement_const_mul U CInit _)
      rw [iteratedRearrangement_succ, prod_compl_castSucc F _, eIteratedHybridLpNorm_succ]
      by_cases hlast : Fin.last m ∈ F
      · simp only [hlast, ↓reduceIte, mul_one]
        exact hmono.trans (mul_le_mul_right
          (decreasingRearrangement_le_iSup volume U (t (Fin.last m))) CInit)
      · simp only [hlast, ↓reduceIte]
        have hcheb := decreasingRearrangement_le_rpow_lintegral volume
          hU_lsc.measurable.aemeasurable (ht (Fin.last m)) (hr' (Fin.last m))
        exact hmono.trans ((mul_le_mul_right hcheb CInit).trans_eq (mul_assoc _ _ _).symm)

private lemma lintegral_vpKernelMulti_snoc {m : ℕ} (s : Fin (m + 1) → ℕ)
    {h : UnitAddTorus (Fin (m + 1)) → ℝ≥0∞} (hh : Measurable h)
    (yInit : UnitAddTorus (Fin m)) (yLast : UnitAddCircle) :
    (∫⁻ x : UnitAddTorus (Fin (m + 1)),
      h x * ENNReal.ofReal |vpKernelMulti s (x - Fin.snoc yInit yLast)|) =
      ∫⁻ xInit : UnitAddTorus (Fin m),
        (∫⁻ xLast : UnitAddCircle, h (Fin.snoc xInit xLast) *
          ENNReal.ofReal |UnitAddTorus.unitVPKernel (2 ^ s (Fin.last m)) (xLast - yLast)|) *
        ENNReal.ofReal |vpKernelMulti (Fin.init s) (xInit - yInit)| := by
  let y : UnitAddTorus (Fin (m + 1)) := Fin.snoc yInit yLast
  let Km (z : UnitAddTorus (Fin m)) : ℝ≥0∞ := ENNReal.ofReal |vpKernelMulti (Fin.init s) z|
  let Kl (z : UnitAddCircle) : ℝ≥0∞ :=
    ENNReal.ofReal |UnitAddTorus.unitVPKernel (2 ^ s (Fin.last m)) z|
  have hm : Measurable fun x : UnitAddTorus (Fin (m + 1)) ↦
      h x * ENNReal.ofReal |vpKernelMulti s (x - y)| :=
    hh.mul ((measurable_vpKernelMulti_abs s).comp (measurable_id.sub measurable_const))
  change (∫⁻ x, h x * ENNReal.ofReal |vpKernelMulti s (x - y)|) = _
  rw [lintegral_snoc_eq hm.aemeasurable]
  have hK_split (xInit : UnitAddTorus (Fin m)) (xLast : UnitAddCircle) :
      ENNReal.ofReal |vpKernelMulti s (Fin.snoc xInit xLast - y)| =
        Km (xInit - yInit) * Kl (xLast - yLast) := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul]; congr 2
    simp only [y, vpKernelMulti_def, Fin.prod_univ_castSucc, Pi.sub_apply,
      Fin.snoc_castSucc, Fin.snoc_last]; rfl
  simp_rw [hK_split]
  have hswap_meas : Measurable (Function.uncurry fun (xLast : UnitAddCircle)
      (xInit : UnitAddTorus (Fin m)) ↦
      h (Fin.snoc xInit xLast) * (Km (xInit - yInit) * Kl (xLast - yLast))) :=
    (hh.comp measurable_snoc_swap).mul
      ((((measurable_vpKernelMulti_abs (Fin.init s)).comp
        (measurable_id.sub (measurable_const (a := yInit)))).comp measurable_snd).mul
        (((measurable_unitVPKernel_abs (s (Fin.last m))).comp
          (measurable_id.sub (measurable_const (a := yLast)))).comp measurable_fst))
  calc ∫⁻ xLast, ∫⁻ xInit, h (Fin.snoc xInit xLast) * (Km (xInit - yInit) * Kl (xLast - yLast))
      = ∫⁻ xInit, ∫⁻ xLast, h (Fin.snoc xInit xLast) * (Km (xInit - yInit) * Kl (xLast - yLast)) :=
        lintegral_lintegral_swap
          (f := fun xLast xInit ↦
            h (Fin.snoc xInit xLast) * (Km (xInit - yInit) * Kl (xLast - yLast)))
          hswap_meas.aemeasurable
    _ = ∫⁻ xInit, (∫⁻ xLast, h (Fin.snoc xInit xLast) * Kl (xLast - yLast)) *
          Km (xInit - yInit) := lintegral_congr fun xInit ↦ by
        have hfx : Measurable fun xLast : UnitAddCircle ↦
            h (Fin.snoc xInit xLast) * Kl (xLast - yLast) :=
          (hh.comp (measurable_snoc_swap.comp
            (measurable_id.prodMk (measurable_const (a := xInit))))).mul
            ((measurable_unitVPKernel_abs _).comp (measurable_id.sub measurable_const))
        rw [← lintegral_mul_const _ hfx]
        exact lintegral_congr fun _ ↦ by rw [mul_comm (Km _), ← mul_assoc]

/-- **Hybrid Young inequality** for convolution with `vpKernelMulti s`. -/
theorem eIteratedHybridLpNorm_vpKernelMulti_le :
    ∀ {m : ℕ} {r' : Fin m → ℝ}, (∀ j, 1 < r' j) → (F : Finset (Fin m)) →
      (s : Fin m → ℕ) → {h : UnitAddTorus (Fin m) → ℝ≥0∞} → Measurable h →
      eIteratedHybridLpNorm r' F
          (fun y ↦ ∫⁻ x, h x * ENNReal.ofReal |vpKernelMulti s (x - y)|) ≤
        (∏ j : Fin m,
          ENNReal.ofReal (if j ∈ F then 10 * (2 : ℝ) ^ ((s j : ℝ) / r' j) else 3)) *
          eIteratedMixedLpNorm r' h
  | 0, _, _, _, _, h, _ => by
      simp [vpKernelMulti_def, lintegral_unique, measure_univ,
        Subsingleton.elim (α := UnitAddTorus (Fin 0)) _ Fin.elim0]
  | m + 1, r', hr', F, s, h, hh => by
      have hr'L : 1 < r' (Fin.last m) := hr' (Fin.last m)
      have hr'L0 : 0 < r' (Fin.last m) := zero_lt_one.trans hr'L
      let FInit : Finset (Fin m) := F.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
      let CInit : ℝ≥0∞ := ∏ j : Fin m, ENNReal.ofReal
        (if j ∈ FInit then 10 * (2 : ℝ) ^ ((s j.castSucc : ℝ) / r' j.castSucc) else 3)
      let Kl (z : UnitAddCircle) : ℝ≥0∞ :=
        ENNReal.ofReal |UnitAddTorus.unitVPKernel (2 ^ s (Fin.last m)) z|
      have hKl_meas : Measurable Kl := measurable_unitVPKernel_abs (s (Fin.last m))
      have hhy_unc (yLast : UnitAddCircle) :
          Measurable (Function.uncurry fun (xLast : UnitAddCircle) (xInit : UnitAddTorus (Fin m)) ↦
            h (Fin.snoc xInit xLast) * Kl (xLast - yLast)) :=
        (hh.comp measurable_snoc_swap).mul
          ((hKl_meas.comp (measurable_id.sub (measurable_const (a := yLast)))).comp measurable_fst)
      let U : UnitAddCircle → ℝ≥0∞ := fun xLast ↦
        eIteratedMixedLpNorm (Fin.init r') (fun xInit ↦ h (Fin.snoc xInit xLast))
      have hU_meas : Measurable U :=
        measurable_eIteratedMixedLpNorm_prod (Fin.init r') (hh.comp measurable_snoc_swap)
      have hU_norm : (∫⁻ xLast, U xLast ^ r' (Fin.last m)) ^ (1 / r' (Fin.last m)) =
          eIteratedMixedLpNorm r' h := (eIteratedMixedLpNorm_succ r' h).symm
      have hslice (yLast : UnitAddCircle) :
          eIteratedHybridLpNorm (Fin.init r') FInit (fun yInit ↦
              ∫⁻ x, h x * ENNReal.ofReal |vpKernelMulti s (x - Fin.snoc yInit yLast)|) ≤
            CInit * ∫⁻ xLast, U xLast * Kl (xLast - yLast) := by
        simp_rw [lintegral_vpKernelMulti_snoc s hh _ yLast]
        have h1 := eIteratedHybridLpNorm_vpKernelMulti_le (r' := Fin.init r')
          (fun j ↦ hr' j.castSucc) FInit (Fin.init s)
          (((hhy_unc yLast).comp measurable_swap).lintegral_prod_right' (ν := volume))
        have h2 := eIteratedMixedLpNorm_integral_le (ν := (volume : Measure UnitAddCircle))
          (r := Fin.init r') (fun j ↦ (hr' j.castSucc).le) (hhy_unc yLast)
        have h3 : ∫⁻ xLast, eIteratedMixedLpNorm (Fin.init r')
              (fun xInit ↦ h (Fin.snoc xInit xLast) * Kl (xLast - yLast)) =
            ∫⁻ xLast, U xLast * Kl (xLast - yLast) := lintegral_congr fun xLast ↦ by
          rw [show (fun xInit : UnitAddTorus (Fin m) ↦
                h (Fin.snoc xInit xLast) * Kl (xLast - yLast)) =
              fun xInit ↦ Kl (xLast - yLast) * h (Fin.snoc xInit xLast) from
            funext fun _ ↦ mul_comm _ _,
            eIteratedMixedLpNorm_const_mul_ne_top (r := Fin.init r')
              (fun j ↦ zero_lt_one.trans (hr' j.castSucc))
              (c := Kl (xLast - yLast)) ENNReal.ofReal_ne_top, mul_comm]
        exact h1.trans (mul_le_mul_right (h2.trans_eq h3) CInit)
      rw [eIteratedHybridLpNorm_succ, Fin.prod_univ_castSucc,
        show (∏ j : Fin m, ENNReal.ofReal
            (if j.castSucc ∈ F then 10 * (2 : ℝ) ^ ((s j.castSucc : ℝ) / r' j.castSucc) else 3)) =
          CInit from Finset.prod_congr rfl fun _ _ ↦ by simp [FInit]]
      by_cases hlast : Fin.last m ∈ F
      · simp only [hlast, ↓reduceIte]
        refine iSup_le fun yLast ↦ (hslice yLast).trans ?_
        have hyoung := young_unitVPKernel_top_le (s (Fin.last m)) hr'L hU_meas yLast
        rw [hU_norm] at hyoung
        exact (mul_le_mul_right hyoung CInit).trans_eq (mul_assoc _ _ _).symm
      · simp only [hlast, ↓reduceIte]
        have hKl_pow : Measurable fun yLast : UnitAddCircle ↦
            (∫⁻ xLast : UnitAddCircle, U xLast * Kl (xLast - yLast)) ^ r' (Fin.last m) :=
          (((hU_meas.comp measurable_snd).mul
            (hKl_meas.comp (measurable_snd.sub measurable_fst))).lintegral_prod_right').pow_const _
        have hle : ∫⁻ yLast, eIteratedHybridLpNorm (Fin.init r') FInit (fun yInit ↦
              ∫⁻ x, h x * ENNReal.ofReal |vpKernelMulti s (x - Fin.snoc yInit yLast)|) ^
                r' (Fin.last m) ≤
            CInit ^ r' (Fin.last m) *
              ∫⁻ yLast, (∫⁻ xLast, U xLast * Kl (xLast - yLast)) ^ r' (Fin.last m) := by
          refine (lintegral_mono fun yLast ↦
            ENNReal.rpow_le_rpow (hslice yLast) hr'L0.le).trans_eq ?_
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr'L0.le]
          exact lintegral_const_mul _ hKl_pow
        have h1 : (∫⁻ yLast, eIteratedHybridLpNorm (Fin.init r') FInit (fun yInit ↦
              ∫⁻ x, h x * ENNReal.ofReal |vpKernelMulti s (x - Fin.snoc yInit yLast)|) ^
                r' (Fin.last m)) ^ (1 / r' (Fin.last m)) ≤
            CInit * (∫⁻ yLast, (∫⁻ xLast, U xLast * Kl (xLast - yLast)) ^ r' (Fin.last m)) ^
              (1 / r' (Fin.last m)) := by
          refine (ENNReal.rpow_le_rpow hle (one_div_nonneg.2 hr'L0.le)).trans_eq ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hr'L0.le),
            rpow_one_div_cancel hr'L0.ne']
        have hyoung := young_unitVPKernel_Lp_le (s (Fin.last m)) hr'L hU_meas
        rw [hU_norm] at hyoung
        exact h1.trans ((mul_le_mul_right hyoung CInit).trans_eq (by
          rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, mul_assoc]))

/-- Combined Hybrid Chebyshev + Hybrid Young rearrangement bound for convolution with
`vpKernelMulti s`. -/
theorem iteratedRearrangement_vpKernelMulti_le {m : ℕ} {r' : Fin m → ℝ} (hr' : ∀ j, 1 < r' j)
    (s : Fin m → ℕ) {h : UnitAddTorus (Fin m) → ℝ≥0∞} (hh : Measurable h)
    {t : Fin m → ℝ} (ht : ∀ j, 0 < t j) :
    iteratedRearrangement (fun y ↦ ∫⁻ x, h x * ENNReal.ofReal |vpKernelMulti s (x - y)|) t ≤
      ENNReal.ofReal ((10 : ℝ) ^ m) * eIteratedMixedLpNorm r' h *
        ∏ j : Fin m, ENNReal.ofReal (min ((2 : ℝ) ^ ((s j : ℝ) / r' j)) (t j ^ (-(1 / r' j)))) := by
  classical
  let F : Finset (Fin m) := Finset.univ.filter fun j ↦ t j ≤ (2 : ℝ) ^ (-(s j : ℝ))
  let g : UnitAddTorus (Fin m) → ℝ≥0∞ := fun y ↦
    ∫⁻ x, h x * ENNReal.ofReal |vpKernelMulti s (x - y)|
  have h1 := iteratedRearrangement_le_eIteratedHybridLpNorm
    (fun j ↦ zero_lt_one.trans (hr' j)) F (lowerSemicontinuous_lintegral_vpKernelMulti s hh) ht
  have h2 := eIteratedHybridLpNorm_vpKernelMulti_le hr' F s hh
  have hcompl : (∏ j ∈ Fᶜ, ENNReal.ofReal (t j ^ (-(1 / r' j)))) =
      ∏ j : Fin m, ENNReal.ofReal (if j ∈ F then 1 else t j ^ (-(1 / r' j))) := by
    rw [prod_compl_ite F _]; refine Finset.prod_congr rfl fun j _ ↦ ?_; split_ifs <;> simp
  have h10 : ENNReal.ofReal ((10 : ℝ) ^ m) = ∏ _ : Fin m, ENNReal.ofReal 10 := by
    rw [ENNReal.ofReal_pow (by norm_num), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod : (∏ j ∈ Fᶜ, ENNReal.ofReal (t j ^ (-(1 / r' j)))) *
      (∏ j : Fin m, ENNReal.ofReal (if j ∈ F then 10 * (2 : ℝ) ^ ((s j : ℝ) / r' j) else 3)) ≤
      ENNReal.ofReal ((10 : ℝ) ^ m) *
        ∏ j : Fin m, ENNReal.ofReal
          (min ((2 : ℝ) ^ ((s j : ℝ) / r' j)) (t j ^ (-(1 / r' j)))) := by
    rw [hcompl, h10, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun j _ ↦ ?_
    have hr'0 : 0 < r' j := zero_lt_one.trans (hr' j); have htj : 0 < t j := ht j
    rw [← ENNReal.ofReal_mul (by split_ifs <;> positivity), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : ((2 : ℝ) ^ (-(s j : ℝ))) ^ (-(1 / r' j)) = (2 : ℝ) ^ ((s j : ℝ) / r' j) := by
      rw [← Real.rpow_mul two_pos.le]; congr 1; ring
    by_cases hj : j ∈ F
    · have hmin : (2 : ℝ) ^ ((s j : ℝ) / r' j) ≤ t j ^ (-(1 / r' j)) :=
        hpow ▸ Real.rpow_le_rpow_of_nonpos htj (Finset.mem_filter.1 hj).2
          (neg_nonpos.2 (one_div_nonneg.2 hr'0.le))
      simp only [hj, ↓reduceIte, one_mul, min_eq_left hmin, le_rfl]
    · have hlt : (2 : ℝ) ^ (-(s j : ℝ)) < t j :=
        lt_of_not_ge fun hle ↦ hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hle⟩)
      have hmin : t j ^ (-(1 / r' j)) ≤ (2 : ℝ) ^ ((s j : ℝ) / r' j) :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) hlt.le
          (neg_nonpos.2 (one_div_nonneg.2 hr'0.le))).trans_eq hpow
      simp only [hj, ↓reduceIte, min_eq_right hmin]
      nlinarith [Real.rpow_nonneg htj.le (-(1 / r' j))]
  calc iteratedRearrangement g t
      ≤ (∏ j ∈ Fᶜ, ENNReal.ofReal (t j ^ (-(1 / r' j)))) * eIteratedHybridLpNorm r' F g := h1
    _ ≤ ((∏ j ∈ Fᶜ, ENNReal.ofReal (t j ^ (-(1 / r' j)))) *
          (∏ j : Fin m, ENNReal.ofReal
            (if j ∈ F then 10 * (2 : ℝ) ^ ((s j : ℝ) / r' j) else 3))) *
          eIteratedMixedLpNorm r' h := (mul_le_mul_right h2 _).trans_eq (mul_assoc _ _ _).symm
    _ ≤ (ENNReal.ofReal ((10 : ℝ) ^ m) * ∏ j : Fin m, ENNReal.ofReal
          (min ((2 : ℝ) ^ ((s j : ℝ) / r' j)) (t j ^ (-(1 / r' j))))) *
            eIteratedMixedLpNorm r' h := mul_le_mul_left hprod _
    _ = _ := by rw [mul_right_comm]

end VPKernelAndHybridYoung

/-! ### Part 5: Multivariate Periodic Nikol'skii Inequality -/

section NikolskiiInequality

/-- **Multivariate periodic Nikol'skii inequality** from the anisotropic Lorentz–Zygmund space
`L*_{p̄, ᾱ, τ̄}(𝕋^m)` into the iterated mixed Lebesgue space `L^{r̄}(𝕋^m)` for
`1 < p_j < r_j < ∞`, `1 < τ_j < ∞`, `α_j ∈ ℝ`, and trigonometric polynomials supported in
`freqBox s`. -/
theorem eIteratedMixedLpNorm_trigPoly_le_eAnisotropicLZNorm {m : ℕ}
    {p r τ : Fin m → ℝ} (hp : ∀ j, 1 < p j) (hpr : ∀ j, p j < r j)
    (hτ : ∀ j, 1 < τ j) (α : Fin m → ℝ) :
    ∃ C > 0, ∀ (s : Fin m → ℕ) (T : UnitAddTorus (Fin m) → ℂ),
      IsTrigPolySupportedIn (freqBox s) T →
      eIteratedMixedLpNorm r (fun x ↦ ‖T x‖ₑ) ≤
        ENNReal.ofReal (C * ∏ j : Fin m,
          (2 : ℝ) ^ ((s j : ℝ) * (1 / p j - 1 / r j)) * ((s j : ℝ) + 1) ^ (-α j)) *
        eAnisotropicLZNorm T p α τ := by
  let p' : Fin m → ℝ := fun j ↦ p j / (p j - 1)
  let τ' : Fin m → ℝ := fun j ↦ τ j / (τ j - 1)
  let r' : Fin m → ℝ := fun j ↦ r j / (r j - 1)
  have hp' : ∀ j, 1 < p' j := fun j ↦ (holderConjugate_of_one_lt (hp j)).symm.lt
  have hτ' : ∀ j, 1 < τ' j := fun j ↦ (holderConjugate_of_one_lt (hτ j)).symm.lt
  have hr : ∀ j, 1 < r j := fun j ↦ (hp j).trans (hpr j)
  have hr' : ∀ j, 1 < r' j := fun j ↦ (holderConjugate_of_one_lt (hr j)).symm.lt
  have h1D (j : Fin m) :
      ∃ Cj > 0, ∀ sj : ℕ,
        eLZProfileNorm1D (p' j) (-α j) (τ' j)
          (fun t ↦ ENNReal.ofReal (min ((2 : ℝ) ^ ((sj : ℝ) / r' j)) (t ^ (-(1 / r' j))))) ≤
          ENNReal.ofReal (Cj * ((2 : ℝ) ^ ((sj : ℝ) * (1 / p j - 1 / r j)) *
            ((sj : ℝ) + 1) ^ (-α j))) := by
    have hδ : 0 < 1 / p j - 1 / r j :=
      sub_pos.2 (one_div_lt_one_div_of_lt (zero_lt_one.trans (hp j)) (hpr j))
    obtain ⟨Cj, hCj, hbd⟩ := eLZProfileNorm1D_min_rpow_le
      (zero_lt_one.trans (hp' j)) (zero_lt_one.trans (hτ' j)) hδ (-α j)
    refine ⟨Cj, hCj, fun sj ↦ ?_⟩
    have hp1 : 1 / p j + 1 / p' j = 1 := by
      dsimp [p']; simpa [one_div] using (holderConjugate_of_one_lt (hp j)).inv_add_inv_eq_one
    have hr1 : 1 / r j + 1 / r' j = 1 := by
      dsimp [r']; simpa [one_div] using (holderConjugate_of_one_lt (hr j)).inv_add_inv_eq_one
    have heq1 : (sj : ℝ) * (1 / r' j) = (sj : ℝ) / r' j := by ring
    have heq2 : 1 / r' j - 1 / p' j = 1 / p j - 1 / r j := by linarith
    simpa only [heq1, heq2] using hbd (θ := 1 / r' j) (by linarith)
      ((div_le_one (zero_lt_one.trans (hr' j))).2 (hr' j).le) sj
  choose Cj hCj h1D_bd using h1D
  refine ⟨(10 : ℝ) ^ m * ∏ j : Fin m, Cj j,
    mul_pos (by positivity) (Finset.prod_pos fun j _ ↦ hCj j), fun s T hT ↦ ?_⟩
  have hcont_T : Continuous T := hT.continuous
  set coeff : ℝ := ((10 : ℝ) ^ m * ∏ j : Fin m, Cj j) *
    ∏ j : Fin m, (2 : ℝ) ^ ((s j : ℝ) * (1 / p j - 1 / r j)) * ((s j : ℝ) + 1) ^ (-α j)
  have hcoeff_pos : 0 < coeff := mul_pos (mul_pos (by positivity)
    (Finset.prod_pos fun j _ ↦ hCj j)) (Finset.prod_pos fun j _ ↦
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos (by positivity) _))
  by_cases hT0 : eAnisotropicLZNorm T p α τ = 0
  · have hpair := lintegral_enorm_mul_le_eAnisotropicLZNorm_mul hcont_T.aestronglyMeasurable
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : UnitAddTorus (Fin m) ↦ (1 : ℂ))
        volume) hp hτ α
    have hL1_zero : ∫⁻ x : UnitAddTorus (Fin m), ‖T x‖ₑ = 0 :=
      le_antisymm (by simpa [hT0] using hpair) zero_le
    rw [eIteratedMixedLpNorm_congr_ae r
        ((lintegral_eq_zero_iff hcont_T.eNorm.measurable).1 hL1_zero),
      eIteratedMixedLpNorm_zero (fun j ↦ zero_lt_one.trans (hr j))]
    exact zero_le
  · have hbdd : ∃ B < ∞, ∀ x : UnitAddTorus (Fin m), ‖T x‖ₑ ≤ B := by
      rcases (isTrigPolySupportedIn_def _ _).1 hT with ⟨F, c, _, hT_eq⟩
      refine ⟨ENNReal.ofReal (∑ k ∈ F, ‖c k‖) + 1, ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
        ENNReal.one_lt_top⟩, fun x ↦ ?_⟩
      rw [← ofReal_norm, hT_eq x]
      refine (ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun k _ ↦ ?_))).trans le_self_add
      rw [norm_smul, UnitAddTorus.norm_mFourier_apply, mul_one]
    refine eIteratedMixedLpNorm_le_of_forall_lintegral_mul_le hr hcont_T.eNorm.measurable hbdd
      fun h hh ↦ ?_
    by_cases hh_top : eIteratedMixedLpNorm r' h = ∞
    · rw [hh_top, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.2 hcoeff_pos).ne' hT0)]
      exact le_top
    · let g : UnitAddTorus (Fin m) → ℝ≥0∞ := fun y ↦
        ∫⁻ x, h x * ENNReal.ofReal |vpKernelMulti s (x - y)|
      have hg_meas : Measurable g := (lowerSemicontinuous_lintegral_vpKernelMulti s hh).measurable
      have hK_bdd (z : UnitAddTorus (Fin m)) :
          ENNReal.ofReal |vpKernelMulti s z| ≤
            ENNReal.ofReal (∏ j : Fin m, 10 * (2 : ℝ) ^ (s j)) := by
        refine ENNReal.ofReal_le_ofReal ?_; rw [vpKernelMulti_def, Finset.abs_prod]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
        have h1 := UnitAddTorus.abs_unitVPKernel_le (2 ^ s j) (z j)
        push_cast at h1; linarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := s j)]
      have hg_lt_top (y : UnitAddTorus (Fin m)) : g y < ∞ := by
        have h1 : g y ≤ ENNReal.ofReal (∏ j : Fin m, 10 * (2 : ℝ) ^ (s j)) * ∫⁻ x, h x :=
          (lintegral_mono fun x ↦ mul_le_mul_right (hK_bdd (x - y)) _).trans_eq
            (by rw [lintegral_mul_const _ hh, mul_comm])
        exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((lintegral_le_eIteratedMixedLpNorm (fun j ↦ (hr' j).le) hh).trans_lt
            (lt_top_iff_ne_top.2 hh_top)))
      let gC : UnitAddTorus (Fin m) → ℂ := fun y ↦ ((g y).toReal : ℂ)
      have hgC_meas : AEStronglyMeasurable gC volume :=
        (Complex.continuous_ofReal.measurable.comp hg_meas.ennreal_toReal).aestronglyMeasurable
      have hgC_enorm (y : UnitAddTorus (Fin m)) : ‖gC y‖ₑ = g y := by
        dsimp [gC]; rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hg_lt_top y).ne]
      have hpair := lintegral_enorm_mul_le_eAnisotropicLZNorm_mul hcont_T.aestronglyMeasurable
        hgC_meas hp hτ α
      simp_rw [hgC_enorm] at hpair
      have hgC_lz : eAnisotropicLZNorm gC p' (-α) τ' ≤
          ENNReal.ofReal coeff * eIteratedMixedLpNorm r' h := by
        rw [eAnisotropicLZNorm_def, show (‖gC ·‖ₑ) = g from funext hgC_enorm]
        have hprof_mono := eIteratedLZProfileNorm_mono (p := p') (α := -α) (τ := τ')
          (iteratedRearrangement g) _ (fun j ↦ (zero_lt_one.trans (hτ' j)).le) fun t ht ↦
          iteratedRearrangement_vpKernelMulti_le hr' s hh fun j ↦ (ht j (mem_univ j)).1
        have hconst_mul := eIteratedLZProfileNorm_const_mul_ne_top p' (-α) τ'
          (fun j ↦ zero_lt_one.trans (hτ' j))
          (a := ENNReal.ofReal ((10 : ℝ) ^ m) * eIteratedMixedLpNorm r' h)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh_top)
          (fun t ↦ ∏ j : Fin m, ENNReal.ofReal
            (min ((2 : ℝ) ^ ((s j : ℝ) / r' j)) (t j ^ (-(1 / r' j)))))
        have hprod := eIteratedLZProfileNorm_prod p' (-α) τ' (fun j ↦ zero_lt_one.trans (hτ' j))
          (fun j t ↦ ENNReal.ofReal (min ((2 : ℝ) ^ ((s j : ℝ) / r' j)) (t ^ (-(1 / r' j)))))
          fun j ↦ ENNReal.continuous_ofReal.measurable.comp
            (measurable_const.min (measurable_id.pow_const _))
        have hprof_le : eIteratedLZProfileNorm p' (-α) τ' (fun t ↦ ∏ j : Fin m, ENNReal.ofReal
              (min ((2 : ℝ) ^ ((s j : ℝ) / r' j)) (t j ^ (-(1 / r' j))))) ≤
            ENNReal.ofReal (∏ j : Fin m, Cj j *
              ((2 : ℝ) ^ ((s j : ℝ) * (1 / p j - 1 / r j)) * ((s j : ℝ) + 1) ^ (-α j))) := by
          rw [hprod, ENNReal.ofReal_prod_of_nonneg fun j _ ↦ mul_nonneg (hCj j).le
            (mul_nonneg (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg (by positivity) _))]
          exact Finset.prod_le_prod fun j _ ↦ h1D_bd j (s j)
        refine hprof_mono.trans ((hconst_mul.trans_le (mul_le_mul_right hprof_le _)).trans_eq ?_)
        rw [Finset.prod_mul_distrib, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp [coeff]; ring
      calc ∫⁻ x, ‖T x‖ₑ * h x
          ≤ ∫⁻ y, ‖T y‖ₑ * g y := lintegral_enorm_mul_le_lintegral_vpKernelMulti hT hh
        _ ≤ eAnisotropicLZNorm T p α τ * eAnisotropicLZNorm gC p' (-α) τ' := hpair
        _ ≤ eAnisotropicLZNorm T p α τ * (ENNReal.ofReal coeff * eIteratedMixedLpNorm r' h) :=
            mul_le_mul_right hgC_lz _
        _ = (ENNReal.ofReal coeff * eAnisotropicLZNorm T p α τ) * eIteratedMixedLpNorm r' h := by
            rw [mul_left_comm, mul_assoc]

/-- Specialization of the multivariate periodic Nikol'skii inequality to dyadic Fourier blocks
`dyadicBlock f s`. -/
theorem eIteratedMixedLpNorm_dyadicBlock_le {m : ℕ}
    {p r τ : Fin m → ℝ} (hp : ∀ j, 1 < p j) (hpr : ∀ j, p j < r j)
    (hτ : ∀ j, 1 < τ j) (α : Fin m → ℝ) :
    ∃ C > 0, ∀ (s : Fin m → ℕ) (f : UnitAddTorus (Fin m) → ℂ),
      eIteratedMixedLpNorm r (fun x ↦ ‖dyadicBlock f s x‖ₑ) ≤
        ENNReal.ofReal (C * ∏ j : Fin m,
          (2 : ℝ) ^ ((s j : ℝ) * (1 / p j - 1 / r j)) * ((s j : ℝ) + 1) ^ (-α j)) *
        eAnisotropicLZNorm (dyadicBlock f s) p α τ := by
  obtain ⟨C, hC, hbd⟩ := eIteratedMixedLpNorm_trigPoly_le_eAnisotropicLZNorm hp hpr hτ α
  exact ⟨C, hC, fun s f ↦ hbd s (dyadicBlock f s)
    ((isTrigPolySupportedIn_dyadicBlock f s).mono (dyadicShell_subset_freqBox s))⟩

end NikolskiiInequality

end Papers.arxiv_2106_07188
