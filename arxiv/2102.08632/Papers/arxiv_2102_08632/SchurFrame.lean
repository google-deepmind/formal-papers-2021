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

public import Papers.arxiv_2102_08632.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Mixed-Norm Schur's Test and Frame Grid Partition of Unity

This module proves the continuous, continuous-to-discrete, and discrete-to-continuous mixed-norm
Schur boundedness theorems (`L^{p, q}` and `ℓ^{p, q}`), together with the uniform grid `(x, y)`
(`gridX`, `gridY`), its relative separation and gap properties, finite box density, and exact
almost-everywhere box partition of unity.

## Main declarations

* `Papers.«arxiv-2102.08632».eSchur0Norm`,
  `Papers.«arxiv-2102.08632».eMixedLpNorm_lintegral_mul_le`: mixed-norm Schur's test in
  `ℝ≥0∞` via Minkowski's integral inequality and `L^p` Schur's test.
* `Papers.«arxiv-2102.08632».memMixedFun_integralOp`,
  `Papers.«arxiv-2102.08632».mixedFunNorm_integralOp_le`: boundedness of `integralOp n K` on
  `L^{p, q}` when `wNorm n K < ∞`.
* `Papers.«arxiv-2102.08632».eMixedSeq_integral_mul_le`,
  `Papers.«arxiv-2102.08632».eMixedLpNorm_tsum_mul_le`: discrete-to-continuous and
  continuous-to-discrete mixed Schur bounds for box-averaged atoms and box averages.
* `Papers.«arxiv-2102.08632».gridX`, `Papers.«arxiv-2102.08632».gridY`,
  `Papers.«arxiv-2102.08632».gridQ`, `Papers.«arxiv-2102.08632».isRelSeparated_grid`,
  `Papers.«arxiv-2102.08632».hasGap_grid`, `Papers.«arxiv-2102.08632».gridDensity_grid_bounds`,
  `Papers.«arxiv-2102.08632».finite_cube_grid`, `Papers.«arxiv-2102.08632».tsum_gridQ_ae`:
  uniform lattice `(x, y)` with `IsRelSeparated`, `HasGap`, finite `gridDensity`, and exact
  almost-everywhere partition of unity `∑_γ 2^{-(n+1)} 1_{Q_γ} = 1`.

## Source correspondence

* Section 2 (`Random.tex:122-162`): integral operator `T`, relatively separated lattice `Γ`,
  gap `η`, and box partition of unity for Jiang–Sun [JS] frame construction.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2102_08632

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

section MixedSchurTest

/-- Heterogeneous `W⁰`-type Schur norm `(sup_x ∫⁻ s, K₁ x s ∂ν)^(1 - 1/p) *
(sup_s ∫⁻ x, K₁ x s ∂μ)^(1/p)` in `ℝ≥0∞`. -/
noncomputable def eSchur0Norm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (K₁ : α → β → ℝ≥0∞) (p : ℝ≥0∞) : ℝ≥0∞ :=
  (⨆ x, ∫⁻ s, K₁ x s ∂ν) ^ (1 - p.toReal⁻¹) * (⨆ s, ∫⁻ x, K₁ x s ∂μ) ^ p.toReal⁻¹

theorem eSchur0Norm_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (K₁ : α → β → ℝ≥0∞) (p : ℝ≥0∞) :
    eSchur0Norm μ ν K₁ p =
      (⨆ x, ∫⁻ s, K₁ x s ∂ν) ^ (1 - p.toReal⁻¹) * (⨆ s, ∫⁻ x, K₁ x s ∂μ) ^ p.toReal⁻¹ := by
  rfl

private theorem ennreal_rpow_one_sub_mul_rpow (a : ℝ≥0∞) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    a ^ (1 - r) * a ^ r = a := by
  rcases eq_or_lt_of_le hr0 with rfl | hr0'
  · simp
  rcases eq_or_lt_of_le hr1 with rfl | hr1'
  · simp
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [sub_pos.2 hr1', hr0']
  rcases eq_or_ne a ∞ with rfl | hatop
  · simp [sub_pos.2 hr1', hr0']
  rw [← ENNReal.rpow_add _ _ ha0 hatop, sub_add_cancel, ENNReal.rpow_one]

private theorem inv_toReal_le_one {p : ℝ≥0∞} (hp : 1 ≤ p) : p.toReal⁻¹ ≤ 1 := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · simp
  · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hptop hp)

theorem eSchur0Norm_le_eW0Norm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (K₁ : α → α → ℝ≥0∞) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eSchur0Norm μ μ K₁ p ≤ eW0Norm μ K₁ := by
  rw [eSchur0Norm_def, eW0Norm_def]
  have h1 : 0 ≤ p.toReal⁻¹ := by positivity
  have h2 : p.toReal⁻¹ ≤ 1 := inv_toReal_le_one hp
  calc (⨆ x, ∫⁻ s, K₁ x s ∂μ) ^ (1 - p.toReal⁻¹) * (⨆ s, ∫⁻ x, K₁ x s ∂μ) ^ p.toReal⁻¹
      ≤ (max (⨆ x, ∫⁻ s, K₁ x s ∂μ) (⨆ s, ∫⁻ x, K₁ x s ∂μ)) ^ (1 - p.toReal⁻¹) *
          (max (⨆ x, ∫⁻ s, K₁ x s ∂μ) (⨆ s, ∫⁻ x, K₁ x s ∂μ)) ^ p.toReal⁻¹ := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max (⨆ x, ∫⁻ s, K₁ x s ∂μ) (⨆ s, ∫⁻ x, K₁ x s ∂μ) :=
        ennreal_rpow_one_sub_mul_rpow _ h1 h2

private theorem eMixedLpNorm_enorm_eq {α β ε : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace ε] [ContinuousENorm ε] {μ : Measure α} {ν : Measure β} [SFinite μ]
    [SFinite ν] {f : α × β → ε} (hf : AEStronglyMeasurable f (μ.prod ν)) (p q : ℝ≥0∞) :
    eMixedLpNorm (fun z ↦ ‖f z‖ₑ) p q μ ν = eMixedLpNorm f p q μ ν := by
  simpa using eMixedLpNorm_enorm_rpow hf one_pos p q

private theorem eLpNorm_lintegral_le_lintegral_eLpNorm {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {f : α → β → ℝ≥0∞}
    (hf : AEMeasurable (Function.uncurry f) (μ.prod ν)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫⁻ y, f x y ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x ↦ f x y) p μ ∂ν := by
  set f' : α → β → ℝ≥0∞ := Function.curry (hf.mk _)
  have hf'm : Measurable (Function.uncurry f') := by
    simpa [f'] using hf.measurable_mk
  have hff' : ∀ᵐ z ∂μ.prod ν, Function.uncurry f z = Function.uncurry f' z := by
    filter_upwards [hf.ae_eq_mk] with z hz
    simpa [f'] using hz
  have hL : (fun x ↦ ∫⁻ y, f x y ∂ν) =ᵐ[μ] fun x ↦ ∫⁻ y, f' x y ∂ν := by
    filter_upwards [Measure.ae_ae_of_ae_prod hff'] with x hx
    exact lintegral_congr_ae hx
  have hswap : ∀ᵐ z ∂ν.prod μ, Function.uncurry f z.swap = Function.uncurry f' z.swap :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hff'
  have hR : (fun y ↦ eLpNorm (fun x ↦ f x y) p μ) =ᵐ[ν]
      fun y ↦ eLpNorm (fun x ↦ f' x y) p μ := by
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
    exact eLpNorm_congr_ae hy
  rw [eLpNorm_congr_ae hL, lintegral_congr_ae hR]
  rcases eq_or_ne p ∞ with rfl | hptop
  · have hmeasL : AEStronglyMeasurable (fun x ↦ ∫⁻ y, f' x y ∂ν) μ :=
      hf'm.lintegral_prod_right'.aestronglyMeasurable
    rw [eLpNorm_exponent_top hmeasL]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    set M : β → ℝ≥0∞ := fun y ↦ eLpNorm (fun x ↦ f' x y) ∞ μ
    have hM_meas : Measurable M :=
      (hf'm.comp measurable_swap).eLpNorm_prod_right
    have hM_ae : ∀ y, ∀ᵐ x ∂μ, f' x y ≤ M y := fun y ↦ by
      have hsec : AEStronglyMeasurable (fun x ↦ f' x y) μ :=
        (hf'm.comp measurable_prodMk_right).aestronglyMeasurable
      simpa [M, eLpNorm_exponent_top hsec, eNorm_eq_self] using
        ae_le_eLpNormEssSup (f := fun x ↦ f' x y) (μ := μ)
    have hprod_ae : ∀ᵐ z ∂μ.prod ν, f' z.1 z.2 ≤ M z.2 := by
      have hswap_ae : ∀ᵐ z ∂ν.prod μ, f' z.2 z.1 ≤ M z.1 :=
        (Measure.ae_prod_iff_ae_ae (p := fun q : β × α ↦ f' q.2 q.1 ≤ M q.1)
          (measurableSet_le (hf'm.comp measurable_swap) (hM_meas.comp measurable_fst))).2
          (Eventually.of_forall hM_ae)
      exact (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hswap_ae
    filter_upwards [Measure.ae_ae_of_ae_prod hprod_ae] with x hx
    rw [eNorm_eq_self]
    exact lintegral_mono_ae hx
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
  have hmeasL : AEStronglyMeasurable (fun x ↦ ∫⁻ y, f' x y ∂ν) μ :=
    hf'm.lintegral_prod_right'.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeasL]
  simp only [eNorm_eq_self]
  refine (TauCeti.lintegral_Lp_lintegral_le hf'm.aemeasurable hr).trans_eq ?_
  refine lintegral_congr fun y ↦ ?_
  have hsec : AEStronglyMeasurable (fun x ↦ f' x y) μ :=
    (hf'm.comp measurable_prodMk_right).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hsec]
  simp only [eNorm_eq_self]

private theorem measurePreserving_prodProd_unshuffle {α₁ β₁ α₂ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace β₁] [MeasurableSpace α₂] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (μ₂ : Measure β₁) (ν₁ : Measure α₂) (ν₂ : Measure β₂)
    [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂] :
    MeasurePreserving (fun q : (β₁ × β₂) × (α₁ × α₂) ↦ ((q.2.1, q.1.1), (q.2.2, q.1.2)))
      ((μ₂.prod ν₂).prod (μ₁.prod ν₁)) ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) := by
  have h1 := measurePreserving_prodAssoc μ₂ ν₂ (μ₁.prod ν₁)
  have h2 := (MeasurePreserving.id μ₂).prod
    (Measure.measurePreserving_swap (μ := ν₂) (ν := μ₁.prod ν₁))
  have h3 := (MeasurePreserving.id μ₂).prod (measurePreserving_prodAssoc μ₁ ν₁ ν₂)
  have h4 := (MeasurePreserving.id μ₂).prod ((MeasurePreserving.id μ₁).prod
    (Measure.measurePreserving_swap (μ := ν₁) (ν := ν₂)))
  have h5 := Measure.measurePreserving_swap (μ := μ₂) (ν := μ₁.prod (ν₂.prod ν₁))
  have h6 := measurePreserving_prodAssoc μ₁ (ν₂.prod ν₁) μ₂
  have h7 := (MeasurePreserving.id μ₁).prod
    (Measure.measurePreserving_swap (μ := ν₂.prod ν₁) (ν := μ₂))
  have h8 := (measurePreserving_prodAssoc μ₁ μ₂ (ν₂.prod ν₁)).symm
  have h9 := (MeasurePreserving.id (μ₁.prod μ₂)).prod
    (Measure.measurePreserving_swap (μ := ν₂) (ν := ν₁))
  exact h9.comp (h8.comp (h7.comp (h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1)))))))

/-- General heterogeneous mixed-norm Schur's test in `ℝ≥0∞` under a.e. row and column bounds
for four `SFinite` measures `μ₁, μ₂, ν₁, ν₂` and exponents `1 ≤ p, q ≤ ∞`. -/
theorem eMixedLpNorm_lintegral_mul_le_of_bounds {α₁ β₁ α₂ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace β₁] [MeasurableSpace α₂] [MeasurableSpace β₂]
    {μ₁ : Measure α₁} {μ₂ : Measure β₁} {ν₁ : Measure α₂} {ν₂ : Measure β₂}
    [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    {H : (α₁ × β₁) → (α₂ × β₂) → ℝ≥0∞}
    (hH : AEMeasurable (Function.uncurry H) ((μ₁.prod μ₂).prod (ν₁.prod ν₂)))
    {g : α₂ × β₂ → ℝ≥0∞} (hg : AEMeasurable g (ν₁.prod ν₂))
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {A₁ B₁ : β₁ → β₂ → ℝ≥0∞} {A₂ B₂ : ℝ≥0∞}
    (hA₁ : ∀ᵐ yt ∂μ₂.prod ν₂, ∀ᵐ x ∂μ₁, ∫⁻ s, H (x, yt.1) (s, yt.2) ∂ν₁ ≤ A₁ yt.1 yt.2)
    (hB₁ : ∀ᵐ yt ∂μ₂.prod ν₂, ∀ᵐ s ∂ν₁, ∫⁻ x, H (x, yt.1) (s, yt.2) ∂μ₁ ≤ B₁ yt.1 yt.2)
    (hA₂ : ∀ᵐ y ∂μ₂, ∫⁻ t, A₁ y t ^ (1 - p.toReal⁻¹) * B₁ y t ^ p.toReal⁻¹ ∂ν₂ ≤ A₂)
    (hB₂ : ∀ᵐ t ∂ν₂, ∫⁻ y, A₁ y t ^ (1 - p.toReal⁻¹) * B₁ y t ^ p.toReal⁻¹ ∂μ₂ ≤ B₂) :
    eMixedLpNorm (fun z ↦ ∫⁻ w, H z w * g w ∂(ν₁.prod ν₂)) p q μ₁ μ₂ ≤
      A₂ ^ (1 - q.toReal⁻¹) * B₂ ^ q.toReal⁻¹ * eMixedLpNorm g p q ν₁ ν₂ := by
  set H' : (α₁ × β₁) → (α₂ × β₂) → ℝ≥0∞ := Function.curry (hH.mk _)
  have hH'm : Measurable (Function.uncurry H') := by simpa [H'] using hH.measurable_mk
  set g' : α₂ × β₂ → ℝ≥0∞ := hg.mk _
  have hg'm : Measurable g' := hg.measurable_mk
  have hHH' : ∀ᵐ p ∂(μ₁.prod μ₂).prod (ν₁.prod ν₂),
      Function.uncurry H p = Function.uncurry H' p := hH.ae_eq_mk
  have hL : (fun z ↦ ∫⁻ w, H z w * g w ∂(ν₁.prod ν₂)) =ᵐ[μ₁.prod μ₂]
      fun z ↦ ∫⁻ w, H' z w * g' w ∂(ν₁.prod ν₂) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hHH'] with z hz
    refine lintegral_congr_ae ?_
    filter_upwards [hz, hg.ae_eq_mk] with w hzw hgw
    change H z w = H' z w at hzw
    rw [hzw, hgw]
  rw [eMixedLpNorm_congr_ae hL, eMixedLpNorm_congr_ae hg.ae_eq_mk]
  set R : β₁ → β₂ → ℝ≥0∞ := fun y t ↦
    eLpNorm (fun x ↦ ∫⁻ s, H' (x, y) (s, t) ∂ν₁) ∞ μ₁
  set C : β₁ → β₂ → ℝ≥0∞ := fun y t ↦
    eLpNorm (fun s ↦ ∫⁻ x, H' (x, y) (s, t) ∂μ₁) ∞ ν₁
  have hHxm : Measurable fun p : α₁ × (β₁ × β₂) ↦ ∫⁻ s, H' (p.1, p.2.1) (s, p.2.2) ∂ν₁ := by
    have hcomp : Measurable fun q : (α₁ × (β₁ × β₂)) × α₂ ↦
        H' (q.1.1, q.1.2.1) (q.2, q.1.2.2) :=
      hH'm.comp ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk
        (measurable_snd.prodMk measurable_fst.snd.snd))
    exact hcomp.lintegral_prod_right'
  have hHsm : Measurable fun p : α₂ × (β₁ × β₂) ↦ ∫⁻ x, H' (x, p.2.1) (p.1, p.2.2) ∂μ₁ := by
    have hcomp : Measurable fun q : (α₂ × (β₁ × β₂)) × α₁ ↦
        H' (q.2, q.1.2.1) (q.1.1, q.1.2.2) :=
      hH'm.comp ((measurable_snd.prodMk measurable_fst.snd.fst).prodMk
        (measurable_fst.fst.prodMk measurable_fst.snd.snd))
    exact hcomp.lintegral_prod_right'
  have hRm : Measurable (Function.uncurry R) := (hHxm.comp measurable_swap).eLpNorm_prod_right
  have hCm : Measurable (Function.uncurry C) := (hHsm.comp measurable_swap).eLpNorm_prod_right
  set k₂ : β₁ → β₂ → ℝ≥0∞ := fun y t ↦ R y t ^ (1 - p.toReal⁻¹) * C y t ^ p.toReal⁻¹
  have hk₂m : Measurable (Function.uncurry k₂) := (hRm.pow_const _).mul (hCm.pow_const _)
  have hinner (y : β₁) :
      eLpNorm (fun x ↦ ∫⁻ w, H' (x, y) w * g' w ∂(ν₁.prod ν₂)) p μ₁ ≤
        ∫⁻ t, k₂ y t * eLpNorm (fun s ↦ g' (s, t)) p ν₁ ∂ν₂ := by
    have hprod_eq (x : α₁) :
        ∫⁻ w, H' (x, y) w * g' w ∂(ν₁.prod ν₂) =
          ∫⁻ t, ∫⁻ s, H' (x, y) (s, t) * g' (s, t) ∂ν₁ ∂ν₂ := by
      have hm : Measurable fun w : α₂ × β₂ ↦ H' (x, y) w * g' w :=
        (hH'm.comp (measurable_const.prodMk measurable_id)).mul hg'm
      rw [lintegral_prod _ hm.aemeasurable, lintegral_lintegral_swap]
      exact hm.aemeasurable
    simp_rw [hprod_eq]
    have hjoint : Measurable fun q : (α₁ × β₂) × α₂ ↦
        H' (q.1.1, y) (q.2, q.1.2) * g' (q.2, q.1.2) :=
      (hH'm.comp ((measurable_fst.fst.prodMk measurable_const).prodMk
        (measurable_snd.prodMk measurable_fst.snd))).mul
        (hg'm.comp (measurable_snd.prodMk measurable_fst.snd))
    refine (eLpNorm_lintegral_le_lintegral_eLpNorm hjoint.lintegral_prod_right'.aemeasurable
      hp).trans (lintegral_mono fun t ↦ ?_)
    have hkt : Measurable (Function.uncurry fun x s ↦ H' (x, y) (s, t)) :=
      hH'm.comp ((measurable_fst.prodMk measurable_const).prodMk
        (measurable_snd.prodMk measurable_const))
    have hgt : Measurable fun s ↦ g' (s, t) := hg'm.comp measurable_prodMk_right
    have hRx : ∀ᵐ x ∂μ₁, ∫⁻ s, H' (x, y) (s, t) ∂ν₁ ≤ R y t := by
      have hm : AEStronglyMeasurable (fun x ↦ ∫⁻ s, H' (x, y) (s, t) ∂ν₁) μ₁ :=
        hkt.lintegral_prod_right'.aestronglyMeasurable
      simpa [R, eLpNorm_exponent_top hm, eNorm_eq_self] using
        ae_le_eLpNormEssSup (f := fun x ↦ ∫⁻ s, H' (x, y) (s, t) ∂ν₁) (μ := μ₁)
    have hCs : ∀ᵐ s ∂ν₁, ∫⁻ x, H' (x, y) (s, t) ∂μ₁ ≤ C y t := by
      have hm : AEStronglyMeasurable (fun s ↦ ∫⁻ x, H' (x, y) (s, t) ∂μ₁) ν₁ :=
        hkt.lintegral_prod_left'.aestronglyMeasurable
      simpa [C, eLpNorm_exponent_top hm, eNorm_eq_self] using
        ae_le_eLpNormEssSup (f := fun s ↦ ∫⁻ x, H' (x, y) (s, t) ∂μ₁) (μ := ν₁)
    exact TauCeti.eLpNorm_lintegral_mul_le hkt.aemeasurable hgt.aemeasurable hp hRx hCs
  have hk₂_ae : ∀ᵐ yt ∂μ₂.prod ν₂,
      k₂ yt.1 yt.2 ≤ A₁ yt.1 yt.2 ^ (1 - p.toReal⁻¹) * B₁ yt.1 yt.2 ^ p.toReal⁻¹ := by
    have hshuf : ∀ᵐ q ∂(μ₂.prod ν₂).prod (μ₁.prod ν₁),
        H (q.2.1, q.1.1) (q.2.2, q.1.2) = H' (q.2.1, q.1.1) (q.2.2, q.1.2) :=
      (measurePreserving_prodProd_unshuffle μ₁ μ₂ ν₁ ν₂).quasiMeasurePreserving.ae hHH'
    filter_upwards [hA₁, hB₁, Measure.ae_ae_of_ae_prod hshuf] with yt hytA hytB hytEq
    have hRle : R yt.1 yt.2 ≤ A₁ yt.1 yt.2 := by
      have hm : AEStronglyMeasurable (fun x ↦ ∫⁻ s, H' (x, yt.1) (s, yt.2) ∂ν₁) μ₁ :=
        (hHxm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      rw [show R yt.1 yt.2 = eLpNormEssSup (fun x ↦ ∫⁻ s, H' (x, yt.1) (s, yt.2) ∂ν₁) μ₁ from
        eLpNorm_exponent_top hm]
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      filter_upwards [hytA, Measure.ae_ae_of_ae_prod hytEq] with x hx hxEq
      rw [eNorm_eq_self, ← lintegral_congr_ae hxEq]
      exact hx
    have hCle : C yt.1 yt.2 ≤ B₁ yt.1 yt.2 := by
      have hm : AEStronglyMeasurable (fun s ↦ ∫⁻ x, H' (x, yt.1) (s, yt.2) ∂μ₁) ν₁ :=
        (hHsm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      rw [show C yt.1 yt.2 = eLpNormEssSup (fun s ↦ ∫⁻ x, H' (x, yt.1) (s, yt.2) ∂μ₁) ν₁ from
        eLpNorm_exponent_top hm]
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      have hytEq' : ∀ᵐ q ∂ν₁.prod μ₁,
          H (q.2, yt.1) (q.1, yt.2) = H' (q.2, yt.1) (q.1, yt.2) :=
        Measure.measurePreserving_swap.quasiMeasurePreserving.ae hytEq
      filter_upwards [hytB, Measure.ae_ae_of_ae_prod hytEq'] with s hs hsEq
      rw [eNorm_eq_self, ← lintegral_congr_ae hsEq]
      exact hs
    exact mul_le_mul' (ENNReal.rpow_le_rpow hRle (sub_nonneg.2 (inv_toReal_le_one hp)))
      (ENNReal.rpow_le_rpow hCle (by positivity))
  have hk₂A₂ : ∀ᵐ y ∂μ₂, ∫⁻ t, k₂ y t ∂ν₂ ≤ A₂ := by
    filter_upwards [hA₂, Measure.ae_ae_of_ae_prod hk₂_ae] with y hy hyk
    exact (lintegral_mono_ae hyk).trans hy
  have hk₂B₂ : ∀ᵐ t ∂ν₂, ∫⁻ y, k₂ y t ∂μ₂ ≤ B₂ := by
    have hk₂_swap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hk₂_ae
    filter_upwards [hB₂, Measure.ae_ae_of_ae_prod hk₂_swap] with t ht htk
    exact (lintegral_mono_ae htk).trans ht
  have hout_meas : AEStronglyMeasurable
      (fun y ↦ eLpNorm (fun x ↦ ∫⁻ w, H' (x, y) w * g' w ∂(ν₁.prod ν₂)) p μ₁) μ₂ := by
    have hm : Measurable fun z : α₁ × β₁ ↦ ∫⁻ w, H' z w * g' w ∂(ν₁.prod ν₂) :=
      (hH'm.mul (hg'm.comp measurable_snd)).lintegral_prod_right'
    exact hm.aestronglyMeasurable.eLpNorm_prod_left
  have hg_slice : Measurable fun t ↦ eLpNorm (fun s ↦ g' (s, t)) p ν₁ :=
    (hg'm.comp measurable_swap).eLpNorm_prod_right
  rw [eMixedLpNorm_def, eMixedLpNorm_def (f := g')]
  refine (eLpNorm_mono_eNorm hout_meas
    (g := fun y ↦ ∫⁻ t, k₂ y t * eLpNorm (fun s ↦ g' (s, t)) p ν₁ ∂ν₂)
    fun y ↦ by simpa [eNorm_eq_self] using hinner y).trans ?_
  exact TauCeti.eLpNorm_lintegral_mul_le hk₂m.aemeasurable hg_slice.aemeasurable hq hk₂A₂ hk₂B₂

/-- **Mixed-norm Schur's test** in `ℝ≥0∞` on homogeneous `SFinite` spaces `(α, μ₁)` and
`(β, μ₂)` for `1 ≤ p, q ≤ ∞`. -/
theorem eMixedLpNorm_lintegral_mul_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₁] [SFinite μ₂]
    {H : (α × β) → (α × β) → ℝ≥0∞}
    (hH : AEMeasurable (Function.uncurry H) ((μ₁.prod μ₂).prod (μ₁.prod μ₂)))
    {g : α × β → ℝ≥0∞} (hg : AEMeasurable g (μ₁.prod μ₂))
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    eMixedLpNorm (fun z ↦ ∫⁻ w, H z w * g w ∂(μ₁.prod μ₂)) p q μ₁ μ₂ ≤
      eW0Norm μ₂ (fun y t ↦ eW0Norm μ₁ (fun x s ↦ H (x, y) (s, t))) *
        eMixedLpNorm g p q μ₁ μ₂ := by
  set k₁ : β → β → ℝ≥0∞ := fun y t ↦ eW0Norm μ₁ (fun x s ↦ H (x, y) (s, t))
  set M := eW0Norm μ₂ k₁
  have hk₁ (y t : β) : k₁ y t ^ (1 - p.toReal⁻¹) * k₁ y t ^ p.toReal⁻¹ = k₁ y t :=
    ennreal_rpow_one_sub_mul_rpow _ (by positivity) (inv_toReal_le_one hp)
  have hM : M ^ (1 - q.toReal⁻¹) * M ^ q.toReal⁻¹ = M :=
    ennreal_rpow_one_sub_mul_rpow _ (by positivity) (inv_toReal_le_one hq)
  refine (eMixedLpNorm_lintegral_mul_le_of_bounds hH hg hp hq (A₁ := k₁) (B₁ := k₁)
    (A₂ := M) (B₂ := M) ?_ ?_ ?_ ?_).trans_eq (by rw [hM])
  · exact Eventually.of_forall fun yt ↦ Eventually.of_forall fun x ↦
      (le_iSup (fun x' ↦ ∫⁻ s, H (x', yt.1) (s, yt.2) ∂μ₁) x).trans
        (by dsimp only [k₁]; rw [eW0Norm_def]; exact le_max_left _ _)
  · exact Eventually.of_forall fun yt ↦ Eventually.of_forall fun s ↦
      (le_iSup (fun s' ↦ ∫⁻ x, H (x, yt.1) (s', yt.2) ∂μ₁) s).trans
        (by dsimp only [k₁]; rw [eW0Norm_def]; exact le_max_right _ _)
  · exact Eventually.of_forall fun y ↦ by
      simp_rw [hk₁]
      exact (le_iSup (fun y' ↦ ∫⁻ t, k₁ y' t ∂μ₂) y).trans
        (by dsimp only [M]; rw [eW0Norm_def]; exact le_max_left _ _)
  · exact Eventually.of_forall fun t ↦ by
      simp_rw [hk₁]
      exact (le_iSup (fun t' ↦ ∫⁻ y, k₁ y t' ∂μ₂) t).trans
        (by dsimp only [M]; rw [eW0Norm_def]; exact le_max_right _ _)

/-- Extended `L^{p, q}` bound for `integralOp n K f` in terms of `eWnorm n (‖K · ·‖ₑ)`. -/
theorem eMixedFunNorm_integralOp_le {n : ℕ} {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K)
      (((volume : Measure (Fin n → ℝ)).prod volume).prod
        ((volume : Measure (Fin n → ℝ)).prod volume)))
    {f : (Fin n → ℝ) × ℝ → ℝ}
    (hf : AEStronglyMeasurable f ((volume : Measure (Fin n → ℝ)).prod volume))
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    eMixedFunNorm n (integralOp n K f) p q ≤
      eWnorm n (fun z w ↦ ‖K z w‖ₑ) * eMixedFunNorm n f p q := by
  rw [eMixedFunNorm_def, eMixedFunNorm_def, eWnorm_def]
  have heq : integralOp n K f =
      fun z ↦ ∫ w, K z w * f w ∂((volume : Measure (Fin n → ℝ)).prod volume) :=
    funext fun z ↦ integralOp_def n K f z
  have hmeas : AEStronglyMeasurable (integralOp n K f)
      ((volume : Measure (Fin n → ℝ)).prod volume) := by
    rw [heq]
    exact (hK.mul hf.comp_snd).integral_prod_right'
  have hle : ∀ z, ‖integralOp n K f z‖ₑ ≤
      ∫⁻ w, ‖K z w‖ₑ * ‖f w‖ₑ ∂((volume : Measure (Fin n → ℝ)).prod volume) := fun z ↦ by
    rw [integralOp_def]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    exact lintegral_congr fun w ↦ by rw [eNorm_mul]
  refine (eMixedLpNorm_mono_enorm_ae hmeas
    (g := fun z ↦ ∫⁻ w, ‖K z w‖ₑ * ‖f w‖ₑ ∂((volume : Measure (Fin n → ℝ)).prod volume))
    (Eventually.of_forall fun z ↦ by simpa only [eNorm_eq_self] using hle z) p q).trans ?_
  have hS := eMixedLpNorm_lintegral_mul_le (μ₁ := (volume : Measure (Fin n → ℝ)))
    (μ₂ := (volume : Measure ℝ)) (H := fun z w ↦ ‖K z w‖ₑ) hK.eNorm hf.eNorm hp hq
  simpa only [eMixedLpNorm_enorm_eq hf] using hS

/-- Membership of `integralOp n K f` in `L^{p, q}` when `eWnorm n (‖K · ·‖ₑ) < ∞`. -/
theorem memMixedFun_integralOp {n : ℕ} {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K)
      (((volume : Measure (Fin n → ℝ)).prod volume).prod
        ((volume : Measure (Fin n → ℝ)).prod volume)))
    (hKw : eWnorm n (fun z w ↦ ‖K z w‖ₑ) < ∞)
    {f : (Fin n → ℝ) × ℝ → ℝ} {p q : ℝ≥0∞} (hf : MemMixedFun n f p q)
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    MemMixedFun n (integralOp n K f) p q := by
  rw [memMixedFun_iff, memMixedLp_iff] at hf ⊢
  have heq : integralOp n K f =
      fun z ↦ ∫ w, K z w * f w ∂((volume : Measure (Fin n → ℝ)).prod volume) :=
    funext fun z ↦ integralOp_def n K f z
  have hmeas : AEStronglyMeasurable (integralOp n K f)
      ((volume : Measure (Fin n → ℝ)).prod volume) := by
    rw [heq]
    exact (hK.mul hf.1.comp_snd).integral_prod_right'
  refine ⟨hmeas, ?_⟩
  rw [← eMixedFunNorm_def]
  exact (eMixedFunNorm_integralOp_le hK hf.1 hp hq).trans_lt
    (ENNReal.mul_lt_top hKw (by simpa [eMixedFunNorm_def] using hf.2))

/-- Real-valued `L^{p, q}` operator bound `‖T_K f‖_{p, q} ≤ ‖K‖_W ‖f‖_{p, q}`. -/
theorem mixedFunNorm_integralOp_le {n : ℕ} {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K)
      (((volume : Measure (Fin n → ℝ)).prod volume).prod
        ((volume : Measure (Fin n → ℝ)).prod volume)))
    (hKw : eWnorm n (fun z w ↦ ‖K z w‖ₑ) < ∞)
    {f : (Fin n → ℝ) × ℝ → ℝ} {p q : ℝ≥0∞} (hf : MemMixedFun n f p q)
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    mixedFunNorm n (integralOp n K f) p q ≤ wNorm n K * mixedFunNorm n f p q := by
  rw [mixedFunNorm_def, mixedLpNorm_def, mixedFunNorm_def, mixedLpNorm_def,
    wNorm_def, ← eMixedFunNorm_def, ← eMixedFunNorm_def, ← ENNReal.toReal_mul]
  rw [memMixedFun_iff, memMixedLp_iff, ← eMixedFunNorm_def] at hf
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hKw.ne hf.2.ne)
    (eMixedFunNorm_integralOp_le hK hf.1 hp hq)

private theorem aemeasurable_uncurry_prod_count {ι₁ ι₂ α : Type*}
    [MeasurableSpace ι₁] [MeasurableSingletonClass ι₁] [Countable ι₁]
    [MeasurableSpace ι₂] [MeasurableSingletonClass ι₂] [Countable ι₂]
    [MeasurableSpace α] {μ : Measure α} [SFinite μ] {H : (ι₁ × ι₂) → α → ℝ≥0∞}
    (hH : ∀ idx, AEMeasurable (H idx) μ) :
    AEMeasurable (Function.uncurry H)
      (((Measure.count : Measure ι₁).prod Measure.count).prod μ) := by
  classical
  set H' : (ι₁ × ι₂) → α → ℝ≥0∞ := fun idx ↦ (hH idx).mk _
  have hHm : Measurable (Function.uncurry H') := by
    intro s hs
    have heq : Function.uncurry H' ⁻¹' s =
        ⋃ idx : ι₁ × ι₂, (({idx.1} : Set ι₁) ×ˢ ({idx.2} : Set ι₂)) ×ˢ (H' idx ⁻¹' s) := by
      ext ⟨⟨i, j⟩, a⟩
      simp
    rw [heq]
    exact MeasurableSet.iUnion fun idx ↦
      ((measurableSet_singleton idx.1).prod (measurableSet_singleton idx.2)).prod
        ((hH idx).measurable_mk hs)
  have hnull : (((Measure.count : Measure ι₁).prod Measure.count).prod μ)
      {p : (ι₁ × ι₂) × α | Function.uncurry H p ≠ Function.uncurry H' p} = 0 := by
    choose S hS using fun idx ↦ exists_measurable_superset_of_null (ae_iff.1 (hH idx).ae_eq_mk)
    refine measure_mono_null
      (μ := ((Measure.count : Measure ι₁).prod Measure.count).prod μ)
      (t := ⋃ idx : ι₁ × ι₂, (({idx.1} : Set ι₁) ×ˢ ({idx.2} : Set ι₂)) ×ˢ S idx) ?_ ?_
    · intro ⟨⟨i, j⟩, a⟩ ha
      exact Set.mem_iUnion.2 ⟨(i, j), ⟨rfl, rfl⟩, (hS (i, j)).1 ha⟩
    · refine measure_iUnion_null fun idx ↦ ?_
      rw [Measure.prod_prod, (hS idx).2.2, mul_zero]
  exact ⟨Function.uncurry H', hHm, ae_iff.2 hnull⟩

/-- Continuous-to-discrete mixed-norm Schur's test mapping `L^{p, q}(ν₁ × ν₂)` to
`ℓ^{p, q}(ι₁ × ι₂)`. -/
theorem eMixedSeq_integral_mul_le {ι₁ ι₂ α₂ β₂ : Type*}
    [MeasurableSpace ι₁] [MeasurableSingletonClass ι₁] [Countable ι₁]
    [MeasurableSpace ι₂] [MeasurableSingletonClass ι₂] [Countable ι₂]
    [MeasurableSpace α₂] [MeasurableSpace β₂] {ν₁ : Measure α₂} {ν₂ : Measure β₂}
    [SFinite ν₁] [SFinite ν₂]
    {H : (ι₁ × ι₂) → (α₂ × β₂) → ℝ≥0∞}
    (hH : ∀ idx, AEMeasurable (H idx) (ν₁.prod ν₂))
    {g : α₂ × β₂ → ℝ≥0∞} (hg : AEMeasurable g (ν₁.prod ν₂))
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {A₁ B₁ : ι₂ → β₂ → ℝ≥0∞} {A₂ B₂ : ℝ≥0∞}
    (hA₁ : ∀ j, ∀ᵐ t ∂ν₂, ∀ i, ∫⁻ s, H (i, j) (s, t) ∂ν₁ ≤ A₁ j t)
    (hB₁ : ∀ j, ∀ᵐ t ∂ν₂, ∀ᵐ s ∂ν₁, ∑' i, H (i, j) (s, t) ≤ B₁ j t)
    (hA₂ : ∀ j, ∫⁻ t, A₁ j t ^ (1 - p.toReal⁻¹) * B₁ j t ^ p.toReal⁻¹ ∂ν₂ ≤ A₂)
    (hB₂ : ∀ᵐ t ∂ν₂, ∑' j, A₁ j t ^ (1 - p.toReal⁻¹) * B₁ j t ^ p.toReal⁻¹ ≤ B₂) :
    eMixedLpNorm (fun idx ↦ ∫⁻ w, H idx w * g w ∂(ν₁.prod ν₂)) p q Measure.count Measure.count ≤
      A₂ ^ (1 - q.toReal⁻¹) * B₂ ^ q.toReal⁻¹ * eMixedLpNorm g p q ν₁ ν₂ := by
  have hHm := aemeasurable_uncurry_prod_count hH
  refine eMixedLpNorm_lintegral_mul_le_of_bounds hHm hg hp hq (A₁ := A₁) (B₁ := B₁)
    (A₂ := A₂) (B₂ := B₂) ?_ ?_ ?_ ?_
  · rw [ae_iff]
    refine measure_mono_null (μ := (Measure.count : Measure ι₂).prod ν₂)
      (t := ⋃ j : ι₂, ({j} : Set ι₂) ×ˢ
        {t | ¬ ∀ i, ∫⁻ s, H (i, j) (s, t) ∂ν₁ ≤ A₁ j t}) ?_ ?_
    · intro ⟨j, t⟩ hjt
      refine Set.mem_iUnion.2 ⟨j, rfl, fun hforall ↦ hjt (Eventually.of_forall hforall)⟩
    · refine measure_iUnion_null fun j ↦ ?_
      rw [Measure.prod_prod, ae_iff.1 (hA₁ j), mul_zero]
  · rw [ae_iff]
    refine measure_mono_null (μ := (Measure.count : Measure ι₂).prod ν₂)
      (t := ⋃ j : ι₂, ({j} : Set ι₂) ×ˢ
        {t | ¬ ∀ᵐ s ∂ν₁, ∑' i, H (i, j) (s, t) ≤ B₁ j t}) ?_ ?_
    · intro ⟨j, t⟩ hjt
      refine Set.mem_iUnion.2 ⟨j, rfl, fun hsat ↦ hjt ?_⟩
      filter_upwards [hsat] with s hs
      rwa [lintegral_count]
    · refine measure_iUnion_null fun j ↦ ?_
      rw [Measure.prod_prod, ae_iff.1 (hB₁ j), mul_zero]
  · exact Eventually.of_forall hA₂
  · filter_upwards [hB₂] with t ht
    simpa only [lintegral_count] using ht

/-- Discrete-to-continuous mixed-norm Schur's test mapping `ℓ^{p, q}(ι₁ × ι₂)` to
`L^{p, q}(μ₁ × μ₂)`. -/
theorem eMixedLpNorm_tsum_mul_le {α₁ β₁ ι₁ ι₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace β₁]
    [MeasurableSpace ι₁] [MeasurableSingletonClass ι₁] [Countable ι₁]
    [MeasurableSpace ι₂] [MeasurableSingletonClass ι₂] [Countable ι₂]
    {μ₁ : Measure α₁} {μ₂ : Measure β₁} [SFinite μ₁] [SFinite μ₂]
    {H : (α₁ × β₁) → (ι₁ × ι₂) → ℝ≥0∞}
    (hH : ∀ idx, AEMeasurable (fun z ↦ H z idx) (μ₁.prod μ₂))
    (c : ι₁ × ι₂ → ℝ≥0∞) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {A₁ B₁ : β₁ → ι₂ → ℝ≥0∞} {A₂ B₂ : ℝ≥0∞}
    (hA₁ : ∀ j, ∀ᵐ y ∂μ₂, ∀ᵐ x ∂μ₁, ∑' i, H (x, y) (i, j) ≤ A₁ y j)
    (hB₁ : ∀ j, ∀ᵐ y ∂μ₂, ∀ i, ∫⁻ x, H (x, y) (i, j) ∂μ₁ ≤ B₁ y j)
    (hA₂ : ∀ᵐ y ∂μ₂, ∑' j, A₁ y j ^ (1 - p.toReal⁻¹) * B₁ y j ^ p.toReal⁻¹ ≤ A₂)
    (hB₂ : ∀ j, ∫⁻ y, A₁ y j ^ (1 - p.toReal⁻¹) * B₁ y j ^ p.toReal⁻¹ ∂μ₂ ≤ B₂) :
    eMixedLpNorm (fun z ↦ ∑' idx, H z idx * c idx) p q μ₁ μ₂ ≤
      A₂ ^ (1 - q.toReal⁻¹) * B₂ ^ q.toReal⁻¹ *
        eMixedLpNorm c p q Measure.count Measure.count := by
  have hHm : AEMeasurable (Function.uncurry H) ((μ₁.prod μ₂).prod
      ((Measure.count : Measure ι₁).prod (Measure.count : Measure ι₂))) := by
    have hs := aemeasurable_uncurry_prod_count (μ := μ₁.prod μ₂)
      (H := fun idx z ↦ H z idx) hH
    exact ⟨fun p ↦ hs.mk _ p.swap, hs.measurable_mk.comp measurable_swap,
      (Measure.measurePreserving_swap (μ := μ₁.prod μ₂)
        (ν := (Measure.count : Measure ι₁).prod Measure.count)).quasiMeasurePreserving.ae
        hs.ae_eq_mk⟩
  have hcnt : ∀ z, ∑' idx : ι₁ × ι₂, H z idx * c idx =
      ∫⁻ idx, H z idx * c idx ∂((Measure.count : Measure ι₁).prod Measure.count) := fun z ↦ by
    rw [lintegral_prod _ AEMeasurable.of_discrete]
    simp_rw [lintegral_count]
    exact tsum_prod' (f := fun (p : ι₁ × ι₂) ↦ H z p * c p)
  simp_rw [hcnt]
  refine eMixedLpNorm_lintegral_mul_le_of_bounds hHm AEMeasurable.of_discrete hp hq
    (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) ?_ ?_ ?_ ?_
  · rw [ae_iff]
    refine measure_mono_null (μ := μ₂.prod (Measure.count : Measure ι₂))
      (t := ⋃ j : ι₂,
        {y | ¬ ∀ᵐ x ∂μ₁, ∑' i, H (x, y) (i, j) ≤ A₁ y j} ×ˢ ({j} : Set ι₂)) ?_ ?_
    · intro ⟨y, j⟩ hyj
      refine Set.mem_iUnion.2 ⟨j, fun hsat ↦ hyj ?_, rfl⟩
      filter_upwards [hsat] with x hx
      rwa [lintegral_count]
    · refine measure_iUnion_null fun j ↦ ?_
      rw [Measure.prod_prod, ae_iff.1 (hA₁ j), zero_mul]
  · rw [ae_iff]
    refine measure_mono_null (μ := μ₂.prod (Measure.count : Measure ι₂))
      (t := ⋃ j : ι₂,
        {y | ¬ ∀ i, ∫⁻ x, H (x, y) (i, j) ∂μ₁ ≤ B₁ y j} ×ˢ ({j} : Set ι₂)) ?_ ?_
    · intro ⟨y, j⟩ hyj
      refine Set.mem_iUnion.2 ⟨j, fun hforall ↦ hyj (Eventually.of_forall hforall), rfl⟩
    · refine measure_iUnion_null fun j ↦ ?_
      rw [Measure.prod_prod, ae_iff.1 (hB₁ j), zero_mul]
  · filter_upwards [hA₂] with y hy
    simpa only [lintegral_count] using hy
  · exact Eventually.of_forall hB₂

end MixedSchurTest

section LatticeAndPartition

/-- Uniform spatial grid `x_i = (η / 2) * i` in `Fin n → ℝ`. -/
noncomputable def gridX (n : ℕ) (η : ℝ) (i : Fin n → ℤ) : Fin n → ℝ :=
  fun k ↦ (η / 2) * (i k : ℝ)

/-- Uniform temporal grid `y_j = (η / 2) * j` in `ℝ`. -/
noncomputable def gridY (η : ℝ) (j : ℤ) : ℝ :=
  (η / 2) * (j : ℝ)

/-- Closed `ℓ^∞` grid box `(gridX n η idx.1, gridY η idx.2) + [-η/2, η/2]^{n+1}`. -/
noncomputable def gridQ (n : ℕ) (η : ℝ) (idx : (Fin n → ℤ) × ℤ) :
    Set ((Fin n → ℝ) × ℝ) :=
  Metric.closedBall (gridX n η idx.1, gridY η idx.2) (η / 2)

theorem gridX_def (n : ℕ) (η : ℝ) (i : Fin n → ℤ) :
    gridX n η i = fun k ↦ (η / 2) * (i k : ℝ) := by rfl

theorem gridY_def (η : ℝ) (j : ℤ) :
    gridY η j = (η / 2) * (j : ℝ) := by rfl

theorem gridQ_def (n : ℕ) (η : ℝ) (idx : (Fin n → ℤ) × ℤ) :
    gridQ n η idx = Metric.closedBall (gridX n η idx.1, gridY η idx.2) (η / 2) := by rfl

theorem gridQ_eq_prod (n : ℕ) (η : ℝ) (i : Fin n → ℤ) (j : ℤ) :
    gridQ n η (i, j) =
      Metric.closedBall (gridX n η i) (η / 2) ×ˢ Metric.closedBall (gridY η j) (η / 2) := by
  simpa [gridQ_def] using (closedBall_prod_same (gridX n η i) (gridY η j) (η / 2)).symm

theorem measurableSet_gridQ (n : ℕ) (η : ℝ) (idx : (Fin n → ℤ) × ℤ) :
    MeasurableSet (gridQ n η idx) := by
  rw [gridQ_def]
  exact Metric.isClosed_closedBall.measurableSet

private lemma volume_closedBall_pi {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Fin n → ℝ)) (Metric.closedBall x r) = ENNReal.ofReal ((2 * r) ^ n) := by
  have hvol : (volume : Measure (Fin n → ℝ)) = Measure.pi fun _ ↦ volume := rfl
  rw [closedBall_pi x hr, hvol, Measure.pi_pi]
  simp [Real.volume_closedBall, ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * r)]

theorem volume_gridQ {n : ℕ} {η : ℝ} (hη : 0 < η) (idx : (Fin n → ℤ) × ℤ) :
    ((volume : Measure (Fin n → ℝ)).prod volume) (gridQ n η idx) =
      ENNReal.ofReal (η ^ (n + 1)) := by
  rw [gridQ_eq_prod, Measure.prod_prod, volume_closedBall_pi _ (by positivity),
    Real.volume_closedBall, mul_div_cancel₀ _ two_ne_zero,
    ← ENNReal.ofReal_mul (pow_nonneg hη.le n), pow_succ]

private lemma int_mem_Icc_of_abs_sub_lt_two {u : ℝ} {m : ℤ} (hm : |u - m| < 2) :
    m ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2) := by
  rw [abs_lt] at hm
  have h1 : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
  have h2 : u < (⌊u⌋ : ℝ) + 1 := Int.lt_floor_add_one u
  have hlt1 : (⌊u⌋ - 2 : ℤ) < m := by
    exact_mod_cast (by push_cast; linarith : ((⌊u⌋ - 2 : ℤ) : ℝ) < m)
  have hlt2 : m < (⌊u⌋ + 3 : ℤ) := by
    exact_mod_cast (by push_cast; linarith : (m : ℝ) < (⌊u⌋ + 3 : ℤ))
  exact Finset.mem_Icc.2 ⟨by omega, by omega⟩

private lemma floor_abs_sub_lt_two (u : ℝ) :
    |u - (⌊u⌋ : ℝ)| < 2 ∧ |u - ((⌊u⌋ + 1 : ℤ) : ℝ)| < 2 := by
  have h1 : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
  have h2 : u < (⌊u⌋ : ℝ) + 1 := Int.lt_floor_add_one u
  constructor <;> rw [abs_lt] <;> push_cast <;> constructor <;> linarith

private lemma int_mem_Icc_of_abs_sub_le_one {u : ℝ} {m : ℤ} (hm : |u - m| ≤ 1) :
    m ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 1) := by
  rw [abs_le] at hm
  have h1 : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
  have h2 : u < (⌊u⌋ : ℝ) + 1 := Int.lt_floor_add_one u
  have hlt1 : (⌊u⌋ - 2 : ℤ) < m := by
    exact_mod_cast (by push_cast; linarith : ((⌊u⌋ - 2 : ℤ) : ℝ) < m)
  have hlt2 : m < (⌊u⌋ + 2 : ℤ) := by
    exact_mod_cast (by push_cast; linarith : (m : ℝ) < (⌊u⌋ + 2 : ℤ))
  exact Finset.mem_Icc.2 ⟨by omega, by omega⟩

private lemma abs_sub_le_one_iff_of_not_int {u : ℝ} (hu : u ∉ Set.range ((↑) : ℤ → ℝ))
    (m : ℤ) : |u - m| ≤ 1 ↔ m = ⌊u⌋ ∨ m = ⌊u⌋ + 1 := by
  have h1 : (⌊u⌋ : ℝ) < u := lt_of_le_of_ne (Int.floor_le u) fun h ↦ hu ⟨⌊u⌋, h⟩
  have h2 : u < (⌊u⌋ : ℝ) + 1 := Int.lt_floor_add_one u
  constructor
  · intro hm
    rw [abs_le] at hm
    have hlt1 : (⌊u⌋ - 1 : ℤ) < m := by
      exact_mod_cast (by push_cast; linarith : ((⌊u⌋ - 1 : ℤ) : ℝ) < m)
    have hlt2 : m < (⌊u⌋ + 2 : ℤ) := by
      exact_mod_cast (by push_cast; linarith : (m : ℝ) < (⌊u⌋ + 2 : ℤ))
    omega
  · rintro (rfl | rfl) <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith

private lemma indicator_tsum_le_card {ι α : Type*} {s : ι → Set α} (S : Finset ι) (a : α)
    (hs : ∀ i, a ∈ s i → i ∈ S) :
    ∑' i : ι, (s i).indicator (fun _ ↦ (1 : ℝ≥0∞)) a ≤ (S.card : ℝ≥0∞) := by
  classical
  rw [tsum_eq_sum (s := S) fun i hi ↦ Set.indicator_of_notMem (fun hmem ↦ hi (hs i hmem)) _]
  calc ∑ i ∈ S, (s i).indicator (fun _ ↦ (1 : ℝ≥0∞)) a
      ≤ ∑ _i ∈ S, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun i _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
    _ = (S.card : ℝ≥0∞) := by simp

private lemma card_Icc_four (a : ℤ) : (Finset.Icc (a - 1) (a + 2)).card = 4 := by
  rw [Int.card_Icc]; omega

private lemma card_Icc_three (a : ℤ) : (Finset.Icc (a - 1) (a + 1)).card = 3 := by
  rw [Int.card_Icc]; omega

private lemma abs_sub_grid_eq {η : ℝ} (hη : 0 < η) (u : ℝ) (m : ℤ) :
    |u - (η / 2) * (m : ℝ)| = (η / 2) * |u / (η / 2) - m| := by
  have hη2 : 0 < η / 2 := by positivity
  rw [show u - (η / 2) * (m : ℝ) = (η / 2) * (u / (η / 2) - m) by field_simp,
    abs_mul, abs_of_pos hη2]

private lemma abs_sub_grid_lt_iff {η : ℝ} (hη : 0 < η) (u : ℝ) (m : ℤ) :
    |u - (η / 2) * (m : ℝ)| < η ↔ |u / (η / 2) - m| < 2 := by
  have hη2 : 0 < η / 2 := by positivity
  rw [abs_sub_grid_eq hη, mul_comm, ← lt_div_iff₀ hη2, show η / (η / 2) = 2 by field_simp]

private lemma abs_sub_grid_le_iff {η : ℝ} (hη : 0 < η) (u : ℝ) (m : ℤ) :
    |u - (η / 2) * (m : ℝ)| ≤ η / 2 ↔ |u / (η / 2) - m| ≤ 1 := by
  have hη2 : 0 < η / 2 := by positivity
  rw [abs_sub_grid_eq hη, mul_le_iff_le_one_right hη2]

/-- The grid `(gridX n η, gridY η)` is relatively separated for every `η > 0`. -/
theorem isRelSeparated_grid {n : ℕ} {η : ℝ} (hη : 0 < η) :
    IsRelSeparated n (gridX n η) (gridY η) η := by
  refine ⟨hη, ?_, ?_⟩
  · have hA : ∀ z : Fin n → ℝ,
        ∑' i : Fin n → ℤ, (Metric.ball (gridX n η i) η).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ≤
          (4 : ℝ≥0∞) ^ n := fun z ↦ by
      set S : Finset (Fin n → ℤ) :=
        Fintype.piFinset fun k ↦ Finset.Icc (⌊z k / (η / 2)⌋ - 1) (⌊z k / (η / 2)⌋ + 2)
      have hcard : S.card = 4 ^ n := by
        simp only [S, Fintype.card_piFinset, card_Icc_four, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      refine (indicator_tsum_le_card S z fun i hi ↦ ?_).trans (by rw [hcard]; norm_num)
      rw [Metric.mem_ball, dist_pi_lt_iff hη] at hi
      refine Fintype.mem_piFinset.2 fun k ↦ int_mem_Icc_of_abs_sub_lt_two ?_
      simpa only [Real.dist_eq, gridX_def, abs_sub_grid_lt_iff hη] using hi k
    exact (iSup_le hA).trans_lt (ENNReal.pow_lt_top (by norm_num))
  · have hB : ∀ w : ℝ,
        ∑' j : ℤ, (Metric.ball (gridY η j) η).indicator (fun _ ↦ (1 : ℝ≥0∞)) w ≤ 4 := fun w ↦ by
      set S : Finset ℤ := Finset.Icc (⌊w / (η / 2)⌋ - 1) (⌊w / (η / 2)⌋ + 2)
      refine (indicator_tsum_le_card S w fun j hj ↦ ?_).trans (by rw [card_Icc_four]; norm_num)
      rw [Metric.mem_ball, Real.dist_eq, gridY_def, abs_sub_grid_lt_iff hη] at hj
      exact int_mem_Icc_of_abs_sub_lt_two hj
    exact (iSup_le hB).trans_lt (by norm_num)

/-- For `n > 0` and `η > 0`, `η` is a gap for `(gridX n η, gridY η)`. -/
theorem hasGap_grid {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η) :
    HasGap n (gridX n η) (gridY η) η := by
  refine ⟨?_, ?_⟩
  · refine lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) (le_iInf fun z ↦ ?_)
    set k₀ : Fin n := ⟨0, hn⟩
    set i₀ : Fin n → ℤ := fun k ↦ ⌊z k / (η / 2)⌋
    set i₁ : Fin n → ℤ := Function.update i₀ k₀ (i₀ k₀ + 1)
    have hne : i₀ ≠ i₁ := fun h ↦ by
      have := congrFun h k₀; simp only [i₀, i₁, Function.update_self] at this; omega
    have hmem : ∀ i ∈ ({i₀, i₁} : Finset (Fin n → ℤ)), z ∈ Metric.ball (gridX n η i) η := by
      intro i hi
      rw [Metric.mem_ball, dist_pi_lt_iff hη]
      intro k
      rw [Real.dist_eq, gridX_def, abs_sub_grid_lt_iff hη]
      rcases Finset.mem_insert.1 hi with rfl | h1
      · exact (floor_abs_sub_lt_two _).1
      · rw [Finset.mem_singleton.1 h1]
        by_cases hk0 : k = k₀
        · subst hk0; simpa [i₁, i₀] using (floor_abs_sub_lt_two (z k₀ / (η / 2))).2
        · simpa [i₁, i₀, hk0] using (floor_abs_sub_lt_two (z k / (η / 2))).1
    calc (2 : ℝ≥0∞) = ∑ _i ∈ ({i₀, i₁} : Finset (Fin n → ℤ)), (1 : ℝ≥0∞) := by
          rw [Finset.sum_const, Finset.card_pair hne]; norm_num
      _ = ∑ i ∈ ({i₀, i₁} : Finset (Fin n → ℤ)),
            (Metric.ball (gridX n η i) η).indicator (fun _ ↦ (1 : ℝ≥0∞)) z :=
          Finset.sum_congr rfl fun i hi ↦
            (Set.indicator_of_mem (hmem i hi) (fun _ ↦ (1 : ℝ≥0∞))).symm
      _ ≤ ∑' i : Fin n → ℤ, (Metric.ball (gridX n η i) η).indicator (fun _ ↦ (1 : ℝ≥0∞)) z :=
          CompleteLattice.summable.sum_le_tsum _ (fun _ _ ↦ zero_le)
  · refine lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) (le_iInf fun w ↦ ?_)
    set j₀ : ℤ := ⌊w / (η / 2)⌋
    set j₁ : ℤ := j₀ + 1
    have hmem : ∀ j ∈ ({j₀, j₁} : Finset ℤ), w ∈ Metric.ball (gridY η j) η := by
      intro j hj
      rw [Metric.mem_ball, Real.dist_eq, gridY_def, abs_sub_grid_lt_iff hη]
      rcases Finset.mem_insert.1 hj with rfl | h1
      · exact (floor_abs_sub_lt_two _).1
      · rw [Finset.mem_singleton.1 h1]; exact (floor_abs_sub_lt_two _).2
    calc (2 : ℝ≥0∞) = ∑ _j ∈ ({j₀, j₁} : Finset ℤ), (1 : ℝ≥0∞) := by
          rw [Finset.sum_const, Finset.card_pair (by omega : j₀ ≠ j₁)]; norm_num
      _ = ∑ j ∈ ({j₀, j₁} : Finset ℤ),
            (Metric.ball (gridY η j) η).indicator (fun _ ↦ (1 : ℝ≥0∞)) w :=
          Finset.sum_congr rfl fun j hj ↦
            (Set.indicator_of_mem (hmem j hj) (fun _ ↦ (1 : ℝ≥0∞))).symm
      _ ≤ ∑' j : ℤ, (Metric.ball (gridY η j) η).indicator (fun _ ↦ (1 : ℝ≥0∞)) w :=
          CompleteLattice.summable.sum_le_tsum _ (fun _ _ ↦ zero_le)

/-- The grid density satisfies `1 ≤ gridDensity n (gridX n η) (gridY η)` and
`gridDensity ≤ (⌊2 / η⌋₊ + 1) ^ (n + 1)` for `η > 0`. -/
theorem gridDensity_grid_bounds {n : ℕ} {η : ℝ} (hη : 0 < η) :
    1 ≤ gridDensity n (gridX n η) (gridY η) ∧
      gridDensity n (gridX n η) (gridY η) ≤ ((Nat.floor (2 / η) + 1 : ℕ) : ℝ) ^ (n + 1) := by
  have hη2 : 0 < η / 2 := by positivity
  set M : ℕ := Nat.floor (2 / η) + 1
  have h1d (a : ℝ) (m : ℤ) (hm : |(η / 2) * (m : ℝ) - a| ≤ 1 / 2) :
      m ∈ Finset.Icc ⌈(a - 1 / 2) / (η / 2)⌉
        (⌈(a - 1 / 2) / (η / 2)⌉ + (Nat.floor (2 / η) : ℤ)) := by
    rw [abs_le] at hm
    have hlow : (a - 1 / 2) / (η / 2) ≤ m := (div_le_iff₀' hη2).2 (by linarith)
    have hhigh : (m : ℝ) ≤ (a + 1 / 2) / (η / 2) := (le_div_iff₀' hη2).2 (by linarith)
    have hceil : ⌈(a - 1 / 2) / (η / 2)⌉ ≤ m := Int.ceil_le.2 hlow
    have hdiff : ((m - ⌈(a - 1 / 2) / (η / 2)⌉ : ℤ) : ℝ) ≤ 2 / η := by
      have hceil_ge : (a - 1 / 2) / (η / 2) ≤ ⌈(a - 1 / 2) / (η / 2)⌉ := Int.le_ceil _
      push_cast
      linarith [show (a + 1 / 2) / (η / 2) - (a - 1 / 2) / (η / 2) = 2 / η by field_simp; ring]
    have hnat : (m - ⌈(a - 1 / 2) / (η / 2)⌉).toNat ≤ Nat.floor (2 / η) := by
      refine Nat.le_floor ?_
      have hcast : ((m - ⌈(a - 1 / 2) / (η / 2)⌉).toNat : ℝ) =
          ((m - ⌈(a - 1 / 2) / (η / 2)⌉ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.2 hceil)
      rw [hcast]
      exact hdiff
    exact Finset.mem_Icc.2 ⟨hceil, by omega⟩
  set D : ℝ≥0∞ := ⨆ k : (Fin n → ℤ) × ℤ, ∑' p : (Fin n → ℤ) × ℤ,
    (Metric.closedBall (fun i ↦ (k.1 i : ℝ), (k.2 : ℝ)) (1 / 2 : ℝ)).indicator
      (fun _ ↦ (1 : ℝ≥0∞)) (gridX n η p.1, gridY η p.2)
  have hsup_le : D ≤ (M : ℝ≥0∞) ^ (n + 1) := by
    refine iSup_le fun k ↦ ?_
    let f : ℝ → ℤ := fun a ↦ ⌈(a - 1 / 2) / (η / 2)⌉
    set Sx : Finset (Fin n → ℤ) :=
      Fintype.piFinset fun r ↦ Finset.Icc (f (k.1 r : ℝ)) (f (k.1 r : ℝ) + Nat.floor (2 / η))
    set Sy : Finset ℤ := Finset.Icc (f (k.2 : ℝ)) (f (k.2 : ℝ) + Nat.floor (2 / η))
    have hcard_icc : ∀ a : ℤ, (Finset.Icc a (a + (Nat.floor (2 / η) : ℤ))).card = M := fun a ↦ by
      rw [Int.card_Icc]; omega
    have hcard : (Sx ×ˢ Sy).card = M ^ (n + 1) := by
      simp [Sx, Sy, Fintype.card_piFinset, hcard_icc, pow_succ]
    classical
    rw [tsum_eq_sum (s := Sx ×ˢ Sy) fun p hp ↦ Set.indicator_of_notMem (fun hmem ↦ hp ?_) _]
    · calc ∑ p ∈ Sx ×ˢ Sy, (Metric.closedBall (fun i ↦ (k.1 i : ℝ), (k.2 : ℝ)) (1 / 2)).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) (gridX n η p.1, gridY η p.2)
          ≤ ∑ _p ∈ Sx ×ˢ Sy, (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun _ _ ↦
              Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
        _ = (M : ℝ≥0∞) ^ (n + 1) := by simp [hcard]
    · rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_pi_le_iff (by positivity)] at hmem
      refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun r ↦ h1d _ _ ?_, h1d _ _ ?_⟩
      · simpa [Real.dist_eq, gridX_def] using hmem.1 r
      · simpa [Real.dist_eq, gridY_def] using hmem.2
  have h1_le : (1 : ℝ≥0∞) ≤ D := by
    refine le_iSup_of_le ((0 : Fin n → ℤ), (0 : ℤ)) ?_
    set c₀ : (Fin n → ℝ) × ℝ := (fun i ↦ (((0 : Fin n → ℤ) i : ℝ)), ((0 : ℤ) : ℝ))
    have h0 : (gridX n η 0, gridY η 0) ∈ Metric.closedBall c₀ (1 / 2) := by
      simp [c₀, gridX_def, gridY_def]
    calc (1 : ℝ≥0∞) = (Metric.closedBall c₀ (1 / 2)).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (gridX n η 0, gridY η 0) :=
          (Set.indicator_of_mem h0 (fun _ ↦ (1 : ℝ≥0∞))).symm
      _ ≤ ∑' p : (Fin n → ℤ) × ℤ, (Metric.closedBall c₀ (1 / 2)).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (gridX n η p.1, gridY η p.2) :=
          (CompleteLattice.summable (f := fun p : (Fin n → ℤ) × ℤ ↦
            (Metric.closedBall c₀ (1 / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞))
              (gridX n η p.1, gridY η p.2))).le_tsum ((0 : Fin n → ℤ), (0 : ℤ))
            (fun _ _ ↦ zero_le)
  have hne : D ≠ ∞ := (hsup_le.trans_lt (ENNReal.pow_lt_top (ENNReal.natCast_lt_top M))).ne
  change 1 ≤ D.toReal ∧ D.toReal ≤ _
  exact ⟨by simpa using ENNReal.toReal_mono hne h1_le,
    by simpa [ENNReal.toReal_pow] using
      ENNReal.toReal_mono (ENNReal.pow_lt_top (ENNReal.natCast_lt_top M)).ne hsup_le⟩

/-- Only finitely many grid points `(gridX n η idx.1, gridY η idx.2)` fall in `cube n N N`. -/
theorem finite_cube_grid {n : ℕ} {η : ℝ} (hη : 0 < η) (N : ℝ) :
    Set.Finite {idx : (Fin n → ℤ) × ℤ | (gridX n η idx.1, gridY η idx.2) ∈ cube n N N} := by
  set K : ℤ := ⌈max (|N| / η) 0⌉
  set B : Finset ((Fin n → ℤ) × ℤ) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-K) K) ×ˢ Finset.Icc (-K) K
  refine B.finite_toSet.subset fun ⟨i, j⟩ hmem ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_cube_iff, mem_boxSpace_iff, mem_boxTime_iff, Set.mem_Icc]
    at hmem
  have h1d (m : ℤ) (hm : -N / 2 ≤ (η / 2) * (m : ℝ) ∧ (η / 2) * (m : ℝ) ≤ N / 2) :
      m ∈ Finset.Icc (-K) K := by
    have habs : |(m : ℝ)| ≤ |N| / η := by
      have h1 : |(η / 2) * (m : ℝ)| ≤ |N| / 2 := abs_le.2
        ⟨by linarith [le_abs_self N, neg_le_abs N], by linarith [le_abs_self N]⟩
      rw [abs_mul, abs_of_pos (by positivity : 0 < η / 2)] at h1
      simpa [show (|N| / 2) / (η / 2) = |N| / η by field_simp] using
        (le_div_iff₀' (by positivity : 0 < η / 2)).2 h1
    have hK : (|m| : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast habs.trans ((le_max_left _ _).trans (Int.le_ceil _))
    rw [abs_le] at hK
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast hK.1, by exact_mod_cast hK.2⟩
  exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun r ↦
    h1d _ (by simpa [gridX_def] using hmem.1 r), h1d _ (by simpa [gridY_def] using hmem.2)⟩)

theorem gridQ_mem_finset {n : ℕ} {η : ℝ} (hη : 0 < η) (z : (Fin n → ℝ) × ℝ) :
    ∃ S : Finset ((Fin n → ℤ) × ℤ), ∀ idx, z ∈ gridQ n η idx → idx ∈ S := by
  set Sx : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun k ↦ Finset.Icc (⌊z.1 k / (η / 2)⌋ - 1) (⌊z.1 k / (η / 2)⌋ + 1)
  set Sy : Finset ℤ := Finset.Icc (⌊z.2 / (η / 2)⌋ - 1) (⌊z.2 / (η / 2)⌋ + 1)
  refine ⟨Sx ×ˢ Sy, fun ⟨i, j⟩ hmem ↦ ?_⟩
  rw [gridQ_eq_prod, Set.mem_prod, Metric.mem_closedBall, dist_pi_le_iff (by positivity),
    Metric.mem_closedBall] at hmem
  refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun k ↦ ?_, ?_⟩
  · simpa only [Real.dist_eq, gridX_def, abs_sub_grid_le_iff hη] using
      int_mem_Icc_of_abs_sub_le_one ((abs_sub_grid_le_iff hη _ _).1 (by
        simpa [Real.dist_eq, gridX_def] using hmem.1 k))
  · rw [Real.dist_eq, gridY_def, abs_sub_grid_le_iff hη] at hmem
    exact int_mem_Icc_of_abs_sub_le_one hmem.2

theorem tsum_gridQ_space_le {n : ℕ} {η : ℝ} (hη : 0 < η) (x : Fin n → ℝ) :
    ∑' i : Fin n → ℤ, (Metric.closedBall (gridX n η i) (η / 2)).indicator
      (fun _ ↦ (1 : ℝ≥0∞)) x ≤ (3 : ℝ≥0∞) ^ n := by
  set S : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun k ↦ Finset.Icc (⌊x k / (η / 2)⌋ - 1) (⌊x k / (η / 2)⌋ + 1)
  have hcard : S.card = 3 ^ n := by
    simp only [S, Fintype.card_piFinset, card_Icc_three, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  refine (indicator_tsum_le_card S x fun i hi ↦ ?_).trans (by rw [hcard]; norm_num)
  rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)] at hi
  exact Fintype.mem_piFinset.2 fun k ↦ int_mem_Icc_of_abs_sub_le_one
    ((abs_sub_grid_le_iff hη _ _).1 (by simpa [Real.dist_eq, gridX_def] using hi k))

theorem tsum_gridQ_time_le {η : ℝ} (hη : 0 < η) (y : ℝ) :
    ∑' j : ℤ, (Metric.closedBall (gridY η j) (η / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ≤ 3 := by
  set S : Finset ℤ := Finset.Icc (⌊y / (η / 2)⌋ - 1) (⌊y / (η / 2)⌋ + 1)
  refine (indicator_tsum_le_card S y fun j hj ↦ ?_).trans (by rw [card_Icc_three]; norm_num)
  rw [Metric.mem_closedBall, Real.dist_eq, gridY_def, abs_sub_grid_le_iff hη] at hj
  exact int_mem_Icc_of_abs_sub_le_one hj

theorem tsum_gridQ_le {n : ℕ} {η : ℝ} (hη : 0 < η) (z : (Fin n → ℝ) × ℝ) :
    ∑' idx : (Fin n → ℤ) × ℤ, (gridQ n η idx).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ≤
      (3 : ℝ≥0∞) ^ (n + 1) := by
  have hfact : ∀ i j, (gridQ n η (i, j)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z =
      (Metric.closedBall (gridX n η i) (η / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1 *
        (Metric.closedBall (gridY η j) (η / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z.2 := by
    intro i j; rw [gridQ_eq_prod]
    by_cases h1 : z.1 ∈ Metric.closedBall (gridX n η i) (η / 2) <;>
      by_cases h2 : z.2 ∈ Metric.closedBall (gridY η j) (η / 2) <;> simp [h1, h2]
  rw [tsum_prod' (f := fun p : (Fin n → ℤ) × ℤ ↦ (gridQ n η p).indicator (fun _ ↦ (1 : ℝ≥0∞)) z)]
  simp_rw [hfact, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  calc (∑' i, (Metric.closedBall (gridX n η i) (η / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1) *
        (∑' j, (Metric.closedBall (gridY η j) (η / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z.2)
      ≤ (3 : ℝ≥0∞) ^ n * 3 := mul_le_mul' (tsum_gridQ_space_le hη z.1) (tsum_gridQ_time_le hη z.2)
    _ = (3 : ℝ≥0∞) ^ (n + 1) := by rw [pow_succ]

/-- Exact almost-everywhere partition of unity `∑_γ 2^{-(n+1)} 1_{Q_γ} = 1` on `(Fin n → ℝ) × ℝ`.
-/
theorem tsum_gridQ_ae {n : ℕ} {η : ℝ} (hη : 0 < η) :
    ∀ᵐ z ∂((volume : Measure (Fin n → ℝ)).prod volume),
      ∑' idx : (Fin n → ℤ) × ℤ,
        (2 : ℝ) ^ (-(n + 1 : ℤ)) * (gridQ n η idx).indicator (fun _ ↦ (1 : ℝ)) z = 1 := by
  have hη2 : 0 < η / 2 := by positivity
  set S₁ : Set ℝ := Set.range (fun m : ℤ ↦ (η / 2) * (m : ℝ))
  have hS₁ : (volume : Measure ℝ) S₁ = 0 := (Set.countable_range _).measure_zero volume
  have hcoord : ∀ k : Fin n, (volume : Measure (Fin n → ℝ)) {x : Fin n → ℝ | x k ∈ S₁} = 0 := by
    intro k
    cases n with
    | zero => exact Fin.elim0 k
    | succ m =>
      set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
      have he : MeasurePreserving e volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
      have hpre : {x : Fin (m + 1) → ℝ | x k ∈ S₁} = e ⁻¹' (S₁ ×ˢ Set.univ) := by
        ext x; simp [e]
      have hS₁m : MeasurableSet (S₁ ×ˢ (Set.univ : Set (Fin m → ℝ))) :=
        (Set.countable_range _).measurableSet.prod MeasurableSet.univ
      rw [hpre, he.measure_preimage hS₁m.nullMeasurableSet, Measure.volume_eq_prod,
        Measure.prod_prod, hS₁, zero_mul]
  set N₀ : Set ((Fin n → ℝ) × ℝ) :=
    (⋃ k : Fin n, {x : Fin n → ℝ | x k ∈ S₁} ×ˢ Set.univ) ∪ (Set.univ ×ˢ S₁)
  have hN₀ : ((volume : Measure (Fin n → ℝ)).prod volume) N₀ = 0 := by
    refine measure_union_null (measure_iUnion_null fun k ↦ ?_) ?_
    · rw [Measure.prod_prod, hcoord k, zero_mul]
    · rw [Measure.prod_prod, hS₁, mul_zero]
  have haeN₀ : ∀ᵐ z ∂((volume : Measure (Fin n → ℝ)).prod volume), z ∉ N₀ := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hN₀
  filter_upwards [haeN₀] with ⟨x, y⟩ hxy
  simp only [N₀, Set.mem_union, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ,
    and_true, true_and, not_or, not_exists] at hxy
  have hnot_int (u : ℝ) (hu : u ∉ S₁) : u / (η / 2) ∉ Set.range ((↑) : ℤ → ℝ) := fun ⟨m, hm⟩ ↦
    hu ⟨m, by dsimp only; rw [mul_comm]; exact ((div_eq_iff hη2.ne').1 hm.symm).symm⟩
  have hx_not_int (k : Fin n) := hnot_int (x k) (hxy.1 k)
  have hy_not_int := hnot_int y hxy.2
  set Sx : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun k ↦ {⌊x k / (η / 2)⌋, ⌊x k / (η / 2)⌋ + 1}
  set Sy : Finset ℤ := {⌊y / (η / 2)⌋, ⌊y / (η / 2)⌋ + 1}
  set S : Finset ((Fin n → ℤ) × ℤ) := Sx ×ˢ Sy
  have hmem_iff (idx : (Fin n → ℤ) × ℤ) : (x, y) ∈ gridQ n η idx ↔ idx ∈ S := by
    rcases idx with ⟨i, j⟩
    rw [gridQ_eq_prod, Set.mem_prod, Metric.mem_closedBall, dist_pi_le_iff hη2.le,
      Metric.mem_closedBall, Real.dist_eq, gridY_def, Finset.mem_product]
    have hx_iff : (∀ k, dist (x k) (gridX n η i k) ≤ η / 2) ↔ i ∈ Sx := by
      rw [Fintype.mem_piFinset]
      refine forall_congr' fun k ↦ ?_
      rw [Real.dist_eq, gridX_def, abs_sub_grid_le_iff hη,
        abs_sub_le_one_iff_of_not_int (hx_not_int k), Finset.mem_insert, Finset.mem_singleton]
    have hy_iff : |y - (η / 2) * (j : ℝ)| ≤ η / 2 ↔ j ∈ Sy := by
      rw [abs_sub_grid_le_iff hη, abs_sub_le_one_iff_of_not_int hy_not_int,
        Finset.mem_insert, Finset.mem_singleton]
    exact and_congr hx_iff hy_iff
  have hcard : S.card = 2 ^ (n + 1) := by
    have hSx : Sx.card = 2 ^ n := by
      simp [Sx, Fintype.card_piFinset, fun k ↦ Finset.card_pair (by omega :
        ⌊x k / (η / 2)⌋ ≠ ⌊x k / (η / 2)⌋ + 1)]
    rw [Finset.card_product, hSx, Finset.card_pair (by omega : ⌊y / (η / 2)⌋ ≠ ⌊y / (η / 2)⌋ + 1),
      pow_succ]
  rw [tsum_eq_sum (s := S) fun idx hidx ↦ by
    rw [Set.indicator_of_notMem ((hmem_iff idx).not.2 hidx), mul_zero]]
  calc ∑ idx ∈ S, (2 : ℝ) ^ (-(n + 1 : ℤ)) * (gridQ n η idx).indicator (fun _ ↦ (1 : ℝ)) (x, y)
      = ∑ _idx ∈ S, (2 : ℝ) ^ (-(n + 1 : ℤ)) :=
        Finset.sum_congr rfl fun idx hidx ↦ by
          rw [Set.indicator_of_mem ((hmem_iff idx).2 hidx), mul_one]
    _ = (S.card : ℝ) * (2 : ℝ) ^ (-(n + 1 : ℤ)) := by simp
    _ = (2 : ℝ) ^ ((n + 1 : ℕ) : ℤ) * (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
        rw [hcard, Nat.cast_pow, Nat.cast_ofNat, zpow_natCast]
    _ = 1 := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), Nat.cast_add, Nat.cast_one, add_neg_cancel,
          zpow_zero]

end LatticeAndPartition

end Papers.arxiv_2102_08632
