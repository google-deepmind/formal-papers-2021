module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Hung Hubert Tsai, Martin Q. Ma, Muqiao
   Yang, Han Zhao, Louis-Philippe Morency, Ruslan Salakhutdinov, "Self-supervised Representation
   Learning with Relative Predictive Coding", arXiv:2103.11275 (v3),
   https://arxiv.org/abs/2103.11275. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11275.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Papers.arxiv_2103_11275.VarianceBounds
import Papers.arxiv_2103_11275.VariationalOptimum
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.OptimalTransport.Duality.Basic

/-!
# InfoNCE KL Bound, WPC Wasserstein-1 Bound, and Batch-Loss Lower Bounds

Variational Kullback-Leibler upper bounds on Contrastive and Wasserstein Predictive Coding,
Kantorovich-Rubinstein Wasserstein-1 upper bounds on Wasserstein Predictive Coding, and
normalization-free quadratic lower bounds for vision and speech RPC minibatch training losses in
*Self-supervised Representation Learning with Relative Predictive Coding* (`arXiv:2103.11275v3`).

## Main declarations

- `Papers.arxiv_2103_11275.cpcScore_le_toReal_klDiv`,
  `Papers.arxiv_2103_11275.jCPC_le_toReal_klDiv`,
  `Papers.arxiv_2103_11275.jWPC_le_toReal_klDiv`:
  InfoNCE / Contrastive Predictive Coding and Wasserstein Predictive Coding variational lower
  bounds on `klDiv P_XY (marginalProd P_XY)`.
- `Papers.arxiv_2103_11275.jWPC_nonneg`,
  `Papers.arxiv_2103_11275.cpcScore_le_toReal_wassersteinEDist`,
  `Papers.arxiv_2103_11275.ofReal_jWPC_le_wassersteinEDist`,
  `Papers.arxiv_2103_11275.jWPC_le_toReal_wassersteinEDist`:
  nonnegativity and Wasserstein-1 (`TauCeti.wassersteinEDist 1`) upper bounds on `jWPC P_XY k`.
- `Papers.arxiv_2103_11275.visionPairLoss_ge_neg_bound`,
  `Papers.arxiv_2103_11275.speechStepLoss_eq_neg_rpcEmpiricalScore`,
  `Papers.arxiv_2103_11275.speechStepLoss_ge_neg_bound`:
  normalization-free quadratic lower bounds for per-pair SimCLR vision and per-step speech RPC
  training losses.

## Source correspondence

- `sections/2_method.tex` (``, ``, ``),
  `sections/experiment/vision.tex` (``), and
  `sections/experiment/speech.tex` (``, ``) in
  `arXiv:2103.11275v3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_11275

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. InfoNCE / CPC KL Lower Bound -/

section CpcKlBound

private lemma exp_cpcIntegrand_eq {𝒳 𝒴 : Type*} {k : ℕ} (f : 𝒳 × 𝒴 → ℝ)
    (b : (𝒳 × 𝒴) × (Fin k → 𝒴)) :
    Real.exp (cpcIntegrand f b) =
      Real.exp (f b.1) /
        (((k + 1 : ℕ) : ℝ)⁻¹ *
          (Real.exp (f b.1) + ∑ j : Fin k, Real.exp (f (b.1.1, b.2 j)))) := by
  rw [cpcIntegrand_def]
  have he₁ : 0 < Real.exp (f b.1) := Real.exp_pos _
  have hsum : 0 ≤ ∑ j : Fin k, Real.exp (f (b.1.1, b.2 j)) :=
    Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  exact Real.exp_log (div_pos he₁ (mul_pos (inv_pos.mpr hk) (add_pos_of_pos_of_nonneg he₁ hsum)))

private lemma exp_cpcIntegrand_mem_Icc {𝒳 𝒴 : Type*} {k : ℕ} (f : 𝒳 × 𝒴 → ℝ)
    (b : (𝒳 × 𝒴) × (Fin k → 𝒴)) :
    0 ≤ Real.exp (cpcIntegrand f b) ∧ Real.exp (cpcIntegrand f b) ≤ (k : ℝ) + 1 := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  calc Real.exp (cpcIntegrand f b)
      ≤ Real.exp (Real.log ((k : ℝ) + 1)) := Real.exp_le_exp.mpr (cpcIntegrand_le_log f b)
    _ = (k : ℝ) + 1 := Real.exp_log (by positivity)

private lemma cpcIntegrand_zero_neg {𝒳 𝒴 : Type*} {f : 𝒳 × 𝒴 → ℝ}
    (b : (𝒳 × 𝒴) × (Fin 0 → 𝒴)) :
    cpcIntegrand f b = 0 := by
  rw [cpcIntegrand_def]
  simp

private lemma cpcIntegrand_const_zero {𝒳 𝒴 : Type*} {k : ℕ}
    (b : (𝒳 × 𝒴) × (Fin k → 𝒴)) :
    cpcIntegrand (0 : 𝒳 × 𝒴 → ℝ) b = 0 := by
  rw [cpcIntegrand_def]
  simp only [Pi.zero_apply, Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  rw [add_comm (1 : ℝ) (k : ℝ), inv_mul_cancel₀ (by positivity), div_one, Real.log_one]

private noncomputable def sigmaSwap {𝒴 : Type*} [MeasurableSpace 𝒴] {k : ℕ} (j : Fin k) :
    (𝒴 × (Fin k → 𝒴)) ≃ᵐ (𝒴 × (Fin k → 𝒴)) :=
  let ePi := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝒴) 0
  let eSw := (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1) ↦ 𝒴) (Equiv.swap 0 j.succ)).symm
  ePi.symm.trans (eSw.trans ePi)

private lemma measurePreserving_sigmaSwap {𝒴 : Type*} [MeasurableSpace 𝒴] (ν : Measure 𝒴)
    [IsProbabilityMeasure ν] {k : ℕ} (j : Fin k) :
    MeasurePreserving (sigmaSwap j)
      (ν.prod (Measure.pi fun _ : Fin k ↦ ν))
      (ν.prod (Measure.pi fun _ : Fin k ↦ ν)) := by
  have mpPi := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ν) 0
  have mpSw :=
    (measurePreserving_piCongrLeft (fun _ : Fin (k + 1) ↦ ν) (Equiv.swap 0 j.succ)).symm
  exact mpPi.comp (mpSw.comp mpPi.symm)

private lemma sigmaSwap_snd_apply {𝒴 : Type*} [MeasurableSpace 𝒴] {k : ℕ} (j : Fin k) (y₀ : 𝒴)
    (ys : Fin k → 𝒴) (i : Fin k) :
    (sigmaSwap j (y₀, ys)).2 i = (if i = j then y₀ else ys i) := by
  change Fin.insertNth (α := fun _ ↦ 𝒴) 0 y₀ ys (Equiv.swap 0 j.succ (Fin.succAbove 0 i)) = _
  rw [Fin.succAbove_zero]
  split_ifs with hij
  · subst hij
    simp [Equiv.swap_apply_right]
  · have hne0 : i.succ ≠ 0 := Fin.succ_ne_zero i
    have hnej : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_inj.mp h)
    rw [Equiv.swap_apply_of_ne_of_ne hne0 hnej]
    simp

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

private lemma integral_rnDeriv_snd_ae_eq_one (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    (hac : P_XY ≪ marginalProd P_XY) :
    ∀ᵐ x ∂P_XY.fst, ∫ y, densityRatio P_XY (x, y) ∂P_XY.snd = 1 := by
  have hr_int : Integrable (densityRatio P_XY) (P_XY.fst.prod P_XY.snd) := by
    rw [← marginalProd_def, densityRatio_def]
    exact Measure.integrable_toReal_rnDeriv
  have hg_int : Integrable (fun x ↦ ∫ y, densityRatio P_XY (x, y) ∂P_XY.snd) P_XY.fst :=
    hr_int.integral_prod_left
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hg_int (integrable_const (1 : ℝ))
    fun s hs _ ↦ ?_
  calc
    ∫ x in s, (∫ y, densityRatio P_XY (x, y) ∂P_XY.snd) ∂P_XY.fst
      = ∫ z in s ×ˢ Set.univ, densityRatio P_XY z ∂(P_XY.fst.prod P_XY.snd) := by
          simpa using (MeasureTheory.setIntegral_prod (f := densityRatio P_XY)
            (hr_int.integrableOn (s := s ×ˢ Set.univ))).symm
    _ = ∫ z in s ×ˢ Set.univ, (P_XY.rnDeriv (marginalProd P_XY) z).toReal ∂marginalProd P_XY := by
          rw [← marginalProd_def, densityRatio_def]
    _ = P_XY.real (s ×ˢ Set.univ) := Measure.setIntegral_toReal_rnDeriv hac (s ×ˢ Set.univ)
    _ = P_XY.fst.real s := by
          rw [Measure.real, Measure.real, Measure.fst_apply hs]
          congr 2
          ext ⟨x, y⟩
          simp
    _ = ∫ _ in s, (1 : ℝ) ∂P_XY.fst := by simp

private lemma aestronglyMeasurable_exp_cpcIntegrand_nullBatch
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY] (hac : P_XY ≪ marginalProd P_XY)
    {k : ℕ} (hk : 0 < k) {f : 𝒳 × 𝒴 → ℝ}
    (hf : Integrable (cpcIntegrand (k := k) f) (cpcBatchMeasure P_XY k)) :
    AEStronglyMeasurable (fun b ↦ Real.exp (cpcIntegrand (k := k) f b))
      ((marginalProd P_XY).prod (Measure.pi fun _ : Fin k ↦ P_XY.snd)) := by
  set Q₁ := cpcBatchMeasure P_XY k
  set πY := Measure.pi fun _ : Fin k ↦ P_XY.snd
  set Q₀ := (marginalProd P_XY).prod πY
  set G := cpcIntegrand (k := k) f
  obtain ⟨G_m, hGm_meas, hGm_ae⟩ := hf.aemeasurable
  obtain ⟨N₁, hN₁_sub, hN₁_meas, hN₁_null⟩ := exists_measurable_superset_of_null hGm_ae
  set ρ := P_XY.snd.prod πY
  set M₁ := P_XY.prod ρ
  set M₀ := (marginalProd P_XY).prod ρ
  let pBase : (𝒳 × 𝒴) × (𝒴 × (Fin k → 𝒴)) → (𝒳 × 𝒴) × (Fin k → 𝒴) :=
    fun w ↦ (w.1, w.2.2)
  let pUpd : Fin k → (𝒳 × 𝒴) × (𝒴 × (Fin k → 𝒴)) → (𝒳 × 𝒴) × (Fin k → 𝒴) :=
    fun j w ↦ (w.1, (sigmaSwap j w.2).2)
  have mpBase : MeasurePreserving pBase M₁ Q₁ := by
    change MeasurePreserving pBase (P_XY.prod (P_XY.snd.prod πY)) (cpcBatchMeasure P_XY k)
    rw [cpcBatchMeasure_def]
    exact (MeasurePreserving.id P_XY).prod (measurePreserving_snd (μ := P_XY.snd) (ν := πY))
  have mpUpd : ∀ j : Fin k, MeasurePreserving (pUpd j) M₁ Q₁ := fun j ↦ by
    have heq : pUpd j = pBase ∘ Prod.map id (sigmaSwap j) := rfl
    rw [heq]
    exact mpBase.comp ((MeasurePreserving.id P_XY).prod (measurePreserving_sigmaSwap P_XY.snd j))
  let Next : Set ((𝒳 × 𝒴) × (𝒴 × (Fin k → 𝒴))) :=
    pBase ⁻¹' N₁ ∪ ⋃ j : Fin k, pUpd j ⁻¹' N₁
  have hNext_meas : MeasurableSet Next :=
    (mpBase.measurable hN₁_meas).union
      (MeasurableSet.iUnion fun j ↦ (mpUpd j).measurable hN₁_meas)
  have hNext_null : M₁ Next = 0 := by
    refine le_antisymm ?_ zero_le
    calc M₁ Next
      _ ≤ M₁ (pBase ⁻¹' N₁) + M₁ (⋃ j : Fin k, pUpd j ⁻¹' N₁) := measure_union_le _ _
      _ ≤ M₁ (pBase ⁻¹' N₁) + ∑ j : Fin k, M₁ (pUpd j ⁻¹' N₁) :=
          add_le_add le_rfl (measure_iUnion_fintype_le _ _)
      _ = 0 := by
          rw [mpBase.measure_preimage hN₁_meas.nullMeasurableSet, hN₁_null, zero_add]
          exact Finset.sum_eq_zero fun j _ ↦ by
            rw [(mpUpd j).measure_preimage hN₁_meas.nullMeasurableSet, hN₁_null]
  let V_m : (𝒳 × 𝒴) × (Fin k → 𝒴) → ℝ := fun b ↦ ((k + 1 : ℕ) : ℝ) * Real.exp (-G_m b) - 1
  let D_m : Fin k → (𝒳 × 𝒴) × (𝒴 × (Fin k → 𝒴)) → ℝ :=
    fun j w ↦ V_m (pUpd j w) - V_m (pBase w)
  let Rneg_m : (𝒳 × 𝒴) × (𝒴 × (Fin k → 𝒴)) → ℝ :=
    fun w ↦ (k : ℝ)⁻¹ * (V_m (pBase w) + ∑ j : Fin k, D_m j w)
  let Rj_m : Fin k → (𝒳 × 𝒴) × (𝒴 × (Fin k → 𝒴)) → ℝ :=
    fun j w ↦ Rneg_m w - D_m j w
  let Eraw_m : (𝒳 × 𝒴) × (𝒴 × (Fin k → 𝒴)) → ℝ :=
    fun w ↦ Rneg_m w / (((k + 1 : ℕ) : ℝ)⁻¹ * (Rneg_m w + ∑ j : Fin k, Rj_m j w))
  let Eclamp_m : (𝒳 × 𝒴) × (𝒴 × (Fin k → 𝒴)) → ℝ :=
    fun w ↦ max 0 (min ((k : ℝ) + 1) (Eraw_m w))
  have hV_m : Measurable V_m := (measurable_const.mul hGm_meas.neg.exp).sub measurable_const
  have hD_m : ∀ j, Measurable (D_m j) := fun j ↦
    (hV_m.comp (mpUpd j).measurable).sub (hV_m.comp mpBase.measurable)
  have hRneg_m : Measurable Rneg_m :=
    measurable_const.mul ((hV_m.comp mpBase.measurable).add
      (Finset.measurable_sum Finset.univ fun j _ ↦ hD_m j))
  have hEraw_m : Measurable Eraw_m :=
    hRneg_m.div (measurable_const.mul (hRneg_m.add
      (Finset.measurable_sum Finset.univ fun j _ ↦ hRneg_m.sub (hD_m j))))
  have hEclamp_m : Measurable Eclamp_m :=
    measurable_const.max (measurable_const.min hEraw_m)
  have hEclamp_eq : ∀ w ∉ Next,
      Eclamp_m w = Real.exp (G ((w.1.1, w.2.1), w.2.2)) := by
    intro w hw
    have hwBase : G (pBase w) = G_m (pBase w) := by
      by_contra hne
      exact hw (Or.inl (hN₁_sub hne))
    have hwUpd : ∀ j : Fin k, G (pUpd j w) = G_m (pUpd j w) := fun j ↦ by
      by_contra hne
      exact hw (Or.inr (Set.mem_iUnion.mpr ⟨j, hN₁_sub hne⟩))
    set x := w.1.1
    set yPos := w.1.2
    set yNeg := w.2.1
    set ys := w.2.2
    let u : 𝒴 → ℝ := fun y ↦ Real.exp (f (x, y))
    have hu_pos : ∀ y, 0 < u y := fun y ↦ Real.exp_pos _
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hk1_ne : (((k + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hV_formula : ∀ b : (𝒳 × 𝒴) × (Fin k → 𝒴),
        ((k + 1 : ℕ) : ℝ) * Real.exp (-G b) - 1 =
          (∑ i : Fin k, Real.exp (f (b.1.1, b.2 i))) / Real.exp (f b.1) := fun b ↦ by
      rw [Real.exp_neg, exp_cpcIntegrand_eq]
      have he1 : Real.exp (f b.1) ≠ 0 := (Real.exp_pos _).ne'
      have hS : Real.exp (f b.1) + ∑ i : Fin k, Real.exp (f (b.1.1, b.2 i)) ≠ 0 :=
        (add_pos_of_pos_of_nonneg (Real.exp_pos _)
          (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)).ne'
      field_simp [he1, hS, hk1_ne]
      ring
    have hVb : V_m (pBase w) = (∑ i : Fin k, u (ys i)) / u yPos := by
      dsimp only [V_m]; rw [← hwBase]; exact hV_formula (pBase w)
    have hVu : ∀ j : Fin k, V_m (pUpd j w) =
        (∑ i : Fin k, u (if i = j then yNeg else ys i)) / u yPos := fun j ↦ by
      dsimp only [V_m]; rw [← hwUpd j, hV_formula (pUpd j w)]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [pUpd, u]; rw [sigmaSwap_snd_apply]
    have hDj : ∀ j : Fin k, D_m j w = (u yNeg - u (ys j)) / u yPos := fun j ↦ by
      dsimp only [D_m]; rw [hVu j, hVb, ← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · simp
    have hRneg : Rneg_m w = u yNeg / u yPos := by
      dsimp only [Rneg_m]; rw [hVb]
      have hsumD :
          ∑ j : Fin k, D_m j w = ((k : ℝ) * u yNeg - ∑ j : Fin k, u (ys j)) / u yPos := by
        simp_rw [hDj, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsumD]
      have huPos_ne : u yPos ≠ 0 := (hu_pos yPos).ne'
      field_simp [hk_ne, huPos_ne]
      ring
    have hRj : ∀ j : Fin k, Rj_m j w = u (ys j) / u yPos := fun j ↦ by
      dsimp only [Rj_m]; rw [hRneg, hDj j]; ring
    have hEraw : Eraw_m w = Real.exp (G ((x, yNeg), ys)) := by
      dsimp only [Eraw_m]
      rw [hRneg, Finset.sum_congr rfl fun j _ ↦ hRj j, exp_cpcIntegrand_eq]
      dsimp only [G, u]
      have huPos_ne : Real.exp (f (x, yPos)) ≠ 0 := (Real.exp_pos _).ne'
      have hS_ne : Real.exp (f (x, yNeg)) + ∑ j : Fin k, Real.exp (f (x, ys j)) ≠ 0 :=
        (add_pos_of_pos_of_nonneg (Real.exp_pos _)
          (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)).ne'
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      field_simp [huPos_ne, hS_ne, hk1_ne]
    have hbds := exp_cpcIntegrand_mem_Icc f ((x, yNeg), ys)
    dsimp only [Eclamp_m, G] at hbds ⊢
    rw [hEraw, min_eq_right hbds.2, max_eq_right hbds.1]
  let e1 : (((𝒳 × 𝒴) × (Fin k → 𝒴)) × 𝒴) ≃ᵐ (𝒳 × ((𝒴 × (Fin k → 𝒴)) × 𝒴)) :=
    (MeasurableEquiv.prodAssoc.prodCongr (MeasurableEquiv.refl 𝒴)).trans MeasurableEquiv.prodAssoc
  let e2 : (𝒳 × ((𝒴 × (Fin k → 𝒴)) × 𝒴)) ≃ᵐ (𝒳 × (𝒴 × (𝒴 × (Fin k → 𝒴)))) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl 𝒳) MeasurableEquiv.prodComm
  let e3 : (𝒳 × (𝒴 × (𝒴 × (Fin k → 𝒴)))) ≃ᵐ ((𝒳 × 𝒴) × (𝒴 × (Fin k → 𝒴))) :=
    MeasurableEquiv.prodAssoc.symm
  let reord : (((𝒳 × 𝒴) × (Fin k → 𝒴)) × 𝒴) ≃ᵐ ((𝒳 × 𝒴) × (𝒴 × (Fin k → 𝒴))) :=
    (e1.trans e2).trans e3
  have mpReord : MeasurePreserving reord (Q₀.prod P_XY.snd) M₀ := by
    have hQ₀ : Q₀ = (P_XY.fst.prod P_XY.snd).prod πY := by dsimp only [Q₀]; rw [marginalProd_def]
    have hM₀ : M₀ = (P_XY.fst.prod P_XY.snd).prod (P_XY.snd.prod πY) := by
      dsimp only [M₀, ρ]; rw [marginalProd_def]
    rw [hQ₀, hM₀]
    have mp1 : MeasurePreserving e1
        (((P_XY.fst.prod P_XY.snd).prod πY).prod P_XY.snd)
        (P_XY.fst.prod ((P_XY.snd.prod πY).prod P_XY.snd)) :=
      (measurePreserving_prodAssoc P_XY.fst (P_XY.snd.prod πY) P_XY.snd).comp
        ((measurePreserving_prodAssoc P_XY.fst P_XY.snd πY).prod (MeasurePreserving.id P_XY.snd))
    have mp2 : MeasurePreserving e2
        (P_XY.fst.prod ((P_XY.snd.prod πY).prod P_XY.snd))
        (P_XY.fst.prod (P_XY.snd.prod (P_XY.snd.prod πY))) :=
      (MeasurePreserving.id P_XY.fst).prod
        (Measure.measurePreserving_swap (μ := P_XY.snd.prod πY) (ν := P_XY.snd))
    have mp3 : MeasurePreserving e3
        (P_XY.fst.prod (P_XY.snd.prod (P_XY.snd.prod πY)))
        ((P_XY.fst.prod P_XY.snd).prod (P_XY.snd.prod πY)) :=
      (measurePreserving_prodAssoc P_XY.fst P_XY.snd (P_XY.snd.prod πY)).symm
    exact mp3.comp (mp2.comp mp1)
  let secMeas : 𝒳 × 𝒴 → ℝ≥0∞ := fun z ↦ ρ (Prod.mk z ⁻¹' Next)
  have hsec_meas : Measurable secMeas := measurable_measure_prodMk_left hNext_meas
  have hsec_zero_P : ∀ᵐ z ∂P_XY, secMeas z = 0 := by
    have hlint : ∫⁻ z, secMeas z ∂P_XY = 0 := by
      rw [← Measure.prod_apply hNext_meas]
      exact hNext_null
    exact ((lintegral_eq_zero_iff hsec_meas).mp hlint).mono fun _ hz ↦ hz
  let Sbad : Set (𝒳 × 𝒴) := {z | 0 < densityRatio P_XY z ∧ secMeas z ≠ 0}
  have hSbad_P : P_XY Sbad = 0 :=
    measure_mono_null (fun _ hz ↦ hz.2) (ae_iff.mp hsec_zero_P)
  have hae_not_Sbad : ∀ᵐ z ∂marginalProd P_XY, z ∉ Sbad := by
    have hlint : ∫⁻ z in Sbad, P_XY.rnDeriv (marginalProd P_XY) z ∂marginalProd P_XY = 0 := by
      rw [Measure.setLIntegral_rnDeriv hac Sbad, hSbad_P]
    have hae := ae_imp_of_ae_restrict
      ((lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)).mp hlint)
    filter_upwards [hae] with z hz hmem
    have hpos : 0 < densityRatio P_XY z := hmem.1
    rw [densityRatio_apply, hz hmem, Pi.zero_apply, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  let BadM₀ : Set ((𝒳 × 𝒴) × (𝒴 × (Fin k → 𝒴))) :=
    {w | 0 < densityRatio P_XY w.1} ∩ Next
  have hBadM₀_meas : MeasurableSet BadM₀ :=
    (measurableSet_lt measurable_const ((measurable_densityRatio P_XY).comp measurable_fst)).inter
      hNext_meas
  have hBadM₀_null : M₀ BadM₀ = 0 := by
    rw [Measure.prod_apply hBadM₀_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hBadM₀_meas)).mpr ?_
    filter_upwards [hae_not_Sbad] with z hz
    by_cases hr : 0 < densityRatio P_XY z
    · have hsec0 : secMeas z = 0 := not_not.mp fun hne ↦ hz ⟨hr, hne⟩
      have hpre : Prod.mk z ⁻¹' BadM₀ = Prod.mk z ⁻¹' Next := by
        ext u
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hr, h⟩⟩
      rw [hpre]; exact hsec0
    · have hpre : Prod.mk z ⁻¹' BadM₀ = ∅ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hr h.1
      simp [hpre]
  have hae_Q_prod : ∀ᵐ q ∂(Q₀.prod P_XY.snd), q ∉ reord ⁻¹' BadM₀ := by
    rw [ae_iff]
    have hset : {q | ¬ q ∉ reord ⁻¹' BadM₀} = reord ⁻¹' BadM₀ := by ext; simp
    rw [hset, mpReord.measure_preimage hBadM₀_meas.nullMeasurableSet, hBadM₀_null]
  have hae_prod : ∀ᵐ b ∂Q₀, ∀ᵐ yPos ∂P_XY.snd, (b, yPos) ∉ reord ⁻¹' BadM₀ :=
    Measure.ae_ae_of_ae_prod hae_Q_prod
  have mpFst : MeasurePreserving (fun b : (𝒳 × 𝒴) × (Fin k → 𝒴) ↦ b.1.1) Q₀ P_XY.fst := by
    have hQ₀ : Q₀ = (P_XY.fst.prod P_XY.snd).prod πY := by dsimp only [Q₀]; rw [marginalProd_def]
    rw [hQ₀]
    exact (measurePreserving_fst (μ := P_XY.fst) (ν := P_XY.snd)).comp
      (measurePreserving_fst (μ := P_XY.fst.prod P_XY.snd) (ν := πY))
  have hae_int1 : ∀ᵐ b ∂Q₀, ∫ yPos, densityRatio P_XY (b.1.1, yPos) ∂P_XY.snd = 1 :=
    mpFst.quasiMeasurePreserving.ae (integral_rnDeriv_snd_ae_eq_one P_XY hac)
  let Ehat : (𝒳 × 𝒴) × (Fin k → 𝒴) → ℝ :=
    fun b ↦ ∫ yPos, densityRatio P_XY (b.1.1, yPos) * Eclamp_m (reord (b, yPos)) ∂P_XY.snd
  have hEhat_meas : StronglyMeasurable Ehat :=
    (((measurable_densityRatio P_XY).comp
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).mul
        (hEclamp_m.comp reord.measurable)).stronglyMeasurable.integral_prod_right
  refine hEhat_meas.aestronglyMeasurable.congr ?_
  filter_upwards [hae_prod, hae_int1] with b hb_good hb_int1
  have hpt :
      (fun yPos ↦ densityRatio P_XY (b.1.1, yPos) * Eclamp_m (reord (b, yPos))) =ᵐ[P_XY.snd]
      fun yPos ↦ densityRatio P_XY (b.1.1, yPos) * Real.exp (G b) := by
    filter_upwards [hb_good] with yPos hyPos
    rcases (densityRatio_nonneg P_XY (b.1.1, yPos)).eq_or_lt with hr0 | hr_pos
    · rw [← hr0, zero_mul, zero_mul]
    · have hnotNext : reord (b, yPos) ∉ Next := fun hN ↦ hyPos ⟨hr_pos, hN⟩
      rw [hEclamp_eq (reord (b, yPos)) hnotNext]
      rfl
  dsimp only [Ehat]
  rw [integral_congr_ae hpt, integral_mul_const, hb_int1, one_mul]

private lemma integral_exp_cpcIntegrand_nullBatch_eq_one
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY] {k : ℕ} {f : 𝒳 × 𝒴 → ℝ}
    (hE_int : Integrable (fun b ↦ Real.exp (cpcIntegrand (k := k) f b))
      ((marginalProd P_XY).prod (Measure.pi fun _ : Fin k ↦ P_XY.snd))) :
    ∫ b, Real.exp (cpcIntegrand (k := k) f b)
        ∂((marginalProd P_XY).prod (Measure.pi fun _ : Fin k ↦ P_XY.snd)) = 1 := by
  set πY := Measure.pi fun _ : Fin k ↦ P_XY.snd
  set Q₀ := (marginalProd P_XY).prod πY
  set πY1 := Measure.pi fun _ : Fin (k + 1) ↦ P_XY.snd
  let ePi := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝒴) 0
  let eBatch : (𝒳 × (Fin (k + 1) → 𝒴)) ≃ᵐ ((𝒳 × 𝒴) × (Fin k → 𝒴)) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl 𝒳) ePi).trans
      MeasurableEquiv.prodAssoc.symm
  have mpBatch : MeasurePreserving eBatch (P_XY.fst.prod πY1) Q₀ := by
    have hQ₀ : Q₀ = (P_XY.fst.prod P_XY.snd).prod πY := by dsimp only [Q₀]; rw [marginalProd_def]
    rw [hQ₀]
    exact (measurePreserving_prodAssoc P_XY.fst P_XY.snd πY).symm.comp
      ((MeasurePreserving.id P_XY.fst).prod
        (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ P_XY.snd) 0))
  set E_pi : 𝒳 × (Fin (k + 1) → 𝒴) → ℝ := fun p ↦ Real.exp (cpcIntegrand (k := k) f (eBatch p))
  have hE_pi_int : Integrable E_pi (P_XY.fst.prod πY1) :=
    mpBatch.integrable_comp_of_integrable hE_int
  let sw : Fin (k + 1) → (𝒳 × (Fin (k + 1) → 𝒴)) ≃ᵐ (𝒳 × (Fin (k + 1) → 𝒴)) := fun i ↦
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl 𝒳)
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1) ↦ 𝒴) (Equiv.swap 0 i)).symm
  have mpSw : ∀ i : Fin (k + 1),
      MeasurePreserving (sw i) (P_XY.fst.prod πY1) (P_XY.fst.prod πY1) := fun i ↦
    (MeasurePreserving.id P_XY.fst).prod
      (measurePreserving_piCongrLeft (fun _ : Fin (k + 1) ↦ P_XY.snd) (Equiv.swap 0 i)).symm
  have hsw_int : ∀ i : Fin (k + 1), Integrable (fun p ↦ E_pi (sw i p)) (P_XY.fst.prod πY1) :=
    fun i ↦ (mpSw i).integrable_comp_of_integrable hE_pi_int
  have hsw_eq : ∀ i : Fin (k + 1),
      ∫ p, E_pi (sw i p) ∂(P_XY.fst.prod πY1) = ∫ p, E_pi p ∂(P_XY.fst.prod πY1) :=
    fun i ↦ (mpSw i).integral_comp' E_pi
  have hpt_sum : ∀ p : 𝒳 × (Fin (k + 1) → 𝒴),
      ∑ i : Fin (k + 1), E_pi (sw i p) = ((k + 1 : ℕ) : ℝ) := fun p ↦ by
    have hterm : ∀ i : Fin (k + 1), E_pi (sw i p) =
        Real.exp (f (p.1, p.2 i)) /
          (((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l : Fin (k + 1), Real.exp (f (p.1, p.2 l))) := fun i ↦ by
      dsimp only [E_pi, sw]
      rw [exp_cpcIntegrand_eq]
      let g : Fin (k + 1) → 𝒴 := fun l ↦ p.2 (Equiv.swap 0 i l)
      have heb_fst : (eBatch (sw i p)).1 = (p.1, g 0) := rfl
      have heb_snd : (eBatch (sw i p)).2 = fun j : Fin k ↦ g j.succ := rfl
      rw [heb_fst, heb_snd]
      have hsum_g : Real.exp (f (p.1, g 0)) + ∑ j : Fin k, Real.exp (f (p.1, g j.succ)) =
          ∑ l : Fin (k + 1), Real.exp (f (p.1, p.2 l)) := by
        rw [← Fin.sum_univ_succ (fun l : Fin (k + 1) ↦ Real.exp (f (p.1, g l)))]
        exact Equiv.sum_comp (Equiv.swap 0 i) (fun l : Fin (k + 1) ↦ Real.exp (f (p.1, p.2 l)))
      rw [hsum_g]
      simp [g]
    simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul]
    have hS_pos : 0 < ∑ l : Fin (k + 1), Real.exp (f (p.1, p.2 l)) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hk1_ne : (((k + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hS_pos.ne', hk1_ne]
  have hsum_int : ((k + 1 : ℕ) : ℝ) * ∫ p, E_pi p ∂(P_XY.fst.prod πY1) = ((k + 1 : ℕ) : ℝ) := by
    calc ((k + 1 : ℕ) : ℝ) * ∫ p, E_pi p ∂(P_XY.fst.prod πY1)
      _ = ∑ i : Fin (k + 1), ∫ p, E_pi (sw i p) ∂(P_XY.fst.prod πY1) := by
            simp_rw [hsw_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∫ p, (∑ i : Fin (k + 1), E_pi (sw i p)) ∂(P_XY.fst.prod πY1) :=
            (integral_finsetSum Finset.univ fun i _ ↦ hsw_int i).symm
      _ = ∫ _, ((k + 1 : ℕ) : ℝ) ∂(P_XY.fst.prod πY1) := by simp_rw [hpt_sum]
      _ = ((k + 1 : ℕ) : ℝ) := by simp
  have hk1_ne : (((k + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have h1 : ∫ p, E_pi p ∂(P_XY.fst.prod πY1) = 1 :=
    mul_left_cancel₀ hk1_ne (hsum_int.trans (mul_one _).symm)
  rw [← mpBatch.integral_comp' (fun b ↦ Real.exp (cpcIntegrand (k := k) f b))]
  exact h1

/-- **InfoNCE / CPC Variational KL Lower Bound (`cpcScore`).**
When `P_XY` is a probability measure with `klDiv P_XY (marginalProd P_XY) ≠ ∞`, every critic `f`
with integrable InfoNCE integrand satisfies
`cpcScore P_XY k f ≤ (klDiv P_XY (marginalProd P_XY)).toReal`. -/
theorem cpcScore_le_toReal_klDiv {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    (hkl : klDiv P_XY (marginalProd P_XY) ≠ ∞) (k : ℕ) {f : 𝒳 × 𝒴 → ℝ}
    (hf : Integrable (cpcIntegrand (k := k) f) (cpcBatchMeasure P_XY k)) :
    cpcScore P_XY k f ≤ (klDiv P_XY (marginalProd P_XY)).toReal := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [cpcScore_def]
    simp only [cpcIntegrand_zero_neg, integral_zero]
    exact ENNReal.toReal_nonneg
  · obtain ⟨hac, _⟩ := klDiv_ne_top_iff.mp hkl
    set πY := Measure.pi fun _ : Fin k ↦ P_XY.snd
    set Q₁ := cpcBatchMeasure P_XY k
    set Q₀ := (marginalProd P_XY).prod πY
    have hkl_eq : klDiv Q₁ Q₀ = klDiv P_XY (marginalProd P_XY) := by
      rw [show Q₁ = P_XY.prod πY from cpcBatchMeasure_def P_XY k,
        Measure.klDiv_prod_left πY, measure_univ, one_mul]
    have hklQ : klDiv Q₁ Q₀ ≠ ∞ := hkl_eq ▸ hkl
    obtain ⟨hacQ, hllrQ⟩ := klDiv_ne_top_iff.mp hklQ
    have hE_aesm := aestronglyMeasurable_exp_cpcIntegrand_nullBatch hac hk hf
    have hE_int : Integrable (fun b ↦ Real.exp (cpcIntegrand (k := k) f b)) Q₀ := by
      refine (integrable_const ((k : ℝ) + 1)).mono' hE_aesm (ae_of_all _ fun b ↦ ?_)
      have hb := exp_cpcIntegrand_mem_Icc f b
      rw [Real.norm_of_nonneg hb.1]
      exact hb.2
    have hprob_tilt : IsProbabilityMeasure (Q₀.tilted (cpcIntegrand (k := k) f)) :=
      isProbabilityMeasure_tilted hE_int
    have hac_tilt : Q₁ ≪ Q₀.tilted (cpcIntegrand (k := k) f) :=
      hacQ.trans (absolutelyContinuous_tilted hE_int)
    have hnonneg := integral_llr_add_sub_measure_univ_nonneg hac_tilt
      (integrable_llr_tilted_right hacQ hf hllrQ hE_int)
    simp only [probReal_univ, add_sub_cancel_right] at hnonneg
    rw [integral_llr_tilted_right hacQ hf hE_int hllrQ,
      integral_exp_cpcIntegrand_nullBatch_eq_one hE_int, Real.log_one, add_zero,
      ← toReal_klDiv_of_measure_eq hacQ (by simp), hkl_eq] at hnonneg
    rw [cpcScore_def]
    linarith

/-- **Contrastive Predictive Coding KL Lower Bound (`jCPC`).**
For any probability measure `P_XY` with `klDiv P_XY (marginalProd P_XY) ≠ ∞` and any `k : ℕ`,
`jCPC P_XY k ≤ (klDiv P_XY (marginalProd P_XY)).toReal`. -/
theorem jCPC_le_toReal_klDiv {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    (hkl : klDiv P_XY (marginalProd P_XY) ≠ ∞) (k : ℕ) :
    jCPC P_XY k ≤ (klDiv P_XY (marginalProd P_XY)).toReal := by
  rw [jCPC_def]
  have h0_int : Integrable (cpcIntegrand (k := k) (0 : 𝒳 × 𝒴 → ℝ)) (cpcBatchMeasure P_XY k) :=
    (integrable_zero _ _ _).congr (ae_of_all _ fun b ↦ (cpcIntegrand_const_zero b).symm)
  refine csSup_le ⟨cpcScore P_XY k 0, 0, h0_int, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact cpcScore_le_toReal_klDiv hkl k hf

/-- **Wasserstein Predictive Coding KL Lower Bound (`jWPC`).**
On pseudo-metric spaces `𝒳` and `𝒴`, when `klDiv P_XY (marginalProd P_XY) ≠ ∞`,
`jWPC P_XY k ≤ (klDiv P_XY (marginalProd P_XY)).toReal`. -/
theorem jWPC_le_toReal_klDiv {𝒳' 𝒴' : Type*} [PseudoMetricSpace 𝒳'] [PseudoMetricSpace 𝒴']
    [MeasurableSpace 𝒳'] [MeasurableSpace 𝒴'] {P_XY : Measure (𝒳' × 𝒴')}
    [IsProbabilityMeasure P_XY] (hkl : klDiv P_XY (marginalProd P_XY) ≠ ∞) (k : ℕ) :
    jWPC P_XY k ≤ (klDiv P_XY (marginalProd P_XY)).toReal :=
  (jWPC_le_jCPC P_XY k).trans (jCPC_le_toReal_klDiv hkl k)

end CpcKlBound

/-! ### 2. Wasserstein-1 Upper Bound for Wasserstein Predictive Coding (`jWPC`) -/

section WpcWassersteinBound

private lemma cpcIntegrand_le_avg_diff {𝒳 𝒴 : Type*} {k : ℕ} (f : 𝒳 × 𝒴 → ℝ)
    (b : (𝒳 × 𝒴) × (Fin k → 𝒴)) :
    cpcIntegrand f b ≤
      (((k + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin k, (f b.1 - f (b.1.1, b.2 j)) := by
  set d : Fin k → ℝ := fun j ↦ f (b.1.1, b.2 j) - f b.1
  set uBar : ℝ := (((k + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin k, d j
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have he_pos : 0 < Real.exp (f b.1) := Real.exp_pos _
  have hsum_pos : 0 < 1 + ∑ j : Fin k, Real.exp (d j) :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  set A : ℝ := (((k + 1 : ℕ) : ℝ))⁻¹ * (1 + ∑ j : Fin k, Real.exp (d j))
  have hA_pos : 0 < A := mul_pos (inv_pos.mpr hk1_pos) hsum_pos
  have hquot : Real.exp (f b.1) /
      ((((k + 1 : ℕ) : ℝ))⁻¹ *
        (Real.exp (f b.1) + ∑ j : Fin k, Real.exp (f (b.1.1, b.2 j)))) = A⁻¹ := by
    have hexp_j : ∀ j : Fin k, Real.exp (f (b.1.1, b.2 j)) = Real.exp (f b.1) * Real.exp (d j) :=
      fun j ↦ by rw [← Real.exp_add]; congr 1; dsimp [d]; ring
    simp_rw [hexp_j, ← Finset.mul_sum]
    have hfac : Real.exp (f b.1) + Real.exp (f b.1) * ∑ j : Fin k, Real.exp (d j) =
        Real.exp (f b.1) * (1 + ∑ j : Fin k, Real.exp (d j)) := by ring
    rw [hfac]
    dsimp only [A]
    field_simp [he_pos.ne', hk1_pos.ne', hsum_pos.ne']
  have h0_bound : Real.exp uBar * (1 - uBar) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-uBar)) (Real.exp_pos uBar).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    linarith
  have hj_bound : ∀ j : Fin k, Real.exp uBar * (1 + d j - uBar) ≤ Real.exp (d j) := fun j ↦ by
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d j - uBar)) (Real.exp_pos uBar).le
    rw [← Real.exp_add, add_sub_cancel] at h1
    linarith
  have hsum_bound : Real.exp uBar * ((k + 1 : ℕ) : ℝ) ≤ 1 + ∑ j : Fin k, Real.exp (d j) := by
    have hlin : (1 - uBar) + ∑ j : Fin k, (1 + d j - uBar) = ((k + 1 : ℕ) : ℝ) := by
      have hu : ((k + 1 : ℕ) : ℝ) * uBar = ∑ j : Fin k, d j := by
        dsimp only [uBar]
        field_simp [hk1_pos.ne']
      have hsplit : ∑ j : Fin k, (1 + d j - uBar) =
          (k : ℝ) * (1 - uBar) + ∑ j : Fin k, d j := by
        have hcongr : ∑ j : Fin k, (1 + d j - uBar) = ∑ j : Fin k, ((1 - uBar) + d j) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [hsplit]
      push_cast at hu ⊢
      linarith
    calc Real.exp uBar * ((k + 1 : ℕ) : ℝ)
        = Real.exp uBar * (1 - uBar) + ∑ j : Fin k, Real.exp uBar * (1 + d j - uBar) := by
          rw [← Finset.mul_sum, ← mul_add, hlin]
      _ ≤ 1 + ∑ j : Fin k, Real.exp (d j) :=
          add_le_add h0_bound (Finset.sum_le_sum fun j _ ↦ hj_bound j)
  have hexp_le_A : Real.exp uBar ≤ A := by
    dsimp only [A]
    exact (le_inv_mul_iff₀ hk1_pos).mpr (by linarith)
  have hu_le_log : uBar ≤ Real.log A := by
    rw [← Real.log_exp uBar]
    exact Real.log_le_log (Real.exp_pos uBar) hexp_le_A
  have hneg_uBar : -uBar = (((k + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin k, (f b.1 - f (b.1.1, b.2 j)) := by
    dsimp only [uBar, d]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [cpcIntegrand_def, hquot, Real.log_inv, ← hneg_uBar]
  linarith

private lemma hasFiniteMoment_one_marginalProd {𝒳' 𝒴' : Type*}
    [PseudoMetricSpace 𝒳'] [PseudoMetricSpace 𝒴']
    [MeasurableSpace 𝒳'] [MeasurableSpace 𝒴']
    [OpensMeasurableSpace 𝒳'] [OpensMeasurableSpace 𝒴']
    [SecondCountableTopology 𝒳'] [SecondCountableTopology 𝒴']
    {P_XY : Measure (𝒳' × 𝒴')} [IsProbabilityMeasure P_XY]
    (hfin : TauCeti.HasFiniteMoment 1 P_XY) :
    TauCeti.HasFiniteMoment 1 (marginalProd P_XY) := by
  obtain ⟨z₀, _⟩ := TauCeti.hasFiniteMoment_def.mp hfin
  have hlint_P : ∫⁻ z, edist z₀ z ∂P_XY ≠ ∞ := by
    have hiff := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
      one_ne_zero ENNReal.one_ne_top z₀ P_XY).mp hfin
    simpa using hiff
  have hfst_lt : ∫⁻ x, edist z₀.1 x ∂P_XY.fst < ∞ := by
    rw [Measure.fst, lintegral_map (measurable_edist_right (x := z₀.1)) measurable_fst]
    refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_) hlint_P.lt_top
    rw [Prod.edist_eq]
    exact le_max_left _ _
  have hsnd_lt : ∫⁻ y, edist z₀.2 y ∂P_XY.snd < ∞ := by
    rw [Measure.snd, lintegral_map (measurable_edist_right (x := z₀.2)) measurable_snd]
    refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_) hlint_P.lt_top
    rw [Prod.edist_eq]
    exact le_max_right _ _
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
    one_ne_zero ENNReal.one_ne_top z₀ (marginalProd P_XY)]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one]
  refine ne_of_lt ?_
  have hle : (∫⁻ z, edist z₀ z ∂marginalProd P_XY) ≤
      ∫⁻ z, (edist z₀.1 z.1 + edist z₀.2 z.2) ∂(P_XY.fst.prod P_XY.snd) := by
    rw [marginalProd_def]
    refine lintegral_mono fun z ↦ ?_
    rw [Prod.edist_eq]
    exact max_le le_self_add le_add_self
  have hm1 : Measurable (fun z : 𝒳' × 𝒴' ↦ edist z₀.1 z.1) :=
    (measurable_edist_right (x := z₀.1)).comp measurable_fst
  have hm2 : Measurable (fun z : 𝒳' × 𝒴' ↦ edist z₀.2 z.2) :=
    (measurable_edist_right (x := z₀.2)).comp measurable_snd
  refine lt_of_le_of_lt hle ?_
  rw [lintegral_add_left hm1, MeasureTheory.lintegral_prod _ hm1.aemeasurable,
    MeasureTheory.lintegral_prod _ hm2.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨hfst_lt, hsnd_lt⟩

/-- Nonnegativity of Wasserstein Predictive Coding (`0 ≤ jWPC P_XY k`) on any probability space,
witnessed by the zero `1`-Lipschitz critic. -/
theorem jWPC_nonneg {𝒳' 𝒴' : Type*} [PseudoMetricSpace 𝒳'] [PseudoMetricSpace 𝒴']
    [MeasurableSpace 𝒳'] [MeasurableSpace 𝒴'] (P_XY : Measure (𝒳' × 𝒴'))
    [IsProbabilityMeasure P_XY] (k : ℕ) :
    0 ≤ jWPC P_XY k := by
  rw [jWPC_def]
  have h0_lip : LipschitzWith 1 (0 : 𝒳' × 𝒴' → ℝ) := (LipschitzWith.const 0).weaken zero_le_one
  have h0_int : Integrable (cpcIntegrand (k := k) (0 : 𝒳' × 𝒴' → ℝ)) (cpcBatchMeasure P_XY k) :=
    (integrable_zero _ _ _).congr (ae_of_all _ fun b ↦ (cpcIntegrand_const_zero b).symm)
  have h0_score : cpcScore P_XY k (0 : 𝒳' × 𝒴' → ℝ) = 0 := by
    rw [cpcScore_def]
    simp [cpcIntegrand_const_zero]
  have hbdd : BddAbove (cpcScore P_XY k ''
      {f | LipschitzWith 1 f ∧
        Integrable (cpcIntegrand (k := k) f) (cpcBatchMeasure P_XY k)}) := by
    refine ⟨Real.log ((k : ℝ) + 1), ?_⟩
    rintro _ ⟨f, ⟨_, hf_int⟩, rfl⟩
    rw [cpcScore_def]
    calc ∫ b, cpcIntegrand f b ∂cpcBatchMeasure P_XY k
        ≤ ∫ _, Real.log ((k : ℝ) + 1) ∂cpcBatchMeasure P_XY k :=
          integral_mono hf_int (integrable_const _) (cpcIntegrand_le_log f)
      _ = Real.log ((k : ℝ) + 1) := by
          rw [cpcBatchMeasure_def, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [← h0_score]
  exact le_csSup hbdd ⟨0, ⟨h0_lip, h0_int⟩, rfl⟩

/-- **Kantorovich-Rubinstein Wasserstein-1 Bound on `1`-Lipschitz InfoNCE Score.**
For any probability measure `P_XY` with finite first moment and any `1`-Lipschitz critic `f` with
integrable InfoNCE integrand,
`cpcScore P_XY k f ≤ (wassersteinEDist 1 P_XY (marginalProd P_XY)).toReal`. -/
theorem cpcScore_le_toReal_wassersteinEDist {𝒳' 𝒴' : Type*}
    [PseudoMetricSpace 𝒳'] [PseudoMetricSpace 𝒴']
    [MeasurableSpace 𝒳'] [MeasurableSpace 𝒴']
    [OpensMeasurableSpace 𝒳'] [OpensMeasurableSpace 𝒴']
    [SecondCountableTopology 𝒳'] [SecondCountableTopology 𝒴']
    {P_XY : Measure (𝒳' × 𝒴')} [IsProbabilityMeasure P_XY]
    (hfin : TauCeti.HasFiniteMoment 1 P_XY) (k : ℕ) {f : 𝒳' × 𝒴' → ℝ}
    (hf_lip : LipschitzWith 1 f)
    (hf_int : Integrable (cpcIntegrand (k := k) f) (cpcBatchMeasure P_XY k)) :
    cpcScore P_XY k f ≤ (TauCeti.wassersteinEDist 1 P_XY (marginalProd P_XY)).toReal := by
  have hfin_marg : TauCeti.HasFiniteMoment 1 (marginalProd P_XY) :=
    hasFiniteMoment_one_marginalProd hfin
  have hd : Measurable fun z : (𝒳' × 𝒴') × (𝒳' × 𝒴') ↦ edist z.1 z.2 :=
    continuous_edist.measurable
  have hW_ne_top : TauCeti.wassersteinEDist 1 P_XY (marginalProd P_XY) ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment hd hfin).mp hfin_marg
  have hf_P : Integrable f P_XY := hfin.integrable_of_lipschitzWith hf_lip
  have hf_M : Integrable f (marginalProd P_XY) := hfin_marg.integrable_of_lipschitzWith hf_lip
  set Q₁ := cpcBatchMeasure P_XY k
  set πY := Measure.pi fun _ : Fin k ↦ P_XY.snd
  have mp_pos : MeasurePreserving Prod.fst Q₁ P_XY := by
    rw [show Q₁ = P_XY.prod πY from cpcBatchMeasure_def P_XY k]
    exact measurePreserving_fst (μ := P_XY) (ν := πY)
  have mp_neg : ∀ j : Fin k,
      MeasurePreserving (fun b : (𝒳' × 𝒴') × (Fin k → 𝒴') ↦ (b.1.1, b.2 j))
        Q₁ (marginalProd P_XY) := fun j ↦ by
    have hfst : MeasurePreserving Prod.fst P_XY P_XY.fst := ⟨measurable_fst, rfl⟩
    have heval : MeasurePreserving (Function.eval j) πY P_XY.snd :=
      measurePreserving_eval (fun _ : Fin k ↦ P_XY.snd) j
    have heq : (fun b : (𝒳' × 𝒴') × (Fin k → 𝒴') ↦ (b.1.1, b.2 j)) =
        Prod.map Prod.fst (Function.eval j) := rfl
    rw [heq, show Q₁ = P_XY.prod πY from cpcBatchMeasure_def P_XY k, marginalProd_def]
    exact hfst.prod heval
  have hpos_int : Integrable (fun b : (𝒳' × 𝒴') × (Fin k → 𝒴') ↦ f b.1) Q₁ :=
    mp_pos.integrable_comp_of_integrable hf_P
  have hneg_int : ∀ j : Fin k,
      Integrable (fun b : (𝒳' × 𝒴') × (Fin k → 𝒴') ↦ f (b.1.1, b.2 j)) Q₁ := fun j ↦
    (mp_neg j).integrable_comp_of_integrable hf_M
  have hdiff_int : ∀ j : Fin k,
      Integrable (fun b : (𝒳' × 𝒴') × (Fin k → 𝒴') ↦ f b.1 - f (b.1.1, b.2 j)) Q₁ :=
    fun j ↦ hpos_int.sub (hneg_int j)
  have hrhs_int : Integrable
      (fun b : (𝒳' × 𝒴') × (Fin k → 𝒴') ↦
        (((k + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin k, (f b.1 - f (b.1.1, b.2 j))) Q₁ :=
    (integrable_finsetSum Finset.univ fun j _ ↦ hdiff_int j).const_mul _
  have hscore_le : cpcScore P_XY k f ≤
      ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((∫ z, f z ∂P_XY) - ∫ z, f z ∂marginalProd P_XY) := by
    rw [cpcScore_def]
    calc ∫ b, cpcIntegrand f b ∂Q₁
        ≤ ∫ b, (((k + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin k, (f b.1 - f (b.1.1, b.2 j)) ∂Q₁ :=
          integral_mono hf_int hrhs_int (cpcIntegrand_le_avg_diff f)
      _ = (((k + 1 : ℕ) : ℝ))⁻¹ *
            ∑ j : Fin k, ((∫ b, f b.1 ∂Q₁) - ∫ b, f (b.1.1, b.2 j) ∂Q₁) := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hdiff_int j]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ integral_sub hpos_int (hneg_int j)
      _ = ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((∫ z, f z ∂P_XY) - ∫ z, f z ∂marginalProd P_XY) := by
          have hp : ∫ b, f b.1 ∂Q₁ = ∫ z, f z ∂P_XY := by
            have hmap := integral_map mp_pos.measurable.aemeasurable
              (mp_pos.map_eq.symm ▸ hf_P.aestronglyMeasurable)
            simpa only [mp_pos.map_eq] using hmap.symm
          have hn : ∀ j : Fin k, ∫ b, f (b.1.1, b.2 j) ∂Q₁ = ∫ z, f z ∂marginalProd P_XY :=
            fun j ↦ by
              have hmap := integral_map (mp_neg j).measurable.aemeasurable
                ((mp_neg j).map_eq.symm ▸ hf_M.aestronglyMeasurable)
              simpa only [(mp_neg j).map_eq] using hmap.symm
          simp_rw [hp, hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hdual : TauCeti.DualFeasible
      (fun z : (𝒳' × 𝒴') × (𝒳' × 𝒴') ↦ (edist z.1 z.2 : EReal)) f (-f) := by
    rw [TauCeti.dualFeasible_iff_ofReal_add_le]
    intro z₁ z₂
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlip := hf_lip.dist_le_mul z₁ z₂
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
    simp only [Pi.neg_apply]
    linarith [le_abs_self (f z₁ - f z₂)]
  have hkantorovich : (∫ z, f z ∂P_XY) - (∫ z, f z ∂marginalProd P_XY) ≤
      (TauCeti.wassersteinEDist 1 P_XY (marginalProd P_XY)).toReal := by
    have hle := hdual.ofReal_kantorovichDualValue_le_transportCost hf_P hf_M.neg
    rw [← TauCeti.wassersteinEDist_one_eq_transportCost hd P_XY (marginalProd P_XY),
      TauCeti.kantorovichDualValue_def] at hle
    simp only [Pi.neg_apply, integral_neg, ← sub_eq_add_neg] at hle
    exact (ENNReal.ofReal_le_iff_le_toReal hW_ne_top).mp hle
  have hfrac_nonneg : 0 ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
  have hfrac_le_one : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    push_cast
    linarith
  calc cpcScore P_XY k f
      ≤ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((∫ z, f z ∂P_XY) - ∫ z, f z ∂marginalProd P_XY) :=
        hscore_le
    _ ≤ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) *
          (TauCeti.wassersteinEDist 1 P_XY (marginalProd P_XY)).toReal :=
        mul_le_mul_of_nonneg_left hkantorovich hfrac_nonneg
    _ ≤ 1 * (TauCeti.wassersteinEDist 1 P_XY (marginalProd P_XY)).toReal :=
        mul_le_mul_of_nonneg_right hfrac_le_one ENNReal.toReal_nonneg
    _ = (TauCeti.wassersteinEDist 1 P_XY (marginalProd P_XY)).toReal := one_mul _

/-- **Wasserstein Predictive Coding Wasserstein-1 Bound (`jWPC`, `ℝ` form).**
On second-countable pseudo-metric spaces with open-measurable σ-algebras, if `P_XY` has finite
first moment, then `jWPC P_XY k ≤ (wassersteinEDist 1 P_XY (marginalProd P_XY)).toReal`. -/
theorem jWPC_le_toReal_wassersteinEDist {𝒳' 𝒴' : Type*}
    [PseudoMetricSpace 𝒳'] [PseudoMetricSpace 𝒴']
    [MeasurableSpace 𝒳'] [MeasurableSpace 𝒴']
    [OpensMeasurableSpace 𝒳'] [OpensMeasurableSpace 𝒴']
    [SecondCountableTopology 𝒳'] [SecondCountableTopology 𝒴']
    {P_XY : Measure (𝒳' × 𝒴')} [IsProbabilityMeasure P_XY]
    (hfin : TauCeti.HasFiniteMoment 1 P_XY) (k : ℕ) :
    jWPC P_XY k ≤ (TauCeti.wassersteinEDist 1 P_XY (marginalProd P_XY)).toReal := by
  rw [jWPC_def]
  have h0_lip : LipschitzWith 1 (0 : 𝒳' × 𝒴' → ℝ) := (LipschitzWith.const 0).weaken zero_le_one
  have h0_int : Integrable (cpcIntegrand (k := k) (0 : 𝒳' × 𝒴' → ℝ)) (cpcBatchMeasure P_XY k) :=
    (integrable_zero _ _ _).congr (ae_of_all _ fun b ↦ (cpcIntegrand_const_zero b).symm)
  refine csSup_le ⟨cpcScore P_XY k 0, 0, ⟨h0_lip, h0_int⟩, rfl⟩ ?_
  rintro _ ⟨f, ⟨hf_lip, hf_int⟩, rfl⟩
  exact cpcScore_le_toReal_wassersteinEDist hfin k hf_lip hf_int

/-- **Wasserstein Predictive Coding Wasserstein-1 Bound (`jWPC`, `ℝ≥0∞` form).**
On second-countable pseudo-metric spaces with open-measurable σ-algebras, if `P_XY` has finite
first moment, then
`ENNReal.ofReal (jWPC P_XY k) ≤ wassersteinEDist 1 P_XY (marginalProd P_XY)`. -/
theorem ofReal_jWPC_le_wassersteinEDist {𝒳' 𝒴' : Type*}
    [PseudoMetricSpace 𝒳'] [PseudoMetricSpace 𝒴']
    [MeasurableSpace 𝒳'] [MeasurableSpace 𝒴']
    [OpensMeasurableSpace 𝒳'] [OpensMeasurableSpace 𝒴']
    [SecondCountableTopology 𝒳'] [SecondCountableTopology 𝒴']
    {P_XY : Measure (𝒳' × 𝒴')} [IsProbabilityMeasure P_XY]
    (hfin : TauCeti.HasFiniteMoment 1 P_XY) (k : ℕ) :
    ENNReal.ofReal (jWPC P_XY k) ≤ TauCeti.wassersteinEDist 1 P_XY (marginalProd P_XY) := by
  have hd : Measurable fun z : (𝒳' × 𝒴') × (𝒳' × 𝒴') ↦ edist z.1 z.2 :=
    continuous_edist.measurable
  have hW_ne_top : TauCeti.wassersteinEDist 1 P_XY (marginalProd P_XY) ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment hd hfin).mp
      (hasFiniteMoment_one_marginalProd hfin)
  exact (ENNReal.ofReal_le_iff_le_toReal hW_ne_top).mpr (jWPC_le_toReal_wassersteinEDist hfin k)

end WpcWassersteinBound

/-! ### 3. Normalization-Free Minibatch Loss Lower Bounds -/

section BatchLossBounds

private lemma posQuad_pointwise_le {β : ℝ} (hβ : 0 < β) (u : ℝ) :
    u - (β / 2) * u ^ 2 ≤ 1 / (2 * β) := by
  have hsq : 0 ≤ (β * u - 1) ^ 2 / (2 * β) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : 1 / (2 * β) - (u - (β / 2) * u ^ 2) = (β * u - 1) ^ 2 / (2 * β) := by
    field_simp [hβ.ne']; ring
  linarith

private lemma negQuad_pointwise_le (α : ℝ) {γ : ℝ} (hγ : 0 < γ) (u : ℝ) :
    -α * u - (γ / 2) * u ^ 2 ≤ α ^ 2 / (2 * γ) := by
  have hsq : 0 ≤ (γ * u + α) ^ 2 / (2 * γ) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : α ^ 2 / (2 * γ) - (-α * u - (γ / 2) * u ^ 2) = (γ * u + α) ^ 2 / (2 * γ) := by
    field_simp [hγ.ne']; ring
  linarith

/-- **Normalization-free lower bound for SimCLR vision RPC pair loss (`visionPairLoss`).**
For `β > 0`, `γ > 0`, any `α : ℝ`, minibatch size `N ≥ 2`, and arbitrary unnormalized similarity
matrix `s : Fin (2 * N) → Fin (2 * N) → ℝ`, `visionPairLoss α β γ s i j` is bounded below by
`-(1 / (2 * β) + ((2 * N - 1) / (2 * (N - 1))) * (α ^ 2 / (2 * γ)))`. -/
theorem visionPairLoss_ge_neg_bound (α : ℝ) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) {N : ℕ}
    (hN : 2 ≤ N) (s : Fin (2 * N) → Fin (2 * N) → ℝ) (i j : Fin (2 * N)) :
    -(1 / (2 * β) + ((2 * (N : ℝ) - 1) / (2 * ((N : ℝ) - 1))) * (α ^ 2 / (2 * γ))) ≤
      visionPairLoss α β γ s i j := by
  rw [visionPairLoss_def, neg_le_neg_iff]
  have hN1_pos : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  have hpos := posQuad_pointwise_le hβ (s i j)
  have hrew :
      -((α / (2 * ((N : ℝ) - 1))) * (∑ k : Fin (2 * N), if k ≠ i then s i k else 0)) -
        (γ / (4 * ((N : ℝ) - 1))) * (∑ k : Fin (2 * N), if k ≠ i then s i k ^ 2 else 0) =
      (1 / (2 * ((N : ℝ) - 1))) *
        ∑ k ∈ Finset.univ.erase i, (-α * s i k - (γ / 2) * s i k ^ 2) := by
    have hsum1 : (∑ k : Fin (2 * N), if k ≠ i then s i k else 0) =
        ∑ k ∈ Finset.univ.erase i, s i k := by
      rw [← Finset.sum_filter]
      congr 1; ext k; simp [Finset.mem_erase, and_comm]
    have hsum2 : (∑ k : Fin (2 * N), if k ≠ i then s i k ^ 2 else 0) =
        ∑ k ∈ Finset.univ.erase i, s i k ^ 2 := by
      rw [← Finset.sum_filter]
      congr 1; ext k; simp [Finset.mem_erase, and_comm]
    rw [hsum1, hsum2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    field_simp [hN1_pos.ne']
    ring
  have hcard : ((Finset.univ.erase i).card : ℝ) = 2 * (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have h1 : 1 ≤ 2 * N := by omega
    rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hneg_sum : ∑ k ∈ Finset.univ.erase i, (-α * s i k - (γ / 2) * s i k ^ 2) ≤
      (2 * (N : ℝ) - 1) * (α ^ 2 / (2 * γ)) := by
    calc ∑ k ∈ Finset.univ.erase i, (-α * s i k - (γ / 2) * s i k ^ 2)
      _ ≤ ∑ _ ∈ Finset.univ.erase i, (α ^ 2 / (2 * γ)) :=
          Finset.sum_le_sum fun k _ ↦ negQuad_pointwise_le α hγ (s i k)
      _ = (2 * (N : ℝ) - 1) * (α ^ 2 / (2 * γ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hneg_scaled := mul_le_mul_of_nonneg_left hneg_sum
    (by positivity : 0 ≤ 1 / (2 * ((N : ℝ) - 1)))
  have hcomb :
      s i j - (α / (2 * ((N : ℝ) - 1))) * (∑ k : Fin (2 * N), if k ≠ i then s i k else 0) -
          (β / 2) * s i j ^ 2 -
          (γ / (4 * ((N : ℝ) - 1))) * (∑ k : Fin (2 * N), if k ≠ i then s i k ^ 2 else 0) =
        (s i j - (β / 2) * s i j ^ 2) +
          (-((α / (2 * ((N : ℝ) - 1))) * (∑ k : Fin (2 * N), if k ≠ i then s i k else 0)) -
            (γ / (4 * ((N : ℝ) - 1))) * (∑ k : Fin (2 * N), if k ≠ i then s i k ^ 2 else 0)) := by
    ring
  rw [hcomb, hrew]
  calc (s i j - (β / 2) * s i j ^ 2) +
        (1 / (2 * ((N : ℝ) - 1))) * ∑ k ∈ Finset.univ.erase i, (-α * s i k - (γ / 2) * s i k ^ 2)
      ≤ 1 / (2 * β) + (1 / (2 * ((N : ℝ) - 1))) * ((2 * (N : ℝ) - 1) * (α ^ 2 / (2 * γ))) :=
        add_le_add hpos hneg_scaled
      _ = 1 / (2 * β) + ((2 * (N : ℝ) - 1) / (2 * ((N : ℝ) - 1))) * (α ^ 2 / (2 * γ)) := by ring

/-- Exact equivalence between `speechStepLoss` and the negated empirical RPC score on `1` positive
pair `(hPos, c)` and `m` negative pairs `(negBatch i, c)`. -/
theorem speechStepLoss_eq_neg_rpcEmpiricalScore {H C : Type*} (α β γ : ℝ) {m : ℕ}
    (f_k : H → C → ℝ) (hPos : H) (c : C) (negBatch : Fin m → H) :
    speechStepLoss α β γ f_k hPos c negBatch =
      -rpcEmpiricalScore α β γ (fun _ : Fin 1 ↦ (hPos, c)) (fun i : Fin m ↦ (negBatch i, c))
        (Function.uncurry f_k) := by
  rw [speechStepLoss_def, rpcEmpiricalScore_def]
  simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, Function.uncurry_apply_pair,
    ← Finset.mul_sum]
  ring

/-- **Normalization-free lower bound for per-step speech RPC loss (`speechStepLoss`).**
For `β > 0`, `γ > 0`, any `α : ℝ`, and `m > 0` negative samples,
`-(1 / (2 * β) + α ^ 2 / (2 * γ)) ≤ speechStepLoss α β γ f_k hPos c negBatch`. -/
theorem speechStepLoss_ge_neg_bound {H C : Type*} (α : ℝ) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {m : ℕ} (hm : 0 < m) (f_k : H → C → ℝ) (hPos : H) (c : C) (negBatch : Fin m → H) :
    -(1 / (2 * β) + α ^ 2 / (2 * γ)) ≤ speechStepLoss α β γ f_k hPos c negBatch := by
  rw [speechStepLoss_eq_neg_rpcEmpiricalScore, neg_le_neg_iff, rpcEmpiricalScore_eq_quadTerms]
  simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, Function.uncurry_apply_pair,
    posQuadTerm_def, negQuadTerm_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpos := posQuad_pointwise_le hβ (f_k hPos c)
  have hneg : -((m : ℝ)⁻¹ *
      ∑ j : Fin m, (α * f_k (negBatch j) c + (γ / 2) * f_k (negBatch j) c ^ 2))
      ≤ α ^ 2 / (2 * γ) := by
    have hrew : -((m : ℝ)⁻¹ *
        ∑ j : Fin m, (α * f_k (negBatch j) c + (γ / 2) * f_k (negBatch j) c ^ 2)) =
        (m : ℝ)⁻¹ *
          ∑ j : Fin m, (-α * f_k (negBatch j) c - (γ / 2) * f_k (negBatch j) c ^ 2) := by
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      exact congrArg ((m : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [hrew]
    calc (m : ℝ)⁻¹ * ∑ j : Fin m, (-α * f_k (negBatch j) c - (γ / 2) * f_k (negBatch j) c ^ 2)
      _ ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m, (α ^ 2 / (2 * γ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ negQuad_pointwise_le α hγ (f_k (negBatch j) c))
            (by positivity)
      _ = α ^ 2 / (2 * γ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']
  linarith

end BatchLossBounds

end Papers.arxiv_2103_11275
