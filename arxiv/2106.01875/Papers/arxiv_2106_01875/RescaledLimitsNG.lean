module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Michielan, Clara Stegehuis,
   "Cliques in geometric inhomogeneous random graph", arXiv:2106.01875,
   https://arxiv.org/abs/2106.01875, DOI: https://doi.org/10.1093/comnet/cnac002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01875.IntegralsNG

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Cliques in GIRGs: Non-Geometric Rescaled First-Moment Limits (`arxiv-2106.01875`)

This module formalizes the Pareto-normalized asymptotic prefactor and the rescaled first-moment
limits for $W^{\mathrm{NG}}(\varepsilon)$, $\overline{W}^{\mathrm{NG}}(\varepsilon)$, and total
$k$-cliques $N(\mathcal{K}_k)$ in the non-geometric regime $k > 2 / (3 - \tau)$ (Section 4.1)
under standard Lean axioms for `arXiv:2106.01875v3` (*Cliques in geometric inhomogeneous random
graphs*, R. Michielan, C. Stegehuis).

## Main declarations

* **Pareto-normalized non-geometric prefactor**: `girgNGPrefactor`, `girgNGPrefactor_def`,
  `girgNGPrefactor_pos`.
* **Rescaled first-moment limits in the non-geometric regime**:
  `integral_girgWNGCliqueCount_div_tendsto`, `integral_girgWNGComplCliqueCount_div_tendsto`,
  `integral_girgCliqueCount_ng_div_tendsto`.

## Source correspondence

`main.tex` (`arXiv:2106.01875v3`):
- ``(i), Section 4.1 (``–``):
  `girgNGPrefactor`, `integral_girgWNGCliqueCount_div_tendsto`,
  `integral_girgWNGComplCliqueCount_div_tendsto`, `integral_girgCliqueCount_ng_div_tendsto`.

## Formalization Notes

In `arXiv:2106.01875v3`, Eq. `\eqref{eq:intmeanWNG}` (line 709) writes the weight density as
$w_1^{-\tau} \cdots w_k^{-\tau}$ without the Pareto normalization factor
$((\tau - 1) w_0^{\tau - 1})^k$, carrying this omission into ``(i)
(line 246). The true asymptotic limit is `girgNGPrefactor w₀ τ k * girgJNG d τ γ k`, which
includes the factor $((\tau - 1) w_0^{\tau - 1})^k$ (see also `ErrataTotal.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_01875

open ProbabilityTheory MeasureTheory Measure Filter Set SimpleGraph
open scoped ENNReal NNReal Topology Sym2

/-! ### 1. Pareto-Normalized Non-Geometric Prefactor -/

/-- Pareto-normalized asymptotic prefactor
$\frac{((\tau - 1) w_0^{\tau - 1})^k}{\mu^{(\tau - 1) k / 2} k!}$ for non-geometric $k$-cliques. -/
def girgNGPrefactor (w₀ τ : ℝ) (k : ℕ) : ℝ :=
  (((τ - 1) * w₀ ^ (τ - 1)) ^ k) /
    ((girgMean w₀ τ) ^ ((τ - 1) * (k : ℝ) / 2) * (k.factorial : ℝ))

/-- Definitional unfolding of `girgNGPrefactor`. -/
theorem girgNGPrefactor_def (w₀ τ : ℝ) (k : ℕ) :
    girgNGPrefactor w₀ τ k =
      (((τ - 1) * w₀ ^ (τ - 1)) ^ k) /
        ((girgMean w₀ τ) ^ ((τ - 1) * (k : ℝ) / 2) * (k.factorial : ℝ)) := by rfl

/-- When $w_0 > 0$ and $\tau > 2$, `girgNGPrefactor w₀ τ k` is strictly positive. -/
theorem girgNGPrefactor_pos {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ : 2 < τ) (k : ℕ) :
    0 < girgNGPrefactor w₀ τ k := by
  rw [girgNGPrefactor_def]
  have hmean : 0 < girgMean w₀ τ := girgMean_pos hw₀ hτ
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hnum : 0 < ((τ - 1) * w₀ ^ (τ - 1)) ^ k :=
    pow_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hw₀ _)) k
  exact div_pos hnum (mul_pos (Real.rpow_pos_of_pos hmean _) hfac)

/-! ### 2. Weight Rescaling and Dominated Convergence Helpers -/

private lemma girgConnProb_smul_sq (d : ℕ) (γ : ℝ) {s : ℝ} (hs : 0 < s) (y₁ y₂ r : ℝ) :
    girgConnProb d γ (s ^ 2) (s * y₁) (s * y₂) r = girgConnProb d γ 1 y₁ y₂ r := by
  rw [girgConnProb_def, girgConnProb_def]
  by_cases hr : r = 0
  · simp [hr]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hr h).elim), ite_eq_right_iff.mpr (fun h ↦ (hr h).elim)]
    have hmax1 : max (s * y₁) 0 = s * max y₁ 0 := by
      rcases le_total y₁ 0 with h | h
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hs.le h), max_eq_right h, mul_zero]
      · rw [max_eq_left (mul_nonneg hs.le h), max_eq_left h]
    have hmax2 : max (s * y₂) 0 = s * max y₂ 0 := by
      rcases le_total y₂ 0 with h | h
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hs.le h), max_eq_right h, mul_zero]
      · rw [max_eq_left (mul_nonneg hs.le h), max_eq_left h]
    rw [hmax1, hmax2, max_eq_left (sq_nonneg s), max_eq_left zero_le_one, one_mul,
      show s * max y₁ 0 * (s * max y₂ 0) = s ^ 2 * (max y₁ 0 * max y₂ 0) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hs.ne')]

private lemma prod_paretoPDFReal_smul {w₀ τ s : ℝ} (hw₀ : 0 < w₀) (hs : 0 < s) (k : ℕ)
    (y : Fin k → ℝ) :
    (∏ i : Fin k, paretoPDFReal w₀ (τ - 1) (s * y i)) =
      {y' : Fin k → ℝ | ∀ i : Fin k, w₀ / s ≤ y' i}.indicator
        (fun y' ↦ ((τ - 1) * w₀ ^ (τ - 1)) ^ k * (s ^ (-τ)) ^ k *
          ∏ i : Fin k, (y' i) ^ (-τ)) y := by
  by_cases hy : ∀ i : Fin k, w₀ / s ≤ y i
  · rw [Set.indicator_of_mem hy]
    have hterm : ∀ i : Fin k, paretoPDFReal w₀ (τ - 1) (s * y i) =
        ((τ - 1) * w₀ ^ (τ - 1)) * s ^ (-τ) * (y i) ^ (-τ) := fun i ↦ by
      have hw : w₀ ≤ s * y i := by
        have h := (div_le_iff₀ hs).mp (hy i)
        linarith [show y i * s = s * y i by ring]
      have hyi : 0 < y i := (div_pos hw₀ hs).trans_le (hy i)
      rw [paretoPDFReal, ite_eq_left_iff.mpr (fun h ↦ (h hw).elim),
        show -(τ - 1 + 1) = -τ by ring, Real.mul_rpow hs.le hyi.le]
      ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, mul_pow]
  · rw [Set.indicator_of_notMem hy]
    push Not at hy
    obtain ⟨i₀, hi₀⟩ := hy
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have hnot : ¬ w₀ ≤ s * y i₀ :=
      fun hw ↦ hi₀.not_ge ((div_le_iff₀ hs).mpr (by linarith [mul_comm s (y i₀)]))
    rw [paretoPDFReal, ite_eq_right_iff.mpr (fun hw ↦ (hnot hw).elim)]

private lemma ng_prefactor_scale_eq {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ) {k n : ℕ}
    (hn : 1 ≤ n) :
    ((n.choose k : ℝ) * ((Real.sqrt (girgMean w₀ τ * (n : ℝ))) ^ k *
        (((τ - 1) * w₀ ^ (τ - 1)) ^ k *
          ((Real.sqrt (girgMean w₀ τ * (n : ℝ))) ^ (-τ)) ^ k))) /
      (n : ℝ) ^ ((3 - τ) * (k : ℝ) / 2) =
    ((n.choose k : ℝ) / ((n : ℝ) ^ k / (k.factorial : ℝ))) * girgNGPrefactor w₀ τ k := by
  have hμ : 0 < girgMean w₀ τ := girgMean_pos hw₀ hτ₂
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hμn : 0 < girgMean w₀ τ * (n : ℝ) := mul_pos hμ hn_pos
  set s := Real.sqrt (girgMean w₀ τ * (n : ℝ))
  have hs : 0 < s := Real.sqrt_pos.mpr hμn
  have hs_pow : s ^ k * (s ^ (-τ)) ^ k =
      (girgMean w₀ τ ^ ((τ - 1) * (k : ℝ) / 2))⁻¹ *
        ((n : ℝ) ^ ((1 - τ) * (k : ℝ) / 2)) := by
    rw [← Real.rpow_natCast s k, ← Real.rpow_natCast (s ^ (-τ)) k, ← Real.rpow_mul hs.le,
      ← Real.rpow_add hs, show (k : ℝ) + -τ * (k : ℝ) = (1 - τ) * (k : ℝ) by ring,
      show s = (girgMean w₀ τ * (n : ℝ)) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
      ← Real.rpow_mul hμn.le, Real.mul_rpow hμ.le hn_pos.le,
      show (1 / 2 : ℝ) * ((1 - τ) * (k : ℝ)) = -((τ - 1) * (k : ℝ) / 2) by ring,
      Real.rpow_neg hμ.le,
      show -((τ - 1) * (k : ℝ) / 2) = (1 - τ) * (k : ℝ) / 2 by ring]
  have hn_pow : (n : ℝ) ^ ((1 - τ) * (k : ℝ) / 2) / (n : ℝ) ^ ((3 - τ) * (k : ℝ) / 2) =
      ((n : ℝ) ^ k)⁻¹ := by
    rw [← Real.rpow_sub hn_pos,
      show (1 - τ) * (k : ℝ) / 2 - (3 - τ) * (k : ℝ) / 2 = -(k : ℝ) by ring,
      Real.rpow_neg hn_pos.le, Real.rpow_natCast]
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k hn_pos.ne'
  have hμpow_ne : girgMean w₀ τ ^ ((τ - 1) * (k : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hμ _).ne'
  rw [girgNGPrefactor_def]
  calc ((n.choose k : ℝ) * (s ^ k * (((τ - 1) * w₀ ^ (τ - 1)) ^ k * (s ^ (-τ)) ^ k))) /
        (n : ℝ) ^ ((3 - τ) * (k : ℝ) / 2)
      = ((n.choose k : ℝ) * (((τ - 1) * w₀ ^ (τ - 1)) ^ k * (s ^ k * (s ^ (-τ)) ^ k))) /
          (n : ℝ) ^ ((3 - τ) * (k : ℝ) / 2) := by ring
    _ = (n.choose k : ℝ) * ((τ - 1) * w₀ ^ (τ - 1)) ^ k *
          (girgMean w₀ τ ^ ((τ - 1) * (k : ℝ) / 2))⁻¹ *
          ((n : ℝ) ^ ((1 - τ) * (k : ℝ) / 2) / (n : ℝ) ^ ((3 - τ) * (k : ℝ) / 2)) := by
          rw [hs_pow]; ring
    _ = (n.choose k : ℝ) * ((τ - 1) * w₀ ^ (τ - 1)) ^ k *
          (girgMean w₀ τ ^ ((τ - 1) * (k : ℝ) / 2))⁻¹ * ((n : ℝ) ^ k)⁻¹ := by rw [hn_pow]
    _ = ((n.choose k : ℝ) / ((n : ℝ) ^ k / (k.factorial : ℝ))) *
          ((((τ - 1) * w₀ ^ (τ - 1)) ^ k) /
            (girgMean w₀ τ ^ ((τ - 1) * (k : ℝ) / 2) * (k.factorial : ℝ))) := by
          field_simp [hfac_ne, hnk_ne, hμpow_ne]

private lemma integral_girgTupleCliqueCount_prod_univ_div_eq {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ}
    (hw₀ : 0 < w₀) (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk : (k : ℝ) > 2 / (3 - τ))
    {n : ℕ} (hn : 1 ≤ n) {W : Set (Fin k → ℝ)} (hW : MeasurableSet W) :
    (∫ ω, girgTupleCliqueCount (W ×ˢ (Set.univ : Set (Fin k → UnitAddTorus (Fin d)))) ω
        ∂girgMeasure d w₀ τ γ n) /
      (n : ℝ) ^ ((3 - τ) * (k : ℝ) / 2) =
    ((n.choose k : ℝ) / ((n : ℝ) ^ k / (k.factorial : ℝ))) * girgNGPrefactor w₀ τ k *
      ∫ yx in {yx : (Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d)) |
          Real.sqrt (girgMean w₀ τ * (n : ℝ)) • yx.1 ∈ W ∧
            ∀ i : Fin k, w₀ / Real.sqrt (girgMean w₀ τ * (n : ℝ)) ≤ yx.1 i},
        girgNGIntegrand d τ γ k yx ∂girgNGMeasure d k := by
  have hτ₁ : 1 < τ := by linarith
  have hμ : 0 < girgMean w₀ τ := girgMean_pos hw₀ hτ₂
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hμn : 0 < girgMean w₀ τ * (n : ℝ) := mul_pos hμ hn_pos
  set s := Real.sqrt (girgMean w₀ τ * (n : ℝ))
  have hs : 0 < s := Real.sqrt_pos.mpr hμn
  have hs_sq : s ^ 2 = (n : ℝ) * girgMean w₀ τ := by rw [Real.sq_sqrt hμn.le, mul_comm]
  have hint := integrable_girgNGIntegrand hd hτ₂ hτ₃ hγ hk
  let P_w : Measure (Fin k → ℝ) := Measure.pi (fun _ : Fin k ↦ paretoMeasure w₀ (τ - 1))
  let P_x : Measure (Fin k → UnitAddTorus (Fin d)) :=
    Measure.pi (fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d))))
  let μY : Measure (Fin k → ℝ) :=
    Measure.pi (fun _ : Fin k ↦ volume.restrict (Set.Ioi (0 : ℝ)))
  let _ : IsProbabilityMeasure (paretoMeasure w₀ (τ - 1)) :=
    isProbabilityMeasure_paretoMeasure hw₀ (sub_pos.mpr hτ₁)
  let _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  let K : ℝ → (Fin k → ℝ) → ℝ := fun scale w ↦
    ∫ x : Fin k → UnitAddTorus (Fin d), (∏ p ∈ girgOffDiagPairs k,
      girgConnProb d γ scale (w p.1) (w p.2) ‖x p.1 - x p.2‖) ∂P_x
  have hK_smul : ∀ y : Fin k → ℝ, K ((n : ℝ) * girgMean w₀ τ) (s • y) = K 1 y := fun y ↦ by
    dsimp only [K]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← hs_sq, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      girgConnProb_smul_sq d γ hs]
  have h_int_prod : Integrable
      (fun wx : GirgAttrSpace d k ↦ ∏ p ∈ girgOffDiagPairs k,
        girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (wx.1 p.1) (wx.1 p.2) ‖wx.2 p.1 - wx.2 p.2‖)
      (P_w.prod P_x) :=
    Integrable.of_bound
      (measurable_girgTupleProd γ ((n : ℝ) * girgMean w₀ τ)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun wx ↦ by
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ girgConnProb_nonneg ..)]
        exact Finset.prod_le_one₀ (fun _ _ ↦ girgConnProb_nonneg ..)
          (fun _ _ ↦ girgConnProb_le_one ..))
  have h_sf : ∀ _ : Fin k, SigmaFinite ((volume : Measure ℝ).withDensity
      (fun x ↦ ENNReal.ofReal (paretoPDFReal w₀ (τ - 1) x))) := fun _ ↦ by
    rw [← TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]; infer_instance
  have hPw_eq : P_w = (volume : Measure (Fin k → ℝ)).withDensity
      (fun w : Fin k → ℝ ↦ ENNReal.ofReal (∏ i : Fin k, paretoPDFReal w₀ (τ - 1) (w i))) := by
    dsimp only [P_w]
    simp_rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal w₀ (τ - 1)]
    rw [TauCeti.pi_withDensity (fun _ : Fin k ↦ (volume : Measure ℝ))
      (fun _ ↦ (measurable_paretoPDFReal w₀ (τ - 1)).ennreal_ofReal), ← volume_pi]
    congr 1; ext w
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      paretoPDFReal_nonneg hw₀.le (sub_nonneg.mpr hτ₁.le) (w i)).symm
  have h_dens_meas : Measurable
      (fun w : Fin k → ℝ ↦ ∏ i : Fin k, paretoPDFReal w₀ (τ - 1) (w i)) :=
    Finset.measurable_prod _ fun i _ ↦
      (measurable_paretoPDFReal w₀ (τ - 1)).comp (measurable_pi_apply i)
  have h_dens_nn : ∀ w : Fin k → ℝ, 0 ≤ ∏ i : Fin k, paretoPDFReal w₀ (τ - 1) (w i) :=
    fun w ↦ Finset.prod_nonneg fun i _ ↦
      paretoPDFReal_nonneg hw₀.le (sub_nonneg.mpr hτ₁.le) (w i)
  let H : (Fin k → ℝ) → ℝ := fun w ↦
    (∏ i : Fin k, paretoPDFReal w₀ (τ - 1) (w i)) * W.indicator (K ((n : ℝ) * girgMean w₀ τ)) w
  have h_smul := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin k → ℝ)))
    H s (hR := hs.le)
  rw [Module.finrank_fin_fun ℝ, smul_eq_mul] at h_smul
  let Y_n : Set (Fin k → ℝ) := {y | s • y ∈ W ∧ ∀ i : Fin k, w₀ / s ≤ y i}
  have hY_n : MeasurableSet Y_n := by
    have hEq : Y_n = (fun y : Fin k → ℝ ↦ s • y) ⁻¹' W ∩
        ⋂ i : Fin k, (fun y : Fin k → ℝ ↦ y i) ⁻¹' Set.Ici (w₀ / s) := by
      ext y; simp only [Y_n, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_Ici,
        Set.mem_ofPred_eq]
    rw [hEq]
    exact (hW.preimage (continuous_const_smul s).measurable).inter
      (MeasurableSet.iInter fun i ↦ measurableSet_Ici.preimage (measurable_pi_apply i))
  let C_p : ℝ := ((τ - 1) * w₀ ^ (τ - 1)) ^ k * (s ^ (-τ)) ^ k
  have hH_smul : ∀ y : Fin k → ℝ, H (s • y) =
      C_p * Y_n.indicator (fun y' ↦ (∏ i : Fin k, (y' i) ^ (-τ)) * K 1 y') y := fun y ↦ by
    dsimp only [H, C_p]
    have hprod_y : (∏ i : Fin k, paretoPDFReal w₀ (τ - 1) ((s • y) i)) =
        {y' : Fin k → ℝ | ∀ i : Fin k, w₀ / s ≤ y' i}.indicator
          (fun y' ↦ ((τ - 1) * w₀ ^ (τ - 1)) ^ k * (s ^ (-τ)) ^ k *
            ∏ i : Fin k, (y' i) ^ (-τ)) y := by
      simpa only [Pi.smul_apply, smul_eq_mul] using prod_paretoPDFReal_smul hw₀ hs k y
    rw [hprod_y]
    by_cases hy1 : ∀ i : Fin k, w₀ / s ≤ y i
    · by_cases hy2 : s • y ∈ W
      · have hyY : y ∈ Y_n := ⟨hy2, hy1⟩
        rw [Set.indicator_of_mem hy1, Set.indicator_of_mem hy2, Set.indicator_of_mem hyY,
          hK_smul y]
        ring
      · have hyY : y ∉ Y_n := fun h ↦ hy2 h.1
        rw [Set.indicator_of_notMem hy2, Set.indicator_of_notMem hyY, mul_zero, mul_zero]
    · have hyY : y ∉ Y_n := fun h ↦ hy1 h.2
      rw [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hyY, zero_mul, mul_zero]
  let PosBox : Set (Fin k → ℝ) := Set.univ.pi (fun _ : Fin k ↦ Set.Ioi (0 : ℝ))
  have hμY_eq : (volume : Measure (Fin k → ℝ)).restrict PosBox = μY := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have h_compl : ∀ y : Fin k → ℝ, y ∉ PosBox →
      Y_n.indicator (fun y' ↦ (∏ i : Fin k, (y' i) ^ (-τ)) * K 1 y') y = 0 := fun y hy ↦ by
    have hnot : y ∉ Y_n := fun hyY ↦ hy fun i _ ↦ (div_pos hw₀ hs).trans_le (hyY.2 i)
    exact Set.indicator_of_notMem hnot _
  have h_ng_eq : ∫ y : Fin k → ℝ,
        Y_n.indicator (fun y' ↦ (∏ i : Fin k, (y' i) ^ (-τ)) * K 1 y') y ∂volume =
      ∫ yx in {yx : (Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d)) |
          s • yx.1 ∈ W ∧ ∀ i : Fin k, w₀ / s ≤ yx.1 i},
        girgNGIntegrand d τ γ k yx ∂girgNGMeasure d k := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_compl, hμY_eq, integral_indicator hY_n]
    have h_inner : ∀ y : Fin k → ℝ, (∏ i : Fin k, (y i) ^ (-τ)) * K 1 y =
        ∫ x in Set.univ, girgNGIntegrand d τ γ k (y, x) ∂P_x := fun y ↦ by
      rw [setIntegral_univ]
      dsimp only [K]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      exact (girgNGIntegrand_def d τ γ k (y, x)).symm
    simp_rw [h_inner]
    have hprod_set : Y_n ×ˢ (Set.univ : Set (Fin k → UnitAddTorus (Fin d))) =
        {yx : (Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d)) |
          s • yx.1 ∈ W ∧ ∀ i : Fin k, w₀ / s ≤ yx.1 i} := by ext yx; simp [Y_n]
    have hint_prod : IntegrableOn (girgNGIntegrand d τ γ k)
        (Y_n ×ˢ (Set.univ : Set (Fin k → UnitAddTorus (Fin d)))) (μY.prod P_x) := by
      rw [← girgNGMeasure_def]; exact hint.integrableOn
    rw [← hprod_set, girgNGMeasure_def]
    exact (setIntegral_prod (girgNGIntegrand d τ γ k) hint_prod).symm
  have h_step1 : (∫ ω, girgTupleCliqueCount (W ×ˢ Set.univ) ω ∂girgMeasure d w₀ τ γ n) =
      (n.choose k : ℝ) * (s ^ k * (C_p *
        ∫ yx in {yx : (Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d)) |
            s • yx.1 ∈ W ∧ ∀ i : Fin k, w₀ / s ≤ yx.1 i},
          girgNGIntegrand d τ γ k yx ∂girgNGMeasure d k)) := by
    rw [integral_girgTupleCliqueCount hw₀ hτ₁ γ (hW.prod MeasurableSet.univ), girgAttrMeasure_def,
      setIntegral_prod _ h_int_prod.integrableOn]
    simp_rw [setIntegral_univ]
    rw [← integral_indicator hW, hPw_eq,
      TauCeti.Probability.integral_withDensity_ofReal h_dens_meas.aemeasurable
        (Filter.Eventually.of_forall h_dens_nn)]
    simp_rw [smul_eq_mul]
    change (n.choose k : ℝ) * ∫ w : Fin k → ℝ, H w ∂volume = _
    have h_int_H : ∫ w : Fin k → ℝ, H w ∂volume = s ^ k * ∫ y : Fin k → ℝ, H (s • y) ∂volume := by
      rw [h_smul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hs.ne'), one_mul]
    rw [h_int_H]
    simp_rw [hH_smul]
    rw [integral_const_mul, h_ng_eq]
  rw [h_step1, ← mul_assoc, ← mul_assoc, mul_div_right_comm, mul_assoc (n.choose k : ℝ)]
  dsimp only [C_p, s]
  rw [ng_prefactor_scale_eq hw₀ hτ₂ hn]

private lemma ae_pos_girgNGMeasure_aux (d k : ℕ) :
    ∀ᵐ yx ∂girgNGMeasure d k, ∀ i : Fin k, 0 < yx.1 i := by
  rw [girgNGMeasure_def]
  refine (Measure.quasiMeasurePreserving_fst
    (μ := Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi (0 : ℝ)))
    (ν := Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d))))).ae
    (p := fun y : Fin k → ℝ ↦ ∀ i : Fin k, 0 < y i) ?_
  rw [ae_all_iff]; intro i; rw [ae_iff]
  have hsub : {y : Fin k → ℝ | ¬ 0 < y i} ⊆
      Set.univ.pi (Function.update (fun _ : Fin k ↦ Set.univ) i (Set.Ioi (0 : ℝ))ᶜ) := by
    intro y hy j
    by_cases hj : j = i
    · subst hj; simpa [Function.update_self] using hy
    · simp [Function.update_of_ne hj]
  refine measure_mono_null hsub ?_
  rw [Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Function.update_self, Measure.restrict_apply measurableSet_Ioi.compl, Set.compl_inter_self,
    measure_empty]

private lemma tendsto_setIntegral_girgNGIntegrand_inter_lowerBox {d : ℕ} (hd : 0 < d)
    {w₀ τ γ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ}
    (hk : (k : ℝ) > 2 / (3 - τ)) {T : Set ((Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d)))}
    (hT : MeasurableSet T) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ yx in T ∩ {yx | ∀ i : Fin k,
          w₀ / Real.sqrt (girgMean w₀ τ * (n : ℝ)) ≤ yx.1 i},
        girgNGIntegrand d τ γ k yx ∂girgNGMeasure d k)
      Filter.atTop
      (nhds (∫ yx in T, girgNGIntegrand d τ γ k yx ∂girgNGMeasure d k)) := by
  have hint := integrable_girgNGIntegrand hd hτ₂ hτ₃ hγ hk
  have hμ : 0 < girgMean w₀ τ := girgMean_pos hw₀ hτ₂
  let B : ℕ → Set ((Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d))) := fun n ↦
    {yx | ∀ i : Fin k, w₀ / Real.sqrt (girgMean w₀ τ * (n : ℝ)) ≤ yx.1 i}
  have hB : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦ by
    have hEq : B n = ⋂ i : Fin k,
        (fun yx : (Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d)) ↦ yx.1 i) ⁻¹'
          Set.Ici (w₀ / Real.sqrt (girgMean w₀ τ * (n : ℝ))) := by ext yx; simp [B]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Ici.preimage ((measurable_pi_apply i).comp measurable_fst)
  have hrew : (fun n : ℕ ↦ ∫ yx in T ∩ B n, girgNGIntegrand d τ γ k yx ∂girgNGMeasure d k) =
      fun n : ℕ ↦ ∫ yx, (B n).indicator (T.indicator (girgNGIntegrand d τ γ k)) yx
        ∂girgNGMeasure d k := by
    ext n
    rw [← integral_indicator (hT.inter (hB n)), Set.inter_comm, ← Set.indicator_indicator]
  rw [hrew, ← integral_indicator hT]
  have hae_nn : ∀ᵐ yx ∂girgNGMeasure d k, 0 ≤ T.indicator (girgNGIntegrand d τ γ k) yx :=
    (ae_pos_girgNGMeasure_aux d k).mono fun yx hyx ↦
      Set.indicator_nonneg (fun _ _ ↦ girgNGIntegrand_nonneg d τ γ fun i ↦ (hyx i).le) yx
  refine tendsto_integral_of_dominated_convergence (T.indicator (girgNGIntegrand d τ γ k))
    (fun n ↦ (((measurable_girgNGIntegrand d τ γ k).indicator hT).indicator
      (hB n)).aestronglyMeasurable)
    (hint.indicator hT)
    (fun n ↦ hae_nn.mono fun yx hnn ↦ by
      by_cases hmem : yx ∈ B n
      · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg hnn]
      · rw [Set.indicator_of_notMem hmem, norm_zero]; exact hnn) ?_
  filter_upwards [ae_pos_girgNGMeasure_aux d k] with yx hyx
  have hev : ∀ᶠ n : ℕ in Filter.atTop, yx ∈ B n := by
    rw [show (fun n : ℕ ↦ yx ∈ B n) =
        fun n : ℕ ↦ ∀ i : Fin k, w₀ / Real.sqrt (girgMean w₀ τ * (n : ℝ)) ≤ yx.1 i from rfl,
      Filter.eventually_all]
    intro i
    have hyi : 0 < yx.1 i := hyx i
    let N : ℕ := Nat.ceil ((w₀ / yx.1 i) ^ 2 / girgMean w₀ τ) + 1
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hs_pos : 0 < Real.sqrt (girgMean w₀ τ * (n : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos hμ hn_pos)
    have hceil : (w₀ / yx.1 i) ^ 2 / girgMean w₀ τ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) hn))
    have hsq : (w₀ / yx.1 i) ^ 2 ≤ girgMean w₀ τ * (n : ℝ) := by
      have h := (div_le_iff₀ hμ).mp hceil
      linarith [show (n : ℝ) * girgMean w₀ τ = girgMean w₀ τ * (n : ℝ) by ring]
    have hsqrt : w₀ / yx.1 i ≤ Real.sqrt (girgMean w₀ τ * (n : ℝ)) := by
      simpa [Real.sqrt_sq (div_nonneg hw₀.le hyi.le)] using Real.sqrt_le_sqrt hsq
    rw [div_le_iff₀ hs_pos]
    have hmul := (div_le_iff₀ hyi).mp hsqrt
    linarith [show Real.sqrt (girgMean w₀ τ * (n : ℝ)) * yx.1 i =
      yx.1 i * Real.sqrt (girgMean w₀ τ * (n : ℝ)) by ring]
  exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (Set.indicator_of_mem hn _).symm)

/-! ### 3. Rescaled First-Moment Limits in the Non-Geometric Regime -/

/-- Rescaled expected $W^{\mathrm{NG}}(\varepsilon)$-clique count limit in the non-geometric regime
$k > 2 / (3 - \tau)$: for every $\varepsilon > 0$,
$\mathbb{E}[N(\mathcal{K}_k, W^{\mathrm{NG}}(\varepsilon))] / n^{(3 - \tau) k / 2} \to
\frac{((\tau - 1) w_0^{\tau - 1})^k}{\mu^{(\tau - 1) k / 2} k!} J^{\mathrm{NG}}(\varepsilon)$. -/
theorem integral_girgWNGCliqueCount_div_tendsto {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk : (k : ℝ) > 2 / (3 - τ)) {ε : ℝ}
    (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (∫ ω, girgWNGCliqueCount d w₀ τ n k ε ω ∂girgMeasure d w₀ τ γ n) /
        (n : ℝ) ^ ((3 - τ) * (k : ℝ) / 2))
      Filter.atTop (nhds (girgNGPrefactor w₀ τ k * girgJNGTrunc d τ γ k ε)) := by
  have hμ : 0 < girgMean w₀ τ := girgMean_pos hw₀ hτ₂
  let W : ℕ → Set (Fin k → ℝ) := fun n ↦
    {w | ∀ i : Fin k, w i ∈ girgScaleInterval w₀ τ n ε (1 / 2)}
  have hW : ∀ n : ℕ, MeasurableSet (W n) := fun n ↦ by
    have hEq : W n = ⋂ i : Fin k,
        (fun w : Fin k → ℝ ↦ w i) ⁻¹' girgScaleInterval w₀ τ n ε (1 / 2) := by ext w; simp [W]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_girgScaleInterval w₀ τ n ε (1 / 2)).preimage (measurable_pi_apply i)
  have h_lim_int := tendsto_setIntegral_girgNGIntegrand_inter_lowerBox hd hw₀ hτ₂ hτ₃ hγ hk
    (measurableSet_girgNGTruncSet d k ε)
  rw [← girgJNGTrunc_def] at h_lim_int
  have h_lim := ((Real.tendsto_choose_div_pow_div_factorial k).mul_const
    (girgNGPrefactor w₀ τ k)).mul h_lim_int
  rw [one_mul] at h_lim
  refine h_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < Real.sqrt (girgMean w₀ τ * (n : ℝ)) := Real.sqrt_pos.mpr (mul_pos hμ hn_pos)
  have hcount : (girgWNGCliqueCount d w₀ τ n k ε : GirgSampleSpace d n → ℝ) =
      girgTupleCliqueCount (W n ×ˢ (Set.univ : Set (Fin k → UnitAddTorus (Fin d)))) := by
    ext ω
    rw [girgWNGCliqueCount_def]
    congr 1; ext wx; simp [girgWNGTupleSet_def, W]
  rw [hcount, integral_girgTupleCliqueCount_prod_univ_div_eq hd hw₀ hτ₂ hτ₃ hγ hk hn (hW n)]
  have hset : {yx : (Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d)) |
        Real.sqrt (girgMean w₀ τ * (n : ℝ)) • yx.1 ∈ W n ∧
          ∀ i : Fin k, w₀ / Real.sqrt (girgMean w₀ τ * (n : ℝ)) ≤ yx.1 i} =
      girgNGTruncSet d k ε ∩ {yx | ∀ i : Fin k,
        w₀ / Real.sqrt (girgMean w₀ τ * (n : ℝ)) ≤ yx.1 i} := by
    ext yx
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_girgNGTruncSet, W]
    refine and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, girgScaleInterval_half]
    simp only [Set.mem_Icc]
    refine and_congr ?_ ?_
    · rw [mul_comm ε, mul_le_mul_iff_of_pos_left hs]
    · rw [le_div_iff₀ hε, le_div_iff₀ hε, mul_assoc]
      exact ⟨fun h ↦ (mul_le_mul_iff_of_pos_left hs).mp (by simpa [mul_one] using h),
        fun h ↦ by simpa [mul_one] using (mul_le_mul_iff_of_pos_left hs).mpr h⟩
  rw [hset]

/-- Rescaled expected total $k$-clique count limit in the non-geometric regime
$k > 2 / (3 - \tau)$:
$\mathbb{E}[N(\mathcal{K}_k)] / n^{(3 - \tau) k / 2} \to
\frac{((\tau - 1) w_0^{\tau - 1})^k}{\mu^{(\tau - 1) k / 2} k!} J^{\mathrm{NG}}$. -/
theorem integral_girgCliqueCount_ng_div_tendsto {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk : (k : ℝ) > 2 / (3 - τ)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (∫ ω, girgCliqueCount k ω ∂girgMeasure d w₀ τ γ n) /
        (n : ℝ) ^ ((3 - τ) * (k : ℝ) / 2))
      Filter.atTop (nhds (girgNGPrefactor w₀ τ k * girgJNG d τ γ k)) := by
  have h_lim_int := tendsto_setIntegral_girgNGIntegrand_inter_lowerBox hd hw₀ hτ₂ hτ₃ hγ hk
    MeasurableSet.univ
  rw [setIntegral_univ, ← girgJNG_def] at h_lim_int
  have h_lim := ((Real.tendsto_choose_div_pow_div_factorial k).mul_const
    (girgNGPrefactor w₀ τ k)).mul h_lim_int
  rw [one_mul] at h_lim
  refine h_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hcount : (girgCliqueCount k : GirgSampleSpace d n → ℝ) =
      girgTupleCliqueCount
        ((Set.univ : Set (Fin k → ℝ)) ×ˢ (Set.univ : Set (Fin k → UnitAddTorus (Fin d)))) := by
    ext ω
    rw [girgCliqueCount_eq_sum_orderEmb, girgTupleCliqueCount_def, Set.univ_prod_univ]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp
  rw [hcount,
    integral_girgTupleCliqueCount_prod_univ_div_eq hd hw₀ hτ₂ hτ₃ hγ hk hn MeasurableSet.univ]
  have hset : {yx : (Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d)) |
        Real.sqrt (girgMean w₀ τ * (n : ℝ)) • yx.1 ∈ Set.univ ∧
          ∀ i : Fin k, w₀ / Real.sqrt (girgMean w₀ τ * (n : ℝ)) ≤ yx.1 i} =
      Set.univ ∩ {yx | ∀ i : Fin k,
        w₀ / Real.sqrt (girgMean w₀ τ * (n : ℝ)) ≤ yx.1 i} := by ext yx; simp
  rw [hset]

/-- Rescaled expected $\overline{W}^{\mathrm{NG}}(\varepsilon)$-clique count limit in the
non-geometric regime $k > 2 / (3 - \tau)$: for every $\varepsilon > 0$,
$\mathbb{E}[N(\mathcal{K}_k, \overline{W}^{\mathrm{NG}}(\varepsilon))] / n^{(3 - \tau) k / 2} \to
\frac{((\tau - 1) w_0^{\tau - 1})^k}{\mu^{(\tau - 1) k / 2} k!} R^{\mathrm{NG}}(\varepsilon)$. -/
theorem integral_girgWNGComplCliqueCount_div_tendsto {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ}
    (hw₀ : 0 < w₀) (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk : (k : ℝ) > 2 / (3 - τ))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (∫ ω, girgWNGComplCliqueCount d w₀ τ n k ε ω ∂girgMeasure d w₀ τ γ n) /
        (n : ℝ) ^ ((3 - τ) * (k : ℝ) / 2))
      Filter.atTop (nhds (girgNGPrefactor w₀ τ k * girgJNGRem d τ γ k ε)) := by
  have hτ₁ : 1 < τ := by linarith
  have h_tot := integral_girgCliqueCount_ng_div_tendsto hd hw₀ hτ₂ hτ₃ hγ hk
  have h_wng := integral_girgWNGCliqueCount_div_tendsto hd hw₀ hτ₂ hτ₃ hγ hk hε
  have h_sub := h_tot.sub h_wng
  have h_lim_eq : girgNGPrefactor w₀ τ k * girgJNG d τ γ k -
      girgNGPrefactor w₀ τ k * girgJNGTrunc d τ γ k ε =
      girgNGPrefactor w₀ τ k * girgJNGRem d τ γ k ε := by
    rw [← mul_sub, girgJNG_eq_add_trunc_rem hd hτ₂ hτ₃ hγ hk ε, add_sub_cancel_left]
  rw [h_lim_eq] at h_sub
  refine h_sub.congr fun n ↦ ?_
  let μ_n := girgMeasure d w₀ τ γ n
  let _ := isProbabilityMeasure_girgMeasure (d := d) hw₀ hτ₁ γ n
  have h_wng_int : Integrable (girgWNGCliqueCount d w₀ τ n k ε) μ_n := by
    rw [show girgWNGCliqueCount d w₀ τ n k ε =
      girgTupleCliqueCount (girgWNGTupleSet d w₀ τ n k ε) from
      funext (girgWNGCliqueCount_def d w₀ τ n k ε)]
    exact (memLp_girgTupleCliqueCount (measurableSet_girgWNGTupleSet d w₀ τ n k ε)
      μ_n).integrable one_le_two
  have h_compl_int : Integrable (girgWNGComplCliqueCount d w₀ τ n k ε) μ_n := by
    rw [show girgWNGComplCliqueCount d w₀ τ n k ε =
      girgTupleCliqueCount (girgWNGTupleSet d w₀ τ n k ε)ᶜ from
      funext (girgWNGComplCliqueCount_def d w₀ τ n k ε)]
    exact (memLp_girgTupleCliqueCount (measurableSet_girgWNGTupleSet d w₀ τ n k ε).compl
      μ_n).integrable one_le_two
  have h_add : (∫ ω, girgCliqueCount k ω ∂μ_n) =
      (∫ ω, girgWNGCliqueCount d w₀ τ n k ε ω ∂μ_n) +
        (∫ ω, girgWNGComplCliqueCount d w₀ τ n k ε ω ∂μ_n) := by
    rw [show (girgCliqueCount k : GirgSampleSpace d n → ℝ) =
      fun ω ↦ girgWNGCliqueCount d w₀ τ n k ε ω + girgWNGComplCliqueCount d w₀ τ n k ε ω from
      funext (girgCliqueCount_eq_add_girgWNG d w₀ τ n k ε),
      integral_add h_wng_int h_compl_int]
  rw [h_add, add_div, add_sub_cancel_left]

end Papers.arxiv_2106_01875

end

end
