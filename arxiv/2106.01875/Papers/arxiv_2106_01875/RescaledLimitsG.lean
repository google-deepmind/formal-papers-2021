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

public import Papers.arxiv_2106_01875.IntegralsG

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2106_01875.GeometricTail
import Papers.arxiv_2106_01875.TorusWraparound
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Cliques in GIRGs: Geometric Rescaled First-Moment Limits (`arxiv-2106.01875`)

This module formalizes the normalizing Pareto prefactor and rescaled first-moment limits in the
geometric regime $k < 2 / (3 - \tau)$ for $W^{\mathrm{G}}(\varepsilon)$,
$\overline{W}^{\mathrm{G}}(\varepsilon)$, and the total $k$-clique count $N(\mathcal{K}_k)$ under
standard Lean axioms for `arXiv:2106.01875v3` (*Cliques in geometric inhomogeneous random graphs*,
R. Michielan, C. Stegehuis).

## Main declarations

* **Normalizing prefactor**: `girgGPrefactor`, `girgGPrefactor_def`, `girgGPrefactor_eq`,
  `girgGPrefactor_pos`.
* **Geometric rescaled first-moment limits**: `integral_girgWGCliqueCount_div_tendsto`,
  `integral_girgCliqueCount_g_div_tendsto`, `integral_girgWGComplCliqueCount_div_tendsto`.

## Source correspondence

`main.tex` (`arXiv:2106.01875v3`):
- ``(ii) (``), Section 4.4 (``
  and rescaled limits for $\mathbb{E}[N(\mathcal{K}_k, W^{\mathrm{G}}(\varepsilon))]$,
  $\mathbb{E}[N(\mathcal{K}_k, \overline{W}^{\mathrm{G}}(\varepsilon))]$, and
  $\mathbb{E}[N(\mathcal{K}_k)]$): `girgGPrefactor`, `integral_girgWGCliqueCount_div_tendsto`,
  `integral_girgWGComplCliqueCount_div_tendsto`, `integral_girgCliqueCount_g_div_tendsto`.

## Formalization Notes

In `arXiv:2106.01875v3`, Eq. `\eqref{eq:JG}`, Theorem `\ref{thm:totalcliques}`(ii), and
Section 4.4 (`\eqref{eq:geomeanint}`–line 776) omit the Pareto density normalization factor
$((\tau - 1) w_0^{\tau - 1})^k$ and write $\mu^{1 - k}$ in the denominator
($J^{\mathrm{G}} / (\mu^{1 - k} k!)$) rather than $\mu^{k - 1}$ in the denominator
($((\tau - 1) w_0^{\tau - 1})^k J^{\mathrm{G}} / (\mu^{k - 1} k!) =
\mu^{1 - k} ((\tau - 1) w_0^{\tau - 1})^k J^{\mathrm{G}} / k!$, since the Jacobian of
$z_i = (\mu n)^{1 / d}(x_i - x_1)$ for $i = 2, \dots, k$ is $(\mu n)^{-(k - 1)}$).
`girgGPrefactor` records the exact normalizing factor
$((\tau - 1) w_0^{\tau - 1})^k / (\mu^{k - 1} k!)$ matching `paretoPDFReal_girg`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_01875

open ProbabilityTheory MeasureTheory Measure Filter Set SimpleGraph
open scoped ENNReal NNReal Topology Sym2

/-! ### 1. Normalizing Pareto Prefactor in the Geometric Regime -/

/-- Exact normalizing Pareto prefactor $((\tau - 1) w_0^{\tau - 1})^k / (\mu^{k - 1} k!)$ for the
rescaled geometric $k$-clique expectation $\mathbb{E}[N(\mathcal{K}_k)] / n$. -/
def girgGPrefactor (w₀ τ : ℝ) (k : ℕ) : ℝ :=
  ((τ - 1) * w₀ ^ (τ - 1)) ^ k / ((girgMean w₀ τ) ^ ((k : ℝ) - 1) * (k.factorial : ℝ))

/-- Definitional unfolding of `girgGPrefactor`. -/
theorem girgGPrefactor_def (w₀ τ : ℝ) (k : ℕ) :
    girgGPrefactor w₀ τ k =
      ((τ - 1) * w₀ ^ (τ - 1)) ^ k /
        ((girgMean w₀ τ) ^ ((k : ℝ) - 1) * (k.factorial : ℝ)) := by rfl

/-- Equivalent form of `girgGPrefactor` with $\mu^{1 - k}$ in the numerator. -/
theorem girgGPrefactor_eq {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ : 2 < τ) (k : ℕ) :
    girgGPrefactor w₀ τ k =
      (girgMean w₀ τ) ^ (1 - (k : ℝ)) * ((τ - 1) * w₀ ^ (τ - 1)) ^ k / (k.factorial : ℝ) := by
  have hμ : 0 < girgMean w₀ τ := girgMean_pos hw₀ hτ
  rw [girgGPrefactor_def, show (k : ℝ) - 1 = -(1 - (k : ℝ)) by ring,
    Real.rpow_neg hμ.le, inv_mul_eq_div, div_div_eq_mul_div, mul_comm]

/-- For $w_0 > 0$, $\tau > 2$, and any $k \in \mathbb{N}$, `girgGPrefactor w₀ τ k` is strictly
positive. -/
theorem girgGPrefactor_pos {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ : 2 < τ) (k : ℕ) :
    0 < girgGPrefactor w₀ τ k := by
  rw [girgGPrefactor_def]
  have hμ : 0 < girgMean w₀ τ := girgMean_pos hw₀ hτ
  have hτ1 : 0 < τ - 1 := by linarith
  positivity

private lemma girgG_prefactor_mul_eq {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ : 2 < τ) {n k : ℕ}
    (hn : 0 < n) (hk : 1 ≤ k) :
    (n.choose k : ℝ) * ((τ - 1) * w₀ ^ (τ - 1)) ^ k *
        ((girgMean w₀ τ * (n : ℝ)) ^ (k - 1))⁻¹ / (n : ℝ) =
      ((n.choose k : ℝ) / ((n : ℝ) ^ k / (k.factorial : ℝ))) * girgGPrefactor w₀ τ k := by
  have hμ := girgMean_pos hw₀ hτ
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [girgGPrefactor_def, show (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ],
    show (girgMean w₀ τ) ^ ((k : ℝ) - 1) = (girgMean w₀ τ) ^ (k - 1) by
      rw [← Real.rpow_natCast, Nat.cast_sub hk, Nat.cast_one],
    mul_pow (girgMean w₀ τ) (n : ℝ) (k - 1)]
  field_simp [hμ.ne', hn_pos.ne', hfac]

/-! ### 2. Measure Transformations and Scaling Identities -/

private lemma paretoMeasure_eq_withDensity_Ioi {w₀ τ : ℝ} (hw₀ : 0 < w₀) :
    paretoMeasure w₀ (τ - 1) =
      (volume.restrict (Set.Ioi w₀)).withDensity fun t : ℝ ↦
        ENNReal.ofReal (((τ - 1) * w₀ ^ (τ - 1)) * t ^ (-τ)) := by
  rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal w₀ (τ - 1)]
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs]
  have hae : (fun t : ℝ ↦ ENNReal.ofReal (paretoPDFReal w₀ (τ - 1) t)) =ᵐ[volume]
      (Set.Ioi w₀).indicator
        (fun t : ℝ ↦ ENNReal.ofReal (((τ - 1) * w₀ ^ (τ - 1)) * t ^ (-τ))) := by
    refine ae_iff.mpr (measure_mono_null (t := {w₀}) (fun t ht ↦ ?_) Real.volume_singleton)
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at ht ⊢
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ht (by rw [paretoPDFReal, ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hlt h).elim),
        ENNReal.ofReal_zero, Set.indicator_of_notMem (Set.notMem_Ioi.mpr hlt.le)])
    · exact ht (by rw [Set.indicator_of_mem hgt, paretoPDFReal_girg τ t hw₀ hgt.le,
        Real.rpow_neg (hw₀.trans hgt).le, div_eq_mul_inv])
  rw [← lintegral_indicator hs, ← lintegral_indicator (hs.inter measurableSet_Ioi)]
  refine lintegral_congr_ae (hae.mono fun t ht ↦ ?_)
  dsimp only at ht
  by_cases hts : t ∈ s <;> by_cases htw : t ∈ Set.Ioi w₀ <;> simp [hts, htw, ht]

private lemma pi_paretoMeasure_eq_withDensity {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ : 1 < τ) (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ paretoMeasure w₀ (τ - 1)) =
      (Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀)).withDensity
        fun w : Fin k → ℝ ↦
          ENNReal.ofReal (((τ - 1) * w₀ ^ (τ - 1)) ^ k * ∏ i : Fin k, (w i) ^ (-τ)) := by
  let _ := isProbabilityMeasure_paretoMeasure hw₀ (sub_pos.mpr hτ)
  let cP : ℝ := (τ - 1) * w₀ ^ (τ - 1)
  have hcP : 0 ≤ cP := mul_nonneg (by linarith) (Real.rpow_nonneg hw₀.le _)
  have h_sf : ∀ _ : Fin k, SigmaFinite ((volume.restrict (Set.Ioi w₀)).withDensity
      fun t : ℝ ↦ ENNReal.ofReal (cP * t ^ (-τ))) := fun _ ↦ by
    rw [← paretoMeasure_eq_withDensity_Ioi hw₀]; infer_instance
  have hmeas_d : Measurable (fun t : ℝ ↦ ENNReal.ofReal (cP * t ^ (-τ))) :=
    (measurable_const.mul (measurable_id.pow_const (-τ))).ennreal_ofReal
  simp_rw [paretoMeasure_eq_withDensity_Ioi hw₀]
  rw [TauCeti.pi_withDensity (fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀)) (fun _ ↦ hmeas_d)]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_forall_gt_pi_Ioi_torus w₀ k] with w hw
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
    mul_nonneg hcP (Real.rpow_nonneg (hw₀.trans (hw i)).le (-τ)))]
  exact congrArg ENNReal.ofReal
    (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin])

private def girgTorusExtendPos {d k : ℕ}
    (u : {i : Fin k // 0 < i.1} → UnitAddTorus (Fin d)) (i : Fin k) : UnitAddTorus (Fin d) :=
  if hi : 0 < i.1 then u ⟨i, hi⟩ else 0

private def girgTorusCenterEquiv {d k : ℕ} (hk₀ : 0 < k) :
    (UnitAddTorus (Fin d) × ({i : Fin k // 0 < i.1} → UnitAddTorus (Fin d))) ≃
      (Fin k → UnitAddTorus (Fin d)) where
  toFun p i := p.1 + girgTorusExtendPos p.2 i
  invFun x := (x (Fin.mk 0 hk₀), fun i ↦ x i.1 - x (Fin.mk 0 hk₀))
  left_inv p := Prod.ext (by simp [girgTorusExtendPos])
    (funext fun i ↦ by simp [girgTorusExtendPos, i.2])
  right_inv x := by
    ext i; dsimp only [girgTorusExtendPos]
    split_ifs with hi
    · exact add_sub_cancel _ _
    · have hi0 : i = Fin.mk 0 hk₀ := Fin.ext (Nat.eq_zero_of_not_pos hi); subst hi0; simp

private lemma measurable_girgTorusExtendPos {d k : ℕ} (i : Fin k) :
    Measurable (fun u : {i : Fin k // 0 < i.1} → UnitAddTorus (Fin d) ↦
      girgTorusExtendPos u i) := by
  by_cases hi : 0 < i.1
  · simp only [girgTorusExtendPos, hi, ↓reduceDIte]
    exact measurable_pi_apply (⟨i, hi⟩ : {i : Fin k // 0 < i.1})
  · simp only [girgTorusExtendPos, hi, ↓reduceDIte]; exact measurable_const

private lemma measurePreserving_girgTorusCenterEquiv (d : ℕ) {k : ℕ} (hk₀ : 0 < k) :
    MeasurePreserving (girgTorusCenterEquiv (d := d) hk₀)
      ((volume : Measure (UnitAddTorus (Fin d))).prod
        (Measure.pi fun _ : {i : Fin k // 0 < i.1} ↦ (volume : Measure (UnitAddTorus (Fin d)))))
      (Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d)))) := by
  let _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  let μT : Measure (UnitAddTorus (Fin d)) := volume
  let i₀ : Fin k := Fin.mk 0 hk₀
  have hmeas : Measurable (girgTorusCenterEquiv (d := d) hk₀) := Measurable.of_eval fun i ↦
    measurable_fst.add ((measurable_girgTorusExtendPos i).comp measurable_snd)
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs),
    Measure.prod_apply ((MeasurableSet.univ_pi hs).preimage hmeas)]
  have hfib : ∀ x₀ : UnitAddTorus (Fin d),
      (Measure.pi fun _ : {i : Fin k // 0 < i.1} ↦ μT)
        (Prod.mk x₀ ⁻¹' (girgTorusCenterEquiv (d := d) hk₀ ⁻¹' Set.univ.pi s)) =
        (s i₀).indicator (fun _ ↦ ∏ i : {i : Fin k // 0 < i.1}, μT (s i.1)) x₀ := fun x₀ ↦ by
    by_cases hx₀ : x₀ ∈ s i₀
    · have hpre : Prod.mk x₀ ⁻¹' (girgTorusCenterEquiv (d := d) hk₀ ⁻¹' Set.univ.pi s) =
          Set.univ.pi fun i : {i : Fin k // 0 < i.1} ↦ (x₀ + ·) ⁻¹' (s i.1) := by
        ext u; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const,
          girgTorusCenterEquiv, Equiv.coe_fn_mk]
        refine ⟨fun h i ↦ by simpa [girgTorusExtendPos, i.2] using h i.1, fun h i ↦ ?_⟩
        by_cases hi : 0 < i.1
        · simpa [girgTorusExtendPos, hi] using h ⟨i, hi⟩
        · have hi0 : i = i₀ := Fin.ext (Nat.eq_zero_of_not_pos hi)
          subst hi0; simpa [girgTorusExtendPos, i₀] using hx₀
      rw [hpre, Set.indicator_of_mem hx₀, Measure.pi_pi]
      exact Finset.prod_congr rfl fun i _ ↦
        (measurePreserving_add_left μT x₀).measure_preimage (hs i.1).nullMeasurableSet
    · rw [show Prod.mk x₀ ⁻¹' (girgTorusCenterEquiv (d := d) hk₀ ⁻¹' Set.univ.pi s) = ∅ by
          ext u; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const,
            Set.mem_empty_iff_false, iff_false]
          exact fun h ↦ hx₀ (by simpa [girgTorusCenterEquiv, girgTorusExtendPos, i₀] using h i₀),
        Set.indicator_of_notMem hx₀, measure_empty]
  refine (lintegral_congr hfib).trans ?_
  rw [lintegral_indicator (hs i₀), setLIntegral_const,
    Fintype.prod_eq_mul_prod_subtype_ne (fun i : Fin k ↦ μT (s i)) i₀, mul_comm]
  congr 1
  exact Fintype.prod_equiv
    ({ toFun := fun i ↦ ⟨i.1, fun hEq ↦ by have := i.2; rw [hEq] at this; simp [i₀] at this⟩
       invFun := fun j ↦ ⟨j.1, Nat.pos_of_ne_zero fun h0 ↦ j.2 (Fin.ext h0)⟩
       left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
      {i : Fin k // 0 < i.1} ≃ {i : Fin k // i ≠ i₀})
    (fun i ↦ μT (s i.1)) (fun j ↦ μT (s j.1)) fun _ ↦ rfl

private def girgTorusBox (d k : ℕ) : Set (GirgGPosSpace d k) :=
  {v | ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d), v i h ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)}

private def girgEmbedPos {d k : ℕ} (v : GirgGPosSpace d k)
    (i : {i : Fin k // 0 < i.1}) : UnitAddTorus (Fin d) :=
  fun h ↦ ((v i h : ℝ) : UnitAddCircle)

private lemma measurable_girgEmbedPos (d k : ℕ) : Measurable (girgEmbedPos (d := d) (k := k)) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun h ↦
    (AddCircle.measurable_mk' (a := (1 : ℝ))).comp
      ((measurable_pi_apply h).comp (measurable_pi_apply i))

private lemma map_restrict_girgTorusBox_girgEmbedPos (d k : ℕ) :
    ((Measure.pi fun _ : {i : Fin k // 0 < i.1} ↦ (volume : Measure (Fin d → ℝ))).restrict
      (girgTorusBox d k)).map girgEmbedPos =
      Measure.pi fun _ : {i : Fin k // 0 < i.1} ↦ (volume : Measure (UnitAddTorus (Fin d))) := by
  let Box1 : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_girgEmbedPos d k) (MeasurableSet.univ_pi hs),
    show girgTorusBox d k = Set.univ.pi fun _ : {i : Fin k // 0 < i.1} ↦ Box1 by
      ext v; simp [girgTorusBox, Box1, Set.mem_pi], Measure.restrict_pi_pi]
  let f1 : (Fin d → ℝ) → UnitAddTorus (Fin d) := fun y h ↦ ((y h : ℝ) : UnitAddCircle)
  have hf1 : Measurable f1 := Measurable.of_eval fun h ↦
    (AddCircle.measurable_mk' (a := (1 : ℝ))).comp (measurable_pi_apply h)
  rw [show girgEmbedPos ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun i : {i : Fin k // 0 < i.1} ↦ f1 ⁻¹' (s i) from rfl, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h1d := UnitAddTorus.lintegral_preimage ((s i).indicator (fun _ ↦ (1 : ℝ≥0∞)))
    (fun _ : Fin d ↦ (-1 / 2 : ℝ))
  rw [lintegral_indicator (hs i), setLIntegral_one,
    show {x : Fin d → ℝ | ∀ h : Fin d, x h ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} = Box1 by
      ext x; simp [Box1, Set.mem_pi]; norm_num] at h1d
  have h1d' : (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) (s i) =
      ∫⁻ x in Box1, (s i).indicator (fun _ ↦ 1) (f1 x) := h1d
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, h1d',
    ← setLIntegral_one (μ := volume.restrict Box1) (s := f1 ⁻¹' s i),
    ← lintegral_indicator (μ := volume.restrict Box1) ((hs i).preimage hf1)]
  rfl

private lemma finrank_girgGPosSpace (d k : ℕ) :
    Module.finrank ℝ (GirgGPosSpace d k) = (k - 1) * d := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  cases k with
  | zero => exact @Fintype.card_eq_zero _ _ ⟨fun i ↦ i.1.elim0⟩
  | succ m =>
    have hequiv : Fin m ≃ {i : Fin (m + 1) // 0 < i.1} :=
      { toFun := fun j ↦ ⟨j.succ, Fin.succ_pos j⟩
        invFun := fun i ↦ i.1.pred (Fin.pos_iff_ne_zero.mp i.2)
        left_inv := fun j ↦ Fin.pred_succ j
        right_inv := fun i ↦ Subtype.ext (Fin.succ_pred i.1 (Fin.pos_iff_ne_zero.mp i.2)) }
    simpa using (Fintype.card_congr hequiv).symm

private lemma integral_girgGPosSpace_comp_inv_smul {d k : ℕ} {s : ℝ} (hs : 0 < s)
    (f : GirgGPosSpace d k → ℝ) :
    ∫ z : GirgGPosSpace d k, f (s⁻¹ • z)
        ∂(Measure.pi fun _ : {i : Fin k // 0 < i.1} ↦ (volume : Measure (Fin d → ℝ))) =
      s ^ ((k - 1) * d) *
        ∫ v : GirgGPosSpace d k, f v
          ∂(Measure.pi fun _ : {i : Fin k // 0 < i.1} ↦ (volume : Measure (Fin d → ℝ))) := by
  rw [← volume_pi,
    Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (GirgGPosSpace d k))) f hs.le,
    finrank_girgGPosSpace, smul_eq_mul]

private lemma unitAddCircle_norm_coe_eq_abs {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    ‖(t : UnitAddCircle)‖ = |t| := by
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [show ‖(t : UnitAddCircle)‖ = ‖(t : UnitAddCircle) - ((0 : ℝ) : UnitAddCircle)‖ by simp,
      unitAddCircle_norm_sub_eq_min ⟨ht0, ht.2.trans (by norm_num)⟩ ⟨le_rfl, zero_le_one⟩,
      sub_zero, abs_of_nonneg ht0, min_eq_left (by linarith [ht.2])]
  · have hnt : -t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.1]⟩
    rw [← norm_neg, ← QuotientAddGroup.mk_neg,
      show ‖((-t : ℝ) : UnitAddCircle)‖ =
        ‖((-t : ℝ) : UnitAddCircle) - ((0 : ℝ) : UnitAddCircle)‖ by simp,
      unitAddCircle_norm_sub_eq_min hnt ⟨le_rfl, zero_le_one⟩,
      sub_zero, abs_of_nonneg hnt.1, min_eq_left (by linarith [ht.1]), abs_of_neg ht0]

private lemma norm_girgTorusExtendPos_sub_eq {d k : ℕ} (hd : 0 < d) {v : GirgGPosSpace d k}
    (hv : ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d), |v i h| ≤ 1 / 4) (p₁ p₂ : Fin k) :
    ‖girgTorusExtendPos (girgEmbedPos v) p₁ - girgTorusExtendPos (girgEmbedPos v) p₂‖ =
      ‖girgGExtendPos v p₁ - girgGExtendPos v p₂‖ := by
  have hcoord : ∀ (i : Fin k) (h : Fin d),
      girgTorusExtendPos (girgEmbedPos v) i h = ((girgGExtendPos v i h : ℝ) : UnitAddCircle) ∧
        |girgGExtendPos v i h| ≤ 1 / 4 := fun i h ↦ by
    by_cases hi : 0 < i.1
    · exact ⟨by simp [girgTorusExtendPos, girgEmbedPos, hi],
        by rw [girgGExtendPos_pos v hi]; exact hv ⟨i, hi⟩ h⟩
    · exact ⟨by simp [girgTorusExtendPos, girgGExtendPos_def, hi],
        by simp [girgGExtendPos_def, hi]⟩
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨Fin.mk 0 hd, Finset.mem_univ _⟩
  rw [unitAddTorus_norm_sub_eq_sup' hd, Pi.norm_def, ← Finset.sup'_eq_sup hne,
    Finset.apply_sup'_eq_sup'_comp hne
      (f := fun h : Fin d ↦ ‖(girgGExtendPos v p₁ - girgGExtendPos v p₂) h‖₊)
      (g := ((↑) : ℝ≥0 → ℝ)) (fun _ _ ↦ NNReal.coe_max _ _)]
  refine Finset.sup'_congr hne rfl fun h _ ↦ ?_
  simp only [Function.comp_def, coe_nnNorm, Pi.sub_apply, Real.norm_eq_abs]
  rw [(hcoord p₁ h).1, (hcoord p₂ h).1, ← QuotientAddGroup.mk_sub]
  exact unitAddCircle_norm_coe_eq_abs
    ⟨by linarith [neg_abs_le (girgGExtendPos v p₁ h), abs_le.mp (hcoord p₁ h).2,
        abs_le.mp (hcoord p₂ h).2],
      by linarith [abs_le.mp (hcoord p₁ h).2, abs_le.mp (hcoord p₂ h).2]⟩

private lemma girgConnProb_scale_rpow {d : ℕ} (γ : ℝ) {s : ℝ} (hs : 0 < s) (w₁ w₂ r : ℝ) :
    girgConnProb d γ (s ^ d) w₁ w₂ (s⁻¹ * r) = girgConnProb d γ 1 w₁ w₂ r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [girgConnProb_def]
  · have hsr : s⁻¹ * r ≠ 0 := mul_ne_zero (inv_ne_zero hs.ne') hr
    rw [girgConnProb_def, girgConnProb_def, ite_eq_right_iff.mpr (fun h ↦ (hsr h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hr h).elim), max_eq_left (pow_nonneg hs.le d),
      max_eq_left zero_le_one, abs_mul, abs_of_pos (inv_pos.mpr hs), mul_pow, inv_pow,
      ← mul_assoc, mul_inv_cancel₀ (pow_pos hs d).ne', one_mul]

/-! ### 3. Geometric Rescaled First-Moment Limits -/

private lemma measurableSet_girgGPos_box {d k : ℕ} (a b : ℝ) :
    MeasurableSet {v : GirgGPosSpace d k |
      ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d), |v i h| ∈ Set.Icc a b} := by
  rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun i ↦ ?_
  rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun h ↦
    measurableSet_Icc.preimage (continuous_abs.measurable.comp
      ((measurable_pi_apply h).comp (measurable_pi_apply i)))

private lemma integral_girgTupleCliqueCount_prod_eq {d : ℕ} {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ : 1 < τ) {k : ℕ} (n : ℕ) {X : Set (Fin k → UnitAddTorus (Fin d))}
    (hX : MeasurableSet X) :
    (∫ ω, girgTupleCliqueCount (Set.univ ×ˢ X) ω ∂girgMeasure d w₀ τ γ n) / (n : ℝ) =
      (n.choose k : ℝ) * (((τ - 1) * w₀ ^ (τ - 1)) ^ k *
        ∫ w : Fin k → ℝ, (∏ i : Fin k, (w i) ^ (-τ)) *
          ∫ x in X, ∏ p ∈ girgOffDiagPairs k,
            girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (w p.1) (w p.2) ‖x p.1 - x p.2‖
            ∂(Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d))))
          ∂(Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀))) / (n : ℝ) := by
  let P_w : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ paretoMeasure w₀ (τ - 1)
  let P_x : Measure (Fin k → UnitAddTorus (Fin d)) :=
    Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d)))
  let _ := isProbabilityMeasure_paretoMeasure hw₀ (sub_pos.mpr hτ)
  let _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  let _ := isProbabilityMeasure_girgAttrMeasure (d := d) hw₀ hτ k
  let cP : ℝ := (τ - 1) * w₀ ^ (τ - 1)
  have hF_int : Integrable (fun wx : GirgAttrSpace d k ↦ ∏ p ∈ girgOffDiagPairs k,
      girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (wx.1 p.1) (wx.1 p.2) ‖wx.2 p.1 - wx.2 p.2‖)
      (P_w.prod P_x) :=
    Integrable.of_bound
      (measurable_girgTupleProd γ ((n : ℝ) * girgMean w₀ τ)).aestronglyMeasurable 1
      (ae_of_all _ fun wx ↦ by
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ girgConnProb_nonneg ..)]
        exact Finset.prod_le_one₀ (fun _ _ ↦ girgConnProb_nonneg ..)
          fun _ _ ↦ girgConnProb_le_one ..)
  have hρ_meas : Measurable (fun w : Fin k → ℝ ↦ cP ^ k * ∏ i : Fin k, (w i) ^ (-τ)) :=
    measurable_const.mul
      (Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i).pow_const (-τ))
  have hρ_nn : 0 ≤ᵐ[Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀)]
      fun w : Fin k → ℝ ↦ cP ^ k * ∏ i : Fin k, (w i) ^ (-τ) :=
    (ae_forall_gt_pi_Ioi_torus w₀ k).mono fun w hw ↦
      mul_nonneg (pow_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hw₀.le _)) k)
        (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hw₀.trans (hw i)).le _)
  rw [integral_girgTupleCliqueCount hw₀ hτ γ (MeasurableSet.univ.prod hX), girgAttrMeasure_def]
  change ((n.choose k : ℝ) * ∫ wx in Set.univ ×ˢ X,
    (∏ p ∈ girgOffDiagPairs k,
      girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (wx.1 p.1) (wx.1 p.2) ‖wx.2 p.1 - wx.2 p.2‖)
    ∂(P_w.prod P_x)) / (n : ℝ) = _
  rw [setIntegral_prod _ hF_int.integrableOn, setIntegral_univ]
  dsimp only [P_w]
  rw [pi_paretoMeasure_eq_withDensity hw₀ hτ k,
    TauCeti.Probability.integral_withDensity_ofReal hρ_meas.aemeasurable hρ_nn]
  simp_rw [smul_eq_mul, mul_assoc]; rw [integral_const_mul]

private lemma integral_girgTupleCliqueCount_inner_div_eq {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ}
    (hw₀ : 0 < w₀) (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk : (k : ℝ) < 2 / (3 - τ)) {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hb : b ≤ 1 / 4) :
    let s : ℝ := (girgMean w₀ τ * (n : ℝ)) ^ (1 / (d : ℝ))
    let XBox : Set (Fin k → UnitAddTorus (Fin d)) :=
      {x | ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d), ‖x i.1 h - x ⟨0, hk₁⟩ h‖ ∈ Set.Icc a b}
    let ZBox : Set ((Fin k → ℝ) × GirgGPosSpace d k) :=
      {wz | ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d), |wz.2 i h| ∈ Set.Icc (s * a) (s * b)}
    (∫ ω, girgTupleCliqueCount (Set.univ ×ˢ XBox) ω ∂girgMeasure d w₀ τ γ n) / (n : ℝ) =
      ((n.choose k : ℝ) / ((n : ℝ) ^ k / (k.factorial : ℝ))) * girgGPrefactor w₀ τ k *
        ∫ wz in ZBox, girgGIntegrand d τ γ k wz ∂girgGMeasure d w₀ k := by
  intro s XBox ZBox
  have hτ₁ : 1 < τ := by linarith
  have hμ : 0 < girgMean w₀ τ := girgMean_pos hw₀ hτ₂
  have hμn : 0 < girgMean w₀ τ * (n : ℝ) := mul_pos hμ (Nat.cast_pos.mpr hn)
  have hs : 0 < s := Real.rpow_pos_of_pos hμn _
  have hs_pow_d : s ^ d = (n : ℝ) * girgMean w₀ τ := by
    dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hμn.le,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one, mul_comm]
  have hs_pow_kd : s ^ ((k - 1) * d) = (girgMean w₀ τ * (n : ℝ)) ^ (k - 1) := by
    rw [mul_comm (k - 1) d, pow_mul, hs_pow_d, mul_comm]
  let P_x : Measure (Fin k → UnitAddTorus (Fin d)) :=
    Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d)))
  let μU : Measure ({i : Fin k // 0 < i.1} → UnitAddTorus (Fin d)) :=
    Measure.pi fun _ ↦ (volume : Measure (UnitAddTorus (Fin d)))
  let νW : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀)
  let μV : Measure (GirgGPosSpace d k) :=
    Measure.pi fun _ : {i : Fin k // 0 < i.1} ↦ (volume : Measure (Fin d → ℝ))
  let _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  have hXBox : MeasurableSet XBox := by
    rw [show XBox = ⋂ (i : {i : Fin k // 0 < i.1}) (h : Fin d),
        (fun x : Fin k → UnitAddTorus (Fin d) ↦ dist (x i.1 h) (x ⟨0, hk₁⟩ h)) ⁻¹'
          Set.Icc a b by ext x; simp [XBox, dist_eq_norm]]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun h ↦
      measurableSet_Icc.preimage (continuous_dist.measurable.comp
        (((measurable_pi_apply h).comp (measurable_pi_apply i.1)).prodMk
          ((measurable_pi_apply h).comp (measurable_pi_apply (⟨0, hk₁⟩ : Fin k)))))
  let S_U : Set ({i : Fin k // 0 < i.1} → UnitAddTorus (Fin d)) :=
    {u | ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d), ‖u i h‖ ∈ Set.Icc a b}
  have hSU : MeasurableSet S_U := by
    rw [show S_U = ⋂ (i : {i : Fin k // 0 < i.1}) (h : Fin d),
        (fun u : {i : Fin k // 0 < i.1} → UnitAddTorus (Fin d) ↦ ‖u i h‖) ⁻¹' Set.Icc a b
      by ext u; simp [S_U]]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun h ↦
      measurableSet_Icc.preimage (continuous_norm.measurable.comp
        ((measurable_pi_apply h).comp (measurable_pi_apply i)))
  let VBox : Set (GirgGPosSpace d k) :=
    {v | ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d), |v i h| ∈ Set.Icc a b}
  let ZPos : Set (GirgGPosSpace d k) :=
    {z | ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d), |z i h| ∈ Set.Icc (s * a) (s * b)}
  have hVBox : MeasurableSet VBox := measurableSet_girgGPos_box a b
  have hZPos : MeasurableSet ZPos := measurableSet_girgGPos_box (s * a) (s * b)
  have hpre_XBox : girgTorusCenterEquiv (d := d) hk₁ ⁻¹' XBox = Set.univ ×ˢ S_U := by
    ext ⟨x₀, u⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, XBox, S_U,
      Set.mem_ofPred_eq, girgTorusCenterEquiv, Equiv.coe_fn_mk]
    refine forall_congr' fun i ↦ forall_congr' fun h ↦ ?_
    have hi0 : ¬ (0 < (⟨0, hk₁⟩ : Fin k).1) := Nat.not_lt_zero 0
    simp only [Pi.add_apply, girgTorusExtendPos, i.2, ↓reduceDIte, hi0, Pi.zero_apply,
      add_zero, add_sub_cancel_left]
  have hpre_VBox : girgEmbedPos ⁻¹' S_U ∩ girgTorusBox d k = VBox := by
    ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, S_U, VBox, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hu, hv⟩ i h ↦ ?_, fun hv ↦ ⟨fun i h ↦ ?_, fun i h ↦ ?_⟩⟩
    · simpa only [girgEmbedPos, unitAddCircle_norm_coe_eq_abs
        (⟨(hv i h).1.le, (hv i h).2⟩ : v i h ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))] using hu i h
    · have habs := abs_le.mp ((hv i h).2.trans hb)
      simpa only [girgEmbedPos, unitAddCircle_norm_coe_eq_abs
        (⟨by linarith, by linarith⟩ : v i h ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))] using hv i h
    · have habs := abs_le.mp ((hv i h).2.trans hb)
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  let G_x : (Fin k → ℝ) → (Fin k → UnitAddTorus (Fin d)) → ℝ := fun w x ↦ ∏ p ∈ girgOffDiagPairs k,
    girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (w p.1) (w p.2) ‖x p.1 - x p.2‖
  let G_u : (Fin k → ℝ) → ({i : Fin k // 0 < i.1} → UnitAddTorus (Fin d)) → ℝ := fun w u ↦
    ∏ p ∈ girgOffDiagPairs k, girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (w p.1) (w p.2)
      ‖girgTorusExtendPos u p.1 - girgTorusExtendPos u p.2‖
  let G_v : (Fin k → ℝ) → GirgGPosSpace d k → ℝ := fun w v ↦ ∏ p ∈ girgOffDiagPairs k,
    girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (w p.1) (w p.2)
      ‖girgGExtendPos v p.1 - girgGExtendPos v p.2‖
  let G_1 : (Fin k → ℝ) → GirgGPosSpace d k → ℝ := fun w z ↦ ∏ p ∈ girgOffDiagPairs k,
    girgConnProb d γ 1 (w p.1) (w p.2) ‖girgGExtendPos z p.1 - girgGExtendPos z p.2‖
  have hGu_meas : ∀ w : Fin k → ℝ, Measurable (G_u w) := fun w ↦
    Finset.measurable_prod _ fun p _ ↦ by
      simp_rw [← dist_eq_norm]
      exact (measurable_girgConnProb d γ ((n : ℝ) * girgMean w₀ τ)).comp
        (measurable_const.prodMk (measurable_const.prodMk (continuous_dist.measurable.comp
          ((measurable_girgTorusExtendPos p.1).prodMk (measurable_girgTorusExtendPos p.2)))))
  have hG_inner : ∀ w : Fin k → ℝ, (∫ x in XBox, G_x w x ∂P_x) =
      ((girgMean w₀ τ * (n : ℝ)) ^ (k - 1))⁻¹ * ∫ z in ZPos, G_1 w z ∂μV := fun w ↦ by
    have hmp_e := measurePreserving_girgTorusCenterEquiv d hk₁
    have hInt_prod : IntegrableOn (fun q : UnitAddTorus (Fin d) ×
        ({i : Fin k // 0 < i.1} → UnitAddTorus (Fin d)) ↦ G_u w q.2)
        (Set.univ ×ˢ S_U) ((volume : Measure (UnitAddTorus (Fin d))).prod μU) :=
      (Integrable.of_bound ((hGu_meas w).comp measurable_snd).aestronglyMeasurable 1
        (ae_of_all _ fun q ↦ by
          change ‖G_u w q.2‖ ≤ 1; dsimp only [G_u]
          rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ girgConnProb_nonneg ..)]
          exact Finset.prod_le_one₀ (fun _ _ ↦ girgConnProb_nonneg ..)
            fun _ _ ↦ girgConnProb_le_one ..)).integrableOn
    have hGx_eq : ∀ q, G_x w (girgTorusCenterEquiv (d := d) hk₁ q) = G_u w q.2 := fun q ↦
      Finset.prod_congr rfl fun p _ ↦ by
        rw [show girgTorusCenterEquiv (d := d) hk₁ q p.1 -
            girgTorusCenterEquiv (d := d) hk₁ q p.2 =
            girgTorusExtendPos q.2 p.1 - girgTorusExtendPos q.2 p.2 by
          dsimp only [girgTorusCenterEquiv, Equiv.coe_fn_mk]; abel]
    have hstep_e : (∫ x in XBox, G_x w x ∂P_x) = ∫ u in S_U, G_u w u ∂μU := by
      dsimp only [P_x]
      rw [← hmp_e.map_eq, setIntegral_map hXBox (hmp_e.map_eq ▸
        ((measurable_girgTupleProd (d := d) (k := k) γ ((n : ℝ) * girgMean w₀ τ)).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        hmp_e.measurable.aemeasurable, hpre_XBox]
      simp_rw [hGx_eq]; rw [setIntegral_prod _ hInt_prod, setIntegral_univ]
      dsimp only; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hstep_box : (∫ u in S_U, G_u w u ∂μU) = ∫ v in VBox, G_v w v ∂μV := by
      dsimp only [μU]
      rw [← map_restrict_girgTorusBox_girgEmbedPos d k,
        setIntegral_map hSU ((map_restrict_girgTorusBox_girgEmbedPos d k).symm ▸
          (hGu_meas w).aestronglyMeasurable) (measurable_girgEmbedPos d k).aemeasurable,
        Measure.restrict_restrict (hSU.preimage (measurable_girgEmbedPos d k)), hpre_VBox]
      refine setIntegral_congr_fun hVBox fun v hv ↦ Finset.prod_congr rfl fun p _ ↦ ?_
      rw [norm_girgTorusExtendPos_sub_eq hd (fun i h ↦ (hv i h).2.trans hb) p.1 p.2]
    have hInd_smul : ∀ z : GirgGPosSpace d k,
        VBox.indicator (G_v w) (s⁻¹ • z) = ZPos.indicator (G_1 w) z := fun z ↦ by
      have hmem : s⁻¹ • z ∈ VBox ↔ z ∈ ZPos := by
        simp only [VBox, ZPos, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hs), Set.mem_Icc]
        refine forall_congr' fun i ↦ forall_congr' fun h ↦ and_congr ?_ ?_ <;>
          rw [← mul_le_mul_iff_of_pos_left hs, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
      by_cases hz : z ∈ ZPos
      · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        have hext : ∀ i : Fin k, girgGExtendPos (s⁻¹ • z) i = s⁻¹ • girgGExtendPos z i :=
          fun i ↦ by by_cases hi : 0 < i.1 <;> simp [girgGExtendPos_def, hi]
        rw [hext, hext, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le,
          ← hs_pow_d, girgConnProb_scale_rpow γ hs]
      · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]
    have hcomp := integral_girgGPosSpace_comp_inv_smul hs (VBox.indicator (G_v w))
    simp_rw [hInd_smul] at hcomp
    rw [hstep_e, hstep_box, ← integral_indicator hVBox, ← integral_indicator hZPos]
    dsimp only [μV]
    rw [hcomp, hs_pow_kd, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (k - 1) hμn.ne'), one_mul]
  have hfold : (∫ w : Fin k → ℝ, (∏ i : Fin k, (w i) ^ (-τ)) * ∫ z in ZPos, G_1 w z ∂μV ∂νW) =
      ∫ wz in ZBox, girgGIntegrand d τ γ k wz ∂girgGMeasure d w₀ k := by
    simp_rw [fun w : Fin k → ℝ ↦ show (∏ i : Fin k, (w i) ^ (-τ)) * ∫ z in ZPos, G_1 w z ∂μV =
        ∫ z in ZPos, girgGIntegrand d τ γ k (w, z) ∂μV by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ (girgGIntegrand_def d τ γ k (w, z)).symm)]
    rw [← setIntegral_univ (μ := νW), ← setIntegral_prod (girgGIntegrand d τ γ k)
        (by rw [← girgGMeasure_def]
            exact (integrable_girgGIntegrand hd hw₀ hτ₂ hτ₃ hγ hk₁ hk).integrableOn),
      ← girgGMeasure_def, show Set.univ ×ˢ ZPos = ZBox by ext ⟨w, z⟩; simp [ZBox, ZPos]]
  rw [integral_girgTupleCliqueCount_prod_eq hw₀ hτ₁ n hXBox]
  dsimp only [G_x, P_x] at hG_inner
  simp_rw [hG_inner, mul_left_comm]
  rw [integral_const_mul, hfold, ← girgG_prefactor_mul_eq hw₀ hτ₂ hn hk₁]; ring

/-- Rescaled expected $W^{\mathrm{G}}(\varepsilon)$-clique count limit in the geometric regime
$1 \le k < 2 / (3 - \tau)$: for every $\varepsilon > 0$,
$\mathbb{E}[N(\mathcal{K}_k, W^{\mathrm{G}}(\varepsilon))] / n \to
\frac{((\tau - 1) w_0^{\tau - 1})^k}{\mu^{k - 1} k!} J^{\mathrm{G}}(\varepsilon)$. -/
theorem integral_girgWGCliqueCount_div_tendsto {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk : (k : ℝ) < 2 / (3 - τ)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (∫ ω, girgWGCliqueCount d w₀ τ n k ε ω ∂girgMeasure d w₀ τ γ n) / (n : ℝ))
      Filter.atTop (nhds (girgGPrefactor w₀ τ k * girgJGTrunc d w₀ τ γ k ε)) := by
  have hμ : 0 < girgMean w₀ τ := girgMean_pos hw₀ hτ₂
  have hbound_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ (girgMean w₀ τ * (n : ℝ)) ^ (-(1 / (d : ℝ))) / ε) Filter.atTop (nhds 0) := by
    simpa only [zero_div, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (by positivity : 0 < 1 / (d : ℝ))).comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hμ)).div_const ε
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ n ∧ (girgMean w₀ τ * (n : ℝ)) ^ (-(1 / (d : ℝ))) / ε ≤ 1 / 4 :=
    (eventually_ge_atTop (1 : ℕ)).and
      (((tendsto_order.mp hbound_tendsto).2 (1 / 4) (by norm_num)).mono fun _ h ↦ h.le)
  have h_lim := ((Real.tendsto_choose_div_pow_div_factorial k).mul_const
    (girgGPrefactor w₀ τ k)).mul_const (girgJGTrunc d w₀ τ γ k ε)
  rw [one_mul] at h_lim; refine h_lim.congr' ?_
  filter_upwards [hev] with n ⟨hn, hbn⟩
  set s : ℝ := (girgMean w₀ τ * (n : ℝ)) ^ (1 / (d : ℝ))
  have hs : 0 < s := Real.rpow_pos_of_pos (mul_pos hμ (Nat.cast_pos.mpr hn)) _
  have hs_inv : s⁻¹ = (girgMean w₀ τ * (n : ℝ)) ^ (-(1 / (d : ℝ))) := by
    dsimp only [s]; rw [Real.rpow_neg (mul_pos hμ (Nat.cast_pos.mpr hn)).le]
  let XBox : Set (Fin k → UnitAddTorus (Fin d)) :=
    {x | ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d),
      ‖x i.1 h - x ⟨0, hk₁⟩ h‖ ∈ Set.Icc (ε * s⁻¹) (s⁻¹ / ε)}
  rw [show (girgWGCliqueCount d w₀ τ n k ε : GirgSampleSpace d n → ℝ) =
      girgTupleCliqueCount (Set.univ ×ˢ XBox) from funext fun ω ↦ by
        rw [girgWGCliqueCount_def]; congr 1; ext ⟨w, x⟩
        simp [girgWGTupleSet_def, girgScaleInterval_def, XBox, hs_inv],
    integral_girgTupleCliqueCount_inner_div_eq hd hw₀ hτ₂ hτ₃ hγ hk₁ hk hn (hs_inv.symm ▸ hbn),
    show {wz : (Fin k → ℝ) × GirgGPosSpace d k | ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d),
        |wz.2 i h| ∈ Set.Icc (s * (ε * s⁻¹)) (s * (s⁻¹ / ε))} = girgGTruncSet d k ε by
      ext wz; simp only [Set.mem_ofPred_eq, mem_girgGTruncSet, Set.mem_Icc]
      rw [show s * (ε * s⁻¹) = ε by field_simp [hs.ne'],
        show s * (s⁻¹ / ε) = 1 / ε by field_simp [hs.ne', hε.ne']], girgJGTrunc_def]

/-- Rescaled expected total $k$-clique count limit in the geometric regime
$1 \le k < 2 / (3 - \tau)$:
$\mathbb{E}[N(\mathcal{K}_k)] / n \to
\frac{((\tau - 1) w_0^{\tau - 1})^k}{\mu^{k - 1} k!} J^{\mathrm{G}}$. -/
theorem integral_girgCliqueCount_g_div_tendsto {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk : (k : ℝ) < 2 / (3 - τ)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (∫ ω, girgCliqueCount k ω ∂girgMeasure d w₀ τ γ n) / (n : ℝ))
      Filter.atTop (nhds (girgGPrefactor w₀ τ k * girgJG d w₀ τ γ k)) := by
  have hτ₁ : 1 < τ := by linarith
  have hμ : 0 < girgMean w₀ τ := girgMean_pos hw₀ hτ₂
  have hint_g := integrable_girgGIntegrand hd hw₀ hτ₂ hτ₃ hγ hk₁ hk
  let S_in : Set (GirgAttrSpace d k) := Set.univ ×ˢ girgTorusInnerSet d k hk₁
  let S_out : Set (GirgAttrSpace d k) := Set.univ ×ˢ girgTorusOuterSet d k hk₁
  have hSin_meas : MeasurableSet S_in :=
    MeasurableSet.univ.prod (measurableSet_girgTorusInnerSet d k hk₁)
  have hSout_meas : MeasurableSet S_out :=
    MeasurableSet.univ.prod (measurableSet_girgTorusOuterSet d k hk₁)
  have hSout_compl : S_inᶜ = S_out := by ext ⟨w, x⟩; simp [S_in, S_out, girgTorusOuterSet_def]
  have hInner_eq : girgTorusInnerSet d k hk₁ =
      {x : Fin k → UnitAddTorus (Fin d) | ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d),
        ‖x i.1 h - x ⟨0, hk₁⟩ h‖ ∈ Set.Icc 0 (1 / 4)} := by
    ext x; simp only [girgTorusInnerSet_def, Set.mem_ofPred_eq, Set.mem_Icc, norm_nonneg, true_and]
    refine ⟨fun hx i h ↦ ?_, fun hx i ↦ ?_⟩
    · have hxi := hx i.1; rw [unitAddTorus_norm_sub_eq_sup' hd] at hxi
      exact (Finset.le_sup' (fun j : Fin d ↦ ‖x i.1 j - x ⟨0, hk₁⟩ j‖)
        (Finset.mem_univ h)).trans hxi
    · by_cases hi : 0 < i.1
      · rw [unitAddTorus_norm_sub_eq_sup' hd]; exact Finset.sup'_le _ _ fun h _ ↦ hx ⟨i, hi⟩ h
      · have hi0 : i = ⟨0, hk₁⟩ := Fin.ext (Nat.eq_zero_of_not_pos hi); subst hi0; norm_num
  let B : ℕ → Set ((Fin k → ℝ) × GirgGPosSpace d k) := fun n ↦
    {wz | ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d),
      |wz.2 i h| ∈ Set.Icc 0 ((girgMean w₀ τ * (n : ℝ)) ^ (1 / (d : ℝ)) * (1 / 4))}
  have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦
    (measurableSet_girgGPos_box 0 ((girgMean w₀ τ * (n : ℝ)) ^ (1 / (d : ℝ)) * (1 / 4))).preimage
      measurable_snd
  have h_lim_B : Filter.Tendsto
      (fun n : ℕ ↦ ∫ wz in B n, girgGIntegrand d τ γ k wz ∂girgGMeasure d w₀ k)
      Filter.atTop (nhds (girgJG d w₀ τ γ k)) := by
    rw [show (fun n : ℕ ↦ ∫ wz in B n, girgGIntegrand d τ γ k wz ∂girgGMeasure d w₀ k) =
        fun n ↦ ∫ wz, (B n).indicator (girgGIntegrand d τ γ k) wz ∂girgGMeasure d w₀ k from
      funext fun n ↦ (integral_indicator (hB_meas n)).symm, girgJG_def]
    refine tendsto_integral_of_dominated_convergence (fun wz ↦ ‖girgGIntegrand d τ γ k wz‖)
      (fun n ↦ (measurable_girgGIntegrand d τ γ k).aestronglyMeasurable.indicator (hB_meas n))
      hint_g.norm (fun n ↦ ae_of_all _ fun wz ↦ norm_indicator_le_norm_self _ _) ?_
    have hs_tendsto := ((tendsto_rpow_atTop (by positivity : 0 < 1 / (d : ℝ))).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hμ)).atTop_mul_const
        (by norm_num : (0 : ℝ) < 1 / 4)
    refine ae_of_all _ fun wz ↦ tendsto_const_nhds.congr' ?_
    have hev_wz : ∀ᶠ n : ℕ in Filter.atTop, wz ∈ B n := by
      dsimp only [B, Set.mem_ofPred_eq]
      exact Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun h ↦
        (hs_tendsto.eventually_ge_atTop |wz.2 i h|).mono fun _ hn ↦ ⟨abs_nonneg _, hn⟩
    exact hev_wz.mono fun _ hn ↦ (Set.indicator_of_mem hn _).symm
  have h_inner_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ (∫ ω, girgTupleCliqueCount S_in ω ∂girgMeasure d w₀ τ γ n) / (n : ℝ))
      Filter.atTop (nhds (girgGPrefactor w₀ τ k * girgJG d w₀ τ γ k)) := by
    have h_lim := ((Real.tendsto_choose_div_pow_div_factorial k).mul_const
      (girgGPrefactor w₀ τ k)).mul h_lim_B
    rw [one_mul] at h_lim; refine h_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    dsimp only [S_in]
    rw [hInner_eq, integral_girgTupleCliqueCount_inner_div_eq hd hw₀ hτ₂ hτ₃ hγ hk₁ hk hn le_rfl]
    simp only [mul_zero, B]
  have h_outer_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ (∫ ω, girgTupleCliqueCount S_out ω ∂girgMeasure d w₀ τ γ n) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    rcases eq_or_lt_of_le hk₁ with rfl | hk₂
    · have hOuter_empty : girgTorusOuterSet d 1 hk₁ = ∅ := by
        ext x; simp only [girgTorusOuterSet_def, girgTorusInnerSet_def, Set.mem_compl_iff,
          Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        intro i; rw [Subsingleton.elim i ⟨0, hk₁⟩, sub_self, norm_zero]; norm_num
      simp [girgTupleCliqueCount_def, S_out, hOuter_empty]
    · have h_mul_lim := (((Real.tendsto_choose_div_pow_div_factorial k).mul_const
        (girgGPrefactor w₀ τ k))).mul (tendsto_girgTorusOuter_tail hd hw₀ hτ₂ hτ₃ hγ hk₂ hk)
      rw [one_mul, mul_zero] at h_mul_lim; refine h_mul_lim.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [integral_girgTupleCliqueCount_prod_eq hw₀ hτ₁ n
          (measurableSet_girgTorusOuterSet d k hk₁),
        ← girgG_prefactor_mul_eq hw₀ hτ₂ hn hk₁]
      have hμn_ne : ((girgMean w₀ τ * (n : ℝ)) ^ (k - 1)) ≠ 0 :=
        pow_ne_zero _ (mul_pos hμ hn_pos).ne'
      rw [mul_comm (n : ℝ) (girgMean w₀ τ)]; field_simp [hn_pos.ne', hμn_ne]
  have hsum := h_inner_tendsto.add h_outer_tendsto
  rw [add_zero] at hsum; refine hsum.congr fun n ↦ ?_
  let μ_n := girgMeasure d w₀ τ γ n
  let _ := isProbabilityMeasure_girgMeasure (d := d) hw₀ hτ₁ γ n
  rw [show (∫ ω, girgCliqueCount k ω ∂μ_n) =
      (∫ ω, girgTupleCliqueCount S_in ω ∂μ_n) + (∫ ω, girgTupleCliqueCount S_out ω ∂μ_n) by
    rw [show (girgCliqueCount k : GirgSampleSpace d n → ℝ) =
        fun ω ↦ girgTupleCliqueCount S_in ω + girgTupleCliqueCount S_out ω from
        funext fun ω ↦ by rw [girgCliqueCount_eq_add_girgTupleCliqueCount S_in ω, hSout_compl],
      integral_add ((memLp_girgTupleCliqueCount hSin_meas μ_n).integrable one_le_two)
        ((memLp_girgTupleCliqueCount hSout_meas μ_n).integrable one_le_two)], add_div]

/-- Rescaled expected $\overline{W}^{\mathrm{G}}(\varepsilon)$-clique count limit in the
geometric regime $1 \le k < 2 / (3 - \tau)$: for every $\varepsilon > 0$,
$\mathbb{E}[N(\mathcal{K}_k, \overline{W}^{\mathrm{G}}(\varepsilon))] / n \to
\frac{((\tau - 1) w_0^{\tau - 1})^k}{\mu^{k - 1} k!} R^{\mathrm{G}}(\varepsilon)$. -/
theorem integral_girgWGComplCliqueCount_div_tendsto {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ}
    (hw₀ : 0 < w₀) (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk : (k : ℝ) < 2 / (3 - τ)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (∫ ω, girgWGComplCliqueCount d w₀ τ n k ε ω ∂girgMeasure d w₀ τ γ n) / (n : ℝ))
      Filter.atTop (nhds (girgGPrefactor w₀ τ k * girgJGRem d w₀ τ γ k ε)) := by
  have hτ₁ : 1 < τ := by linarith
  have h_sub := (integral_girgCliqueCount_g_div_tendsto hd hw₀ hτ₂ hτ₃ hγ hk₁ hk).sub
    (integral_girgWGCliqueCount_div_tendsto hd hw₀ hτ₂ hτ₃ hγ hk₁ hk hε)
  rw [← mul_sub, girgJG_eq_add_trunc_rem hd hw₀ hτ₂ hτ₃ hγ hk₁ hk ε, add_sub_cancel_left]
    at h_sub
  refine h_sub.congr fun n ↦ ?_
  let μ_n := girgMeasure d w₀ τ γ n
  let _ := isProbabilityMeasure_girgMeasure (d := d) hw₀ hτ₁ γ n
  rw [show (∫ ω, girgCliqueCount k ω ∂μ_n) =
      (∫ ω, girgWGCliqueCount d w₀ τ n k ε ω ∂μ_n) +
        (∫ ω, girgWGComplCliqueCount d w₀ τ n k ε ω ∂μ_n) by
    rw [show (girgCliqueCount k : GirgSampleSpace d n → ℝ) =
        fun ω ↦ girgWGCliqueCount d w₀ τ n k ε ω + girgWGComplCliqueCount d w₀ τ n k ε ω from
        funext (girgCliqueCount_eq_add_girgWG d w₀ τ n k ε),
      integral_add
        ((show girgWGCliqueCount d w₀ τ n k ε = girgTupleCliqueCount (girgWGTupleSet d w₀ τ n k ε)
          from funext (girgWGCliqueCount_def d w₀ τ n k ε)) ▸
          (memLp_girgTupleCliqueCount (measurableSet_girgWGTupleSet d w₀ τ n k ε)
            μ_n).integrable one_le_two)
        ((show girgWGComplCliqueCount d w₀ τ n k ε =
          girgTupleCliqueCount (girgWGTupleSet d w₀ τ n k ε)ᶜ from
          funext (girgWGComplCliqueCount_def d w₀ τ n k ε)) ▸
          (memLp_girgTupleCliqueCount (measurableSet_girgWGTupleSet d w₀ τ n k ε).compl
            μ_n).integrable one_le_two)], add_div, add_sub_cancel_left]

end Papers.arxiv_2106_01875

end

end
