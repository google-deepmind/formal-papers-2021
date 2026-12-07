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

import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2106_01875.IntegralsNG
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Cliques in GIRGs: Torus Wraparound Sets & Large-Weight Tail (`arxiv-2106.01875`)

This module formalizes the torus inner/outer decomposition around the first vertex, the star
marginal outer-slice Lebesgue integral bound on $(\mathbb{T}^d)^k$, Fubini splitting helpers for
Pareto weight integrals, and the large-weight torus wraparound tail estimate
`lintegral_outer_large_le` for `arXiv:2106.01875v3` (*Cliques in geometric inhomogeneous random
graphs*, R. Michielan, C. Stegehuis).

## Main declarations

* **Connection probability scaling and torus inner/outer sets**: `girgConnProb_scale_div`,
  `girgTorusInnerSet`, `girgTorusInnerSet_def`, `measurableSet_girgTorusInnerSet`,
  `girgTorusOuterSet`, `girgTorusOuterSet_def`, `measurableSet_girgTorusOuterSet`.
* **Torus outer-slice and Pareto splitting bounds**: `lintegral_torus_outer_slice_le`,
  `lintegral_Ioi_indicator_Ici_rpow`, `measurable_uncurry_Ici_rpow`, `card_subtype_ne_twice`,
  `lintegral_splitAt_twice`, `ae_forall_gt_pi_Ioi_torus`, `measurable_ofReal_girgTupleProd_torus`,
  `ofReal_prod_rpow_split`, `lintegral_outer_large_le`.

## Source correspondence

`main.tex` (`arXiv:2106.01875v3`):
- Section 4.4 (torus wraparound decomposition and large-weight tail in the geometric regime
  $k < 2 / (3 - \tau)$): `girgTorusInnerSet`, `girgTorusOuterSet`,
  `lintegral_torus_outer_slice_le`, `lintegral_outer_large_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_01875

open ProbabilityTheory MeasureTheory Measure Filter Set SimpleGraph
open scoped ENNReal NNReal Topology Sym2

/-! ### 1. Connection Probability Rescaling & Torus Inner/Outer Sets -/

/-- Rescaling identity for `girgConnProb`: for `scale > 0` and `w₁, w₂ ≥ 0`,
`girgConnProb d γ scale w₁ w₂ r = girgConnProb d γ 1 (w₁ * w₂ / scale) 1 r`. -/
theorem girgConnProb_scale_div {d : ℕ} (γ : ℝ) {scale w₁ w₂ : ℝ} (hscale : 0 < scale)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (r : ℝ) :
    girgConnProb d γ scale w₁ w₂ r = girgConnProb d γ 1 (w₁ * w₂ / scale) 1 r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [girgConnProb_def]
  · rw [girgConnProb_def, girgConnProb_def, ite_eq_right_iff.mpr (fun h ↦ (hr h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hr h).elim), max_eq_left hw₁, max_eq_left hw₂,
      max_eq_left hscale.le, max_eq_left (div_nonneg (mul_nonneg hw₁ hw₂) hscale.le),
      max_eq_left zero_le_one]
    congr 2; field_simp [hscale.ne']

/-- Inner torus neighborhood around vertex `0`: all torus coordinates `x i` lie within
$\ell_\infty$-distance $1 / 4$ of `x 0`. -/
def girgTorusInnerSet (d k : ℕ) (hk₀ : 0 < k) : Set (Fin k → UnitAddTorus (Fin d)) :=
  {x | ∀ i : Fin k, ‖x i - x (Fin.mk 0 hk₀)‖ ≤ 1 / 4}

/-- Definitional unfolding of `girgTorusInnerSet`. -/
theorem girgTorusInnerSet_def (d k : ℕ) (hk₀ : 0 < k) :
    girgTorusInnerSet d k hk₀ = {x | ∀ i : Fin k, ‖x i - x (Fin.mk 0 hk₀)‖ ≤ 1 / 4} := by rfl

/-- `girgTorusInnerSet d k hk₀` is measurable in `Fin k → UnitAddTorus (Fin d)`. -/
theorem measurableSet_girgTorusInnerSet (d k : ℕ) (hk₀ : 0 < k) :
    MeasurableSet (girgTorusInnerSet d k hk₀) := by
  have hEq : girgTorusInnerSet d k hk₀ =
      ⋂ i : Fin k, {x : Fin k → UnitAddTorus (Fin d) | ‖x i - x (Fin.mk 0 hk₀)‖ ≤ 1 / 4} := by
    ext x; simp [girgTorusInnerSet_def]
  rw [hEq]
  refine MeasurableSet.iInter fun i ↦ ?_
  have hc : Continuous (fun x : Fin k → UnitAddTorus (Fin d) ↦ ‖x i - x (Fin.mk 0 hk₀)‖) :=
    continuous_norm.comp ((continuous_apply i).sub (continuous_apply (Fin.mk 0 hk₀)))
  exact (isClosed_le hc continuous_const).measurableSet

/-- Outer torus wraparound region `(girgTorusInnerSet d k hk₀)ᶜ`. -/
def girgTorusOuterSet (d k : ℕ) (hk₀ : 0 < k) : Set (Fin k → UnitAddTorus (Fin d)) :=
  (girgTorusInnerSet d k hk₀)ᶜ

/-- Definitional unfolding of `girgTorusOuterSet`. -/
theorem girgTorusOuterSet_def (d k : ℕ) (hk₀ : 0 < k) :
    girgTorusOuterSet d k hk₀ = (girgTorusInnerSet d k hk₀)ᶜ := by rfl

/-- `girgTorusOuterSet d k hk₀` is measurable in `Fin k → UnitAddTorus (Fin d)`. -/
theorem measurableSet_girgTorusOuterSet (d k : ℕ) (hk₀ : 0 < k) :
    MeasurableSet (girgTorusOuterSet d k hk₀) :=
  (measurableSet_girgTorusInnerSet d k hk₀).compl

/-! ### 2. Torus Outer-Slice Star Bounds -/

private lemma girgTupleProd_ennreal_le_star_scale (d : ℕ) (γ M : ℝ) {k : ℕ} (i₀ : Fin k)
    (w : Fin k → ℝ) (x : Fin k → UnitAddTorus (Fin d)) :
    ENNReal.ofReal (∏ p ∈ girgOffDiagPairs k,
        girgConnProb d γ M (w p.1) (w p.2) ‖x p.1 - x p.2‖) ≤
      ∏ j : {j : Fin k // j ≠ i₀},
        ENNReal.ofReal (girgConnProb d γ M (w i₀) (w j.1) ‖x i₀ - x j.1‖) := by
  let e : {j : Fin k // j ≠ i₀} ↪ Fin k × Fin k :=
    { toFun := fun j ↦ if i₀ < j.1 then (i₀, j.1) else (j.1, i₀)
      inj' := fun j₁ j₂ hEq ↦ Subtype.ext <| by
        dsimp only at hEq
        split_ifs at hEq with h1 h2 h2
        · exact (Prod.mk.inj hEq).2
        · exact (j₂.2 (Prod.mk.inj hEq).1.symm).elim
        · exact (j₁.2 (Prod.mk.inj hEq).1).elim
        · exact (Prod.mk.inj hEq).1 }
  have hsub : Finset.univ.map e ⊆ girgOffDiagPairs k := fun p hp ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hp
    rw [mem_girgOffDiagPairs]
    change (if i₀ < j.1 then (i₀, j.1) else (j.1, i₀)).1 <
      (if i₀ < j.1 then (i₀, j.1) else (j.1, i₀)).2
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) j.2
  rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ girgConnProb_nonneg ..]
  calc (∏ p ∈ girgOffDiagPairs k,
          ENNReal.ofReal (girgConnProb d γ M (w p.1) (w p.2) ‖x p.1 - x p.2‖))
      ≤ ∏ p ∈ Finset.univ.map e,
          ENNReal.ofReal (girgConnProb d γ M (w p.1) (w p.2) ‖x p.1 - x p.2‖) :=
        Finset.prod_le_prod_of_subset_of_le_one hsub fun p _ _ ↦
          ENNReal.ofReal_le_one.mpr (girgConnProb_le_one ..)
    _ = ∏ j : {j : Fin k // j ≠ i₀},
          ENNReal.ofReal (girgConnProb d γ M (w i₀) (w j.1) ‖x i₀ - x j.1‖) := by
        rw [Finset.prod_map]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [e, Function.Embedding.coeFn_mk]
        by_cases hlt : i₀ < j.1
        · simp [hlt]
        · simp [hlt, girgConnProb_symm, norm_sub_rev]

private lemma lintegral_torus_girgConnProb_outer_le {d : ℕ} {γ M w₁ w₂ : ℝ}
    (hγ : 0 < γ) (hM : 0 < M) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (x₀ : UnitAddTorus (Fin d)) :
    (∫⁻ z : UnitAddTorus (Fin d),
        {z : UnitAddTorus (Fin d) | 1 / 8 < ‖z - x₀‖}.indicator
          (fun z ↦ ENNReal.ofReal (girgConnProb d γ M w₁ w₂ ‖x₀ - z‖)) z) ≤
      ENNReal.ofReal (min 1 ((8 ^ d * w₁ * w₂ / M) ^ γ)) := by
  let _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  have hpt : ∀ z : UnitAddTorus (Fin d),
      {z : UnitAddTorus (Fin d) | 1 / 8 < ‖z - x₀‖}.indicator
        (fun z ↦ ENNReal.ofReal (girgConnProb d γ M w₁ w₂ ‖x₀ - z‖)) z ≤
        ENNReal.ofReal (min 1 ((8 ^ d * w₁ * w₂ / M) ^ γ)) := fun z ↦ by
    by_cases hz : 1 / 8 < ‖z - x₀‖
    · rw [Set.indicator_of_mem hz]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos : 0 < ‖x₀ - z‖ := by rw [norm_sub_rev]; linarith
      rw [girgConnProb_of_pos hw₁ hw₂ hM hpos, min_comm]
      refine min_le_min_left 1 (Real.rpow_le_rpow (by positivity) ?_ hγ.le)
      have hpow : (1 / 8 : ℝ) ^ d ≤ ‖x₀ - z‖ ^ d :=
        pow_le_pow_left₀ (by norm_num) (by rw [norm_sub_rev]; linarith) d
      calc (w₁ * w₂) / (M * ‖x₀ - z‖ ^ d)
          ≤ (w₁ * w₂) / (M * (1 / 8 : ℝ) ^ d) :=
            div_le_div_of_nonneg_left (mul_nonneg hw₁ hw₂) (by positivity)
              (mul_le_mul_of_nonneg_left hpow hM.le)
        _ = 8 ^ d * w₁ * w₂ / M := by
            rw [one_div, inv_pow]; field_simp [hM.ne']
    · rw [Set.indicator_of_notMem hz]; exact zero_le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

private lemma lintegral_torus_girgConnProb_scale_le {d : ℕ} (hd : 0 < d) {γ M w₁ w₂ : ℝ}
    (hγ : 1 < γ) (hM : 0 < M) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (x₀ : UnitAddTorus (Fin d)) :
    (∫⁻ z : UnitAddTorus (Fin d),
        ENNReal.ofReal (girgConnProb d γ M w₁ w₂ ‖x₀ - z‖)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * (γ / (γ - 1)) * min 1 (w₁ * w₂ / M)) := by
  have hu : 0 ≤ w₁ * w₂ / M := div_nonneg (mul_nonneg hw₁ hw₂) hM.le
  have hrew : (fun z : UnitAddTorus (Fin d) ↦
        ENNReal.ofReal (girgConnProb d γ M w₁ w₂ ‖x₀ - z‖)) =
      fun z ↦ ENNReal.ofReal (girgConnProb d γ 1 (w₁ * w₂ / M) 1 ‖z - x₀‖) := by
    ext z; rw [girgConnProb_scale_div γ hM hw₁ hw₂, norm_sub_rev]
  rw [hrew, lintegral_sub_right_eq_self
    (fun z : UnitAddTorus (Fin d) ↦ ENNReal.ofReal (girgConnProb d γ 1 (w₁ * w₂ / M) 1 ‖z‖)) x₀]
  have hf_meas : Measurable (fun z : UnitAddTorus (Fin d) ↦
      girgConnProb d γ 1 (w₁ * w₂ / M) 1 ‖z‖) :=
    (measurable_girgConnProb d γ 1).comp
      (measurable_const.prodMk (measurable_const.prodMk continuous_norm.measurable))
  have hf_int : Integrable (fun z : UnitAddTorus (Fin d) ↦
      girgConnProb d γ 1 (w₁ * w₂ / M) 1 ‖z‖) volume :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (girgConnProb_nonneg ..)]; exact girgConnProb_le_one ..)
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ ↦ girgConnProb_nonneg ..)]
  exact ENNReal.ofReal_le_ofReal (torus_integral_girgConnProb_bounds hd hγ hu).2

private lemma measurable_ofReal_girgConnProb_norm {α : Type*} [MeasurableSpace α]
    (d : ℕ) (γ M : ℝ) {w₁ w₂ : α → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    {x₁ x₂ : α → UnitAddTorus (Fin d)} (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) :
    Measurable (fun a : α ↦ ENNReal.ofReal (girgConnProb d γ M (w₁ a) (w₂ a) ‖x₁ a - x₂ a‖)) := by
  simp_rw [← dist_eq_norm]
  exact ((measurable_girgConnProb d γ M).comp
    (hw₁.prodMk (hw₂.prodMk (continuous_dist.measurable.comp (hx₁.prodMk hx₂))))).ennreal_ofReal

/-- Outer-slice torus star bound: integrating the GIRG connection-probability product over the
slice $\{x : 1/8 < \|x_{j_0} - x_{i_0}\|\}$ yields the tail factor
$\min(1, (8^d w_{i_0} w_{j_0} / M)^\gamma)$ on `j₀` times the star marginal bound on the remaining
$k - 2$ coordinates. -/
theorem lintegral_torus_outer_slice_le {d : ℕ} (hd : 0 < d) {γ M : ℝ} (hγ : 1 < γ)
    (hM : 0 < M) {k : ℕ} (i₀ : Fin k) (j₀ : {j : Fin k // j ≠ i₀}) {w : Fin k → ℝ}
    (hw : ∀ i : Fin k, 0 ≤ w i) :
    (∫⁻ x in {x : Fin k → UnitAddTorus (Fin d) | 1 / 8 < ‖x j₀.1 - x i₀‖},
        ENNReal.ofReal (∏ p ∈ girgOffDiagPairs k,
          girgConnProb d γ M (w p.1) (w p.2) ‖x p.1 - x p.2‖)
        ∂Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d)))) ≤
      ENNReal.ofReal (min 1 ((8 ^ d * w i₀ * w j₀.1 / M) ^ γ)) *
        ∏ j : {j : {j : Fin k // j ≠ i₀} // j ≠ j₀},
          ENNReal.ofReal ((2 : ℝ) ^ d * (γ / (γ - 1)) * min 1 (w i₀ * w j.1.1 / M)) := by
  let _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  let μT : Measure (UnitAddTorus (Fin d)) := volume
  let J := {j : Fin k // j ≠ i₀}
  let J' := {j : J // j ≠ j₀}
  let Sx : Set (Fin k → UnitAddTorus (Fin d)) := {x | 1 / 8 < ‖x j₀.1 - x i₀‖}
  have hSx : MeasurableSet Sx := (isOpen_lt continuous_const
    (continuous_norm.comp ((continuous_apply j₀.1).sub (continuous_apply i₀)))).measurableSet
  rw [← lintegral_indicator hSx]
  let F : UnitAddTorus (Fin d) × (J → UnitAddTorus (Fin d)) → ℝ≥0∞ := fun p ↦
    {z : UnitAddTorus (Fin d) | 1 / 8 < ‖z - p.1‖}.indicator
      (fun z ↦ ENNReal.ofReal (girgConnProb d γ M (w i₀) (w j₀.1) ‖p.1 - z‖)) (p.2 j₀) *
      ∏ j : J', ENNReal.ofReal (girgConnProb d γ M (w i₀) (w j.1.1)
        ‖p.1 - (Equiv.piSplitAt j₀ (fun _ ↦ UnitAddTorus (Fin d)) p.2).2 j‖)
  have hF_meas : Measurable F := by
    let distF : UnitAddTorus (Fin d) × (J → UnitAddTorus (Fin d)) → ℝ :=
      fun q ↦ dist (q.2 j₀) q.1
    have hdist_m : Measurable distF := by
      have hpj : Measurable (fun u : J → UnitAddTorus (Fin d) ↦ u j₀) :=
        (continuous_apply j₀).measurable
      simpa only [Function.comp_def] using
        continuous_dist.measurable.comp ((hpj.comp measurable_snd).prodMk measurable_fst)
    have hset : MeasurableSet {q : UnitAddTorus (Fin d) × (J → UnitAddTorus (Fin d)) |
        1 / 8 < ‖q.2 j₀ - q.1‖} := by
      have hEqS : {q : UnitAddTorus (Fin d) × (J → UnitAddTorus (Fin d)) |
          1 / 8 < ‖q.2 j₀ - q.1‖} = distF ⁻¹' Set.Ioi (1 / 8 : ℝ) := by
        ext q; simp [distF, dist_eq_norm]
      rw [hEqS]; exact measurableSet_Ioi.preimage hdist_m
    have hEq : (fun p : UnitAddTorus (Fin d) × (J → UnitAddTorus (Fin d)) ↦
          {z : UnitAddTorus (Fin d) | 1 / 8 < ‖z - p.1‖}.indicator
            (fun z ↦ ENNReal.ofReal (girgConnProb d γ M (w i₀) (w j₀.1) ‖p.1 - z‖)) (p.2 j₀)) =
        Set.indicator {q : UnitAddTorus (Fin d) × (J → UnitAddTorus (Fin d)) |
          1 / 8 < ‖q.2 j₀ - q.1‖}
          (fun q ↦ ENNReal.ofReal (girgConnProb d γ M (w i₀) (w j₀.1) ‖q.1 - q.2 j₀‖)) := by
      ext p; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    refine (hEq ▸ Measurable.indicator (measurable_ofReal_girgConnProb_norm d γ M
      measurable_const measurable_const measurable_fst
      ((measurable_pi_apply j₀).comp measurable_snd)) hset).mul
      (Finset.measurable_prod (Finset.univ : Finset J') fun j _ ↦
        measurable_ofReal_girgConnProb_norm d γ M measurable_const measurable_const
          measurable_fst ((measurable_pi_apply j.1).comp measurable_snd))
  have hdom : ∀ x : Fin k → UnitAddTorus (Fin d),
      Sx.indicator (fun x ↦ ENNReal.ofReal (∏ p ∈ girgOffDiagPairs k,
        girgConnProb d γ M (w p.1) (w p.2) ‖x p.1 - x p.2‖)) x ≤
        F (Equiv.piSplitAt i₀ (fun _ ↦ UnitAddTorus (Fin d)) x) := fun x ↦ by
    by_cases hx : x ∈ Sx
    · rw [Set.indicator_of_mem hx]
      refine (girgTupleProd_ennreal_le_star_scale d γ M i₀ w x).trans_eq ?_
      have hx' : x j₀.1 ∈ {z : UnitAddTorus (Fin d) | 1 / 8 < ‖z - x i₀‖} := hx
      change (∏ j : J, ENNReal.ofReal (girgConnProb d γ M (w i₀) (w j.1) ‖x i₀ - x j.1‖)) =
        {z : UnitAddTorus (Fin d) | 1 / 8 < ‖z - x i₀‖}.indicator
          (fun z ↦ ENNReal.ofReal (girgConnProb d γ M (w i₀) (w j₀.1) ‖x i₀ - z‖)) (x j₀.1) *
          ∏ j : J', ENNReal.ofReal (girgConnProb d γ M (w i₀) (w j.1.1) ‖x i₀ - x j.1.1‖)
      rw [Fintype.prod_eq_mul_prod_subtype_ne
        (fun j : J ↦ ENNReal.ofReal (girgConnProb d γ M (w i₀) (w j.1) ‖x i₀ - x j.1‖)) j₀,
        Set.indicator_of_mem hx']
    · rw [Set.indicator_of_notMem hx]; exact zero_le
  have hmp1 := TauCeti.measurePreserving_piSplitAt (fun _ : Fin k ↦ μT) i₀
  have hmp2 := TauCeti.measurePreserving_piSplitAt (fun _ : J ↦ μT) j₀
  calc _ ≤ ∫⁻ x, F (Equiv.piSplitAt i₀ (fun _ ↦ UnitAddTorus (Fin d)) x)
          ∂Measure.pi fun _ : Fin k ↦ μT := lintegral_mono hdom
    _ = ∫⁻ p, F p ∂μT.prod (Measure.pi fun _ : J ↦ μT) := hmp1.lintegral_comp hF_meas
    _ = ∫⁻ x₀ : UnitAddTorus (Fin d),
          (∫⁻ u : J → UnitAddTorus (Fin d), F (x₀, u) ∂Measure.pi fun _ : J ↦ μT) ∂μT :=
        lintegral_prod F hF_meas.aemeasurable
    _ ≤ ∫⁻ _ : UnitAddTorus (Fin d),
          (ENNReal.ofReal (min 1 ((8 ^ d * w i₀ * w j₀.1 / M) ^ γ)) *
            ∏ j : J', ENNReal.ofReal ((2 : ℝ) ^ d * (γ / (γ - 1)) * min 1 (w i₀ * w j.1.1 / M)))
          ∂μT := by
        refine lintegral_mono fun x₀ ↦ ?_
        let g1 : UnitAddTorus (Fin d) → ℝ≥0∞ :=
          {z : UnitAddTorus (Fin d) | 1 / 8 < ‖z - x₀‖}.indicator
            (fun z ↦ ENNReal.ofReal (girgConnProb d γ M (w i₀) (w j₀.1) ‖x₀ - z‖))
        have hg1_meas : Measurable g1 := Measurable.indicator
          (measurable_ofReal_girgConnProb_norm d γ M measurable_const measurable_const
            measurable_const measurable_id)
          (isOpen_lt continuous_const (continuous_norm.comp
            (continuous_id.sub continuous_const))).measurableSet
        let G : UnitAddTorus (Fin d) × (J' → UnitAddTorus (Fin d)) → ℝ≥0∞ := fun q ↦
          g1 q.1 * ∏ j : J', ENNReal.ofReal (girgConnProb d γ M (w i₀) (w j.1.1) ‖x₀ - q.2 j‖)
        have hG_meas : Measurable G := (hg1_meas.comp measurable_fst).mul
          (Finset.measurable_prod _ fun j _ ↦ measurable_ofReal_girgConnProb_norm d γ M
            measurable_const measurable_const measurable_const
            ((measurable_pi_apply j).comp measurable_snd))
        have hFG : ∀ u : J → UnitAddTorus (Fin d),
            F (x₀, u) = G (Equiv.piSplitAt j₀ (fun _ ↦ UnitAddTorus (Fin d)) u) := fun _ ↦ rfl
        simp_rw [hFG]
        rw [hmp2.lintegral_comp hG_meas, lintegral_prod G hG_meas.aemeasurable]
        have hinner2 : ∀ z₀ : UnitAddTorus (Fin d),
            (∫⁻ y : J' → UnitAddTorus (Fin d), G (z₀, y) ∂Measure.pi fun _ : J' ↦ μT) ≤
              g1 z₀ * ∏ j : J', ENNReal.ofReal
                ((2 : ℝ) ^ d * (γ / (γ - 1)) * min 1 (w i₀ * w j.1.1 / M)) :=
          fun z₀ ↦ by
            have hm_prod : Measurable (fun y : J' → UnitAddTorus (Fin d) ↦
                ∏ j : J', ENNReal.ofReal (girgConnProb d γ M (w i₀) (w j.1.1) ‖x₀ - y j‖)) :=
              Finset.measurable_prod _ fun j _ ↦ measurable_ofReal_girgConnProb_norm d γ M
                measurable_const measurable_const measurable_const (measurable_pi_apply j)
            dsimp only [G]
            rw [lintegral_const_mul _ hm_prod,
              TauCeti.lintegral_fintype_prod_eq_prod
                (f := fun (j : J') (z : UnitAddTorus (Fin d)) ↦
                  ENNReal.ofReal (girgConnProb d γ M (w i₀) (w j.1.1) ‖x₀ - z‖))
                (fun _ : J' ↦ μT) fun j ↦ measurable_ofReal_girgConnProb_norm d γ M
                  measurable_const measurable_const measurable_const measurable_id]
            exact mul_le_mul le_rfl (Finset.prod_le_prod fun j _ ↦
              lintegral_torus_girgConnProb_scale_le hd hγ hM (hw i₀) (hw j.1.1) x₀) zero_le zero_le
        refine (lintegral_mono hinner2).trans ?_
        rw [lintegral_mul_const _ hg1_meas]
        exact mul_le_mul (lintegral_torus_girgConnProb_outer_le (by linarith) hM (hw i₀)
          (hw j₀.1) x₀) le_rfl zero_le zero_le
    _ = _ := by dsimp only [μT]; rw [lintegral_const, measure_univ, mul_one]

/-! ### 3. Fubini Splitting Helpers & Large-Weight Outer Tail -/

/-- One-dimensional Lebesgue integral of `(Set.Ici t).indicator (fun s ↦ ENNReal.ofReal (s ^ q))`
on `Set.Ioi w₀` for `w₀ ≤ t` and `q < -1`. -/
theorem lintegral_Ioi_indicator_Ici_rpow {w₀ t q : ℝ} (hw₀ : 0 < w₀) (ht : w₀ ≤ t)
    (hq : q < -1) :
    (∫⁻ s in Set.Ioi w₀, (Set.Ici t).indicator (fun s : ℝ ↦ ENNReal.ofReal (s ^ q)) s) =
      ENNReal.ofReal (t ^ (q + 1) / (-(q + 1))) := by
  have ht_pos : 0 < t := hw₀.trans_le ht
  have hq1 : q + 1 ≠ 0 := by linarith
  have hq2 : -1 - q ≠ 0 := by linarith
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [Set.inter_eq_right.mpr Set.Ioi_subset_Ici_self,
      TauCeti.lintegral_ofReal_rpow_Ioi_of_lt hq hw₀]
    congr 1; field_simp [hq1, hq2]
  · rw [Set.inter_eq_left.mpr (Set.Ici_subset_Ioi.mpr hlt),
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
      TauCeti.lintegral_ofReal_rpow_Ioi_of_lt hq ht_pos]
    congr 1; field_simp [hq1, hq2]

/-- Joint measurability of `(t, s) ↦ (Set.Ici t).indicator (fun r ↦ ENNReal.ofReal (r ^ q)) s`. -/
theorem measurable_uncurry_Ici_rpow (q : ℝ) :
    Measurable (Function.uncurry fun t s : ℝ ↦
      (Set.Ici t).indicator (fun r : ℝ ↦ ENNReal.ofReal (r ^ q)) s) := by
  have hEq : (Function.uncurry fun t s : ℝ ↦
        (Set.Ici t).indicator (fun r : ℝ ↦ ENNReal.ofReal (r ^ q)) s) =
      {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ q)) := by
    ext ⟨t, s⟩; by_cases h : t ≤ s <;> simp [Function.uncurry, Set.mem_Ici, h]
  rw [hEq]
  exact ((measurable_snd.pow_const q).ennreal_ofReal).indicator
    (measurableSet_le measurable_fst measurable_snd)

/-- Cardinality of the twice-punctured subtype `{j : {j : Fin k // j ≠ i₀} // j ≠ j₀}` is
`k - 2`. -/
theorem card_subtype_ne_twice {k : ℕ} (i₀ : Fin k) (j₀ : {j : Fin k // j ≠ i₀}) :
    Fintype.card {j : {j : Fin k // j ≠ i₀} // j ≠ j₀} = k - 2 := by
  have h1 : Fintype.card {j : {j : Fin k // j ≠ i₀} // j ≠ j₀} =
      Fintype.card {j : Fin k // j ≠ i₀} - 1 := by
    rw [Fintype.card_subtype_compl (fun j : {j : Fin k // j ≠ i₀} ↦ j = j₀),
      Fintype.card_subtype_eq]
  have h2 : Fintype.card {j : Fin k // j ≠ i₀} = k - 1 := by
    rw [Fintype.card_subtype_compl (fun j : Fin k ↦ j = i₀), Fintype.card_fin,
      Fintype.card_subtype_eq]
  omega

/-- Two-step Fubini splitting over `i₀ : Fin k` and `j₀ : {j : Fin k // j ≠ i₀}` for a
product-of-slices weight integrand over `Measure.pi (fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀))`.
-/
theorem lintegral_splitAt_twice {w₀ : ℝ} {k : ℕ} (i₀ : Fin k) (j₀ : {j : Fin k // j ≠ i₀})
    (a : ℝ → ℝ≥0∞) (ha : Measurable a)
    (b : ℝ → ℝ → ℝ≥0∞) (hb : Measurable (Function.uncurry b))
    (c : ℝ → ℝ → ℝ≥0∞) (hc : Measurable (Function.uncurry c)) :
    (∫⁻ w : Fin k → ℝ,
        a (w i₀) * b (w i₀) (w j₀.1) *
          ∏ j : {j : {j : Fin k // j ≠ i₀} // j ≠ j₀}, c (w i₀) (w j.1.1)
        ∂Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀)) =
      ∫⁻ t : ℝ, a t * (∫⁻ s in Set.Ioi w₀, b t s) *
          (∫⁻ s in Set.Ioi w₀, c t s) ^ (k - 2)
        ∂volume.restrict (Set.Ioi w₀) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioi w₀)
  let J := {j : Fin k // j ≠ i₀}
  let J' := {j : J // j ≠ j₀}
  let H1 : ℝ × (J → ℝ) → ℝ≥0∞ := fun p ↦
    a p.1 * (b p.1 (p.2 j₀) * ∏ j : J', c p.1 (p.2 j.1))
  have hH1 : Measurable H1 :=
    (ha.comp measurable_fst).mul
      ((hb.comp (measurable_fst.prodMk ((measurable_pi_apply j₀).comp measurable_snd))).mul
        (Finset.measurable_prod _ fun j _ ↦
          hc.comp (measurable_fst.prodMk ((measurable_pi_apply j.1).comp measurable_snd))))
  have hmp1 := TauCeti.measurePreserving_piSplitAt (fun _ : Fin k ↦ ν) i₀
  have hrew1 : (fun w : Fin k → ℝ ↦
        a (w i₀) * b (w i₀) (w j₀.1) * ∏ j : J', c (w i₀) (w j.1.1)) =
      fun w ↦ H1 (Equiv.piSplitAt i₀ (fun _ ↦ ℝ) w) := funext fun _ ↦ mul_assoc _ _ _
  rw [hrew1, hmp1.lintegral_comp hH1, lintegral_prod H1 hH1.aemeasurable]
  refine lintegral_congr fun t ↦ ?_
  let H2 : ℝ × (J' → ℝ) → ℝ≥0∞ := fun q ↦ b t q.1 * ∏ j : J', c t (q.2 j)
  have hbt : Measurable (b t) := hb.comp (measurable_const.prodMk measurable_id)
  have hct : Measurable (c t) := hc.comp (measurable_const.prodMk measurable_id)
  have hH2 : Measurable H2 :=
    (hbt.comp measurable_fst).mul (Finset.measurable_prod _ fun j _ ↦
      hct.comp ((measurable_pi_apply j).comp measurable_snd))
  have hmp2 := TauCeti.measurePreserving_piSplitAt (fun _ : J ↦ ν) j₀
  have hrew2 : (fun u : J → ℝ ↦ b t (u j₀) * ∏ j : J', c t (u j.1)) =
      fun u ↦ H2 (Equiv.piSplitAt j₀ (fun _ ↦ ℝ) u) := funext fun _ ↦ rfl
  dsimp only [H1]
  rw [lintegral_const_mul (a t) (f := fun u : J → ℝ ↦ b t (u j₀) * ∏ j : J', c t (u j.1))
      ((hbt.comp (measurable_pi_apply j₀)).mul
        (Finset.measurable_prod _ fun j _ ↦ hct.comp (measurable_pi_apply j.1))),
    hrew2, hmp2.lintegral_comp hH2, lintegral_prod H2 hH2.aemeasurable]
  have hct_j : ∀ j : J', Measurable (fun y : J' → ℝ ↦ c t (y j)) :=
    fun j ↦ hct.comp (measurable_pi_apply j)
  have hinner : ∀ s : ℝ, (∫⁻ y : J' → ℝ, H2 (s, y) ∂Measure.pi fun _ : J' ↦ ν) =
      b t s * (∫⁻ r, c t r ∂ν) ^ (k - 2) := fun s ↦ by
    dsimp only [H2]
    rw [lintegral_const_mul (b t s) (Finset.measurable_prod Finset.univ fun j _ ↦ hct_j j),
      TauCeti.lintegral_fintype_prod_eq_prod (f := fun (_ : J') r ↦ c t r)
        (fun _ : J' ↦ ν) (fun _ ↦ hct),
      Finset.prod_const, Finset.card_univ, card_subtype_ne_twice i₀ j₀]
  have hbt_s : Measurable (fun s : ℝ ↦ b t s) := hbt
  rw [mul_assoc]
  congr 1
  rw [lintegral_congr hinner, lintegral_mul_const ((∫⁻ r, c t r ∂ν) ^ (k - 2)) hbt_s]

/-- Almost every weight vector under `Measure.pi (fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀))`
satisfies `w₀ < w i` for all `i : Fin k`. -/
theorem ae_forall_gt_pi_Ioi_torus (w₀ : ℝ) (k : ℕ) :
    ∀ᵐ w : Fin k → ℝ ∂(Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀)),
      ∀ i : Fin k, w₀ < w i := by
  rw [ae_all_iff]; intro i; rw [ae_iff]
  have hpre : {w : Fin k → ℝ | ¬ w₀ < w i} = Function.eval i ⁻¹' (Set.Ioi w₀)ᶜ := rfl
  rw [hpre]
  refine Measure.pi_eval_preimage_null
    (μ := fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀)) (i := i) ?_
  rw [Measure.restrict_apply measurableSet_Ioi.compl, Set.compl_inter_self, measure_empty]

/-- Joint measurability of `(w, x) ↦ ENNReal.ofReal (∏ p ∈ girgOffDiagPairs k, ...)` on the
product of weight vectors and torus configurations. -/
theorem measurable_ofReal_girgTupleProd_torus (d k : ℕ) (γ M : ℝ) :
    Measurable (fun wx : (Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d)) ↦
      ENNReal.ofReal (∏ p ∈ girgOffDiagPairs k,
        girgConnProb d γ M (wx.1 p.1) (wx.1 p.2) ‖wx.2 p.1 - wx.2 p.2‖)) :=
  (Finset.measurable_prod _ fun p _ ↦ by
    have hw1 : Measurable (fun wx : (Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d)) ↦ wx.1 p.1) :=
      (measurable_pi_apply p.1).comp measurable_fst
    have hw2 : Measurable (fun wx : (Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d)) ↦ wx.1 p.2) :=
      (measurable_pi_apply p.2).comp measurable_fst
    have hx1 : Measurable (fun wx : (Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d)) ↦ wx.2 p.1) :=
      (measurable_pi_apply p.1).comp measurable_snd
    have hx2 : Measurable (fun wx : (Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d)) ↦ wx.2 p.2) :=
      (measurable_pi_apply p.2).comp measurable_snd
    simp_rw [← dist_eq_norm]
    exact (measurable_girgConnProb d γ M).comp
      (hw1.prodMk (hw2.prodMk (continuous_dist.measurable.comp (hx1.prodMk hx2))))).ennreal_ofReal

/-- Splitting of `ENNReal.ofReal (∏ i : Fin k, (w i) ^ (-τ))` at coordinates `i₀` and `j₀`. -/
theorem ofReal_prod_rpow_split {k : ℕ} (i₀ : Fin k) (j₀ : {j : Fin k // j ≠ i₀})
    {w : Fin k → ℝ} (hw : ∀ i : Fin k, 0 < w i) (τ : ℝ) :
    ENNReal.ofReal (∏ i : Fin k, (w i) ^ (-τ)) =
      ENNReal.ofReal ((w i₀) ^ (-τ)) * ENNReal.ofReal ((w j₀.1) ^ (-τ)) *
        ∏ j : {j : {j : Fin k // j ≠ i₀} // j ≠ j₀}, ENNReal.ofReal ((w j.1.1) ^ (-τ)) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne (fun i : Fin k ↦ (w i) ^ (-τ)) i₀,
    Fintype.prod_eq_mul_prod_subtype_ne (fun j : {j : Fin k // j ≠ i₀} ↦ (w j.1) ^ (-τ)) j₀,
    ENNReal.ofReal_mul (Real.rpow_nonneg (hw i₀).le _),
    ENNReal.ofReal_mul (Real.rpow_nonneg (hw j₀.1).le _),
    ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ Real.rpow_nonneg (hw j.1.1).le _),
    mul_assoc]

/-- Large-weight torus wraparound bound: on the region where the minimal weight satisfies
$\sqrt{M} < w_{i_0}$, the rescaled outer-slice integral is bounded by
$C_1 M^{(3 - \tau) k / 2 - 1}$ uniformly over $i_0$, $j_0$, and $M \ge 1$. -/
theorem lintegral_outer_large_le {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hγ : 1 < γ) {k : ℕ} (hk₂ : 2 ≤ k) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (i₀ : Fin k) (j₀ : {j : Fin k // j ≠ i₀}) {M : ℝ}, 1 ≤ M →
      ENNReal.ofReal (M ^ (k - 1)) *
        (∫⁻ w : Fin k → ℝ,
          {w | (w₀ < w i₀ ∧ ∀ j : Fin k, w i₀ ≤ w j) ∧ Real.sqrt M < w i₀}.indicator
            (fun w ↦ ENNReal.ofReal (∏ i : Fin k, (w i) ^ (-τ)) *
              ∫⁻ x in {x : Fin k → UnitAddTorus (Fin d) | 1 / 8 < ‖x j₀.1 - x i₀‖},
                ENNReal.ofReal (∏ p ∈ girgOffDiagPairs k,
                  girgConnProb d γ M (w p.1) (w p.2) ‖x p.1 - x p.2‖)
                ∂Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d)))) w
          ∂Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀)) ≤
        ENNReal.ofReal (C₁ * M ^ ((3 - τ) * (k : ℝ) / 2 - 1)) := by
  have hk₀ : 0 < k := by omega
  let C_hi : ℝ := (2 : ℝ) ^ d * (γ / (γ - 1))
  have hChi_pos : 0 < C_hi := mul_pos (by positivity) (div_pos (by linarith) (by linarith))
  refine ⟨C_hi ^ (k - 2) * (τ - 1)⁻¹ ^ k,
    mul_nonneg (pow_nonneg hChi_pos.le _) (pow_nonneg (inv_nonneg.mpr (by linarith)) _),
    fun i₀ j₀ {M} hM1 ↦ ?_⟩
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  let J := {j : Fin k // j ≠ i₀}
  let J' := {j : J // j ≠ j₀}
  let L : ℝ := max w₀ (Real.sqrt M)
  have hL_ge_w₀ : w₀ ≤ L := le_max_left _ _
  have hL_ge_sqrt : Real.sqrt M ≤ L := le_max_right _ _
  have hL_pos : 0 < L := hw₀.trans_le hL_ge_w₀
  let indL : ℝ → ℝ≥0∞ := (Set.Ioi L).indicator (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-τ)))
  have hindL : Measurable indL :=
    ((measurable_id.pow_const (-τ)).ennreal_ofReal).indicator measurableSet_Ioi
  have hpt : ∀ w : Fin k → ℝ,
      {w | (w₀ < w i₀ ∧ ∀ j : Fin k, w i₀ ≤ w j) ∧ Real.sqrt M < w i₀}.indicator
        (fun w ↦ ENNReal.ofReal (∏ i : Fin k, (w i) ^ (-τ)) *
          ∫⁻ x in {x : Fin k → UnitAddTorus (Fin d) | 1 / 8 < ‖x j₀.1 - x i₀‖},
            ENNReal.ofReal (∏ p ∈ girgOffDiagPairs k,
              girgConnProb d γ M (w p.1) (w p.2) ‖x p.1 - x p.2‖)
            ∂Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d)))) w ≤
      (ENNReal.ofReal (C_hi ^ (k - 2)) * indL (w i₀)) * indL (w j₀.1) *
        ∏ j : J', indL (w j.1.1) := fun w ↦ by
    by_cases hw : (w₀ < w i₀ ∧ ∀ j : Fin k, w i₀ ≤ w j) ∧ Real.sqrt M < w i₀
    · rw [Set.indicator_of_mem hw]
      have hw_pos : ∀ i : Fin k, 0 < w i := fun i ↦ (hw₀.trans hw.1.1).trans_le (hw.1.2 i)
      have hw_gtL : ∀ i : Fin k, L < w i := fun i ↦ (max_lt hw.1.1 hw.2).trans_le (hw.1.2 i)
      have hslice := lintegral_torus_outer_slice_le hd hγ hM_pos i₀ j₀ (fun i ↦ (hw_pos i).le)
      have hmin1 : ENNReal.ofReal (min 1 ((8 ^ d * w i₀ * w j₀.1 / M) ^ γ)) ≤ 1 := by simp
      have hprod_le : (∏ j : J', ENNReal.ofReal (C_hi * min 1 (w i₀ * w j.1.1 / M))) ≤
          ENNReal.ofReal (C_hi ^ (k - 2)) := by
        calc (∏ j : J', ENNReal.ofReal (C_hi * min 1 (w i₀ * w j.1.1 / M)))
            ≤ ∏ _ : J', ENNReal.ofReal C_hi := Finset.prod_le_prod fun j _ ↦
              ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hChi_pos.le (min_le_left 1 _))
          _ = ENNReal.ofReal (C_hi ^ (k - 2)) := by
              rw [Finset.prod_const, Finset.card_univ, card_subtype_ne_twice i₀ j₀,
                ← ENNReal.ofReal_pow hChi_pos.le]
      dsimp only [indL]
      rw [Set.indicator_of_mem (hw_gtL i₀), Set.indicator_of_mem (hw_gtL j₀.1),
        Finset.prod_congr rfl fun j _ ↦ Set.indicator_of_mem (hw_gtL j.1.1) _]
      calc ENNReal.ofReal (∏ i : Fin k, (w i) ^ (-τ)) * _
          ≤ ENNReal.ofReal (∏ i : Fin k, (w i) ^ (-τ)) * (1 * ENNReal.ofReal (C_hi ^ (k - 2))) :=
            mul_le_mul le_rfl (hslice.trans (mul_le_mul hmin1 hprod_le zero_le zero_le_one))
              zero_le zero_le
        _ = _ := by rw [one_mul, ofReal_prod_rpow_split i₀ j₀ hw_pos τ]; ring
    · rw [Set.indicator_of_notMem hw]; exact zero_le
  have h1d : (∫⁻ t in Set.Ioi w₀, indL t) = ENNReal.ofReal (L ^ (1 - τ) / (τ - 1)) := by
    dsimp only [indL]
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hL_ge_w₀),
      TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hL_pos,
      show 1 - τ = -τ + 1 by ring]
    congr 1; field_simp [show -τ + 1 ≠ 0 by linarith, show τ - 1 ≠ 0 by linarith]; ring
  refine (mul_le_mul le_rfl (lintegral_mono hpt) zero_le zero_le).trans ?_
  rw [lintegral_splitAt_twice i₀ j₀ (fun t ↦ ENNReal.ofReal (C_hi ^ (k - 2)) * indL t)
    (measurable_const.mul hindL) (fun _ s ↦ indL s) (hindL.comp measurable_snd)
    (fun _ s ↦ indL s) (hindL.comp measurable_snd)]
  simp_rw [h1d]
  have hm1 : Measurable (fun t : ℝ ↦ ENNReal.ofReal (C_hi ^ (k - 2)) * indL t) :=
    measurable_const.mul hindL
  have hm2 : Measurable (fun t : ℝ ↦ ENNReal.ofReal (C_hi ^ (k - 2)) * indL t *
      ENNReal.ofReal (L ^ (1 - τ) / (τ - 1))) := hm1.mul measurable_const
  rw [lintegral_mul_const _ hm2, lintegral_mul_const _ hm1, lintegral_const_mul _ hindL, h1d]
  have hq_nn : 0 ≤ L ^ (1 - τ) / (τ - 1) := div_nonneg (Real.rpow_nonneg hL_pos.le _) (by linarith)
  have hpow_L : ENNReal.ofReal (C_hi ^ (k - 2)) * ENNReal.ofReal (L ^ (1 - τ) / (τ - 1)) *
        ENNReal.ofReal (L ^ (1 - τ) / (τ - 1)) *
        ENNReal.ofReal (L ^ (1 - τ) / (τ - 1)) ^ (k - 2) =
      ENNReal.ofReal (C_hi ^ (k - 2) * (L ^ (1 - τ) / (τ - 1)) ^ k) := by
    rw [← ENNReal.ofReal_pow hq_nn, ← ENNReal.ofReal_mul (pow_nonneg hChi_pos.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hChi_pos.le _) hq_nn),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (pow_nonneg hChi_pos.le _) hq_nn) hq_nn)]
    have hk_split : (L ^ (1 - τ) / (τ - 1)) ^ k =
        (L ^ (1 - τ) / (τ - 1)) * (L ^ (1 - τ) / (τ - 1)) * (L ^ (1 - τ) / (τ - 1)) ^ (k - 2) := by
      conv_lhs => rw [show k = 1 + 1 + (k - 2) by omega, pow_add, pow_add, pow_one]
    congr 1; rw [hk_split]; ring
  rw [hpow_L, ← ENNReal.ofReal_mul (pow_nonneg hM_pos.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hτ1 : 0 ≤ τ - 1 := by linarith
  have hL_le : L ^ (1 - τ) ≤ (Real.sqrt M) ^ (1 - τ) :=
    Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hM_pos) hL_ge_sqrt (by linarith)
  have hsqrt_pow : ((Real.sqrt M) ^ (1 - τ)) ^ k = M ^ ((1 - τ) * (k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hM_pos.le]
    congr 1; ring
  calc M ^ (k - 1) * (C_hi ^ (k - 2) * (L ^ (1 - τ) / (τ - 1)) ^ k)
      ≤ M ^ (k - 1) * (C_hi ^ (k - 2) * ((Real.sqrt M) ^ (1 - τ) / (τ - 1)) ^ k) := by gcongr
    _ = (C_hi ^ (k - 2) * (τ - 1)⁻¹ ^ k) * (M ^ (k - 1) * ((Real.sqrt M) ^ (1 - τ)) ^ k) := by
        rw [div_eq_mul_inv, mul_pow]; ring
    _ = (C_hi ^ (k - 2) * (τ - 1)⁻¹ ^ k) * M ^ ((3 - τ) * (k : ℝ) / 2 - 1) := by
        rw [hsqrt_pow, ← Real.rpow_natCast M (k - 1), ← Real.rpow_add hM_pos,
          Nat.cast_sub hk₀, Nat.cast_one]
        congr 2; ring

end Papers.arxiv_2106_01875

end

end
