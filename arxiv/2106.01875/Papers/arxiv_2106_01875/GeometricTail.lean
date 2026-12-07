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

public import Papers.arxiv_2106_01875.TorusWraparound

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Cliques in GIRGs: Small-Weight Outer Tail & Torus Wraparound Decay (`arxiv-2106.01875`)

This module formalizes the small-weight outer torus tail estimate `lintegral_outer_small_le` and
proves `tendsto_girgTorusOuter_tail`, showing that for $k \ge 2$ and $k < 2 / (3 - \tau)$ the
rescaled contribution of configurations outside `girgTorusInnerSet` vanishes as $n \to \infty$,
for `arXiv:2106.01875v3` (*Cliques in geometric inhomogeneous random graphs*, R. Michielan,
C. Stegehuis).

## Main declarations

* **Outer torus wraparound tail decay**: `tendsto_girgTorusOuter_tail`.

## Source correspondence

`main.tex` (`arXiv:2106.01875v3`):
- Section 4.4 (small-weight torus wraparound bound and decay of the outer integral in the geometric
  regime $k < 2 / (3 - \tau)$): `tendsto_girgTorusOuter_tail`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_01875

open ProbabilityTheory MeasureTheory Measure Filter Set SimpleGraph
open scoped ENNReal NNReal Topology Sym2

/-! ### 1. Small-Weight Torus Wraparound Bounds -/

private lemma girgTorusOuterSet_subset_iUnion {d k : ℕ} (hk₀ : 0 < k) (i₀ : Fin k) :
    girgTorusOuterSet d k hk₀ ⊆
      ⋃ j₀ : {j : Fin k // j ≠ i₀},
        {x : Fin k → UnitAddTorus (Fin d) | 1 / 8 < ‖x j₀.1 - x i₀‖} := by
  intro x hx
  rw [girgTorusOuterSet_def, girgTorusInnerSet_def] at hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hx
  obtain ⟨i₁, hi₁⟩ := hx
  have htri : 1 / 4 < ‖x i₁ - x i₀‖ + ‖x (Fin.mk 0 hk₀) - x i₀‖ := by
    refine hi₁.trans_le ?_
    calc ‖x i₁ - x (Fin.mk 0 hk₀)‖ = ‖(x i₁ - x i₀) - (x (Fin.mk 0 hk₀) - x i₀)‖ := by abel_nf
      _ ≤ ‖x i₁ - x i₀‖ + ‖x (Fin.mk 0 hk₀) - x i₀‖ := norm_sub_le _ _
  by_cases h1 : 1 / 8 < ‖x i₁ - x i₀‖
  · have hne : i₁ ≠ i₀ := fun hEq ↦ by simp [hEq] at h1; linarith
    exact Set.mem_iUnion.mpr ⟨⟨i₁, hne⟩, h1⟩
  · have h2 : 1 / 8 < ‖x (Fin.mk 0 hk₀) - x i₀‖ := by linarith
    have hne : Fin.mk 0 hk₀ ≠ i₀ := fun hEq ↦ by simp [hEq] at h2; linarith
    exact Set.mem_iUnion.mpr ⟨⟨Fin.mk 0 hk₀, hne⟩, h2⟩

private lemma min_one_rpow_le_rpow {x η γ : ℝ} (hx : 0 ≤ x) (hη₀ : 0 < η) (hηγ : η ≤ γ) :
    min 1 (x ^ γ) ≤ x ^ η := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [Real.zero_rpow (hη₀.trans_le hηγ).ne', Real.zero_rpow hη₀.ne', min_eq_right zero_le_one]
  · rcases le_or_gt x 1 with hx1 | hx1
    · exact (min_le_right 1 _).trans
        (Real.rpow_le_rpow_of_exponent_le_or_ge (Or.inr ⟨hx_pos, hx1, hηγ⟩))
    · exact (min_le_left 1 _).trans (Real.one_le_rpow hx1.le hη₀.le)

private lemma outer_small_bound_step {w₀ M t τ η : ℝ} {k : ℕ} (hw₀ : 0 < w₀)
    (hM1 : 1 ≤ M) (ht1 : w₀ < t) (ht2 : t ≤ Real.sqrt M) :
    let δ := 1 - (3 - τ) * (k : ℝ) / 2
    let E := 2 * η - 5 + (3 - τ) * (k : ℝ)
    M ^ (1 - η) * t ^ E ≤
      (w₀ ^ (E + 1 + δ) * w₀ ^ (-max (E + 1 + δ) 0)) *
        M ^ max (1 - η) (-δ / 2) * t ^ (-1 - δ) := by
  intro δ E
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have ht_pos : 0 < t := hw₀.trans ht1
  have h1 : 1 ≤ t / w₀ := (one_le_div hw₀).mpr ht1.le
  have h2 : t / w₀ ≤ Real.sqrt M / w₀ := div_le_div_of_nonneg_right ht2 hw₀.le
  set p : ℝ := E + 1 + δ
  have hrpow : (t / w₀) ^ p ≤ (Real.sqrt M / w₀) ^ max p 0 :=
    (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left p 0)).trans
      (Real.rpow_le_rpow (by positivity) h2 (le_max_right p 0))
  have htE : t ^ E ≤ w₀ ^ p * (Real.sqrt M / w₀) ^ max p 0 * t ^ (-1 - δ) := by
    calc t ^ E = w₀ ^ p * (t / w₀) ^ p * t ^ (-1 - δ) := by
          rw [Real.div_rpow ht_pos.le hw₀.le, ← mul_div_assoc,
            mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hw₀ p).ne', ← Real.rpow_add ht_pos]
          congr 1; dsimp [p]; ring
      _ ≤ w₀ ^ p * (Real.sqrt M / w₀) ^ max p 0 * t ^ (-1 - δ) := by gcongr
  have hsqrt : (Real.sqrt M / w₀) ^ max p 0 = M ^ (max p 0 / 2) * w₀ ^ (-max p 0) := by
    rw [Real.div_rpow (Real.sqrt_nonneg M) hw₀.le, div_eq_mul_inv, ← Real.rpow_neg hw₀.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hM_pos.le]
    ring_nf
  have hexp : 1 - η + max p 0 / 2 = max (1 - η) (-δ / 2) := by
    have hp_eq : 1 - η + p / 2 = -δ / 2 := by dsimp only [p, E, δ]; ring
    rcases le_total p 0 with hp | hp
    · rw [max_eq_right hp, max_eq_left (by linarith [hp_eq])]; ring
    · rw [max_eq_left hp, max_eq_right (by linarith [hp_eq]), hp_eq]
  calc M ^ (1 - η) * t ^ E
      ≤ M ^ (1 - η) * (w₀ ^ p * (Real.sqrt M / w₀) ^ max p 0 * t ^ (-1 - δ)) :=
        mul_le_mul_of_nonneg_left htE (Real.rpow_nonneg hM_pos.le _)
    _ = (w₀ ^ p * w₀ ^ (-max p 0)) * (M ^ (1 - η) * M ^ (max p 0 / 2)) * t ^ (-1 - δ) := by
        rw [hsqrt]; ring
    _ = _ := by rw [← Real.rpow_add hM_pos, hexp]

private lemma lintegral_outer_small_le {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₂ : 2 ≤ k)
    (hk : (k : ℝ) < 2 / (3 - τ)) :
    let η : ℝ := (1 + min γ (τ - 1)) / 2
    let δ : ℝ := 1 - (3 - τ) * (k : ℝ) / 2
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (i₀ : Fin k) (j₀ : {j : Fin k // j ≠ i₀}) {M : ℝ}, 1 ≤ M →
      ENNReal.ofReal (M ^ (k - 1)) *
        (∫⁻ w : Fin k → ℝ,
          {w | (w₀ < w i₀ ∧ ∀ j : Fin k, w i₀ ≤ w j) ∧ w i₀ ≤ Real.sqrt M}.indicator
            (fun w ↦ ENNReal.ofReal (∏ i : Fin k, (w i) ^ (-τ)) *
              ∫⁻ x in {x : Fin k → UnitAddTorus (Fin d) | 1 / 8 < ‖x j₀.1 - x i₀‖},
                ENNReal.ofReal (∏ p ∈ girgOffDiagPairs k,
                  girgConnProb d γ M (w p.1) (w p.2) ‖x p.1 - x p.2‖)
                ∂Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d)))) w
          ∂Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀)) ≤
        ENNReal.ofReal (C₂ * M ^ max (1 - η) (-δ / 2)) := by
  intro η δ
  have hk₀ : 0 < k := by omega
  have hη₁ : 1 < η := by have : 1 < min γ (τ - 1) := lt_min hγ (by linarith); dsimp [η]; linarith
  have hηγ : η ≤ γ := by have : min γ (τ - 1) ≤ γ := min_le_left _ _; dsimp [η]; linarith
  have hητ : η < τ - 1 := by
    have : min γ (τ - 1) ≤ τ - 1 := min_le_right _ _
    have : 1 < min γ (τ - 1) := lt_min hγ (by linarith)
    dsimp [η]; linarith
  have hδ : 0 < δ := by
    have hmul : (k : ℝ) * (3 - τ) < 2 := (lt_div_iff₀ (by linarith)).mp hk
    dsimp [δ]; linarith
  let E : ℝ := 2 * η - 5 + (3 - τ) * (k : ℝ)
  let C_hi : ℝ := (2 : ℝ) ^ d * (γ / (γ - 1))
  have hChi_pos : 0 < C_hi := mul_pos (by positivity) (div_pos (by linarith) (by linarith))
  have h8_pos : 0 < (8 : ℝ) ^ ((d : ℝ) * η) := Real.rpow_pos_of_pos (by norm_num) _
  let C_s : ℝ := 8 ^ ((d : ℝ) * η) * C_hi ^ (k - 2) * (τ - 1 - η)⁻¹ * ((τ - 2)⁻¹) ^ (k - 2) *
    (w₀ ^ (E + 1 + δ) * w₀ ^ (-max (E + 1 + δ) 0))
  have hCs_nn : 0 ≤ C_s := by
    have h1 : 0 < τ - 1 - η := by linarith
    have h2 : 0 < τ - 2 := by linarith
    have h3 : 0 < w₀ ^ (E + 1 + δ) := Real.rpow_pos_of_pos hw₀ _
    have h4 : 0 < w₀ ^ (-max (E + 1 + δ) 0) := Real.rpow_pos_of_pos hw₀ _
    dsimp [C_s]; positivity
  refine ⟨C_s * (w₀ ^ (-δ) / δ), mul_nonneg hCs_nn (div_nonneg (Real.rpow_nonneg hw₀.le _) hδ.le),
    fun i₀ j₀ {M} hM1 ↦ ?_⟩
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  let J := {j : Fin k // j ≠ i₀}
  let J' := {j : J // j ≠ j₀}
  let a : ℝ → ℝ≥0∞ := (Set.Ioc w₀ (Real.sqrt M)).indicator
    (fun t : ℝ ↦ ENNReal.ofReal ((8 ^ ((d : ℝ) * η) * C_hi ^ (k - 2)) *
      M ^ (1 - η) * (t ^ (-τ) * t ^ η * t ^ (k - 2))))
  let b : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ (Set.Ici t).indicator (fun r ↦ ENNReal.ofReal (r ^ (η - τ))) s
  let c : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ (Set.Ici t).indicator (fun r ↦ ENNReal.ofReal (r ^ (1 - τ))) s
  have ha_meas : Measurable a := ((measurable_const.mul
    (((measurable_id.pow_const (-τ)).mul (measurable_id.pow_const η)).mul
      (measurable_id.pow_const (k - 2)))).ennreal_ofReal).indicator measurableSet_Ioc
  have hpt : ∀ w : Fin k → ℝ,
      ENNReal.ofReal (M ^ (k - 1)) *
        {w | (w₀ < w i₀ ∧ ∀ j : Fin k, w i₀ ≤ w j) ∧ w i₀ ≤ Real.sqrt M}.indicator
          (fun w ↦ ENNReal.ofReal (∏ i : Fin k, (w i) ^ (-τ)) *
            ∫⁻ x in {x : Fin k → UnitAddTorus (Fin d) | 1 / 8 < ‖x j₀.1 - x i₀‖},
              ENNReal.ofReal (∏ p ∈ girgOffDiagPairs k,
                girgConnProb d γ M (w p.1) (w p.2) ‖x p.1 - x p.2‖)
              ∂Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d)))) w ≤
      a (w i₀) * b (w i₀) (w j₀.1) * ∏ j : J', c (w i₀) (w j.1.1) := fun w ↦ by
    by_cases hw : (w₀ < w i₀ ∧ ∀ j : Fin k, w i₀ ≤ w j) ∧ w i₀ ≤ Real.sqrt M
    · rw [Set.indicator_of_mem hw]
      have hw_pos : ∀ i : Fin k, 0 < w i := fun i ↦ (hw₀.trans hw.1.1).trans_le (hw.1.2 i)
      dsimp only [a, b, c]
      rw [Set.indicator_of_mem (s := Set.Ioc w₀ (Real.sqrt M)) ⟨hw.1.1, hw.2⟩,
        Set.indicator_of_mem (hw.1.2 j₀.1),
        Finset.prod_congr rfl fun j _ ↦ Set.indicator_of_mem (hw.1.2 j.1.1) _]
      have hslice := lintegral_torus_outer_slice_le hd hγ hM_pos i₀ j₀ (fun i ↦ (hw_pos i).le)
      have hj₀_le : min 1 ((8 ^ d * w i₀ * w j₀.1 / M) ^ γ) ≤
          8 ^ ((d : ℝ) * η) * M ^ (-η) * (w i₀) ^ η * (w j₀.1) ^ η := by
        have h8d_nn : (0 : ℝ) ≤ (8 : ℝ) ^ d := pow_nonneg (by norm_num) d
        refine (min_one_rpow_le_rpow
          (div_nonneg (mul_nonneg (mul_nonneg h8d_nn (hw_pos i₀).le) (hw_pos j₀.1).le)
            hM_pos.le) (by linarith) hηγ).trans_eq ?_
        have h8 : ((8 : ℝ) ^ d) ^ η = 8 ^ ((d : ℝ) * η) := by
          rw [← Real.rpow_natCast (8 : ℝ) d, ← Real.rpow_mul (by norm_num)]
        rw [div_eq_mul_inv,
          Real.mul_rpow (mul_nonneg (mul_nonneg h8d_nn (hw_pos i₀).le) (hw_pos j₀.1).le)
            (inv_nonneg.mpr hM_pos.le),
          Real.mul_rpow (mul_nonneg h8d_nn (hw_pos i₀).le) (hw_pos j₀.1).le,
          Real.mul_rpow h8d_nn (hw_pos i₀).le,
          h8, Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le]
        ring
      have hJ'_le : (∏ j : J', ENNReal.ofReal (C_hi * min 1 (w i₀ * w j.1.1 / M))) ≤
          ENNReal.ofReal (C_hi ^ (k - 2) * (M ^ (-1 : ℝ)) ^ (k - 2) * (w i₀) ^ (k - 2)) *
            ∏ j : J', ENNReal.ofReal (w j.1.1) := by
        calc (∏ j : J', ENNReal.ofReal (C_hi * min 1 (w i₀ * w j.1.1 / M)))
            ≤ ∏ j : J', ENNReal.ofReal ((C_hi * M ^ (-1 : ℝ) * w i₀) * w j.1.1) :=
              Finset.prod_le_prod fun j _ ↦ ENNReal.ofReal_le_ofReal (by
                calc C_hi * min 1 (w i₀ * w j.1.1 / M)
                    ≤ C_hi * (w i₀ * w j.1.1 / M) :=
                      mul_le_mul_of_nonneg_left (min_le_right 1 _) hChi_pos.le
                  _ = (C_hi * M ^ (-1 : ℝ) * w i₀) * w j.1.1 := by
                      rw [Real.rpow_neg_one, div_eq_mul_inv]; ring)
          _ = (∏ _ : J', ENNReal.ofReal (C_hi * M ^ (-1 : ℝ) * w i₀)) *
                ∏ j : J', ENNReal.ofReal (w j.1.1) := by
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun j _ ↦
                ENNReal.ofReal_mul (by have := hw_pos i₀; positivity)
          _ = ENNReal.ofReal (C_hi ^ (k - 2) * (M ^ (-1 : ℝ)) ^ (k - 2) * (w i₀) ^ (k - 2)) *
                ∏ j : J', ENNReal.ofReal (w j.1.1) := by
              rw [Finset.prod_const, Finset.card_univ, card_subtype_ne_twice i₀ j₀,
                ← ENNReal.ofReal_pow (by have := hw_pos i₀; positivity), mul_pow, mul_pow]
      have hprod_J' : (∏ j : J', ENNReal.ofReal ((w j.1.1) ^ (-τ))) *
            (∏ j : J', ENNReal.ofReal (w j.1.1)) =
          ∏ j : J', ENNReal.ofReal ((w j.1.1) ^ (1 - τ)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hw_pos j.1.1).le _),
          ← Real.rpow_add_one (hw_pos j.1.1).ne']
        congr 2; ring
      have hj₀_comb : ENNReal.ofReal ((w j₀.1) ^ (-τ)) *
            ENNReal.ofReal (8 ^ ((d : ℝ) * η) * M ^ (-η) * (w i₀) ^ η * (w j₀.1) ^ η) =
          ENNReal.ofReal (8 ^ ((d : ℝ) * η) * M ^ (-η) * (w i₀) ^ η) *
            ENNReal.ofReal ((w j₀.1) ^ (η - τ)) := by
        have h1 : 0 ≤ (w j₀.1) ^ (-τ) := Real.rpow_nonneg (hw_pos j₀.1).le _
        have h2 : 0 ≤ 8 ^ ((d : ℝ) * η) * M ^ (-η) * (w i₀) ^ η :=
          mul_nonneg (mul_nonneg h8_pos.le (Real.rpow_nonneg hM_pos.le _))
            (Real.rpow_nonneg (hw_pos i₀).le _)
        rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2]
        congr 1
        calc (w j₀.1) ^ (-τ) * (8 ^ ((d : ℝ) * η) * M ^ (-η) * (w i₀) ^ η * (w j₀.1) ^ η)
            = (8 ^ ((d : ℝ) * η) * M ^ (-η) * (w i₀) ^ η) *
                ((w j₀.1) ^ (-τ) * (w j₀.1) ^ η) := by ring
          _ = _ := by rw [← Real.rpow_add (hw_pos j₀.1)]; ring_nf
      have hM_comb : M ^ (k - 1) * M ^ (-η) * (M ^ (-1 : ℝ)) ^ (k - 2) = M ^ (1 - η) := by
        rw [← Real.rpow_natCast M (k - 1), ← Real.rpow_natCast (M ^ (-1 : ℝ)) (k - 2),
          ← Real.rpow_mul hM_pos.le, ← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos,
          Nat.cast_sub hk₀, Nat.cast_sub hk₂]
        congr 1; push_cast; ring
      have hscal : ENNReal.ofReal (M ^ (k - 1)) * ENNReal.ofReal ((w i₀) ^ (-τ)) *
            ENNReal.ofReal (8 ^ ((d : ℝ) * η) * M ^ (-η) * (w i₀) ^ η) *
            ENNReal.ofReal (C_hi ^ (k - 2) * (M ^ (-1 : ℝ)) ^ (k - 2) * (w i₀) ^ (k - 2)) =
          ENNReal.ofReal ((8 ^ ((d : ℝ) * η) * C_hi ^ (k - 2)) *
            M ^ (1 - η) * ((w i₀) ^ (-τ) * (w i₀) ^ η * (w i₀) ^ (k - 2))) := by
        have hwi : 0 < w i₀ := hw_pos i₀
        have h1 : 0 ≤ 8 ^ ((d : ℝ) * η) * M ^ (-η) * w i₀ ^ η :=
          mul_nonneg (mul_nonneg h8_pos.le (Real.rpow_nonneg hM_pos.le _))
            (Real.rpow_nonneg hwi.le _)
        rw [← ENNReal.ofReal_mul (pow_nonneg hM_pos.le _),
          ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hM_pos.le _) (Real.rpow_nonneg hwi.le _)),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (pow_nonneg hM_pos.le _)
            (Real.rpow_nonneg hwi.le _)) h1)]
        congr 1
        calc M ^ (k - 1) * (w i₀) ^ (-τ) * (8 ^ ((d : ℝ) * η) * M ^ (-η) * (w i₀) ^ η) *
              (C_hi ^ (k - 2) * (M ^ (-1 : ℝ)) ^ (k - 2) * (w i₀) ^ (k - 2))
            = (8 ^ ((d : ℝ) * η) * C_hi ^ (k - 2)) *
                (M ^ (k - 1) * M ^ (-η) * (M ^ (-1 : ℝ)) ^ (k - 2)) *
                ((w i₀) ^ (-τ) * (w i₀) ^ η * (w i₀) ^ (k - 2)) := by ring
          _ = _ := by rw [hM_comb]
      calc ENNReal.ofReal (M ^ (k - 1)) * (ENNReal.ofReal (∏ i, (w i) ^ (-τ)) * _)
          ≤ ENNReal.ofReal (M ^ (k - 1)) * (ENNReal.ofReal (∏ i, (w i) ^ (-τ)) *
              (ENNReal.ofReal (8 ^ ((d : ℝ) * η) * M ^ (-η) * (w i₀) ^ η * (w j₀.1) ^ η) *
                (ENNReal.ofReal (C_hi ^ (k - 2) * (M ^ (-1 : ℝ)) ^ (k - 2) * (w i₀) ^ (k - 2)) *
                  ∏ j : J', ENNReal.ofReal (w j.1.1)))) :=
            mul_le_mul le_rfl (mul_le_mul le_rfl (hslice.trans (mul_le_mul
              (ENNReal.ofReal_le_ofReal hj₀_le) hJ'_le zero_le zero_le)) zero_le zero_le)
              zero_le zero_le
        _ = (ENNReal.ofReal (M ^ (k - 1)) * ENNReal.ofReal ((w i₀) ^ (-τ)) *
              ENNReal.ofReal (8 ^ ((d : ℝ) * η) * M ^ (-η) * (w i₀) ^ η) *
              ENNReal.ofReal (C_hi ^ (k - 2) * (M ^ (-1 : ℝ)) ^ (k - 2) * (w i₀) ^ (k - 2))) *
              ENNReal.ofReal ((w j₀.1) ^ (η - τ)) *
              ((∏ j : J', ENNReal.ofReal ((w j.1.1) ^ (-τ))) *
                (∏ j : J', ENNReal.ofReal (w j.1.1))) := by
            rw [ofReal_prod_rpow_split i₀ j₀ hw_pos τ]
            calc ENNReal.ofReal (M ^ (k - 1)) *
                  (ENNReal.ofReal ((w i₀) ^ (-τ)) * ENNReal.ofReal ((w j₀.1) ^ (-τ)) *
                    (∏ j : J', ENNReal.ofReal ((w j.1.1) ^ (-τ))) *
                    (ENNReal.ofReal (8 ^ ((d : ℝ) * η) * M ^ (-η) * (w i₀) ^ η * (w j₀.1) ^ η) *
                      (ENNReal.ofReal
                          (C_hi ^ (k - 2) * (M ^ (-1 : ℝ)) ^ (k - 2) * (w i₀) ^ (k - 2)) *
                        ∏ j : J', ENNReal.ofReal (w j.1.1))))
                = ENNReal.ofReal (M ^ (k - 1)) * ENNReal.ofReal ((w i₀) ^ (-τ)) *
                    (ENNReal.ofReal ((w j₀.1) ^ (-τ)) *
                      ENNReal.ofReal (8 ^ ((d : ℝ) * η) * M ^ (-η) * (w i₀) ^ η * (w j₀.1) ^ η)) *
                    ENNReal.ofReal (C_hi ^ (k - 2) * (M ^ (-1 : ℝ)) ^ (k - 2) * (w i₀) ^ (k - 2)) *
                    ((∏ j : J', ENNReal.ofReal ((w j.1.1) ^ (-τ))) *
                      ∏ j : J', ENNReal.ofReal (w j.1.1)) := by ring
              _ = _ := by rw [hj₀_comb]; ring
        _ = _ := by rw [hscal, hprod_J']
    · rw [Set.indicator_of_notMem hw]; simp
  have hGw_sm : Measurable (fun w : Fin k → ℝ ↦
      ENNReal.ofReal (∏ i : Fin k, (w i) ^ (-τ)) *
        ∫⁻ x in {x : Fin k → UnitAddTorus (Fin d) | 1 / 8 < ‖x j₀.1 - x i₀‖},
          ENNReal.ofReal (∏ p ∈ girgOffDiagPairs k,
            girgConnProb d γ M (w p.1) (w p.2) ‖x p.1 - x p.2‖)
          ∂Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d)))) :=
    ((Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i).pow_const (-τ)).ennreal_ofReal).mul
      ((measurable_ofReal_girgTupleProd_torus d k γ M).lintegral_prod_right' (ν := _))
  have hS_sm : MeasurableSet {w : Fin k → ℝ |
      (w₀ < w i₀ ∧ ∀ j : Fin k, w i₀ ≤ w j) ∧ w i₀ ≤ Real.sqrt M} := by
    have hEq : {w : Fin k → ℝ |
        (w₀ < w i₀ ∧ ∀ j : Fin k, w i₀ ≤ w j) ∧ w i₀ ≤ Real.sqrt M} =
        (((fun w : Fin k → ℝ ↦ w i₀) ⁻¹' Set.Ioi w₀) ∩
          ⋂ j : Fin k, {w : Fin k → ℝ | w i₀ ≤ w j}) ∩
          ((fun w : Fin k → ℝ ↦ w i₀) ⁻¹' Set.Iic (Real.sqrt M)) := by
      ext w; simp
    rw [hEq]
    exact ((measurableSet_Ioi.preimage (measurable_pi_apply i₀)).inter
      (MeasurableSet.iInter fun j ↦
        (isClosed_le (continuous_apply i₀) (continuous_apply j)).measurableSet)).inter
      (measurableSet_Iic.preimage (measurable_pi_apply i₀))
  rw [← lintegral_const_mul _ (hGw_sm.indicator hS_sm)]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_splitAt_twice i₀ j₀ a ha_meas b (measurable_uncurry_Ici_rpow (η - τ))
    c (measurable_uncurry_Ici_rpow (1 - τ))]
  have houter_t : (∫⁻ t : ℝ, a t * (∫⁻ s in Set.Ioi w₀, b t s) *
        (∫⁻ s in Set.Ioi w₀, c t s) ^ (k - 2) ∂volume.restrict (Set.Ioi w₀)) ≤
      ∫⁻ t : ℝ, ENNReal.ofReal (C_s * M ^ max (1 - η) (-δ / 2)) * ENNReal.ofReal (t ^ (-1 - δ))
        ∂volume.restrict (Set.Ioi w₀) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t (ht : w₀ < t) ↦ ?_
    by_cases htM : t ≤ Real.sqrt M
    · have ht_pos : 0 < t := hw₀.trans ht
      have hb_eq : (∫⁻ s in Set.Ioi w₀, b t s) =
          ENNReal.ofReal (t ^ (η - τ + 1) / (τ - 1 - η)) := by
        rw [lintegral_Ioi_indicator_Ici_rpow hw₀ ht.le (by linarith)]; congr 2; ring
      have hc_eq : (∫⁻ s in Set.Ioi w₀, c t s) = ENNReal.ofReal (t ^ (2 - τ) / (τ - 2)) := by
        rw [lintegral_Ioi_indicator_Ici_rpow hw₀ ht.le (by linarith)]
        congr 1; rw [show 1 - τ + 1 = 2 - τ by ring, show -(2 - τ) = τ - 2 by ring]
      have hτ1 : 0 < τ - 1 - η := by linarith
      have hτ2' : 0 < τ - 2 := by linarith
      dsimp only [a]
      have h1_nn : 0 ≤ 8 ^ ((d : ℝ) * η) * C_hi ^ (k - 2) * M ^ (1 - η) *
          (t ^ (-τ) * t ^ η * t ^ (k - 2)) :=
        mul_nonneg (mul_nonneg (mul_nonneg h8_pos.le (pow_nonneg hChi_pos.le _))
          (Real.rpow_nonneg hM_pos.le _))
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.rpow_nonneg ht_pos.le _))
            (pow_nonneg ht_pos.le _))
      have h2_nn : 0 ≤ t ^ (η - τ + 1) / (τ - 1 - η) :=
        div_nonneg (Real.rpow_nonneg ht_pos.le _) hτ1.le
      rw [Set.indicator_of_mem (s := Set.Ioc w₀ (Real.sqrt M)) ⟨ht, htM⟩, hb_eq, hc_eq,
        ← ENNReal.ofReal_pow (div_nonneg (Real.rpow_nonneg ht_pos.le _) hτ2'.le),
        ← ENNReal.ofReal_mul h1_nn, ← ENNReal.ofReal_mul (mul_nonneg h1_nn h2_nn),
        ← ENNReal.ofReal_mul (mul_nonneg hCs_nn (Real.rpow_nonneg hM_pos.le _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have ht_comb : t ^ (-τ) * t ^ η * t ^ (k - 2) * t ^ (η - τ + 1) * (t ^ (2 - τ)) ^ (k - 2) =
          t ^ E := by
        rw [← Real.rpow_natCast t (k - 2), ← Real.rpow_natCast (t ^ (2 - τ)) (k - 2),
          ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos,
          ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos, Nat.cast_sub hk₂, Nat.cast_two]
        congr 1; dsimp [E]; ring
      have hstep := outer_small_bound_step hw₀ hM1 ht htM (k := k) (τ := τ) (η := η)
      dsimp only [δ, E] at hstep
      have hpre_nn : 0 ≤ 8 ^ ((d : ℝ) * η) * C_hi ^ (k - 2) * (τ - 1 - η)⁻¹ *
          ((τ - 2)⁻¹) ^ (k - 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg h8_pos.le (pow_nonneg hChi_pos.le _))
          (inv_nonneg.mpr hτ1.le)) (pow_nonneg (inv_nonneg.mpr hτ2'.le) _)
      calc (8 ^ ((d : ℝ) * η) * C_hi ^ (k - 2)) * M ^ (1 - η) *
            (t ^ (-τ) * t ^ η * t ^ (k - 2)) * (t ^ (η - τ + 1) / (τ - 1 - η)) *
            (t ^ (2 - τ) / (τ - 2)) ^ (k - 2)
          = (8 ^ ((d : ℝ) * η) * C_hi ^ (k - 2) * (τ - 1 - η)⁻¹ * ((τ - 2)⁻¹) ^ (k - 2)) *
              (M ^ (1 - η) * (t ^ (-τ) * t ^ η * t ^ (k - 2) *
                t ^ (η - τ + 1) * (t ^ (2 - τ)) ^ (k - 2))) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow]; ring
        _ = (8 ^ ((d : ℝ) * η) * C_hi ^ (k - 2) * (τ - 1 - η)⁻¹ * ((τ - 2)⁻¹) ^ (k - 2)) *
              (M ^ (1 - η) * t ^ E) := by rw [ht_comb]
        _ ≤ (8 ^ ((d : ℝ) * η) * C_hi ^ (k - 2) * (τ - 1 - η)⁻¹ * ((τ - 2)⁻¹) ^ (k - 2)) *
              ((w₀ ^ (E + 1 + δ) * w₀ ^ (-max (E + 1 + δ) 0)) *
                M ^ max (1 - η) (-δ / 2) * t ^ (-1 - δ)) :=
              mul_le_mul_of_nonneg_left hstep hpre_nn
        _ = _ := by dsimp only [C_s]; ring
    · dsimp only [a]
      rw [Set.indicator_of_notMem (s := Set.Ioc w₀ (Real.sqrt M)) (fun h ↦ htM h.2)]; simp
  refine houter_t.trans ?_
  have hm_t : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-1 - δ))) :=
    (measurable_id.pow_const (-1 - δ)).ennreal_ofReal
  rw [lintegral_const_mul _ hm_t,
    TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hw₀,
    ← ENNReal.ofReal_mul (mul_nonneg hCs_nn (Real.rpow_nonneg hM_pos.le _))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hδ_neg : -1 - δ + 1 = -δ := by ring
  rw [hδ_neg, neg_div_neg_eq]; dsimp only [C_s]; ring

/-! ### 2. Decay of the Torus Wraparound Tail Integral -/

/-- Torus wraparound tail decay: for $d > 0$, $w_0 > 0$, $\tau \in (2, 3)$, $\gamma > 1$,
$k \ge 2$, and $k < 2 / (3 - \tau)$, the rescaled outer-torus integral over `girgTorusOuterSet`
converges to `0` as `n → ∞`. -/
theorem tendsto_girgTorusOuter_tail {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₂ : 2 ≤ k)
    (hk : (k : ℝ) < 2 / (3 - τ)) :
    Filter.Tendsto (fun n : ℕ ↦
      ((n : ℝ) * girgMean w₀ τ) ^ (k - 1) *
        ∫ w : Fin k → ℝ, (∏ i : Fin k, (w i) ^ (-τ)) *
          (∫ x in girgTorusOuterSet d k (by omega),
            ∏ p ∈ girgOffDiagPairs k,
              girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (w p.1) (w p.2) ‖x p.1 - x p.2‖
            ∂Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d))))
          ∂Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀))
      Filter.atTop (nhds 0) := by
  have hk₀ : 0 < k := by omega
  have hμ : 0 < girgMean w₀ τ := girgMean_pos hw₀ hτ₂
  let νW : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀)
  let _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  let μX : Measure (Fin k → UnitAddTorus (Fin d)) :=
    Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d)))
  have hint_w : Integrable (fun w : Fin k → ℝ ↦ ∏ i : Fin k, (w i) ^ (-τ)) νW :=
    Integrable.fintype_prod (f := fun (_ : Fin k) (t : ℝ) ↦ t ^ (-τ))
      (μ := fun _ ↦ volume.restrict (Set.Ioi w₀))
      fun _ ↦ integrableOn_Ioi_rpow_of_lt (by linarith) hw₀
  set η : ℝ := (1 + min γ (τ - 1)) / 2
  have hη₁ : 1 < η := by have : 1 < min γ (τ - 1) := lt_min hγ (by linarith); dsimp [η]; linarith
  set δ : ℝ := 1 - (3 - τ) * (k : ℝ) / 2
  have hδ : 0 < δ := by
    have hmul : (k : ℝ) * (3 - τ) < 2 := (lt_div_iff₀ (by linarith)).mp hk
    dsimp [δ]; linarith
  obtain ⟨C₁, hC₁, hlarge_all⟩ := lintegral_outer_large_le hd hw₀ hτ₂ hγ hk₂
  obtain ⟨C₂, hC₂, hsmall_all⟩ := lintegral_outer_small_le hd hw₀ hτ₂ hτ₃ hγ hk₂ hk
  set K₁ : ℝ := (k : ℝ) * ((k - 1 : ℕ) : ℝ) * C₁
  set K₂ : ℝ := (k : ℝ) * ((k - 1 : ℕ) : ℝ) * C₂
  have hM_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * girgMean w₀ τ) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hμ tendsto_natCast_atTop_atTop
  have hupper_tendsto : Filter.Tendsto (fun n : ℕ ↦
      K₁ * ((n : ℝ) * girgMean w₀ τ) ^ ((3 - τ) * (k : ℝ) / 2 - 1) +
        K₂ * ((n : ℝ) * girgMean w₀ τ) ^ max (1 - η) (-δ / 2))
      Filter.atTop (nhds 0) := by
    have hexp1 : 0 < -((3 - τ) * (k : ℝ) / 2 - 1) := by
      have hmul : (k : ℝ) * (3 - τ) < 2 := (lt_div_iff₀ (by linarith)).mp hk
      linarith
    have h1 : Filter.Tendsto (fun n : ℕ ↦
        ((n : ℝ) * girgMean w₀ τ) ^ (-(-((3 - τ) * (k : ℝ) / 2 - 1)))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hexp1).comp hM_tendsto
    have h2 : Filter.Tendsto (fun n : ℕ ↦
        ((n : ℝ) * girgMean w₀ τ) ^ (-(-max (1 - η) (-δ / 2)))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (neg_pos.mpr (max_lt (by linarith) (by linarith)))).comp hM_tendsto
    simp_rw [neg_neg] at h1 h2
    simpa using (h1.const_mul K₁).add (h2.const_mul K₂)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto
    (Eventually.of_forall fun n ↦ mul_nonneg (pow_nonneg (by positivity) _)
      (integral_nonneg_of_ae (by
        filter_upwards [ae_forall_gt_pi_Ioi_torus w₀ k] with w hw
        exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hw₀.trans (hw i)).le _)
          (setIntegral_nonneg (measurableSet_girgTorusOuterSet d k hk₀) fun x _ ↦
            Finset.prod_nonneg fun _ _ ↦ girgConnProb_nonneg ..)))) ?_
  filter_upwards [(tendsto_atTop.mp hM_tendsto) (max 1 (w₀ ^ 2))] with n hM_ge
  set M : ℝ := (n : ℝ) * girgMean w₀ τ
  have hM1 : 1 ≤ M := (le_max_left 1 (w₀ ^ 2)).trans hM_ge
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hrhs_nn : 0 ≤ K₁ * M ^ ((3 - τ) * (k : ℝ) / 2 - 1) + K₂ * M ^ max (1 - η) (-δ / 2) :=
    add_nonneg (mul_nonneg (by dsimp [K₁]; positivity) (Real.rpow_nonneg hM_pos.le _))
      (mul_nonneg (by dsimp [K₂]; positivity) (Real.rpow_nonneg hM_pos.le _))
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn]
  let innerX : (Fin k → ℝ) → ℝ := fun w ↦
    ∫ x in girgTorusOuterSet d k hk₀,
      ∏ p ∈ girgOffDiagPairs k, girgConnProb d γ M (w p.1) (w p.2) ‖x p.1 - x p.2‖ ∂μX
  let innerL : (Fin k → ℝ) → ℝ≥0∞ := fun w ↦
    ∫⁻ x in girgTorusOuterSet d k hk₀,
      ENNReal.ofReal (∏ p ∈ girgOffDiagPairs k,
        girgConnProb d γ M (w p.1) (w p.2) ‖x p.1 - x p.2‖) ∂μX
  have hinnerL_meas : Measurable innerL :=
    (measurable_ofReal_girgTupleProd_torus d k γ M).lintegral_prod_right'
  have hx_int : ∀ w : Fin k → ℝ, IntegrableOn (fun x : Fin k → UnitAddTorus (Fin d) ↦
      ∏ p ∈ girgOffDiagPairs k, girgConnProb d γ M (w p.1) (w p.2) ‖x p.1 - x p.2‖)
      (girgTorusOuterSet d k hk₀) μX := fun w ↦
    (Integrable.of_bound ((Finset.measurable_prod _ fun p _ ↦ by
      simp_rw [← dist_eq_norm]
      exact (measurable_girgConnProb d γ M).comp
        (measurable_const.prodMk (measurable_const.prodMk
          (continuous_dist.measurable.comp
            ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)))))
      ).aestronglyMeasurable) 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ girgConnProb_nonneg ..)]
      exact Finset.prod_le_one₀ (fun _ _ ↦ girgConnProb_nonneg ..)
        (fun _ _ ↦ girgConnProb_le_one ..))).integrableOn
  have hinner_eq : ∀ w : Fin k → ℝ, ENNReal.ofReal (innerX w) = innerL w := fun w ↦
    ofReal_integral_eq_lintegral_ofReal (hx_int w)
      (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ girgConnProb_nonneg ..)
  have hgw_int : Integrable (fun w : Fin k → ℝ ↦ (∏ i : Fin k, (w i) ^ (-τ)) * innerX w) νW := by
    have hm_prod :
        Measurable (fun w : Fin k → ℝ ↦ (∏ i : Fin k, (w i) ^ (-τ)) * (innerL w).toReal) :=
      (Finset.measurable_prod (Finset.univ : Finset (Fin k)) fun i _ ↦
        (measurable_pi_apply i).pow_const (-τ)).mul hinnerL_meas.ennreal_toReal
    have hae_meas : AEStronglyMeasurable
        (fun w : Fin k → ℝ ↦ (∏ i : Fin k, (w i) ^ (-τ)) * innerX w) νW := by
      refine AEStronglyMeasurable.congr hm_prod.aestronglyMeasurable ?_
      filter_upwards [ae_forall_gt_pi_Ioi_torus w₀ k] with w _
      rw [← hinner_eq w, ENNReal.toReal_ofReal (setIntegral_nonneg
        (measurableSet_girgTorusOuterSet d k hk₀) fun _ _ ↦
          Finset.prod_nonneg fun _ _ ↦ girgConnProb_nonneg ..)]
    refine hint_w.mono' hae_meas ?_
    filter_upwards [ae_forall_gt_pi_Ioi_torus w₀ k] with w hw
    have hw_nn : 0 ≤ ∏ i : Fin k, (w i) ^ (-τ) :=
      Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hw₀.trans (hw i)).le _
    have hix_nn : 0 ≤ innerX w := setIntegral_nonneg (measurableSet_girgTorusOuterSet d k hk₀)
      fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ girgConnProb_nonneg ..
    have hix_le : innerX w ≤ 1 := by
      calc innerX w ≤ ∫ _ in girgTorusOuterSet d k hk₀, (1 : ℝ) ∂μX :=
            setIntegral_mono_on (hx_int w) (integrableOn_const (hs := measure_ne_top _ _))
              (measurableSet_girgTorusOuterSet d k hk₀)
              (fun _ _ ↦ Finset.prod_le_one₀ (fun _ _ ↦ girgConnProb_nonneg ..)
                (fun _ _ ↦ girgConnProb_le_one ..))
        _ = μX.real (girgTorusOuterSet d k hk₀) := by simp
        _ ≤ 1 := by
            rw [measureReal_def]
            exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    rw [Real.norm_of_nonneg (mul_nonneg hw_nn hix_nn)]
    exact mul_le_of_le_one_right hw_nn hix_le
  have hofReal_I : ENNReal.ofReal (M ^ (k - 1) * ∫ w : Fin k → ℝ, (∏ i : Fin k, (w i) ^ (-τ)) *
        innerX w ∂νW) =
      ENNReal.ofReal (M ^ (k - 1)) *
        ∫⁻ w : Fin k → ℝ, ENNReal.ofReal (∏ i : Fin k, (w i) ^ (-τ)) * innerL w ∂νW := by
    rw [ENNReal.ofReal_mul (pow_nonneg hM_pos.le _),
      ofReal_integral_eq_lintegral_ofReal hgw_int (by
        filter_upwards [ae_forall_gt_pi_Ioi_torus w₀ k] with w hw
        exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hw₀.trans (hw i)).le _)
          (setIntegral_nonneg (measurableSet_girgTorusOuterSet d k hk₀) fun _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ girgConnProb_nonneg ..))]
    congr 1; refine lintegral_congr_ae ?_
    filter_upwards [ae_forall_gt_pi_Ioi_torus w₀ k] with w hw
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hw₀.trans (hw i)).le _),
      hinner_eq w]
  rw [hofReal_I]
  let S : Fin k → Set (Fin k → ℝ) := fun i₀ ↦ {w | w₀ < w i₀ ∧ ∀ j : Fin k, w i₀ ≤ w j}
  have hS_meas : ∀ i₀ : Fin k, MeasurableSet (S i₀) := fun i₀ ↦ by
    have hEq : S i₀ = ((fun w : Fin k → ℝ ↦ w i₀) ⁻¹' Set.Ioi w₀) ∩
        ⋂ j : Fin k, {w : Fin k → ℝ | w i₀ ≤ w j} := by ext w; simp [S]
    rw [hEq]
    exact (measurableSet_Ioi.preimage (measurable_pi_apply i₀)).inter
      (MeasurableSet.iInter fun j ↦
        (isClosed_le (continuous_apply i₀) (continuous_apply j)).measurableSet)
  let Fw : (Fin k → ℝ) → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (∏ i : Fin k, (w i) ^ (-τ)) * innerL w
  have hFw_meas : Measurable Fw :=
    ((Finset.measurable_prod _ fun i _ ↦
      (measurable_pi_apply i).pow_const (-τ)).ennreal_ofReal).mul hinnerL_meas
  have hcover : Fw ≤ᵐ[νW] fun w ↦ ∑ i₀ : Fin k, (S i₀).indicator Fw w := by
    filter_upwards [ae_forall_gt_pi_Ioi_torus w₀ k] with w hw
    obtain ⟨i₀, _, hi₀_min⟩ :=
      Finset.exists_min_image Finset.univ w ⟨Fin.mk 0 hk₀, Finset.mem_univ _⟩
    have hmem : w ∈ S i₀ := ⟨hw i₀, fun j ↦ hi₀_min j (Finset.mem_univ j)⟩
    exact (Set.indicator_of_mem hmem Fw).symm.trans_le
      (Finset.single_le_sum (f := fun j : Fin k ↦ (S j).indicator Fw w)
        (fun _ _ ↦ zero_le) (Finset.mem_univ i₀))
  have h1_nn : 0 ≤ C₁ * M ^ ((3 - τ) * (k : ℝ) / 2 - 1) :=
    mul_nonneg hC₁ (Real.rpow_nonneg hM_pos.le _)
  have h2_nn : 0 ≤ C₂ * M ^ max (1 - η) (-δ / 2) :=
    mul_nonneg hC₂ (Real.rpow_nonneg hM_pos.le _)
  have hslice_bound : ∀ i₀ : Fin k,
      ENNReal.ofReal (M ^ (k - 1)) * (∫⁻ w, (S i₀).indicator Fw w ∂νW) ≤
        ENNReal.ofReal (((k - 1 : ℕ) : ℝ) *
          (C₁ * M ^ ((3 - τ) * (k : ℝ) / 2 - 1) + C₂ * M ^ max (1 - η) (-δ / 2))) := fun i₀ ↦ by
    let J := {j : Fin k // j ≠ i₀}
    let sliceL : J → (Fin k → ℝ) → ℝ≥0∞ := fun j₀ w ↦
      ∫⁻ x in {x : Fin k → UnitAddTorus (Fin d) | 1 / 8 < ‖x j₀.1 - x i₀‖},
        ENNReal.ofReal (∏ p ∈ girgOffDiagPairs k,
          girgConnProb d γ M (w p.1) (w p.2) ‖x p.1 - x p.2‖) ∂μX
    have hsliceL_meas : ∀ j₀ : J, Measurable (sliceL j₀) := fun j₀ ↦
      (measurable_ofReal_girgTupleProd_torus d k γ M).lintegral_prod_right' (ν := μX.restrict _)
    have hinner_union : ∀ w : Fin k → ℝ, innerL w ≤ ∑ j₀ : J, sliceL j₀ w := fun w ↦
      (lintegral_mono_set (girgTorusOuterSet_subset_iUnion hk₀ i₀)).trans
        ((lintegral_iUnion_le _ _).trans_eq (tsum_fintype _))
    have hpair_bound : ∀ j₀ : J,
        ENNReal.ofReal (M ^ (k - 1)) *
          (∫⁻ w, (S i₀).indicator (fun w ↦ ENNReal.ofReal (∏ i : Fin k, (w i) ^ (-τ)) *
            sliceL j₀ w) w ∂νW) ≤
          ENNReal.ofReal (C₁ * M ^ ((3 - τ) * (k : ℝ) / 2 - 1) + C₂ * M ^ max (1 - η) (-δ / 2)) :=
      fun j₀ ↦ by
        let S_large : Set (Fin k → ℝ) :=
          {w | (w₀ < w i₀ ∧ ∀ j : Fin k, w i₀ ≤ w j) ∧ Real.sqrt M < w i₀}
        let S_small : Set (Fin k → ℝ) :=
          {w | (w₀ < w i₀ ∧ ∀ j : Fin k, w i₀ ≤ w j) ∧ w i₀ ≤ Real.sqrt M}
        let Gw : (Fin k → ℝ) → ℝ≥0∞ := fun w ↦
          ENNReal.ofReal (∏ i : Fin k, (w i) ^ (-τ)) * sliceL j₀ w
        have hGw_meas : Measurable Gw :=
          ((Finset.measurable_prod _ fun i _ ↦
            (measurable_pi_apply i).pow_const (-τ)).ennreal_ofReal).mul (hsliceL_meas j₀)
        have hS_small_meas : MeasurableSet S_small :=
          (hS_meas i₀).inter (isClosed_le (continuous_apply i₀) continuous_const).measurableSet
        have hsplit_S : ∀ w : Fin k → ℝ,
            (S i₀).indicator Gw w ≤ S_large.indicator Gw w + S_small.indicator Gw w := fun w ↦ by
          by_cases hw : w ∈ S i₀
          · rw [Set.indicator_of_mem hw]
            by_cases hlt : Real.sqrt M < w i₀
            · rw [Set.indicator_of_mem (s := S_large) ⟨hw, hlt⟩]; exact le_self_add
            · rw [Set.indicator_of_mem (s := S_small) ⟨hw, not_lt.mp hlt⟩]; exact le_add_self
          · rw [Set.indicator_of_notMem hw]; exact zero_le
        calc ENNReal.ofReal (M ^ (k - 1)) * ∫⁻ w, (S i₀).indicator Gw w ∂νW
            ≤ ENNReal.ofReal (M ^ (k - 1)) *
                ∫⁻ w, (S_large.indicator Gw w + S_small.indicator Gw w) ∂νW :=
              mul_le_mul le_rfl (lintegral_mono hsplit_S) zero_le zero_le
          _ = ENNReal.ofReal (M ^ (k - 1)) * ∫⁻ w, S_large.indicator Gw w ∂νW +
                ENNReal.ofReal (M ^ (k - 1)) * ∫⁻ w, S_small.indicator Gw w ∂νW := by
              rw [lintegral_add_right _ (hGw_meas.indicator hS_small_meas), mul_add]
          _ ≤ _ := by
              rw [ENNReal.ofReal_add h1_nn h2_nn]
              exact add_le_add (hlarge_all i₀ j₀ hM1) (hsmall_all i₀ j₀ hM1)
    have hcardJ : Fintype.card J = k - 1 := by
      rw [Fintype.card_subtype_compl (fun j : Fin k ↦ j = i₀), Fintype.card_fin,
        Fintype.card_subtype_eq]
    have hsum_le : (∫⁻ w, (S i₀).indicator Fw w ∂νW) ≤
        ∑ j₀ : J, ∫⁻ w, (S i₀).indicator (fun w ↦ ENNReal.ofReal (∏ i : Fin k, (w i) ^ (-τ)) *
          sliceL j₀ w) w ∂νW := by
      refine (lintegral_mono fun w ↦ ?_).trans_eq (lintegral_finsetSum Finset.univ fun j₀ _ ↦
        (((Finset.measurable_prod _ fun i _ ↦
          (measurable_pi_apply i).pow_const (-τ)).ennreal_ofReal).mul
          (hsliceL_meas j₀)).indicator (hS_meas i₀))
      by_cases hw : w ∈ S i₀
      · rw [Set.indicator_of_mem hw]
        simp_rw [Set.indicator_of_mem hw]
        dsimp only [Fw]
        exact (mul_le_mul le_rfl (hinner_union w) zero_le zero_le).trans_eq (Finset.mul_sum _ _ _)
      · rw [Set.indicator_of_notMem hw]; exact zero_le
    calc ENNReal.ofReal (M ^ (k - 1)) * ∫⁻ w, (S i₀).indicator Fw w ∂νW
        ≤ ∑ j₀ : J, (ENNReal.ofReal (M ^ (k - 1)) *
            ∫⁻ w, (S i₀).indicator (fun w ↦ ENNReal.ofReal (∏ i : Fin k, (w i) ^ (-τ)) *
              sliceL j₀ w) w ∂νW) :=
          (mul_le_mul le_rfl hsum_le zero_le zero_le).trans_eq (Finset.mul_sum _ _ _)
      _ ≤ ∑ _ : J, ENNReal.ofReal
            (C₁ * M ^ ((3 - τ) * (k : ℝ) / 2 - 1) + C₂ * M ^ max (1 - η) (-δ / 2)) :=
          Finset.sum_le_sum fun j₀ _ ↦ hpair_bound j₀
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, hcardJ, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  calc ENNReal.ofReal (M ^ (k - 1)) * ∫⁻ w, Fw w ∂νW
      ≤ ENNReal.ofReal (M ^ (k - 1)) * ∫⁻ w, ∑ i₀ : Fin k, (S i₀).indicator Fw w ∂νW :=
        mul_le_mul le_rfl (lintegral_mono_ae hcover) zero_le zero_le
    _ = ∑ i₀ : Fin k, (ENNReal.ofReal (M ^ (k - 1)) * ∫⁻ w, (S i₀).indicator Fw w ∂νW) := by
        rw [lintegral_finsetSum Finset.univ fun i₀ _ ↦ hFw_meas.indicator (hS_meas i₀),
          Finset.mul_sum]
    _ ≤ ∑ _ : Fin k, ENNReal.ofReal (((k - 1 : ℕ) : ℝ) *
          (C₁ * M ^ ((3 - τ) * (k : ℝ) / 2 - 1) + C₂ * M ^ max (1 - η) (-δ / 2))) :=
        Finset.sum_le_sum fun i₀ _ ↦ hslice_bound i₀
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; dsimp only [K₁, K₂]; ring

end Papers.arxiv_2106_01875

end

end
