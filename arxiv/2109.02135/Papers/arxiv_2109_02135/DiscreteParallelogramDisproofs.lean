module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhituo Wang, "On the sector counting
   lemma", arXiv:2109.02135 (v3), https://arxiv.org/abs/2109.02135, DOI:
   https://doi.org/10.1007/s11005-021-01463-5. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02135.ParallelogramDisproofs
public import Papers.arxiv_2109_02135.PreimagePacking
public import Papers.arxiv_2109_02135.SectorCounting

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Discrete Parallelogram Preimage Disproofs (`\label{main3}`)

Formalization of the discrete rectangle preimage counting bound Lemma `\label{main3}`
(`LMPrevised1.tex`, lines 490–503) in Section 4.1 of Zhituo Wang, *"On the sector counting lemma"*
(`arXiv:2109.02135v3`), under standard Lean axioms:

1. `not_main3_separatedProdSet`: strengthened disproof showing that even on a `C^∞` `D₃`
   quasi-symmetric strictly convex Fermi curve (`oscillatorySymmetricCurve`), with `0 < ω₁ < ω₂/2`,
   `p ∈ F`, and intersecting with `separatedProdSet F ω₁ ω₂ p`, the discrete rectangle preimage
   bound `#(Φ⁻¹(A) ∩ \tilde{\mathcal{M}} ∩ (Γ × Γ)) ≤ (K / (ω₁ ε²)) (L₁ + ε ω₂) (L₂ + ε)` fails.
2. `not_main3`: disproof of the verbatim Lemma `\label{main3}` statement
   `#(Φ⁻¹(A) ∩ (F × F) ∩ (Γ × Γ)) ≤ (K / (ω₁ ε²)) (L₁ + ε ω₂) (L₂ + ε)`.

## Main declarations

* `Papers.arxiv_2109_02135.not_main3_separatedProdSet`,
  `Papers.arxiv_2109_02135.not_main3`.

## Source correspondence

* `LMPrevised1.tex`, Section 4.1:
  - Lemma `\label{main3}` (lines 490–503): refuted in `not_main3_separatedProdSet` and `not_main3`.
-/

public section

namespace Papers.arxiv_2109_02135

open Filter Function Geometry MeasureTheory Measure Metric Module Set Topology EuclideanGeometry
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

private lemma norm_unitOuterNormal_sub_le (α β : ℝ) :
    ‖Geometry.unitOuterNormal α - Geometry.unitOuterNormal β‖ ≤ |α - β| := by
  have hsq : ‖Geometry.unitOuterNormal α - Geometry.unitOuterNormal β‖ ^ 2 =
      (2 * |Real.sin ((α - β) / 2)|) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Geometry.unitOuterNormal_def, star_trivial, dotProduct, Fin.sum_univ_two,
      PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [mul_pow, sq_abs]
    have hcos_sub := Real.cos_sub α β
    have hdouble : Real.cos (α - β) = 1 - 2 * Real.sin ((α - β) / 2) ^ 2 := by
      have := Real.cos_two_mul' ((α - β) / 2)
      rw [show 2 * ((α - β) / 2) = α - β by ring] at this
      linarith [Real.sin_sq_add_cos_sq ((α - β) / 2)]
    linarith [Real.sin_sq_add_cos_sq α, Real.sin_sq_add_cos_sq β]
  have heq := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [heq]
  have hsin := Real.abs_sin_le_abs (x := (α - β) / 2)
  simp only [abs_div, Nat.abs_ofNat] at hsin
  linarith

private lemma oscSym_chord_lower_bound_core (n : ℕ) {u v : ℝ}
    (hu : u ∈ Icc (pktStart n + 5 * pktLen n / 16) (pktStart n + 11 * pktLen n / 16))
    (hv : v ∈ Icc (pktStart n + 5 * pktLen n / 16) (pktStart n + 11 * pktLen n / 16)) :
    (1 / 4 : ℝ) * |u - v| ≤ dist (oscSymSupportCurve.point u) (oscSymSupportCurve.point v) := by
  wlog hle : v ≤ u generalizing u v
  · rw [abs_sub_comm, dist_comm]; exact this hv hu (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  let t₀ := Geometry.unitTangent v
  let g : ℝ → ℝ := fun x ↦ ⟪oscSymSupportCurve.point x, t₀⟫_ℝ
  have hcd_sym : ContDiff ℝ 3 oscSymSupportCurve.h := by
    rw [funext oscSymSupportCurve_h]; exact contDiff_oscSymSupportFun (N := 3)
  have hg_deriv : ∀ x, HasDerivAt g
      (oscSymSupportCurve.radiusOfCurvature x * ⟪Geometry.unitTangent x, t₀⟫_ℝ) x := fun x ↦ by
    have hp : HasDerivAt oscSymSupportCurve.point
        (oscSymSupportCurve.radiusOfCurvature x • Geometry.unitTangent x) x := by
      have hd := ((contDiff_two_point_of_contDiff_three hcd_sym).differentiable
        (by norm_num) x).hasDerivAt
      rwa [oscSymSupportCurve.deriv_point x] at hd
    exact (hp.inner ℝ (hasDerivAt_const x t₀)).congr_deriv
      (by simp [real_inner_smul_left])
  obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope g
    (fun x ↦ oscSymSupportCurve.radiusOfCurvature x * ⟪Geometry.unitTangent x, t₀⟫_ℝ)
    hlt (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hg_deriv x)
  have hξ_top : ξ ∈ Ioo (0 : ℝ) (1 / 2) := by
    have h1 := (pktStart_mem_Ico n).1
    have h2 := (pktStart_mem_Ico (n + 1)).2
    rw [pktStart_succ] at h2
    exact ⟨by linarith [hu.1, hv.1, hξ.1, pktLen_pos n],
      by linarith [hu.2, hv.2, hξ.2, pktLen_pos n]⟩
  have hrad_ge : 1 / 2 ≤ oscSymSupportCurve.radiusOfCurvature ξ := by
    have hev : oscSymSupportCurve.h =ᶠ[𝓝 ξ] fun x ↦ 1 + symEta x := by
      filter_upwards [Ioo_mem_nhds hξ_top.1 hξ_top.2] with x hx
      exact oscSymSupportCurve_h_eq_one_add_symEta hx
    have hc2 : ContDiff ℝ 2 symEta := contDiff_symEta.of_le (WithTop.coe_le_coe.mpr le_top)
    have hd1 : deriv (fun x ↦ 1 + symEta x) = deriv symEta := funext fun x ↦
      (((hc2.differentiable (by norm_num) x).hasDerivAt).const_add 1).deriv
    rw [oscSymSupportCurve.radiusOfCurvature_apply, hev.self_of_nhds,
      hev.deriv.deriv.self_of_nhds, hd1]
    linarith [(abs_le.mp (abs_symEta_add_deriv_deriv_le ξ)).1]
  have hinner_ge : 1 / 2 ≤ ⟪Geometry.unitTangent ξ, t₀⟫_ℝ := by
    have hcos_eq : ⟪Geometry.unitTangent ξ, t₀⟫_ℝ = Real.cos (ξ - v) := by
      dsimp [t₀]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Geometry.unitTangent_def, star_trivial, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith [Real.cos_sub ξ v]
    rw [hcos_eq]
    have hdiff_le : |ξ - v| ≤ 1 / 20 := abs_le.mpr
      ⟨by linarith [hξ.1], by linarith [hξ.2, hu.2, hv.1, pktLen_le n]⟩
    have := one_sub_cos_le_sq_div_two (ξ - v)
    have hsq : (ξ - v) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
    linarith
  have hd_ge : 1 / 4 ≤ oscSymSupportCurve.radiusOfCurvature ξ * ⟪Geometry.unitTangent ξ, t₀⟫_ℝ := by
    calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by ring
      _ ≤ oscSymSupportCurve.radiusOfCurvature ξ * ⟪Geometry.unitTangent ξ, t₀⟫_ℝ :=
        mul_le_mul hrad_ge hinner_ge (by norm_num) (by linarith)
  have hg_diff : (1 / 4 : ℝ) * (u - v) ≤ g u - g v :=
    (le_div_iff₀ (sub_pos.mpr hlt)).mp (hsl ▸ hd_ge)
  rw [abs_of_pos (sub_pos.mpr hlt), dist_eq_norm]
  have hcs := abs_real_inner_le_norm (oscSymSupportCurve.point u - oscSymSupportCurve.point v) t₀
  rw [show ‖t₀‖ = 1 from Geometry.norm_unitTangent v, mul_one, inner_sub_left] at hcs
  exact hg_diff.trans ((le_abs_self _).trans hcs)

private noncomputable def main3TopAngle (n : ℕ) (ε : ℝ) {N₁ : ℕ}
    (q : Fin (2 * (n + 1)) × Fin N₁) : ℝ :=
  pktStart n + ((3 * (n + 1) + q.1.1 : ℕ) : ℝ) * (Real.pi / pktFreq n) +
    (Real.pi / 2 - 1 / 32) / pktFreq n + (q.2.1 : ℝ) * (4 * ε)

private noncomputable def main3BotAngle (ε : ℝ) {N_bot : ℕ} (j : Fin N_bot) : ℝ :=
  Real.pi + (j.1 : ℝ) * (2 * ε)

private lemma main3TopAngle_mem_core (n : ℕ) {ε : ℝ} (hε : 0 < ε) {N₁ : ℕ}
    (hN₁_le : (N₁ : ℝ) * (4 * ε) ≤ 1 / (16 * pktFreq n))
    (q : Fin (2 * (n + 1)) × Fin N₁) :
    main3TopAngle n ε q ∈ Icc (pktStart n + 3 * pktLen n / 8)
      (pktStart n + 11 * pktLen n / 16) := by
  let freq := pktFreq n
  let L := pktLen n
  have hfreq : 0 < freq := pktFreq_pos n
  have hpi_div_freq : Real.pi / freq = L / (8 * ((n + 1 : ℕ) : ℝ)) := by
    have hmul := pktFreq_mul_pktLen n
    have hn_pos : (0 : ℝ) < 8 * ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_eq_div_iff hfreq.ne' hn_pos.ne']
    dsimp [freq, L]; linarith
  have hi_le : (q.2.1 : ℝ) * (4 * ε) ≤ 1 / (16 * freq) :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast q.2.2.le) (by positivity)).trans hN₁_le
  have hpos_mid : 0 ≤ (Real.pi / 2 - 1 / 32) / freq :=
    div_nonneg (by linarith [Real.pi_gt_three]) hfreq.le
  have hhi_mid : (Real.pi / 2 - 1 / 32) / freq + 1 / (16 * freq) ≤ Real.pi / freq := by
    rw [show (Real.pi / 2 - 1 / 32) / freq + 1 / (16 * freq) =
        (Real.pi / 2 + 1 / 32) / freq by ring]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hfreq.le
  have hk_lo : 3 * ((n + 1 : ℕ) : ℝ) ≤ ((3 * (n + 1) + q.1.1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 3 * (n + 1) ≤ 3 * (n + 1) + q.1.1)
  have hk_hi : ((3 * (n + 1) + q.1.1 : ℕ) : ℝ) + 1 ≤ 5 * ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 3 * (n + 1) + q.1.1 + 1 ≤ 5 * (n + 1))
  have hlo_term : 3 * L / 8 ≤ ((3 * (n + 1) + q.1.1 : ℕ) : ℝ) * (Real.pi / freq) := by
    rw [hpi_div_freq, show ((3 * (n + 1) + q.1.1 : ℕ) : ℝ) * (L / (8 * ((n + 1 : ℕ) : ℝ))) =
        (((3 * (n + 1) + q.1.1 : ℕ) : ℝ) * L) / (8 * ((n + 1 : ℕ) : ℝ)) by ring,
      le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hk_lo (pktLen_pos n).le
    dsimp [L]; linarith
  have hhi_term : (((3 * (n + 1) + q.1.1 : ℕ) : ℝ) + 1) * (Real.pi / freq) ≤ 5 * L / 8 := by
    rw [hpi_div_freq, show (((3 * (n + 1) + q.1.1 : ℕ) : ℝ) + 1) *
        (L / (8 * ((n + 1 : ℕ) : ℝ))) =
        ((((3 * (n + 1) + q.1.1 : ℕ) : ℝ) + 1) * L) / (8 * ((n + 1 : ℕ) : ℝ)) by ring,
      div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hk_hi (pktLen_pos n).le
    dsimp [L]; linarith
  dsimp [main3TopAngle, freq, L] at *
  exact ⟨by linarith [show 0 ≤ (q.2.1 : ℝ) * (4 * ε) by positivity, pktLen_pos n],
    by linarith [pktLen_pos n]⟩

private lemma main3_grid_sep (n : ℕ) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_freq : ε ≤ 1 / (512 * pktFreq n)) (hε_le1 : ε ≤ 1) {N₁ N_bot : ℕ}
    (hN₁_le : (N₁ : ℝ) * (4 * ε) ≤ 1 / (16 * pktFreq n))
    (hN_bot_eq : N_bot = ⌊(2 / 5 : ℝ) / (2 * ε)⌋₊ + 1) :
    let α_top := main3TopAngle n ε (N₁ := N₁)
    let β_bot := main3BotAngle ε (N_bot := N_bot)
    let γ := oscSymSupportCurve
    (∀ j : Fin N_bot, β_bot j ∈ Icc Real.pi (Real.pi + 2 / 5)) ∧
      (∀ j : Fin N_bot, γ.point (β_bot j) = Geometry.unitOuterNormal (β_bot j)) ∧
      (∀ {q₁ q₂ : Fin (2 * (n + 1)) × Fin N₁}, q₁ ≠ q₂ →
        ε ≤ dist (γ.point (α_top q₁)) (γ.point (α_top q₂))) ∧
      (∀ {j₁ j₂ : Fin N_bot}, j₁ ≠ j₂ →
        ε ≤ dist (γ.point (β_bot j₁)) (γ.point (β_bot j₂))) ∧
      (∀ q j, 1 ≤ dist (γ.point (α_top q)) (γ.point (β_bot j))) ∧
      IsWeaklySeparated ε ((Set.range fun q ↦ γ.point (α_top q)) ∪
        Set.range fun j ↦ γ.point (β_bot j)) := by
  let α_top := main3TopAngle n ε (N₁ := N₁)
  let β_bot := main3BotAngle ε (N_bot := N_bot)
  let γ := oscSymSupportCurve
  let freq := pktFreq n
  have hfreq : 0 < freq := pktFreq_pos n
  have hA : 0 < pktAmp n := pktAmp_pos n
  have hA_small : pktAmp n ≤ 1 / 1000000 := pktAmp_le_small n
  have hAf_small : pktAmp n * freq ≤ 1 / 30000 := pktAmp_mul_pktFreq_le_small n
  have hβ_mem : ∀ j : Fin N_bot, β_bot j ∈ Icc Real.pi (Real.pi + 2 / 5) := fun j ↦ by
    have hj_lt : j.1 < ⌊(2 / 5 : ℝ) / (2 * ε)⌋₊ + 1 := hN_bot_eq ▸ j.2
    have hj_le : (j.1 : ℝ) ≤ ⌊(2 / 5 : ℝ) / (2 * ε)⌋₊ := by exact_mod_cast Nat.le_of_lt_succ hj_lt
    have hmul_le : (j.1 : ℝ) * (2 * ε) ≤ 2 / 5 :=
      (mul_le_mul_of_nonneg_right hj_le (by positivity)).trans
        ((le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity)))
    exact ⟨by dsimp [β_bot, main3BotAngle]; linarith [show 0 ≤ (j.1 : ℝ) * (2 * ε) by positivity],
      by dsimp [β_bot, main3BotAngle]; linarith⟩
  have hpt_β : ∀ j : Fin N_bot, γ.point (β_bot j) = Geometry.unitOuterNormal (β_bot j) := fun j ↦ by
    have hj := hβ_mem j
    exact oscSymSupportCurve_point_eq_unitOuterNormal ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hα_sep_angle : ∀ {q₁ q₂ : Fin (2 * (n + 1)) × Fin N₁}, q₁ ≠ q₂ →
      4 * ε ≤ |α_top q₁ - α_top q₂| := fun {q₁ q₂} hne ↦ by
    by_cases hk : q₁.1 = q₂.1
    · have hi : q₁.2.1 ≠ q₂.2.1 := fun h ↦ hne (Prod.ext hk (Fin.ext h))
      have hge1 : (1 : ℝ) ≤ |(q₁.2.1 : ℝ) - (q₂.2.1 : ℝ)| := by
        exact_mod_cast (Int.one_le_abs (by omega) : (1 : ℤ) ≤ |(q₁.2.1 : ℤ) - (q₂.2.1 : ℤ)|)
      rw [show α_top q₁ - α_top q₂ = ((q₁.2.1 : ℝ) - (q₂.2.1 : ℝ)) * (4 * ε) by
          dsimp [α_top, main3TopAngle]; rw [hk]; ring,
        abs_mul, abs_of_pos (by positivity : 0 < 4 * ε)]
      simpa using mul_le_mul_of_nonneg_right hge1 (by positivity : 0 ≤ 4 * ε)
    · wlog hlt : q₁.1.1 < q₂.1.1 generalizing q₁ q₂
      · rw [abs_sub_comm]
        exact this (Ne.symm hne) (Ne.symm hk) (lt_of_le_of_ne (not_lt.mp hlt)
          (fun h ↦ hk (Fin.ext h.symm)))
      have hk_nat : 1 + q₁.1.1 ≤ q₂.1.1 := by omega
      have hk_real : (1 : ℝ) + (q₁.1.1 : ℝ) ≤ (q₂.1.1 : ℝ) := by exact_mod_cast hk_nat
      have hi1 : (q₁.2.1 : ℝ) * (4 * ε) ≤ 1 / (16 * freq) :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast q₁.2.2.le) (by positivity)).trans hN₁_le
      have hi2 : 0 ≤ (q₂.2.1 : ℝ) * (4 * ε) := by positivity
      have hdiff_ge : (Real.pi - 1 / 16) / freq ≤ α_top q₂ - α_top q₁ := by
        have h1 : (1 : ℝ) ≤
            ((3 * (n + 1) + q₂.1.1 : ℕ) : ℝ) - ((3 * (n + 1) + q₁.1.1 : ℕ) : ℝ) := by
          push_cast; linarith
        have hstep : Real.pi / freq ≤
            (((3 * (n + 1) + q₂.1.1 : ℕ) : ℝ) - ((3 * (n + 1) + q₁.1.1 : ℕ) : ℝ)) *
              (Real.pi / freq) := by
          simpa using mul_le_mul_of_nonneg_right h1 (div_pos Real.pi_pos hfreq).le
        dsimp [α_top, main3TopAngle, freq] at *
        rw [show (Real.pi - 1 / 16) / pktFreq n =
            Real.pi / pktFreq n - 1 / (16 * pktFreq n) by ring]
        linarith
      have h4ε_le : 4 * ε ≤ (Real.pi - 1 / 16) / freq := by
        have h1 : 4 * ε ≤ 1 / (128 * freq) := by
          have := (le_div_iff₀ (by positivity : 0 < 512 * freq)).mp hε_freq
          rw [le_div_iff₀ (by positivity)]; linarith
        exact h1.trans (by
          rw [show 1 / (128 * freq) = (1 / 128 : ℝ) / freq by ring]
          exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hfreq.le)
      rw [abs_sub_comm, abs_of_nonneg (by linarith [div_pos Real.pi_pos hfreq])]
      linarith
  have hα_dist_ge : ∀ {q₁ q₂}, q₁ ≠ q₂ → ε ≤ dist (γ.point (α_top q₁)) (γ.point (α_top q₂)) :=
    fun {q₁ q₂} hne ↦ by
      have hc1 := main3TopAngle_mem_core n hε_pos hN₁_le q₁
      have hc2 := main3TopAngle_mem_core n hε_pos hN₁_le q₂
      have hch := oscSym_chord_lower_bound_core n
        ⟨by linarith [hc1.1, pktLen_pos n], hc1.2⟩ ⟨by linarith [hc2.1, pktLen_pos n], hc2.2⟩
      linarith [hα_sep_angle hne]
  have hβ_dist_ge : ∀ {j₁ j₂ : Fin N_bot}, j₁ ≠ j₂ →
      ε ≤ dist (γ.point (β_bot j₁)) (γ.point (β_bot j₂)) := fun {j₁ j₂} hne ↦ by
    rw [hpt_β j₁, hpt_β j₂]
    have hsq : dist (Geometry.unitOuterNormal (β_bot j₁))
        (Geometry.unitOuterNormal (β_bot j₂)) = 2 * |Real.sin ((β_bot j₁ - β_bot j₂) / 2)| := by
      have hc := circleFermiCurve_dist_param 0 (β_bot j₁) (β_bot j₂)
      simpa [circleFermiCurve_param_one, Geometry.unitOuterNormal_def] using hc
    rw [hsq]
    have hj_ne : j₁.1 ≠ j₂.1 := fun h ↦ hne (Fin.ext h)
    have hge1 : (1 : ℝ) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| := by
      exact_mod_cast (Int.one_le_abs (by omega) : (1 : ℤ) ≤ |(j₁.1 : ℤ) - (j₂.1 : ℤ)|)
    let Δ := ((j₁.1 : ℝ) - (j₂.1 : ℝ)) * ε
    have hΔ_eq : (β_bot j₁ - β_bot j₂) / 2 = Δ := by dsimp [β_bot, main3BotAngle, Δ]; ring
    have hΔ_ge : ε ≤ |Δ| := by
      dsimp [Δ]; rw [abs_mul, abs_of_pos hε_pos]
      simpa using mul_le_mul_of_nonneg_right hge1 hε_pos.le
    have hΔ_le : |Δ| ≤ 1 / 4 := by
      have hm1 := hβ_mem j₁; have hm2 := hβ_mem j₂
      rw [← hΔ_eq]; simp only [abs_div, Nat.abs_ofNat]
      have : |β_bot j₁ - β_bot j₂| ≤ 2 / 5 :=
        abs_le.mpr ⟨by linarith [hm1.1, hm2.2], by linarith [hm1.2, hm2.1]⟩
      linarith
    rw [hΔ_eq]
    have habs_sin : |Real.sin Δ| = Real.sin |Δ| := by
      rcases le_total 0 Δ with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
          (by linarith [abs_of_nonneg h0, Real.pi_gt_three]))]
      · have hneg : Real.sin Δ = -Real.sin (-Δ) := by
          conv_lhs => rw [show Δ = -(-Δ) by ring]
          exact Real.sin_neg (-Δ)
        rw [hneg, abs_neg, abs_of_nonpos h0,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
            (by linarith [abs_of_nonpos h0, Real.pi_gt_three]))]
    rw [habs_sin]
    linarith [sin_ge_of_nonneg_le_half (abs_nonneg Δ) (by linarith)]
  have htop_bot_dist : ∀ q j, 1 ≤ dist (γ.point (α_top q)) (γ.point (β_bot j)) := fun q j ↦ by
    have hq_c := main3TopAngle_mem_core n hε_pos hN₁_le q
    have hq_in : α_top q ∈ Icc (pktStart n + 5 * pktLen n / 16)
        (pktStart n + 11 * pktLen n / 16) :=
      ⟨by linarith [hq_c.1, pktLen_pos n], hq_c.2⟩
    obtain ⟨_, _, hpt_q⟩ := point_core_formula
      (fun _ hu ↦ oscSymSupportCurve_h_eq_one_add_symEta ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (fun _ _ ↦ symEta_eq_cos_on_core) n hq_in
    have hq_top : α_top q ∈ Ioo (1 / 20 : ℝ) (3 / 20) := by
      have h1 := (pktStart_mem_Ico n).1
      have h2 := (pktStart_mem_Ico (n + 1)).2
      rw [pktStart_succ] at h2
      exact ⟨by linarith [hq_c.1, pktLen_pos n], by linarith [hq_c.2, pktLen_pos n]⟩
    have hx_pos : 4 / 5 ≤ (γ.point (α_top q)) 0 := by
      have hclose : ‖γ.point (α_top q) - Geometry.unitOuterNormal (α_top q)‖ ≤ 1 / 500 := by
        rw [hpt_q]
        set c_q := Real.cos (pktFreq n * (α_top q - pktStart n))
        set s_q := Real.sin (pktFreq n * (α_top q - pktStart n))
        rw [show (1 + pktAmp n * c_q) • Geometry.unitOuterNormal (α_top q) +
              (-(pktAmp n * pktFreq n) * s_q) • Geometry.unitTangent (α_top q) -
              Geometry.unitOuterNormal (α_top q) =
            (pktAmp n * c_q) • Geometry.unitOuterNormal (α_top q) +
              (-(pktAmp n * pktFreq n) * s_q) • Geometry.unitTangent (α_top q) by module]
        have h1 := norm_add_le ((pktAmp n * c_q) • Geometry.unitOuterNormal (α_top q))
          ((-(pktAmp n * pktFreq n) * s_q) • Geometry.unitTangent (α_top q))
        rw [norm_smul, Geometry.norm_unitOuterNormal, mul_one, norm_smul, Geometry.norm_unitTangent,
          mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
          abs_of_pos hA, abs_of_pos (mul_pos hA (pktFreq_pos n))] at h1
        have hc_le : |c_q| ≤ 1 := Real.abs_cos_le_one (pktFreq n * (α_top q - pktStart n))
        have hs_le : |s_q| ≤ 1 := Real.abs_sin_le_one (pktFreq n * (α_top q - pktStart n))
        have hc1 := mul_le_mul_of_nonneg_left hc_le hA.le
        have hs1 := mul_le_mul_of_nonneg_left hs_le (mul_pos hA (pktFreq_pos n)).le
        dsimp [freq] at hAf_small
        linarith
      have hd0 : |(γ.point (α_top q)) 0 - Real.cos (α_top q)| ≤ 1 / 500 := by
        have h := PiLp.norm_apply_le (γ.point (α_top q) - Geometry.unitOuterNormal (α_top q)) 0
        rw [Real.norm_eq_abs] at h
        simpa [Geometry.unitOuterNormal_def] using h.trans hclose
      have hc_lo : 9 / 10 ≤ Real.cos (α_top q) := by
        have := one_sub_cos_le_sq_div_two (α_top q)
        have hsq : (α_top q) ^ 2 ≤ (3 / 20 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by linarith [hq_top.1]) hq_top.2.le 2
        linarith
      linarith [(abs_le.mp hd0).1]
    have hx_neg : (γ.point (β_bot j)) 0 ≤ -(1 / 2) := by
      rw [hpt_β j]
      simp only [Geometry.unitOuterNormal_def, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero]
      have hj_m := hβ_mem j
      rw [show β_bot j = (β_bot j - Real.pi) + Real.pi by ring, Real.cos_add_pi]
      have := one_sub_cos_le_sq_div_two (β_bot j - Real.pi)
      have hsq : (β_bot j - Real.pi) ^ 2 ≤ (2 / 5 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith [hj_m.1]) (by linarith [hj_m.2]) 2
      linarith
    rw [dist_eq_norm]
    have h0 := PiLp.norm_apply_le (γ.point (α_top q) - γ.point (β_bot j)) 0
    rw [Real.norm_eq_abs, PiLp.sub_apply] at h0
    exact (by linarith : (1 : ℝ) ≤ (γ.point (α_top q)) 0 - (γ.point (β_bot j)) 0).trans
      ((le_abs_self _).trans h0)
  refine ⟨hβ_mem, hpt_β, hα_dist_ge, hβ_dist_ge, htop_bot_dist, ?_⟩
  rw [isWeaklySeparated_iff]
  rintro x (⟨q₁, rfl⟩ | ⟨j₁, rfl⟩) y (⟨q₂, rfl⟩ | ⟨j₂, rfl⟩) hne
  · exact hα_dist_ge fun h ↦ hne (by rw [h])
  · exact hε_le1.trans (htop_bot_dist q₁ j₂)
  · rw [dist_comm]; exact hε_le1.trans (htop_bot_dist q₂ j₁)
  · exact hβ_dist_ge fun h ↦ hne (by rw [h])

private lemma main3_band_pair_exists (n : ℕ) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_r : ε ≤ (pktAmp n / 8) / 128) {N₁ N₂ N_bot : ℕ}
    (hN₁_le : (N₁ : ℝ) * (4 * ε) ≤ 1 / (16 * pktFreq n))
    (hN₂_le : (N₂ : ℝ) * (2 * ε) ≤ (pktAmp n / 8) / 8)
    (hN_bot_eq : N_bot = ⌊(2 / 5 : ℝ) / (2 * ε)⌋₊ + 1)
    (hpt_β : ∀ j : Fin N_bot, oscSymSupportCurve.point (main3BotAngle ε j) =
      Geometry.unitOuterNormal (main3BotAngle ε j))
    (htop_bot_dist : ∀ q j, 1 ≤ dist (oscSymSupportCurve.point (main3TopAngle n ε (N₁ := N₁) q))
      (oscSymSupportCurve.point (main3BotAngle ε (N_bot := N_bot) j)))
    (q : Fin (2 * (n + 1)) × Fin N₁) :
    let F := oscillatorySymmetricCurve
    let γ := oscSymSupportCurve
    let r : ℝ := pktAmp n / 8
    let ω₁ : ℝ := pktAmp n * pktFreq n / 4
    let ω₂ : ℝ := max 10 (Metric.diam (F : Set Plane) + 1)
    let p : Plane := γ.point 0
    let e₀ : Plane := WithLp.toLp 2 ![1, 0]
    let Γ : Set Plane := (Set.range fun q' ↦ γ.point (main3TopAngle n ε (N₁ := N₁) q')) ∪
      Set.range fun j ↦ γ.point (main3BotAngle ε (N_bot := N_bot) j)
    ∃ j₀ : ℕ, ∀ s : Fin N₂, ∃ hlt : j₀ + s.1 < N_bot,
      WithLp.toLp 2 (γ.point (main3TopAngle n ε q),
        γ.point (main3BotAngle ε ⟨j₀ + s.1, hlt⟩)) ∈
        sumMap ⁻¹' orientedRect 0 e₀ (2 * r) (2 * r) ∩ separatedProdSet F ω₁ ω₂ p ∩
          ((WithLp.equiv 2 (Plane × Plane)) ⁻¹' (Γ ×ˢ Γ)) := by
  let F := oscillatorySymmetricCurve
  let γ := oscSymSupportCurve
  let a := pktStart n
  let freq := pktFreq n
  let A_amp := pktAmp n
  let r : ℝ := A_amp / 8
  let ω₁ : ℝ := A_amp * freq / 4
  let ω₂ : ℝ := max 10 (Metric.diam (F : Set Plane) + 1)
  let p : Plane := γ.point 0
  let e₀ : Plane := WithLp.toLp 2 ![1, 0]
  let α_top := main3TopAngle n ε (N₁ := N₁)
  let β_bot := main3BotAngle ε (N_bot := N_bot)
  have hcd : ContDiff ℝ 3 γ.h := by
    rw [funext oscSymSupportCurve_h]; exact contDiff_oscSymSupportFun (N := 3)
  have hfreq : 0 < freq := pktFreq_pos n
  have hA : 0 < A_amp := pktAmp_pos n
  have hA_small : A_amp ≤ 1 / 1000000 := pktAmp_le_small n
  have hAf_small : A_amp * freq ≤ 1 / 30000 := pktAmp_mul_pktFreq_le_small n
  have hAf2_small : A_amp * freq ^ 2 ≤ 1 / 1024 := pktAmp_mul_pktFreq_sq_le_small n
  have hp_mem : p ∈ F := mem_oscillatorySymmetricCurve.mpr (mem_range_self 0)
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [e₀, dotProduct, Fin.sum_univ_two]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg e₀])
  have hq_c := main3TopAngle_mem_core n hε_pos hN₁_le q
  have hq_in : α_top q ∈ Icc (pktStart n + 5 * pktLen n / 16)
      (pktStart n + 11 * pktLen n / 16) :=
    ⟨by linarith [hq_c.1, pktLen_pos n], hq_c.2⟩
  obtain ⟨_, _, hpt_q⟩ := point_core_formula
    (fun _ hu ↦ oscSymSupportCurve_h_eq_one_add_symEta ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (fun _ _ ↦ symEta_eq_cos_on_core) n hq_in
  have hq_top : α_top q ∈ Ioo (1 / 20 : ℝ) (3 / 20) := by
    have h1 := (pktStart_mem_Ico n).1
    have h2 := (pktStart_mem_Ico (n + 1)).2
    rw [pktStart_succ] at h2
    exact ⟨by linarith [hq_c.1, pktLen_pos n], by linarith [hq_c.2, pktLen_pos n]⟩
  let m_band : ℕ := 3 * (n + 1) + q.1.1
  let δ_q : ℝ := -1 / 32 + (q.2.1 : ℝ) * (4 * ε) * freq
  have hδ_abs : |δ_q| ≤ 1 / 32 := by
    have hi_le : (q.2.1 : ℝ) * (4 * ε) ≤ 1 / (16 * freq) :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast q.2.2.le) (by positivity)).trans hN₁_le
    have hmul : (q.2.1 : ℝ) * (4 * ε) * freq ≤ 1 / 16 := by
      calc (q.2.1 : ℝ) * (4 * ε) * freq ≤ (1 / (16 * freq)) * freq :=
            mul_le_mul_of_nonneg_right hi_le hfreq.le
        _ = 1 / 16 := by field_simp [hfreq.ne']
    have hnn : 0 ≤ (q.2.1 : ℝ) * (4 * ε) * freq := by positivity
    exact abs_le.mpr ⟨by dsimp [δ_q]; linarith, by dsimp [δ_q]; linarith⟩
  have hphase : freq * (α_top q - a) =
      ((m_band : ℕ) : ℝ) * Real.pi + Real.pi / 2 + δ_q := by
    dsimp [α_top, main3TopAngle, m_band, δ_q, a, freq]
    field_simp [hfreq.ne']; ring
  have hc_abs : |Real.cos (freq * (α_top q - a))| ≤ 1 / 32 := by
    rw [hphase, show ((m_band : ℕ) : ℝ) * Real.pi + Real.pi / 2 + δ_q =
        (δ_q + ((m_band : ℕ) : ℝ) * Real.pi) + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, abs_neg,
      show δ_q + ((m_band : ℕ) : ℝ) * Real.pi = δ_q + (m_band : ℤ) * Real.pi by simp,
      Real.sin_add_int_mul_pi]
    rcases Int.even_or_odd (m_band : ℤ) with hev | hodd
    · rw [hev.neg_one_zpow, one_mul]; exact Real.abs_sin_le_abs.trans hδ_abs
    · rw [hodd.neg_one_zpow, neg_one_mul, abs_neg]; exact Real.abs_sin_le_abs.trans hδ_abs
  have hs_abs_ge : 4 / 5 ≤ |Real.sin (freq * (α_top q - a))| := by
    have hcs := Real.sin_sq_add_cos_sq (freq * (α_top q - a))
    have hc2 : Real.cos (freq * (α_top q - a)) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc_abs 2
    have hs2 : (4 / 5 : ℝ) ^ 2 ≤ |Real.sin (freq * (α_top q - a))| ^ 2 := by
      rw [sq_abs]; linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg _) hs2
  let g₁ := γ.point (α_top q)
  let η₁ := A_amp * Real.cos (freq * (α_top q - a))
  let η₁' := -(A_amp * freq) * Real.sin (freq * (α_top q - a))
  have hη₁_abs : |η₁| ≤ A_amp / 32 := by
    dsimp [η₁]; rw [abs_mul, abs_of_pos hA]
    have := mul_le_mul_of_nonneg_left hc_abs hA.le; linarith
  have hη₁'_lo : (4 / 5 : ℝ) * (A_amp * freq) ≤ |η₁'| := by
    dsimp [η₁']; rw [abs_mul, abs_neg, abs_of_pos (mul_pos hA hfreq)]
    have hmul := mul_le_mul_of_nonneg_left hs_abs_ge (mul_pos hA hfreq).le
    linarith
  have hη₁'_hi : |η₁'| ≤ A_amp * freq := by
    dsimp [η₁']; rw [abs_mul, abs_neg, abs_of_pos (mul_pos hA hfreq)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (freq * (α_top q - a)))
      (mul_pos hA hfreq).le
  have hg₁_norm_sq : ‖g₁‖ ^ 2 = (1 + η₁) ^ 2 + (η₁') ^ 2 := by
    rw [show g₁ = oscSymSupportCurve.point (α_top q) from rfl, hpt_q]
    exact norm_sq_linComb_unitOuterNormal_unitTangent (1 + η₁) η₁' (α_top q)
  have hg₁_norm_close : |‖g₁‖ - 1| ≤ r / 2 := by
    have hη₁'2 : (η₁') ^ 2 ≤ A_amp / 1024 := by
      have h1 : (η₁') ^ 2 ≤ (A_amp * freq) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg η₁') hη₁'_hi 2
      have h2 : (A_amp * freq) ^ 2 = A_amp * (A_amp * freq ^ 2) := by ring
      linarith [mul_le_mul_of_nonneg_left hAf2_small hA.le]
    have hη₁2 : η₁ ^ 2 ≤ A_amp / 1000000 := by
      have h1 : η₁ ^ 2 ≤ (A_amp / 32) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg η₁) hη₁_abs 2
      have h2 : A_amp * A_amp ≤ A_amp * (1 / 1000000) :=
        mul_le_mul_of_nonneg_left hA_small hA.le
      have h3 : (A_amp / 32) ^ 2 = (A_amp * A_amp) / 1024 := by ring
      linarith
    have hsq_lo : (1 - A_amp / 16) ^ 2 ≤ ‖g₁‖ ^ 2 := by
      have hexp : (1 - A_amp / 16) ^ 2 = 1 - A_amp / 8 + (A_amp / 16) ^ 2 := by ring
      have hA2 : (A_amp / 16) ^ 2 ≤ A_amp / 256000000 := by
        have h2 : A_amp * A_amp ≤ A_amp * (1 / 1000000) :=
          mul_le_mul_of_nonneg_left hA_small hA.le
        have h3 : (A_amp / 16) ^ 2 = (A_amp * A_amp) / 256 := by ring
        linarith
      have hexp2 : ‖g₁‖ ^ 2 = 1 + 2 * η₁ + η₁ ^ 2 + (η₁') ^ 2 := by rw [hg₁_norm_sq]; ring
      linarith [(abs_le.mp hη₁_abs).1, sq_nonneg η₁, sq_nonneg η₁']
    have hsq_hi : ‖g₁‖ ^ 2 ≤ (1 + A_amp / 16) ^ 2 := by
      have hexp : (1 + A_amp / 16) ^ 2 = 1 + A_amp / 8 + (A_amp / 16) ^ 2 := by ring
      have hexp2 : ‖g₁‖ ^ 2 = 1 + 2 * η₁ + η₁ ^ 2 + (η₁') ^ 2 := by rw [hg₁_norm_sq]; ring
      linarith [(abs_le.mp hη₁_abs).2, sq_nonneg (A_amp / 16)]
    have hlo : 1 - A_amp / 16 ≤ ‖g₁‖ := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg g₁) hsq_lo
    have hhi : ‖g₁‖ ≤ 1 + A_amp / 16 := le_of_pow_le_pow_left₀ two_ne_zero (by linarith) hsq_hi
    dsimp [r]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hg₁_pos : 1 / 2 ≤ ‖g₁‖ := by
    dsimp [r] at hg₁_norm_close
    linarith [(abs_le.mp hg₁_norm_close).1]
  let w : Plane := ‖g₁‖⁻¹ • g₁
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
      inv_mul_cancel₀ (by linarith)]
  have hw_close_g₁ : ‖w - g₁‖ ≤ r / 2 := by
    have h1 : w - g₁ = (1 - ‖g₁‖) • w := by
      dsimp [w]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
    rw [h1, norm_smul, hw_norm, mul_one, Real.norm_eq_abs, abs_sub_comm]
    exact hg₁_norm_close
  have hg₁_close_u : ‖g₁ - Geometry.unitOuterNormal (α_top q)‖ ≤ 1 / 1000 := by
    rw [show g₁ = oscSymSupportCurve.point (α_top q) from rfl, hpt_q]
    change ‖((1 + η₁) • Geometry.unitOuterNormal (α_top q) +
        η₁' • Geometry.unitTangent (α_top q)) - Geometry.unitOuterNormal (α_top q)‖ ≤ 1 / 1000
    rw [show (1 + η₁) • Geometry.unitOuterNormal (α_top q) +
          η₁' • Geometry.unitTangent (α_top q) - Geometry.unitOuterNormal (α_top q) =
        η₁ • Geometry.unitOuterNormal (α_top q) + η₁' • Geometry.unitTangent (α_top q) by module]
    have h1 := norm_add_le (η₁ • Geometry.unitOuterNormal (α_top q))
      (η₁' • Geometry.unitTangent (α_top q))
    rw [norm_smul, Geometry.norm_unitOuterNormal, mul_one, norm_smul, Geometry.norm_unitTangent,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    linarith
  have hw_close_u : ‖w - Geometry.unitOuterNormal (α_top q)‖ ≤ 1 / 500 := by
    have htri := norm_add_le (w - g₁) (g₁ - Geometry.unitOuterNormal (α_top q))
    rw [sub_add_sub_cancel] at htri
    dsimp [r] at hw_close_g₁
    linarith
  have hw0 : 4 / 5 ≤ w 0 := by
    have hd0 : |w 0 - Real.cos (α_top q)| ≤ 1 / 500 := by
      have h := PiLp.norm_apply_le (w - Geometry.unitOuterNormal (α_top q)) 0
      rw [Real.norm_eq_abs] at h
      simpa [Geometry.unitOuterNormal_def] using h.trans hw_close_u
    have hc_lo : 9 / 10 ≤ Real.cos (α_top q) := by
      have := one_sub_cos_le_sq_div_two (α_top q)
      have hsq : (α_top q) ^ 2 ≤ (3 / 20 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith [hq_top.1]) hq_top.2.le 2
      linarith
    linarith [(abs_le.mp hd0).1]
  have hw1_bounds : 1 / 32 ≤ w 1 ∧ w 1 ≤ 7 / 40 := by
    have hd1 : |w 1 - Real.sin (α_top q)| ≤ 1 / 500 := by
      have h := PiLp.norm_apply_le (w - Geometry.unitOuterNormal (α_top q)) 1
      rw [Real.norm_eq_abs] at h
      simpa [Geometry.unitOuterNormal_def] using h.trans hw_close_u
    have hq_nn : 0 ≤ α_top q := by linarith [hq_top.1]
    have hs_lo : 3 / 80 ≤ Real.sin (α_top q) := by
      have := sin_ge_of_nonneg_le_half hq_nn (by linarith [hq_top.2])
      linarith [hq_top.1]
    have hs_hi : Real.sin (α_top q) ≤ 3 / 20 := (Real.sin_le hq_nn).trans hq_top.2.le
    exact ⟨by linarith [(abs_le.mp hd1).1], by linarith [(abs_le.mp hd1).2]⟩
  obtain ⟨φ_c, hφ_c_mem, hu_φ_c⟩ :=
    exists_unitOuterNormal_opposite hw_norm hw0 hw1_bounds.1 hw1_bounds.2
  let j₀ : ℕ := ⌈(φ_c - Real.pi) / (2 * ε)⌉₊
  refine ⟨j₀, fun s ↦ ?_⟩
  have hj₀_ge : (φ_c - Real.pi) / (2 * ε) ≤ (j₀ : ℝ) := Nat.le_ceil _
  have hj₀_lt : (j₀ : ℝ) < (φ_c - Real.pi) / (2 * ε) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith [hφ_c_mem.1]) (by positivity))
  have hs_le : (s.1 : ℝ) * (2 * ε) ≤ r / 8 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast s.2.le) (by positivity)).trans hN₂_le
  have hlt_bot : j₀ + s.1 < N_bot := by
    have h1 : ((j₀ + s.1 : ℕ) : ℝ) * (2 * ε) < 2 / 5 := by
      push_cast
      have hj₀_mul : (j₀ : ℝ) * (2 * ε) < (φ_c - Real.pi) + 2 * ε := by
        have := (lt_div_iff₀ (by positivity : 0 < 2 * ε)).mp
          (show (j₀ : ℝ) - 1 < (φ_c - Real.pi) / (2 * ε) by linarith)
        linarith
      dsimp [r, A_amp] at hs_le hε_r
      linarith [hφ_c_mem.2, hA_small]
    have h2 : ((j₀ + s.1 : ℕ) : ℝ) ≤ (2 / 5 : ℝ) / (2 * ε) :=
      (le_div_iff₀ (by positivity)).mpr h1.le
    exact hN_bot_eq ▸ Nat.lt_succ_of_le (Nat.le_floor h2)
  let g₂ := γ.point (β_bot ⟨j₀ + s.1, hlt_bot⟩)
  have hg₂_eq : g₂ = Geometry.unitOuterNormal (β_bot ⟨j₀ + s.1, hlt_bot⟩) := hpt_β _
  have hang_diff : |β_bot ⟨j₀ + s.1, hlt_bot⟩ - φ_c| ≤ r / 4 := by
    have hj₀_mul := (div_le_iff₀ (by positivity : 0 < 2 * ε)).mp hj₀_ge
    have hj₀_mul' : (j₀ : ℝ) * (2 * ε) < (φ_c - Real.pi) + 2 * ε := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * ε)).mp
        (show (j₀ : ℝ) - 1 < (φ_c - Real.pi) / (2 * ε) by linarith)
      linarith
    have hs0 : 0 ≤ (s.1 : ℝ) * (2 * ε) := by positivity
    dsimp [β_bot, main3BotAngle]; push_cast
    exact abs_le.mpr ⟨by linarith, by dsimp [r, A_amp] at hs_le hε_r ⊢; linarith⟩
  have hg₂_close : ‖g₂ - (-w)‖ ≤ r / 4 := by
    rw [hg₂_eq, ← hu_φ_c]
    exact (norm_unitOuterNormal_sub_le _ _).trans hang_diff
  have hsum_norm : ‖g₁ + g₂‖ ≤ r := by
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hdecomp : g₁ + g₂ = (g₁ - w) + (g₂ - (-w)) := by abel
    rw [hdecomp]
    have htri := norm_add_le (g₁ - w) (g₂ - (-w))
    rw [norm_sub_rev] at htri
    linarith
  refine ⟨hlt_bot, ⟨⟨?_, ?_⟩, Or.inl ⟨q, rfl⟩, Or.inr ⟨⟨j₀ + s.1, hlt_bot⟩, rfl⟩⟩⟩
  · rw [mem_preimage, sumMap_apply, mem_orientedRect, sub_zero]
    change |⟪g₁ + g₂, e₀⟫_ℝ| ≤ (2 * r) / 2 ∧ |⟪g₁ + g₂, rot90 e₀⟫_ℝ| ≤ (2 * r) / 2
    have hc1 := abs_real_inner_le_norm (g₁ + g₂) e₀
    have hc2 := abs_real_inner_le_norm (g₁ + g₂) (rot90 e₀)
    rw [he₀_norm, mul_one] at hc1
    rw [norm_rot90, he₀_norm, mul_one] at hc2
    exact ⟨hc1.trans (by linarith), hc2.trans (by linarith)⟩
  · have hg₁_mem : g₁ ∈ F := mem_oscillatorySymmetricCurve.mpr (mem_range_self _)
    have hg₂_mem : g₂ ∈ F := mem_oscillatorySymmetricCurve.mpr (mem_range_self _)
    have hanti_g₁ : F.antipodal g₁ = -Geometry.unitOuterNormal (α_top q) := by
      change oscillatorySymmetricCurve.antipodal (γ.point (α_top q)) = _
      rw [oscillatorySymmetricCurve_def, supportCurveToFermiCurve_antipodal_point γ hcd,
        oscSymSupportCurve_point_eq_unitOuterNormal
          ⟨by linarith [hq_top.1], by linarith [hq_top.2]⟩]
      ext i; fin_cases i <;> simp [Geometry.unitOuterNormal_def, Real.cos_add_pi, Real.sin_add_pi]
    have hdist_anti : ω₁ ≤ dist (F.antipodal g₁) g₂ := by
      rw [dist_comm, dist_eq_norm, hanti_g₁]
      have hdecomp : g₂ - (-Geometry.unitOuterNormal (α_top q)) =
          (g₁ + g₂) - (η₁ • Geometry.unitOuterNormal (α_top q) +
            η₁' • Geometry.unitTangent (α_top q)) := by
        rw [show g₁ = oscSymSupportCurve.point (α_top q) from rfl, hpt_q]
        change g₂ - (-Geometry.unitOuterNormal (α_top q)) =
          (((1 + η₁) • Geometry.unitOuterNormal (α_top q) +
            η₁' • Geometry.unitTangent (α_top q)) + g₂) -
            (η₁ • Geometry.unitOuterNormal (α_top q) + η₁' • Geometry.unitTangent (α_top q))
        module
      rw [hdecomp]
      have hpert_ge : |η₁'| ≤
          ‖η₁ • Geometry.unitOuterNormal (α_top q) + η₁' • Geometry.unitTangent (α_top q)‖ := by
        have hsq := norm_sq_linComb_unitOuterNormal_unitTangent η₁ η₁' (α_top q)
        have hle_sq : |η₁'| ^ 2 ≤
            ‖η₁ • Geometry.unitOuterNormal (α_top q) +
              η₁' • Geometry.unitTangent (α_top q)‖ ^ 2 := by
          rw [sq_abs, hsq]; linarith [sq_nonneg η₁]
        exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hle_sq
      have htri : ‖η₁ • Geometry.unitOuterNormal (α_top q) +
          η₁' • Geometry.unitTangent (α_top q)‖ ≤
          ‖(g₁ + g₂) - (η₁ • Geometry.unitOuterNormal (α_top q) +
            η₁' • Geometry.unitTangent (α_top q))‖ + ‖g₁ + g₂‖ := by
        have h := norm_add_le
          ((η₁ • Geometry.unitOuterNormal (α_top q) +
              η₁' • Geometry.unitTangent (α_top q)) - (g₁ + g₂))
          (g₁ + g₂)
        rwa [sub_add_cancel, norm_sub_rev] at h
      have hf480 : (480 : ℝ) ≤ freq := by
        rw [show freq = pktFreq n from rfl, pktFreq_apply, le_div_iff₀ (pktLen_pos n)]
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        have hpi3 : (24 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
        have h1 : (24 : ℝ) ≤ 8 * Real.pi * ((n + 1 : ℕ) : ℝ) := by
          simpa using mul_le_mul hpi3 hn1 zero_le_one (by positivity)
        linarith [pktLen_le n]
      have hA_Af := mul_le_mul_of_nonneg_left hf480 hA.le
      dsimp [ω₁, r] at hsum_norm ⊢; linarith
    have hdist_dir : ω₁ ≤ dist g₁ g₂ :=
      (by dsimp [ω₁]; linarith : ω₁ ≤ 1).trans (htop_bot_dist q ⟨j₀ + s.1, hlt_bot⟩)
    have hd1 : dist g₁ p ≤ ω₂ :=
      (Metric.dist_le_diam_of_mem F.isCompact_carrier.isBounded hg₁_mem hp_mem).trans
        ((le_add_of_nonneg_right zero_le_one).trans (le_max_right 10 _))
    have hd2 : dist g₂ p ≤ ω₂ :=
      (Metric.dist_le_diam_of_mem F.isCompact_carrier.isBounded hg₂_mem hp_mem).trans
        ((le_add_of_nonneg_right zero_le_one).trans (le_max_right 10 _))
    exact mem_separatedProdSet.mpr ⟨mem_prodCurve.mpr ⟨hg₁_mem, hg₂_mem⟩,
      le_min hdist_dir hdist_anti,
      (min_le_left _ _).trans hd1, (min_le_left _ _).trans hd2⟩

/-- **Strengthened disproof of Lemma `\label{main3}` on `\tilde{\mathcal{M}}`
(`LMPrevised1.tex`, lines 490–495):** even when restricted to `C^∞` `D₃` quasi-symmetric Fermi
curves (`IsQuasiSymmetric 2`), `0 < ω₁ < ω₂ / 2`, `p ∈ F`, and intersected with
`separatedProdSet F ω₁ ω₂ p`, the discrete rectangle preimage bound
`#(Φ⁻¹(A) ∩ \tilde{\mathcal{M}} ∩ (Γ × Γ)) ≤ (K / (ω₁ ε²)) (L₁ + ε ω₂) (L₂ + ε)` is false. -/
theorem not_main3_separatedProdSet :
    ¬ ∀ (F : FermiCurve), F.IsCr 2 → F.IsStrictlyConvex → F.IsQuasiSymmetric 2 →
      ∃ K > 0, ∀ (ω₁ ω₂ ε L₁ L₂ : ℝ) (p c n_dir : Plane) (Γ : Set Plane),
        0 < ω₁ → ω₁ < ω₂ / 2 → p ∈ F →
        0 < ε → ε < ω₁ / 4 → 0 ≤ L₁ → 0 ≤ L₂ → ‖n_dir‖ = 1 →
        Γ ⊆ (F : Set Plane) → IsWeaklySeparated ε Γ →
        ((sumMap ⁻¹' orientedRect c n_dir L₁ L₂ ∩ separatedProdSet F ω₁ ω₂ p ∩
            ((WithLp.equiv 2 (Plane × Plane)) ⁻¹' (Γ ×ˢ Γ))).ncard : ℝ) ≤
          (K / (ω₁ * ε ^ 2)) * (L₁ + ε * ω₂) * (L₂ + ε) := by
  classical
  intro H
  let F := oscillatorySymmetricCurve
  let γ := oscSymSupportCurve
  obtain ⟨K, hK_pos, hK⟩ := H F (oscillatorySymmetricCurve_isCr 2 (by norm_num))
    oscillatorySymmetricCurve_isStrictlyConvex
    (oscillatorySymmetricCurve_isQuasiSymmetric 2 (by norm_num))
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (32768 * K)
  let freq := pktFreq n
  let A_amp := pktAmp n
  have hfreq : 0 < freq := pktFreq_pos n
  have hA : 0 < A_amp := pktAmp_pos n
  have hAf_small : A_amp * freq ≤ 1 / 30000 := pktAmp_mul_pktFreq_le_small n
  let r : ℝ := A_amp / 8
  let L₁ : ℝ := 2 * r
  let L₂ : ℝ := 2 * r
  let ω₁ : ℝ := A_amp * freq / 4
  let ω₂ : ℝ := max 10 (Metric.diam (F : Set Plane) + 1)
  let p : Plane := γ.point 0
  let e₀ : Plane := WithLp.toLp 2 ![1, 0]
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hω₁_pos : 0 < ω₁ := by dsimp [ω₁]; positivity
  have hω₂_pos : 0 < ω₂ := lt_of_lt_of_le (by norm_num) (le_max_left 10 _)
  have hω₁_lt : ω₁ < ω₂ / 2 := by
    have : (10 : ℝ) ≤ ω₂ := le_max_left _ _
    dsimp [ω₁]; linarith
  have hp_mem : p ∈ F := mem_oscillatorySymmetricCurve.mpr (mem_range_self 0)
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [e₀, dotProduct, Fin.sum_univ_two]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg e₀])
  let ε : ℝ := min (ω₁ / 8) (min (1 / (512 * freq)) (min (r / 128) (L₁ / (2 * ω₂))))
  have hε_pos : 0 < ε :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (div_pos (by dsimp [L₁]; positivity) (by positivity))))
  have hε_ω1 : ε ≤ ω₁ / 8 := min_le_left _ _
  have hε_freq : ε ≤ 1 / (512 * freq) := (min_le_right _ _).trans (min_le_left _ _)
  have hε_r : ε ≤ r / 128 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_ω2 : ε ≤ L₁ / (2 * ω₂) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let N₁ : ℕ := ⌊(1 / (16 * freq)) / (4 * ε)⌋₊
  let N₂ : ℕ := ⌊(r / 8) / (2 * ε)⌋₊
  let N_bot : ℕ := ⌊(2 / 5 : ℝ) / (2 * ε)⌋₊ + 1
  have hN₁_ge : 1 / (128 * freq * ε) ≤ (N₁ : ℝ) := by
    have hgt : (1 / (16 * freq)) / (4 * ε) - 1 < (N₁ : ℝ) := Nat.sub_one_lt_floor _
    have hrew : (1 / (16 * freq)) / (4 * ε) = 2 * (1 / (128 * freq * ε)) := by ring
    have hbig : (4 : ℝ) ≤ 1 / (128 * freq * ε) := by
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ (by positivity : 0 < 512 * freq)).mp hε_freq
      linarith
    linarith
  have hN₂_ge : r / (32 * ε) ≤ (N₂ : ℝ) := by
    have hgt : (r / 8) / (2 * ε) - 1 < (N₂ : ℝ) := Nat.sub_one_lt_floor _
    have hrew : (r / 8) / (2 * ε) = 2 * (r / (32 * ε)) := by ring
    have hbig : (4 : ℝ) ≤ r / (32 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hN₁_le : (N₁ : ℝ) * (4 * ε) ≤ 1 / (16 * freq) :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hN₂_le : (N₂ : ℝ) * (2 * ε) ≤ r / 8 :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  let α_top := main3TopAngle n ε (N₁ := N₁)
  let β_bot := main3BotAngle ε (N_bot := N_bot)
  let Γ : Set Plane := (Set.range fun q ↦ γ.point (α_top q)) ∪
    Set.range fun j ↦ γ.point (β_bot j)
  have hΓ_sub : Γ ⊆ (F : Set Plane) := by
    rintro _ (⟨q, rfl⟩ | ⟨j, rfl⟩) <;> exact mem_oscillatorySymmetricCurve.mpr (mem_range_self _)
  have hε_le1 : ε ≤ 1 := hε_ω1.trans (by dsimp [ω₁]; linarith)
  obtain ⟨_, hpt_β, hα_dist_ge, hβ_dist_ge, htop_bot_dist, hΓ_sep⟩ :=
    main3_grid_sep n hε_pos hε_freq hε_le1 hN₁_le rfl
  have hbound := hK ω₁ ω₂ ε L₁ L₂ p 0 e₀ Γ hω₁_pos hω₁_lt hp_mem hε_pos
    (by linarith : ε < ω₁ / 4) (by dsimp [L₁]; positivity) (by dsimp [L₂]; positivity)
    he₀_norm hΓ_sub hΓ_sep
  clear H hK
  let S_lhs : Set ProdPlane :=
    sumMap ⁻¹' orientedRect 0 e₀ L₁ L₂ ∩ separatedProdSet F ω₁ ω₂ p ∩
      ((WithLp.equiv 2 (Plane × Plane)) ⁻¹' (Γ ×ˢ Γ))
  have hΓ_fin : Γ.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hS_fin : S_lhs.Finite := by
    let G_prod : Set ProdPlane := (WithLp.equiv 2 (Plane × Plane)) ⁻¹' (Γ ×ˢ Γ)
    let e : G_prod ≃ Γ × Γ :=
      { toFun := fun z ↦ ⟨⟨z.1.fst, z.2.1⟩, ⟨z.1.snd, z.2.2⟩⟩
        invFun := fun w ↦ ⟨WithLp.toLp 2 (w.1.1, w.2.1), ⟨w.1.2, w.2.2⟩⟩
        left_inv := fun z ↦ Subtype.ext ((WithLp.equiv 2 _).injective (Prod.ext rfl rfl))
        right_inv := fun _ ↦ rfl }
    have _ : Finite Γ := hΓ_fin.to_subtype
    have _ : Finite G_prod := Finite.of_equiv _ e.symm
    exact (Set.toFinite G_prod).subset inter_subset_right
  have hpair_mem : ∀ q : Fin (2 * (n + 1)) × Fin N₁,
      ∃ j₀ : ℕ, ∀ s : Fin N₂, ∃ hlt : j₀ + s.1 < N_bot,
        WithLp.toLp 2 (γ.point (α_top q), γ.point (β_bot ⟨j₀ + s.1, hlt⟩)) ∈ S_lhs :=
    main3_band_pair_exists n hε_pos hε_r hN₁_le hN₂_le rfl hpt_β htop_bot_dist
  choose fj₀ hfj₀ using hpair_mem
  let Ψ : (Fin (2 * (n + 1)) × Fin N₁) × Fin N₂ → S_lhs := fun x ↦
    ⟨WithLp.toLp 2 (γ.point (α_top x.1), γ.point (β_bot ⟨fj₀ x.1 + x.2.1, (hfj₀ x.1 x.2).1⟩)),
      (hfj₀ x.1 x.2).2⟩
  have hΨ_inj : Function.Injective Ψ := by
    rintro ⟨qx, sx⟩ ⟨qy, sy⟩ hxy
    have h1 : γ.point (α_top qx) = γ.point (α_top qy) :=
      congrArg WithLp.fst (congrArg Subtype.val hxy)
    have hq_eq : qx = qy := by
      by_contra hne
      have hd := hα_dist_ge hne
      rw [h1, dist_self] at hd; linarith
    subst hq_eq
    have h2 : γ.point (β_bot ⟨fj₀ qx + sx.1, (hfj₀ qx sx).1⟩) =
        γ.point (β_bot ⟨fj₀ qx + sy.1, (hfj₀ qx sy).1⟩) :=
      congrArg WithLp.snd (congrArg Subtype.val hxy)
    have hs_eq : sx = sy := by
      by_contra hne
      have hj_ne : (⟨fj₀ qx + sx.1, (hfj₀ qx sx).1⟩ : Fin N_bot) ≠
          ⟨fj₀ qx + sy.1, (hfj₀ qx sy).1⟩ := fun h ↦ by
        have hval : fj₀ qx + sx.1 = fj₀ qx + sy.1 := congrArg Fin.val h
        exact hne (Fin.ext (by omega))
      have hd := hβ_dist_ge hj_ne
      rw [h2, dist_self] at hd; linarith
    exact Prod.ext rfl hs_eq
  have _ : Finite S_lhs := hS_fin.to_subtype
  have hcard_nat : 2 * (n + 1) * N₁ * N₂ ≤ S_lhs.ncard := by
    have h1 := Nat.card_le_card_of_injective Ψ hΨ_inj
    rwa [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_fin,
      Nat.card_coe_set_eq] at h1
  have hlhs_ge : ((n + 1 : ℕ) : ℝ) * r / (2048 * freq * ε ^ 2) ≤ (S_lhs.ncard : ℝ) := by
    have h1 : 2 * ((n + 1 : ℕ) : ℝ) * (1 / (128 * freq * ε)) * (r / (32 * ε)) ≤
        2 * ((n + 1 : ℕ) : ℝ) * (N₁ : ℝ) * (N₂ : ℝ) := by
      have hpos1 : 0 ≤ 2 * ((n + 1 : ℕ) : ℝ) := by positivity
      have hstep1 : 2 * ((n + 1 : ℕ) : ℝ) * (1 / (128 * freq * ε)) ≤
          2 * ((n + 1 : ℕ) : ℝ) * (N₁ : ℝ) := mul_le_mul_of_nonneg_left hN₁_ge hpos1
      exact mul_le_mul hstep1 hN₂_ge (by positivity) (by positivity)
    have h2 : 2 * ((n + 1 : ℕ) : ℝ) * (N₁ : ℝ) * (N₂ : ℝ) ≤ (S_lhs.ncard : ℝ) := by
      exact_mod_cast hcard_nat
    calc ((n + 1 : ℕ) : ℝ) * r / (2048 * freq * ε ^ 2)
        = 2 * ((n + 1 : ℕ) : ℝ) * (1 / (128 * freq * ε)) * (r / (32 * ε)) := by ring
      _ ≤ 2 * ((n + 1 : ℕ) : ℝ) * (N₁ : ℝ) * (N₂ : ℝ) := h1
      _ ≤ (S_lhs.ncard : ℝ) := h2
  have hrhs_le : (K / (ω₁ * ε ^ 2)) * (L₁ + ε * ω₂) * (L₂ + ε) ≤
      8 * K * r / (freq * ε ^ 2) := by
    have hεω₂ : ε * ω₂ ≤ L₁ := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * ω₂)).mp hε_ω2
      linarith [mul_pos hε_pos hω₂_pos]
    have hεL₂ : ε ≤ L₂ := by dsimp [L₂]; linarith
    have hprod : (L₁ + ε * ω₂) * (L₂ + ε) ≤ 4 * L₁ * L₂ := by
      have h1 : L₁ + ε * ω₂ ≤ 2 * L₁ := by linarith
      have h2 : L₂ + ε ≤ 2 * L₂ := by linarith
      calc (L₁ + ε * ω₂) * (L₂ + ε) ≤ (2 * L₁) * (2 * L₂) :=
            mul_le_mul h1 h2 (by positivity) (by dsimp [L₁]; positivity)
        _ = 4 * L₁ * L₂ := by ring
    have hstep : (K / (ω₁ * ε ^ 2)) * ((L₁ + ε * ω₂) * (L₂ + ε)) ≤
        (K / (ω₁ * ε ^ 2)) * (4 * L₁ * L₂) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    have hident : (K / (ω₁ * ε ^ 2)) * (4 * L₁ * L₂) = 8 * K * r / (freq * ε ^ 2) := by
      dsimp [L₁, L₂, ω₁, r]
      field_simp [hA.ne', hfreq.ne', hε_pos.ne']
      ring
    linarith
  have hcontra : 8 * K * r / (freq * ε ^ 2) <
      ((n + 1 : ℕ) : ℝ) * r / (2048 * freq * ε ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity),
      show 8 * K * r * (2048 * freq * ε ^ 2) =
        (16384 * K) * (r * (freq * ε ^ 2)) by ring,
      show ((n + 1 : ℕ) : ℝ) * r * (freq * ε ^ 2) =
        ((n + 1 : ℕ) : ℝ) * (r * (freq * ε ^ 2)) by ring]
    have hn' : 16384 * K < ((n + 1 : ℕ) : ℝ) := by
      have hle : ((n : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      linarith
    exact mul_lt_mul_of_pos_right hn' (by positivity)
  linarith

/-- **Disproof of Lemma `\label{main3}` (`LMPrevised1.tex`, lines 490–495):** the verbatim
discrete rectangle preimage bound
`#(Φ⁻¹(A) ∩ (F × F) ∩ (Γ × Γ)) ≤ (K / (ω₁ ε²)) (L₁ + ε ω₂) (L₂ + ε)` is false. -/
theorem not_main3 :
    ¬ ∀ (F : FermiCurve), F.IsCr 2 → F.IsStrictlyConvex →
      ∃ K > 0, ∀ (ω₁ ω₂ ε L₁ L₂ : ℝ) (c n_dir : Plane) (Γ : Set Plane),
        0 < ω₁ → ω₁ < ω₂ / 2 →
        0 < ε → ε < ω₁ / 4 → 0 ≤ L₁ → 0 ≤ L₂ → ‖n_dir‖ = 1 →
        Γ ⊆ (F : Set Plane) → IsWeaklySeparated ε Γ →
        ((sumMap ⁻¹' orientedRect c n_dir L₁ L₂ ∩ prodCurve F F ∩
            ((WithLp.equiv 2 (Plane × Plane)) ⁻¹' (Γ ×ˢ Γ))).ncard : ℝ) ≤
          (K / (ω₁ * ε ^ 2)) * (L₁ + ε * ω₂) * (L₂ + ε) := by
  classical
  intro H
  refine not_main3_separatedProdSet fun F hcr hconv _ ↦ ?_
  obtain ⟨K, hK_pos, hK⟩ := H F hcr hconv
  refine ⟨K, hK_pos, fun ω₁ ω₂ ε L₁ L₂ p c n_dir Γ hω₁ hω₁₂ _ hε hεω hL₁ hL₂ hn hΓF hsep ↦ ?_⟩
  have hsub : sumMap ⁻¹' orientedRect c n_dir L₁ L₂ ∩ separatedProdSet F ω₁ ω₂ p ∩
        ((WithLp.equiv 2 (Plane × Plane)) ⁻¹' (Γ ×ˢ Γ)) ⊆
      sumMap ⁻¹' orientedRect c n_dir L₁ L₂ ∩ prodCurve F F ∩
        ((WithLp.equiv 2 (Plane × Plane)) ⁻¹' (Γ ×ˢ Γ)) :=
    fun _ hz ↦ ⟨⟨hz.1.1, (mem_separatedProdSet.mp hz.1.2).1⟩, hz.2⟩
  by_cases hΓ_fin : Γ.Finite
  · have hbig_fin : (sumMap ⁻¹' orientedRect c n_dir L₁ L₂ ∩ prodCurve F F ∩
        ((WithLp.equiv 2 (Plane × Plane)) ⁻¹' (Γ ×ˢ Γ))).Finite := by
      let G_prod : Set ProdPlane := (WithLp.equiv 2 (Plane × Plane)) ⁻¹' (Γ ×ˢ Γ)
      let e : G_prod ≃ Γ × Γ :=
        { toFun := fun z ↦ ⟨⟨z.1.fst, z.2.1⟩, ⟨z.1.snd, z.2.2⟩⟩
          invFun := fun w ↦ ⟨WithLp.toLp 2 (w.1.1, w.2.1), ⟨w.1.2, w.2.2⟩⟩
          left_inv := fun z ↦ Subtype.ext ((WithLp.equiv 2 _).injective (Prod.ext rfl rfl))
          right_inv := fun _ ↦ rfl }
      have _ : Finite Γ := hΓ_fin.to_subtype
      have _ : Finite G_prod := Finite.of_equiv _ e.symm
      exact (Set.toFinite G_prod).subset inter_subset_right
    have hle : ((sumMap ⁻¹' orientedRect c n_dir L₁ L₂ ∩ separatedProdSet F ω₁ ω₂ p ∩
          ((WithLp.equiv 2 (Plane × Plane)) ⁻¹' (Γ ×ˢ Γ))).ncard : ℝ) ≤
        ((sumMap ⁻¹' orientedRect c n_dir L₁ L₂ ∩ prodCurve F F ∩
          ((WithLp.equiv 2 (Plane × Plane)) ⁻¹' (Γ ×ˢ Γ))).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub hbig_fin
    exact hle.trans (hK ω₁ ω₂ ε L₁ L₂ c n_dir Γ hω₁ hω₁₂ hε hεω hL₁ hL₂ hn hΓF hsep)
  · exfalso
    have hI_arc : F.IsCurveArc (F.param '' Icc 0 (F.length / 2)) (F.length / 2) :=
      F.isCurveArc_iff.mpr ⟨half_pos F.length_pos, half_lt_self F.length_pos, 0, by simp⟩
    have hI2_arc : F.IsCurveArc (F.param '' Icc (F.length / 2) F.length) (F.length / 2) :=
      F.isCurveArc_iff.mpr ⟨half_pos F.length_pos, half_lt_self F.length_pos, F.length / 2,
        by rw [add_halves]⟩
    have h1 := (finite_and_ncard_inter_isCurveArc_le F hε
      (show F.length / 2 ≤ (F.length / (2 * ε)) * ε by field_simp [hε.ne']; linarith) hI_arc hsep).1
    have h2 := (finite_and_ncard_inter_isCurveArc_le F hε
      (show F.length / 2 ≤ (F.length / (2 * ε)) * ε by field_simp [hε.ne']; linarith) hI2_arc
      hsep).1
    refine hΓ_fin ((h1.union h2).subset fun k hk ↦ ?_)
    have hkF := hΓF hk
    let s := F.arcParam k
    have hs := F.arcParam_mem_Ico k
    have hps := F.param_arcParam hkF
    by_cases hhalf : s ≤ F.length / 2
    · exact Or.inl ⟨hk, s, ⟨hs.1, hhalf⟩, hps⟩
    · exact Or.inr ⟨hk, s, ⟨by linarith, hs.2.le⟩, hps⟩

end Papers.arxiv_2109_02135
