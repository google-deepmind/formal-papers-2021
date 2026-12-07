module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Giacomo Como, Fabio
   Fagnani, "On SIR epidemic models with feedback-controlled interactions and network effects",
   arXiv:2105.01538 (v1), https://arxiv.org/abs/2105.01538. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01538.SmoothSIRThreshold
public import Papers.arxiv_2105_01538.ThresholdSIRBasic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Regime Classification for the Piecewise-Constant Threshold SIR Model

Formalization of Theorem 2, Remark 2, and Figure 2 in
Section III ("SIR model with threshold terms") of Alutto, Como, and Fagnani (`arXiv:2105.01538v2`).

1. **Critical threshold and crossing-abscissa analysis**: strict monotonicity of the classical
   `β`-SIR orbit curve on `[ρ, 1 - ε]`, strict bounds `ε < sirThresholdCritical ε ρ ρBar <
   sirPeakInfection ε ρ` when `ρ < ρBar < 1 - ε` (`sirThresholdCritical_bounds`,
   `sirThresholdCritical_le_bounds`), unique crossing abscissa solving the true orbit relation
   `x_c - ρ * log x_c + ρ * log (1 - ε) + k - 1 = 0` (`existsUnique_sirThreshold_crossing`), and
   unique pre-peak crossing time along the classical `β`-SIR trajectory
   (`existsUnique_sirClassical_crossing`).
2. **Complete three-regime classification with Filippov existence and uniqueness**:
   - Regime (a) (`sirThreshold_regime_a`): `sirPeakInfection ε ρ < k` — the unique Filippov
     solution stays strictly below `k` and coincides globally with the classical `β`-SIR model.
   - Regime (b) (`sirThreshold_regime_b`): `sirThresholdCritical ε ρ ρBar < k <
     sirPeakInfection ε ρ` — the unique Filippov solution hits `y = k` at `t₁ > 0`, slides affinely
     on `sirSlidingManifold` over `[t₁, t₂]` with `t₂ = t₁ + ((q t₁).1 - ρ) / (γ * k)`, and then
     decreases strictly to `0` as a classical `β`-SIR solution with peak `k`.
   - Regime (c) (`sirThreshold_regime_c`): repaired with `ρBar < 1 - ε` and the corrected crossing
     equation — the unique Filippov solution attains peak
     `sirPeakInfection ε ρBar + (ρBar - ρ) * log ((1 - ε) / x_c)` at `tStar > 0`, exhibits the
     nonnegative delay penalty `(ρBar - ρ) * log ((1 - ε) / x_c)` (strictly positive for `ε < k`),
     and satisfies the decreasing-phase dichotomy between direct crossing into `{y < k}` and
     secondary sliding along `sirSlidingManifold` (plus immediate sliding from `(ρBar, k)` at the
     boundary `k = sirThresholdCritical ε ρ ρBar`).
3. **Counterexamples and intended-domain witnesses**: concrete counterexamples documenting the sign
   flip in `\label{ycross-contr}` (`sirThreshold_ycross_sign_counterexample`) and the boundary case
   `1 - ε < ρBar`, `k = ε = m` (`sirThreshold_regime_c_large_rhoBar_counterexample`), together with
   intended-domain witnesses across all three regimes including Figure 2's parameter sets
   (`sirThreshold_intended_domain_witnesses`).

## Main declarations

- `Papers.arxiv_2105_01538.sirThresholdCritical_bounds`,
  `Papers.arxiv_2105_01538.sirThresholdCritical_le_bounds`,
  `Papers.arxiv_2105_01538.existsUnique_sirThreshold_crossing`,
  `Papers.arxiv_2105_01538.existsUnique_sirClassical_crossing`.
- `Papers.arxiv_2105_01538.sirThreshold_regime_a`,
  `Papers.arxiv_2105_01538.sirThreshold_regime_b`,
  `Papers.arxiv_2105_01538.sirThreshold_regime_c`.
- `Papers.arxiv_2105_01538.sirThreshold_ycross_sign_counterexample`,
  `Papers.arxiv_2105_01538.sirThreshold_regime_c_large_rhoBar_counterexample`,
  `Papers.arxiv_2105_01538.sirThreshold_intended_domain_witnesses`.

## Source correspondence

- Source file: `SIR-nonlinear-CDC21-Giacomo.tex`, Section III
  (`\label{sec:3}`, lines 368–450):
  - `\label{theo-SIRdisc}`(a) (line 381): `sirThreshold_regime_a`.
  - `\label{theo-SIRdisc}`(b) (lines 382–386): `sirThreshold_regime_b`.
  - `\label{theo-SIRdisc}`(c), and Remark 2
    (lines 387–431): `existsUnique_sirThreshold_crossing`, `sirThreshold_regime_c`.
  - `\label{fig2}` (line 368): `sirThreshold_intended_domain_witnesses`.

## Formalization Notes

- **Sign discrepancy in `\label{ycross-contr}` (line 403 of `arXiv:2105.01538v2`)**: from the
  classical `β`-SIR orbit invariant `y = 1 - x + ρ log x - ρ log (1 - ε)`, setting `y = k` yields
  `x(k) - ρ log x(k) + ρ log (1 - ε) + k - 1 = 0`, whereas `\label{ycross-contr}` writes opposite
  signs on the two logarithmic terms (`+ ρ log x(k) - ρ log (1 - ε)`). Verified by
  `sirThreshold_ycross_sign_counterexample` and repaired in `existsUnique_sirThreshold_crossing`
  and `sirThreshold_regime_c`.
- **Missing `ρBar < 1 - ε` hypothesis in `\label{theo-SIRdisc}`(c) (lines 377, 387–396 of
  `arXiv:2105.01538v2`)**: when `ρ < 1 - ε < ρBar`, the threshold function gives
  `m(ε, ρ, ρBar) = ε`, so `k = ε` satisfies `ε ≤ k ≤ m`. In that case the initial state
  `(1 - ε, ε, 0)` lies on the sliding manifold `Ω`, the unique Filippov solution slides at constant
  `y = ε` and then decreases to `0` with true maximum `ε`, whereas `\label{ymax-contr}` evaluates
  to `M(ε, ρBar) > ε`. Verified by `sirThreshold_regime_c_large_rhoBar_counterexample` and repaired
  in `sirThreshold_regime_c` by requiring `γ / βBar < 1 - ε` (matching the proof's own remark on
  line 417).
-/

public section

open Filter Function MeasureTheory ODE Real Set
open scoped Topology

namespace Papers.arxiv_2105_01538

/-! ### 1. Critical Threshold Bounds and Crossing-Abscissa Analysis -/

private lemma strictMonoOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ}
    (h1 : StrictMonoOn f (Icc a b)) (h2 : StrictMonoOn f (Icc b c)) :
    StrictMonoOn f (Icc a c) := by
  intro u hu v hv huv
  rcases le_or_gt v b with hvb | hbv
  · exact h1 ⟨hu.1, huv.le.trans hvb⟩ ⟨hu.1.trans huv.le, hvb⟩ huv
  · rcases le_or_gt b u with hbu | hub
    · exact h2 ⟨hbu, huv.le.trans hv.2⟩ ⟨hbu.trans huv.le, hv.2⟩ huv
    · exact (h1 ⟨hu.1, hub.le⟩ ⟨hu.1.trans hub.le, le_rfl⟩ hub).trans
        (h2 ⟨le_rfl, hbv.le.trans hv.2⟩ ⟨hbv.le, hv.2⟩ hbv)

private lemma strictAntiOn_Ici_of_Icc_Ici {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h1 : StrictAntiOn f (Icc a b)) (h2 : StrictAntiOn f (Ici b)) :
    StrictAntiOn f (Ici a) := by
  intro u hu v hv huv
  rcases le_or_gt v b with hvb | hbv
  · exact h1 ⟨hu, huv.le.trans hvb⟩ ⟨hu.trans huv.le, hvb⟩ huv
  · rcases le_or_gt b u with hbu | hub
    · exact h2 hbu (hbu.trans huv.le) huv
    · exact (h2 le_rfl hbv.le hbv).trans (h1 ⟨hu, hub.le⟩ ⟨hab, le_rfl⟩ hub)

private lemma antitoneOn_Ici_of_Icc_Ici {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h1 : AntitoneOn f (Icc a b)) (h2 : AntitoneOn f (Ici b)) :
    AntitoneOn f (Ici a) := by
  intro u hu v hv huv
  rcases le_or_gt v b with hvb | hbv
  · exact h1 ⟨hu, huv.trans hvb⟩ ⟨hu.trans huv, hvb⟩ huv
  · rcases le_or_gt b u with hbu | hub
    · exact h2 hbu (hbu.trans huv) huv
    · exact (h2 le_rfl hbv.le hbv.le).trans (h1 ⟨hu, hub.le⟩ ⟨hab, le_rfl⟩ hub.le)

private lemma mem_sirSlidingManifold_of_affine {β βBar γ k t₀ t₁ x₀ z₀ : ℝ}
    (hγ : 0 < γ) (hk : 0 < k) (hx₀_le : x₀ ≤ γ / βBar) (hx₀_le1 : x₀ ≤ 1)
    (ht₁ : t₁ = t₀ + (x₀ - γ / β) / (γ * k)) {q : ℝ → ℝ × ℝ × ℝ}
    (haff : ∀ t ∈ Icc t₀ t₁, q t = (x₀ - γ * k * (t - t₀), k, z₀ + γ * k * (t - t₀))) :
    ∀ t ∈ Icc t₀ t₁, (q t).2.1 = k ∧
      ((q t).1, (q t).2.1) ∈ sirSlidingManifold (γ / β) (γ / βBar) k := by
  intro t ht
  have hqt := haff t ht
  have hγk_pos : 0 < γ * k := mul_pos hγ hk
  have hcancel : γ * k * (t₁ - t₀) = x₀ - γ / β := by
    rw [ht₁]; field_simp [hγk_pos.ne']; ring
  have hmul1 : 0 ≤ γ * k * (t - t₀) := mul_nonneg hγk_pos.le (sub_nonneg.mpr ht.1)
  have hmul2 : γ * k * (t - t₀) ≤ x₀ - γ / β := by
    rw [← hcancel]; exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 t₀) hγk_pos.le
  refine ⟨by rw [hqt], ?_⟩
  rw [hqt, mem_sirSlidingManifold_iff]
  exact ⟨by dsimp only; linarith, le_min (by dsimp only; linarith) (by dsimp only; linarith), rfl⟩

private lemma strictAntiOn_orbitCurve {ε ρ : ℝ} (hρ : 0 < ρ) :
    StrictAntiOn (fun x ↦ 1 - x + ρ * Real.log x - ρ * Real.log (1 - ε)) (Icc ρ (1 - ε)) := by
  have hcont : ContinuousOn (fun x ↦ 1 - x + ρ * Real.log x - ρ * Real.log (1 - ε))
      (Icc ρ (1 - ε)) := by
    have hlog : ContinuousOn Real.log (Icc ρ (1 - ε)) :=
      Real.continuousOn_log.mono fun x hx ↦ (hρ.trans_le hx.1).ne'
    exact ((continuousOn_const.sub continuousOn_id).add (continuousOn_const.mul hlog)).sub
      continuousOn_const
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc ρ (1 - ε))
    (f' := fun x ↦ -1 + ρ / x) hcont (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Icc] at hx
    have hx_ne : x ≠ 0 := (hρ.trans hx.1).ne'
    have h1 : HasDerivAt (fun u ↦ 1 - u) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun u ↦ ρ * Real.log u) (ρ / x) x := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hx_ne).const_mul ρ
    exact ((h1.add h2).sub_const (ρ * Real.log (1 - ε))).hasDerivWithinAt
  · rw [interior_Icc] at hx
    have hdiv : ρ / x < 1 := (div_lt_one (hρ.trans hx.1)).mpr hx.1
    linarith

/-- Strict bounds `ε < sirThresholdCritical ε ρ ρBar < sirPeakInfection ε ρ` whenever
`0 < ρ < ρBar < 1 - ε`. -/
theorem sirThresholdCritical_bounds {ε ρ ρBar : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < ρBar)
    (hρBar_lt : ρBar < 1 - ε) :
    ε < sirThresholdCritical ε ρ ρBar ∧ sirThresholdCritical ε ρ ρBar < sirPeakInfection ε ρ := by
  have hsanti := strictAntiOn_orbitCurve (ε := ε) hρ
  have h1ε_pos : 0 < 1 - ε := hρ.trans (hρ_lt.trans hρBar_lt)
  have hρBar_pos : 0 < ρBar := hρ.trans hρ_lt
  have hg_hi : (1 - (1 - ε) + ρ * Real.log (1 - ε) - ρ * Real.log (1 - ε)) = ε := by ring
  have hg_mid : 1 - ρBar + ρ * Real.log ρBar - ρ * Real.log (1 - ε) =
      sirThresholdCritical ε ρ ρBar := by
    rw [sirThresholdCritical_of_lt hρBar_lt, Real.log_div hρBar_pos.ne' h1ε_pos.ne']; ring
  have hg_lo : 1 - ρ + ρ * Real.log ρ - ρ * Real.log (1 - ε) = sirPeakInfection ε ρ := by
    rw [sirPeakInfection_apply]
  have hlt1 := hsanti ⟨hρ_lt.le, hρBar_lt.le⟩ ⟨(hρ_lt.trans hρBar_lt).le, le_rfl⟩ hρBar_lt
  have hlt2 := hsanti ⟨le_rfl, (hρ_lt.trans hρBar_lt).le⟩ ⟨hρ_lt.le, hρBar_lt.le⟩ hρ_lt
  exact ⟨by linarith [hg_hi, hg_mid], by linarith [hg_mid, hg_lo]⟩

/-- General bounds `ε ≤ sirThresholdCritical ε ρ ρBar < sirPeakInfection ε ρ` whenever
`0 < ρ < ρBar` and `ρ < 1 - ε` (without restricting the relative order of `ρBar` and `1 - ε`). -/
theorem sirThresholdCritical_le_bounds {ε ρ ρBar : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < ρBar)
    (hρ1 : ρ < 1 - ε) :
    ε ≤ sirThresholdCritical ε ρ ρBar ∧ sirThresholdCritical ε ρ ρBar < sirPeakInfection ε ρ := by
  rcases lt_or_ge ρBar (1 - ε) with hlt | hge
  · have hb := sirThresholdCritical_bounds hρ hρ_lt hlt
    exact ⟨hb.1.le, hb.2⟩
  · rw [sirThresholdCritical_of_le hge]
    have hsanti := strictAntiOn_orbitCurve (ε := ε) hρ
    have hlt := hsanti ⟨le_rfl, hρ1.le⟩ ⟨hρ1.le, le_rfl⟩ hρ1
    refine ⟨le_rfl, ?_⟩
    rw [sirPeakInfection_apply]
    linarith

/-- **Unique crossing abscissa** solving the corrected orbit crossing relation
`x_c - ρ * log x_c + ρ * log (1 - ε) + k - 1 = 0` on `Icc ρBar (1 - ε)` whenever
`0 < ρ < ρBar < 1 - ε` and `ε ≤ k ≤ sirThresholdCritical ε ρ ρBar`. -/
theorem existsUnique_sirThreshold_crossing {ε ρ ρBar k : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < ρBar)
    (hρBar_lt : ρBar < 1 - ε) (hk_lo : ε ≤ k) (hk_hi : k ≤ sirThresholdCritical ε ρ ρBar) :
    ∃! x_c : ℝ, x_c ∈ Icc ρBar (1 - ε) ∧
      x_c - ρ * Real.log x_c + ρ * Real.log (1 - ε) + k - 1 = 0 := by
  let g : ℝ → ℝ := fun x ↦ 1 - x + ρ * Real.log x - ρ * Real.log (1 - ε)
  have hsanti := strictAntiOn_orbitCurve (ε := ε) hρ
  have h1ε_pos : 0 < 1 - ε := hρ.trans (hρ_lt.trans hρBar_lt)
  have hρBar_pos : 0 < ρBar := hρ.trans hρ_lt
  have hcont : ContinuousOn g (Icc ρBar (1 - ε)) := by
    have hlog : ContinuousOn Real.log (Icc ρBar (1 - ε)) :=
      Real.continuousOn_log.mono fun x hx ↦ (hρBar_pos.trans_le hx.1).ne'
    exact ((continuousOn_const.sub continuousOn_id).add (continuousOn_const.mul hlog)).sub
      continuousOn_const
  have hg_hi : g (1 - ε) = ε := by dsimp [g]; ring
  have hg_lo : g ρBar = sirThresholdCritical ε ρ ρBar := by
    dsimp [g]
    rw [sirThresholdCritical_of_lt hρBar_lt, Real.log_div hρBar_pos.ne' h1ε_pos.ne']
    ring
  obtain ⟨x_c, hx_mem, hgx⟩ :=
    intermediate_value_Icc' hρBar_lt.le hcont ⟨hg_hi.symm ▸ hk_lo, hg_lo.symm ▸ hk_hi⟩
  refine ⟨x_c, ⟨hx_mem, by dsimp [g] at hgx; linarith⟩, ?_⟩
  rintro x' ⟨hx'_mem, hxeq⟩
  have hgx' : g x' = k := by dsimp [g]; linarith
  have hsub : Icc ρBar (1 - ε) ⊆ Icc ρ (1 - ε) := Icc_subset_Icc_left hρ_lt.le
  exact (hsanti.injOn (hsub hx'_mem) (hsub hx_mem) (hgx'.trans hgx.symm))

/-- **Unique pre-peak crossing time along the classical `β`-SIR trajectory** from `(1 - ε, ε, 0)`
for any threshold `ε ≤ k < sirPeakInfection ε (γ / β)`. -/
theorem existsUnique_sirClassical_crossing {β γ ε k : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hε : 0 < ε)
    (hR0 : 1 < (1 - ε) / (γ / β)) {qβ : ℝ → ℝ × ℝ × ℝ} (hqβ0 : qβ 0 = (1 - ε, ε, 0))
    (hqβ : IsSIRModifiedSolFrom (fun _ ↦ β) γ 0 qβ) (hk_lo : ε ≤ k)
    (hk_hi : k < sirPeakInfection ε (γ / β)) :
    ∃ t_c : ℝ,
      0 ≤ t_c ∧
      γ / β < (qβ t_c).1 ∧
      (qβ t_c).1 ≤ 1 - ε ∧
      (qβ t_c).2.1 = k ∧
      StrictMonoOn (fun t ↦ (qβ t).2.1) (Icc 0 t_c) ∧
      (∀ t ∈ Ico 0 t_c, (qβ t).2.1 < k) ∧
      ((qβ t_c).1 - (γ / β) * Real.log (qβ t_c).1 + (γ / β) * Real.log (1 - ε) + k - 1 = 0) ∧
      (∀ t' : ℝ, 0 ≤ t' → γ / β < (qβ t').1 → (qβ t').2.1 = k → t' = t_c) ∧
      (k = ε ↔ t_c = 0) ∧
      (ε < k ↔ 0 < t_c) := by
  have hρ_pos : 0 < γ / β := div_pos hγ hβ
  have hρ_lt : γ / β < 1 - ε := (one_lt_div hρ_pos).mp hR0
  obtain ⟨tPeak, htPeak, hxtPeak, hytPeak, hsmono, -, hx_santi, -⟩ :=
    sirClassical_peak_eq_sirPeakInfection hβ hγ hε hR0 hqβ0 hqβ
  have hy_cont : ContinuousOn (fun t ↦ (qβ t).2.1) (Icc 0 tPeak) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn
      (hqβ.continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨t_c, htc_mem, hytc⟩ := intermediate_value_Icc htPeak.le hy_cont
    ⟨by rw [hqβ0]; exact hk_lo, hytPeak.symm ▸ hk_hi.le⟩
  dsimp only at hytc
  have htc_lt : t_c < tPeak := lt_of_le_of_ne htc_mem.2 fun hEq ↦ by linarith [hEq ▸ hytc, hytPeak]
  have hxtc_gt : γ / β < (qβ t_c).1 := hxtPeak ▸ hx_santi htc_mem.1 htPeak.le htc_lt
  have hxtc_le : (qβ t_c).1 ≤ 1 - ε := by
    have h0 : (qβ 0).1 = 1 - ε := by rw [hqβ0]
    exact h0 ▸ hx_santi.antitoneOn le_rfl htc_mem.1 htc_mem.1
  have horb := sirClassical_orbit_eq hβ hγ hε.le (by linarith) hqβ0 hqβ t_c htc_mem.1
  refine ⟨t_c, htc_mem.1, hxtc_gt, hxtc_le, hytc,
    hsmono.mono (Icc_subset_Icc_right htc_lt.le),
    fun t ht ↦ hytc ▸ hsmono ⟨ht.1, ht.2.le.trans htc_lt.le⟩ htc_mem ht.2,
    by linarith [horb.2.2, hytc], ?_, ?_, ?_⟩
  · intro t' ht' hxt' hyt'
    have ht'_lt : t' < tPeak := by
      by_contra hge
      have hle := hx_santi.antitoneOn htPeak.le ht' (not_lt.mp hge)
      linarith [hxtPeak]
    exact hsmono.injOn ⟨ht', ht'_lt.le⟩ htc_mem (hyt'.trans hytc.symm)
  · constructor
    · intro hkeq
      have h0 : (qβ 0).2.1 = k := by rw [hqβ0, hkeq]
      exact (hsmono.injOn ⟨le_rfl, htPeak.le⟩ htc_mem (h0.trans hytc.symm)).symm
    · intro h0; rw [h0, hqβ0] at hytc; exact hytc.symm
  · constructor
    · intro hlt
      refine lt_of_le_of_ne htc_mem.1 fun h0 ↦ ?_
      rw [← h0, hqβ0] at hytc; linarith
    · intro hpos
      have h0 : (qβ 0).2.1 = ε := by rw [hqβ0]
      exact h0 ▸ hytc ▸ hsmono ⟨le_rfl, htPeak.le⟩ htc_mem hpos

private lemma eqOn_classical_of_init_lt_threshold {β βBar γ k t₁ : ℝ} (hβBar : 0 < βBar)
    (hβ : βBar ≤ β) (hγ : 0 < γ) {q qβ : ℝ → ℝ × ℝ × ℝ} (hq0 : q 0 ∈ sirSimplex)
    (hx0 : 0 < (q 0).1) (hy0 : 0 < (q 0).2.1) (hy0_lt : (q 0).2.1 < k)
    (hq : IsSIRThresholdSolFrom β βBar γ k 0 q) (ht₁ : 0 ≤ t₁)
    (hqβ0 : qβ 0 = q 0) (hqβ : IsSIRModifiedSolFrom (fun _ ↦ β) γ 0 qβ)
    (hlt_cl : ∀ t ∈ Ico 0 t₁, (qβ t).2.1 < k) :
    EqOn q qβ (Icc 0 t₁) := by
  have hlt_all : ∀ t ∈ Ioo 0 t₁, (q t).2.1 < k := by
    by_contra hnot
    push Not at hnot
    obtain ⟨tb, htb, hytb⟩ := hnot
    let S : Set ℝ := {s ∈ Icc 0 t₁ | k ≤ (q s).2.1}
    have hy_cont : ContinuousOn (fun s ↦ (q s).2.1) (Icc 0 t₁) :=
      (continuous_fst.comp continuous_snd).comp_continuousOn
        (hq.continuousOn.mono Icc_subset_Ici_self)
    have hS_closed : IsClosed S := hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let tHit : ℝ := sInf S
    have htb_mem : tb ∈ S := ⟨⟨htb.1.le, htb.2.le⟩, hytb⟩
    have htHit_mem : tHit ∈ S := hS_closed.csInf_mem ⟨tb, htb_mem⟩ hS_bdd
    have htHit_lt : tHit < t₁ := (csInf_le hS_bdd htb_mem).trans_lt htb.2
    have htHit_pos : 0 < tHit :=
      lt_of_le_of_ne htHit_mem.1.1 fun h0 ↦ by linarith [h0 ▸ htHit_mem.2]
    have hlt_before : ∀ s ∈ Ioo 0 tHit, (q s).2.1 < k := fun s hs ↦ by
      by_contra hge
      exact (not_le_of_gt hs.2)
        (csInf_le hS_bdd ⟨⟨hs.1.le, hs.2.le.trans htHit_lt.le⟩, not_lt.mp hge⟩)
    have heq := eqOn_classical_of_lt_threshold hβBar hβ hγ hq0 hx0 hy0 hq htHit_pos.le
      hlt_before hqβ0 hqβ ⟨htHit_pos.le, le_rfl⟩
    have hlt_hit := hlt_cl tHit ⟨htHit_pos.le, htHit_lt⟩
    rw [← heq] at hlt_hit
    linarith [htHit_mem.2]
  exact eqOn_classical_of_lt_threshold hβBar hβ hγ hq0 hx0 hy0 hq ht₁ hlt_all hqβ0 hqβ

/-! ### 2. Main Regime Classification (Regimes (a), (b), and (c)) -/

/-- **Threshold SIR Regime (a) (`sirPeakInfection ε (γ / β) < k`)**: there exists a unique global
Filippov solution starting at `(1 - ε, ε, 0)`; it remains strictly below the threshold `k` for all
`t ≥ 0`, coincides globally with the classical `β`-SIR solution, and attains global peak infection
`sirPeakInfection ε (γ / β)`. -/
theorem sirThreshold_regime_a {β βBar γ ε k : ℝ} (hβBar : 0 < βBar) (hβ : βBar < β)
    (hγ : 0 < γ) (hε : 0 < ε) (hR0 : 1 < (1 - ε) / (γ / β))
    (hk : sirPeakInfection ε (γ / β) < k) :
    (∃ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) ∧ IsSIRThresholdSolFrom β βBar γ k 0 q) ∧
    ∀ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) → IsSIRThresholdSolFrom β βBar γ k 0 q →
      (∀ t ∈ Ici (0 : ℝ), (q t).2.1 < k) ∧
      IsSIRModifiedSolFrom (fun _ ↦ β) γ 0 q ∧
      (∀ q' : ℝ → ℝ × ℝ × ℝ, q' 0 = (1 - ε, ε, 0) → IsSIRThresholdSolFrom β βBar γ k 0 q' →
        EqOn q' q (Ici 0)) ∧
      IsGreatest ((fun t ↦ (q t).2.1) '' Ici 0) (sirPeakInfection ε (γ / β)) := by
  have hβ_pos : 0 < β := hβBar.trans hβ
  have hρ_pos : 0 < γ / β := div_pos hγ hβ_pos
  have hρ_lt : γ / β < 1 - ε := (one_lt_div hρ_pos).mp hR0
  have hp0 : ((1 - ε, ε, 0) : ℝ × ℝ × ℝ) ∈ sirSimplex := by
    rw [mem_sirSimplex_iff]; exact ⟨by linarith, hε.le, le_rfl, by ring⟩
  obtain ⟨qβ, hqβ0, -, -, hqβ_sol, -⟩ :=
    existsUnique_sirModifiedSol (f := fun _ ↦ β) hγ contDiff_const hp0
  obtain ⟨-, -, -, -, -, -, -, hgreatβ⟩ :=
    sirClassical_peak_eq_sirPeakInfection hβ_pos hγ hε hR0 hqβ0 hqβ_sol
  have hltβ : ∀ t ∈ Ici (0 : ℝ), (qβ t).2.1 < k := fun t ht ↦
    (hgreatβ.2 ⟨t, ht, rfl⟩).trans_lt hk
  have hqβ_fil : IsSIRThresholdSolFrom β βBar γ k 0 qβ :=
    isFilippovSolFrom_of_classical_lt hqβ_sol fun t ht ↦ hltβ t ht.le
  have heq_ref : ∀ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) →
      IsSIRThresholdSolFrom β βBar γ k 0 q → EqOn q qβ (Ici 0) := by
    intro q hq0 hq_sol t ht
    exact eqOn_classical_of_init_lt_threshold hβBar hβ.le hγ (hq0 ▸ hp0)
      (by rw [hq0]; linarith) (by rw [hq0]; exact hε)
      (by rw [hq0, ← hqβ0]; exact hltβ 0 le_rfl) hq_sol ht (hqβ0.trans hq0.symm) hqβ_sol
      (fun s hs ↦ hltβ s hs.1) ⟨ht, le_rfl⟩
  refine ⟨⟨qβ, hqβ0, hqβ_fil⟩, fun q hq0 hq_sol ↦ ?_⟩
  have hEq := heq_ref q hq0 hq_sol
  have hmod : IsSIRModifiedSolFrom (fun _ ↦ β) γ 0 q := fun t ht ↦ by
    rw [hEq ht]
    exact (hqβ_sol t ht).congr (fun s hs ↦ hEq hs) (hEq ht)
  have himg : (fun t ↦ (q t).2.1) '' Ici 0 = (fun t ↦ (qβ t).2.1) '' Ici 0 :=
    image_congr fun t ht ↦ congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (hEq ht)
  exact ⟨fun t ht ↦ hEq ht ▸ hltβ t ht, hmod,
    fun q' hq'0 hq'_sol t ht ↦ (heq_ref q' hq'0 hq'_sol ht).trans (hEq ht).symm,
    himg ▸ hgreatβ⟩

/-- **Threshold SIR Regime (b) (`sirThresholdCritical ε (γ / β) (γ / βBar) < k <
sirPeakInfection ε (γ / β)`)**: there exists a unique global Filippov solution starting at
`(1 - ε, ε, 0)`, and there exist `0 < t₁ < t₂` with `t₂ = t₁ + ((q t₁).1 - γ / β) / (γ * k)` such
that `q` increases strictly on `[0, t₁]` to `y = k`, slides along `sirSlidingManifold` at constant
`y = k` on `[t₁, t₂]` until `(q t₂).1 = γ / β`, and then decreases strictly to `0` on `[t₂, ∞)`
with global maximum `k`. -/
theorem sirThreshold_regime_b {β βBar γ ε k : ℝ} (hβBar : 0 < βBar) (hβ : βBar < β)
    (hγ : 0 < γ) (hε : 0 < ε) (hR0 : 1 < (1 - ε) / (γ / β))
    (hk_lo : sirThresholdCritical ε (γ / β) (γ / βBar) < k)
    (hk_hi : k < sirPeakInfection ε (γ / β)) :
    (∃ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) ∧ IsSIRThresholdSolFrom β βBar γ k 0 q) ∧
    ∀ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) → IsSIRThresholdSolFrom β βBar γ k 0 q →
      (∀ q' : ℝ → ℝ × ℝ × ℝ, q' 0 = (1 - ε, ε, 0) → IsSIRThresholdSolFrom β βBar γ k 0 q' →
        EqOn q' q (Ici 0)) ∧
      ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧
        t₂ = t₁ + ((q t₁).1 - γ / β) / (γ * k) ∧
        (∀ t ∈ Icc t₁ t₂, (q t).2.1 = k ∧
          ((q t).1, (q t).2.1) ∈ sirSlidingManifold (γ / β) (γ / βBar) k) ∧
        StrictMonoOn (fun t ↦ (q t).2.1) (Icc 0 t₁) ∧
        MonotoneOn (fun t ↦ (q t).2.1) (Icc 0 t₁) ∧
        StrictAntiOn (fun t ↦ (q t).2.1) (Ici t₂) ∧
        AntitoneOn (fun t ↦ (q t).2.1) (Ici t₂) ∧
        Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 0) ∧
        IsGreatest ((fun t ↦ (q t).2.1) '' Ici 0) k := by
  have hβ_pos : 0 < β := hβBar.trans hβ
  have hρ_pos : 0 < γ / β := div_pos hγ hβ_pos
  have hρ_lt_ρBar : γ / β < γ / βBar := div_lt_div_of_pos_left hγ hβBar hβ
  have hρ_lt : γ / β < 1 - ε := (one_lt_div hρ_pos).mp hR0
  have hε_lt_k : ε < k := (sirThresholdCritical_le_bounds hρ_pos hρ_lt_ρBar hρ_lt).1.trans_lt hk_lo
  have hk_pos : 0 < k := hε.trans hε_lt_k
  have hp0 : ((1 - ε, ε, 0) : ℝ × ℝ × ℝ) ∈ sirSimplex := by
    rw [mem_sirSimplex_iff]; exact ⟨by linarith, hε.le, le_rfl, by ring⟩
  obtain ⟨qβ, hqβ0, hqβ_mem, -, hqβ_sol, -⟩ :=
    existsUnique_sirModifiedSol (f := fun _ ↦ β) hγ contDiff_const hp0
  obtain ⟨t₁, ht₁_nn, hxt₁_gt, hxt₁_le, hyt₁, hsmono₁, hlt₁, horb₁, -, -, hpos_iff⟩ :=
    existsUnique_sirClassical_crossing hβ_pos hγ hε hR0 hqβ0 hqβ_sol hε_lt_k.le hk_hi
  have ht₁_pos : 0 < t₁ := hpos_iff.mp hε_lt_k
  have hxt₁_lt_ρBar : (qβ t₁).1 < γ / βBar := by
    rcases lt_or_ge (γ / βBar) (1 - ε) with hρBar_lt | hρBar_ge
    · have hsanti := strictAntiOn_orbitCurve (ε := ε) hρ_pos
      have h1ε_pos : 0 < 1 - ε := hρ_pos.trans hρ_lt
      have hρBar_pos : 0 < γ / βBar := div_pos hγ hβBar
      have hg_mid : 1 - γ / βBar + (γ / β) * Real.log (γ / βBar) - (γ / β) * Real.log (1 - ε) =
          sirThresholdCritical ε (γ / β) (γ / βBar) := by
        rw [sirThresholdCritical_of_lt hρBar_lt, Real.log_div hρBar_pos.ne' h1ε_pos.ne']; ring
      by_contra hge
      have hle := hsanti.antitoneOn ⟨hρ_lt_ρBar.le, hρBar_lt.le⟩ ⟨hxt₁_gt.le, hxt₁_le⟩
        (not_lt.mp hge)
      linarith [horb₁, hg_mid]
    · have hlt_1ε : (qβ t₁).1 < 1 - ε := by
        have h0 : (qβ 0).1 = 1 - ε := by rw [hqβ0]
        have hx_santi := strictAntiOn_fst_of_pos hγ.le continuous_const (fun _ _ ↦ hβ_pos)
          (hqβ0 ▸ hp0) (by rw [hqβ0]; linarith) (by rw [hqβ0]; exact hε) hqβ_sol
        exact h0 ▸ hx_santi le_rfl ht₁_nn ht₁_pos
      exact hlt_1ε.trans_le hρBar_ge
  let t₂ : ℝ := t₁ + ((qβ t₁).1 - γ / β) / (γ * k)
  let p₂ : ℝ × ℝ × ℝ := (γ / β, k, (qβ t₁).2.2 + ((qβ t₁).1 - γ / β))
  have hp₂_mem : p₂ ∈ sirSimplex := by
    rw [mem_sirSimplex_iff]
    exact ⟨hρ_pos.le, hk_pos.le, by linarith [(hqβ_mem t₁ ht₁_nn).2.2.1, hxt₁_gt],
      by linarith [(hqβ_mem t₁ ht₁_nn).2.2.2, hyt₁]⟩
  obtain ⟨qExit, hqExit0, hqExit_mod, -, hqExit_santi, hqExit_tend⟩ :=
    isFilippovSolFrom_exit_below (βBar := βBar) hβ_pos hγ hp₂_mem hρ_pos le_rfl hk_pos le_rfl
      (t₀ := t₂)
  obtain ⟨qSlide, hqSlide0, hqSlide_sol⟩ := isFilippovSolFrom_sliding_then_classical hβBar hβ hγ
    hk_pos (hqβ_mem t₁ ht₁_nn) hxt₁_gt hxt₁_lt_ρBar.le hyt₁ (t₀ := t₁)
  let qRef : ℝ → ℝ × ℝ × ℝ := fun t ↦ if t ≤ t₁ then qβ t else qSlide t
  have hqRef_sol : IsSIRThresholdSolFrom β βBar γ k 0 qRef := by
    have h1 := isFilippovSolOn_of_classical_lt (βBar := βBar) (k := k) ht₁_nn hqβ_sol
      fun s hs ↦ hlt₁ s ⟨hs.1.le, hs.2⟩
    exact isSIRThresholdSolFrom_iff.mpr (h1.concat_from ht₁_nn
      (isSIRThresholdSolFrom_iff.mp hqSlide_sol) hqSlide0)
  have hqRef0 : qRef 0 = (1 - ε, ε, 0) := by dsimp [qRef]; rw [ite_eq_left ht₁_nn, hqβ0]
  have hchar : ∀ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) →
      IsSIRThresholdSolFrom β βBar γ k 0 q →
      EqOn q qβ (Icc 0 t₁) ∧
      t₁ < t₂ ∧
      (∀ t ∈ Icc t₁ t₂,
        q t = ((qβ t₁).1 - γ * k * (t - t₁), k, (qβ t₁).2.2 + γ * k * (t - t₁))) ∧
      EqOn q qExit (Ici t₂) := by
    intro q hq0 hq_sol
    have hEq1 : EqOn q qβ (Icc 0 t₁) := eqOn_classical_of_init_lt_threshold hβBar hβ.le hγ
      (hq0 ▸ hp0) (by rw [hq0]; linarith) (by rw [hq0]; exact hε) (by rw [hq0]; exact hε_lt_k)
      hq_sol ht₁_nn (hqβ0.trans hq0.symm) hqβ_sol hlt₁
    have hqt₁ : q t₁ = qβ t₁ := hEq1 ⟨ht₁_nn, le_rfl⟩
    have hsl := sliding_unique_of_mem_slidingManifold hβBar hβ hγ hk_pos
      (hqt₁ ▸ hqβ_mem t₁ ht₁_nn) (hqt₁ ▸ hxt₁_gt) (hqt₁ ▸ hxt₁_lt_ρBar.le) (hqt₁ ▸ hyt₁)
      (hq_sol.mono_from ht₁_nn) (by rwa [hqt₁]) (by rwa [hqt₁])
    dsimp only at hsl
    rw [hqt₁] at hsl
    exact ⟨hEq1, hsl.1, hsl.2.1, hsl.2.2.2.2⟩
  refine ⟨⟨qRef, hqRef0, hqRef_sol⟩, fun q hq0 hq_sol ↦ ?_⟩
  obtain ⟨hEq1, ht₁_lt_t₂, haff, hEqExit⟩ := hchar q hq0 hq_sol
  have huniq : ∀ q' : ℝ → ℝ × ℝ × ℝ, q' 0 = (1 - ε, ε, 0) →
      IsSIRThresholdSolFrom β βBar γ k 0 q' → EqOn q' q (Ici 0) := by
    intro q' hq'0 hq'_sol t ht
    obtain ⟨hEq1', -, haff', hEqExit'⟩ := hchar q' hq'0 hq'_sol
    rcases le_or_gt t t₁ with hle1 | hgt1
    · exact (hEq1' ⟨ht, hle1⟩).trans (hEq1 ⟨ht, hle1⟩).symm
    · rcases le_or_gt t t₂ with hle2 | hgt2
      · exact (haff' t ⟨hgt1.le, hle2⟩).trans (haff t ⟨hgt1.le, hle2⟩).symm
      · exact (hEqExit' hgt2.le).trans (hEqExit hgt2.le).symm
  have hqt₁ : q t₁ = qβ t₁ := hEq1 ⟨ht₁_nn, le_rfl⟩
  have hslide_prop := mem_sirSlidingManifold_of_affine hγ hk_pos hxt₁_lt_ρBar.le
    (by linarith [hxt₁_le, hε]) rfl haff
  have hsmono_q : StrictMonoOn (fun t ↦ (q t).2.1) (Icc 0 t₁) := fun a ha b hb hab ↦ by
    dsimp only; rw [hEq1 ha, hEq1 hb]; exact hsmono₁ ha hb hab
  have hsanti_q : StrictAntiOn (fun t ↦ (q t).2.1) (Ici t₂) := fun a ha b hb hab ↦ by
    dsimp only; rw [hEqExit ha, hEqExit hb]; exact hqExit_santi ha hb hab
  have htend_q : Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 0) :=
    hqExit_tend.congr' (eventually_ge_atTop t₂ |>.mono fun t ht ↦ by dsimp only; rw [hEqExit ht])
  have hgreat_q : IsGreatest ((fun t ↦ (q t).2.1) '' Ici 0) k := by
    refine ⟨⟨t₁, ht₁_nn, by dsimp only; rw [hqt₁, hyt₁]⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases le_or_gt t t₁ with hle1 | hgt1
    · exact (hsmono_q.monotoneOn ⟨ht, hle1⟩ ⟨ht₁_nn, le_rfl⟩ hle1).trans_eq (by rw [hqt₁, hyt₁])
    · rcases le_or_gt t t₂ with hle2 | hgt2
      · exact (hslide_prop t ⟨hgt1.le, hle2⟩).1.le
      · exact (hsanti_q.antitoneOn le_rfl hgt2.le hgt2.le).trans_eq
          (hslide_prop t₂ ⟨ht₁_lt_t₂.le, le_rfl⟩).1
  exact ⟨huniq, t₁, t₂, ht₁_pos, ht₁_lt_t₂, by rw [hqt₁], hslide_prop, hsmono_q,
    hsmono_q.monotoneOn, hsanti_q, hsanti_q.antitoneOn, htend_q, hgreat_q⟩

private lemma peak_formula_from_crossing {β βBar γ ε t_c : ℝ} (hβBar : 0 < βBar) (hβ : βBar < β)
    (hγ : 0 < γ) (hε : 0 < ε) (hρBar : γ / βBar < 1 - ε) {qβ : ℝ → ℝ × ℝ × ℝ}
    (hqβ0 : qβ 0 = (1 - ε, ε, 0)) (hqβ : IsSIRModifiedSolFrom (fun _ ↦ β) γ 0 qβ)
    (htc : 0 ≤ t_c) :
    1 - γ / βBar + (γ / βBar) * Real.log (γ / βBar) - sirMotionInvariant (γ / βBar) (qβ t_c) =
      sirPeakInfection ε (γ / βBar) +
        (γ / βBar - γ / β) * Real.log ((1 - ε) / (qβ t_c).1) := by
  have hβ_pos : 0 < β := hβBar.trans hβ
  have h1ε_pos : 0 < 1 - ε := (div_pos hγ hβBar).trans hρBar
  have hp0 : qβ 0 ∈ sirSimplex := by
    rw [hqβ0, mem_sirSimplex_iff]; exact ⟨h1ε_pos.le, hε.le, le_rfl, by ring⟩
  obtain ⟨-, hxtc_pos, hinv⟩ :=
    sirMotionInvariant_eq_const hβ_pos hγ hp0 (by rw [hqβ0]; exact h1ε_pos) hqβ t_c htc
  rw [hqβ0, sirMotionInvariant_apply, sirMotionInvariant_apply] at hinv
  rw [sirMotionInvariant_apply, sirPeakInfection_apply, Real.log_div h1ε_pos.ne' hxtc_pos.ne']
  linarith

private lemma sirThreshold_regime_c_boundary {β βBar γ ε k : ℝ} (hβBar : 0 < βBar) (hβ : βBar < β)
    (hγ : 0 < γ) (hε : 0 < ε) (hρBar : γ / βBar < 1 - ε)
    (hk_eq : k = sirThresholdCritical ε (γ / β) (γ / βBar)) :
    (∃ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) ∧ IsSIRThresholdSolFrom β βBar γ k 0 q) ∧
    ∀ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) → IsSIRThresholdSolFrom β βBar γ k 0 q →
      (∀ q' : ℝ → ℝ × ℝ × ℝ, q' 0 = (1 - ε, ε, 0) → IsSIRThresholdSolFrom β βBar γ k 0 q' →
        EqOn q' q (Ici 0)) ∧
      ∃ tStar > 0,
        (q tStar).1 = γ / βBar ∧ (q tStar).2.1 = k ∧
        StrictMonoOn (fun t ↦ (q t).2.1) (Icc 0 tStar) ∧
        AntitoneOn (fun t ↦ (q t).2.1) (Ici tStar) ∧
        Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 0) ∧
        IsGreatest ((fun t ↦ (q t).2.1) '' Ici 0)
          (sirPeakInfection ε (γ / βBar) +
            (γ / βBar - γ / β) * Real.log ((1 - ε) / (γ / βBar))) ∧
        let t₃ := tStar + (γ / βBar - γ / β) / (γ * k)
        tStar < t₃ ∧
        (∀ t ∈ Icc tStar t₃, (q t).2.1 = k ∧
          ((q t).1, (q t).2.1) ∈ sirSlidingManifold (γ / β) (γ / βBar) k) ∧
        StrictAntiOn (fun t ↦ (q t).2.1) (Ici t₃) := by
  have hβ_pos : 0 < β := hβBar.trans hβ
  have hρ_pos : 0 < γ / β := div_pos hγ hβ_pos
  have hρ_lt_ρBar : γ / β < γ / βBar := div_lt_div_of_pos_left hγ hβBar hβ
  have hρ_lt : γ / β < 1 - ε := hρ_lt_ρBar.trans hρBar
  have hR0 : 1 < (1 - ε) / (γ / β) := (one_lt_div hρ_pos).mpr hρ_lt
  have hcrit := sirThresholdCritical_bounds hρ_pos hρ_lt_ρBar hρBar
  have hε_lt_k : ε < k := hk_eq ▸ hcrit.1
  have hk_lt_M : k < sirPeakInfection ε (γ / β) := hk_eq ▸ hcrit.2
  have hk_pos : 0 < k := hε.trans hε_lt_k
  have hp0 : ((1 - ε, ε, 0) : ℝ × ℝ × ℝ) ∈ sirSimplex := by
    rw [mem_sirSimplex_iff]; exact ⟨by linarith, hε.le, le_rfl, by ring⟩
  obtain ⟨qβ, hqβ0, hqβ_mem, -, hqβ_sol, -⟩ :=
    existsUnique_sirModifiedSol (f := fun _ ↦ β) hγ contDiff_const hp0
  obtain ⟨tStar, htStar_nn, hxtStar_gt, hxtStar_le, hytStar, hsmono, hltStar, horb, -, -, hpos⟩ :=
    existsUnique_sirClassical_crossing hβ_pos hγ hε hR0 hqβ0 hqβ_sol hε_lt_k.le hk_lt_M
  have htStar_pos : 0 < tStar := hpos.mp hε_lt_k
  have h1ε_pos : 0 < 1 - ε := hρ_pos.trans hρ_lt
  have hρBar_pos : 0 < γ / βBar := div_pos hγ hβBar
  have hxtStar_eq : (qβ tStar).1 = γ / βBar := by
    have hsanti := strictAntiOn_orbitCurve (ε := ε) hρ_pos
    have hg1 : 1 - (qβ tStar).1 + (γ / β) * Real.log (qβ tStar).1 - (γ / β) * Real.log (1 - ε) =
        k := by linarith [horb]
    have hg2 : 1 - γ / βBar + (γ / β) * Real.log (γ / βBar) - (γ / β) * Real.log (1 - ε) = k := by
      rw [hk_eq, sirThresholdCritical_of_lt hρBar, Real.log_div hρBar_pos.ne' h1ε_pos.ne']; ring
    exact hsanti.injOn ⟨hxtStar_gt.le, hxtStar_le⟩ ⟨hρ_lt_ρBar.le, hρBar.le⟩ (hg1.trans hg2.symm)
  have hpeak_eq : sirPeakInfection ε (γ / βBar) +
      (γ / βBar - γ / β) * Real.log ((1 - ε) / (γ / βBar)) = k := by
    rw [hk_eq, sirThresholdCritical_of_lt hρBar, sirPeakInfection_apply,
      Real.log_div h1ε_pos.ne' hρBar_pos.ne', Real.log_div hρBar_pos.ne' h1ε_pos.ne']
    ring
  let t₃ : ℝ := tStar + (γ / βBar - γ / β) / (γ * k)
  let p₃ : ℝ × ℝ × ℝ := (γ / β, k, (qβ tStar).2.2 + (γ / βBar - γ / β))
  have hp₃_mem : p₃ ∈ sirSimplex := by
    rw [mem_sirSimplex_iff]
    exact ⟨hρ_pos.le, hk_pos.le, by linarith [(hqβ_mem tStar htStar_nn).2.2.1, hρ_lt_ρBar],
      by linarith [(hqβ_mem tStar htStar_nn).2.2.2, hxtStar_eq, hytStar]⟩
  obtain ⟨qExit, hqExit0, hqExit_mod, -, hqExit_santi, hqExit_tend⟩ :=
    isFilippovSolFrom_exit_below (βBar := βBar) hβ_pos hγ hp₃_mem hρ_pos le_rfl hk_pos le_rfl
      (t₀ := t₃)
  obtain ⟨qSlide, hqSlide0, hqSlide_sol⟩ := isFilippovSolFrom_sliding_then_classical hβBar hβ hγ
    hk_pos (hqβ_mem tStar htStar_nn) (hxtStar_eq ▸ hρ_lt_ρBar) hxtStar_eq.le hytStar (t₀ := tStar)
  let qRef : ℝ → ℝ × ℝ × ℝ := fun t ↦ if t ≤ tStar then qβ t else qSlide t
  have hqRef_sol : IsSIRThresholdSolFrom β βBar γ k 0 qRef := by
    have h1 := isFilippovSolOn_of_classical_lt (βBar := βBar) (k := k) htStar_nn hqβ_sol
      fun s hs ↦ hltStar s ⟨hs.1.le, hs.2⟩
    exact isSIRThresholdSolFrom_iff.mpr (h1.concat_from htStar_nn
      (isSIRThresholdSolFrom_iff.mp hqSlide_sol) hqSlide0)
  have hchar : ∀ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) →
      IsSIRThresholdSolFrom β βBar γ k 0 q →
      EqOn q qβ (Icc 0 tStar) ∧ tStar < t₃ ∧
      (∀ t ∈ Icc tStar t₃,
        q t = (γ / βBar - γ * k * (t - tStar), k, (qβ tStar).2.2 + γ * k * (t - tStar))) ∧
      EqOn q qExit (Ici t₃) := by
    intro q hq0 hq_sol
    have hEq1 := eqOn_classical_of_init_lt_threshold hβBar hβ.le hγ (hq0 ▸ hp0)
      (by rw [hq0]; linarith) (by rw [hq0]; exact hε) (by rw [hq0]; exact hε_lt_k) hq_sol
      htStar_nn (hqβ0.trans hq0.symm) hqβ_sol hltStar
    have hqtS : q tStar = qβ tStar := hEq1 ⟨htStar_nn, le_rfl⟩
    have hsl := sliding_unique_of_mem_slidingManifold hβBar hβ hγ hk_pos
      (hqtS ▸ hqβ_mem tStar htStar_nn) (by rw [hqtS, hxtStar_eq]; exact hρ_lt_ρBar)
      (by rw [hqtS, hxtStar_eq]) (hqtS ▸ hytStar) (hq_sol.mono_from htStar_nn)
      (by rwa [hqtS, hxtStar_eq]) (by rwa [hqtS, hxtStar_eq])
    dsimp only at hsl
    rw [hqtS, hxtStar_eq] at hsl
    exact ⟨hEq1, hsl.1, hsl.2.1, hsl.2.2.2.2⟩
  refine ⟨⟨qRef, by dsimp [qRef]; rw [ite_eq_left htStar_nn, hqβ0], hqRef_sol⟩,
    fun q hq0 hq_sol ↦ ?_⟩
  obtain ⟨hEq1, htS_lt_t₃, haff, hEqExit⟩ := hchar q hq0 hq_sol
  have huniq : ∀ q' : ℝ → ℝ × ℝ × ℝ, q' 0 = (1 - ε, ε, 0) →
      IsSIRThresholdSolFrom β βBar γ k 0 q' → EqOn q' q (Ici 0) := by
    intro q' hq'0 hq'_sol t ht
    obtain ⟨hEq1', -, haff', hEqExit'⟩ := hchar q' hq'0 hq'_sol
    rcases le_or_gt t tStar with hle1 | hgt1
    · exact (hEq1' ⟨ht, hle1⟩).trans (hEq1 ⟨ht, hle1⟩).symm
    · rcases le_or_gt t t₃ with hle2 | hgt2
      · exact (haff' t ⟨hgt1.le, hle2⟩).trans (haff t ⟨hgt1.le, hle2⟩).symm
      · exact (hEqExit' hgt2.le).trans (hEqExit hgt2.le).symm
  have hqtS : q tStar = qβ tStar := hEq1 ⟨htStar_nn, le_rfl⟩
  have hslide_prop := mem_sirSlidingManifold_of_affine hγ hk_pos le_rfl
    (by linarith [hρBar, hε]) rfl haff
  have hsmono_q : StrictMonoOn (fun t ↦ (q t).2.1) (Icc 0 tStar) := fun a ha b hb hab ↦ by
    dsimp only; rw [hEq1 ha, hEq1 hb]; exact hsmono ha hb hab
  have hsanti_q : StrictAntiOn (fun t ↦ (q t).2.1) (Ici t₃) := fun a ha b hb hab ↦ by
    dsimp only; rw [hEqExit ha, hEqExit hb]; exact hqExit_santi ha hb hab
  have hanti_q : AntitoneOn (fun t ↦ (q t).2.1) (Ici tStar) :=
    antitoneOn_Ici_of_Icc_Ici htS_lt_t₃.le
      (fun a ha b hb _ ↦ by rw [(hslide_prop a ha).1, (hslide_prop b hb).1])
      hsanti_q.antitoneOn
  have htend_q : Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 0) :=
    hqExit_tend.congr' (eventually_ge_atTop t₃ |>.mono fun t ht ↦ by dsimp only; rw [hEqExit ht])
  have hgreat_q : IsGreatest ((fun t ↦ (q t).2.1) '' Ici 0) k := by
    refine ⟨⟨tStar, htStar_nn, by dsimp only; rw [hqtS, hytStar]⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases le_or_gt t tStar with hle | hgt
    · exact (hsmono_q.monotoneOn ⟨ht, hle⟩ ⟨htStar_nn, le_rfl⟩ hle).trans_eq (by rw [hqtS, hytStar])
    · exact (hanti_q le_rfl hgt.le hgt.le).trans_eq (by dsimp only; rw [hqtS, hytStar])
  exact ⟨huniq, tStar, htStar_pos, hqtS ▸ hxtStar_eq, hqtS ▸ hytStar, hsmono_q, hanti_q, htend_q,
    hpeak_eq.symm ▸ hgreat_q, htS_lt_t₃, hslide_prop, hsanti_q⟩

private lemma sirThreshold_regime_c_direct {β βBar γ ε k t_c tStar t₂ : ℝ}
    {qβ qβBar : ℝ → ℝ × ℝ × ℝ} (hβBar : 0 < βBar) (hβ : βBar < β) (hγ : 0 < γ)
    (hk_pos : 0 < k) (hqβ0 : qβ 0 = (1 - ε, ε, 0)) (htc_nn : 0 ≤ t_c)
    (hxtc_gt_ρBar : γ / βBar < (qβ t_c).1) (hxtc_le : (qβ t_c).1 ≤ 1 - ε)
    (hytc : (qβ t_c).2.1 = k) (hsmono₁ : StrictMonoOn (fun t ↦ (qβ t).2.1) (Icc 0 t_c))
    (horb : (qβ t_c).1 - (γ / β) * Real.log (qβ t_c).1 + (γ / β) * Real.log (1 - ε) + k - 1 = 0)
    (hqβBar_mem : ∀ t ∈ Ici t_c, qβBar t ∈ sirSimplex) (htStar_gt : t_c < tStar)
    (hsmono₂ : StrictMonoOn (fun t ↦ (qβBar t).2.1) (Icc t_c tStar))
    (hsanti₂ : StrictAntiOn (fun t ↦ (qβBar t).2.1) (Ici tStar)) (ht₂_gt : tStar < t₂)
    (hyt₂ : (qβBar t₂).2.1 = k) (hxt₂_lt_ρBar : (qβBar t₂).1 < γ / βBar)
    (hxt₂_pos : 0 < (qβBar t₂).1) (hxt₂_le : (qβBar t₂).1 ≤ γ / β)
    (hpeak_val : (qβBar tStar).2.1 = sirPeakInfection ε (γ / βBar) +
      (γ / βBar - γ / β) * Real.log ((1 - ε) / (qβ t_c).1))
    (hsol_prefix : ODE.IsFilippovSolOn volume (sirThresholdField β βBar γ k) 0 t₂
      (fun t ↦ if t ≤ t_c then qβ t else qβBar t))
    (heq_prefix : ∀ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) →
      IsSIRThresholdSolFrom β βBar γ k 0 q →
      EqOn q qβ (Icc 0 t_c) ∧ EqOn q qβBar (Icc t_c t₂)) :
    (∃ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) ∧ IsSIRThresholdSolFrom β βBar γ k 0 q) ∧
    ∃ x_c ∈ Icc (γ / βBar) (1 - ε),
      x_c - (γ / β) * Real.log x_c + (γ / β) * Real.log (1 - ε) + k - 1 = 0 ∧
      ∀ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) → IsSIRThresholdSolFrom β βBar γ k 0 q →
        (∀ q' : ℝ → ℝ × ℝ × ℝ, q' 0 = (1 - ε, ε, 0) → IsSIRThresholdSolFrom β βBar γ k 0 q' →
          EqOn q' q (Ici 0)) ∧
        ∃ tStar > 0,
          (∃ t_c ∈ Icc 0 tStar, (q t_c).1 = x_c ∧ (q t_c).2.1 = k) ∧
          StrictMonoOn (fun t ↦ (q t).2.1) (Icc 0 tStar) ∧
          AntitoneOn (fun t ↦ (q t).2.1) (Ici tStar) ∧
          Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 0) ∧
          IsGreatest ((fun t ↦ (q t).2.1) '' Ici 0)
            (sirPeakInfection ε (γ / βBar) +
              (γ / βBar - γ / β) * Real.log ((1 - ε) / x_c)) ∧
          ∃ t₂ > tStar, (q t₂).2.1 = k ∧ (q t₂).1 < γ / βBar ∧
            StrictAntiOn (fun t ↦ (q t).2.1) (Icc tStar t₂) ∧
            (((q t₂).1 ≤ γ / β ∧ StrictAntiOn (fun t ↦ (q t).2.1) (Ici tStar)) ∨
             (γ / β < (q t₂).1 ∧
               let t₃ := t₂ + ((q t₂).1 - γ / β) / (γ * k)
               t₂ < t₃ ∧
               (∀ t ∈ Icc t₂ t₃, (q t).2.1 = k ∧
                 ((q t).1, (q t).2.1) ∈ sirSlidingManifold (γ / β) (γ / βBar) k) ∧
               StrictAntiOn (fun t ↦ (q t).2.1) (Ici t₃))) := by
  have hβ_pos : 0 < β := hβBar.trans hβ
  have htStar_pos : 0 < tStar := htc_nn.trans_lt htStar_gt
  have htc_lt_t₂ : t_c < t₂ := htStar_gt.trans ht₂_gt
  obtain ⟨qExit, hqExit0, hqExit_mod, hqExit_fil, hqExit_santi, hqExit_tend⟩ :=
    isFilippovSolFrom_exit_below (βBar := βBar) hβ_pos hγ (hqβBar_mem t₂ htc_lt_t₂.le) hxt₂_pos
      hxt₂_le (hyt₂ ▸ hk_pos) hyt₂.le (t₀ := t₂)
  let qRef : ℝ → ℝ × ℝ × ℝ :=
    fun t ↦ if t ≤ t₂ then (if t ≤ t_c then qβ t else qβBar t) else qExit t
  have hqRef_sol : IsSIRThresholdSolFrom β βBar γ k 0 qRef := by
    have hmatch : qExit t₂ = (if t₂ ≤ t_c then qβ t₂ else qβBar t₂) := by
      rw [hqExit0, ite_eq_right (not_le_of_gt htc_lt_t₂)]
    exact isSIRThresholdSolFrom_iff.mpr (hsol_prefix.concat_from (htc_nn.trans htc_lt_t₂.le)
      (isSIRThresholdSolFrom_iff.mp hqExit_fil) hmatch)
  have hqRef0 : qRef 0 = (1 - ε, ε, 0) := by
    dsimp [qRef]
    rw [ite_eq_left (htc_nn.trans htc_lt_t₂.le), ite_eq_left htc_nn, hqβ0]
  have htail : ∀ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) →
      IsSIRThresholdSolFrom β βBar γ k 0 q →
      EqOn q qβ (Icc 0 t_c) ∧ EqOn q qβBar (Icc t_c t₂) ∧ EqOn q qExit (Ici t₂) := by
    intro q hq0 hq_sol
    obtain ⟨hEq1, hEq2⟩ := heq_prefix q hq0 hq_sol
    have hqt₂ : q t₂ = qβBar t₂ := hEq2 ⟨htc_lt_t₂.le, le_rfl⟩
    have hEq3 : EqOn q qExit (Ici t₂) := (exit_below_of_fst_le_rho hβBar hβ.le hγ
      (hqt₂ ▸ hqβBar_mem t₂ htc_lt_t₂.le) (hqt₂ ▸ hxt₂_pos) (by rw [hqt₂, hyt₂]; exact hk_pos)
      (hq_sol.mono_from (htc_nn.trans htc_lt_t₂.le)) (hqt₂ ▸ hxt₂_le) (by rw [hqt₂, hyt₂])
      (hqExit0.trans hqt₂.symm) hqExit_mod).2
    exact ⟨hEq1, hEq2, hEq3⟩
  refine ⟨⟨qRef, hqRef0, hqRef_sol⟩, (qβ t_c).1, ⟨hxtc_gt_ρBar.le, hxtc_le⟩, horb,
    fun q hq0 hq_sol ↦ ?_⟩
  obtain ⟨hEq1, hEq2, hEq3⟩ := htail q hq0 hq_sol
  have hqt₂ : q t₂ = qβBar t₂ := hEq2 ⟨htc_lt_t₂.le, le_rfl⟩
  have huniq : ∀ q' : ℝ → ℝ × ℝ × ℝ, q' 0 = (1 - ε, ε, 0) →
      IsSIRThresholdSolFrom β βBar γ k 0 q' → EqOn q' q (Ici 0) := by
    intro q' hq'0 hq'_sol t ht
    obtain ⟨hEq1', hEq2', hEq3'⟩ := htail q' hq'0 hq'_sol
    rcases le_or_gt t t_c with hle1 | hgt1
    · exact (hEq1' ⟨ht, hle1⟩).trans (hEq1 ⟨ht, hle1⟩).symm
    · rcases le_or_gt t t₂ with hle2 | hgt2
      · exact (hEq2' ⟨hgt1.le, hle2⟩).trans (hEq2 ⟨hgt1.le, hle2⟩).symm
      · exact (hEq3' hgt2.le).trans (hEq3 hgt2.le).symm
  have hsmono_q : StrictMonoOn (fun t ↦ (q t).2.1) (Icc 0 tStar) :=
    strictMonoOn_Icc_union
      (fun a ha b hb hab ↦ by rw [hEq1 ha, hEq1 hb]; exact hsmono₁ ha hb hab)
      (fun a ha b hb hab ↦ by
        rw [hEq2 ⟨ha.1, ha.2.trans ht₂_gt.le⟩, hEq2 ⟨hb.1, hb.2.trans ht₂_gt.le⟩]
        exact hsmono₂ ha hb hab)
  have hsanti_mid : StrictAntiOn (fun t ↦ (q t).2.1) (Icc tStar t₂) := fun a ha b hb hab ↦ by
    dsimp only
    rw [hEq2 ⟨htStar_gt.le.trans ha.1, ha.2⟩, hEq2 ⟨htStar_gt.le.trans hb.1, hb.2⟩]
    exact hsanti₂ ha.1 hb.1 hab
  have hsanti_all : StrictAntiOn (fun t ↦ (q t).2.1) (Ici tStar) :=
    strictAntiOn_Ici_of_Icc_Ici ht₂_gt.le hsanti_mid fun a ha b hb hab ↦ by
      rw [hEq3 ha, hEq3 hb]; exact hqExit_santi ha hb hab
  have htend_q : Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 0) :=
    hqExit_tend.congr' (eventually_ge_atTop t₂ |>.mono fun t ht ↦ by dsimp only; rw [hEq3 ht])
  have hqtStar : q tStar = qβBar tStar := hEq2 ⟨htStar_gt.le, ht₂_gt.le⟩
  have hgreat_q : IsGreatest ((fun t ↦ (q t).2.1) '' Ici 0)
      (sirPeakInfection ε (γ / βBar) + (γ / βBar - γ / β) * Real.log ((1 - ε) / (qβ t_c).1)) := by
    refine ⟨⟨tStar, htStar_pos.le, by dsimp only; rw [hqtStar, hpeak_val]⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases le_or_gt t tStar with hle | hgt
    · exact (hsmono_q.monotoneOn ⟨ht, hle⟩ ⟨htStar_pos.le, le_rfl⟩ hle).trans_eq
        (by rw [hqtStar, hpeak_val])
    · exact (hsanti_all.antitoneOn le_rfl hgt.le hgt.le).trans_eq (by rw [hqtStar, hpeak_val])
  exact ⟨huniq, tStar, htStar_pos, ⟨t_c, ⟨htc_nn, htStar_gt.le⟩,
      by rw [hEq1 ⟨htc_nn, le_rfl⟩], by rw [hEq1 ⟨htc_nn, le_rfl⟩, hytc]⟩,
    hsmono_q, hsanti_all.antitoneOn, htend_q, hgreat_q, t₂, ht₂_gt,
    by rw [hqt₂, hyt₂], hqt₂ ▸ hxt₂_lt_ρBar, hsanti_mid, Or.inl ⟨hqt₂ ▸ hxt₂_le, hsanti_all⟩⟩

private lemma sirThreshold_regime_c_slide {β βBar γ ε k t_c tStar t₂ : ℝ}
    {qβ qβBar : ℝ → ℝ × ℝ × ℝ} (hβBar : 0 < βBar) (hβ : βBar < β) (hγ : 0 < γ)
    (hε : 0 < ε) (hρBar : γ / βBar < 1 - ε) (hk_pos : 0 < k)
    (hqβ0 : qβ 0 = (1 - ε, ε, 0)) (htc_nn : 0 ≤ t_c)
    (hxtc_gt_ρBar : γ / βBar < (qβ t_c).1) (hxtc_le : (qβ t_c).1 ≤ 1 - ε)
    (hytc : (qβ t_c).2.1 = k) (hsmono₁ : StrictMonoOn (fun t ↦ (qβ t).2.1) (Icc 0 t_c))
    (horb : (qβ t_c).1 - (γ / β) * Real.log (qβ t_c).1 + (γ / β) * Real.log (1 - ε) + k - 1 = 0)
    (hqβBar_mem : ∀ t ∈ Ici t_c, qβBar t ∈ sirSimplex) (htStar_gt : t_c < tStar)
    (hsmono₂ : StrictMonoOn (fun t ↦ (qβBar t).2.1) (Icc t_c tStar))
    (hsanti₂ : StrictAntiOn (fun t ↦ (qβBar t).2.1) (Ici tStar)) (ht₂_gt : tStar < t₂)
    (hyt₂ : (qβBar t₂).2.1 = k) (hxt₂_lt_ρBar : (qβBar t₂).1 < γ / βBar)
    (hxt₂_gt : γ / β < (qβBar t₂).1)
    (hpeak_val : (qβBar tStar).2.1 = sirPeakInfection ε (γ / βBar) +
      (γ / βBar - γ / β) * Real.log ((1 - ε) / (qβ t_c).1))
    (hsol_prefix : ODE.IsFilippovSolOn volume (sirThresholdField β βBar γ k) 0 t₂
      (fun t ↦ if t ≤ t_c then qβ t else qβBar t))
    (heq_prefix : ∀ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) →
      IsSIRThresholdSolFrom β βBar γ k 0 q →
      EqOn q qβ (Icc 0 t_c) ∧ EqOn q qβBar (Icc t_c t₂)) :
    (∃ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) ∧ IsSIRThresholdSolFrom β βBar γ k 0 q) ∧
    ∃ x_c ∈ Icc (γ / βBar) (1 - ε),
      x_c - (γ / β) * Real.log x_c + (γ / β) * Real.log (1 - ε) + k - 1 = 0 ∧
      ∀ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) → IsSIRThresholdSolFrom β βBar γ k 0 q →
        (∀ q' : ℝ → ℝ × ℝ × ℝ, q' 0 = (1 - ε, ε, 0) → IsSIRThresholdSolFrom β βBar γ k 0 q' →
          EqOn q' q (Ici 0)) ∧
        ∃ tStar > 0,
          (∃ t_c ∈ Icc 0 tStar, (q t_c).1 = x_c ∧ (q t_c).2.1 = k) ∧
          StrictMonoOn (fun t ↦ (q t).2.1) (Icc 0 tStar) ∧
          AntitoneOn (fun t ↦ (q t).2.1) (Ici tStar) ∧
          Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 0) ∧
          IsGreatest ((fun t ↦ (q t).2.1) '' Ici 0)
            (sirPeakInfection ε (γ / βBar) +
              (γ / βBar - γ / β) * Real.log ((1 - ε) / x_c)) ∧
          ∃ t₂ > tStar, (q t₂).2.1 = k ∧ (q t₂).1 < γ / βBar ∧
            StrictAntiOn (fun t ↦ (q t).2.1) (Icc tStar t₂) ∧
            (((q t₂).1 ≤ γ / β ∧ StrictAntiOn (fun t ↦ (q t).2.1) (Ici tStar)) ∨
             (γ / β < (q t₂).1 ∧
               let t₃ := t₂ + ((q t₂).1 - γ / β) / (γ * k)
               t₂ < t₃ ∧
               (∀ t ∈ Icc t₂ t₃, (q t).2.1 = k ∧
                 ((q t).1, (q t).2.1) ∈ sirSlidingManifold (γ / β) (γ / βBar) k) ∧
               StrictAntiOn (fun t ↦ (q t).2.1) (Ici t₃))) := by
  have hβ_pos : 0 < β := hβBar.trans hβ
  have hρ_pos : 0 < γ / β := div_pos hγ hβ_pos
  have htStar_pos : 0 < tStar := htc_nn.trans_lt htStar_gt
  have htc_lt_t₂ : t_c < t₂ := htStar_gt.trans ht₂_gt
  let t₃ : ℝ := t₂ + ((qβBar t₂).1 - γ / β) / (γ * k)
  let p₃ : ℝ × ℝ × ℝ := (γ / β, k, (qβBar t₂).2.2 + ((qβBar t₂).1 - γ / β))
  have hp₃_mem : p₃ ∈ sirSimplex := by
    rw [mem_sirSimplex_iff]
    exact ⟨hρ_pos.le, hk_pos.le, by linarith [(hqβBar_mem t₂ htc_lt_t₂.le).2.2.1, hxt₂_gt],
      by linarith [(hqβBar_mem t₂ htc_lt_t₂.le).2.2.2, hyt₂]⟩
  obtain ⟨qExit, hqExit0, hqExit_mod, -, hqExit_santi, hqExit_tend⟩ :=
    isFilippovSolFrom_exit_below (βBar := βBar) hβ_pos hγ hp₃_mem hρ_pos le_rfl hk_pos le_rfl
      (t₀ := t₃)
  obtain ⟨qSlide, hqSlide0, hqSlide_sol⟩ := isFilippovSolFrom_sliding_then_classical hβBar hβ hγ
    hk_pos (hqβBar_mem t₂ htc_lt_t₂.le) hxt₂_gt hxt₂_lt_ρBar.le hyt₂ (t₀ := t₂)
  let qRef : ℝ → ℝ × ℝ × ℝ :=
    fun t ↦ if t ≤ t₂ then (if t ≤ t_c then qβ t else qβBar t) else qSlide t
  have hqRef_sol : IsSIRThresholdSolFrom β βBar γ k 0 qRef := by
    have hmatch : qSlide t₂ = (if t₂ ≤ t_c then qβ t₂ else qβBar t₂) := by
      rw [hqSlide0, ite_eq_right (not_le_of_gt htc_lt_t₂)]
    exact isSIRThresholdSolFrom_iff.mpr (hsol_prefix.concat_from (htc_nn.trans htc_lt_t₂.le)
      (isSIRThresholdSolFrom_iff.mp hqSlide_sol) hmatch)
  have hqRef0 : qRef 0 = (1 - ε, ε, 0) := by
    dsimp [qRef]
    rw [ite_eq_left (htc_nn.trans htc_lt_t₂.le), ite_eq_left htc_nn, hqβ0]
  have hchar_tail : ∀ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) →
      IsSIRThresholdSolFrom β βBar γ k 0 q →
      EqOn q qβ (Icc 0 t_c) ∧ EqOn q qβBar (Icc t_c t₂) ∧ t₂ < t₃ ∧
      (∀ t ∈ Icc t₂ t₃,
        q t = ((qβBar t₂).1 - γ * k * (t - t₂), k, (qβBar t₂).2.2 + γ * k * (t - t₂))) ∧
      EqOn q qExit (Ici t₃) := by
    intro q hq0 hq_sol
    obtain ⟨hEq1, hEq2⟩ := heq_prefix q hq0 hq_sol
    have hqt₂ : q t₂ = qβBar t₂ := hEq2 ⟨htc_lt_t₂.le, le_rfl⟩
    have hsl := sliding_unique_of_mem_slidingManifold hβBar hβ hγ hk_pos
      (hqt₂ ▸ hqβBar_mem t₂ htc_lt_t₂.le) (hqt₂ ▸ hxt₂_gt) (hqt₂ ▸ hxt₂_lt_ρBar.le)
      (hqt₂ ▸ hyt₂) (hq_sol.mono_from (htc_nn.trans htc_lt_t₂.le))
      (by rwa [hqt₂]) (by rwa [hqt₂])
    dsimp only at hsl
    rw [hqt₂] at hsl
    exact ⟨hEq1, hEq2, hsl.1, hsl.2.1, hsl.2.2.2.2⟩
  refine ⟨⟨qRef, hqRef0, hqRef_sol⟩, (qβ t_c).1, ⟨hxtc_gt_ρBar.le, hxtc_le⟩, horb,
    fun q hq0 hq_sol ↦ ?_⟩
  obtain ⟨hEq1, hEq2, ht₂_lt_t₃, haff, hEqExit⟩ := hchar_tail q hq0 hq_sol
  have huniq : ∀ q' : ℝ → ℝ × ℝ × ℝ, q' 0 = (1 - ε, ε, 0) →
      IsSIRThresholdSolFrom β βBar γ k 0 q' → EqOn q' q (Ici 0) := by
    intro q' hq'0 hq'_sol t ht
    obtain ⟨hEq1', hEq2', -, haff', hEqExit'⟩ := hchar_tail q' hq'0 hq'_sol
    rcases le_or_gt t t_c with hle1 | hgt1
    · exact (hEq1' ⟨ht, hle1⟩).trans (hEq1 ⟨ht, hle1⟩).symm
    · rcases le_or_gt t t₂ with hle2 | hgt2
      · exact (hEq2' ⟨hgt1.le, hle2⟩).trans (hEq2 ⟨hgt1.le, hle2⟩).symm
      · rcases le_or_gt t t₃ with hle3 | hgt3
        · exact (haff' t ⟨hgt2.le, hle3⟩).trans (haff t ⟨hgt2.le, hle3⟩).symm
        · exact (hEqExit' hgt3.le).trans (hEqExit hgt3.le).symm
  have hqt₂ : q t₂ = qβBar t₂ := hEq2 ⟨htc_lt_t₂.le, le_rfl⟩
  have hslide_prop := mem_sirSlidingManifold_of_affine hγ hk_pos hxt₂_lt_ρBar.le
    (by linarith [hxt₂_lt_ρBar, hρBar, hε]) rfl haff
  have hsmono_q : StrictMonoOn (fun t ↦ (q t).2.1) (Icc 0 tStar) :=
    strictMonoOn_Icc_union
      (fun a ha b hb hab ↦ by rw [hEq1 ha, hEq1 hb]; exact hsmono₁ ha hb hab)
      (fun a ha b hb hab ↦ by
        rw [hEq2 ⟨ha.1, ha.2.trans ht₂_gt.le⟩, hEq2 ⟨hb.1, hb.2.trans ht₂_gt.le⟩]
        exact hsmono₂ ha hb hab)
  have hsanti_mid : StrictAntiOn (fun t ↦ (q t).2.1) (Icc tStar t₂) := fun a ha b hb hab ↦ by
    dsimp only
    rw [hEq2 ⟨htStar_gt.le.trans ha.1, ha.2⟩, hEq2 ⟨htStar_gt.le.trans hb.1, hb.2⟩]
    exact hsanti₂ ha.1 hb.1 hab
  have hsanti_tail : StrictAntiOn (fun t ↦ (q t).2.1) (Ici t₃) := fun a ha b hb hab ↦ by
    dsimp only; rw [hEqExit ha, hEqExit hb]; exact hqExit_santi ha hb hab
  have hanti_from_t₂ : AntitoneOn (fun t ↦ (q t).2.1) (Ici t₂) :=
    antitoneOn_Ici_of_Icc_Ici ht₂_lt_t₃.le
      (fun a ha b hb _ ↦ by rw [(hslide_prop a ha).1, (hslide_prop b hb).1])
      hsanti_tail.antitoneOn
  have hanti_all : AntitoneOn (fun t ↦ (q t).2.1) (Ici tStar) :=
    antitoneOn_Ici_of_Icc_Ici ht₂_gt.le hsanti_mid.antitoneOn hanti_from_t₂
  have htend_q : Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 0) :=
    hqExit_tend.congr' (eventually_ge_atTop t₃ |>.mono fun t ht ↦ by dsimp only; rw [hEqExit ht])
  have hqtStar : q tStar = qβBar tStar := hEq2 ⟨htStar_gt.le, ht₂_gt.le⟩
  have hgreat_q : IsGreatest ((fun t ↦ (q t).2.1) '' Ici 0)
      (sirPeakInfection ε (γ / βBar) + (γ / βBar - γ / β) * Real.log ((1 - ε) / (qβ t_c).1)) := by
    refine ⟨⟨tStar, htStar_pos.le, by dsimp only; rw [hqtStar, hpeak_val]⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases le_or_gt t tStar with hle | hgt
    · exact (hsmono_q.monotoneOn ⟨ht, hle⟩ ⟨htStar_pos.le, le_rfl⟩ hle).trans_eq
        (by rw [hqtStar, hpeak_val])
    · exact (hanti_all le_rfl hgt.le hgt.le).trans_eq (by dsimp only; rw [hqtStar, hpeak_val])
  refine ⟨huniq, tStar, htStar_pos, ⟨t_c, ⟨htc_nn, htStar_gt.le⟩,
      by rw [hEq1 ⟨htc_nn, le_rfl⟩], by rw [hEq1 ⟨htc_nn, le_rfl⟩, hytc]⟩,
    hsmono_q, hanti_all, htend_q, hgreat_q, t₂, ht₂_gt, by rw [hqt₂, hyt₂],
    hqt₂ ▸ hxt₂_lt_ρBar, hsanti_mid, Or.inr ⟨hqt₂ ▸ hxt₂_gt, ?_⟩⟩
  dsimp only
  rw [hqt₂]
  exact ⟨ht₂_lt_t₃, hslide_prop, hsanti_tail⟩

private lemma sirThreshold_regime_c_strict {β βBar γ ε k : ℝ} (hβBar : 0 < βBar) (hβ : βBar < β)
    (hγ : 0 < γ) (hε : 0 < ε) (hρBar : γ / βBar < 1 - ε) (hk_lo : ε ≤ k)
    (hk_lt : k < sirThresholdCritical ε (γ / β) (γ / βBar)) :
    (∃ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) ∧ IsSIRThresholdSolFrom β βBar γ k 0 q) ∧
    ∃ x_c ∈ Icc (γ / βBar) (1 - ε),
      x_c - (γ / β) * Real.log x_c + (γ / β) * Real.log (1 - ε) + k - 1 = 0 ∧
      ∀ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) → IsSIRThresholdSolFrom β βBar γ k 0 q →
        (∀ q' : ℝ → ℝ × ℝ × ℝ, q' 0 = (1 - ε, ε, 0) → IsSIRThresholdSolFrom β βBar γ k 0 q' →
          EqOn q' q (Ici 0)) ∧
        ∃ tStar > 0,
          (∃ t_c ∈ Icc 0 tStar, (q t_c).1 = x_c ∧ (q t_c).2.1 = k) ∧
          StrictMonoOn (fun t ↦ (q t).2.1) (Icc 0 tStar) ∧
          AntitoneOn (fun t ↦ (q t).2.1) (Ici tStar) ∧
          Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 0) ∧
          IsGreatest ((fun t ↦ (q t).2.1) '' Ici 0)
            (sirPeakInfection ε (γ / βBar) +
              (γ / βBar - γ / β) * Real.log ((1 - ε) / x_c)) ∧
          ∃ t₂ > tStar, (q t₂).2.1 = k ∧ (q t₂).1 < γ / βBar ∧
            StrictAntiOn (fun t ↦ (q t).2.1) (Icc tStar t₂) ∧
            (((q t₂).1 ≤ γ / β ∧ StrictAntiOn (fun t ↦ (q t).2.1) (Ici tStar)) ∨
             (γ / β < (q t₂).1 ∧
               let t₃ := t₂ + ((q t₂).1 - γ / β) / (γ * k)
               t₂ < t₃ ∧
               (∀ t ∈ Icc t₂ t₃, (q t).2.1 = k ∧
                 ((q t).1, (q t).2.1) ∈ sirSlidingManifold (γ / β) (γ / βBar) k) ∧
               StrictAntiOn (fun t ↦ (q t).2.1) (Ici t₃))) := by
  have hβ_pos : 0 < β := hβBar.trans hβ
  have hρ_pos : 0 < γ / β := div_pos hγ hβ_pos
  have hρ_lt_ρBar : γ / β < γ / βBar := div_lt_div_of_pos_left hγ hβBar hβ
  have hρ_lt : γ / β < 1 - ε := hρ_lt_ρBar.trans hρBar
  have hR0 : 1 < (1 - ε) / (γ / β) := (one_lt_div hρ_pos).mpr hρ_lt
  have hcrit := sirThresholdCritical_bounds hρ_pos hρ_lt_ρBar hρBar
  have hk_pos : 0 < k := hε.trans_le hk_lo
  have hp0 : ((1 - ε, ε, 0) : ℝ × ℝ × ℝ) ∈ sirSimplex := by
    rw [mem_sirSimplex_iff]; exact ⟨by linarith, hε.le, le_rfl, by ring⟩
  obtain ⟨qβ, hqβ0, hqβ_mem, -, hqβ_sol, -⟩ :=
    existsUnique_sirModifiedSol (f := fun _ ↦ β) hγ contDiff_const hp0
  obtain ⟨t_c, htc_nn, hxtc_gt, hxtc_le, hytc, hsmono₁, hlt₁, horb, -, hkeq_iff, -⟩ :=
    existsUnique_sirClassical_crossing hβ_pos hγ hε hR0 hqβ0 hqβ_sol hk_lo (hk_lt.trans hcrit.2)
  have h1ε_pos : 0 < 1 - ε := hρ_pos.trans hρ_lt
  have hρBar_pos : 0 < γ / βBar := div_pos hγ hβBar
  have hxtc_gt_ρBar : γ / βBar < (qβ t_c).1 := by
    have hsanti := strictAntiOn_orbitCurve (ε := ε) hρ_pos
    have hg_mid : 1 - γ / βBar + (γ / β) * Real.log (γ / βBar) - (γ / β) * Real.log (1 - ε) =
        sirThresholdCritical ε (γ / β) (γ / βBar) := by
      rw [sirThresholdCritical_of_lt hρBar, Real.log_div hρBar_pos.ne' h1ε_pos.ne']; ring
    by_contra hle
    have hge := hsanti.antitoneOn ⟨hxtc_gt.le, hxtc_le⟩ ⟨hρ_lt_ρBar.le, hρBar.le⟩ (not_lt.mp hle)
    linarith [horb, hg_mid]
  obtain ⟨qβBar, hqβBar0, hqβBar_mem, -, hqβBar_sol, -⟩ :=
    existsUnique_sirModifiedSolFrom (f := fun _ ↦ βBar) hγ contDiff_const t_c (hqβ_mem t_c htc_nn)
  obtain ⟨tStar, htStar_gt, hxtStar, hytStar, hsmono₂, hsanti₂, hxβBar_santi, -, htend₂⟩ :=
    sirClassical_peak_of_init hβBar hγ (hqβBar0 ▸ hqβ_mem t_c htc_nn)
      (by rw [hqβBar0, hytc]; exact hk_pos) (by rw [hqβBar0]; exact hxtc_gt_ρBar) hqβBar_sol
  have hytStar_gt_k : k < (qβBar tStar).2.1 :=
    (by rw [hqβBar0, hytc] : (qβBar t_c).2.1 = k) ▸ hsmono₂ ⟨le_rfl, htStar_gt.le⟩
      ⟨htStar_gt.le, le_rfl⟩ htStar_gt
  obtain ⟨T_lo, hT_lo⟩ := (htend₂.eventually (Iio_mem_nhds hk_pos)).exists_forall_of_atTop
  let T : ℝ := max tStar T_lo + 1
  have htStar_le_T : tStar ≤ T := by dsimp [T]; linarith [le_max_left tStar T_lo]
  have hyT_lt : (qβBar T).2.1 < k := hT_lo T (by dsimp [T]; linarith [le_max_right tStar T_lo])
  have hyβBar_cont : ContinuousOn (fun t ↦ (qβBar t).2.1) (Icc tStar T) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn
      (hqβBar_sol.continuousOn.mono fun _ hs ↦ htStar_gt.le.trans hs.1)
  obtain ⟨t₂, ht₂_mem, hyt₂⟩ :=
    intermediate_value_Icc' htStar_le_T hyβBar_cont ⟨hyT_lt.le, hytStar_gt_k.le⟩
  dsimp only at hyt₂
  have ht₂_gt : tStar < t₂ :=
    lt_of_le_of_ne ht₂_mem.1 fun hEq ↦ by linarith [hEq ▸ hyt₂, hytStar_gt_k]
  have htc_lt_t₂ : t_c < t₂ := htStar_gt.trans ht₂_gt
  have hgt_Ioo : ∀ t ∈ Ioo t_c t₂, k < (qβBar t).2.1 := fun t ht ↦ by
    rcases le_or_gt t tStar with hle | hgt
    · exact (by rw [hqβBar0, hytc] : (qβBar t_c).2.1 = k) ▸
        hsmono₂ ⟨le_rfl, htStar_gt.le⟩ ⟨ht.1.le, hle⟩ ht.1
    · exact hyt₂ ▸ hsanti₂ hgt.le ht₂_gt.le ht.2
  have hxt₂_lt_ρBar : (qβBar t₂).1 < γ / βBar :=
    hxtStar ▸ hxβBar_santi htStar_gt.le htc_lt_t₂.le ht₂_gt
  have hxt₂_pos : 0 < (qβBar t₂).1 :=
    fst_pos_of_init_pos continuous_const (by rw [hqβBar0]; exact hρBar_pos.trans hxtc_gt_ρBar)
      hqβBar_sol t₂ htc_lt_t₂.le
  have hpeak_val : (qβBar tStar).2.1 = sirPeakInfection ε (γ / βBar) +
      (γ / βBar - γ / β) * Real.log ((1 - ε) / (qβ t_c).1) := by
    rw [hytStar, hqβBar0]
    exact peak_formula_from_crossing hβBar hβ hγ hε hρBar hqβ0 hqβ_sol htc_nn
  have hsol_prefix : ODE.IsFilippovSolOn volume (sirThresholdField β βBar γ k) 0 t₂
      (fun t ↦ if t ≤ t_c then qβ t else qβBar t) := by
    have h1 := isFilippovSolOn_of_classical_lt (βBar := βBar) (k := k) htc_nn hqβ_sol
      fun s hs ↦ hlt₁ s ⟨hs.1.le, hs.2⟩
    have h2 := isFilippovSolOn_of_classical_gt (β := β) (k := k) htc_lt_t₂.le hqβBar_sol hgt_Ioo
    exact h1.concat htc_nn htc_lt_t₂.le h2 hqβBar0
  have heq_prefix : ∀ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) →
      IsSIRThresholdSolFrom β βBar γ k 0 q →
      EqOn q qβ (Icc 0 t_c) ∧ EqOn q qβBar (Icc t_c t₂) := by
    intro q hq0 hq_sol
    have hEq1 : EqOn q qβ (Icc 0 t_c) := by
      rcases hk_lo.eq_or_lt with rfl | hε_lt
      · have h0 : t_c = 0 := hkeq_iff.mp rfl
        intro t ht
        have ht0 : t = 0 := by linarith [ht.1, ht.2, h0]
        rw [ht0, hq0, hqβ0]
      · exact eqOn_classical_of_init_lt_threshold hβBar hβ.le hγ (hq0 ▸ hp0)
          (by rw [hq0]; linarith) (by rw [hq0]; exact hε) (by rw [hq0]; exact hε_lt) hq_sol
          htc_nn (hqβ0.trans hq0.symm) hqβ_sol hlt₁
    have hqtc : q t_c = qβ t_c := hEq1 ⟨htc_nn, le_rfl⟩
    have hEq2 : EqOn q qβBar (Icc t_c t₂) := enter_above_of_rhoBar_lt_fst hβBar hβ.le hγ
      (hqtc ▸ hqβ_mem t_c htc_nn) (by rw [hqtc, hytc]; exact hk_pos) (hq_sol.mono_from htc_nn)
      (hqtc ▸ hxtc_gt_ρBar) (by rw [hqtc, hytc]) htc_lt_t₂ (hqβBar0.trans hqtc.symm) hqβBar_sol
      hgt_Ioo
    exact ⟨hEq1, hEq2⟩
  rcases le_or_gt (qβBar t₂).1 (γ / β) with hxt₂_le | hxt₂_gt
  · exact sirThreshold_regime_c_direct hβBar hβ hγ hk_pos hqβ0 htc_nn hxtc_gt_ρBar hxtc_le hytc
      hsmono₁ horb hqβBar_mem htStar_gt hsmono₂ hsanti₂ ht₂_gt hyt₂ hxt₂_lt_ρBar hxt₂_pos hxt₂_le
      hpeak_val hsol_prefix heq_prefix
  · exact sirThreshold_regime_c_slide hβBar hβ hγ hε hρBar hk_pos hqβ0 htc_nn hxtc_gt_ρBar hxtc_le
      hytc hsmono₁ horb hqβBar_mem htStar_gt hsmono₂ hsanti₂ ht₂_gt hyt₂ hxt₂_lt_ρBar hxt₂_gt
      hpeak_val hsol_prefix heq_prefix

/-- **Repaired Threshold SIR Regime (c) (`γ / βBar < 1 - ε` and `ε ≤ k ≤ sirThresholdCritical ε
(γ / β) (γ / βBar)`)**: there exists a unique global Filippov solution starting at `(1 - ε, ε, 0)`
and a unique crossing abscissa `x_c ∈ Icc (γ / βBar) (1 - ε)` solving the corrected orbit equation
`x_c - (γ / β) * log x_c + (γ / β) * log (1 - ε) + k - 1 = 0`. The solution attains global maximum
`sirPeakInfection ε (γ / βBar) + (γ / βBar - γ / β) * log ((1 - ε) / x_c)` at `tStar > 0` with
nonnegative delay penalty (strictly positive when `ε < k`, zero when `k = ε`), decreases on
`[tStar, ∞)` to `0`, and exhibits the decreasing-phase dichotomy between direct crossing into
`{y < k}` and secondary sliding on `sirSlidingManifold`. -/
theorem sirThreshold_regime_c {β βBar γ ε k : ℝ} (hβBar : 0 < βBar) (hβ : βBar < β)
    (hγ : 0 < γ) (hε : 0 < ε) (hρBar : γ / βBar < 1 - ε) (hk_lo : ε ≤ k)
    (hk_hi : k ≤ sirThresholdCritical ε (γ / β) (γ / βBar)) :
    (∃ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) ∧ IsSIRThresholdSolFrom β βBar γ k 0 q) ∧
    ∃ x_c ∈ Icc (γ / βBar) (1 - ε),
      x_c - (γ / β) * Real.log x_c + (γ / β) * Real.log (1 - ε) + k - 1 = 0 ∧
      (∀ x' ∈ Icc (γ / βBar) (1 - ε),
        x' - (γ / β) * Real.log x' + (γ / β) * Real.log (1 - ε) + k - 1 = 0 → x' = x_c) ∧
      0 ≤ (γ / βBar - γ / β) * Real.log ((1 - ε) / x_c) ∧
      (ε < k → 0 < (γ / βBar - γ / β) * Real.log ((1 - ε) / x_c)) ∧
      (k = ε → (γ / βBar - γ / β) * Real.log ((1 - ε) / x_c) = 0) ∧
      ∀ q : ℝ → ℝ × ℝ × ℝ, q 0 = (1 - ε, ε, 0) → IsSIRThresholdSolFrom β βBar γ k 0 q →
        (∀ q' : ℝ → ℝ × ℝ × ℝ, q' 0 = (1 - ε, ε, 0) → IsSIRThresholdSolFrom β βBar γ k 0 q' →
          EqOn q' q (Ici 0)) ∧
        ∃ tStar > 0,
          (∃ t_c ∈ Icc 0 tStar, (q t_c).1 = x_c ∧ (q t_c).2.1 = k) ∧
          StrictMonoOn (fun t ↦ (q t).2.1) (Icc 0 tStar) ∧
          MonotoneOn (fun t ↦ (q t).2.1) (Icc 0 tStar) ∧
          AntitoneOn (fun t ↦ (q t).2.1) (Ici tStar) ∧
          Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 0) ∧
          IsGreatest ((fun t ↦ (q t).2.1) '' Ici 0)
            (sirPeakInfection ε (γ / βBar) +
              (γ / βBar - γ / β) * Real.log ((1 - ε) / x_c)) ∧
          ((k < sirThresholdCritical ε (γ / β) (γ / βBar) →
            ∃ t₂ > tStar, (q t₂).2.1 = k ∧ (q t₂).1 < γ / βBar ∧
              StrictAntiOn (fun t ↦ (q t).2.1) (Icc tStar t₂) ∧
              (((q t₂).1 ≤ γ / β ∧ StrictAntiOn (fun t ↦ (q t).2.1) (Ici tStar)) ∨
               (γ / β < (q t₂).1 ∧
                 let t₃ := t₂ + ((q t₂).1 - γ / β) / (γ * k)
                 t₂ < t₃ ∧
                 (∀ t ∈ Icc t₂ t₃, (q t).2.1 = k ∧
                   ((q t).1, (q t).2.1) ∈ sirSlidingManifold (γ / β) (γ / βBar) k) ∧
                 StrictAntiOn (fun t ↦ (q t).2.1) (Ici t₃)))) ∧
           (k = sirThresholdCritical ε (γ / β) (γ / βBar) →
             x_c = γ / βBar ∧ (q tStar).1 = γ / βBar ∧ (q tStar).2.1 = k ∧
             let t₃ := tStar + (γ / βBar - γ / β) / (γ * k)
             tStar < t₃ ∧
             (∀ t ∈ Icc tStar t₃, (q t).2.1 = k ∧
               ((q t).1, (q t).2.1) ∈ sirSlidingManifold (γ / β) (γ / βBar) k) ∧
             StrictAntiOn (fun t ↦ (q t).2.1) (Ici t₃))) := by
  have hβ_pos : 0 < β := hβBar.trans hβ
  have hρ_pos : 0 < γ / β := div_pos hγ hβ_pos
  have hρ_lt_ρBar : γ / β < γ / βBar := div_lt_div_of_pos_left hγ hβBar hβ
  have hρBar_pos : 0 < γ / βBar := div_pos hγ hβBar
  have h1ε_pos : 0 < 1 - ε := hρBar_pos.trans hρBar
  obtain ⟨x_u, ⟨hxu_mem, hxu_eq⟩, hxu_uniq⟩ :=
    existsUnique_sirThreshold_crossing hρ_pos hρ_lt_ρBar hρBar hk_lo hk_hi
  have hpenalty : ∀ x_c ∈ Icc (γ / βBar) (1 - ε),
      x_c - (γ / β) * Real.log x_c + (γ / β) * Real.log (1 - ε) + k - 1 = 0 →
      0 ≤ (γ / βBar - γ / β) * Real.log ((1 - ε) / x_c) ∧
      (ε < k → 0 < (γ / βBar - γ / β) * Real.log ((1 - ε) / x_c)) ∧
      (k = ε → (γ / βBar - γ / β) * Real.log ((1 - ε) / x_c) = 0) := by
    intro x_c hx_mem hx_eq
    have hx_pos : 0 < x_c := hρBar_pos.trans_le hx_mem.1
    have hdiff_pos : 0 < γ / βBar - γ / β := sub_pos.mpr hρ_lt_ρBar
    refine ⟨mul_nonneg hdiff_pos.le (Real.log_nonneg ((one_le_div hx_pos).mpr hx_mem.2)),
      fun hlt ↦ ?_, fun hEq ↦ ?_⟩
    · have hlt_1ε : x_c < 1 - ε := lt_of_le_of_ne hx_mem.2 fun h1 ↦ by
        rw [h1] at hx_eq; linarith
      exact mul_pos hdiff_pos (Real.log_pos ((one_lt_div hx_pos).mpr hlt_1ε))
    · have hxc_eq : x_c = 1 - ε :=
        (hxu_uniq x_c ⟨hx_mem, hx_eq⟩).trans
          (hxu_uniq (1 - ε) ⟨⟨hρBar.le, le_rfl⟩, by rw [hEq]; ring⟩).symm
      rw [hxc_eq, div_self h1ε_pos.ne', Real.log_one, mul_zero]
  rcases hk_hi.eq_or_lt with hk_eq | hk_lt
  · obtain ⟨hex, hall⟩ := sirThreshold_regime_c_boundary hβBar hβ hγ hε hρBar hk_eq
    have hρBar_eq : γ / βBar - (γ / β) * Real.log (γ / βBar) +
        (γ / β) * Real.log (1 - ε) + k - 1 = 0 := by
      rw [hk_eq, sirThresholdCritical_of_lt hρBar, Real.log_div hρBar_pos.ne' h1ε_pos.ne']; ring
    have hpen := hpenalty (γ / βBar) ⟨le_rfl, hρBar.le⟩ hρBar_eq
    refine ⟨hex, γ / βBar, ⟨le_rfl, hρBar.le⟩, hρBar_eq,
      fun x' hx' hEq' ↦ (hxu_uniq x' ⟨hx', hEq'⟩).trans
        (hxu_uniq (γ / βBar) ⟨⟨le_rfl, hρBar.le⟩, hρBar_eq⟩).symm,
      hpen.1, hpen.2.1, hpen.2.2, fun q hq0 hq_sol ↦ ?_⟩
    obtain ⟨huniq, tStar, htStar, hxtS, hytS, hsmono, hanti, htend, hgreat, htS_lt, hsl, hsanti⟩ :=
      hall q hq0 hq_sol
    exact ⟨huniq, tStar, htStar, ⟨tStar, ⟨htStar.le, le_rfl⟩, hxtS, hytS⟩, hsmono,
      hsmono.monotoneOn, hanti, htend, hgreat,
      ⟨fun hlt ↦ absurd hk_eq hlt.ne, fun _ ↦ ⟨rfl, hxtS, hytS, htS_lt, hsl, hsanti⟩⟩⟩
  · obtain ⟨hex, x_c, hx_mem, hx_eq, hall⟩ :=
      sirThreshold_regime_c_strict hβBar hβ hγ hε hρBar hk_lo hk_lt
    have hpen := hpenalty x_c hx_mem hx_eq
    refine ⟨hex, x_c, hx_mem, hx_eq,
      fun x' hx' hEq' ↦ (hxu_uniq x' ⟨hx', hEq'⟩).trans (hxu_uniq x_c ⟨hx_mem, hx_eq⟩).symm,
      hpen.1, hpen.2.1, hpen.2.2, fun q hq0 hq_sol ↦ ?_⟩
    obtain ⟨huniq, tStar, htStar, htc, hsmono, hanti, htend, hgreat, t₂, ht₂, hyt₂, hxt₂, hsanti_m,
      hdich⟩ := hall q hq0 hq_sol
    exact ⟨huniq, tStar, htStar, htc, hsmono, hsmono.monotoneOn, hanti, htend, hgreat,
      ⟨fun _ ↦ ⟨t₂, ht₂, hyt₂, hxt₂, hsanti_m, hdich⟩, fun hEq ↦ absurd hEq hk_lt.ne⟩⟩

/-! ### 3. Counterexamples to Source Statement Discrepancies -/

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
  have hprod : Real.exp (-(1 / 3 : ℝ)) * Real.exp (1 / 3 : ℝ) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 3 : ℝ)).le
    linarith
  have h3 : Real.exp 1 < 4 := by
    have heq : (1 : ℝ) = 1 / 3 + 1 / 3 + 1 / 3 := by norm_num
    rw [heq, Real.exp_add, Real.exp_add]
    have hp := Real.exp_pos (1 / 3 : ℝ)
    nlinarith [mul_le_mul h2 h2 hp.le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have h4 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact h4

private lemma log_two_lt_three_quarters : Real.log 2 < 3 / 4 := by
  have h1 : (23 / 20 : ℝ) ≤ Real.exp (3 / 20 : ℝ) := by
    linarith [Real.add_one_le_exp (3 / 20 : ℝ)]
  have hpow : ((23 / 20 : ℝ) ^ 5) ≤ (Real.exp (3 / 20 : ℝ)) ^ 5 :=
    pow_le_pow_left₀ (by norm_num) h1 5
  have hexp : (Real.exp (3 / 20 : ℝ)) ^ 5 = Real.exp (3 / 4 : ℝ) := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : (2 : ℝ) < Real.exp (3 / 4 : ℝ) := by
    rw [← hexp]; linarith [hpow, show (2 : ℝ) < (23 / 20 : ℝ) ^ 5 by norm_num]
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact h2

/-- **Counterexample to the reversed logarithm signs in the crossing abscissa equation**: for
`β = 2`, `βBar = 1`, `γ = 2 / 5`, `ε = 1 / 5`, and
`k = sirThresholdCritical (1 / 5) (1 / 5) (2 / 5)` (so `ρ = 1 / 5`, `ρBar = 2 / 5 < 4 / 5 = 1 - ε`,
and `ε < k = m`), the unique Filippov solution crosses `y = k` at abscissa `x_c = 2 / 5`, which
satisfies the true orbit equation `x_c - ρ * log x_c + ρ * log (1 - ε) + k - 1 = 0` and strictly
violates the reversed-sign equation `x_c + ρ * log x_c - ρ * log (1 - ε) + k - 1 = 0` (whose
left-hand side is strictly negative). -/
theorem sirThreshold_ycross_sign_counterexample :
    let β : ℝ := 2
    let βBar : ℝ := 1
    let γ : ℝ := 2 / 5
    let ε : ℝ := 1 / 5
    let ρ : ℝ := γ / β
    let ρBar : ℝ := γ / βBar
    let k : ℝ := sirThresholdCritical ε ρ ρBar
    0 < βBar ∧ βBar < β ∧ 0 < γ ∧ 0 < ε ∧ ρ < ρBar ∧ ρBar < 1 - ε ∧ ε < k ∧
    ∃ q : ℝ → ℝ × ℝ × ℝ,
      q 0 = (1 - ε, ε, 0) ∧
      IsSIRThresholdSolFrom β βBar γ k 0 q ∧
      (∀ q' : ℝ → ℝ × ℝ × ℝ, q' 0 = (1 - ε, ε, 0) → IsSIRThresholdSolFrom β βBar γ k 0 q' →
        EqOn q' q (Ici 0)) ∧
      ∃ t_c > 0, (q t_c).2.1 = k ∧ (q t_c).1 = 2 / 5 ∧
        (q t_c).1 - ρ * Real.log (q t_c).1 + ρ * Real.log (1 - ε) + k - 1 = 0 ∧
        (q t_c).1 + ρ * Real.log (q t_c).1 - ρ * Real.log (1 - ε) + k - 1 < 0 := by
  intro β βBar γ ε ρ ρBar k
  have hρ : ρ = 1 / 5 := by dsimp [ρ, γ, β]; norm_num
  have hρBar : ρBar = 2 / 5 := by dsimp [ρBar, γ, βBar]; norm_num
  have hρ_pos : 0 < ρ := by rw [hρ]; norm_num
  have hρ_lt : ρ < ρBar := by rw [hρ, hρBar]; norm_num
  have hρBar_lt : ρBar < 1 - ε := by rw [hρBar]; dsimp [ε]; norm_num
  have hcrit := sirThresholdCritical_bounds hρ_pos hρ_lt hρBar_lt
  obtain ⟨⟨q, hq0, hq_sol⟩, hall⟩ :=
    sirThreshold_regime_c_boundary (β := β) (βBar := βBar) (γ := γ) (ε := ε) (k := k)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hρBar_lt rfl
  obtain ⟨huniq, t_c, htc_pos, hxtc, hytc, -, -, -, -, -, -, -⟩ := hall q hq0 hq_sol
  have hk_val : k = 3 / 5 + (1 / 5) * (Real.log (2 / 5) - Real.log (4 / 5)) := by
    dsimp [k]; rw [sirThresholdCritical_of_lt hρBar_lt, hρ, hρBar]
    dsimp [ε]
    rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    ring
  have hlog_neg : Real.log (2 / 5 : ℝ) - Real.log (4 / 5 : ℝ) < 0 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    exact Real.log_neg (by norm_num) (by norm_num)
  have hxtc' : (q t_c).1 = 2 / 5 := by rw [hxtc]; exact hρBar
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hρ_lt, hρBar_lt, hcrit.1,
    q, hq0, hq_sol, huniq, t_c, htc_pos, hytc, hxtc', ?_, ?_⟩
  · rw [hxtc', hρ, hk_val]; dsimp [ε]; rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num]; ring
  · rw [hxtc', hρ, hk_val]; dsimp [ε]; rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num]; linarith

/-- **Counterexample to omitting `ρBar < 1 - ε` in regime (c)**: for `β = 2`, `βBar = 1 / 4`,
`γ = 2 / 5`, `ε = 1 / 5`, and `k = 1 / 5`, we have `ρ = 1 / 5 < 4 / 5 = 1 - ε < 8 / 5 = ρBar`
and `sirThresholdCritical ε ρ ρBar = ε = k`. Yet the unique Filippov solution starting at
`(4 / 5, 1 / 5, 0)` slides immediately on `y = 1 / 5` and then decreases strictly to `0`, so its
global maximum is `1 / 5`, which is strictly smaller than the formula
`sirPeakInfection ε ρBar + (ρBar - ρ) * log ((1 - ε) / (1 - ε))`. -/
theorem sirThreshold_regime_c_large_rhoBar_counterexample :
    let β : ℝ := 2
    let βBar : ℝ := 1 / 4
    let γ : ℝ := 2 / 5
    let ε : ℝ := 1 / 5
    let ρ : ℝ := γ / β
    let ρBar : ℝ := γ / βBar
    let k : ℝ := 1 / 5
    0 < βBar ∧ βBar < β ∧ 0 < γ ∧ 0 < ε ∧ 1 < (1 - ε) / ρ ∧ 1 - ε < ρBar ∧
    sirThresholdCritical ε ρ ρBar = ε ∧ ε ≤ k ∧ k ≤ sirThresholdCritical ε ρ ρBar ∧
    ∃ q : ℝ → ℝ × ℝ × ℝ,
      q 0 = (1 - ε, ε, 0) ∧
      IsSIRThresholdSolFrom β βBar γ k 0 q ∧
      (∀ q' : ℝ → ℝ × ℝ × ℝ, q' 0 = (1 - ε, ε, 0) → IsSIRThresholdSolFrom β βBar γ k 0 q' →
        EqOn q' q (Ici 0)) ∧
      (∀ t ∈ Ici (0 : ℝ), (q t).2.1 ≤ k) ∧
      IsGreatest ((fun t ↦ (q t).2.1) '' Ici 0) k ∧
      k < sirPeakInfection ε ρBar + (ρBar - ρ) * Real.log ((1 - ε) / (1 - ε)) := by
  intro β βBar γ ε ρ ρBar k
  have hρ : ρ = 1 / 5 := by dsimp [ρ, γ, β]; norm_num
  have hρBar : ρBar = 8 / 5 := by dsimp [ρBar, γ, βBar]; norm_num
  have hm_eq : sirThresholdCritical ε ρ ρBar = ε :=
    sirThresholdCritical_of_le (by rw [hρBar]; dsimp [ε]; norm_num)
  have hp0 : ((1 - ε, ε, 0) : ℝ × ℝ × ℝ) ∈ sirSimplex := by
    rw [mem_sirSimplex_iff]; dsimp [ε]; norm_num
  let te : ℝ := 0 + ((1 - ε) - γ / β) / (γ * k)
  let pe : ℝ × ℝ × ℝ := (γ / β, k, 0 + ((1 - ε) - γ / β))
  have hpe_mem : pe ∈ sirSimplex := by
    rw [mem_sirSimplex_iff]; dsimp [pe, γ, β, ε, k]; norm_num
  obtain ⟨qExit, hqExit0, hqExit_mod, -, -, -⟩ :=
    isFilippovSolFrom_exit_below (βBar := βBar) (by norm_num : (0 : ℝ) < β)
      (by norm_num : (0 : ℝ) < γ) hpe_mem (by dsimp [pe, γ, β]; norm_num)
      (by dsimp [pe]; rfl) (by dsimp [pe, k]; norm_num) (by dsimp [pe]; rfl) (t₀ := te)
  obtain ⟨q, hq0, hq_sol⟩ := isFilippovSolFrom_sliding_then_classical
    (β := β) (βBar := βBar) (γ := γ) (k := k) (t₀ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp0
    (by dsimp [γ, β, ε]; norm_num) (by dsimp [γ, βBar, ε]; norm_num) (by dsimp [ε, k])
  have hchar : ∀ q' : ℝ → ℝ × ℝ × ℝ, q' 0 = (1 - ε, ε, 0) →
      IsSIRThresholdSolFrom β βBar γ k 0 q' →
      (∀ t ∈ Icc 0 te,
        q' t = ((1 - ε) - γ * k * (t - 0), k, 0 + γ * k * (t - 0))) ∧
      (∀ t > te, (q' t).2.1 < k) ∧
      EqOn q' qExit (Ici te) := by
    intro q' hq'0 hq'_sol
    have hsl := sliding_unique_of_mem_slidingManifold (β := β) (βBar := βBar) (γ := γ) (k := k)
      (t₀ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hq'0 ▸ hp0)
      (by rw [hq'0]; dsimp [γ, β, ε]; norm_num) (by rw [hq'0]; dsimp [γ, βBar, ε]; norm_num)
      (by rw [hq'0]) hq'_sol (by rwa [hq'0]) (by rwa [hq'0])
    dsimp only at hsl
    rw [hq'0] at hsl
    exact ⟨hsl.2.1, hsl.2.2.2.1, hsl.2.2.2.2⟩
  obtain ⟨haff, hlt_after, hEqExit⟩ := hchar q hq0 hq_sol
  have huniq : ∀ q' : ℝ → ℝ × ℝ × ℝ, q' 0 = (1 - ε, ε, 0) →
      IsSIRThresholdSolFrom β βBar γ k 0 q' → EqOn q' q (Ici 0) := by
    intro q' hq'0 hq'_sol t ht
    obtain ⟨haff', -, hEqExit'⟩ := hchar q' hq'0 hq'_sol
    rcases le_or_gt t te with hle | hgt
    · exact (haff' t ⟨ht, hle⟩).trans (haff t ⟨ht, hle⟩).symm
    · exact (hEqExit' hgt.le).trans (hEqExit hgt.le).symm
  have hle_k : ∀ t ∈ Ici (0 : ℝ), (q t).2.1 ≤ k := fun t ht ↦ by
    rcases le_or_gt t te with hle | hgt
    · rw [haff t ⟨ht, hle⟩]
    · exact (hlt_after t hgt).le
  have hstrict_gap : k < sirPeakInfection ε ρBar + (ρBar - ρ) * Real.log ((1 - ε) / (1 - ε)) := by
    rw [div_self (by dsimp [ε]; norm_num), Real.log_one, mul_zero, add_zero, sirPeakInfection_apply,
      hρBar]
    dsimp [ε, k]
    have hlog2 : Real.log (8 / 5 : ℝ) - Real.log (4 / 5 : ℝ) = Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have h1 : (1 : ℝ) - 1 / 5 = 4 / 5 := by norm_num
    rw [h1]
    linarith [half_lt_log_two, hlog2]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by rw [hρ]; dsimp [ε]; norm_num,
    by rw [hρBar]; dsimp [ε]; norm_num, hm_eq, le_rfl, by rw [hm_eq], q, hq0, hq_sol, huniq, hle_k,
    ⟨⟨0, le_rfl, by dsimp only; rw [hq0]⟩, by rintro _ ⟨t, ht, rfl⟩; exact hle_k t ht⟩,
    hstrict_gap⟩

/-! ### 4. Intended-Domain Witnesses -/

/-- **Intended-domain joint satisfiability witnesses** for all three regimes of the threshold SIR
classification at `(1 - ε, ε, 0) = (4 / 5, 1 / 5, 0)` with `β = 2` and `γ = 2 / 5`:
1. Regime (a): `βBar = 1`, `k = 3 / 5` (`sirPeakInfection (1 / 5) (1 / 5) < 3 / 5`).
2. Regime (b) (left panel of Figure 2, `1 - ε < ρBar`): `βBar = 19 / 50`, `k = 7 / 20`.
3. Regime (b) (with `ρBar < 1 - ε`): `βBar = 1`, `k = 1 / 2`.
4. Regime (c) (right panel of Figure 2, strict delay penalty `> 0`): `βBar = 1`, `k = 7 / 20`. -/
theorem sirThreshold_intended_domain_witnesses :
    (∃ qA : ℝ → ℝ × ℝ × ℝ, qA 0 = (4 / 5, 1 / 5, 0) ∧
      IsSIRThresholdSolFrom 2 1 (2 / 5) (3 / 5) 0 qA ∧
      (∀ t ∈ Ici (0 : ℝ), (qA t).2.1 < 3 / 5) ∧
      IsGreatest ((fun t ↦ (qA t).2.1) '' Ici 0) (sirPeakInfection (1 / 5) (1 / 5))) ∧
    (∃ (qB1 : ℝ → ℝ × ℝ × ℝ) (t₁ t₂ : ℝ), 0 < t₁ ∧ t₁ < t₂ ∧
      qB1 0 = (4 / 5, 1 / 5, 0) ∧
      IsSIRThresholdSolFrom 2 (19 / 50) (2 / 5) (7 / 20) 0 qB1 ∧
      (∀ t ∈ Icc t₁ t₂, (qB1 t).2.1 = 7 / 20) ∧
      IsGreatest ((fun t ↦ (qB1 t).2.1) '' Ici 0) (7 / 20)) ∧
    (∃ (qB2 : ℝ → ℝ × ℝ × ℝ) (t₁ t₂ : ℝ), 0 < t₁ ∧ t₁ < t₂ ∧
      qB2 0 = (4 / 5, 1 / 5, 0) ∧
      IsSIRThresholdSolFrom 2 1 (2 / 5) (1 / 2) 0 qB2 ∧
      (∀ t ∈ Icc t₁ t₂, (qB2 t).2.1 = 1 / 2) ∧
      IsGreatest ((fun t ↦ (qB2 t).2.1) '' Ici 0) (1 / 2)) ∧
    (∃ (qC : ℝ → ℝ × ℝ × ℝ) (x_c tStar : ℝ), 0 < tStar ∧
      qC 0 = (4 / 5, 1 / 5, 0) ∧
      IsSIRThresholdSolFrom 2 1 (2 / 5) (7 / 20) 0 qC ∧
      x_c ∈ Icc (2 / 5) (4 / 5) ∧
      0 < (2 / 5 - 1 / 5 : ℝ) * Real.log ((4 / 5) / x_c) ∧
      IsGreatest ((fun t ↦ (qC t).2.1) '' Ici 0)
        (sirPeakInfection (1 / 5) (2 / 5) +
          (2 / 5 - 1 / 5 : ℝ) * Real.log ((4 / 5) / x_c))) := by
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h45 : (1 : ℝ) - 1 / 5 = 4 / 5 := by norm_num
  have h15 : (2 / 5 : ℝ) / 2 = 1 / 5 := by norm_num
  have h25 : (2 / 5 : ℝ) / 1 = 2 / 5 := by norm_num
  have hM_eq : sirPeakInfection (1 / 5) ((2 / 5 : ℝ) / 2) = 4 / 5 - (2 / 5) * Real.log 2 := by
    rw [sirPeakInfection_apply]
    have hsub : Real.log ((2 / 5 : ℝ) / 2) - Real.log (1 - 1 / 5 : ℝ) = -(2 * Real.log 2) := by
      rw [← Real.log_div (by norm_num) (by norm_num),
        show ((2 / 5 : ℝ) / 2) / (1 - 1 / 5) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_inv]
      ring
    linarith [hsub]
  have hm_eq : sirThresholdCritical (1 / 5) ((2 / 5 : ℝ) / 2) ((2 / 5 : ℝ) / 1) =
      3 / 5 - (1 / 5) * Real.log 2 := by
    rw [sirThresholdCritical_of_lt (by norm_num)]
    have hlog : Real.log (((2 / 5 : ℝ) / 1) / (1 - 1 / 5)) = -Real.log 2 := by
      rw [show ((2 / 5 : ℝ) / 1) / (1 - 1 / 5) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hlog]; ring
  have hM_lt : sirPeakInfection (1 / 5) ((2 / 5 : ℝ) / 2) < 3 / 5 := by
    rw [hM_eq]; linarith [half_lt_log_two]
  have hM_gt_half : (1 / 2 : ℝ) < sirPeakInfection (1 / 5) ((2 / 5 : ℝ) / 2) := by
    rw [hM_eq]; linarith [log_two_lt_three_quarters]
  have hM_gt_fig2 : (7 / 20 : ℝ) < sirPeakInfection (1 / 5) ((2 / 5 : ℝ) / 2) := by
    linarith [hM_gt_half]
  have hm_lt_half : sirThresholdCritical (1 / 5) ((2 / 5 : ℝ) / 2) ((2 / 5 : ℝ) / 1) < 1 / 2 := by
    rw [hm_eq]; linarith [half_lt_log_two]
  have hfig2_lt_m :
      (7 / 20 : ℝ) < sirThresholdCritical (1 / 5) ((2 / 5 : ℝ) / 2) ((2 / 5 : ℝ) / 1) := by
    rw [hm_eq]; linarith [hlog2_le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨qA, hqA0, hqA_sol⟩, hall⟩ := sirThreshold_regime_a (β := 2) (βBar := 1) (γ := 2 / 5)
      (ε := 1 / 5) (k := 3 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hM_lt
    obtain ⟨hlt, -, -, hgreat⟩ := hall qA hqA0 hqA_sol
    rw [h45] at hqA0
    rw [h15] at hgreat
    exact ⟨qA, hqA0, hqA_sol, hlt, hgreat⟩
  · have hm1 : sirThresholdCritical (1 / 5) ((2 / 5 : ℝ) / 2) ((2 / 5 : ℝ) / (19 / 50)) = 1 / 5 :=
      sirThresholdCritical_of_le (by norm_num)
    obtain ⟨⟨qB1, hqB10, hqB1_sol⟩, hall⟩ := sirThreshold_regime_b (β := 2) (βBar := 19 / 50)
      (γ := 2 / 5) (ε := 1 / 5) (k := 7 / 20) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [hm1]; norm_num) hM_gt_fig2
    obtain ⟨-, t₁, t₂, ht₁, ht₂, -, hsl, -, -, -, -, -, hgreat⟩ := hall qB1 hqB10 hqB1_sol
    rw [h45] at hqB10
    exact ⟨qB1, t₁, t₂, ht₁, ht₂, hqB10, hqB1_sol, fun t ht ↦ (hsl t ht).1, hgreat⟩
  · obtain ⟨⟨qB2, hqB20, hqB2_sol⟩, hall⟩ := sirThreshold_regime_b (β := 2) (βBar := 1)
      (γ := 2 / 5) (ε := 1 / 5) (k := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hm_lt_half hM_gt_half
    obtain ⟨-, t₁, t₂, ht₁, ht₂, -, hsl, -, -, -, -, -, hgreat⟩ := hall qB2 hqB20 hqB2_sol
    rw [h45] at hqB20
    exact ⟨qB2, t₁, t₂, ht₁, ht₂, hqB20, hqB2_sol, fun t ht ↦ (hsl t ht).1, hgreat⟩
  · obtain ⟨⟨qC, hqC0, hqC_sol⟩, x_c, hxc_mem, -, -, -, hpen_pos, -, hall⟩ :=
      sirThreshold_regime_c (β := 2) (βBar := 1) (γ := 2 / 5) (ε := 1 / 5) (k := 7 / 20)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hfig2_lt_m.le
    obtain ⟨-, tStar, htStar, -, -, -, -, -, hgreat, -⟩ := hall qC hqC0 hqC_sol
    have hpen := hpen_pos (by norm_num)
    rw [h45] at hqC0
    rw [h25, h45] at hxc_mem
    rw [h25, h15, h45] at hpen hgreat
    exact ⟨qC, x_c, tStar, htStar, hqC0, hqC_sol, hxc_mem, hpen, hgreat⟩

end Papers.arxiv_2105_01538
