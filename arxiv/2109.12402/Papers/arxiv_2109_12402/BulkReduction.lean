module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchit Chaturvedi, Jonathan Luk, "Phase
   mixing for solutions to 1D transport equation in a confining potential", arXiv:2109.12402,
   https://arxiv.org/abs/2109.12402, DOI: https://doi.org/10.3934/krm.2022002. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2109_12402.ActionAngle

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bulk Integral $L^\infty$ Bound and Action-Angle Reduction

Formalization of the elementary $(y, v)$-box $L^\infty$ bound, strict antitonicity of
$Q \mapsto x_\varepsilon(Q, K)$ on $[0, \pi]$, exact closed-form inner $Q$-integral evaluation
$\min(x', x_\varepsilon(|Q'|, K))$ via the fundamental theorem of calculus, and action-angle
Fubini reduction of $\int_0^{x'}\!\int_{\mathbb{R}} v g(y, v)\,dv\,dy$ for Proposition 5.7
in Sanchit Chaturvedi and Jonathan Luk, *Phase mixing for solutions to 1D
transport equation in a confining potential* (`arXiv:2109.12402v2`,
`Glassey.VP.210924.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_12402.abs_integral_vel_mul_le_of_energyShell`: elementary $(y, v)$-box
  $L^\infty$ estimate $|\int_0^{x'}\!\int_{\mathbb{R}} v g(y, v)\,dv\,dy| \le
  4 (2 c_s^{-1}) \sqrt{2 c_s^{-1}} B$ for continuous $g$ supported in `energyShell ε cₛ` with
  $\|g\|_\infty \le B$.
- `Papers.arxiv_2109_12402.strictAntiOn_Q_xFromQK`: strict antitonicity of
  $Q \mapsto x_\varepsilon(Q, K)$ on $[0, \pi]$ for $\varepsilon \ge 0$ and $K > 0$.
- `Papers.arxiv_2109_12402.integral_Q_if_xFromQK_lt_eq_min`: exact inner $Q$-integral identity
  $\int_{|Q'|}^{\pi/2} \mathbf{1}_{\{x_\varepsilon(Q, K) < x'\}} c_\varepsilon(K)^{-1}
  v_\varepsilon(Q, K)\,dQ = \min(x', x_\varepsilon(|Q'|, K))$ for $Q' \in (-\pi/2, \pi/2)$ and
  $x' > 0$.
- `Papers.arxiv_2109_12402.integral_vel_mul_eq_actionAngle_min`: action-angle Fubini reduction
  $$\int_0^{x'}\!\int_{\mathbb{R}} v g(y, v)\,dv\,dy =
    \int_{-\pi/2}^{\pi/2}\!\int_a^b \min\bigl(x', x_\varepsilon(|Q'|, K)\bigr)\,
      \partial_Q \bigl(g \circ \Psi_\varepsilon\bigr)(Q', K)\,dK\,dQ'$$
  for smooth $g$ vanishing outside $\{a' \le H_\varepsilon(y, v) \le b'\}$ with
  $0 < a < a' < b' < b$ and $x' > 0$.

## Source correspondence

- `Glassey.VP.210924.tex` (Proposition 5.7, lines 630–663):
  - $L^\infty$ bound on compact energy shells (line 635):
    `Papers.arxiv_2109_12402.abs_integral_vel_mul_le_of_energyShell`.
  - Inner $Q$-integral evaluation and Fubini reduction (lines 637–662):
    `Papers.arxiv_2109_12402.strictAntiOn_Q_xFromQK`,
    `Papers.arxiv_2109_12402.integral_Q_if_xFromQK_lt_eq_min`,
    `Papers.arxiv_2109_12402.integral_vel_mul_eq_actionAngle_min`.

## Formalization Notes

- **Missing absolute value bars in Proposition 5.7 (`Glassey.VP.210924.tex`, line 632)**:
  The displayed estimate omits the absolute value bars around
  $\int_0^{x'}\!\int_{\mathbb{R}} v f(t, y, v)\,dv\,dy$.
- **Inverted Jacobian and missing square root in the proof of Proposition 5.7
  (`Glassey.VP.210924.tex`, lines 643–663)**: Inheriting the inverted Jacobian from
  Lemma 5.5, lines 643–661 write $c(K)\sqrt{2K} S(Q, K)$ instead of
  $c(K)^{-1}\sqrt{2K} S(Q, K) = -\partial_Q x_\varepsilon(Q, K)$, and lines 652 and 663 write
  $\arccos(\Phi(x') / H)$ instead of $\arccos(\sqrt{\Phi(x') / H})$ (since
  $\Phi_\varepsilon(x) = H \cos^2 \chi$). Under the true Jacobian $c_\varepsilon(K)^{-1}$, the
  inner $Q$-integral integrates $-\partial_Q x_\varepsilon(Q, K)$ in closed form to
  $\min(x', x_\varepsilon(|Q'|, K))$ (`Papers.arxiv_2109_12402.integral_Q_if_xFromQK_lt_eq_min`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped ContDiff Interval Topology Real

namespace Papers.arxiv_2109_12402

/-! ### 1. Elementary (y, v)-Box L∞ Bound -/

section BoxEstimate

/-- Elementary $(y, v)$-box $L^\infty$ bound for any function $g : \mathbb{R}^2 \to
\mathbb{R}$ supported in `energyShell ε cₛ` with $|g(y, v)| \le B$: for every $x' \in \mathbb{R}$,
$\left|\int_0^{x'}\!\int_{\mathbb{R}} v g(y, v)\,dv\,dy\right| \le
4 (2 c_s^{-1}) \sqrt{2 c_s^{-1}} B$. -/
theorem abs_integral_vel_mul_le_of_energyShell {ε cₛ : ℝ} (hε : 0 ≤ ε) (hc : 0 < cₛ)
    {g : ℝ × ℝ → ℝ} (hg_supp : tsupport g ⊆ energyShell ε cₛ)
    {B : ℝ} (hB : 0 ≤ B) (hg_bd : ∀ p, |g p| ≤ B) (x' : ℝ) :
    |∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * g (y, v)| ≤
      4 * (2 * cₛ⁻¹) * Real.sqrt (2 * cₛ⁻¹) * B := by
  let R : ℝ := Real.sqrt (2 * cₛ⁻¹)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 2 * cₛ⁻¹ := Real.sq_sqrt (by positivity)
  have hg_zero_of_gt : ∀ y v : ℝ, R < |y| ∨ R < |v| → g (y, v) = 0 := by
    intro y v hgt
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hes := hg_supp hmem
    rcases hgt with hy | hv
    · exact not_le_of_gt hy (abs_fst_le_of_mem_energyShell hε hes)
    · exact not_le_of_gt hv (abs_snd_le_of_mem_energyShell hε hes)
  let I : ℝ → ℝ := fun y ↦ ∫ v : ℝ, v * g (y, v)
  have hI_eq (y : ℝ) : I y = ∫ v in (-R)..R, v * g (y, v) := by
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R), ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ ?_).symm
    have hRv : R < |v| := by
      by_contra hle
      push Not at hle
      exact hv (abs_le.mp hle)
    rw [hg_zero_of_gt y v (Or.inr hRv), mul_zero]
  have hI_bd (y : ℝ) : |I y| ≤ 2 * R ^ 2 * B := by
    rw [hI_eq y]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
      (f := fun v ↦ v * g (y, v)) (C := R * B) fun v hv ↦ ?_
    · rw [Real.norm_eq_abs] at hnorm
      have hlen : |R - -R| = 2 * R := by
        rw [abs_of_pos (by linarith : 0 < R - -R)]
        ring
      rw [hlen] at hnorm
      linarith
    · rw [uIoc_of_le (by linarith : -R ≤ R)] at hv
      have hv_abs : |v| ≤ R := abs_le.mpr ⟨hv.1.le, hv.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hv_abs (hg_bd (y, v)) (abs_nonneg _) hR_pos.le
  have hI_zero {y : ℝ} (hy : y ∉ Set.Icc (-R) R) : I y = 0 := by
    have hRy : R < |y| := by
      by_contra hle
      push Not at hle
      exact hy (abs_le.mp hle)
    simp only [I]
    have hfun : (fun v : ℝ ↦ v * g (y, v)) = fun _ ↦ 0 := funext fun v ↦ by
      rw [hg_zero_of_gt y v (Or.inl hRy), mul_zero]
    rw [hfun, integral_zero]
  have hnorm_eq : |∫ y in (0 : ℝ)..x', I y| = ‖∫ y in Set.uIoc 0 x', I y‖ := by
    rw [Real.norm_eq_abs]
    rcases le_total 0 x' with hx' | hx'
    · rw [intervalIntegral.integral_of_le hx', Set.uIoc_of_le hx']
    · rw [intervalIntegral.integral_of_ge hx', Set.uIoc_of_ge hx', abs_neg]
  have hsub_eq : ∫ y in Set.uIoc 0 x', I y = ∫ y in Set.uIoc 0 x' ∩ Set.Icc (-R) R, I y := by
    rw [← setIntegral_indicator measurableSet_Icc]
    refine setIntegral_congr_fun measurableSet_uIoc fun y _ ↦ ?_
    by_cases hy : y ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, hI_zero hy]
  have hS_vol : volume.real (Set.uIoc 0 x' ∩ Set.Icc (-R) R) ≤ 2 * R := by
    have hvol_le : volume (Set.uIoc 0 x' ∩ Set.Icc (-R) R) ≤ volume (Set.Icc (-R) R) :=
      measure_mono Set.inter_subset_right
    have hIcc_vol : volume (Set.Icc (-R) R) = ENNReal.ofReal (2 * R) := by
      rw [Real.volume_Icc]
      congr 1
      ring
    rw [Measure.real]
    rw [hIcc_vol] at hvol_le
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rwa [ENNReal.toReal_ofReal (by linarith)] at hle
  have hbd_set : ‖∫ y in Set.uIoc 0 x' ∩ Set.Icc (-R) R, I y‖ ≤
      (2 * R ^ 2 * B) * volume.real (Set.uIoc 0 x' ∩ Set.Icc (-R) R) := by
    refine norm_setIntegral_le_of_norm_le_const ?_ fun y _ ↦ ?_
    · exact lt_of_le_of_lt (measure_mono Set.inter_subset_right) isCompact_Icc.measure_lt_top
    · rw [Real.norm_eq_abs]
      exact hI_bd y
  calc |∫ y in (0 : ℝ)..x', I y|
      = ‖∫ y in Set.uIoc 0 x' ∩ Set.Icc (-R) R, I y‖ := by rw [hnorm_eq, hsub_eq]
    _ ≤ (2 * R ^ 2 * B) * volume.real (Set.uIoc 0 x' ∩ Set.Icc (-R) R) := hbd_set
    _ ≤ (2 * R ^ 2 * B) * (2 * R) := by gcongr
    _ = 4 * R ^ 2 * R * B := by ring
    _ = 4 * (2 * cₛ⁻¹) * Real.sqrt (2 * cₛ⁻¹) * B := by rw [hR_sq]

end BoxEstimate

/-! ### 2. Inner Q-Integral Evaluation via FTC -/

section InnerQIntegral

/-- Strict antitonicity of $Q \mapsto x_\varepsilon(Q, K)$ on $[0, \pi]$ for $\varepsilon \ge 0$
and $K > 0$. -/
theorem strictAntiOn_Q_xFromQK {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 < K) :
    StrictAntiOn (fun q ↦ xFromQK ε q K) (Set.Icc 0 Real.pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi) ?_ fun q hq ↦ ?_
  · exact (continuous_iff_continuousAt.mpr fun q ↦
      (hasDerivAt_Q_xFromQK hε q hK).continuousAt).continuousOn
  · rw [interior_Icc] at hq
    rw [(hasDerivAt_Q_xFromQK hε q hK).deriv]
    have hv : 0 < vFromQK ε q K := vFromQK_pos_of_mem_Ioo hε hK hq
    have hf : 0 < frequency ε K := lt_of_lt_of_le zero_lt_one (one_le_frequency hε K)
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hv) hf

/-- Exact closed-form evaluation of the inner $Q$-integral
$\int_{|Q'|}^{\pi/2} \mathbf{1}_{\{x_\varepsilon(Q, K) < x'\}}\, c_\varepsilon(K)^{-1}
v_\varepsilon(Q, K)\, dQ = \min\bigl(x', x_\varepsilon(|Q'|, K)\bigr)$
for $\varepsilon \ge 0$, $K > 0$, $x' > 0$, and $Q' \in (-\pi/2, \pi/2)$. -/
theorem integral_Q_if_xFromQK_lt_eq_min {ε K x' Q' : ℝ} (hε : 0 ≤ ε) (hK : 0 < K)
    (hx' : 0 < x') (hQ' : Q' ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    (∫ Q in |Q'|..(Real.pi / 2),
      if xFromQK ε Q K < x' then (frequency ε K)⁻¹ * vFromQK ε Q K else 0) =
      min x' (xFromQK ε |Q'| K) := by
  have hq₀_lt : |Q'| < Real.pi / 2 := abs_lt.mpr ⟨by linarith [hQ'.1], hQ'.2⟩
  have hq₀_nonneg : 0 ≤ |Q'| := abs_nonneg Q'
  have hIcc_sub : Set.Icc 0 (Real.pi / 2) ⊆ Set.Icc 0 Real.pi :=
    Set.Icc_subset_Icc_right (by linarith [Real.pi_pos])
  have hanti : StrictAntiOn (fun q ↦ xFromQK ε q K) (Set.Icc 0 (Real.pi / 2)) :=
    (strictAntiOn_Q_xFromQK hε hK).mono hIcc_sub
  have hx_cont : Continuous (fun q ↦ xFromQK ε q K) :=
    continuous_iff_continuousAt.mpr fun q ↦ (hasDerivAt_Q_xFromQK hε q hK).continuousAt
  have hv_cont : Continuous (fun q ↦ vFromQK ε q K) :=
    continuous_iff_continuousAt.mpr fun q ↦ (hasDerivAt_Q_vFromQK hε q hK).continuousAt
  have hg_ftc : ∀ a b : ℝ,
      ∫ Q in a..b, (frequency ε K)⁻¹ * vFromQK ε Q K = xFromQK ε a K - xFromQK ε b K := by
    intro a b
    have hderiv (q : ℝ) :
        HasDerivAt (fun x ↦ -xFromQK ε x K) ((frequency ε K)⁻¹ * vFromQK ε q K) q := by
      refine (hasDerivAt_Q_xFromQK hε q hK).neg.congr_deriv ?_
      ring
    have hint : IntervalIntegrable (fun Q ↦ (frequency ε K)⁻¹ * vFromQK ε Q K) volume a b :=
      (continuous_const.mul hv_cont).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ ↦ hderiv q) hint]
    ring
  rcases le_or_gt (xFromQK ε |Q'| K) x' with hle | hlt
  · rw [min_eq_right hle, intervalIntegral.integral_of_le hq₀_lt.le]
    have hcongr : Set.EqOn
        (fun Q ↦ if xFromQK ε Q K < x' then (frequency ε K)⁻¹ * vFromQK ε Q K else 0)
        (fun Q ↦ (frequency ε K)⁻¹ * vFromQK ε Q K) (Set.Ioc |Q'| (Real.pi / 2)) := by
      intro Q hQ
      have hltQ : xFromQK ε Q K < xFromQK ε |Q'| K :=
        hanti ⟨hq₀_nonneg, hq₀_lt.le⟩ ⟨by linarith [hQ.1], hQ.2⟩ hQ.1
      exact by simp only [lt_of_lt_of_le hltQ hle, ↓reduceIte]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le hq₀_lt.le, hg_ftc, xFromQK_pi_div_two hε hK, sub_zero]
  · rw [min_eq_left hlt.le]
    have hivt : x' ∈ Set.Icc (xFromQK ε (Real.pi / 2) K) (xFromQK ε |Q'| K) := by
      rw [xFromQK_pi_div_two hε hK]
      exact ⟨hx'.le, hlt.le⟩
    obtain ⟨Qstar, hQstar_mem, hQstar_eq⟩ :=
      intermediate_value_Icc' hq₀_lt.le hx_cont.continuousOn hivt
    have hQstar_val : xFromQK ε Qstar K = x' := hQstar_eq
    have hzero : Set.EqOn
        (fun Q ↦ if xFromQK ε Q K < x' then (frequency ε K)⁻¹ * vFromQK ε Q K else 0)
        (fun _ ↦ 0) (Set.Ioc |Q'| Qstar) := by
      intro Q hQ
      have hge : x' ≤ xFromQK ε Q K := by
        rw [← hQstar_val]
        exact hanti.antitoneOn ⟨by linarith [hQ.1], by linarith [hQ.2, hQstar_mem.2]⟩
          ⟨by linarith [hQstar_mem.1], hQstar_mem.2⟩ hQ.2
      simp only [not_lt.mpr hge, ↓reduceIte]
    have hi1 : IntervalIntegrable
        (fun Q ↦ if xFromQK ε Q K < x' then (frequency ε K)⁻¹ * vFromQK ε Q K else 0)
        volume |Q'| Qstar := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hQstar_mem.1]
      exact integrableOn_zero.congr_fun hzero.symm measurableSet_Ioc
    have hint1 : (∫ Q in |Q'|..Qstar,
        if xFromQK ε Q K < x' then (frequency ε K)⁻¹ * vFromQK ε Q K else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hQstar_mem.1,
        setIntegral_congr_fun measurableSet_Ioc hzero, integral_zero]
    have hpos : Set.EqOn
        (fun Q ↦ if xFromQK ε Q K < x' then (frequency ε K)⁻¹ * vFromQK ε Q K else 0)
        (fun Q ↦ (frequency ε K)⁻¹ * vFromQK ε Q K) (Set.Ioc Qstar (Real.pi / 2)) := by
      intro Q hQ
      have hltQ : xFromQK ε Q K < x' := by
        rw [← hQstar_val]
        exact hanti ⟨by linarith [hQstar_mem.1], hQstar_mem.2⟩
          ⟨by linarith [hQstar_mem.1, hQ.1], hQ.2⟩ hQ.1
      simp only [hltQ, ↓reduceIte]
    have hi2 : IntervalIntegrable
        (fun Q ↦ if xFromQK ε Q K < x' then (frequency ε K)⁻¹ * vFromQK ε Q K else 0)
        volume Qstar (Real.pi / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hQstar_mem.2]
      exact ((continuous_const.mul hv_cont).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self).congr_fun hpos.symm measurableSet_Ioc
    have hint2 : (∫ Q in Qstar..(Real.pi / 2),
        if xFromQK ε Q K < x' then (frequency ε K)⁻¹ * vFromQK ε Q K else 0) = x' := by
      rw [intervalIntegral.integral_of_le hQstar_mem.2,
        setIntegral_congr_fun measurableSet_Ioc hpos,
        ← intervalIntegral.integral_of_le hQstar_mem.2, hg_ftc, hQstar_val,
        xFromQK_pi_div_two hε hK, sub_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hint1, hint2, zero_add]

end InnerQIntegral

/-! ### 3. Fubini / Change-of-Variables Reduction -/

section BulkReduction

private lemma integrable_of_indicator_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s : Set α} (hs : MeasurableSet s) {w : α → ℝ}
    (hw : AEStronglyMeasurable w μ) {C : ℝ} (hbd : ∀ᵐ x ∂μ, ‖w x‖ ≤ C) :
    Integrable (s.indicator w) μ := by
  refine Integrable.of_bound (hw.indicator hs) (max C 0) ?_
  refine hbd.mono fun x hx ↦ ?_
  by_cases hmem : x ∈ s
  · rw [Set.indicator_of_mem hmem]
    exact hx.trans (le_max_left _ _)
  · rw [Set.indicator_of_notMem hmem, norm_zero]
    exact le_max_right _ _

private lemma integrable_vel_mul_of_hamiltonian_supp {ε a' b' : ℝ} (hε : 0 ≤ ε)
    (ha' : 0 < a') (ha'b' : a' < b') {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g)
    (hg_supp : ∀ y v : ℝ, hamiltonian ε y v ∉ Set.Icc a' b' → g (y, v) = 0) :
    Integrable (fun p : ℝ × ℝ ↦ p.2 * g p) volume := by
  let cₛ : ℝ := min a' (b' + 1)⁻¹
  have hcₛ : 0 < cₛ := lt_min ha' (inv_pos.mpr (by linarith))
  have hsub_supp : Function.support g ⊆ energyShell ε cₛ := by
    intro ⟨y, v⟩ hp
    have hmem : hamiltonian ε y v ∈ Set.Icc a' b' := by
      by_contra hnot
      exact hp (hg_supp y v hnot)
    rw [mem_energyShell_iff]
    refine ⟨le_trans (min_le_left _ _) hmem.1, le_trans hmem.2 ?_⟩
    have hle_inv : cₛ ≤ (b' + 1)⁻¹ := min_le_right _ _
    have h1 : (b' + 1)⁻¹⁻¹ ≤ cₛ⁻¹ := inv_anti₀ hcₛ hle_inv
    rw [inv_inv] at h1
    linarith
  have hcs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_energyShell hε hcₛ) hsub_supp
  exact (continuous_snd.mul hg_cont).integrable_of_hasCompactSupport hcs.mul_left

private lemma integral_vel_mul_eq_actionAngle_iterated {ε a a' b' b x' : ℝ}
    (hε : 0 ≤ ε) (ha : 0 < a) (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    (hx' : 0 < x') {g : ℝ × ℝ → ℝ} (hg_cd : ContDiff ℝ ∞ g)
    (hg_supp : ∀ y v : ℝ, hamiltonian ε y v ∉ Set.Icc a' b' → g (y, v) = 0) :
    ∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * g (y, v) =
      ∫ K in a..b, ∫ Q in (-Real.pi / 2)..(Real.pi / 2),
        if xFromQK ε Q K < x' then
          (frequency ε K)⁻¹ * vFromQK ε Q K * g (phaseFromActionAngle ε (Q, K))
        else 0 := by
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ p.2 * g p) (Set.Ioo 0 x' ×ˢ Set.univ) volume :=
    (integrable_vel_mul_of_hamiltonian_supp hε (lt_trans ha haa') ha'b' hg_cd.continuous
      hg_supp).integrableOn
  have hstep1 : ∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * g (y, v) =
      ∫ p in Set.Ioo 0 x' ×ˢ Set.univ, p.2 * g p := by
    rw [intervalIntegral.integral_of_le hx'.le, integral_Ioc_eq_integral_Ioo]
    have huniv : ∀ y : ℝ, (∫ v : ℝ, v * g (y, v)) = ∫ v in Set.univ, v * g (y, v) :=
      fun y ↦ (setIntegral_univ (f := fun v ↦ v * g (y, v))).symm
    rw [setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ huniv y]
    have hint_p : IntegrableOn (fun p : ℝ × ℝ ↦ p.2 * g p)
        (Set.Ioo 0 x' ×ˢ Set.univ) (volume.prod volume) := by
      rwa [← Measure.volume_eq_prod]
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint_p]
  rw [hstep1, integral_Ioo_half_strip_eq_actionAngle hε x' (fun p ↦ p.2 * g p)]
  let S₁ : Set (ℝ × ℝ) :=
    {p ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ×ˢ Set.Ioi (0 : ℝ) | xFromQK ε p.1 p.2 < x'}
  let R₂ : Set (ℝ × ℝ) := Set.Ioo (-Real.pi / 2) (Real.pi / 2) ×ˢ Set.Ioo a b
  let hfn : ℝ × ℝ → ℝ := fun p ↦
    if xFromQK ε p.1 p.2 < x' then
      (frequency ε p.2)⁻¹ * vFromQK ε p.1 p.2 * g (phaseFromActionAngle ε p)
    else 0
  have hx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ xFromQK ε p.1 p.2)
      (Set.Ioo (-Real.pi / 2) (Real.pi / 2) ×ˢ Set.Ioi 0) :=
    (contDiffOn_xFromQK hε (n := 0)).continuousOn.mono (Set.prod_mono_left fun _ _ ↦ mem_univ _)
  have hS₁_open : IsOpen S₁ :=
    hx_cont.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_Ioi) isOpen_Iio
  have hind_eq : S₁.indicator
      (fun p : ℝ × ℝ ↦ (frequency ε p.2)⁻¹ • ((phaseFromActionAngle ε p).2 *
        g (phaseFromActionAngle ε p))) = R₂.indicator hfn := by
    ext ⟨Q, K⟩
    by_cases hp : (Q, K) ∈ S₁
    · have hK : 0 < K := hp.1.2
      rw [Set.indicator_of_mem hp]
      by_cases hKab : K ∈ Set.Ioo a b
      · have hpR₂ : (Q, K) ∈ R₂ := ⟨hp.1.1, hKab⟩
        rw [Set.indicator_of_mem hpR₂]
        dsimp only [hfn]
        simp only [hp.2, ↓reduceIte, smul_eq_mul, phaseFromActionAngle_apply]
        ring
      · have hpR₂ : (Q, K) ∉ R₂ := fun h ↦ hKab h.2
        rw [Set.indicator_of_notMem hpR₂]
        have hnot : hamiltonian ε (xFromQK ε Q K) (vFromQK ε Q K) ∉ Set.Icc a' b' := by
          rw [hamiltonian_phaseFromActionAngle hε Q hK.le]
          exact fun hmem ↦ hKab ⟨lt_of_lt_of_le haa' hmem.1, lt_of_le_of_lt hmem.2 hb'b⟩
        rw [phaseFromActionAngle_apply, hg_supp _ _ hnot, mul_zero, smul_zero]
    · rw [Set.indicator_of_notMem hp]
      by_cases hpR₂ : (Q, K) ∈ R₂
      · rw [Set.indicator_of_mem hpR₂]
        have hnot_lt : ¬ xFromQK ε Q K < x' := fun hlt ↦
          hp ⟨⟨hpR₂.1, lt_trans ha hpR₂.2.1⟩, hlt⟩
        dsimp only [hfn]
        simp only [hnot_lt, ↓reduceIte]
      · rw [Set.indicator_of_notMem hpR₂]
  have hstep2 : ∫ p in S₁, (frequency ε p.2)⁻¹ • ((phaseFromActionAngle ε p).2 *
      g (phaseFromActionAngle ε p)) = ∫ p in R₂, hfn p := by
    rw [← integral_indicator hS₁_open.measurableSet, hind_eq,
      integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  have hR₂_sub : R₂ ⊆ Set.univ ×ˢ Set.Ioi (0 : ℝ) :=
    fun _ hp ↦ ⟨mem_univ _, lt_trans ha hp.2.1⟩
  have hR₂_clos : Set.Icc (-Real.pi / 2) (Real.pi / 2) ×ˢ Set.Icc a b ⊆
      Set.univ ×ˢ Set.Ioi (0 : ℝ) :=
    fun _ hp ↦ ⟨mem_univ _, lt_of_lt_of_le ha hp.2.1⟩
  have hbase_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ (frequency ε p.2)⁻¹ * vFromQK ε p.1 p.2 * g (phaseFromActionAngle ε p))
      (Set.Icc (-Real.pi / 2) (Real.pi / 2) ×ˢ Set.Icc a b) := by
    have hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (frequency ε p.2)⁻¹)
        (Set.univ ×ˢ Set.Ioi 0) :=
      ((contDiffOn_frequency hε (n := 0)).continuousOn.comp
        (continuousOn_snd : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
        (fun (p : ℝ × ℝ) (hp : p ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ)) ↦ hp.2)).inv₀ fun p _ ↦
        (lt_of_lt_of_le zero_lt_one (one_le_frequency hε p.2)).ne'
    have hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ vFromQK ε p.1 p.2) (Set.univ ×ˢ Set.Ioi 0) :=
      (contDiffOn_vFromQK hε (n := 0)).continuousOn
    have hg_comp : ContinuousOn (fun p : ℝ × ℝ ↦ g (phaseFromActionAngle ε p))
        (Set.univ ×ˢ Set.Ioi 0) :=
      hg_cd.continuous.comp_continuousOn (contDiffOn_phaseFromActionAngle hε (n := 0)).continuousOn
    exact ((hf_cont.mul hv_cont).mul hg_comp).mono hR₂_clos
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hbase_cont
  have hR₂_meas : MeasurableSet R₂ := measurableSet_Ioo.prod measurableSet_Ioo
  have _ : IsFiniteMeasure (volume.restrict R₂) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt
      (measure_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩
  have hbase_ae : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (frequency ε p.2)⁻¹ * vFromQK ε p.1 p.2 * g (phaseFromActionAngle ε p))
      (volume.restrict R₂) :=
    (hbase_cont.mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).aestronglyMeasurable
      hR₂_meas
  have hopen_sub : IsOpen (R₂ ∩ {p : ℝ × ℝ | xFromQK ε p.1 p.2 < x'}) :=
    ((contDiffOn_xFromQK hε (n := 0)).continuousOn.mono hR₂_sub).isOpen_inter_preimage
      (isOpen_Ioo.prod isOpen_Ioo) isOpen_Iio
  have hfn_int : IntegrableOn hfn R₂ volume := by
    have hi := integrable_of_indicator_bound (μ := volume.restrict R₂) hopen_sub.measurableSet
      hbase_ae (ae_restrict_of_forall_mem hR₂_meas fun p hp ↦
        hC p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)
    refine hi.congr (ae_restrict_of_forall_mem hR₂_meas fun p hp ↦ ?_)
    dsimp only [hfn]
    by_cases hlt : xFromQK ε p.1 p.2 < x'
    · have hmem : p ∈ R₂ ∩ {q : ℝ × ℝ | xFromQK ε q.1 q.2 < x'} := ⟨hp, hlt⟩
      rw [Set.indicator_of_mem hmem]
      simp only [hlt, ↓reduceIte]
    · have hnot : p ∉ R₂ ∩ {q : ℝ × ℝ | xFromQK ε q.1 q.2 < x'} := fun h ↦ hlt h.2
      rw [Set.indicator_of_notMem hnot]
      simp only [hlt, ↓reduceIte]
  have hab_le : a ≤ b := (lt_trans haa' (lt_trans ha'b' hb'b)).le
  have hpi_le : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [hstep2]
  rw [Measure.volume_eq_prod] at hfn_int ⊢
  rw [← setIntegral_prod_swap _ _ hfn]
  have hfn_swap_int : IntegrableOn (fun z : ℝ × ℝ ↦ hfn z.swap)
      (Set.Ioo a b ×ˢ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (volume.prod volume) := hfn_int.swap
  rw [setIntegral_prod _ hfn_swap_int]
  rw [intervalIntegral.integral_of_le hab_le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun K _ ↦ ?_
  rw [intervalIntegral.integral_of_le hpi_le, integral_Ioc_eq_integral_Ioo]
  rfl

private lemma continuousOn_deriv_Q_comp {ε : ℝ} (hε : 0 ≤ ε) {g : ℝ × ℝ → ℝ}
    (hg_cd : ContDiff ℝ ∞ g) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun q ↦ g (phaseFromActionAngle ε (q, p.2))) p.1)
      (Set.univ ×ˢ Set.Ioi 0) := by
  have hderiv_eq : Set.EqOn
      (fun p : ℝ × ℝ ↦ deriv (fun q ↦ g (phaseFromActionAngle ε (q, p.2))) p.1)
      (fun p : ℝ × ℝ ↦ fderiv ℝ g (phaseFromActionAngle ε p)
        (-vFromQK ε p.1 p.2 / frequency ε p.2,
          confiningPotentialDeriv ε (xFromQK ε p.1 p.2) / frequency ε p.2))
      (Set.univ ×ˢ Set.Ioi 0) := by
    intro ⟨Q, K⟩ hQK
    have hK : 0 < K := hQK.2
    have hp_deriv : HasDerivAt (fun q ↦ phaseFromActionAngle ε (q, K))
        (-vFromQK ε Q K / frequency ε K,
          confiningPotentialDeriv ε (xFromQK ε Q K) / frequency ε K) Q := by
      have hpair := (hasDerivAt_Q_xFromQK hε Q hK).prodMk (hasDerivAt_Q_vFromQK hε Q hK)
      have hfun : (fun q ↦ (xFromQK ε q K, vFromQK ε q K)) =
          fun q ↦ phaseFromActionAngle ε (q, K) :=
        funext fun q ↦ (phaseFromActionAngle_apply ε (q, K)).symm
      rwa [hfun] at hpair
    have hg_diff : DifferentiableAt ℝ g (phaseFromActionAngle ε (Q, K)) :=
      (hg_cd.differentiable (by simp)) _
    exact (hg_diff.hasFDerivAt.comp_hasDerivAt Q hp_deriv).deriv
  have hf_cont : Continuous (fderiv ℝ g) := hg_cd.continuous_fderiv (by simp)
  have hphase_cont : ContinuousOn (phaseFromActionAngle ε) (Set.univ ×ˢ Set.Ioi 0) :=
    (contDiffOn_phaseFromActionAngle hε (n := 0)).continuousOn
  have hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ vFromQK ε p.1 p.2) (Set.univ ×ˢ Set.Ioi 0) :=
    (contDiffOn_vFromQK hε (n := 0)).continuousOn
  have hx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ xFromQK ε p.1 p.2) (Set.univ ×ˢ Set.Ioi 0) :=
    (contDiffOn_xFromQK hε (n := 0)).continuousOn
  have hfreq_cont : ContinuousOn (fun p : ℝ × ℝ ↦ frequency ε p.2) (Set.univ ×ˢ Set.Ioi 0) :=
    (contDiffOn_frequency hε (n := 0)).continuousOn.comp
      (continuousOn_snd : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
      fun (p : ℝ × ℝ) (hp : p ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ)) ↦ hp.2
  have hfreq_ne : ∀ p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ), frequency ε p.2 ≠ 0 := fun p _ ↦
    (lt_of_lt_of_le zero_lt_one (one_le_frequency hε p.2)).ne'
  have hvec_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ (-vFromQK ε p.1 p.2 / frequency ε p.2,
        confiningPotentialDeriv ε (xFromQK ε p.1 p.2) / frequency ε p.2))
      (Set.univ ×ˢ Set.Ioi 0) := by
    have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ -vFromQK ε p.1 p.2 / frequency ε p.2)
        (Set.univ ×ˢ Set.Ioi 0) := hv_cont.neg.div hfreq_cont hfreq_ne
    have hphi_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦ confiningPotentialDeriv ε (xFromQK ε p.1 p.2))
        (Set.univ ×ˢ Set.Ioi 0) :=
      (contDiff_confiningPotentialDeriv ε (n := ∞)).continuous.comp_continuousOn hx_cont
    have hc2 : ContinuousOn
        (fun p : ℝ × ℝ ↦ confiningPotentialDeriv ε (xFromQK ε p.1 p.2) / frequency ε p.2)
        (Set.univ ×ˢ Set.Ioi 0) := hphi_cont.div hfreq_cont hfreq_ne
    exact hc1.prodMk hc2
  exact ((hf_cont.comp_continuousOn hphase_cont).clm_apply hvec_cont).congr hderiv_eq

private lemma integral_Q_symm_eq_double_Q {ε K x' : ℝ} (hε : 0 ≤ ε) (hK : 0 < K)
    {g : ℝ × ℝ → ℝ} (hg_cd : ContDiff ℝ ∞ g) :
    (∫ Q in (-Real.pi / 2)..(Real.pi / 2),
      if xFromQK ε Q K < x' then
        (frequency ε K)⁻¹ * vFromQK ε Q K * g (phaseFromActionAngle ε (Q, K))
      else 0) =
      ∫ Q in (0 : ℝ)..(Real.pi / 2),
        ∫ Q' in (-Real.pi / 2)..(Real.pi / 2),
          if xFromQK ε Q K < x' ∧ |Q'| < Q then
            (frequency ε K)⁻¹ * vFromQK ε Q K *
              deriv (fun q ↦ g (phaseFromActionAngle ε (q, K))) Q'
          else 0 := by
  let h : ℝ → ℝ := fun Q ↦
    if xFromQK ε Q K < x' then
      (frequency ε K)⁻¹ * vFromQK ε Q K * g (phaseFromActionAngle ε (Q, K))
    else 0
  have hx_cont : Continuous (fun q ↦ xFromQK ε q K) :=
    continuous_iff_continuousAt.mpr fun q ↦ (hasDerivAt_Q_xFromQK hε q hK).continuousAt
  have hv_cont : Continuous (fun q ↦ vFromQK ε q K) :=
    continuous_iff_continuousAt.mpr fun q ↦ (hasDerivAt_Q_vFromQK hε q hK).continuousAt
  have hbase_cont : Continuous
      (fun Q ↦ (frequency ε K)⁻¹ * vFromQK ε Q K * g (phaseFromActionAngle ε (Q, K))) := by
    have hphase_cont : Continuous (fun Q ↦ phaseFromActionAngle ε (Q, K)) :=
      (contDiffOn_phaseFromActionAngle hε (n := 0)).continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const) fun Q ↦ ⟨mem_univ Q, hK⟩
    exact (continuous_const.mul hv_cont).mul (hg_cd.continuous.comp hphase_cont)
  have hopen : IsOpen {Q : ℝ | xFromQK ε Q K < x'} := isOpen_Iio.preimage hx_cont
  have hmeas_h : Measurable h := Measurable.ite hopen.measurableSet hbase_cont.measurable
    measurable_const
  have hint_gen : ∀ {f₀ : ℝ → ℝ}, Measurable f₀ →
      (∀ u v : ℝ, ∃ C : ℝ, ∀ Q ∈ Set.Icc u v, ‖f₀ Q‖ ≤ C) →
      ∀ u v : ℝ, IntervalIntegrable f₀ volume u v := by
    intro f₀ hmeas hbd u v
    have h1 (p q : ℝ) : IntegrableOn f₀ (Set.Ioc p q) volume := by
      obtain ⟨C, hC⟩ := hbd p q
      have _ : IsFiniteMeasure (volume.restrict (Set.Ioc p q)) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono Ioc_subset_Icc_self) isCompact_Icc.measure_lt_top⟩
      exact Integrable.of_bound hmeas.aestronglyMeasurable C
        (ae_restrict_of_forall_mem measurableSet_Ioc fun Q hQ ↦ hC Q (Ioc_subset_Icc_self hQ))
    exact ⟨h1 u v, h1 v u⟩
  have hbd_h : ∀ u v : ℝ, ∃ C : ℝ, ∀ Q ∈ Set.Icc u v, ‖h Q‖ ≤ C := by
    intro u v
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := u) (b := v)).exists_bound_of_continuousOn
      hbase_cont.continuousOn
    refine ⟨max C 0, fun Q hQ ↦ ?_⟩
    dsimp only [h]
    by_cases hlt : xFromQK ε Q K < x'
    · simp only [hlt, ↓reduceIte]
      exact (hC Q hQ).trans (le_max_left _ _)
    · simp only [hlt, ↓reduceIte, norm_zero]
      exact le_max_right _ _
  have hint_h : ∀ u v : ℝ, IntervalIntegrable h volume u v := hint_gen hmeas_h hbd_h
  have hint_h_neg : ∀ u v : ℝ, IntervalIntegrable (fun Q ↦ h (-Q)) volume u v := by
    refine hint_gen (hmeas_h.comp measurable_neg) fun u v ↦ ?_
    obtain ⟨C, hC⟩ := hbd_h (-v) (-u)
    exact ⟨C, fun Q hQ ↦ hC (-Q) ⟨by linarith [hQ.2], by linarith [hQ.1]⟩⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_h (-Real.pi / 2) 0) (hint_h 0 (Real.pi / 2))
  have hneg : ∫ Q in (-Real.pi / 2)..0, h Q = ∫ Q in (0 : ℝ)..(Real.pi / 2), h (-Q) := by
    have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi / 2) h
    simp [neg_div, hc]
  have hsum : (∫ Q in (0 : ℝ)..(Real.pi / 2), h (-Q)) + ∫ Q in (0 : ℝ)..(Real.pi / 2), h Q =
      ∫ Q in (0 : ℝ)..(Real.pi / 2), (h (-Q) + h Q) :=
    (intervalIntegral.integral_add (hint_h_neg 0 (Real.pi / 2)) (hint_h 0 (Real.pi / 2))).symm
  let G : ℝ → ℝ := fun q ↦ g (phaseFromActionAngle ε (q, K))
  have hG_cd : ContDiff ℝ ∞ G := by
    have hsub : ContDiffOn ℝ ∞ G Set.univ :=
      hg_cd.comp_contDiffOn ((contDiffOn_phaseFromActionAngle hε).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun q _ ↦ ⟨mem_univ q, hK⟩)
    exact contDiffOn_univ.mp hsub
  have hG_deriv_cont : Continuous (deriv G) := hG_cd.continuous_deriv (by simp)
  rw [← hsplit, hneg, hsum]
  have hpi_nonneg : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  rw [intervalIntegral.integral_of_le hpi_nonneg]
  refine (setIntegral_congr_fun measurableSet_Ioc fun Q hQ ↦ ?_).trans
    (intervalIntegral.integral_of_le hpi_nonneg).symm
  dsimp only [h]
  rw [xFromQK_neg hε Q hK, vFromQK_neg hε Q hK]
  by_cases hlt : xFromQK ε Q K < x'
  · have hlhs : (if xFromQK ε Q K < x' then
          (frequency ε K)⁻¹ * -vFromQK ε Q K * G (-Q) else 0) +
        (if xFromQK ε Q K < x' then
          (frequency ε K)⁻¹ * vFromQK ε Q K * G Q else 0) =
        ((frequency ε K)⁻¹ * vFromQK ε Q K) * (G Q - G (-Q)) := by
      split_ifs; ring
    have hftc : G Q - G (-Q) = ∫ Q' in (-Q)..Q, deriv G Q' := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G) (fun q _ ↦ ?_)
        (hG_deriv_cont.intervalIntegrable (-Q) Q)).symm
      exact (hG_cd.differentiable (by simp) q).hasDerivAt
    have hinter : Set.Ioc (-Real.pi / 2) (Real.pi / 2) ∩ Set.Ioo (-Q) Q = Set.Ioo (-Q) Q := by
      refine Set.inter_eq_right.mpr fun Q' hQ' ↦ ⟨?_, ?_⟩
      · have h1 : -Real.pi / 2 ≤ -Q := by linarith [hQ.2]
        exact lt_of_le_of_lt h1 hQ'.1
      · exact (lt_of_lt_of_le hQ'.2 hQ.2).le
    have hinner : ∫ Q' in (-Real.pi / 2)..(Real.pi / 2),
        (if |Q'| < Q then deriv G Q' else 0) = G Q - G (-Q) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      have hind : Set.EqOn
          (fun Q' ↦ if |Q'| < Q then deriv G Q' else 0)
          ((Set.Ioo (-Q) Q).indicator (deriv G))
          (Set.Ioc (-Real.pi / 2) (Real.pi / 2)) := by
        intro Q' _
        dsimp only
        by_cases hq' : |Q'| < Q
        · rw [Set.indicator_of_mem (s := Set.Ioo (-Q) Q) (abs_lt.mp hq')]
          split_ifs; rfl
        · rw [Set.indicator_of_notMem (s := Set.Ioo (-Q) Q) (fun hmem ↦ hq' (abs_lt.mpr hmem))]
          split_ifs; rfl
      rw [setIntegral_congr_fun measurableSet_Ioc hind, setIntegral_indicator measurableSet_Ioo,
        hinter, integral_Ioc_eq_integral_Ioo.symm,
        ← intervalIntegral.integral_of_le (by linarith [hQ.1] : -Q ≤ Q), hftc]
    have hrhs : ((frequency ε K)⁻¹ * vFromQK ε Q K) * (G Q - G (-Q)) =
        ∫ Q' in (-Real.pi / 2)..(Real.pi / 2),
          if xFromQK ε Q K < x' ∧ |Q'| < Q then
            (frequency ε K)⁻¹ * vFromQK ε Q K * deriv G Q'
          else 0 := by
      rw [← hinner, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun Q' _ ↦ ?_
      split_ifs with h1 h2 h2
      · ring
      · exact absurd ⟨hlt, h1⟩ h2
      · exact absurd h2.2 h1
      · simp
    exact hlhs.trans hrhs
  · have hlhs : (if xFromQK ε Q K < x' then
          (frequency ε K)⁻¹ * -vFromQK ε Q K * G (-Q) else 0) +
        (if xFromQK ε Q K < x' then
          (frequency ε K)⁻¹ * vFromQK ε Q K * G Q else 0) = 0 := by
      split_ifs; ring
    have hzero : ∫ Q' in (-Real.pi / 2)..(Real.pi / 2),
        (if xFromQK ε Q K < x' ∧ |Q'| < Q then
          (frequency ε K)⁻¹ * vFromQK ε Q K * deriv G Q'
        else 0) = 0 := by
      refine (intervalIntegral.integral_congr fun Q' _ ↦ ?_).trans intervalIntegral.integral_zero
      split_ifs with hc
      · exact absurd hc.1 hlt
      · rfl
    exact hlhs.trans hzero.symm

private lemma swap_inner_QQ'_integral {ε K x' : ℝ} (hε : 0 ≤ ε) (hK : 0 < K)
    {g : ℝ × ℝ → ℝ} (hg_cd : ContDiff ℝ ∞ g) :
    ∫ Q in (0 : ℝ)..(Real.pi / 2),
      ∫ Q' in (-Real.pi / 2)..(Real.pi / 2),
        (if xFromQK ε Q K < x' ∧ |Q'| < Q then
          (frequency ε K)⁻¹ * vFromQK ε Q K *
            deriv (fun q ↦ g (phaseFromActionAngle ε (q, K))) Q'
        else 0) =
    ∫ Q' in (-Real.pi / 2)..(Real.pi / 2),
      ∫ Q in (0 : ℝ)..(Real.pi / 2),
        (if xFromQK ε Q K < x' ∧ |Q'| < Q then
          (frequency ε K)⁻¹ * vFromQK ε Q K *
            deriv (fun q ↦ g (phaseFromActionAngle ε (q, K))) Q'
        else 0) := by
  have hpi_le : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hpi_nonneg : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  let box : Set (ℝ × ℝ) := Set.uIoc 0 (Real.pi / 2) ×ˢ Set.uIoc (-Real.pi / 2) (Real.pi / 2)
  have hbox_meas : MeasurableSet box := measurableSet_uIoc.prod measurableSet_uIoc
  have _ : IsFiniteMeasure (volume.restrict box) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt
      (measure_mono (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
      (isCompact_uIcc.prod isCompact_uIcc).measure_lt_top⟩
  let w : ℝ × ℝ → ℝ := fun p ↦
    (frequency ε K)⁻¹ * vFromQK ε p.1 K *
      deriv (fun q ↦ g (phaseFromActionAngle ε (q, K))) p.2
  have hw_cont : Continuous w := by
    have hv_cont : Continuous (fun q ↦ vFromQK ε q K) :=
      continuous_iff_continuousAt.mpr fun q ↦ (hasDerivAt_Q_vFromQK hε q hK).continuousAt
    have hG_cd : ContDiff ℝ ∞ (fun q ↦ g (phaseFromActionAngle ε (q, K))) := by
      have hsub : ContDiffOn ℝ ∞ (fun q ↦ g (phaseFromActionAngle ε (q, K))) Set.univ :=
        hg_cd.comp_contDiffOn ((contDiffOn_phaseFromActionAngle hε).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn fun q _ ↦ ⟨mem_univ q, hK⟩)
      exact contDiffOn_univ.mp hsub
    have hd_cont : Continuous (deriv fun q ↦ g (phaseFromActionAngle ε (q, K))) :=
      hG_cd.continuous_deriv (by simp)
    exact (continuous_const.mul (hv_cont.comp continuous_fst)).mul (hd_cont.comp continuous_snd)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hw_cont.continuousOn : ContinuousOn w
      (Set.Icc 0 (Real.pi / 2) ×ˢ Set.Icc (-Real.pi / 2) (Real.pi / 2)))
  have hx_cont : Continuous (fun p : ℝ × ℝ ↦ xFromQK ε p.1 K) :=
    (continuous_iff_continuousAt.mpr fun q ↦
      (hasDerivAt_Q_xFromQK hε q hK).continuousAt).comp continuous_fst
  have hcond_meas : MeasurableSet {p : ℝ × ℝ | xFromQK ε p.1 K < x' ∧ |p.2| < p.1} :=
    (isOpen_Iio.preimage hx_cont).measurableSet.inter
      (isOpen_lt continuous_snd.abs continuous_fst).measurableSet
  have hsub_icc : box ⊆ Set.Icc 0 (Real.pi / 2) ×ˢ Set.Icc (-Real.pi / 2) (Real.pi / 2) :=
    Set.prod_mono (by rw [uIoc_of_le hpi_nonneg]; exact Ioc_subset_Icc_self)
      (by rw [uIoc_of_le hpi_le]; exact Ioc_subset_Icc_self)
  have hint : IntegrableOn
      (Function.uncurry fun Q Q' ↦
        if xFromQK ε Q K < x' ∧ |Q'| < Q then w (Q, Q') else 0) box := by
    have hi := integrable_of_indicator_bound (μ := volume.restrict box) hcond_meas
      hw_cont.aestronglyMeasurable
      (ae_restrict_of_forall_mem hbox_meas fun p hp ↦ hC p (hsub_icc hp))
    refine hi.congr (ae_restrict_of_forall_mem hbox_meas fun p _ ↦ ?_)
    dsimp only [Function.uncurry_def]
    by_cases hcond : xFromQK ε p.1 K < x' ∧ |p.2| < p.1
    · rw [Set.indicator_of_mem (s := {p : ℝ × ℝ | xFromQK ε p.1 K < x' ∧ |p.2| < p.1}) hcond]
      split_ifs; rfl
    · rw [Set.indicator_of_notMem (s := {p : ℝ × ℝ | xFromQK ε p.1 K < x' ∧ |p.2| < p.1}) hcond]
      split_ifs; rfl
  exact intervalIntegral_intervalIntegral_swap hint

private lemma eval_inner_Q_integral {ε K x' Q' : ℝ} (hε : 0 ≤ ε) (hK : 0 < K) (hx' : 0 < x')
    (hQ' : Q' ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)) {g : ℝ × ℝ → ℝ} :
    (∫ Q in (0 : ℝ)..(Real.pi / 2),
      if xFromQK ε Q K < x' ∧ |Q'| < Q then
        (frequency ε K)⁻¹ * vFromQK ε Q K *
          deriv (fun q ↦ g (phaseFromActionAngle ε (q, K))) Q'
      else 0) =
      min x' (xFromQK ε |Q'| K) *
        deriv (fun q ↦ g (phaseFromActionAngle ε (q, K))) Q' := by
  have hpi_nonneg : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  let dG : ℝ := deriv (fun q ↦ g (phaseFromActionAngle ε (q, K))) Q'
  have hpull : (∫ Q in (0 : ℝ)..(Real.pi / 2),
      if xFromQK ε Q K < x' ∧ |Q'| < Q then
        (frequency ε K)⁻¹ * vFromQK ε Q K * dG else 0) =
      (∫ Q in (0 : ℝ)..(Real.pi / 2),
        if xFromQK ε Q K < x' ∧ |Q'| < Q then (frequency ε K)⁻¹ * vFromQK ε Q K else 0) * dG := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun Q _ ↦ ?_
    split_ifs <;> ring
  change (∫ Q in (0 : ℝ)..(Real.pi / 2),
      if xFromQK ε Q K < x' ∧ |Q'| < Q then
        (frequency ε K)⁻¹ * vFromQK ε Q K * dG else 0) =
    min x' (xFromQK ε |Q'| K) * dG
  rw [hpull]
  congr 1
  by_cases hQ'_oo : Q' ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)
  · have hq₀_lt : |Q'| < Real.pi / 2 := abs_lt.mpr ⟨by linarith [hQ'_oo.1], hQ'_oo.2⟩
    have hq₀_nonneg : 0 ≤ |Q'| := abs_nonneg Q'
    have hind_eq : Set.EqOn
        (fun Q ↦ if xFromQK ε Q K < x' ∧ |Q'| < Q then
          (frequency ε K)⁻¹ * vFromQK ε Q K else 0)
        ((Set.Ioc |Q'| (Real.pi / 2)).indicator
          (fun Q ↦ if xFromQK ε Q K < x' then (frequency ε K)⁻¹ * vFromQK ε Q K else 0))
        (Set.Ioc 0 (Real.pi / 2)) := by
      intro Q hQ
      dsimp only
      by_cases hqQ : |Q'| < Q
      · have hmem : Q ∈ Set.Ioc |Q'| (Real.pi / 2) := ⟨hqQ, hQ.2⟩
        rw [Set.indicator_of_mem hmem]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd h1.1 h2
        · exact absurd ⟨h2, hqQ⟩ h1
        · rfl
      · have hnot : Q ∉ Set.Ioc |Q'| (Real.pi / 2) := fun h ↦ hqQ h.1
        rw [Set.indicator_of_notMem hnot]
        split_ifs with h1
        · exact absurd h1.2 hqQ
        · rfl
    have hinter : Set.Ioc 0 (Real.pi / 2) ∩ Set.Ioc |Q'| (Real.pi / 2) =
        Set.Ioc |Q'| (Real.pi / 2) :=
      Set.inter_eq_right.mpr fun Q hQ ↦ ⟨lt_of_le_of_lt hq₀_nonneg hQ.1, hQ.2⟩
    rw [intervalIntegral.integral_of_le hpi_nonneg,
      setIntegral_congr_fun measurableSet_Ioc hind_eq,
      setIntegral_indicator measurableSet_Ioc, hinter,
      ← intervalIntegral.integral_of_le hq₀_lt.le]
    exact integral_Q_if_xFromQK_lt_eq_min hε hK hx' hQ'_oo
  · have habs_eq : |Q'| = Real.pi / 2 := by
      have hlt_or : Q' = -Real.pi / 2 ∨ Q' = Real.pi / 2 := by
        rcases eq_or_lt_of_le hQ'.1 with h1 | h1
        · exact Or.inl h1.symm
        · rcases eq_or_lt_of_le hQ'.2 with h2 | h2
          · exact Or.inr h2
          · exact absurd ⟨h1, h2⟩ hQ'_oo
      rcases hlt_or with rfl | rfl
      · rw [neg_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
      · rw [abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
    have hzero_int : (∫ Q in (0 : ℝ)..(Real.pi / 2),
        if xFromQK ε Q K < x' ∧ |Q'| < Q then
          (frequency ε K)⁻¹ * vFromQK ε Q K else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hpi_nonneg]
      refine setIntegral_eq_zero_of_forall_eq_zero fun Q hQ ↦ ?_
      have hnot : ¬ |Q'| < Q := by linarith [habs_eq, hQ.2]
      split_ifs with hc
      · exact absurd hc.2 hnot
      · rfl
    rw [hzero_int, habs_eq, xFromQK_pi_div_two hε hK, min_eq_right hx'.le]

/-- Exact action-angle Fubini reduction for Proposition 5.7: for $\varepsilon \ge 0$,
$0 < a < a' < b' < b$, $x' > 0$, and smooth $g : \mathbb{R}^2 \to \mathbb{R}$ vanishing outside
$\{a' \le H_\varepsilon(y, v) \le b'\}$,
$$\int_0^{x'}\!\int_{\mathbb{R}} v g(y, v)\,dv\,dy =
  \int_{-\pi/2}^{\pi/2}\!\int_a^b \min\bigl(x', x_\varepsilon(|Q'|, K)\bigr)\,
    \partial_Q \bigl(g \circ \Psi_\varepsilon\bigr)(Q', K)\,dK\,dQ'.$$ -/
theorem integral_vel_mul_eq_actionAngle_min {ε a a' b' b x' : ℝ}
    (hε : 0 ≤ ε) (ha : 0 < a) (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    (hx' : 0 < x') {g : ℝ × ℝ → ℝ} (hg_cd : ContDiff ℝ ∞ g)
    (hg_supp : ∀ y v : ℝ, hamiltonian ε y v ∉ Set.Icc a' b' → g (y, v) = 0) :
    ∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * g (y, v) =
      ∫ Q' in (-Real.pi / 2)..(Real.pi / 2),
        ∫ K in a..b,
          min x' (xFromQK ε |Q'| K) *
            deriv (fun q ↦ g (phaseFromActionAngle ε (q, K))) Q' := by
  have hab : a < b := lt_trans haa' (lt_trans ha'b' hb'b)
  have hpi_le : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  let Φ : ℝ → ℝ → ℝ → ℝ := fun K Q Q' ↦
    if xFromQK ε Q K < x' ∧ |Q'| < Q then
      (frequency ε K)⁻¹ * vFromQK ε Q K *
        deriv (fun q ↦ g (phaseFromActionAngle ε (q, K))) Q'
    else 0
  have hiter := integral_vel_mul_eq_actionAngle_iterated hε ha haa' ha'b' hb'b hx' hg_cd hg_supp
  have hsymm : ∫ K in a..b, ∫ Q in (-Real.pi / 2)..(Real.pi / 2),
      (if xFromQK ε Q K < x' then
        (frequency ε K)⁻¹ * vFromQK ε Q K * g (phaseFromActionAngle ε (Q, K))
      else 0) =
      ∫ K in a..b, ∫ Q in (0 : ℝ)..(Real.pi / 2),
        ∫ Q' in (-Real.pi / 2)..(Real.pi / 2), Φ K Q Q' := by
    refine intervalIntegral.integral_congr fun K hK ↦ ?_
    rw [uIcc_of_le hab.le] at hK
    exact integral_Q_symm_eq_double_Q hε (lt_of_lt_of_le ha hK.1) hg_cd
  have hswap1 : ∫ K in a..b, ∫ Q in (0 : ℝ)..(Real.pi / 2),
      ∫ Q' in (-Real.pi / 2)..(Real.pi / 2), Φ K Q Q' =
      ∫ K in a..b, ∫ Q' in (-Real.pi / 2)..(Real.pi / 2),
        ∫ Q in (0 : ℝ)..(Real.pi / 2), Φ K Q Q' := by
    refine intervalIntegral.integral_congr fun K hK ↦ ?_
    rw [uIcc_of_le hab.le] at hK
    exact swap_inner_QQ'_integral hε (lt_of_lt_of_le ha hK.1) hg_cd
  have hderiv_cont := continuousOn_deriv_Q_comp hε hg_cd
  have hrhs_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ min x' (xFromQK ε |p.2| p.1) *
        deriv (fun q ↦ g (phaseFromActionAngle ε (q, p.1))) p.2)
      (Set.Icc a b ×ˢ Set.Icc (-Real.pi / 2) (Real.pi / 2)) := by
    have hsub1 : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (-Real.pi / 2) (Real.pi / 2), 0 < p.1 :=
      fun _ hp ↦ lt_of_lt_of_le ha hp.1.1
    have hx_base : ContinuousOn (fun p : ℝ × ℝ ↦ xFromQK ε p.1 p.2)
        (Set.univ ×ˢ Set.Ioi 0) :=
      (contDiffOn_xFromQK hε (n := 0)).continuousOn
    have hx_map : ContinuousOn (fun p : ℝ × ℝ ↦ (|p.2|, p.1))
        (Set.Icc a b ×ˢ Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
      (continuous_snd.abs.prodMk continuous_fst).continuousOn
    have hx_comp_raw := hx_base.comp hx_map fun p hp ↦ ⟨mem_univ _, hsub1 p hp⟩
    have hx_comp : ContinuousOn (fun p : ℝ × ℝ ↦ xFromQK ε |p.2| p.1)
        (Set.Icc a b ×ˢ Set.Icc (-Real.pi / 2) (Real.pi / 2)) := by
      simpa [Function.comp_def] using hx_comp_raw
    have hd_comp_raw := hderiv_cont.comp
      (continuous_swap : Continuous (Prod.swap : ℝ × ℝ → ℝ × ℝ)).continuousOn
      fun p hp ↦ ⟨mem_univ _, hsub1 p hp⟩
    have hd_comp : ContinuousOn
        (fun p : ℝ × ℝ ↦ deriv (fun q ↦ g (phaseFromActionAngle ε (q, p.1))) p.2)
        (Set.Icc a b ×ˢ Set.Icc (-Real.pi / 2) (Real.pi / 2)) := by
      simpa [Function.comp_def, Prod.swap] using hd_comp_raw
    have hmin_cont : ContinuousOn (fun p : ℝ × ℝ ↦ min x' (xFromQK ε |p.2| p.1))
        (Set.Icc a b ×ˢ Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
      continuous_min.comp_continuousOn (continuousOn_const.prodMk hx_comp)
    exact hmin_cont.mul hd_comp
  have hint_swap2 : IntegrableOn
      (Function.uncurry fun K Q' ↦ ∫ Q in (0 : ℝ)..(Real.pi / 2), Φ K Q Q')
      (Set.uIoc a b ×ˢ Set.uIoc (-Real.pi / 2) (Real.pi / 2)) := by
    have hrhs_int : IntegrableOn
        (fun p : ℝ × ℝ ↦ min x' (xFromQK ε |p.2| p.1) *
          deriv (fun q ↦ g (phaseFromActionAngle ε (q, p.1))) p.2)
        (Set.uIoc a b ×ˢ Set.uIoc (-Real.pi / 2) (Real.pi / 2)) :=
      (hrhs_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono (by rw [uIoc_of_le hab.le]; exact Ioc_subset_Icc_self)
          (by rw [uIoc_of_le hpi_le]; exact Ioc_subset_Icc_self))
    refine hrhs_int.congr_fun (fun p hp ↦ ?_) (measurableSet_uIoc.prod measurableSet_uIoc)
    rw [uIoc_of_le hab.le] at hp
    rw [uIoc_of_le hpi_le] at hp
    exact (eval_inner_Q_integral hε (lt_trans ha hp.1.1) hx'
      (Ioc_subset_Icc_self hp.2)).symm
  have hswap2 := intervalIntegral_intervalIntegral_swap hint_swap2
  rw [hiter, hsymm, hswap1, hswap2]
  refine intervalIntegral.integral_congr fun Q' hQ' ↦ ?_
  rw [uIcc_of_le hpi_le] at hQ'
  refine intervalIntegral.integral_congr fun K hK ↦ ?_
  rw [uIcc_of_le hab.le] at hK
  exact eval_inner_Q_integral hε (lt_of_lt_of_le ha hK.1) hx' hQ'

end BulkReduction

end Papers.arxiv_2109_12402
