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
public import Papers.arxiv_2109_12402.BulkEstimate
public import Papers.arxiv_2109_12402.BulkReduction
public import Papers.arxiv_2109_12402.TransportFlow

/-!
# Bulk Integral Decay Estimate

Formalization of the phase-space parity identity and the full $O((1 + t^2)^{-1})$ decay estimate
for the bulk velocity-weighted spatial integral
$\int_0^{x'}\!\int_{\mathbb{R}} v f(t, y, v)\,dv\,dy$ (Proposition 5.7) from
Sanchit Chaturvedi and Jonathan Luk, *Phase mixing for solutions to 1D transport equation in a
confining potential* (`arXiv:2109.12402v2`,
`Glassey.VP.210924.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_12402.integral_vel_mul_neg_x_eq_neg_parity`: phase-space parity identity
  relating $\int_0^{x'}\!\int_{\mathbb{R}} v f(t, y, v)\,dv\,dy$ to the integral over
  $[0, -x']$ for $(y, v) \mapsto f(t, -y, -v)$.
- `Papers.arxiv_2109_12402.prop_bulk_term`: $O((1 + t^2)^{-1})$ decay estimate for
  $\left|\int_0^{x'}\!\int_{\mathbb{R}} v f(t, y, v)\,dv\,dy\right|$ uniformly in $t, x' \in
  \mathbb{R}$ for smooth linear transport solutions with initial support in
  `energyShell ε cₛ` when $\varepsilon \in (0, \varepsilon_0]$.

## Source correspondence

- `Glassey.VP.210924.tex`:
  - Section 5.2, Proposition 5.7 (lines 630–693):
    `Papers.arxiv_2109_12402.integral_vel_mul_neg_x_eq_neg_parity`,
    `Papers.arxiv_2109_12402.prop_bulk_term`.

## Formalization Notes

- **Missing absolute value bars and implicit $x' > 0$ assumption (`Glassey.VP.210924.tex`,
  lines 632 and 638–663)**: The displayed statement on line 632 omits the absolute value bars
  around $\int_0^{x'}\!\int_{\mathbb{R}} v f(t, y, v)\,dv\,dy$. Moreover, the coordinate
  reduction in the proof (lines 638–663) assumes $x' > 0$; the case $x' = 0$ vanishes trivially
  and $x' < 0$ reduces to $-x' > 0$ via phase-space parity $(y, v) \mapsto (-y, -v)$
  (`Papers.arxiv_2109_12402.integral_vel_mul_neg_x_eq_neg_parity`).
- **Missing square root in the cutoff angle and energy threshold (`Glassey.VP.210924.tex`,
  lines 652 and 663)**: Lines 652 and 663 write $\arccos(\Phi(x') / H)$ and
  $\arccos(\Phi(x') / \mathfrak{H}_{Q'})$ instead of $\arccos(\sqrt{\Phi_\varepsilon(x') / H})$
  and $\arccos(\sqrt{\Phi_\varepsilon(x') / \mathfrak{H}_{Q'}})$, since
  $\Phi_\varepsilon(x) = H \cos^2 \chi$ (`Papers.arxiv_2109_12402.confiningPotential_xFromChiH`).
  In addition, inverting $H \mapsto x_\varepsilon(|Q'|, H)$ to obtain $\mathfrak{H}_{Q'}$ uses
  small-$\varepsilon$ energy monotonicity
  (`Papers.arxiv_2109_12402.strictMonoOn_K_xFromQK_of_small_eps`).
- **Omitted interior boundary jump on the second integration by parts (`Glassey.VP.210924.tex`,
  line 686)**: After the first integration by parts in $K$ across the transition energy
  $K = \mathfrak{H}_{Q'}$, the first-step boundary terms cancel because
  $\mathfrak{Q}_{\mathfrak{H}_{Q'}} = |Q'|$. Line 686 claims that there is no boundary term on
  the second integration by parts in $K$, overlooking the nonzero jump in the $K$-derivative of
  $\min(x', x_\varepsilon(|Q'|, K))$ at $K = \mathfrak{H}_{Q'}$; this interior boundary
  contribution carries the $t^{-2}$ factor and multiplies $\bar{g}$ rather than
  $\partial_Q \bar{g}$, so the $O((1 + t^2)^{-1})$ bound still holds.
- **Missing $t^{-2}$ decay factor and absolute value bars in the $T_1 + T_2$ estimate
  (`Glassey.VP.210924.tex`, line 689)**: Line 689 writes
  $T_1 + T_2 \lesssim \sum_{\ell \le 2} \sup_K \|Y^\ell \bar{g}\|_{L^2_Q}$, omitting both the
  $t^{-2}$ prefactor from the two substitutions $\partial_Q = (t c'(K))^{-1}(Y + \partial_K)$
  and the absolute value bars around $T_1 + T_2$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Papers.arxiv_2109_12402

/-! ### 1. Phase-Space Parity Identity -/

/-- Phase-space parity identity for the velocity-weighted integral: substituting
$(y, v) \mapsto (-y, -v)$ transforms $\int_0^{x'}\!\int_{\mathbb{R}} v f(t, y, v)\,dv\,dy$ into
$\int_0^{-x'}\!\int_{\mathbb{R}} v f(t, -y, -v)\,dv\,dy$. -/
theorem integral_vel_mul_neg_x_eq_neg_parity (f : ℝ → ℝ × ℝ → ℝ) (t x' : ℝ) :
    ∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * f t (y, v) =
      ∫ y in (0 : ℝ)..(-x'), ∫ v : ℝ, v * f t (-y, -v) := by
  have hv_neg : ∀ y : ℝ,
      (∫ v : ℝ, v * f t (-y, v)) = -∫ v : ℝ, v * f t (-y, -v) := fun y ↦ by
    calc ∫ v : ℝ, v * f t (-y, v)
        = ∫ v : ℝ, (-v) * f t (-y, -v) :=
          (MeasureTheory.integral_neg_eq_self (fun v ↦ v * f t (-y, v)) volume).symm
      _ = ∫ v : ℝ, -(v * f t (-y, -v)) := by
          congr 1
          ext v
          ring
      _ = -∫ v : ℝ, v * f t (-y, -v) := MeasureTheory.integral_neg _
  have hcomp := intervalIntegral.integral_comp_neg (a := -x') (b := (0 : ℝ))
    (fun y ↦ ∫ v : ℝ, v * f t (y, v))
  simp only [neg_zero, neg_neg] at hcomp
  rw [← hcomp]
  have hcongr : ∫ y in (-x')..0, ∫ v : ℝ, v * f t (-y, v) =
      ∫ y in (-x')..0, -(∫ v : ℝ, v * f t (-y, -v)) :=
    intervalIntegral.integral_congr fun y _ ↦ hv_neg y
  rw [hcongr, intervalIntegral.integral_neg, ← intervalIntegral.integral_symm (-x') 0]

/-! ### 2. Bulk Decay Estimate (Proposition 5.7) -/

private lemma abs_integral_vel_mul_of_abs_le_one {ε cₛ : ℝ} (hε : 0 ≤ ε) (hc : 0 < cₛ)
    {f₀ : ℝ × ℝ → ℝ} (hf₀_cd : ContDiff ℝ ∞ f₀) (hf₀_supp : tsupport f₀ ⊆ energyShell ε cₛ)
    {f : ℝ → ℝ × ℝ → ℝ} (hf_sol : IsLinearTransportSolution ε f) (hf_init : f 0 = f₀)
    {t : ℝ} (ht : |t| ≤ 1) (x' : ℝ) :
    |∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * f t (y, v)| ≤
      (2 * (4 * (2 * cₛ⁻¹) * Real.sqrt (2 * cₛ⁻¹))) * (1 + t ^ 2)⁻¹ * c2SupNorm f₀ := by
  have hf₀_cs : HasCompactSupport f₀ :=
    (isCompact_energyShell hε hc).of_isClosed_subset (isClosed_tsupport f₀) hf₀_supp
  have hft_supp : tsupport (f t) ⊆ energyShell ε cₛ :=
    tsupport_isLinearTransportSolution_subset hε hf_sol (hf_init ▸ hf₀_supp) t
  have hft_bd : ∀ p : ℝ × ℝ, |f t p| ≤ c2SupNorm f₀ := fun p ↦ by
    rw [isLinearTransportSolution_eq_transportSolution hε hf_sol t p, transportSolution_apply,
      hf_init, ← partialDerivXY_zero_zero f₀]
    exact abs_le_c2SupNorm hf₀_cs hf₀_cd (by norm_num) (characteristicFlow ε t p)
  have hbox := abs_integral_vel_mul_le_of_energyShell hε hc hft_supp
    (c2SupNorm_nonneg f₀) hft_bd x'
  have ht_sq : t ^ 2 ≤ 1 := by
    rw [← sq_abs t]
    nlinarith [ht, abs_nonneg t]
  have hinv : (1 : ℝ) ≤ 2 * (1 + t ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    linarith
  have hC_box_nonneg : 0 ≤ 4 * (2 * cₛ⁻¹) * Real.sqrt (2 * cₛ⁻¹) := by positivity
  have hsup_nonneg : 0 ≤ c2SupNorm f₀ := c2SupNorm_nonneg f₀
  calc |∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * f t (y, v)|
      ≤ 4 * (2 * cₛ⁻¹) * Real.sqrt (2 * cₛ⁻¹) * 1 * c2SupNorm f₀ := by
        simpa only [mul_one] using hbox
    _ ≤ 4 * (2 * cₛ⁻¹) * Real.sqrt (2 * cₛ⁻¹) * (2 * (1 + t ^ 2)⁻¹) * c2SupNorm f₀ := by
        gcongr
    _ = (2 * (4 * (2 * cₛ⁻¹) * Real.sqrt (2 * cₛ⁻¹))) * (1 + t ^ 2)⁻¹ * c2SupNorm f₀ := by
        ring

private lemma abs_integral_vel_mul_pos_x_of_one_lt {ε cₛ a a' b' b C₁ C_inf : ℝ}
    (hε : 0 < ε) (hc : 0 < cₛ) (ha : 0 < a) (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    (hIcc_sub : Set.Icc cₛ cₛ⁻¹ ⊆ Set.Icc a' b')
    (ha_eq : a = cₛ / 2) (hb_eq : b = 2 * cₛ⁻¹)
    (hC_inf_pos : 0 < C_inf)
    (hC₁ : ∀ {x' a' b' : ℝ}, 0 < x' → a < a' → a' < b' → b' < b →
      ∀ {F : ℝ → ℝ → ℝ → ℝ},
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)
          (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) →
        (∀ t K, K ∈ Set.Ioi 0 → Function.Periodic (fun Q ↦ F t Q K) (2 * Real.pi)) →
        (∀ t Q K, K ∈ Set.Ioi 0 → K ∉ Set.Icc a' b' → F t Q K = 0) →
        ∀ {B : ℝ}, 0 ≤ B →
          (∀ ℓ ≤ 2, ∀ t Q K, K ∈ Set.Icc a b →
            |((commutingField (deriv (frequency ε)))^[ℓ] F) t Q K| ≤ B) →
          ∀ {t : ℝ}, 1 ≤ |t| →
            |∫ Q' in (-Real.pi / 2)..(Real.pi / 2),
              ∫ K in a..b, min x' (xFromQK ε |Q'| K) * deriv (fun q ↦ F t q K) Q'| ≤
              C₁ * (1 + t ^ 2)⁻¹ * B)
    (hC_inf : ∀ {f₀ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f₀ →
      tsupport f₀ ⊆ energyShell ε cₛ →
      ∀ {f : ℝ → ℝ × ℝ → ℝ}, IsLinearTransportSolution ε f → f 0 = f₀ →
        ∀ ℓ ≤ 2, ∀ t Q : ℝ, ∀ K ∈ Set.Icc (cₛ / 2) (2 * cₛ⁻¹),
          |((commutingField (deriv (frequency ε)))^[ℓ] (actionAnglePullback ε f)) t Q K| ≤
            C_inf * c2SupNorm f₀)
    {f₀ : ℝ × ℝ → ℝ} (hf₀_cd : ContDiff ℝ ∞ f₀) (hf₀_supp : tsupport f₀ ⊆ energyShell ε cₛ)
    {f : ℝ → ℝ × ℝ → ℝ} (hf_sol : IsLinearTransportSolution ε f) (hf_init : f 0 = f₀)
    {t x' : ℝ} (ht : 1 < |t|) (hx' : 0 < x') :
    |∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * f t (y, v)| ≤
      (C₁ * C_inf) * (1 + t ^ 2)⁻¹ * c2SupNorm f₀ := by
  have hft_cd : ContDiff ℝ ∞ (f t) :=
    hf_sol.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hft_supp : ∀ y v : ℝ, hamiltonian ε y v ∉ Set.Icc a' b' → f t (y, v) = 0 := by
    intro y v hnot
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot ?_
    have hes := tsupport_isLinearTransportSolution_subset hε.le hf_sol (hf_init ▸ hf₀_supp) t hmem
    exact hIcc_sub ((mem_energyShell_iff ε cₛ (y, v)).mp hes)
  have hred := integral_vel_mul_eq_actionAngle_min hε.le ha haa' ha'b' hb'b hx' hft_cd hft_supp
  have hpull_eq :
      (∫ Q' in (-Real.pi / 2)..(Real.pi / 2),
        ∫ K in a..b, min x' (xFromQK ε |Q'| K) *
          deriv (fun q ↦ f t (phaseFromActionAngle ε (q, K))) Q') =
      ∫ Q' in (-Real.pi / 2)..(Real.pi / 2),
        ∫ K in a..b, min x' (xFromQK ε |Q'| K) *
          deriv (fun q ↦ actionAnglePullback ε f t q K) Q' := by
    refine intervalIntegral.integral_congr fun Q' _ ↦
      intervalIntegral.integral_congr fun K _ ↦ ?_
    simp only [actionAnglePullback_apply]
  have hB0 : 0 ≤ C_inf * c2SupNorm f₀ :=
    mul_nonneg hC_inf_pos.le (c2SupNorm_nonneg f₀)
  have hB : ∀ ℓ ≤ 2, ∀ s Q K, K ∈ Set.Icc a b →
      |((commutingField (deriv (frequency ε)))^[ℓ] (actionAnglePullback ε f)) s Q K| ≤
        C_inf * c2SupNorm f₀ := by
    intro ℓ hℓ s Q K hK
    rw [ha_eq, hb_eq] at hK
    exact hC_inf hf₀_cd hf₀_supp hf_sol hf_init ℓ hℓ s Q K hK
  have hsupp_F : ∀ s Q K, K ∈ Set.Ioi 0 → K ∉ Set.Icc a' b' →
      actionAnglePullback ε f s Q K = 0 := by
    intro s Q K _ hK
    exact actionAnglePullback_eq_zero_of_not_mem_Icc hε.le hc hf_sol (hf_init ▸ hf₀_supp)
      (fun hmem ↦ hK (hIcc_sub hmem))
  have hdecay := hC₁ hx' haa' ha'b' hb'b (contDiffOn_actionAnglePullback hε.le hf_sol.contDiff)
    (fun s K hK ↦ periodic_actionAnglePullback hε.le f s hK) hsupp_F hB0 hB ht.le
  rw [hred, hpull_eq]
  exact hdecay.trans_eq (by ring)

/-- Quantitative $O((1 + t^2)^{-1})$ decay estimate for the bulk velocity-weighted integral: for
every $c_s > 0$, there exists $\varepsilon_0 > 0$ such that for all
$\varepsilon \in (0, \varepsilon_0]$ there exists $C > 0$ depending only on $\varepsilon$ and $c_s$
such that for every $f_0 \in C^\infty(\mathbb{R}^2)$ with
$\mathrm{supp}(f_0) \subseteq \mathcal{E}_\varepsilon(c_s)$ and every linear transport solution
$f$ with $f(0) = f_0$,
$$\left|\int_0^{x'}\!\int_{\mathbb{R}} v f(t, y, v)\,dv\,dy\right| \le
  C (1 + t^2)^{-1} \|f_0\|_{C^2}$$
for all $t, x' \in \mathbb{R}$. -/
theorem prop_bulk_term {cₛ : ℝ} (hc : 0 < cₛ) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∃ C > 0,
      ∀ {f₀ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f₀ →
        tsupport f₀ ⊆ energyShell ε cₛ →
        ∀ {f : ℝ → ℝ × ℝ → ℝ}, IsLinearTransportSolution ε f → f 0 = f₀ →
          ∀ t x' : ℝ,
            |∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * f t (y, v)| ≤
              C * (1 + t ^ 2)⁻¹ * c2SupNorm f₀ := by
  by_cases hc1 : cₛ ≤ 1
  · let a : ℝ := cₛ / 2
    let a' : ℝ := 3 * cₛ / 4
    let b' : ℝ := 3 / 2 * cₛ⁻¹
    let b : ℝ := 2 * cₛ⁻¹
    have ha : 0 < a := by positivity
    have haa' : a < a' := by dsimp [a, a']; linarith
    have ha'c : a' < cₛ := by dsimp [a']; linarith
    have hc_inv_ge : 1 ≤ cₛ⁻¹ := (one_le_inv₀ hc).mpr hc1
    have hcc_inv : cₛ ≤ cₛ⁻¹ := hc1.trans hc_inv_ge
    have hc_inv_pos : 0 < cₛ⁻¹ := inv_pos.mpr hc
    have hcb' : cₛ⁻¹ < b' := by dsimp [b']; linarith
    have hb'b : b' < b := by dsimp [b', b]; linarith
    have ha'b' : a' < b' := lt_trans ha'c (lt_of_le_of_lt hcc_inv hcb')
    have hab : a < b := lt_trans haa' (lt_trans ha'b' hb'b)
    have hb_eq_inv : b = a⁻¹ := by
      dsimp [a, b]
      rw [inv_div]
      ring
    have hIcc_sub : Set.Icc cₛ cₛ⁻¹ ⊆ Set.Icc a' b' := fun K hK ↦
      ⟨ha'c.le.trans hK.1, hK.2.trans hcb'.le⟩
    obtain ⟨ε₀, hε₀_pos, hmono⟩ := strictMonoOn_K_xFromQK_of_small_eps ha hab
    refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := deriv_frequency_pos_on (cₛ := a) (ε := ε) ha hε.1
    have hδ_abs : ∀ K ∈ Set.Icc a b, δ ≤ |deriv (frequency ε) K| := fun K hK ↦ by
      rw [hb_eq_inv] at hK
      exact (hδ K hK).trans (le_abs_self _)
    have hφ_nonneg : ∀ q ∈ Set.Icc (0 : ℝ) (Real.pi / 2), ∀ K ∈ Set.Icc a b,
        0 ≤ xFromQK ε q K := fun q hq K hK ↦
      xFromQK_nonneg_of_mem_Icc hε.1.le (lt_of_lt_of_le ha hK.1)
        ⟨by linarith [Real.pi_pos, hq.1], hq.2⟩
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := abs_integral_min_mul_deriv_Q_le_inv_sq
      (contDiffOn_frequency hε.1.le (n := ⊤)) (contDiffOn_xFromQK hε.1.le (n := ⊤))
      ha hab hδ_pos hδ_abs hφ_nonneg (hmono ε hε)
    obtain ⟨C_inf, hC_inf_pos, hC_inf⟩ := lem_infinity_est hε.1.le hc
    let C_box : ℝ := 4 * (2 * cₛ⁻¹) * Real.sqrt (2 * cₛ⁻¹)
    let C : ℝ := max (2 * C_box) (C₁ * C_inf) + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, fun {f₀} hf₀_cd hf₀_supp {f} hf_sol hf_init t x' ↦ ?_⟩
    have hsup_nonneg : 0 ≤ c2SupNorm f₀ := c2SupNorm_nonneg f₀
    have hinv_nonneg : 0 ≤ (1 + t ^ 2)⁻¹ := by positivity
    by_cases ht : |t| ≤ 1
    · have hle := abs_integral_vel_mul_of_abs_le_one hε.1.le hc hf₀_cd hf₀_supp hf_sol hf_init
        ht x'
      have hC_le : 2 * C_box ≤ C := by
        dsimp [C, C_box]
        linarith [le_max_left (2 * C_box) (C₁ * C_inf)]
      exact hle.trans (by gcongr)
    · push Not at ht
      have hC_le : C₁ * C_inf ≤ C := by
        dsimp [C]
        linarith [le_max_right (2 * C_box) (C₁ * C_inf)]
      rcases lt_trichotomy x' 0 with hx'_neg | rfl | hx'_pos
      · let f₀_tilde : ℝ × ℝ → ℝ := fun p ↦ f₀ (-p.1, -p.2)
        let f_tilde : ℝ → ℝ × ℝ → ℝ := fun s p ↦ f s (-p.1, -p.2)
        have hf₀_tilde_cd : ContDiff ℝ ∞ f₀_tilde :=
          hf₀_cd.comp (contDiff_fst.neg.prodMk contDiff_snd.neg)
        have hf₀_tilde_supp : tsupport f₀_tilde ⊆ energyShell ε cₛ := by
          refine closure_minimal (fun p hp ↦ ?_) (isCompact_energyShell hε.1.le hc).isClosed
          have hp_supp : (-p.1, -p.2) ∈ tsupport f₀ := subset_tsupport f₀ hp
          have hes := hf₀_supp hp_supp
          rwa [mem_energyShell_iff, hamiltonian_neg_neg, ← mem_energyShell_iff] at hes
        have hf_tilde_sol : IsLinearTransportSolution ε f_tilde :=
          isLinearTransportSolution_neg_parity hf_sol
        have hf_tilde_init : f_tilde 0 = f₀_tilde := by
          ext p
          simp [f_tilde, f₀_tilde, hf_init]
        have hpos_est := abs_integral_vel_mul_pos_x_of_one_lt hε.1 hc ha haa' ha'b' hb'b
          hIcc_sub rfl rfl hC_inf_pos hC₁ hC_inf hf₀_tilde_cd hf₀_tilde_supp hf_tilde_sol
          hf_tilde_init ht (neg_pos.mpr hx'_neg)
        rw [c2SupNorm_neg_parity] at hpos_est
        rw [integral_vel_mul_neg_x_eq_neg_parity f t x']
        exact hpos_est.trans (by gcongr)
      · simp only [intervalIntegral.integral_same, abs_zero]
        positivity
      · have hpos_est := abs_integral_vel_mul_pos_x_of_one_lt hε.1 hc ha haa' ha'b' hb'b
          hIcc_sub rfl rfl hC_inf_pos hC₁ hC_inf hf₀_cd hf₀_supp hf_sol hf_init ht hx'_pos
        exact hpos_est.trans (by gcongr)
  · push Not at hc1
    refine ⟨1, one_pos, fun ε hε ↦ ⟨1, one_pos,
      fun {f₀} _ hf₀_supp {f} hf_sol hf_init t x' ↦ ?_⟩⟩
    have hc_inv_lt : cₛ⁻¹ < cₛ := (inv_lt_one_of_one_lt₀ hc1).trans hc1
    have hempty : energyShell ε cₛ = ∅ := by
      ext p
      simp only [mem_energyShell_iff, mem_empty_iff_false, iff_false, not_and]
      intro hle
      linarith
    have hft_zero : ∀ y v : ℝ, f t (y, v) = 0 := fun y v ↦ by
      have hsupp : tsupport (f t) ⊆ ∅ :=
        hempty ▸ tsupport_isLinearTransportSolution_subset hε.1.le hf_sol (hf_init ▸ hf₀_supp) t
      exact image_eq_zero_of_notMem_tsupport (fun hmem ↦ hsupp hmem)
    have hint_zero : (∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * f t (y, v)) = 0 := by
      have hfun : (fun y : ℝ ↦ ∫ v : ℝ, v * f t (y, v)) = fun _ ↦ 0 := funext fun y ↦ by
        simp [hft_zero y]
      rw [hfun, intervalIntegral.integral_zero]
    rw [hint_zero, abs_zero]
    have hsup_nonneg : 0 ≤ c2SupNorm f₀ := c2SupNorm_nonneg f₀
    positivity

end Papers.arxiv_2109_12402
