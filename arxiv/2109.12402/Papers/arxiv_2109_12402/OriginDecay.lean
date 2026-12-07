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
public import Papers.arxiv_2109_12402.TransportFlow

/-!
# Origin Velocity-Moment $O((1 + t^2)^{-1})$ Decay Estimate

Formalization of the action-angle reduction of the velocity moment at $x = 0$ and the uniform
$O((1 + t^2)^{-1})$ decay estimate (Proposition 5.3) from Section 5.1 of Sanchit Chaturvedi
and Jonathan Luk, *Phase mixing for solutions to 1D transport equation in a confining potential*
(`arXiv:2109.12402v2`, `Glassey.VP.210924.tex`, lines 556–591),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_12402.integral_vel_eval_zero_eq_actionAngle`: exact change-of-variables
identity
  $$\int_{\mathbb{R}} v f(t, 0, v)\,dv =
    \int_a^b \bigl(\bar{f}(t, \pi/2, K) - \bar{f}(t, -\pi/2, K)\bigr)\,dK$$
  for $0 < a < c_s$, $c_s^{-1} < b$, $a < b$, and any linear transport solution $f$ initially
  supported inside `energyShell ε cₛ`.
- `Papers.arxiv_2109_12402.prop_term_x_zero`: uniform decay estimate
  $$\left|\int_{\mathbb{R}} v f(t, 0, v)\,dv\right| \le C (1 + t^2)^{-1} \|f_0\|_{C^2}$$
  for all $\varepsilon > 0$, $c_s > 0$, $f_0 \in C^\infty(\mathbb{R}^2)$ supported in
  `energyShell ε cₛ`, linear transport solutions $f$ with $f(0) = f_0$, and $t \in \mathbb{R}$.

## Source correspondence

- `Glassey.VP.210924.tex`:
  - Section 5.1, Proposition 5.3 (lines 556–591):
    `Papers.arxiv_2109_12402.integral_vel_eval_zero_eq_actionAngle`,
    `Papers.arxiv_2109_12402.prop_term_x_zero`.

## Formalization Notes

- `Glassey.VP.210924.tex` (line 584, proof of
  Proposition 5.3): the displayed identity writes
  $$\partial_Q^2 \bar{f} = \frac{1}{|c'(K)|^2 t^2}
    \bigl(Y^2 \bar{f} + 2\partial_K Y \bar{f} + \partial_K^2 \bar{f}\bigr),$$
  omitting the commutator contribution $[\partial_K, Y]\bar{f} = t c''(K)\partial_Q \bar{f}$
  (equivalently $Y\partial_K + \partial_K Y = 2\partial_K Y - t c''(K)\partial_Q$, adding
  $-\frac{c''(K)}{c'(K)}(Y\bar{f} + \partial_K \bar{f})$ inside the parentheses). As proved via
  `Papers.arxiv_2109_12402.abs_integral_pi_div_two_sub_le_inv_sq` and applied in
  `Papers.arxiv_2109_12402.prop_term_x_zero`, the bound stated on line 585 remains valid via
  step-by-step integration by parts using
  $\partial_Q^2 \bar{f} = (t c'(K))^{-1}(\partial_Q (Y\bar{f}) + \partial_K(\partial_Q \bar{f}))$.
- `Glassey.VP.210924.tex` (line 572, proof of
  Proposition 5.3): the Cauchy--Schwarz step writes `=` without absolute value bars on
  $\int_{-\pi/2}^{\pi/2}\int_0^\infty \partial_Q \bar{f}(Q, K)\,dK\,dQ$, whereas Cauchy--Schwarz
  gives the inequality $|\cdot| \le \sqrt{\pi}(\dots)^{1/2}$; this inequality suffices and is used
  in `Papers.arxiv_2109_12402.abs_integral_pi_div_two_sub_le_inv_sq`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval

namespace Papers.arxiv_2109_12402

/-- Action-angle change-of-variables reduction for the velocity moment at $x = 0$: if
$\varepsilon \ge 0$, $c_s > 0$, $0 < a < b$ with $a < c_s$ and $c_s^{-1} < b$, and $f$ is a
linear transport solution with initial support in `energyShell ε cₛ`, then for every $t \in
\mathbb{R}$,
$$\int_{\mathbb{R}} v f(t, 0, v)\,dv =
  \int_a^b \bigl(\bar{f}(t, \pi/2, K) - \bar{f}(t, -\pi/2, K)\bigr)\,dK.$$ -/
theorem integral_vel_eval_zero_eq_actionAngle {ε cₛ a b : ℝ} (hε : 0 ≤ ε) (hc : 0 < cₛ)
    (ha : 0 < a) (hab : a < b) (hac : a < cₛ) (hcb : cₛ⁻¹ < b)
    {f₀ : ℝ × ℝ → ℝ} (hf₀_supp : tsupport f₀ ⊆ energyShell ε cₛ)
    {f : ℝ → ℝ × ℝ → ℝ} (hf : IsLinearTransportSolution ε f) (hf_init : f 0 = f₀) (t : ℝ) :
    ∫ v : ℝ, v * f t (0, v) =
      ∫ K in a..b,
        (actionAnglePullback ε f t (Real.pi / 2) K -
          actionAnglePullback ε f t (-Real.pi / 2) K) := by
  have hf₀_supp' : tsupport (f 0) ⊆ energyShell ε cₛ := by rwa [hf_init]
  have hf_supp : tsupport (f t) ⊆ energyShell ε cₛ :=
    tsupport_isLinearTransportSolution_subset hε hf hf₀_supp' t
  have hb : 0 < b := lt_trans (inv_pos.mpr hc) hcb
  let uLo : ℝ := Real.sqrt (2 * a)
  let uHi : ℝ := Real.sqrt (2 * b)
  have huLo_pos : 0 < uLo := Real.sqrt_pos.mpr (by positivity)
  have huHi_pos : 0 < uHi := Real.sqrt_pos.mpr (by positivity)
  have huLo_sq : uLo ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have huHi_sq : uHi ^ 2 = 2 * b := Real.sq_sqrt (by positivity)
  have huLo_lt_uHi : uLo < uHi := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hft_cont : Continuous (fun v : ℝ ↦ f t (0, v)) :=
    hf.contDiff.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hint_cont : Continuous (fun v : ℝ ↦ v * f t (0, v)) := continuous_id.mul hft_cont
  have hneg_cont : Continuous (fun v : ℝ ↦ v * f t (0, -v)) :=
    continuous_id.mul (hft_cont.comp continuous_neg)
  have hzero_out : ∀ v : ℝ, v ∉ Set.Icc (-uHi) uHi → v * f t (0, v) = 0 := by
    intro v hv
    have hnot_shell : (0, v) ∉ energyShell ε cₛ := by
      intro hmem
      have hv_le := abs_snd_le_of_mem_energyShell hε hmem
      have hle_uHi : Real.sqrt (2 * cₛ⁻¹) ≤ uHi := Real.sqrt_le_sqrt (by linarith)
      exact hv (abs_le.mp (hv_le.trans hle_uHi))
    have hnot_tsupp : (0, v) ∉ tsupport (f t) := fun hmem ↦ hnot_shell (hf_supp hmem)
    rw [image_eq_zero_of_notMem_tsupport hnot_tsupp, mul_zero]
  have hfull_eq : ∫ v : ℝ, v * f t (0, v) = ∫ v in (-uHi)..uHi, v * f t (0, v) := by
    rw [intervalIntegral.integral_of_le (by linarith : -uHi ≤ uHi),
      ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out).symm
  have hsplit0 : ∫ v in (-uHi)..uHi, v * f t (0, v) =
      (∫ v in (-uHi)..0, v * f t (0, v)) + ∫ v in (0 : ℝ)..uHi, v * f t (0, v) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_cont.intervalIntegrable (-uHi) 0)
      (hint_cont.intervalIntegrable 0 uHi)).symm
  have hcomp_neg : ∫ v in (-uHi)..0, v * f t (0, v) =
      ∫ v in (0 : ℝ)..uHi, -(v * f t (0, -v)) := by
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := uHi) (fun v ↦ v * f t (0, v))
    rw [neg_zero] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    ring
  have hfold : ∫ v in (-uHi)..uHi, v * f t (0, v) =
      ∫ v in (0 : ℝ)..uHi, v * (f t (0, v) - f t (0, -v)) := by
    have hneg_cont' : Continuous (fun v : ℝ ↦ -(v * f t (0, -v))) := hneg_cont.neg
    rw [hsplit0, hcomp_neg, ← intervalIntegral.integral_add
      (hneg_cont'.intervalIntegrable 0 uHi) (hint_cont.intervalIntegrable 0 uHi)]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    ring
  have hdiff_cont : Continuous (fun v : ℝ ↦ v * (f t (0, v) - f t (0, -v))) :=
    continuous_id.mul (hft_cont.sub (hft_cont.comp continuous_neg))
  have hsplit_uLo : ∫ v in (0 : ℝ)..uHi, v * (f t (0, v) - f t (0, -v)) =
      (∫ v in (0 : ℝ)..uLo, v * (f t (0, v) - f t (0, -v))) +
        ∫ v in uLo..uHi, v * (f t (0, v) - f t (0, -v)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hdiff_cont.intervalIntegrable 0 uLo)
      (hdiff_cont.intervalIntegrable uLo uHi)).symm
  have hvan_lo : Set.EqOn (fun v : ℝ ↦ v * (f t (0, v) - f t (0, -v))) (fun _ ↦ 0) [[0, uLo]] := by
    intro v hv
    rw [uIcc_of_le huLo_pos.le] at hv
    have hv_sq : v ^ 2 ≤ 2 * a := by
      calc v ^ 2 ≤ uLo ^ 2 := sq_le_sq' (by linarith [hv.1, huLo_pos]) hv.2
        _ = 2 * a := huLo_sq
    have hnot_pos : (0, v) ∉ energyShell ε cₛ := by
      intro hmem
      rw [mem_energyShell_iff, hamiltonian_apply, confiningPotential_zero] at hmem
      linarith [hmem.1]
    have hnot_neg : (0, -v) ∉ energyShell ε cₛ := by
      intro hmem
      rw [mem_energyShell_iff, hamiltonian_apply, confiningPotential_zero] at hmem
      linarith [hmem.1]
    have hf_pos : f t (0, v) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot_pos (hf_supp hmem)
    have hf_neg : f t (0, -v) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot_neg (hf_supp hmem)
    simp [hf_pos, hf_neg]
  have hred : ∫ v : ℝ, v * f t (0, v) = ∫ v in uLo..uHi, v * (f t (0, v) - f t (0, -v)) := by
    rw [hfull_eq, hfold, hsplit_uLo, intervalIntegral.integral_congr hvan_lo,
      intervalIntegral.integral_zero, zero_add]
  let g : ℝ → ℝ := fun K ↦
    actionAnglePullback ε f t (Real.pi / 2) K - actionAnglePullback ε f t (-Real.pi / 2) K
  let u : ℝ → ℝ := fun v ↦ v ^ 2 / 2
  have hu_deriv : ∀ v ∈ [[uLo, uHi]], HasDerivAt u v v := by
    intro v _
    refine ((hasDerivAt_pow 2 v).div_const 2).congr_deriv ?_
    ring
  have hu'_cont : ContinuousOn (fun v : ℝ ↦ v) [[uLo, uHi]] := continuous_id.continuousOn
  have hg_Ioi : ContinuousOn g (Set.Ioi 0) := by
    have hpull_cd := contDiffOn_actionAnglePullback hε hf.contDiff
    have h1 : ContinuousOn (fun K : ℝ ↦ actionAnglePullback ε f t (Real.pi / 2) K) (Set.Ioi 0) :=
      hpull_cd.continuousOn.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        fun K hK ↦ ⟨Set.mem_univ _, Set.mem_univ _, hK⟩
    have h2 : ContinuousOn (fun K : ℝ ↦ actionAnglePullback ε f t (-Real.pi / 2) K)
        (Set.Ioi 0) :=
      hpull_cd.continuousOn.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        fun K hK ↦ ⟨Set.mem_univ _, Set.mem_univ _, hK⟩
    exact h1.sub h2
  have hu_img_sub : u '' [[uLo, uHi]] ⊆ Set.Ioi 0 := by
    rintro _ ⟨v, hv, rfl⟩
    rw [uIcc_of_le huLo_lt_uHi.le] at hv
    have hv_pos : 0 < v := lt_of_lt_of_le huLo_pos hv.1
    exact Set.mem_Ioi.mpr (by positivity)
  have hsub := intervalIntegral.integral_comp_mul_deriv' hu_deriv hu'_cont (hg_Ioi.mono hu_img_sub)
  have hu_lo : u uLo = a := by
    dsimp [u]
    rw [huLo_sq]
    ring
  have hu_hi : u uHi = b := by
    dsimp [u]
    rw [huHi_sq]
    ring
  rw [hu_lo, hu_hi] at hsub
  have hcongr : Set.EqOn (fun v : ℝ ↦ v * (f t (0, v) - f t (0, -v)))
      (fun v : ℝ ↦ (g ∘ u) v * v) [[uLo, uHi]] := by
    intro v hv
    rw [uIcc_of_le huLo_lt_uHi.le] at hv
    have hv_pos : 0 < v := lt_of_lt_of_le huLo_pos hv.1
    have hK_pos : 0 < u v := by dsimp [u]; positivity
    have hsqrt_eq : Real.sqrt (2 * u v) = v := by
      dsimp [u]
      rw [show 2 * (v ^ 2 / 2) = v ^ 2 by ring, Real.sqrt_sq hv_pos.le]
    have hpos_val : actionAnglePullback ε f t (Real.pi / 2) (u v) = f t (0, v) := by
      rw [actionAnglePullback_apply, phaseFromActionAngle_apply,
        xFromQK_pi_div_two hε hK_pos, vFromQK_pi_div_two hε hK_pos, hsqrt_eq]
    have hneg_val : actionAnglePullback ε f t (-Real.pi / 2) (u v) = f t (0, -v) := by
      rw [actionAnglePullback_apply, phaseFromActionAngle_apply, neg_div,
        xFromQK_neg_pi_div_two hε hK_pos, vFromQK_neg_pi_div_two hε hK_pos, hsqrt_eq]
    dsimp only [Function.comp_def, g]
    rw [hpos_val, hneg_val]
    ring
  rw [hred, intervalIntegral.integral_congr hcongr, hsub]

/-- Decay estimate for the origin velocity moment: for $\varepsilon > 0$ and $c_s > 0$, there
exists a constant $C > 0$ depending only on $\varepsilon$ and $c_s$ such that for any
$f_0 \in C^\infty(\mathbb{R}^2)$ supported in `energyShell ε cₛ`, any linear transport solution
$f$ with $f(0) = f_0$, and every $t \in \mathbb{R}$,
$$\left|\int_{\mathbb{R}} v f(t, 0, v)\,dv\right| \le C (1 + t^2)^{-1} \|f_0\|_{C^2}.$$ -/
theorem prop_term_x_zero {ε cₛ : ℝ} (hε : 0 < ε) (hc : 0 < cₛ) :
    ∃ C > 0, ∀ {f₀ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f₀ →
      tsupport f₀ ⊆ energyShell ε cₛ →
      ∀ {f : ℝ → ℝ × ℝ → ℝ}, IsLinearTransportSolution ε f → f 0 = f₀ →
        ∀ t : ℝ, |∫ v : ℝ, v * f t (0, v)| ≤ C * (1 + t ^ 2)⁻¹ * c2SupNorm f₀ := by
  by_cases hc1 : 1 < cₛ
  · refine ⟨1, one_pos, fun {f₀} _ hf₀_supp {f} hf hf_init t ↦ ?_⟩
    have hempty : energyShell ε cₛ = ∅ := by
      ext p
      simp only [mem_energyShell_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      have hinv : cₛ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc1
      linarith
    have hf₀_zero : ∀ q : ℝ × ℝ, f₀ q = 0 := fun q ↦ by
      have hnot : q ∉ tsupport f₀ := fun hmem ↦ by
        have hes := hf₀_supp hmem
        rw [hempty] at hes
        exact hes
      exact image_eq_zero_of_notMem_tsupport hnot
    have hint_zero : ∫ v : ℝ, v * f t (0, v) = 0 := by
      have hfun : (fun v : ℝ ↦ v * f t (0, v)) = fun _ ↦ 0 := by
        ext v
        rw [isLinearTransportSolution_eq_transportSolution hε.le hf t (0, v),
          transportSolution_apply, hf_init, hf₀_zero, mul_zero]
      rw [hfun, integral_zero]
    rw [hint_zero, abs_zero]
    have hsup : 0 ≤ c2SupNorm f₀ := c2SupNorm_nonneg f₀
    positivity
  · push Not at hc1
    let a : ℝ := cₛ / 2
    let a' : ℝ := 3 * cₛ / 4
    let b' : ℝ := 3 / 2 * cₛ⁻¹
    let b : ℝ := 2 * cₛ⁻¹
    have ha : 0 < a := by dsimp [a]; positivity
    have haa' : a < a' := by dsimp [a, a']; linarith
    have hccinv : cₛ ≤ cₛ⁻¹ := by
      have h1 : 1 ≤ cₛ⁻¹ := one_le_inv₀ hc |>.mpr hc1
      linarith
    have hcinv_pos : 0 < cₛ⁻¹ := inv_pos.mpr hc
    have ha'b' : a' < b' := by dsimp [a', b']; linarith
    have hb'b : b' < b := by dsimp [b', b]; linarith
    have hab : a < b := by linarith
    have hac : a < cₛ := by dsimp [a]; linarith
    have hcb : cₛ⁻¹ < b := by dsimp [b]; linarith
    have ha_inv : a⁻¹ = b := by
      dsimp [a, b]
      rw [inv_div, div_eq_mul_inv, mul_comm]
    obtain ⟨δ, hδ0, hδ_ge⟩ := deriv_frequency_pos_on ha hε
    have hδ : ∀ K ∈ Set.Icc a b, δ ≤ |deriv (frequency ε) K| := fun K hK ↦ by
      rw [← ha_inv] at hK
      exact (hδ_ge K hK).trans (le_abs_self _)
    obtain ⟨C₀, hC₀_pos, hdecay⟩ :=
      abs_integral_pi_div_two_sub_le_inv_sq (contDiffOn_frequency hε.le (n := ⊤)) ha hδ0 hδ
    obtain ⟨C_inf, hC_inf_pos, hinf⟩ := lem_infinity_est hε.le hc
    refine ⟨C₀ * C_inf, mul_pos hC₀_pos hC_inf_pos,
      fun {f₀} hf₀_cd hf₀_supp {f} hf hf_init t ↦ ?_⟩
    have hf₀_supp' : tsupport (f 0) ⊆ energyShell ε cₛ := by rwa [hf_init]
    have hF_cd : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ × ℝ ↦ actionAnglePullback ε f p.1 p.2.1 p.2.2)
        (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) :=
      contDiffOn_actionAnglePullback hε.le hf.contDiff
    have hF_per : ∀ s K, K ∈ Set.Ioi (0 : ℝ) →
        Function.Periodic (fun Q ↦ actionAnglePullback ε f s Q K) (2 * Real.pi) :=
      fun s K hK ↦ periodic_actionAnglePullback hε.le f s hK
    have hF_supp : ∀ s Q K, K ∈ Set.Ioi (0 : ℝ) → K ∉ Set.Icc a' b' →
        actionAnglePullback ε f s Q K = 0 := by
      intro s Q K _ hK_not
      refine actionAnglePullback_eq_zero_of_not_mem_Icc hε.le hc hf hf₀_supp' fun hmem ↦ ?_
      apply hK_not
      dsimp [a', b']
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hB0 : 0 ≤ C_inf * c2SupNorm f₀ :=
      mul_nonneg hC_inf_pos.le (c2SupNorm_nonneg f₀)
    have hB : ∀ ℓ ≤ 2, ∀ s Q K, K ∈ Set.Icc a b →
        |((commutingField (deriv (frequency ε)))^[ℓ] (actionAnglePullback ε f)) s Q K| ≤
          C_inf * c2SupNorm f₀ :=
      fun ℓ hℓ s Q K hK ↦ hinf hf₀_cd hf₀_supp hf hf_init ℓ hℓ s Q K hK
    have hbound := hdecay haa' ha'b' hb'b hF_cd hF_per hF_supp hB0 hB t
    rw [← integral_vel_eval_zero_eq_actionAngle hε.le hc ha hab hac hcb hf₀_supp hf hf_init t]
      at hbound
    exact hbound.trans_eq (by ring)

end Papers.arxiv_2109_12402
