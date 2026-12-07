module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Hamza, Hatem Zaag, "The Blow-Up
   Rate for a Non-Scaling Invariant Semilinear Heat Equation", arXiv:2102.00768v2,
   https://arxiv.org/abs/2102.00768, DOI: https://doi.org/10.1007/s00205-022-01760-w. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_00768.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Elementary Asymptotic and Scaled Pointwise Estimates

Asymptotic expansions of the primitive $F$ and second-order remainder $F_2$ (Appendix B,
`\label{FFF}`) together with the scaled pointwise bounds of Appendix B (`\label{lemm:esth}`) and
Section 3 (`\label{2018lem31}`) for the focusing logarithmic nonlinearity
$f(u) = |u|^{p-1} u \log^a(2 + u^2)$ from Hamza–Zaag (`arXiv:2102.00768v2`).

## Main declarations

- **Asymptotics (`\label{FFF}`)**: `tendsto_integral_rpow_log_div`, `tendsto_potential_div`,
  `tendsto_potentialSecondCorr_div`, `potentialSecondCorr_eq_zero_of_a_eq_zero`,
  `tendsto_potentialSecondCorr_div_eq_zero_of_a_eq_one`, `exists_abs_potentialSecondCorr_le`.
- **Pointwise and scaled estimates (`\label{lemm:esth}`, `\label{2018lem31}`)**:
  `exists_potential_equiv_bounds`, `exists_scaled_potentialFirstCorr_bound`,
  `exists_scaled_potentialSecondCorr_bound`, `exists_scaled_potential_sub_main_bound`,
  `not_unscaled_potentialFirstCorr_bound_of_neg`, `exists_scaled_nonlinearity_upper`,
  `exists_scaled_nonlinearity_lower`, `exists_scaled_potential_upper`,
  `exists_scaled_potential_lower`, `exists_scaled_log_nonlinearity_lower_half`,
  `exists_chi1_pointwise_bound`.

## Source correspondence

Formalizes Appendix B (`\label{FFF}`, `\eqref{estF0}`, `\eqref{estF}`, `\eqref{estF3}`,
`\label{lemm:esth}`, `\eqref{equiv1}`–`\eqref{equiv4bis}`), Section 2 (`\eqref{13janv2bis}`),
and Section 3 (`\label{2018lem31}`) in `main.tex`.

## Formalization notes

- `\eqref{estF3}`: the exact asymptotic limit of $F_2(u) / (u f(u) / \log^2(2 + u^2))$ as
  $|u| \to \infty$ is $4 a (a - 1) / (p + 1)^3$, which vanishes at $a = 0$ and $a = 1$.
- `\eqref{equiv2}`: the unscaled bound fails for $a < 0$; the similarity-scaled bounds used in
  Sections 2–3 hold for every $a \in \mathbb{R}$.
- `\label{2018lem31}`: negative $a$ requires splitting the intermediate region
  $\phi(s)^{-1} < z^2 < s^{-2}$ in `exists_chi1_pointwise_bound`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2102_00768

private lemma log_two_add_sq_pos (u : ℝ) : 0 < Real.log (2 + u ^ 2) :=
  Real.log_pos (by nlinarith [sq_nonneg u])

private lemma log_two_le_log_two_add_sq (u : ℝ) : Real.log 2 ≤ Real.log (2 + u ^ 2) :=
  Real.log_le_log (by positivity) (by nlinarith [sq_nonneg u])

private lemma continuous_log_two_add_sq : Continuous (fun v : ℝ ↦ Real.log (2 + v ^ 2)) :=
  (continuous_const.add (continuous_pow 2)).log fun v ↦
    (by nlinarith [sq_nonneg v] : 0 < 2 + v ^ 2).ne'

private lemma continuous_log_two_add_sq_rpow (c : ℝ) :
    Continuous (fun v : ℝ ↦ (Real.log (2 + v ^ 2)) ^ c) :=
  continuous_log_two_add_sq.rpow_const fun v ↦ Or.inl (log_two_add_sq_pos v).ne'

/-! ### Asymptotic expansions of $F$ and $F_2$ (Appendix B, `\label{FFF}`) -/

private lemma rpow_le_add_on_Icc (r : ℝ) {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    x ^ r ≤ a ^ r + b ^ r := by
  have hx : 0 < x := lt_of_lt_of_le ha hax; have hb : 0 < b := lt_of_lt_of_le hx hxb
  rcases le_or_gt 0 r with hr | hr
  · linarith [Real.rpow_le_rpow hx.le hxb hr, Real.rpow_nonneg ha.le r]
  · linarith [Real.rpow_le_rpow_of_nonpos ha hax hr.le, Real.rpow_nonneg hb.le r]

private lemma tendsto_cocompact_of_even {g : ℝ → ℝ} {l : Filter ℝ}
    (heven : ∀ u : ℝ, g (-u) = g u) (htop : Tendsto g atTop l) : Tendsto g (cocompact ℝ) l := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  exact ⟨(htop.comp tendsto_neg_atBot_atTop).congr heven, htop⟩

private lemma exists_R_of_tendsto_cocompact {g : ℝ → ℝ} {L ε : ℝ}
    (hg : Tendsto g (cocompact ℝ) (𝓝 L)) (hε : 0 < ε) :
    ∃ R ≥ (1 : ℝ), ∀ u : ℝ, u ∉ Icc (-R) R → |g u - L| < ε := by
  have hev := Metric.tendsto_nhds.mp hg ε hε
  rw [cocompact_eq_atBot_atTop, eventually_sup, eventually_atBot, eventually_atTop] at hev
  obtain ⟨⟨R₁, hR₁⟩, ⟨R₂, hR₂⟩⟩ := hev
  refine ⟨max 1 (max (-R₁) R₂), le_max_left _ _, fun u hu ↦ ?_⟩
  simp only [mem_Icc, not_and_or, not_le] at hu
  rcases hu with hleft | hright
  · exact hR₁ u (by linarith [le_trans (le_max_left (-R₁) R₂) (le_max_right 1 _)])
  · exact hR₂ u (by linarith [le_trans (le_max_right (-R₁) R₂) (le_max_right 1 _)])

private lemma tendsto_log_two_add_sq_atTop :
    Tendsto (fun u : ℝ ↦ Real.log (2 + u ^ 2)) atTop atTop :=
  Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left atTop 2 (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))

private lemma tendsto_log_two_add_sq_rpow_div_rpow_atTop (r : ℝ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun u : ℝ ↦ (Real.log (2 + u ^ 2)) ^ r / u ^ α) atTop (𝓝 0) := by
  have h0 := (isLittleO_log_rpow_rpow_atTop r (half_pos hα)).tendsto_div_nhds_zero.comp
    (tendsto_atTop_add_const_left atTop 2 (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  refine squeeze_zero' ?_ ?_ (by simpa using h0.const_mul ((2 : ℝ) ^ (α / 2)))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact div_nonneg (Real.rpow_nonneg (log_two_add_sq_pos u).le r) (Real.rpow_nonneg hu.le α)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
    have hu0 : 0 < u := by linarith
    have hpow : (2 + u ^ 2) ^ (α / 2) ≤ (2 : ℝ) ^ (α / 2) * u ^ α :=
      (Real.rpow_le_rpow (by positivity) (by nlinarith : 2 + u ^ 2 ≤ 2 * u ^ 2)
        (half_pos hα).le).trans_eq (by
          rw [Real.mul_rpow (by norm_num) (sq_nonneg u), ← Real.rpow_natCast u 2,
            ← Real.rpow_mul hu0.le]; ring_nf)
    have := Real.rpow_nonneg (log_two_add_sq_pos u).le r
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

private lemma lhopital_atTop_div {f f' g g' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ x ≥ (1 : ℝ), HasDerivAt f (f' x) x) (hg : ∀ x ≥ (1 : ℝ), HasDerivAt g (g' x) x)
    (hg_pos : ∀ x ≥ (1 : ℝ), 0 < g x) (hg'_pos : ∀ x ≥ (1 : ℝ), 0 < g' x)
    (hg_top : Tendsto g atTop atTop) (hlim : Tendsto (fun x ↦ f' x / g' x) atTop (𝓝 L)) :
    Tendsto (fun x ↦ f x / g x) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds] at hlim ⊢; intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim (ε / 2) (half_pos hε))
  let a : ℝ := max 1 M; have ha1 : 1 ≤ a := le_max_left 1 M
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (hg_top.eventually_gt_atTop (2 * (|f a| + (|L| + ε / 2) * g a + 1) / ε))
  refine eventually_atTop.mpr ⟨max a X + 1, fun x hx ↦ ?_⟩
  have hax : a < x := lt_of_le_of_lt (le_max_left a X) (by linarith)
  have hgx : 0 < g x := hg_pos x (le_trans ha1 hax.le); have hga : 0 < g a := hg_pos a ha1
  have hfc : ContinuousOn f (Icc a x) :=
    fun t ht ↦ (hf t (le_trans ha1 ht.1)).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Icc a x) :=
    fun t ht ↦ (hg t (le_trans ha1 ht.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hcmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hax hfc
    (fun t ht ↦ hf t (le_trans ha1 ht.1.le)) g g' hgc (fun t ht ↦ hg t (le_trans ha1 ht.1.le))
  have hgc' : 0 < g' c := hg'_pos c (le_trans ha1 hc.1.le)
  have hsub_pos : 0 < g x - g a := by
    obtain ⟨d, hd, hdm⟩ := exists_hasDerivAt_eq_slope g g' hax hgc
      (fun t ht ↦ hg t (le_trans ha1 ht.1.le))
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hax)).mp (hdm ▸ hg'_pos d (le_trans ha1 hd.1.le))
  have hrat : (f x - f a) / (g x - g a) = f' c / g' c := by
    rw [div_eq_div_iff hsub_pos.ne' hgc'.ne']; linarith [hcmvt]
  have hc_bd : |f' c / g' c - L| < ε / 2 := by
    have := hM c (le_trans (le_max_right 1 M) hc.1.le); rwa [Real.dist_eq] at this
  have hident : f x / g x - L = ((f x - f a) / (g x - g a) - L) * ((g x - g a) / g x) +
      (f a - L * g a) / g x := by field_simp [hgx.ne', hsub_pos.ne']; ring
  have hgt := hX x (le_trans (le_max_right a X) (by linarith))
  have hterm1 : |((f x - f a) / (g x - g a) - L) * ((g x - g a) / g x)| < ε / 2 := by
    rw [hrat, abs_mul, abs_of_pos (div_pos hsub_pos hgx)]
    have : (g x - g a) / g x ≤ 1 := (div_le_one hgx).mpr (by linarith)
    nlinarith [abs_nonneg (f' c / g' c - L)]
  have hterm2 : |(f a - L * g a) / g x| < ε / 2 := by
    rw [abs_div, abs_of_pos hgx, div_lt_iff₀ hgx]
    have h1 : |f a - L * g a| ≤ |f a| + |L| * g a := by
      simpa only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hga] using
        abs_sub_le (f a) 0 (L * g a)
    have := (div_lt_iff₀ hε).mp hgt; nlinarith
  rw [Real.dist_eq, hident]
  linarith [abs_add_le (((f x - f a) / (g x - g a) - L) * ((g x - g a) / g x))
    ((f a - L * g a) / g x)]

private lemma hasDerivAt_rpow_log_prod {β d : ℝ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ β * (Real.log (2 + t ^ 2)) ^ d)
      (x ^ (β - 1) * (Real.log (2 + x ^ 2)) ^ d *
        (β + 2 * d * x ^ 2 / ((2 + x ^ 2) * Real.log (2 + x ^ 2)))) x := by
  have h2x : (2 + x ^ 2 : ℝ) ≠ 0 := (by positivity : 0 < 2 + x ^ 2).ne'
  have hlog : Real.log (2 + x ^ 2) ≠ 0 := (log_two_add_sq_pos x).ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ β) (β * x ^ (β - 1)) x := by
    simpa using (hasDerivAt_id x).rpow_const (p := β) (Or.inl hx.ne')
  have h2 : HasDerivAt (fun t : ℝ ↦ (Real.log (2 + t ^ 2)) ^ d)
      (d * (Real.log (2 + x ^ 2)) ^ (d - 1) * (2 * x / (2 + x ^ 2))) x := by
    have hp : HasDerivAt (fun t : ℝ ↦ 2 + t ^ 2) (2 * x) x := by
      convert (hasDerivAt_const x (2 : ℝ)).add (hasDerivAt_pow 2 x) using 1; ring
    convert (hp.log h2x).rpow_const (p := d) (Or.inl hlog) using 1; ring
  convert h1.mul h2 using 1
  rw [Real.rpow_sub_one hx.ne', Real.rpow_sub_one hlog]; field_simp [hx.ne', h2x, hlog]

private lemma tendsto_integral_div_rpow_log {f : ℝ → ℝ} {β d L : ℝ} (hβ : 0 < β)
    (hf : Continuous f)
    (hlim : Tendsto (fun u : ℝ ↦ f u / (u ^ (β - 1) * (Real.log (2 + u ^ 2)) ^ d)) atTop (𝓝 L)) :
    Tendsto (fun u : ℝ ↦ (∫ v in (0 : ℝ)..u, f v) / (u ^ β * (Real.log (2 + u ^ 2)) ^ d))
      atTop (𝓝 (L / β)) := by
  have hfac_lim : Tendsto (fun x : ℝ ↦ β + 2 * d * x ^ 2 / ((2 + x ^ 2) * Real.log (2 + x ^ 2)))
      atTop (𝓝 β) := by
    have h0 : Tendsto (fun x : ℝ ↦ 2 * d * x ^ 2 / ((2 + x ^ 2) * Real.log (2 + x ^ 2)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun x : ℝ ↦ 2 * |d| / Real.log (2 + x ^ 2)) ?_
        (tendsto_const_nhds.div_atTop tendsto_log_two_add_sq_atTop)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      have hpos : 0 < (2 + x ^ 2) * Real.log (2 + x ^ 2) :=
        mul_pos (by positivity) (log_two_add_sq_pos x)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (sq_nonneg x), abs_of_pos hpos, div_le_div_iff₀ hpos (log_two_add_sq_pos x)]
      nlinarith [log_two_add_sq_pos x, abs_nonneg d]
    simpa using tendsto_const_nhds.add h0
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hfac_lim.eventually (Ioi_mem_nhds hβ))
  let g : ℝ → ℝ := fun x ↦ x ^ β * (Real.log (2 + x ^ 2)) ^ d
  let g' : ℝ → ℝ := fun x ↦ x ^ (β - 1) * (Real.log (2 + x ^ 2)) ^ d *
    (β + 2 * d * x ^ 2 / ((2 + x ^ 2) * Real.log (2 + x ^ 2)))
  have hg_top : Tendsto g atTop atTop := by
    refine (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ (tendsto_log_two_add_sq_rpow_div_rpow_atTop (-d) hβ)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
          exact div_pos (Real.rpow_pos_of_pos (log_two_add_sq_pos u) _)
            (Real.rpow_pos_of_pos hu _)))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    dsimp only [Pi.inv_apply, g]
    rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg (log_two_add_sq_pos u).le, neg_neg]
  have hrat : Tendsto (fun x ↦ f x / g' x) atTop (𝓝 (L / β)) := by
    refine (hlim.div hfac_lim hβ.ne').congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    dsimp only [Pi.div_apply, g']; rw [div_div]
  let a0 : ℝ := max 1 M
  have hshift : Tendsto (fun t : ℝ ↦ (∫ v in (0 : ℝ)..(t + a0), f v) / g (t + a0))
      atTop (𝓝 (L / β)) := by
    refine lhopital_atTop_div (f := fun t ↦ ∫ v in (0 : ℝ)..(t + a0), f v)
      (f' := fun t ↦ f (t + a0)) (g := fun t ↦ g (t + a0)) (g' := fun t ↦ g' (t + a0))
      (fun t _ ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      (hg_top.comp (tendsto_atTop_add_const_right atTop a0 tendsto_id))
      (hrat.comp (tendsto_atTop_add_const_right atTop a0 tendsto_id))
    · simpa only [Function.comp_def, id_eq, mul_one] using
        (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 (t + a0))
          (hf.stronglyMeasurableAtFilter volume (𝓝 (t + a0))) hf.continuousAt).comp t
          ((hasDerivAt_id t).add_const a0)
    · have ht0 : 0 < t + a0 := by linarith [le_max_left (1 : ℝ) M]
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hasDerivAt_rpow_log_prod (β := β) (d := d) ht0).comp t ((hasDerivAt_id t).add_const a0)
    · have ht0 : 0 < t + a0 := by linarith [le_max_left (1 : ℝ) M]
      exact mul_pos (Real.rpow_pos_of_pos ht0 β) (Real.rpow_pos_of_pos (log_two_add_sq_pos _) d)
    · have ht0 : 0 < t + a0 := by linarith [le_max_left (1 : ℝ) M]
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht0 _)
        (Real.rpow_pos_of_pos (log_two_add_sq_pos _) d))
        (hM (t + a0) (by linarith [le_max_right (1 : ℝ) M]))
  refine (hshift.comp (tendsto_atTop_add_const_right atTop (-a0) tendsto_id)).congr fun u ↦ ?_
  simp only [Function.comp_def, id_eq, neg_add_cancel_right, g]

/-- Lemma `\label{FFF}`, Eq. `\eqref{estF0}`: asymptotic equivalence of
$\int_0^u |v|^{q-1} v \log^a(2 + v^2)\,dv$ as $|u| \to \infty$. -/
theorem tendsto_integral_rpow_log_div {q : ℝ} (hq : 1 < q) (a : ℝ) :
    Tendsto (fun u : ℝ ↦
      (∫ v in (0 : ℝ)..u, |v| ^ (q - 1) * v * (Real.log (2 + v ^ 2)) ^ a) /
        (|u| ^ (q + 1) / (q + 1) * (Real.log (2 + u ^ 2)) ^ a)) (cocompact ℝ) (𝓝 1) := by
  have hq1 : 0 < q + 1 := by linarith
  refine tendsto_cocompact_of_even
    (fun u ↦ by simp only [← nonlinearity_def, ← potential_def, potential_neg, abs_neg, neg_sq]) ?_
  have hlim : Tendsto (fun u : ℝ ↦ nonlinearity q a u /
      (u ^ (q + 1 - 1) * (Real.log (2 + u ^ 2)) ^ a)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [nonlinearity_def, abs_of_pos hu, add_sub_cancel_right,
      show u ^ (q - 1) * u = u ^ q by
        calc u ^ (q - 1) * u = u ^ (q - 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = u ^ q := by rw [← Real.rpow_add hu]; ring_nf]
    exact (div_self (mul_pos (Real.rpow_pos_of_pos hu q)
      (Real.rpow_pos_of_pos (log_two_add_sq_pos u) a)).ne').symm
  have ht :=
    (tendsto_integral_div_rpow_log hq1 (continuous_nonlinearity hq a) hlim).const_mul (q + 1)
  rw [mul_div_cancel₀ 1 hq1.ne'] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  simp_rw [← nonlinearity_def]; rw [abs_of_pos hu]
  field_simp [hq1.ne', (Real.rpow_pos_of_pos hu _).ne',
    (Real.rpow_pos_of_pos (log_two_add_sq_pos u) _).ne']

/-- Lemma `\label{FFF}`, Eq. `\eqref{estF}`: $F(u) \sim \frac{u f(u)}{p + 1}$ as $|u| \to \infty$.
-/
theorem tendsto_potential_div {p : ℝ} (hp : 1 < p) (a : ℝ) :
    Tendsto (fun u : ℝ ↦ potential p a u / (u * nonlinearity p a u / (p + 1)))
      (cocompact ℝ) (𝓝 1) := by
  refine (tendsto_integral_rpow_log_div hp a).congr fun u ↦ ?_
  simp_rw [← nonlinearity_def]
  rw [potential_def, mul_nonlinearity_eq hp,
    show |u| ^ (p + 1) / (p + 1) * (Real.log (2 + u ^ 2)) ^ a =
      |u| ^ (p + 1) * (Real.log (2 + u ^ 2)) ^ a / (p + 1) by ring]

private def potentialSecondCorrDeriv (p a v : ℝ) : ℝ :=
  4 * a * (a - 1) / (p + 1) ^ 2 * (v ^ (p + 2) / (2 + v ^ 2)) * (Real.log (2 + v ^ 2)) ^ (a - 2) +
    4 * a / (p + 1) * (v ^ p / (2 + v ^ 2)) * (Real.log (2 + v ^ 2)) ^ (a - 1)

private lemma continuous_potentialSecondCorrDeriv {p : ℝ} (hp : 1 < p) (a : ℝ) :
    Continuous (potentialSecondCorrDeriv p a) :=
  ((continuous_const.mul ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).div
    (continuous_const.add (continuous_pow 2))
    fun v ↦ (by nlinarith [sq_nonneg v] : 0 < 2 + v ^ 2).ne')).mul
    (continuous_log_two_add_sq_rpow (a - 2))).add
  ((continuous_const.mul ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).div
    (continuous_const.add (continuous_pow 2))
    fun v ↦ (by nlinarith [sq_nonneg v] : 0 < 2 + v ^ 2).ne')).mul
    (continuous_log_two_add_sq_rpow (a - 1)))

private lemma potentialSecondCorr_eq_integral {p : ℝ} (hp : 1 < p) (a : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    potentialSecondCorr p a u = ∫ v in (0 : ℝ)..u, potentialSecondCorrDeriv p a v := by
  have hp1 : 0 < p + 1 := by linarith
  have hderiv : ∀ v ∈ Ioo (0 : ℝ) u,
      HasDerivAt (potentialSecondCorr p a) (potentialSecondCorrDeriv p a v) v := fun v hv ↦ by
    have hv0 : 0 < v := hv.1
    have h2v : (2 + v ^ 2 : ℝ) ≠ 0 := (by positivity : 0 < 2 + v ^ 2).ne'
    have hlog : Real.log (2 + v ^ 2) ≠ 0 := (log_two_add_sq_pos v).ne'
    have hM : HasDerivAt (fun t : ℝ ↦ t * nonlinearity p a t / (p + 1)) _ v :=
      (((hasDerivAt_rpow_log_prod (β := p + 1) (d := a) hv0).div_const
        (p + 1)).congr_of_eventuallyEq (by
          filter_upwards [eventually_gt_nhds hv0] with t ht
          rw [mul_nonlinearity_eq hp, abs_of_pos ht])).congr_deriv (by rw [add_sub_cancel_right])
    have hF1 : HasDerivAt (potentialFirstCorr p a) _ v :=
      (((hasDerivAt_rpow_log_prod (β := p + 1) (d := a - 1) hv0).const_mul
        (-(2 * a / (p + 1) ^ 2))).congr_of_eventuallyEq (by
          filter_upwards [eventually_gt_nhds hv0] with t ht
          rw [potentialFirstCorr_def, abs_of_pos ht, mul_assoc])).congr_deriv
        (by rw [add_sub_cancel_right])
    have hsub : HasDerivAt (potentialSecondCorr p a) _ v :=
      (((hasDerivAt_potential hp a v).sub hM).sub hF1).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ potentialSecondCorr_def p a t)
    refine hsub.congr_deriv ?_
    have hnv : nonlinearity p a v = v ^ p * (Real.log (2 + v ^ 2)) ^ a := by
      rw [nonlinearity_def, abs_of_pos hv0, show v ^ (p - 1) * v = v ^ p by
        calc v ^ (p - 1) * v = v ^ (p - 1) * v ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = v ^ p := by rw [← Real.rpow_add hv0]; ring_nf]
    rw [potentialSecondCorrDeriv, hnv, Real.rpow_add hv0 p 2, Real.rpow_two,
      Real.rpow_sub_one hlog a, Real.rpow_sub (log_two_add_sq_pos v) a 2, Real.rpow_two]
    field_simp [hp1.ne', h2v, hlog]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
    (continuous_potentialSecondCorr hp a).continuousOn hderiv
    ((continuous_potentialSecondCorrDeriv hp a).intervalIntegrable 0 u)
  rw [potentialSecondCorr_zero hp, sub_zero] at hftc; exact hftc.symm

/-- Repaired Lemma `\label{FFF}`, Eq. `\eqref{estF3}`: exact asymptotic limit of
$F_2(u) / (u f(u) / \log^2(2 + u^2))$ as $|u| \to \infty$, equal to $4 a (a - 1) / (p + 1)^3$. -/
theorem tendsto_potentialSecondCorr_div {p : ℝ} (hp : 1 < p) (a : ℝ) :
    Tendsto (fun u : ℝ ↦
      potentialSecondCorr p a u / (u * nonlinearity p a u / (Real.log (2 + u ^ 2)) ^ 2))
      (cocompact ℝ) (𝓝 (4 * a * (a - 1) / (p + 1) ^ 3)) := by
  have hp1 : 0 < p + 1 := by linarith
  refine tendsto_cocompact_of_even
    (fun u ↦ by simp only [potentialSecondCorr_neg, nonlinearity_neg, neg_sq, mul_neg, neg_mul,
      neg_neg]) ?_
  have hlim : Tendsto (fun u : ℝ ↦ potentialSecondCorrDeriv p a u /
      (u ^ (p + 1 - 1) * (Real.log (2 + u ^ 2)) ^ (a - 2)))
      atTop (𝓝 (4 * a * (a - 1) / (p + 1) ^ 2)) := by
    have h1 : Tendsto (fun u : ℝ ↦ u ^ 2 / (2 + u ^ 2)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun u : ℝ ↦ (2 : ℝ) / (2 + u ^ 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_left atTop 2 (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
      refine (by simpa using tendsto_const_nhds.sub h0 : Tendsto (fun u : ℝ ↦ 1 - 2 / (2 + u ^ 2))
        atTop (𝓝 1)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _
      field_simp [(by positivity : 0 < 2 + u ^ 2).ne']; ring
    have h2 : Tendsto (fun u : ℝ ↦ Real.log (2 + u ^ 2) / (2 + u ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.rpow_one] using
        (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp
          (tendsto_atTop_add_const_left atTop 2 (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    have hcomb : Tendsto (fun u : ℝ ↦ 4 * a * (a - 1) / (p + 1) ^ 2 * (u ^ 2 / (2 + u ^ 2)) +
        4 * a / (p + 1) * (Real.log (2 + u ^ 2) / (2 + u ^ 2)))
        atTop (𝓝 (4 * a * (a - 1) / (p + 1) ^ 2)) := by
      simpa using
        (h1.const_mul (4 * a * (a - 1) / (p + 1) ^ 2)).add (h2.const_mul (4 * a / (p + 1)))
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hlog := log_two_add_sq_pos u
    rw [potentialSecondCorrDeriv, add_sub_cancel_right, Real.rpow_add hu, Real.rpow_two,
      show (Real.log (2 + u ^ 2)) ^ (a - 1) =
        (Real.log (2 + u ^ 2)) ^ (a - 2) * Real.log (2 + u ^ 2) by
        rw [show a - 1 = (a - 2) + 1 by ring, Real.rpow_add hlog, Real.rpow_one]]
    field_simp [(Real.rpow_pos_of_pos hu p).ne', (Real.rpow_pos_of_pos hlog _).ne',
      (by positivity : 0 < 2 + u ^ 2).ne']
  have ht := tendsto_integral_div_rpow_log hp1 (continuous_potentialSecondCorrDeriv hp a) hlim
  rw [show 4 * a * (a - 1) / (p + 1) ^ 2 / (p + 1) = 4 * a * (a - 1) / (p + 1) ^ 3 by
    field_simp [hp1.ne']] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [potentialSecondCorr_eq_integral hp a hu.le, mul_nonlinearity_eq hp, abs_of_pos hu,
    mul_div_assoc, Real.rpow_sub (log_two_add_sq_pos u) a 2, Real.rpow_two]

/-- Erratum witness for `\eqref{estF3}`: at $a = 0$, $F_2(u)$ vanishes identically for all $u$. -/
theorem potentialSecondCorr_eq_zero_of_a_eq_zero {p : ℝ} (hp : 1 < p) (u : ℝ) :
    potentialSecondCorr p 0 u = 0 := by
  suffices h : ∀ w : ℝ, 0 ≤ w → potentialSecondCorr p 0 w = 0 by
    rcases le_total 0 u with hu | hu
    · exact h u hu
    · rw [← potentialSecondCorr_neg]; exact h (-u) (neg_nonneg.mpr hu)
  intro w hw; rw [potentialSecondCorr_eq_integral hp 0 hw]; simp [potentialSecondCorrDeriv]

/-- Erratum witness for `\eqref{estF3}`: at $a = 1$, the ratio
$F_2(u) / (u f(u) / \log^2(2 + u^2))$ tends to $0$ as $|u| \to \infty$. -/
theorem tendsto_potentialSecondCorr_div_eq_zero_of_a_eq_one {p : ℝ} (hp : 1 < p) :
    Tendsto (fun u : ℝ ↦
      potentialSecondCorr p 1 u / (u * nonlinearity p 1 u / (Real.log (2 + u ^ 2)) ^ 2))
      (cocompact ℝ) (𝓝 0) := by simpa using tendsto_potentialSecondCorr_div hp 1

/-- Global upper bound on $|F_2(u)|$ implied by `tendsto_potentialSecondCorr_div`. -/
theorem exists_abs_potentialSecondCorr_le {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ∃ C > 0, ∀ u : ℝ,
      |potentialSecondCorr p a u| ≤
        C * (1 + u * nonlinearity p a u / (Real.log (2 + u ^ 2)) ^ 2) := by
  let L : ℝ := 4 * a * (a - 1) / (p + 1) ^ 3
  obtain ⟨R, hR1, hR⟩ :=
    exists_R_of_tendsto_cocompact (tendsto_potentialSecondCorr_div hp a) zero_lt_one
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (continuous_potentialSecondCorr hp a).continuousOn
  refine ⟨max 1 (max M (|L| + 1)), by positivity, fun u ↦ ?_⟩
  have hq_nn : 0 ≤ u * nonlinearity p a u / (Real.log (2 + u ^ 2)) ^ 2 :=
    div_nonneg (mul_nonlinearity_nonneg p a u) (sq_nonneg _)
  by_cases hu : u ∈ Icc (-R) R
  · have : |potentialSecondCorr p a u| ≤ M := by simpa [Real.norm_eq_abs] using hM u hu
    nlinarith [le_max_left (1 : ℝ) (max M (|L| + 1)),
      le_trans (le_max_left M (|L| + 1)) (le_max_right 1 _)]
  · have hu0 : u ≠ 0 := fun h0 ↦ hu (h0 ▸ ⟨by linarith, by linarith⟩)
    have hq_pos : 0 < u * nonlinearity p a u / (Real.log (2 + u ^ 2)) ^ 2 := by
      rw [mul_nonlinearity_eq hp]; have := abs_pos.mpr hu0; have := log_two_add_sq_pos u; positivity
    have habs :
        |potentialSecondCorr p a u| / (u * nonlinearity p a u / (Real.log (2 + u ^ 2)) ^ 2) ≤
          |L| + 1 := by
      rw [← abs_of_pos hq_pos, ← abs_div]
      linarith [hR u hu, abs_sub_abs_le_abs_sub
        (potentialSecondCorr p a u / (u * nonlinearity p a u / (Real.log (2 + u ^ 2)) ^ 2)) L]
    have hmul := (div_le_iff₀ hq_pos).mp habs
    nlinarith [le_max_left (1 : ℝ) (max M (|L| + 1)),
      le_trans (le_max_right M (|L| + 1)) (le_max_right 1 _)]

/-- Lemma `\label{lemm:esth}`, Eq. `\eqref{equiv1}`: two-sided equivalence between $F(u)$ and
$u f(u)$ up to additive and multiplicative constants. -/
theorem exists_potential_equiv_bounds {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ∃ C > 0, ∀ u : ℝ,
      C⁻¹ * (u * nonlinearity p a u) ≤ C + potential p a u ∧
        potential p a u ≤ C * (1 + u * nonlinearity p a u) := by
  have hp1 : 0 < p + 1 := by linarith
  obtain ⟨R, hR1, hR⟩ :=
    exists_R_of_tendsto_cocompact (tendsto_potential_div hp a) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (continuous_potential hp a).continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (continuous_id.mul (continuous_nonlinearity hp a)).continuousOn
  let C : ℝ := max (2 * (p + 1)) (max M₁ (max M₂ 1))
  have hC_p : 2 * (p + 1) ≤ C := le_max_left _ _
  have hC_M1 : M₁ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_M2 : M₂ ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hC_1 : 1 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  refine ⟨C, by linarith, fun u ↦ ?_⟩
  have huf_nn := mul_nonlinearity_nonneg p a u; have hF_nn := potential_nonneg p a u
  by_cases hu : u ∈ Icc (-R) R
  · have h1 : potential p a u ≤ M₁ := by
      have := hM₁ u hu; rwa [Real.norm_eq_abs, abs_of_nonneg hF_nn] at this
    have h2 : u * nonlinearity p a u ≤ M₂ := by
      have := hM₂ u hu; change ‖u * nonlinearity p a u‖ ≤ M₂ at this
      rwa [Real.norm_eq_abs, abs_of_nonneg huf_nn] at this
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right ((inv_le_one_iff₀).mpr (Or.inr hC_1)) huf_nn],
      by nlinarith⟩
  · have hu0 : u ≠ 0 := fun h0 ↦ hu (h0 ▸ ⟨by linarith, by linarith⟩)
    have huf_pos : 0 < u * nonlinearity p a u := by
      rw [mul_nonlinearity_eq hp]; have := abs_pos.mpr hu0; have := log_two_add_sq_pos u; positivity
    have hden_pos : 0 < u * nonlinearity p a u / (p + 1) := div_pos huf_pos hp1
    have hFlo : (1 / (2 * (p + 1))) * (u * nonlinearity p a u) ≤ potential p a u := by
      have htmp := (lt_div_iff₀ hden_pos).mp (by linarith [(abs_lt.mp (hR u hu)).1] :
        (1 / 2 : ℝ) < potential p a u / (u * nonlinearity p a u / (p + 1)))
      rw [show (1 / 2 : ℝ) * (u * nonlinearity p a u / (p + 1)) =
        1 / (2 * (p + 1)) * (u * nonlinearity p a u) by field_simp [hp1.ne']] at htmp; exact htmp.le
    have hFhi : potential p a u ≤ (3 / (2 * (p + 1))) * (u * nonlinearity p a u) := by
      have htmp := (div_lt_iff₀ hden_pos).mp (by linarith [(abs_lt.mp (hR u hu)).2] :
        potential p a u / (u * nonlinearity p a u / (p + 1)) < 3 / 2)
      rw [show (3 / 2 : ℝ) * (u * nonlinearity p a u / (p + 1)) =
        3 / (2 * (p + 1)) * (u * nonlinearity p a u) by field_simp [hp1.ne']] at htmp; exact htmp.le
    have hinv : C⁻¹ ≤ 1 / (2 * (p + 1)) := by rw [one_div]; exact inv_anti₀ (by positivity) hC_p
    have hcoef : 3 / (2 * (p + 1)) ≤ C := by
      have : 3 / (2 * (p + 1)) ≤ 3 / 2 :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
      linarith
    exact ⟨by linarith [mul_le_mul_of_nonneg_right hinv huf_nn],
      by nlinarith [mul_le_mul_of_nonneg_right hcoef huf_nn]⟩

/-! ### Scaled pointwise estimates (Appendix B, `\label{lemm:esth}`, and `\label{2018lem31}`) -/

private lemma exists_rpow_mul_exp_neg_le (r : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ M > 0, ∀ s ≥ (1 : ℝ), s ^ r * Real.exp (-b * s) ≤ M := by
  obtain ⟨S, hS⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r b hb) 1 zero_lt_one)
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ r * Real.exp (-b * s)) (Icc 1 (max 1 S)) :=
    (continuousOn_id.rpow_const fun s hs ↦ Or.inl (by linarith [hs.1] : s ≠ 0)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := max 1 S)).exists_bound_of_continuousOn hcont
  refine ⟨max 1 M₀, by positivity, fun s hs ↦ ?_⟩
  by_cases hle : s ≤ max 1 S
  · have h := hM₀ s ⟨hs, hle⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h; exact h.trans (le_max_right 1 M₀)
  · have h1 := hS s (le_trans (le_max_right 1 S) (le_of_not_ge hle))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1.le.trans (le_max_left 1 M₀)

private lemma abs_rpow_le_of_mul_sq_le_one {φ z q : ℝ} (hφ : 0 < φ) (hq : 0 < q)
    (h : φ * z ^ 2 ≤ 1) : |z| ^ q ≤ φ ^ (-q / 2) := by
  have hz_sq : |z| ^ 2 ≤ φ⁻¹ := by
    rw [sq_abs, inv_eq_one_div]; exact (le_div_iff₀' hφ).mpr (by linarith)
  calc |z| ^ q = (|z| ^ (2 : ℝ)) ^ (q / 2) := by rw [← Real.rpow_mul (abs_nonneg z)]; ring_nf
    _ ≤ (φ⁻¹) ^ (q / 2) := by
        rw [Real.rpow_two]; exact Real.rpow_le_rpow (sq_nonneg _) hz_sq (by positivity)
    _ = φ ^ (-q / 2) := by rw [Real.inv_rpow hφ.le, ← Real.rpow_neg hφ.le]; congr 1; ring

private lemma scaled_log_div_rpow_eq (p a q : ℝ) {s : ℝ} (hs : 0 < s) (z : ℝ) :
    s ^ (-a) * |z| ^ q * (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a =
      (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2) / s) ^ a * |z| ^ q := by
  have hlog : 0 ≤ Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2) := by
    rw [← mul_pow]; exact (log_two_add_sq_pos _).le
  rw [Real.div_rpow hlog hs.le, div_eq_mul_inv, ← Real.rpow_neg hs.le]; ring

private lemma rpow_le_const_mul_rpow_max {c r s x : ℝ} (hc : 0 < c) (hs : 1 ≤ s)
    (hlo : Real.log 2 ≤ x) (hhi : x ≤ c * s) :
    x ^ r ≤ ((Real.log 2) ^ r + c ^ r) * s ^ max 0 r := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := rpow_le_add_on_Icc r hlog2 hlo hhi; rw [Real.mul_rpow hc.le (by linarith)] at h1
  have h2 := le_mul_of_one_le_right (Real.rpow_nonneg hlog2.le r)
    (Real.one_le_rpow hs (le_max_left 0 r))
  have h3 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs (le_max_right 0 r))
    (Real.rpow_nonneg hc.le r)
  linarith

private lemma tendsto_const_add_log_rpow_div_rpow {C₂ r ε : ℝ} (hC₂ : 0 < C₂)
    (hr : 0 ≤ r) (hε : 0 < ε) :
    Tendsto (fun u : ℝ ↦ (C₂ + Real.log (2 + u ^ 2)) ^ r / u ^ ε) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (by simpa using
    (tendsto_log_two_add_sq_rpow_div_rpow_atTop r hε).const_mul ((C₂ / Real.log 2 + 1) ^ r))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have := log_two_add_sq_pos u; positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hC : C₂ + Real.log (2 + u ^ 2) ≤ (C₂ / Real.log 2 + 1) * Real.log (2 + u ^ 2) := by
      have := (div_mul_cancel₀ C₂ hlog2.ne').symm
      linarith [mul_le_mul_of_nonneg_left (log_two_le_log_two_add_sq u)
        (div_nonneg hC₂.le hlog2.le)]
    have hpow : (C₂ + Real.log (2 + u ^ 2)) ^ r ≤
        (C₂ / Real.log 2 + 1) ^ r * (Real.log (2 + u ^ 2)) ^ r :=
      (Real.rpow_le_rpow (by linarith [log_two_add_sq_pos u]) hC hr).trans_eq
        (Real.mul_rpow (by positivity) (log_two_add_sq_pos u).le)
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hpow (by positivity)

private lemma exists_log_scaled_bounds {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ∃ c₀ > 0, ∃ C₂ > 0, ∀ s ≥ (1 : ℝ), ∀ z : ℝ,
      Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2) / s ≤ C₂ + Real.log (2 + z ^ 2) ∧
        (1 ≤ scalingPhi p a s * z ^ 2 →
          c₀ * s ≤ Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ∧
        (1 ≤ |z| → c₀ * s ≤ Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) := by
  have hpm : 0 < p - 1 := by linarith
  have hlog_o : Tendsto (fun s : ℝ ↦ Real.log s / s) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  let K : ℝ := 2 * (|a| + 1)
  obtain ⟨S, hS⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlog_o (1 / K) (by positivity))
  let S₁ : ℝ := max 2 (max S (2 * (p - 1) * Real.log 3))
  have hS₁ : ∀ s ≥ S₁, 1 ≤ scalingPhi p a s ∧ s / (2 * (p - 1)) ≤ Real.log (scalingPhi p a s) ∧
      Real.log (2 + (scalingPhi p a s) ^ 2) ≤ 4 * s / (p - 1) := fun s hs ↦ by
    have hs0 : 0 < s := by linarith [le_trans (le_max_left (2 : ℝ) _) hs]
    have hlogs : 0 < Real.log s := Real.log_pos (by linarith [le_trans (le_max_left (2 : ℝ) _) hs])
    have halog : |a| * Real.log s ≤ s / 2 := by
      have hdiv := hS s (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlogs.le hs0.le)] at hdiv
      have h1 := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hs0).mp hdiv).le (by positivity : 0 ≤ K)
      rw [show K * (1 / K * s) = s by field_simp [show K ≠ 0 by positivity]] at h1
      dsimp only [K] at h1; nlinarith
    have hlog_phi : Real.log (scalingPhi p a s) = s / (p - 1) - (a / (p - 1)) * Real.log s := by
      exact log_scalingPhi p a hs0
    have hbd : |a / (p - 1) * Real.log s| ≤ s / (2 * (p - 1)) := by
      rw [abs_mul, abs_div, abs_of_pos hpm, abs_of_pos hlogs,
        show |a| / (p - 1) * Real.log s = (|a| * Real.log s) / (p - 1) by ring,
        show s / (2 * (p - 1)) = (s / 2) / (p - 1) by field_simp [hpm.ne']]
      exact div_le_div_of_nonneg_right halog hpm.le
    obtain ⟨hneg, hpos⟩ := abs_le.mp hbd
    have hlo : s / (2 * (p - 1)) ≤ Real.log (scalingPhi p a s) := by
      rw [hlog_phi]; linarith [show s / (p - 1) = 2 * (s / (2 * (p - 1))) by field_simp [hpm.ne']]
    have hphi1 : 1 ≤ scalingPhi p a s := by
      rw [← Real.exp_zero, ← Real.exp_log (scalingPhi_pos p a hs0)]
      exact Real.exp_le_exp.mpr (le_trans (by positivity) hlo)
    have hlog3 : Real.log 3 ≤ s / (2 * (p - 1)) := (le_div_iff₀ (by positivity)).mpr
      (by linarith [le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs])
    have hstep : Real.log (2 + (scalingPhi p a s) ^ 2) ≤
        Real.log 3 + 2 * Real.log (scalingPhi p a s) :=
      (Real.log_le_log (by positivity)
        (by nlinarith : 2 + (scalingPhi p a s) ^ 2 ≤ 3 * (scalingPhi p a s) ^ 2)).trans_eq
        (by rw [Real.log_mul (by norm_num) (pow_ne_zero 2 (scalingPhi_pos p a hs0).ne'),
              Real.log_pow]; push_cast; ring)
    have hsp : 0 ≤ s / (2 * (p - 1)) := by positivity
    exact ⟨hphi1, hlo, by
      linarith [show s / (p - 1) = 2 * (s / (2 * (p - 1))) by field_simp [hpm.ne'],
        show 4 * s / (p - 1) = 8 * (s / (2 * (p - 1))) by field_simp [hpm.ne']; ring]⟩
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.log (2 + (scalingPhi p a s) ^ 2)) (Icc 1 S₁) := by
    simp_rw [scalingPhi_def]
    exact (continuousOn_const.add (((Real.continuous_exp.comp
      (continuous_id.div_const (p - 1))).continuousOn.mul
      (continuousOn_id.rpow_const fun s hs ↦ Or.inl (by linarith [hs.1] : s ≠ 0))).pow 2)).log
      fun s _ ↦ (by nlinarith [sq_nonneg (Real.exp (s / (p - 1)) * s ^ (-a / (p - 1)))] :
        0 < 2 + (Real.exp (s / (p - 1)) * s ^ (-a / (p - 1))) ^ 2).ne'
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := S₁)).exists_bound_of_continuousOn hcont
  let c₀ : ℝ := min (1 / (2 * (p - 1))) (Real.log 2 / S₁)
  let C₂ : ℝ := max (4 / (p - 1)) (max M₀ 1)
  have hS₁_pos : 0 < S₁ := lt_of_lt_of_le (by norm_num) (le_max_left (2 : ℝ) _)
  refine ⟨c₀, lt_min (by positivity) (div_pos (Real.log_pos (by norm_num)) hS₁_pos),
    C₂, by positivity, fun s hs z ↦ ?_⟩
  have hs0 : 0 < s := by linarith
  have hphi_pos := scalingPhi_pos p a hs0
  have hup : Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2) / s ≤ C₂ + Real.log (2 + z ^ 2) := by
    have hlog_add : Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2) ≤
        Real.log (2 + (scalingPhi p a s) ^ 2) + Real.log (1 + z ^ 2) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity)
        (by nlinarith [sq_nonneg (scalingPhi p a s), sq_nonneg z])
    have h1 : Real.log (2 + (scalingPhi p a s) ^ 2) / s ≤ C₂ := by
      by_cases hle : s ≤ S₁
      · have hb := hM₀ s ⟨hs, hle⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (log_two_add_sq_pos _).le] at hb
        exact (div_le_div_of_nonneg_left (log_two_add_sq_pos _).le zero_lt_one hs).trans
          (by rw [div_one]; exact hb.trans (le_trans (le_max_left _ _) (le_max_right _ _)))
      · exact ((div_le_iff₀ hs0).mpr (by
          linarith [(hS₁ s (le_of_not_ge hle)).2.2,
            show 4 / (p - 1) * s = 4 * s / (p - 1) by ring])).trans (le_max_left _ _)
    have h2 : Real.log (1 + z ^ 2) / s ≤ Real.log (2 + z ^ 2) :=
      (div_le_div_of_nonneg_left (Real.log_nonneg (by nlinarith [sq_nonneg z]))
        zero_lt_one hs).trans (by rw [div_one]; exact Real.log_le_log (by positivity) (by linarith))
    exact (div_le_div_of_nonneg_right hlog_add hs0.le).trans (by rw [add_div]; linarith)
  have hlo_small : s ≤ S₁ → c₀ * s ≤ Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2) := fun hle ↦
    calc c₀ * s ≤ (Real.log 2 / S₁) * s := mul_le_mul_of_nonneg_right (min_le_right _ _) hs0.le
      _ ≤ (Real.log 2 / S₁) * S₁ :=
          mul_le_mul_of_nonneg_left hle (div_nonneg (Real.log_pos (by norm_num)).le hS₁_pos.le)
      _ = Real.log 2 := div_mul_cancel₀ _ hS₁_pos.ne'
      _ ≤ _ := by rw [← mul_pow]; exact log_two_le_log_two_add_sq _
  have hlo1 : 1 ≤ scalingPhi p a s * z ^ 2 →
      c₀ * s ≤ Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2) := fun hge ↦ by
    by_cases hle : s ≤ S₁
    · exact hlo_small hle
    · exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) hs0.le).trans_eq (by ring)).trans
        ((hS₁ s (le_of_not_ge hle)).2.1.trans
          (Real.log_le_log hphi_pos (by nlinarith [mul_le_mul_of_nonneg_left hge hphi_pos.le])))
  refine ⟨hup, hlo1, fun hz ↦ ?_⟩
  by_cases hle : s ≤ S₁
  · exact hlo_small hle
  · exact hlo1 (by have := (hS₁ s (le_of_not_ge hle)).1
                   have : 1 ≤ z ^ 2 := by rw [← sq_abs]; nlinarith
                   nlinarith)

private lemma exists_scaled_correction_bound {p : ℝ} (hp : 1 < p) (a : ℝ) (k : ℕ) :
    ∃ C > 0, ∀ s ≥ (1 : ℝ), ∀ z : ℝ,
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          (1 + scalingPhi p a s * z * nonlinearity p a (scalingPhi p a s * z) /
            (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ k) ≤
        C * Real.exp (-s) + C / s ^ (a + (k : ℝ)) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a := by
  have hpm : 0 < p - 1 := by linarith
  have hp1 : 0 < p + 1 := by linarith
  let δ : ℝ := 1 / ((p + 1) * (p - 1)); have hδ : 0 < δ := by positivity
  obtain ⟨M₁, hM₁_pos, hM₁⟩ :=
    exists_rpow_mul_exp_neg_le (2 * a / (p - 1)) (b := 2 / (p - 1)) (by positivity)
  obtain ⟨M₂, hM₂_pos, hM₂⟩ :=
    exists_rpow_mul_exp_neg_le (2 * a / (p - 1) + max 0 (a - k)) (b := 1 / (p - 1)) (by positivity)
  let Klog : ℝ := Real.log 3 + 2 * δ
  have hKlog : 0 < Klog := add_pos (Real.log_pos (by norm_num)) (by positivity)
  let Mlog : ℝ := (Real.log 2) ^ (a - k) + Klog ^ (a - k)
  have hMlog : 0 ≤ Mlog := add_nonneg (Real.rpow_nonneg (Real.log_pos (by norm_num)).le _)
    (Real.rpow_nonneg hKlog.le _)
  let C : ℝ := max (M₁ + Mlog * M₂) ((2 * δ) ^ (-(k : ℝ)))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun s hs z ↦ ?_⟩
  have hs0 : 0 < s := by linarith
  let u : ℝ := scalingPhi p a s * z; let L : ℝ := Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)
  let W : ℝ := Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))
  have hu2 : (scalingPhi p a s) ^ 2 * z ^ 2 = u ^ 2 := by dsimp only [u]; ring
  have hL : 0 < L := by dsimp only [L]; rw [hu2]; exact log_two_add_sq_pos u
  have hterm1 : W ≤ M₁ * Real.exp (-s) := by
    dsimp only [W]
    rw [show Real.exp (-(p + 1) * s / (p - 1)) = Real.exp (-(2 / (p - 1)) * s) * Real.exp (-s) by
      rw [← Real.exp_add]; congr 1; field_simp [hpm.ne']; ring]
    nlinarith [hM₁ s hs, Real.exp_pos (-s)]
  change W * (1 + u * nonlinearity p a u / L ^ k) ≤
    C * Real.exp (-s) + C / s ^ (a + (k : ℝ)) * |z| ^ (p + 1) * L ^ a
  by_cases hu : |u| ≤ Real.exp (δ * s)
  · have hlog_hi : L ≤ Klog * s := by
      have hsq : u ^ 2 ≤ Real.exp (2 * δ * s) := by
        rw [← sq_abs u, show Real.exp (2 * δ * s) = (Real.exp (δ * s)) ^ 2 by
          rw [← Real.exp_nat_mul]; congr 1; ring]
        exact pow_le_pow_left₀ (abs_nonneg u) hu 2
      calc L ≤ Real.log (3 * Real.exp (2 * δ * s)) := by
            dsimp only [L]; rw [hu2]; exact Real.log_le_log (by positivity)
              (by linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * δ * s)])
        _ = Real.log 3 + 2 * δ * s := by
            rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ Klog * s := by dsimp only [Klog]; nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
    have hlog_pow : L ^ (a - (k : ℝ)) ≤ Mlog * s ^ max 0 (a - k) :=
      rpow_le_const_mul_rpow_max hKlog hs
        (by dsimp only [L]; rw [hu2]; exact log_two_le_log_two_add_sq u) hlog_hi
    have hu_rpow : |u| ^ (p + 1) ≤ Real.exp (s / (p - 1)) :=
      (Real.rpow_le_rpow (abs_nonneg u) hu hp1.le).trans_eq
        (by rw [← Real.exp_mul]; congr 1; dsimp only [δ]; field_simp [hp1.ne', hpm.ne'])
    have huf : u * nonlinearity p a u / L ^ k = |u| ^ (p + 1) * L ^ (a - (k : ℝ)) := by
      rw [mul_nonlinearity_eq hp]; dsimp only [L]; rw [hu2, mul_div_assoc,
        ← Real.rpow_natCast (Real.log (2 + u ^ 2)) k, ← Real.rpow_sub (log_two_add_sq_pos u)]
    have hexp2 : Real.exp (-(p + 1) * s / (p - 1)) * Real.exp (s / (p - 1)) =
        Real.exp (-(1 / (p - 1)) * s) * Real.exp (-s) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hpm.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul hu_rpow hlog_pow (Real.rpow_nonneg hL.le _) (Real.exp_pos _).le)
      (by dsimp only [W]; positivity : 0 ≤ W)
    have heq : W * (Real.exp (s / (p - 1)) * (Mlog * s ^ max 0 (a - k))) =
        Mlog * (s ^ (2 * a / (p - 1) + max 0 (a - k)) * Real.exp (-(1 / (p - 1)) * s)) *
          Real.exp (-s) := by
      dsimp only [W]; rw [Real.rpow_add hs0]
      linear_combination Mlog * s ^ (2 * a / (p - 1)) * s ^ max 0 (a - k) * hexp2
    have hM2b := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM₂ s hs) hMlog) (Real.exp_pos (-s)).le
    have hnn : 0 ≤ C / s ^ (a + (k : ℝ)) * |z| ^ (p + 1) * L ^ a := by positivity
    rw [mul_add, mul_one, huf]
    nlinarith [le_max_left (M₁ + Mlog * M₂) ((2 * δ) ^ (-(k : ℝ))), Real.exp_pos (-s)]
  · push Not at hu
    have hlog_lo : 2 * δ * s ≤ L := by
      have hsq : Real.exp (2 * δ * s) < u ^ 2 := by
        rw [← sq_abs u, show Real.exp (2 * δ * s) = (Real.exp (δ * s)) ^ 2 by
          rw [← Real.exp_nat_mul]; congr 1; ring]
        exact pow_lt_pow_left₀ hu (Real.exp_pos _).le (by norm_num)
      calc 2 * δ * s = Real.log (Real.exp (2 * δ * s)) := (Real.log_exp _).symm
        _ ≤ L := by dsimp only [L]; rw [hu2]; exact Real.log_le_log (Real.exp_pos _) (by linarith)
    have hinv_le : (L ^ k)⁻¹ ≤ (2 * δ) ^ (-(k : ℝ)) * (s ^ k)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← mul_inv]
      exact inv_anti₀ (by positivity)
        (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlog_lo k)
    have hterm2 : W * (u * nonlinearity p a u / L ^ k) ≤
        C / s ^ (a + (k : ℝ)) * |z| ^ (p + 1) * L ^ a := by
      rw [mul_div_assoc', show W * (u * nonlinearity p a u) = s ^ (-a) * |z| ^ (p + 1) * L ^ a from
        scaling_nonlinearity_identity hp a hs0 z, div_eq_mul_inv]
      have hspow : s ^ (-a) * (s ^ k)⁻¹ = (s ^ (a + (k : ℝ)))⁻¹ := by
        rw [Real.rpow_add hs0, Real.rpow_natCast, Real.rpow_neg hs0.le, mul_inv]
      calc _ ≤ (s ^ (-a) * |z| ^ (p + 1) * L ^ a) * ((2 * δ) ^ (-(k : ℝ)) * (s ^ k)⁻¹) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = (2 * δ) ^ (-(k : ℝ)) / s ^ (a + (k : ℝ)) * |z| ^ (p + 1) * L ^ a := by
            rw [div_eq_mul_inv, ← hspow]; ring
        _ ≤ _ := by have : (2 * δ) ^ (-(k : ℝ)) ≤ C := le_max_right _ _; gcongr
    rw [mul_add, mul_one]
    have hM1C : M₁ ≤ C := le_trans (by nlinarith) (le_max_left _ _)
    nlinarith [Real.exp_pos (-s)]

private lemma exists_scaled_of_pointwise_corr {p : ℝ} (hp : 1 < p) (a : ℝ) (k : ℕ) {G : ℝ → ℝ}
    {K : ℝ} (hK : 0 < K)
    (hG : ∀ u : ℝ, |G u| ≤ K * (1 + u * nonlinearity p a u / (Real.log (2 + u ^ 2)) ^ k)) :
    ∃ C > 0, ∀ s ≥ (1 : ℝ), ∀ z : ℝ,
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) * |G (scalingPhi p a s * z)| ≤
        C * Real.exp (-s) + C / s ^ (a + (k : ℝ)) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a := by
  obtain ⟨C₀, hC₀, hC₀b⟩ := exists_scaled_correction_bound hp a k
  refine ⟨K * C₀, mul_pos hK hC₀, fun s hs z ↦ ?_⟩
  have h1 := hG (scalingPhi p a s * z); rw [mul_pow] at h1
  have hfac : 0 ≤ Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) := by
    have : 0 < s := by linarith
    positivity
  have hm1 := mul_le_mul_of_nonneg_left h1 hfac
  have hm2 := mul_le_mul_of_nonneg_left (hC₀b s hs z) hK.le
  have hdist : K * (C₀ * Real.exp (-s) + C₀ / s ^ (a + (k : ℝ)) * |z| ^ (p + 1) *
      (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a) =
      K * C₀ * Real.exp (-s) + K * C₀ / s ^ (a + (k : ℝ)) * |z| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a := by ring
  linarith

/-- Repaired Lemma `\label{lemm:esth}`, Eq. `\eqref{equiv2}` in the scaled form used in
Sections 2–3 (valid for all $a \in \mathbb{R}$). -/
theorem exists_scaled_potentialFirstCorr_bound {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ∃ C > 0, ∀ s ≥ (1 : ℝ), ∀ z : ℝ,
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          |potentialFirstCorr p a (scalingPhi p a s * z)| ≤
        C * Real.exp (-s) + C / s ^ (a + 1) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a := by
  simpa only [Nat.cast_one] using exists_scaled_of_pointwise_corr hp a 1
    (K := 2 * |a| / (p + 1) ^ 2 + 1) (by positivity) fun u ↦ by
      have hlog := log_two_add_sq_pos u
      have h1 : |potentialFirstCorr p a u| =
          (2 * |a| / (p + 1) ^ 2) * (|u| ^ (p + 1) * (Real.log (2 + u ^ 2)) ^ (a - 1)) := by
        rw [potentialFirstCorr_def, abs_mul, abs_mul, abs_neg, abs_div, abs_mul,
          abs_of_pos (by norm_num), abs_of_pos (by positivity : 0 < (p + 1) ^ 2),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _),
          abs_of_nonneg (Real.rpow_nonneg hlog.le _)]; ring
      have h2 : u * nonlinearity p a u / (Real.log (2 + u ^ 2)) ^ 1 =
          |u| ^ (p + 1) * (Real.log (2 + u ^ 2)) ^ (a - 1) := by
        rw [mul_nonlinearity_eq hp, pow_one, mul_div_assoc, Real.rpow_sub_one hlog.ne' a]
      rw [h1, h2]
      have hnn : 0 ≤ |u| ^ (p + 1) * (Real.log (2 + u ^ 2)) ^ (a - 1) := by positivity
      have hK : 0 ≤ 2 * |a| / (p + 1) ^ 2 := by positivity
      nlinarith

/-- Repaired Lemma `\label{lemm:esth}`, Eq. `\eqref{equiv3}` in the scaled form used in
Sections 2–3 (valid for all $a \in \mathbb{R}$). -/
theorem exists_scaled_potentialSecondCorr_bound {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ∃ C > 0, ∀ s ≥ (1 : ℝ), ∀ z : ℝ,
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          |potentialSecondCorr p a (scalingPhi p a s * z)| ≤
        C * Real.exp (-s) + C / s ^ (a + 2) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a := by
  obtain ⟨K, hK, hKb⟩ := exists_abs_potentialSecondCorr_le hp a
  simpa only [Nat.cast_ofNat] using exists_scaled_of_pointwise_corr hp a 2 hK hKb

/-- Scaled bound on $|F(\phi(s) z) - \frac{\phi(s) z f(\phi(s) z)}{p + 1}|$ combining
`exists_scaled_potentialFirstCorr_bound` and `exists_scaled_potentialSecondCorr_bound`. -/
theorem exists_scaled_potential_sub_main_bound {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ∃ C > 0, ∀ s ≥ (1 : ℝ), ∀ z : ℝ,
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          |potential p a (scalingPhi p a s * z) -
            scalingPhi p a s * z * nonlinearity p a (scalingPhi p a s * z) / (p + 1)| ≤
        C * Real.exp (-s) + C / s ^ (a + 1) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_scaled_potentialFirstCorr_bound hp a
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_scaled_potentialSecondCorr_bound hp a
  refine ⟨C₁ + C₂, add_pos hC₁_pos hC₂_pos, fun s hs z ↦ ?_⟩
  have hs0 : 0 < s := by linarith
  let L : ℝ := Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)
  have hL : 0 ≤ L := by dsimp only [L]; rw [← mul_pow]; exact (log_two_add_sq_pos _).le
  have htri : |potential p a (scalingPhi p a s * z) -
      scalingPhi p a s * z * nonlinearity p a (scalingPhi p a s * z) / (p + 1)| ≤
      |potentialFirstCorr p a (scalingPhi p a s * z)| +
        |potentialSecondCorr p a (scalingPhi p a s * z)| := by
    rw [show potential p a (scalingPhi p a s * z) -
      scalingPhi p a s * z * nonlinearity p a (scalingPhi p a s * z) / (p + 1) =
      potentialFirstCorr p a (scalingPhi p a s * z) +
        potentialSecondCorr p a (scalingPhi p a s * z) by rw [potentialSecondCorr_def]; ring]
    exact abs_add_le _ _
  have hdiv : C₂ / s ^ (a + 2) ≤ C₂ / s ^ (a + 1) := div_le_div_of_nonneg_left hC₂_pos.le
    (Real.rpow_pos_of_pos hs0 _) (Real.rpow_le_rpow_of_exponent_le hs (by linarith))
  have h3 := mul_le_mul_of_nonneg_left htri
    (by positivity : 0 ≤ Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)))
  have h4 := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ |z| ^ (p + 1) * L ^ a)
  rw [mul_add] at h3; have h1 := hC₁ s hs z; have h2 := hC₂ s hs z
  have hcomb : (C₁ + C₂) / s ^ (a + 1) * |z| ^ (p + 1) * L ^ a =
      C₁ / s ^ (a + 1) * |z| ^ (p + 1) * L ^ a + C₂ / s ^ (a + 1) * (|z| ^ (p + 1) * L ^ a) := by
    ring
  change _ ≤ (C₁ + C₂) * Real.exp (-s) + (C₁ + C₂) / s ^ (a + 1) * |z| ^ (p + 1) * L ^ a
  rw [add_mul, hcomb]
  linarith [show C₂ / s ^ (a + 2) * |z| ^ (p + 1) * L ^ a =
    C₂ / s ^ (a + 2) * (|z| ^ (p + 1) * L ^ a) by ring]

/-- Erratum witness for unscaled `\eqref{equiv2}`: for every $p > 1$ and $a < 0$, the unscaled
bound $F_1(\phi(s) z) \le C + C \frac{\phi(s) z}{s} f(\phi(s) z)$ fails. -/
theorem not_unscaled_potentialFirstCorr_bound_of_neg {p a : ℝ} (hp : 1 < p) (ha : a < 0) :
    ¬ ∃ C > 0, ∀ s ≥ (1 : ℝ), ∀ z : ℝ,
      potentialFirstCorr p a (scalingPhi p a s * z) ≤
        C + C * (scalingPhi p a s * z / s) * nonlinearity p a (scalingPhi p a s * z) := by
  rintro ⟨C, hC_pos, hbound⟩
  have hcoef : 0 < -(2 * a / (p + 1) ^ 2) :=
    neg_pos.mpr (div_neg_of_neg_of_pos (by linarith) (by positivity))
  have hgrow : Tendsto (fun u : ℝ ↦ potentialFirstCorr p a u) atTop atTop := by
    have h0 := tendsto_log_two_add_sq_rpow_div_rpow_atTop (1 - a) (by linarith : 0 < p + 1)
    have hinv : Tendsto (fun u : ℝ ↦ u ^ (p + 1) * (Real.log (2 + u ^ 2)) ^ (a - 1))
        atTop atTop := by
      refine (Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
          (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
              exact div_pos (Real.rpow_pos_of_pos (log_two_add_sq_pos u) _)
                (Real.rpow_pos_of_pos hu _)))).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      dsimp only [Pi.inv_apply]
      rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg (log_two_add_sq_pos u).le]; ring_nf
    refine (Tendsto.const_mul_atTop hcoef hinv).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [potentialFirstCorr_def, abs_of_pos hu, mul_assoc]
  obtain ⟨u, _, hu_big⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hgrow.eventually_gt_atTop (2 * C))).exists
  let s : ℝ := max 1 (u * nonlinearity p a u + 1)
  have hs0 : 0 < s := by linarith [le_max_left (1 : ℝ) (u * nonlinearity p a u + 1)]
  have hspec := hbound s (le_max_left _ _) (u / scalingPhi p a s)
  rw [mul_div_cancel₀ u (scalingPhi_pos p a hs0).ne'] at hspec
  have hlt : u * nonlinearity p a u / s < 1 :=
    (div_lt_one hs0).mpr (lt_of_lt_of_le (lt_add_one (u * nonlinearity p a u)) (le_max_right _ _))
  have : C * (u / s) * nonlinearity p a u < C := by
    rw [show C * (u / s) * nonlinearity p a u = C * (u * nonlinearity p a u / s) by ring]; nlinarith
  linarith

private lemma exists_scaled_rpow_log_upper {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (a : ℝ) :
    ∃ C > 0, ∀ ε > 0, ∃ Cε > 0, ∀ s ≥ (1 : ℝ), ∀ z : ℝ,
      s ^ (-a) * |z| ^ q * (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a ≤
        Cε + C * |z| ^ (q + ε) := by
  have hpm : 0 < p - 1 := by linarith
  obtain ⟨c₀, hc₀_pos, C₂, hC₂_pos, hlog⟩ := exists_log_scaled_bounds hp a
  refine ⟨max 1 (c₀ ^ a), by positivity, fun ε hε ↦ ?_⟩
  let C : ℝ := max 1 (c₀ ^ a)
  rcases le_or_gt 0 a with ha | ha
  · obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp
      (tendsto_const_add_log_rpow_div_rpow hC₂_pos ha hε) 1 zero_lt_one)
    let R : ℝ := max 1 R₀
    refine ⟨(C₂ + Real.log (2 + R ^ 2)) ^ a * R ^ q + 1, by
      have := log_two_add_sq_pos R; positivity, fun s hs z ↦ ?_⟩
    have hs0 : 0 < s := by linarith
    have hlog_pos : 0 < Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2) := by
      rw [← mul_pow]; exact log_two_add_sq_pos _
    rw [scaled_log_div_rpow_eq p a q hs0 z]
    have hL_pow : (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2) / s) ^ a ≤
        (C₂ + Real.log (2 + |z| ^ 2)) ^ a := by
      rw [sq_abs]; exact Real.rpow_le_rpow (div_nonneg hlog_pos.le hs0.le) (hlog s hs z).1 ha
    by_cases hz : |z| ≤ R
    · have hlogR : Real.log (2 + |z| ^ 2) ≤ Real.log (2 + R ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith [abs_nonneg z])
      have h1 := Real.rpow_le_rpow (by linarith [log_two_add_sq_pos |z|])
        (by linarith : C₂ + Real.log (2 + |z| ^ 2) ≤ C₂ + Real.log (2 + R ^ 2)) ha
      have hprod := mul_le_mul (hL_pow.trans h1) (Real.rpow_le_rpow (abs_nonneg z) hz hq.le)
        (by positivity) (Real.rpow_nonneg (by linarith [log_two_add_sq_pos R]) a)
      linarith [show 0 ≤ C * |z| ^ (q + ε) by positivity]
    · have hzR : R ≤ |z| := le_of_not_ge hz
      have hz0 : 0 < |z| := lt_of_lt_of_le (by positivity) hzR
      have h1 := hR₀ |z| (le_trans (le_max_right 1 R₀) hzR)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (by have := log_two_add_sq_pos |z|; positivity)] at h1
      have hprod : (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2) / s) ^ a * |z| ^ q ≤
          |z| ^ (q + ε) :=
        (mul_le_mul_of_nonneg_right
          (hL_pow.trans ((div_lt_one (Real.rpow_pos_of_pos hz0 ε)).mp h1).le)
          (by positivity)).trans_eq (by rw [← Real.rpow_add hz0, add_comm])
      have : 0 ≤ (C₂ + Real.log (2 + R ^ 2)) ^ a * R ^ q + 1 := by
        have := log_two_add_sq_pos R; positivity
      nlinarith [le_max_left (1 : ℝ) (c₀ ^ a), Real.rpow_nonneg (abs_nonneg z) (q + ε)]
  · obtain ⟨M, _, hM⟩ := exists_rpow_mul_exp_neg_le (-a + a * q / (2 * (p - 1)))
      (b := q / (2 * (p - 1))) (by positivity)
    let Cε : ℝ := max (c₀ ^ a) ((Real.log 2) ^ a * M) + 1
    refine ⟨Cε, by dsimp only [Cε]; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity,
      fun s hs z ↦ ?_⟩
    have hs0 : 0 < s := by linarith
    by_cases hphi : 1 ≤ scalingPhi p a s * z ^ 2
    · have hLa := Real.rpow_le_rpow_of_nonpos hc₀_pos
        ((le_div_iff₀ hs0).mpr ((hlog s hs z).2.1 hphi)) ha.le
      have hlhs : s ^ (-a) * |z| ^ q * (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a ≤
          c₀ ^ a * |z| ^ q := by
        rw [scaled_log_div_rpow_eq p a q hs0 z]
        exact mul_le_mul_of_nonneg_right hLa (by positivity)
      by_cases hz1 : |z| ≤ 1
      · have hzq := Real.rpow_le_one (abs_nonneg z) hz1 hq.le
        have hle : c₀ ^ a ≤ Cε := by
          dsimp only [Cε]; linarith [le_max_left (c₀ ^ a) ((Real.log 2) ^ a * M)]
        nlinarith [Real.rpow_pos_of_pos hc₀_pos a, show 0 ≤ C * |z| ^ (q + ε) by positivity]
      · have h1 : c₀ ^ a * |z| ^ q ≤ C * |z| ^ (q + ε) := mul_le_mul (le_max_right _ _)
          (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hz1) (by linarith : q ≤ q + ε))
          (by positivity) (by positivity)
        have hCε_nn : 0 ≤ Cε := by
          dsimp only [Cε]; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
        linarith
    · push Not at hphi; have hphi_pos := scalingPhi_pos p a hs0
      have hz_q := abs_rpow_le_of_mul_sq_le_one hphi_pos hq hphi.le
      have hlog_a : (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a ≤ (Real.log 2) ^ a := by
        rw [← mul_pow]; exact Real.rpow_le_rpow_of_nonpos (Real.log_pos (by norm_num))
          (log_two_le_log_two_add_sq _) ha.le
      have hstep1 : s ^ (-a) * |z| ^ q * (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a ≤
          s ^ (-a) * (scalingPhi p a s) ^ (-q / 2) * (Real.log 2) ^ a :=
        mul_le_mul (mul_le_mul_of_nonneg_left hz_q (Real.rpow_nonneg hs0.le (-a))) hlog_a
          (by rw [← mul_pow]; exact Real.rpow_nonneg (log_two_add_sq_pos _).le a)
          (mul_nonneg (Real.rpow_nonneg hs0.le (-a)) (Real.rpow_nonneg hphi_pos.le _))
      have hstep2 : s ^ (-a) * (scalingPhi p a s) ^ (-q / 2) * (Real.log 2) ^ a =
          (Real.log 2) ^ a *
            (s ^ (-a + a * q / (2 * (p - 1))) * Real.exp (-(q / (2 * (p - 1))) * s)) := by
        rw [scalingPhi_rpow p a (-q / 2) hs0, Real.rpow_add hs0,
          show -q / 2 * s / (p - 1) = -(q / (2 * (p - 1))) * s by field_simp [hpm.ne'],
          show -a * (-q / 2) / (p - 1) = a * q / (2 * (p - 1)) by field_simp [hpm.ne']]; ring
      have hstep3 := mul_le_mul_of_nonneg_left (hM s hs)
        (Real.rpow_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le a)
      have hle : (Real.log 2) ^ a * M ≤ Cε := by
        dsimp only [Cε]; linarith [le_max_right (c₀ ^ a) ((Real.log 2) ^ a * M)]
      linarith [show 0 ≤ C * |z| ^ (q + ε) by positivity]

private lemma exists_scaled_rpow_log_lower_of_one_le {p q : ℝ} (hp : 1 < p) (a : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ s ≥ (1 : ℝ), ∀ z : ℝ, 1 ≤ |z| →
      c * |z| ^ (q - ε) ≤
        s ^ (-a) * |z| ^ q * (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a := by
  obtain ⟨c₀, hc₀_pos, C₂, hC₂_pos, hlog⟩ := exists_log_scaled_bounds hp a
  rcases le_or_gt 0 a with ha | ha
  · refine ⟨c₀ ^ a, Real.rpow_pos_of_pos hc₀_pos a, fun s hs z hz1 ↦ ?_⟩
    have hs0 : 0 < s := by linarith
    have hLa := Real.rpow_le_rpow hc₀_pos.le ((le_div_iff₀ hs0).mpr ((hlog s hs z).2.2 hz1)) ha
    have hLnn : 0 ≤ (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2) / s) ^ a := by
      have : 0 < Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2) := by
        rw [← mul_pow]; exact log_two_add_sq_pos _
      positivity
    rw [scaled_log_div_rpow_eq p a q hs0 z]
    exact mul_le_mul hLa (Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)) (by positivity) hLnn
  · obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp
      (tendsto_const_add_log_rpow_div_rpow hC₂_pos (by linarith : 0 ≤ -a) hε) 1 zero_lt_one)
    let R : ℝ := max 1 R₀
    have hcont : ContinuousOn (fun u : ℝ ↦ (C₂ + Real.log (2 + u ^ 2)) ^ (-a) / u ^ ε) (Icc 1 R) :=
      ((continuous_const.add continuous_log_two_add_sq).rpow_const fun u ↦
        Or.inl (by linarith [log_two_add_sq_pos u] :
          C₂ + Real.log (2 + u ^ 2) ≠ 0)).continuousOn.div
        (continuousOn_id.rpow_const fun u hu ↦ Or.inl (by linarith [hu.1] : u ≠ 0))
        fun u hu ↦ (Real.rpow_pos_of_pos (by linarith [hu.1]) ε).ne'
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := R)).exists_bound_of_continuousOn hcont
    let M : ℝ := max 1 M₀
    refine ⟨M⁻¹, inv_pos.mpr (by positivity), fun s hs z hz1 ↦ ?_⟩
    have hs0 : 0 < s := by linarith
    have hz0 : 0 < |z| := by linarith
    have hlog_pos : 0 < Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2) := by
      rw [← mul_pow]; exact log_two_add_sq_pos _
    have hbd : (C₂ + Real.log (2 + |z| ^ 2)) ^ (-a) / |z| ^ ε ≤ M := by
      by_cases hle : |z| ≤ R
      · have h := hM₀ |z| ⟨hz1, hle⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (by have := log_two_add_sq_pos |z|; positivity)] at h
        exact h.trans (le_max_right 1 M₀)
      · have h1 := hR₀ |z| (le_trans (le_max_right 1 R₀) (le_of_not_ge hle))
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (by have := log_two_add_sq_pos |z|; positivity)] at h1
        exact h1.le.trans (le_max_left 1 M₀)
    have hinv : M⁻¹ ≤ (C₂ + Real.log (2 + |z| ^ 2)) ^ a * |z| ^ ε := by
      have hpos_C : 0 < C₂ + Real.log (2 + |z| ^ 2) := by linarith [log_two_add_sq_pos |z|]
      have h2 := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (Real.rpow_pos_of_pos hz0 ε)).mp hbd) (Real.rpow_nonneg hpos_C.le a)
      rw [← Real.rpow_add hpos_C, add_neg_cancel, Real.rpow_zero] at h2
      exact (inv_le_iff_one_le_mul₀' (by positivity)).mpr (by linarith)
    have hLa : (C₂ + Real.log (2 + |z| ^ 2)) ^ a ≤
        (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2) / s) ^ a := by
      rw [sq_abs]; exact Real.rpow_le_rpow_of_nonpos (div_pos hlog_pos hs0) (hlog s hs z).1 ha.le
    rw [scaled_log_div_rpow_eq p a q hs0 z]
    calc M⁻¹ * |z| ^ (q - ε)
        ≤ ((C₂ + Real.log (2 + |z| ^ 2)) ^ a * |z| ^ ε) * |z| ^ (q - ε) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = (C₂ + Real.log (2 + |z| ^ 2)) ^ a * |z| ^ q := by
          rw [mul_assoc, ← Real.rpow_add hz0, add_sub_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right hLa (by positivity)

private lemma exists_scaled_rpow_log_lower {p q : ℝ} (hp : 1 < p) (a : ℝ)
    {ε K : ℝ} (hε : ε ∈ Ioo 0 q) (hK : 0 < K) :
    ∃ Cε > 0, ∀ s ≥ (1 : ℝ), ∀ z : ℝ,
      |z| ^ (q - ε) ≤
        K * (s ^ (-a) * |z| ^ q * (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a) + Cε := by
  obtain ⟨c, hc_pos, hc⟩ := exists_scaled_rpow_log_lower_of_one_le (q := q) hp a (half_pos hε.1)
  let R : ℝ := max 1 ((K * c)⁻¹ ^ (2 / ε))
  refine ⟨R ^ (q - ε) + 1, by positivity, fun s hs z ↦ ?_⟩
  have hqε : 0 < q - ε := by linarith [hε.2]
  by_cases hz : |z| ≤ R
  · have hnn : 0 ≤ K * (s ^ (-a) * |z| ^ q *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a) := by
      have : 0 < s := by linarith
      have : 0 ≤ Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2) := by
        rw [← mul_pow]; exact (log_two_add_sq_pos _).le
      positivity
    linarith [Real.rpow_le_rpow (abs_nonneg z) hz hqε.le]
  · have hzR : R ≤ |z| := le_of_not_ge hz; have hz1 : 1 ≤ |z| := le_trans (le_max_left _ _) hzR
    have hz0 : 0 < |z| := by linarith
    have hz_half : (K * c)⁻¹ ≤ |z| ^ (ε / 2) :=
      (by rw [← Real.rpow_mul (by positivity),
        show (2 / ε) * (ε / 2) = 1 by field_simp [hε.1.ne'], Real.rpow_one] :
        (K * c)⁻¹ = ((K * c)⁻¹ ^ (2 / ε)) ^ (ε / 2)).trans_le
        (Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hzR) (half_pos hε.1).le)
    have h1le : 1 ≤ K * c * |z| ^ (ε / 2) := by
      have := mul_le_mul_of_nonneg_left hz_half (by positivity : 0 ≤ K * c)
      rwa [mul_inv_cancel₀ (by positivity)] at this
    have hmul : |z| ^ (q - ε) ≤ K * (c * |z| ^ (q - ε / 2)) := by
      have := mul_le_mul_of_nonneg_left h1le (Real.rpow_nonneg hz0.le (q - ε))
      rw [mul_one, show |z| ^ (q - ε) * (K * c * |z| ^ (ε / 2)) =
        K * (c * (|z| ^ (q - ε) * |z| ^ (ε / 2))) by ring, ← Real.rpow_add hz0,
        show q - ε + ε / 2 = q - ε / 2 by ring] at this; exact this
    linarith [mul_le_mul_of_nonneg_left (hc s hs z hz1) hK.le,
      show 0 ≤ R ^ (q - ε) + 1 by positivity]

/-- Lemma `\label{lemm:esth}`, Eq. `\eqref{equiv44}`: upper power bound on the scaled
nonlinearity with leading constant independent of $\varepsilon$. -/
theorem exists_scaled_nonlinearity_upper {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ∃ C > 0, ∀ ε ∈ Ioo 0 (p - 1), ∃ Cε > 0, ∀ s ≥ (1 : ℝ), ∀ z : ℝ,
      Real.exp (-p * s / (p - 1)) * s ^ (a / (p - 1)) *
          |nonlinearity p a (scalingPhi p a s * z)| ≤
        Cε + C * |z| ^ (p + ε) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_scaled_rpow_log_upper hp (by linarith : 0 < p) a
  refine ⟨C, hC_pos, fun ε hε ↦ ?_⟩
  obtain ⟨Cε, hCε_pos, hCε⟩ := hC ε hε.1
  exact ⟨Cε, hCε_pos, fun s hs z ↦ by
    rw [scaling_abs_nonlinearity_identity hp a (by linarith) z]; exact hCε s hs z⟩

/-- Lemma `\label{lemm:esth}`, Eq. `\eqref{equiv44bis}`: lower power bound on the scaled
nonlinearity. -/
theorem exists_scaled_nonlinearity_lower {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ∃ C > 0, ∀ ε ∈ Ioo 0 (p - 1), ∃ Cε > 0, ∀ s ≥ (1 : ℝ), ∀ z : ℝ,
      |z| ^ (p - ε) ≤
        C * Real.exp (-p * s / (p - 1)) * s ^ (a / (p - 1)) *
            |nonlinearity p a (scalingPhi p a s * z)| + Cε := by
  refine ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩
  obtain ⟨Cε, hCε_pos, hCε⟩ :=
    exists_scaled_rpow_log_lower (q := p) hp a ⟨hε.1, by linarith [hε.2]⟩ zero_lt_one
  exact ⟨Cε, hCε_pos, fun s hs z ↦ by
    have h := hCε s hs z
    rw [one_mul, ← scaling_abs_nonlinearity_identity hp a (by linarith) z] at h
    simpa [mul_assoc] using h⟩

/-- Scaled two-sided equivalence (`\eqref{equiv1}` + `\eqref{id1}`) between
$e^{-(p+1)s/(p-1)} s^{2a/(p-1)} F(\phi(s) z)$ and $s^{-a} |z|^{p+1} \log^a(2 + \phi(s)^2 z^2)$. -/
theorem exists_scaled_potential_equiv_bounds {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ∃ C > 0, ∀ s ≥ (1 : ℝ), ∀ z : ℝ,
      C⁻¹ * (s ^ (-a) * |z| ^ (p + 1) * (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a) ≤
        Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
            potential p a (scalingPhi p a s * z) + C * Real.exp (-s) ∧
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          potential p a (scalingPhi p a s * z) ≤
        C * Real.exp (-s) +
          C * (s ^ (-a) * |z| ^ (p + 1) * (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_potential_equiv_bounds hp a
  obtain ⟨M, hM_pos, hM⟩ := exists_rpow_mul_exp_neg_le (2 * a / (p - 1))
    (b := 2 / (p - 1)) (div_pos two_pos (sub_pos.mpr hp))
  let C : ℝ := max C₀ (C₀ * M)
  refine ⟨C, lt_of_lt_of_le hC₀_pos (le_max_left _ _), fun s hs z ↦ ?_⟩
  have hs0 : 0 < s := by linarith
  have hpm : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hM' : Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) ≤ M * Real.exp (-s) := by
    have hexp : Real.exp (-(p + 1) * s / (p - 1)) =
        Real.exp (-(2 / (p - 1)) * s) * Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1; field_simp [hpm]; ring
    rw [hexp, mul_assoc, mul_comm (Real.exp (-s)) (s ^ (2 * a / (p - 1))), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by rw [mul_comm (Real.exp _)]; exact hM s hs) (Real.exp_pos (-s)).le
  have hW_nn : 0 ≤ Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) := by positivity
  have h1 : C₀⁻¹ * (s ^ (-a) * |z| ^ (p + 1) *
      (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a) ≤
      (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))) * C₀ +
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
        potential p a (scalingPhi p a s * z) := by
    have h1_mul : C₀⁻¹ * (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
        (scalingPhi p a s * z * nonlinearity p a (scalingPhi p a s * z))) ≤
        (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))) *
          (C₀ + potential p a (scalingPhi p a s * z)) := by
      calc _ = (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))) *
              (C₀⁻¹ * (scalingPhi p a s * z * nonlinearity p a (scalingPhi p a s * z))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hC₀ (scalingPhi p a s * z)).1 hW_nn
    rw [scaling_nonlinearity_identity hp a hs0 z, mul_add] at h1_mul
    linarith
  have h2 : Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
      potential p a (scalingPhi p a s * z) ≤
      (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))) * C₀ +
      C₀ * (s ^ (-a) * |z| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a) := by
    have h2_mul : Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
        potential p a (scalingPhi p a s * z) ≤
        (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))) * C₀ +
        C₀ * (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          (scalingPhi p a s * z * nonlinearity p a (scalingPhi p a s * z))) := by
      calc _ ≤ (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))) *
              (C₀ * (1 + scalingPhi p a s * z * nonlinearity p a (scalingPhi p a s * z))) :=
            mul_le_mul_of_nonneg_left (hC₀ (scalingPhi p a s * z)).2 hW_nn
        _ = _ := by ring
    rwa [scaling_nonlinearity_identity hp a hs0 z] at h2_mul
  have hC₀_C : C₀ ≤ C := le_max_left _ _
  have hC₀M_C : C₀ * M ≤ C := le_max_right _ _
  have hinv_le : C⁻¹ ≤ C₀⁻¹ := inv_anti₀ hC₀_pos hC₀_C
  have hnl_nn : 0 ≤ s ^ (-a) * |z| ^ (p + 1) *
      (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a := by
    have : 0 ≤ Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2) := by
      rw [← mul_pow]; exact (log_two_add_sq_pos _).le
    positivity
  have hC_M1 : (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))) * C₀ ≤
      C * Real.exp (-s) := by
    calc (Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))) * C₀
        ≤ (M * Real.exp (-s)) * C₀ := mul_le_mul_of_nonneg_right hM' hC₀_pos.le
      _ = (C₀ * M) * Real.exp (-s) := by ring
      _ ≤ C * Real.exp (-s) := mul_le_mul_of_nonneg_right hC₀M_C (Real.exp_pos (-s)).le
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right hinv_le hnl_nn
    linarith
  · have hmul := mul_le_mul_of_nonneg_right hC₀_C hnl_nn
    linarith

/-- Lemma `\label{lemm:esth}`, Eq. `\eqref{equiv4}`: upper power bound on the scaled potential
with leading constant independent of $\varepsilon$. -/
theorem exists_scaled_potential_upper {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ∃ C > 0, ∀ ε ∈ Ioo 0 (p - 1), ∃ Cε > 0, ∀ s ≥ (1 : ℝ), ∀ z : ℝ,
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          potential p a (scalingPhi p a s * z) ≤
        Cε + C * |z| ^ (p + ε + 1) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_potential_equiv_bounds hp a
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_scaled_rpow_log_upper hp (by linarith : 0 < p + 1) a
  obtain ⟨M, _, hM⟩ := exists_rpow_mul_exp_neg_le (2 * a / (p - 1))
    (b := (p + 1) / (p - 1)) (div_pos (by linarith) (by linarith))
  refine ⟨C₀ * C₁, mul_pos hC₀_pos hC₁_pos, fun ε hε ↦ ?_⟩
  obtain ⟨Cε, hCε_pos, hCε⟩ := hC₁ ε hε.1
  refine ⟨C₀ * (M + Cε), by positivity, fun s hs z ↦ ?_⟩
  have hs0 : 0 < s := by linarith
  have hM' : Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) ≤ M := by
    rw [show -(p + 1) * s / (p - 1) = -((p + 1) / (p - 1)) * s by ring, mul_comm]; exact hM s hs
  have h1 := mul_le_mul_of_nonneg_left (hC₀ (scalingPhi p a s * z)).2
    (by positivity : 0 ≤ Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)))
  have h2 := hCε s hs z
  rw [← scaling_nonlinearity_identity hp a hs0 z, show p + 1 + ε = p + ε + 1 by ring] at h2
  nlinarith

/-- Lemma `\label{lemm:esth}`, Eq. `\eqref{equiv4bis}`: lower power bound on the scaled potential.
-/
theorem exists_scaled_potential_lower {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ∀ ε ∈ Ioo 0 (p - 1), ∃ Cε > 0, ∀ s ≥ (1 : ℝ), ∀ z : ℝ,
      |z| ^ (p - ε + 1) ≤
        Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          potential p a (scalingPhi p a s * z) + Cε := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_potential_equiv_bounds hp a
  obtain ⟨M, _, hM⟩ := exists_rpow_mul_exp_neg_le (2 * a / (p - 1))
    (b := (p + 1) / (p - 1)) (div_pos (by linarith) (by linarith))
  intro ε hε
  obtain ⟨Cε, hCε_pos, hCε⟩ := exists_scaled_rpow_log_lower (q := p + 1) hp a
    ⟨hε.1, by linarith [hε.2]⟩ (inv_pos.mpr hC₀_pos)
  refine ⟨C₀ * M + Cε, by positivity, fun s hs z ↦ ?_⟩
  have hs0 : 0 < s := by linarith
  have hM' : Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) ≤ M := by
    rw [show -(p + 1) * s / (p - 1) = -((p + 1) / (p - 1)) * s by ring, mul_comm]; exact hM s hs
  have h1 := mul_le_mul_of_nonneg_left (hC₀ (scalingPhi p a s * z)).1
    (by positivity : 0 ≤ Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)))
  have h2 := hCε s hs z
  rw [← scaling_nonlinearity_identity hp a hs0 z, show p + 1 - ε = p - ε + 1 by ring] at h2
  nlinarith

/-- Lower power bound on the scaled logarithmic nonlinearity used in the Lyapunov analysis
(`\eqref{13janv2bis}`, `\eqref{13janv2}`). -/
theorem exists_scaled_log_nonlinearity_lower_half {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ∃ C > 0, ∀ s ≥ (1 : ℝ), ∀ z : ℝ,
      C * |z| ^ ((p + 3) / 2) - C ≤
        s ^ (-a) * |z| ^ (p + 1) * (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a := by
  obtain ⟨c, hc_pos, hc⟩ :=
    exists_scaled_rpow_log_lower_of_one_le (q := p + 1) hp a (ε := (p - 1) / 2) (by linarith)
  refine ⟨c, hc_pos, fun s hs z ↦ ?_⟩
  by_cases hz : 1 ≤ |z|
  · have h := hc s hs z hz; rw [show p + 1 - (p - 1) / 2 = (p + 3) / 2 by ring] at h; linarith
  · have hz1 := Real.rpow_le_one (abs_nonneg z) (le_of_not_ge hz) (by linarith : 0 ≤ (p + 3) / 2)
    have hnn : 0 ≤ s ^ (-a) * |z| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a := by
      have : 0 < s := by linarith
      have : 0 ≤ Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2) := by
        rw [← mul_pow]; exact (log_two_add_sq_pos _).le
      positivity
    nlinarith

/-- Repaired three-region pointwise bound underlying `\label{2018lem31}` (valid for all
$a \in \mathbb{R}$): splits into $\phi(s) z^2 \le 1$, $\phi(s)^{-1} < z^2 < s^{-2}$, and
$z^2 \ge s^{-2}$. -/
theorem exists_chi1_pointwise_bound {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ∃ S₀ ≥ (1 : ℝ), ∃ C > 0, ∀ s ≥ S₀, ∀ z : ℝ,
      |a / ((p + 1) * s ^ (a + 1)) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ (a - 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2) - 2 * s / (p - 1))| ≤
        C / s ^ 2 + C / s ^ (a + 2) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a *
          (Real.log (2 + z ^ 2) + Real.log s) := by
  have hpm : 0 < p - 1 := by linarith
  have hp1 : 0 < p + 1 := by linarith
  obtain ⟨S_phi, _, hS_phi⟩ := exists_one_le_scalingPhi hp a
  obtain ⟨c₀, hc₀, C₂, hC₂, hlog⟩ := exists_log_scaled_bounds hp a
  let C₃ : ℝ := C₂ + Real.log 3; have hC₃ : 0 < C₃ := add_pos hC₂ (Real.log_pos (by norm_num))
  let D : ℝ := C₃ + 2 / (p - 1); have hD : 0 < D := by positivity
  let Mlog : ℝ := (Real.log 2) ^ (a - 1) + C₃ ^ (a - 1)
  have hMlog : 0 ≤ Mlog := add_nonneg (Real.rpow_nonneg (Real.log_pos (by norm_num)).le _)
    (Real.rpow_nonneg hC₃.le _)
  let r₁ : ℝ := -(a + 1) + a * (p + 1) / (2 * (p - 1)) + max 0 (a - 1) + 3
  obtain ⟨M₁, _, hM₁⟩ :=
    exists_rpow_mul_exp_neg_le r₁ (b := (p + 1) / (2 * (p - 1))) (by positivity)
  let K₁ : ℝ := |a| / (p + 1) * Mlog * D * M₁
  let K₂ : ℝ := |a| / (p + 1) * (c₀ ^ (a - 1) + C₃ ^ (a - 1)) * D
  let K₃ : ℝ := |a| / (p + 1) * c₀⁻¹ * (2 + 2 * |a| / (p - 1))
  let C : ℝ := max (max K₁ K₂) K₃ + 1
  have hC : 0 < C := by
    have : 0 ≤ K₃ := by positivity
    dsimp only [C]; linarith [le_max_right (max K₁ K₂) K₃]
  refine ⟨max 2 S_phi, le_trans (by norm_num) (le_max_left _ _), C, hC, fun s hs z ↦ ?_⟩
  have hs2 : 2 ≤ s := le_trans (le_max_left _ _) hs
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hphi_ge1 : 1 ≤ scalingPhi p a s := hS_phi s (le_trans (le_max_right _ _) hs)
  have hphi_pos := scalingPhi_pos p a hs0
  have hlogs : 0 < Real.log s := Real.log_pos (by linarith)
  let L : ℝ := Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)
  have hL_pos : 0 < L := by dsimp only [L]; rw [← mul_pow]; exact log_two_add_sq_pos _
  have hL_ge2 : Real.log 2 ≤ L := by
    dsimp only [L]; rw [← mul_pow]; exact log_two_le_log_two_add_sq _
  have hlhs_eq : |a / ((p + 1) * s ^ (a + 1)) * |z| ^ (p + 1) * L ^ (a - 1) *
      (L - 2 * s / (p - 1))| =
      (|a| / (p + 1)) * s ^ (-(a + 1)) * |z| ^ (p + 1) * L ^ (a - 1) * |L - 2 * s / (p - 1)| := by
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos hp1,
      abs_of_pos (Real.rpow_pos_of_pos hs0 _), abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) _),
      abs_of_nonneg (Real.rpow_nonneg hL_pos.le _), Real.rpow_neg hs0.le]
    field_simp [hp1.ne', (Real.rpow_pos_of_pos hs0 _).ne']
  have hhi_of_sq : z ^ 2 ≤ 1 → L ≤ C₃ * s ∧ |L - 2 * s / (p - 1)| ≤ D * s := fun hz2 ↦ by
    have h1 : L ≤ C₃ * s := (div_le_iff₀ hs0).mp ((hlog s hs1 z).1.trans (by
      dsimp only [C₃]; linarith [Real.log_le_log (by positivity) (by linarith : 2 + z ^ 2 ≤ 3)]))
    have h2 : 0 < 2 * s / (p - 1) := div_pos (by linarith) hpm
    have hDs : D * s = C₃ * s + 2 * s / (p - 1) := by dsimp only [D]; ring
    exact ⟨h1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hrhs1 : 0 ≤ C / s ^ 2 := by positivity
  have hrhs2 : 0 ≤ C / s ^ (a + 2) * |z| ^ (p + 1) * L ^ a *
      (Real.log (2 + z ^ 2) + Real.log s) := by have := log_two_add_sq_pos z; positivity
  rw [hlhs_eq]
  by_cases hR1 : scalingPhi p a s * z ^ 2 ≤ 1
  · obtain ⟨hL_hi, hdiff⟩ := hhi_of_sq (by nlinarith [sq_nonneg z, hphi_ge1])
    have hL_pow : L ^ (a - 1) ≤ Mlog * s ^ max 0 (a - 1) :=
      rpow_le_const_mul_rpow_max hC₃ hs1 hL_ge2 hL_hi
    have hz_pow : |z| ^ (p + 1) ≤
        Real.exp (-((p + 1) / (2 * (p - 1))) * s) * s ^ (a * (p + 1) / (2 * (p - 1))) :=
      (abs_rpow_le_of_mul_sq_le_one hphi_pos hp1 hR1).trans_eq (by
        rw [scalingPhi_rpow p a (-(p + 1) / 2) hs0]
        congr 1 <;> [congr 1; congr 1] <;> field_simp [hpm.ne'])
    have hs_comb : s ^ (-(a + 1)) * s ^ (a * (p + 1) / (2 * (p - 1))) *
        s ^ max 0 (a - 1) * s = s ^ r₁ / s ^ 2 := by
      have h1 : s ^ r₁ = s ^ (-(a + 1) + a * (p + 1) / (2 * (p - 1)) + max 0 (a - 1) + 1) *
          s ^ (2 : ℝ) := by rw [← Real.rpow_add hs0]; dsimp only [r₁]; ring_nf
      rw [h1, Real.rpow_two, mul_div_cancel_right₀ _ (pow_ne_zero 2 hs0.ne'),
        Real.rpow_add hs0, Real.rpow_add hs0, Real.rpow_add hs0, Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul hz_pow hL_pow (by positivity) (by positivity))
        hdiff (abs_nonneg _) (by positivity)) (by positivity : 0 ≤ |a| / (p + 1) * s ^ (-(a + 1)))
    have heq : |a| / (p + 1) * s ^ (-(a + 1)) *
        (Real.exp (-((p + 1) / (2 * (p - 1))) * s) * s ^ (a * (p + 1) / (2 * (p - 1))) *
          (Mlog * s ^ max 0 (a - 1)) * (D * s)) =
        (|a| / (p + 1) * Mlog * D) *
          (s ^ r₁ * Real.exp (-((p + 1) / (2 * (p - 1))) * s)) / s ^ 2 := by
      calc _ = (|a| / (p + 1) * Mlog * D) *
            (s ^ (-(a + 1)) * s ^ (a * (p + 1) / (2 * (p - 1))) * s ^ max 0 (a - 1) * s) *
            Real.exp (-((p + 1) / (2 * (p - 1))) * s) := by ring
        _ = _ := by rw [hs_comb]; ring
    have hM : (|a| / (p + 1) * Mlog * D) *
        (s ^ r₁ * Real.exp (-((p + 1) / (2 * (p - 1))) * s)) / s ^ 2 ≤ K₁ / s ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM₁ s hs1) (by positivity)) (sq_nonneg s)
    have hKC : K₁ / s ^ 2 ≤ C / s ^ 2 := div_le_div_of_nonneg_right
      (by dsimp only [C]; linarith [le_trans (le_max_left K₁ K₂) (le_max_left (max K₁ K₂) K₃)])
      (sq_nonneg s)
    rw [← mul_assoc, ← mul_assoc] at hmul; linarith
  · push Not at hR1
    have hL_lo : c₀ * s ≤ L := (hlog s hs1 z).2.1 hR1.le
    by_cases hR2 : |z| < s⁻¹
    · obtain ⟨hL_hi, hdiff⟩ := hhi_of_sq (by
        rw [← sq_abs]; have : |z| ≤ 1 := hR2.le.trans ((inv_le_one_iff₀).mpr (Or.inr hs1))
        nlinarith [abs_nonneg z])
      have hL_pow : L ^ (a - 1) ≤ (c₀ ^ (a - 1) + C₃ ^ (a - 1)) * s ^ (a - 1) := by
        have h1 := rpow_le_add_on_Icc (a - 1) (x := L) (b := C₃ * s) (by positivity) hL_lo hL_hi
        rw [Real.mul_rpow hc₀.le hs0.le, Real.mul_rpow hC₃.le hs0.le] at h1; linarith
      have hz_pow : |z| ^ (p + 1) ≤ s ^ (-2 : ℝ) :=
        ((Real.rpow_le_rpow (abs_nonneg z) hR2.le hp1.le).trans_eq
          (by rw [Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le])).trans
          (Real.rpow_le_rpow_of_exponent_le hs1 (by linarith))
      have hspow : s ^ (-(a + 1)) * s ^ (-2 : ℝ) * s ^ (a - 1) * s = s ^ (-3 : ℝ) := by
        calc _ = s ^ (-(a + 1)) * s ^ (-2 : ℝ) * s ^ (a - 1) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = s ^ (-3 : ℝ) := by
              rw [← Real.rpow_add hs0, ← Real.rpow_add hs0, ← Real.rpow_add hs0]; ring_nf
      have hs32 : s ^ (-3 : ℝ) ≤ 1 / s ^ 2 :=
        (Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num : (-3 : ℝ) ≤ -2)).trans_eq
          (by rw [Real.rpow_neg hs0.le, Real.rpow_two, one_div])
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul hz_pow hL_pow (by positivity) (by positivity))
          hdiff (abs_nonneg _) (by positivity)) (by positivity : 0 ≤ |a| / (p + 1) * s ^ (-(a + 1)))
      have hM : K₂ * (s ^ (-(a + 1)) * s ^ (-2 : ℝ) * s ^ (a - 1) * s) ≤ K₂ / s ^ 2 := by
        rw [hspow, div_eq_mul_inv, ← one_div]
        exact mul_le_mul_of_nonneg_left hs32 (by dsimp only [K₂]; positivity)
      have heq : |a| / (p + 1) * s ^ (-(a + 1)) *
          (s ^ (-2 : ℝ) * ((c₀ ^ (a - 1) + C₃ ^ (a - 1)) * s ^ (a - 1)) * (D * s)) =
          K₂ * (s ^ (-(a + 1)) * s ^ (-2 : ℝ) * s ^ (a - 1) * s) := by dsimp only [K₂]; ring
      have hKC : K₂ / s ^ 2 ≤ C / s ^ 2 := div_le_div_of_nonneg_right
        (by dsimp only [C]; linarith [le_trans (le_max_right K₁ K₂) (le_max_left (max K₁ K₂) K₃)])
        (sq_nonneg s)
      rw [← mul_assoc, ← mul_assoc] at hmul; linarith
    · push Not at hR2
      have hdiff : |L - 2 * s / (p - 1)| ≤
          (2 + 2 * |a| / (p - 1)) * (Real.log (2 + z ^ 2) + Real.log s) := by
        let B : ℝ := 2 * (scalingPhi p a s)⁻¹ ^ 2 + z ^ 2
        have hB : 0 < B := by dsimp only [B]; positivity
        have hL_id : L - 2 * s / (p - 1) = Real.log B - (2 * a / (p - 1)) * Real.log s := by
          have hfac : 2 + (scalingPhi p a s) ^ 2 * z ^ 2 = (scalingPhi p a s) ^ 2 * B := by
            dsimp only [B]; field_simp [hphi_pos.ne']
          have hlp : Real.log (scalingPhi p a s) = s / (p - 1) - (a / (p - 1)) * Real.log s := by
            exact log_scalingPhi p a hs0
          dsimp only [L]
          rw [hfac, Real.log_mul (pow_ne_zero 2 hphi_pos.ne') hB.ne', Real.log_pow, hlp]
          push_cast; ring
        have habs_B : |Real.log B| ≤ Real.log (2 + z ^ 2) + 2 * Real.log s := by
          rw [abs_le]; constructor
          · have hz2 : s ^ (-2 : ℝ) ≤ z ^ 2 := by
              rw [← sq_abs, Real.rpow_neg hs0.le, Real.rpow_two, ← inv_pow]
              exact pow_le_pow_left₀ (by positivity) hR2 2
            have h1 : -2 * Real.log s ≤ Real.log B := by
              rw [show -2 * Real.log s = Real.log (s ^ (-2 : ℝ)) by
                rw [Real.log_rpow hs0]]
              exact Real.log_le_log (by positivity)
                (by dsimp only [B]; nlinarith [sq_nonneg (scalingPhi p a s)⁻¹])
            linarith [log_two_add_sq_pos z]
          · have hinv : (scalingPhi p a s)⁻¹ ^ 2 ≤ 1 := by
              have := (inv_le_one_iff₀).mpr (Or.inr hphi_ge1)
              nlinarith [inv_nonneg.mpr hphi_pos.le]
            have hBle : B ≤ 2 + z ^ 2 := by dsimp only [B]; linarith
            linarith [Real.log_le_log hB hBle]
        have htri : |Real.log B - (2 * a / (p - 1)) * Real.log s| ≤
            |Real.log B| + |(2 * a / (p - 1)) * Real.log s| := by
          simpa only [sub_zero, zero_sub, abs_neg] using
            abs_sub_le (Real.log B) 0 ((2 * a / (p - 1)) * Real.log s)
        have h2 : |(2 * a / (p - 1)) * Real.log s| = (2 * |a| / (p - 1)) * Real.log s := by
          rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num), abs_of_pos hpm, abs_of_pos hlogs]
        have hcoef : 1 ≤ 2 + 2 * |a| / (p - 1) := by
          have hnn : 0 ≤ 2 * |a| / (p - 1) := by positivity
          linarith
        rw [hL_id]; nlinarith [log_two_add_sq_pos z]
      have hL_pow : L ^ (a - 1) ≤ (c₀⁻¹ / s) * L ^ a := by
        rw [Real.rpow_sub_one hL_pos.ne', div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (by rw [div_eq_mul_inv, ← mul_inv]; exact inv_anti₀ (by positivity) hL_lo)
          (Real.rpow_nonneg hL_pos.le a)
      have hspow : s ^ (-(a + 1)) * (1 / s) = 1 / s ^ (a + 2) := by
        rw [Real.rpow_neg hs0.le, one_div, one_div, ← mul_inv,
          show s ^ (a + 2) = s ^ (a + 1) * s by
            rw [show a + 2 = (a + 1) + 1 by ring, Real.rpow_add hs0, Real.rpow_one]]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul hL_pow hdiff (abs_nonneg _) (by positivity))
        (by positivity : 0 ≤ |a| / (p + 1) * s ^ (-(a + 1)) * |z| ^ (p + 1))
      have hprod_le : (|a| / (p + 1)) * s ^ (-(a + 1)) * |z| ^ (p + 1) *
          ((c₀⁻¹ / s) * L ^ a * ((2 + 2 * |a| / (p - 1)) * (Real.log (2 + z ^ 2) + Real.log s))) ≤
          C / s ^ (a + 2) * |z| ^ (p + 1) * L ^ a * (Real.log (2 + z ^ 2) + Real.log s) := by
        have heq1 : (|a| / (p + 1)) * s ^ (-(a + 1)) * |z| ^ (p + 1) *
            ((c₀⁻¹ / s) * L ^ a *
              ((2 + 2 * |a| / (p - 1)) * (Real.log (2 + z ^ 2) + Real.log s))) =
            K₃ / s ^ (a + 2) * |z| ^ (p + 1) * L ^ a * (Real.log (2 + z ^ 2) + Real.log s) := by
          calc _ = K₃ * (s ^ (-(a + 1)) * (1 / s)) * |z| ^ (p + 1) * L ^ a *
                (Real.log (2 + z ^ 2) + Real.log s) := by dsimp only [K₃]; ring
            _ = _ := by rw [hspow]; ring
        have hK3C : K₃ ≤ C := by dsimp only [C]; linarith [le_max_right (max K₁ K₂) K₃]
        have h1 : 0 ≤ |z| ^ (p + 1) * L ^ a * (Real.log (2 + z ^ 2) + Real.log s) := by
          have := log_two_add_sq_pos z; positivity
        rw [heq1, show K₃ / s ^ (a + 2) * |z| ^ (p + 1) * L ^ a *
            (Real.log (2 + z ^ 2) + Real.log s) =
            (K₃ / s ^ (a + 2)) * (|z| ^ (p + 1) * L ^ a * (Real.log (2 + z ^ 2) + Real.log s)) by
            ring,
          show C / s ^ (a + 2) * |z| ^ (p + 1) * L ^ a * (Real.log (2 + z ^ 2) + Real.log s) =
            (C / s ^ (a + 2)) * (|z| ^ (p + 1) * L ^ a * (Real.log (2 + z ^ 2) + Real.log s)) by
            ring]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hK3C (Real.rpow_nonneg hs0.le _)) h1
      have hmul' : (|a| / (p + 1)) * s ^ (-(a + 1)) * |z| ^ (p + 1) * L ^ (a - 1) *
          |L - 2 * s / (p - 1)| ≤
          (|a| / (p + 1)) * s ^ (-(a + 1)) * |z| ^ (p + 1) *
            ((c₀⁻¹ / s) * L ^ a *
              ((2 + 2 * |a| / (p - 1)) * (Real.log (2 + z ^ 2) + Real.log s))) := by
        simpa only [mul_assoc] using hmul
      exact (hmul'.trans hprod_le).trans (le_add_of_nonneg_left hrhs1)

end Papers.arxiv_2102_00768

end
