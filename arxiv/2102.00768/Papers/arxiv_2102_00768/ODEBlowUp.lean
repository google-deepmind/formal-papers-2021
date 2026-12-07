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
public import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Holder
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeSpace

/-!
# Associated ODE Blow-Up Solution, Sharp Asymptotics, and Comparison Lower Bound

Exact construction and sharp asymptotic analysis of the finite-time blow-up ODE
$$v_T'(t) = |v_T(t)|^{p-1} v_T(t) \log^a(2 + v_T(t)^2), \qquad v_T(T) = +\infty,$$
intended-domain joint non-vacuity witness for `IsSemilinearHeatBlowUpSol`, and parabolic
comparison lower bound $\|u(t)\|_{L^\infty(\mathbb{R}^N)} \ge v_T(t)$ from Hamza–Zaag
(`arXiv:2102.00768v2`).

## Main declarations

- **ODE tail integral and exact blow-up solution**: `odeTailIntegral`, `odeBlowUpSol`,
  `integrableOn_inv_nonlinearity_Ioi`, `odeTailIntegral_pos`, `strictAntiOn_odeTailIntegral`,
  `hasDerivAt_odeTailIntegral`, `tendsto_odeTailIntegral_nhdsGT_zero`,
  `tendsto_odeTailIntegral_atTop`, `image_odeTailIntegral_Ioi`, `odeBlowUpSol_pos`,
  `odeTailIntegral_odeBlowUpSol`, `strictMonoOn_odeBlowUpSol`, `hasDerivAt_odeBlowUpSol`,
  `tendsto_odeBlowUpSol_nhdsLT`.
- **Sharp asymptotic equivalence and `\eqref{equivv}` erratum counterexample**:
  `tendsto_odeTailIntegral_div`, `tendsto_odeBlowUpSol_div_odeKappa_mul_odeRatePsi`,
  `not_tendsto_odeBlowUpSol_div_printed_odeKappa`,
  `not_tendsto_odeBlowUpSol_div_printed_odeKappa_two_one`.
- **Spatially homogeneous PDE blow-up witness**: `homogeneousBlowUpSol`,
  `isSemilinearHeatBlowUpSol_homogeneousBlowUpSol`, `isTypeIBlowUp_homogeneousBlowUpSol`,
  `exists_isSemilinearHeatBlowUpSol`.
- **Parabolic comparison lower bound (Remark 1.2)**:
  `odeBlowUpSol_le_eLpNorm_of_isSemilinearHeatBlowUpSol`.

## Source correspondence

Formalizes Section 1 (Eq. (1.9), Remark 1.2, lines 812–819) in
`main.tex`.

## Formalization notes

- Eq. (1.9) (line 370): for $v_T'(t) = |v_T(t)|^{p-1} v_T(t) \log^a(2 + v_T(t)^2)$,
  integrating $v^{-p} \log^{-a}(2 + v^2) \sim 2^{-a} v^{-p} (\log v)^{-a}$ from $v_T(t)$ to
  $+\infty$ yields $\frac{2^{-a}}{p - 1} v_T(t)^{-(p - 1)} (\log v_T(t))^{-a} \sim T - t$ and
  $\log v_T(t) \sim \frac{1}{p - 1}(-\log(T - t))$, so the leading constant is
  $\kappa_a = \big(2^{-a} / (p - 1)^{1 - a}\big)^{1/(p - 1)}$ (`odeKappa`) rather than the printed
  expression with $2^a$. For every $p > 1$, $a \ne 0$, and $T > 0$, the ratio against the printed
  constant converges to $2^{-2a/(p - 1)} \ne 1$ (`not_tendsto_odeBlowUpSol_div_printed_odeKappa`).
-/

public section
noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Set TauCeti TauCeti.PDE Topology
open scoped ContDiff Convolution ENNReal NNReal

namespace Papers.arxiv_2102_00768

/-! ### Part 1: Improper tail integral $\Phi(v) = \int_v^\infty f(u)^{-1}\,du$ -/

private lemma log_two_add_sq_pos (u : ℝ) : 0 < Real.log (2 + u ^ 2) :=
  Real.log_pos (by nlinarith [sq_nonneg u])

private lemma nonlinearity_pos_of_pos {p : ℝ} (hp : 1 < p) (a : ℝ) {u : ℝ} (hu : 0 < u) :
    0 < nonlinearity p a u := by
  have h := abs_nonlinearity_eq hp a u
  rw [nonlinearity_def, abs_of_pos hu]
  have hlog := log_two_add_sq_pos u
  positivity

private lemma nonlinearity_eq_rpow_mul_log_of_pos {p : ℝ} (hp : 1 < p) (a : ℝ) {u : ℝ}
    (hu : 0 < u) :
    nonlinearity p a u = u ^ p * (Real.log (2 + u ^ 2)) ^ a := by
  have hpos := nonlinearity_pos_of_pos hp a hu
  rw [← abs_of_pos hpos, abs_nonlinearity_eq hp, abs_of_pos hu]

/-- Tail integral $\Phi(v) = \int_v^{+\infty} f(u)^{-1}\,du$ inverting the associated ODE
$v_T'(t) = f(v_T(t))$ on $(0, +\infty)$. -/
def odeTailIntegral (p a v : ℝ) : ℝ :=
  ∫ u in Ioi v, (nonlinearity p a u)⁻¹

theorem odeTailIntegral_def (p a v : ℝ) :
    odeTailIntegral p a v = ∫ u in Ioi v, (nonlinearity p a u)⁻¹ := by rfl

/-- Integrability of $u \mapsto f(u)^{-1}$ on $(v, +\infty)$ for every $p > 1$, $a \in \mathbb{R}$,
and $v > 0$. -/
theorem integrableOn_inv_nonlinearity_Ioi {p : ℝ} (hp : 1 < p) (a : ℝ) {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun u ↦ (nonlinearity p a u)⁻¹) (Ioi v) := by
  let q : ℝ := (p + 1) / 2
  have hq1 : 1 < q := by dsimp only [q]; linarith
  have hqp : q < p := by dsimp only [q]; linarith
  have hlim : Tendsto (fun u : ℝ ↦ (Real.log (2 + u ^ 2)) ^ (-a) / u ^ (p - q)) atTop (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_rpow_atTop (-a)
      (half_pos (sub_pos.mpr hqp))).tendsto_div_nhds_zero.comp
      (tendsto_atTop_add_const_left atTop 2 (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    refine squeeze_zero' ?_ ?_ (by simpa using h0.const_mul ((2 : ℝ) ^ ((p - q) / 2)))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact div_nonneg (Real.rpow_nonneg (log_two_add_sq_pos u).le _) (Real.rpow_nonneg hu.le _)
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
      have hu0 : 0 < u := by linarith
      have hpow : (2 + u ^ 2) ^ ((p - q) / 2) ≤ (2 : ℝ) ^ ((p - q) / 2) * u ^ (p - q) :=
        (Real.rpow_le_rpow (by positivity) (by nlinarith : 2 + u ^ 2 ≤ 2 * u ^ 2)
          (by linarith)).trans_eq (by
            rw [Real.mul_rpow (by norm_num) (sq_nonneg u), ← Real.rpow_natCast u 2,
              ← Real.rpow_mul hu0.le]
            ring_nf)
      have := Real.rpow_nonneg (log_two_add_sq_pos u).le (-a)
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim 1 zero_lt_one)
  let R : ℝ := max (max v 1) R₀
  have hR_pos : 0 < R := lt_of_lt_of_le hv (le_trans (le_max_left _ _) (le_max_left _ _))
  have hcont_inv : ContinuousOn (fun u ↦ (nonlinearity p a u)⁻¹) (Ici v) :=
    (continuous_nonlinearity hp a).continuousOn.inv₀ fun u hu ↦
      (nonlinearity_pos_of_pos hp a (lt_of_lt_of_le hv hu)).ne'
  have hint_tail : IntegrableOn (fun u ↦ (nonlinearity p a u)⁻¹) (Ioi R) := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -q < -1) hR_pos).mono'
      (hcont_inv.mono (Ioi_subset_Ici (le_trans (le_max_left _ _) (le_max_left _ _)))
        |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have huR : R < u := hu
    have hu0 : 0 < u := hR_pos.trans huR
    have hbd := hR₀ u (le_trans (le_max_right _ _) huR.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (div_nonneg (Real.rpow_nonneg (log_two_add_sq_pos u).le _) (Real.rpow_nonneg hu0.le _))]
      at hbd
    have hle1 := (div_lt_one (Real.rpow_pos_of_pos hu0 (p - q))).mp hbd
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (nonlinearity_pos_of_pos hp a hu0)),
      nonlinearity_eq_rpow_mul_log_of_pos hp a hu0, mul_inv,
      ← Real.rpow_neg hu0.le, ← Real.rpow_neg (log_two_add_sq_pos u).le]
    calc u ^ (-p) * (Real.log (2 + u ^ 2)) ^ (-a)
        ≤ u ^ (-p) * u ^ (p - q) :=
          mul_le_mul_of_nonneg_left hle1.le (Real.rpow_nonneg hu0.le _)
      _ = u ^ (-q) := by rw [← Real.rpow_add hu0]; ring_nf
  exact (integrableOn_Ici_iff_integrableAtFilter_atTop.mpr
    ⟨⟨Ioi R, Ioi_mem_atTop R, hint_tail⟩, hcont_inv.locallyIntegrableOn measurableSet_Ici⟩
    ).mono_set Ioi_subset_Ici_self

/-- Strict positivity of `odeTailIntegral p a v` for $p > 1$ and $v > 0$. -/
theorem odeTailIntegral_pos {p : ℝ} (hp : 1 < p) (a : ℝ) {v : ℝ} (hv : 0 < v) :
    0 < odeTailIntegral p a v := by
  rw [odeTailIntegral_def]
  have hint := integrableOn_inv_nonlinearity_Ioi hp a hv
  have hcont : ContinuousOn (fun u ↦ (nonlinearity p a u)⁻¹) (Icc v (v + 1)) :=
    (continuous_nonlinearity hp a).continuousOn.inv₀ fun u hu ↦
      (nonlinearity_pos_of_pos hp a (lt_of_lt_of_le hv hu.1)).ne'
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : v ≤ v + 1)) hcont
  have hc_pos : 0 < (nonlinearity p a u₀)⁻¹ :=
    inv_pos.mpr (nonlinearity_pos_of_pos hp a (lt_of_lt_of_le hv hu₀.1))
  have hsub : Ioc v (v + 1) ⊆ Ioi v := Ioc_subset_Ioi_self
  have h1 : ∫ u in Ioc v (v + 1), (nonlinearity p a u₀)⁻¹ ≤
      ∫ u in Ioc v (v + 1), (nonlinearity p a u)⁻¹ :=
    setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub) measurableSet_Ioc
      fun u hu ↦ hmin ⟨hu.1.le, hu.2⟩
  have h2 : ∫ u in Ioc v (v + 1), (nonlinearity p a u)⁻¹ ≤ ∫ u in Ioi v, (nonlinearity p a u)⁻¹ :=
    setIntegral_mono_set hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
        inv_nonneg.mpr (nonlinearity_pos_of_pos hp a (hv.trans hu)).le) hsub.eventuallySubset
  have hconst : ∫ _ in Ioc v (v + 1), (nonlinearity p a u₀)⁻¹ = (nonlinearity p a u₀)⁻¹ := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, add_sub_cancel_left,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
  linarith

/-- Derivative $\Phi'(v) = -f(v)^{-1}$ of `odeTailIntegral` on $(0, +\infty)$ for $p > 1$. -/
theorem hasDerivAt_odeTailIntegral {p : ℝ} (hp : 1 < p) (a : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (odeTailIntegral p a) (-(nonlinearity p a v)⁻¹) v := by
  have hint := integrableOn_inv_nonlinearity_Ioi hp a (half_pos hv)
  have hcont : ContinuousAt (fun u ↦ (nonlinearity p a u)⁻¹) v :=
    (continuous_nonlinearity hp a).continuousAt.inv₀ (nonlinearity_pos_of_pos hp a hv).ne'
  exact hint.hasDerivAt_integral_Ioi hcont (half_lt_self hv)

/-- Strict antitonicity of `odeTailIntegral p a` on $(0, +\infty)$ for $p > 1$. -/
theorem strictAntiOn_odeTailIntegral {p : ℝ} (hp : 1 < p) (a : ℝ) :
    StrictAntiOn (odeTailIntegral p a) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ fun v hv ↦ ?_
  · exact fun v hv ↦ (hasDerivAt_odeTailIntegral hp a hv).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hv
    rw [(hasDerivAt_odeTailIntegral hp a hv).deriv]
    exact neg_neg_of_pos (inv_pos.mpr (nonlinearity_pos_of_pos hp a hv))

/-- Divergence $\Phi(v) \to +\infty$ as $v \to 0^+$ for $p > 1$. -/
theorem tendsto_odeTailIntegral_nhdsGT_zero {p : ℝ} (hp : 1 < p) (a : ℝ) :
    Tendsto (odeTailIntegral p a) (𝓝[>] 0) atTop := by
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have hcont_log : ContinuousOn (fun u : ℝ ↦ (Real.log (2 + u ^ 2)) ^ (-a)) (Icc 0 1) :=
    (((continuous_const.add (continuous_pow 2)).log fun u ↦
      (by nlinarith [sq_nonneg u] : 0 < 2 + u ^ 2).ne').rpow_const
      fun u ↦ Or.inl (log_two_add_sq_pos u).ne').continuousOn
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) hcont_log
  let c : ℝ := (Real.log (2 + u₀ ^ 2)) ^ (-a)
  have hc : 0 < c := Real.rpow_pos_of_pos (log_two_add_sq_pos u₀) _
  have hlim : Tendsto (fun v : ℝ ↦ c / (p - 1) * (v ^ (-(p - 1)) - 1)) (𝓝[>] 0) atTop := by
    have hpow : Tendsto (fun v : ℝ ↦ v ^ (-(p - 1))) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hpm)
    exact Tendsto.const_mul_atTop (div_pos hc hpm) (tendsto_atTop_add_const_right _ (-1) hpow)
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
  have hv0 : 0 < v := hv.1
  have hv1 : v < 1 := hv.2
  have hint := integrableOn_inv_nonlinearity_Ioi hp a hv0
  have hrpow_int : IntegrableOn (fun u : ℝ ↦ c * u ^ (-p)) (Ioc v 1) := by
    refine ((ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self)
    exact continuousOn_const.mul (continuousOn_id.rpow_const
      fun u hu ↦ Or.inl (lt_of_lt_of_le hv0 hu.1).ne')
  have h1 : ∫ u in Ioc v 1, c * u ^ (-p) ≤ ∫ u in Ioc v 1, (nonlinearity p a u)⁻¹ := by
    refine setIntegral_mono_on hrpow_int (hint.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      fun u hu ↦ ?_
    have hu0 : 0 < u := hv0.trans hu.1
    rw [nonlinearity_eq_rpow_mul_log_of_pos hp a hu0, mul_inv,
      ← Real.rpow_neg hu0.le, ← Real.rpow_neg (log_two_add_sq_pos u).le]
    calc c * u ^ (-p) ≤ (Real.log (2 + u ^ 2)) ^ (-a) * u ^ (-p) :=
          mul_le_mul_of_nonneg_right (hmin ⟨hu0.le, hu.2⟩) (Real.rpow_nonneg hu0.le _)
      _ = u ^ (-p) * (Real.log (2 + u ^ 2)) ^ (-a) := mul_comm _ _
  have h2 : ∫ u in Ioc v 1, (nonlinearity p a u)⁻¹ ≤ odeTailIntegral p a v :=
    setIntegral_mono_set hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
        inv_nonneg.mpr (nonlinearity_pos_of_pos hp a (hv0.trans hu)).le)
      Ioc_subset_Ioi_self.eventuallySubset
  have heval : ∫ u in Ioc v 1, c * u ^ (-p) = c / (p - 1) * (v ^ (-(p - 1)) - 1) := by
    have hnot0 : (0 : ℝ) ∉ uIcc v 1 := by
      rw [uIcc_of_le hv1.le, mem_Icc]
      intro h0
      linarith [h0.1]
    have hp_ne : (-p : ℝ) ≠ -1 := by linarith
    rw [← intervalIntegral.integral_of_le hv1.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨hp_ne, hnot0⟩), Real.one_rpow]
    have : -p + 1 = -(p - 1) := by ring
    rw [this]; field_simp [hpm.ne']; ring
  linarith

/-- Vanishing $\Phi(v) \to 0$ as $v \to +\infty$ for $p > 1$. -/
theorem tendsto_odeTailIntegral_atTop {p : ℝ} (hp : 1 < p) (a : ℝ) :
    Tendsto (odeTailIntegral p a) atTop (𝓝 0) := by
  have hint := integrableOn_inv_nonlinearity_Ioi hp a zero_lt_one
  have hdct : Tendsto (fun v : ℝ ↦ ∫ u in Ioi (1 : ℝ),
      (Ioi v).indicator (fun u ↦ (nonlinearity p a u)⁻¹) u) atTop (𝓝 (∫ _ in Ioi (1 : ℝ), 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ |(nonlinearity p a u)⁻¹|) ?_ ?_ hint.norm ?_
    · exact Eventually.of_forall fun v ↦
        (hint.aestronglyMeasurable.indicator measurableSet_Ioi)
    · refine Eventually.of_forall fun v ↦
        (ae_restrict_mem measurableSet_Ioi).mono fun u _ ↦ ?_
      by_cases huv : u ∈ Ioi v <;> simp [huv]
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun u _ ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop u] with v hv
      simp [not_lt.mpr hv]
  rw [integral_zero] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
  have hsub : Ioi v ⊆ Ioi (1 : ℝ) := Ioi_subset_Ioi hv
  rw [odeTailIntegral_def, MeasureTheory.setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr hsub]

/-- Bijection property $\Phi((0, +\infty)) = (0, +\infty)$ for $p > 1$. -/
theorem image_odeTailIntegral_Ioi {p : ℝ} (hp : 1 < p) (a : ℝ) :
    odeTailIntegral p a '' Ioi 0 = Ioi 0 := by
  have hcont : ContinuousOn (odeTailIntegral p a) (Ioi 0) :=
    fun v hv ↦ (hasDerivAt_odeTailIntegral hp a hv).continuousAt.continuousWithinAt
  have hconn : IsPreconnected (odeTailIntegral p a '' Ioi 0) :=
    (convex_Ioi 0).isPreconnected.image _ hcont
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨v, hv, rfl⟩
    exact odeTailIntegral_pos hp a hv
  · have hev1 : ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < v ∧ y < odeTailIntegral p a v :=
      Eventually.and self_mem_nhdsWithin
        ((tendsto_odeTailIntegral_nhdsGT_zero hp a).eventually_gt_atTop y)
    obtain ⟨v₁, hv₁_pos, hv₁⟩ := hev1.exists
    obtain ⟨v₂, hv₂_pos, hv₂⟩ :=
      ((eventually_gt_atTop (0 : ℝ)).and
        (Metric.tendsto_nhds.mp (tendsto_odeTailIntegral_atTop hp a) y hy)).exists
    rw [Real.dist_eq, sub_zero, abs_of_pos (odeTailIntegral_pos hp a hv₂_pos)] at hv₂
    exact (convex_Ioi (0 : ℝ)).isPreconnected.intermediate_value hv₂_pos hv₁_pos hcont
      ⟨hv₂.le, hv₁.le⟩

/-! ### Part 2: Exact ODE blow-up solution $v_T(t)$ -/

private lemma exists_odeTailIntegral_eq {p : ℝ} {T t : ℝ} (hp : 1 < p) (a : ℝ) (ht : t < T) :
    ∃ v > 0, odeTailIntegral p a v = T - t := by
  have hmem : T - t ∈ odeTailIntegral p a '' Ioi 0 := by
    rw [image_odeTailIntegral_Ioi hp a]
    exact sub_pos.mpr ht
  rcases hmem with ⟨v, hv, hveq⟩
  exact ⟨v, hv, hveq⟩

/-- Exact finite-time blow-up solution $v_T(t)$ of $v_T'(t) = |v_T(t)|^{p-1} v_T(t)
\log^a(2 + v_T(t)^2)$ with $\lim_{t \to T^-} v_T(t) = +\infty$ (`\eqref{v}`): defined for $t < T$
and $p > 1$ as the unique $v > 0$ satisfying `odeTailIntegral p a v = T - t` (and `0` otherwise).
-/
def odeBlowUpSol (p a T t : ℝ) : ℝ :=
  if h : 1 < p ∧ t < T then Classical.choose (exists_odeTailIntegral_eq h.1 a h.2) else 0

theorem odeBlowUpSol_of_not_lt (p a T : ℝ) {t : ℝ} (ht : T ≤ t) :
    odeBlowUpSol p a T t = 0 := by
  simp [odeBlowUpSol, not_lt.mpr ht]

/-- Strict positivity $v_T(t) > 0$ for $p > 1$ and $t < T$. -/
theorem odeBlowUpSol_pos {p : ℝ} (hp : 1 < p) (a T : ℝ) {t : ℝ} (ht : t < T) :
    0 < odeBlowUpSol p a T t := by
  have hcond : 1 < p ∧ t < T := ⟨hp, ht⟩
  simp only [odeBlowUpSol, hcond]
  exact (Classical.choose_spec (exists_odeTailIntegral_eq hp a ht)).1

/-- Defining inversion identity $\Phi(v_T(t)) = T - t$ for $p > 1$ and $t < T$. -/
theorem odeTailIntegral_odeBlowUpSol {p : ℝ} (hp : 1 < p) (a T : ℝ) {t : ℝ} (ht : t < T) :
    odeTailIntegral p a (odeBlowUpSol p a T t) = T - t := by
  have hcond : 1 < p ∧ t < T := ⟨hp, ht⟩
  simp only [odeBlowUpSol, hcond]
  exact (Classical.choose_spec (exists_odeTailIntegral_eq hp a ht)).2

/-- Uniqueness characterization of `odeBlowUpSol` for $p > 1$, $t < T$, and $v > 0$. -/
theorem odeBlowUpSol_eq_iff {p : ℝ} (hp : 1 < p) (a T : ℝ) {t v : ℝ} (ht : t < T) (hv : 0 < v) :
    odeBlowUpSol p a T t = v ↔ odeTailIntegral p a v = T - t := by
  refine ⟨fun h ↦ h ▸ odeTailIntegral_odeBlowUpSol hp a T ht, fun h ↦ ?_⟩
  exact (strictAntiOn_odeTailIntegral hp a).injOn (odeBlowUpSol_pos hp a T ht) hv
    ((odeTailIntegral_odeBlowUpSol hp a T ht).trans h.symm)

@[simp]
theorem odeBlowUpSol_odeTailIntegral {p : ℝ} (hp : 1 < p) (a T : ℝ) {v : ℝ} (hv : 0 < v) :
    odeBlowUpSol p a T (T - odeTailIntegral p a v) = v := by
  have hpos := odeTailIntegral_pos hp a hv
  rw [odeBlowUpSol_eq_iff hp a T (by linarith : T - odeTailIntegral p a v < T) hv]
  ring

/-- Strict monotonicity of $v_T$ on $(-\infty, T)$ for $p > 1$. -/
theorem strictMonoOn_odeBlowUpSol {p : ℝ} (hp : 1 < p) (a T : ℝ) :
    StrictMonoOn (odeBlowUpSol p a T) (Iio T) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hv₁ := odeBlowUpSol_pos hp a T ht₁
  have hv₂ := odeBlowUpSol_pos hp a T ht₂
  by_contra hnot
  rcases eq_or_lt_of_le (le_of_not_gt hnot) with heq | hgt
  · have := congrArg (odeTailIntegral p a) heq
    rw [odeTailIntegral_odeBlowUpSol hp a T ht₁, odeTailIntegral_odeBlowUpSol hp a T ht₂] at this
    linarith
  · have hanti := strictAntiOn_odeTailIntegral hp a hv₂ hv₁ hgt
    rw [odeTailIntegral_odeBlowUpSol hp a T ht₁, odeTailIntegral_odeBlowUpSol hp a T ht₂] at hanti
    linarith

/-- Continuity of $v_T$ on $(-\infty, T)$ for $p > 1$. -/
theorem continuousOn_odeBlowUpSol {p : ℝ} (hp : 1 < p) (a T : ℝ) :
    ContinuousOn (odeBlowUpSol p a T) (Iio T) := by
  have himg : odeBlowUpSol p a T '' Iio T = Ioi 0 := by
    ext v
    refine ⟨?_, fun hv ↦ ⟨T - odeTailIntegral p a v,
      mem_Iio.mpr (by linarith [odeTailIntegral_pos hp a hv]),
      odeBlowUpSol_odeTailIntegral hp a T hv⟩⟩
    rintro ⟨t, ht, rfl⟩
    exact odeBlowUpSol_pos hp a T ht
  intro t ht
  refine ((strictMonoOn_odeBlowUpSol hp a T).continuousAt_of_image_mem_nhds
    (isOpen_Iio.mem_nhds ht) ?_).continuousWithinAt
  rw [himg]
  exact isOpen_Ioi.mem_nhds (odeBlowUpSol_pos hp a T ht)

/-- Associated ODE `\eqref{v}`: $v_T'(t) = f(v_T(t))$ for all $t < T$ when $p > 1$. -/
theorem hasDerivAt_odeBlowUpSol {p : ℝ} (hp : 1 < p) (a T : ℝ) {t : ℝ} (ht : t < T) :
    HasDerivAt (odeBlowUpSol p a T) (nonlinearity p a (odeBlowUpSol p a T t)) t := by
  let g : ℝ → ℝ := fun v ↦ T - odeTailIntegral p a v
  let v₀ : ℝ := odeBlowUpSol p a T t
  have hv₀ : 0 < v₀ := odeBlowUpSol_pos hp a T ht
  have hf_ne : nonlinearity p a v₀ ≠ 0 := (nonlinearity_pos_of_pos hp a hv₀).ne'
  have hg_deriv : HasDerivAt g (nonlinearity p a v₀)⁻¹ v₀ := by
    simpa using (hasDerivAt_odeTailIntegral hp a hv₀).const_sub T
  have hcont : ContinuousAt (odeBlowUpSol p a T) t :=
    (continuousOn_odeBlowUpSol hp a T).continuousAt (isOpen_Iio.mem_nhds ht)
  have hfg : ∀ᶠ s in 𝓝 t, g (odeBlowUpSol p a T s) = s := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    dsimp only [g]
    rw [odeTailIntegral_odeBlowUpSol hp a T hs, sub_sub_cancel]
  have hinv := HasDerivAt.of_local_left_inverse hcont hg_deriv (inv_ne_zero hf_ne) hfg
  rwa [inv_inv] at hinv

/-- Blow-up limit $\lim_{t \to T^-} v_T(t) = +\infty$ for $p > 1$ (`\eqref{v}`). -/
theorem tendsto_odeBlowUpSol_nhdsLT {p : ℝ} (hp : 1 < p) (a T : ℝ) :
    Tendsto (odeBlowUpSol p a T) (𝓝[<] T) atTop := by
  rw [tendsto_atTop]
  intro M
  let R : ℝ := max M 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hPhi_pos : 0 < odeTailIntegral p a R := odeTailIntegral_pos hp a hR
  filter_upwards [Ioo_mem_nhdsLT (by linarith : T - odeTailIntegral p a R < T)] with t ht
  have hmono := strictMonoOn_odeBlowUpSol hp a T
    (mem_Iio.mpr (by linarith : T - odeTailIntegral p a R < T)) ht.2 ht.1
  rw [odeBlowUpSol_odeTailIntegral hp a T hR] at hmono
  exact (le_max_left M 1).trans hmono.le

/-! ### Part 3: Sharp asymptotic equivalence `\eqref{equivv}` and counterexample to printed $2^a$ -/

private lemma lhopital_atTop_nhds_zero_div {f f' g g' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ x ≥ (2 : ℝ), HasDerivAt f (f' x) x)
    (hg : ∀ x ≥ (2 : ℝ), HasDerivAt g (g' x) x)
    (hf0 : Tendsto f atTop (𝓝 0)) (hg0 : Tendsto g atTop (𝓝 0))
    (hg_pos : ∀ x ≥ (2 : ℝ), 0 < g x) (hg'_neg : ∀ x ≥ (2 : ℝ), g' x < 0)
    (hlim : Tendsto (fun x ↦ f' x / g' x) atTop (𝓝 L)) :
    Tendsto (fun x ↦ f x / g x) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim (ε / 2) (half_pos hε))
  refine eventually_atTop.mpr ⟨max 2 M, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_left 2 M) hx
  have hxM : M ≤ x := le_trans (le_max_right 2 M) hx
  have hgx : 0 < g x := hg_pos x hx2
  let δ : ℝ := (ε / 4) * g x
  have hδ : 0 < δ := mul_pos (by positivity) hgx
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hf0 δ hδ)
  obtain ⟨Y₂, hY₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hg0
    (min (g x / 2) (δ / (|L| + ε + 1))) (lt_min (half_pos hgx) (by positivity)))
  let y : ℝ := max (x + 1) (max Y₁ Y₂)
  have hxy : x < y := lt_of_lt_of_le (lt_add_one x) (le_max_left _ _)
  have hfc : ContinuousOn f (Icc x y) :=
    fun z hz ↦ (hf z (le_trans hx2 hz.1)).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Icc x y) :=
    fun z hz ↦ (hg z (le_trans hx2 hz.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hcmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hxy hfc
    (fun z hz ↦ hf z (le_trans hx2 hz.1.le)) g g' hgc (fun z hz ↦ hg z (le_trans hx2 hz.1.le))
  have hgc' : g' c < 0 := hg'_neg c (le_trans hx2 hc.1.le)
  have hfy : |f y| < δ := by
    have := hY₁ y (le_trans (le_max_left Y₁ Y₂) (le_max_right _ _))
    rwa [Real.dist_eq, sub_zero] at this
  have hgy_raw := hY₂ y (le_trans (le_max_right Y₁ Y₂) (le_max_right _ _))
  rw [Real.dist_eq, sub_zero, abs_of_pos (hg_pos y (le_trans hx2 hxy.le))] at hgy_raw
  have hgy_half : g y < g x / 2 := hgy_raw.trans_le (min_le_left _ _)
  have hgy_del : g y < δ / (|L| + ε + 1) := hgy_raw.trans_le (min_le_right _ _)
  have hsub_neg : g y - g x < 0 := by linarith
  have hrat : (f y - f x) / (g y - g x) = f' c / g' c := by
    rw [div_eq_div_iff hsub_neg.ne hgc'.ne]; linarith [hcmvt]
  have hc_bd : |f' c / g' c - L| < ε / 2 := by
    have := hM c (le_trans hxM hc.1.le)
    rwa [Real.dist_eq] at this
  let R : ℝ := f' c / g' c
  have hfx_eq : f x = f y + R * (g x - g y) := by
    have := (div_eq_iff hsub_neg.ne).mp hrat
    dsimp only [R]; linarith
  have hident : f x / g x - L = (R - L) + (f y - R * g y) / g x := by
    rw [hfx_eq]; field_simp [hgx.ne']; ring
  have hR_abs : |R| ≤ |L| + ε := by
    have htri : |R| - |L| ≤ |R - L| := abs_sub_abs_le_abs_sub R L
    dsimp only [R] at htri ⊢; linarith
  have hrem : |(f y - R * g y) / g x| < ε / 2 := by
    rw [abs_div, abs_of_pos hgx, div_lt_iff₀ hgx]
    have hgy_pos : 0 < g y := hg_pos y (le_trans hx2 hxy.le)
    have h1 : |f y - R * g y| ≤ |f y| + |R| * g y := by
      simpa only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hgy_pos] using
        abs_sub_le (f y) 0 (R * g y)
    have h2 : |R| * g y < δ := by
      have hm := (lt_div_iff₀ (by positivity : 0 < |L| + ε + 1)).mp hgy_del
      nlinarith
    dsimp only [δ] at hfy h2
    linarith
  rw [Real.dist_eq, hident]
  linarith [abs_add_le (R - L) ((f y - R * g y) / g x)]

/-- Asymptotic expansion of `odeTailIntegral`:
$\Phi(v) \sim \frac{2^{-a}}{p - 1} v^{-(p - 1)} (\log v)^{-a}$ as $v \to +\infty$ for $p > 1$. -/
theorem tendsto_odeTailIntegral_div {p : ℝ} (hp : 1 < p) (a : ℝ) :
    Tendsto (fun v : ℝ ↦ odeTailIntegral p a v /
      ((2 ^ (-a) / (p - 1)) * v ^ (-(p - 1)) * (Real.log v) ^ (-a))) atTop (𝓝 1) := by
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  let c : ℝ := 2 ^ (-a) / (p - 1)
  have hc : 0 < c := by dsimp only [c]; positivity
  let g : ℝ → ℝ := fun v ↦ c * v ^ (-(p - 1)) * (Real.log v) ^ (-a)
  let g' : ℝ → ℝ := fun v ↦ -(2 ^ (-a)) * v ^ (-p) * (Real.log v) ^ (-a) *
    (1 + a / ((p - 1) * Real.log v))
  have hg_deriv : ∀ v ≥ (2 : ℝ), HasDerivAt g (g' v) v := fun v hv ↦ by
    have hv0 : 0 < v := by linarith
    have hlog : 0 < Real.log v := Real.log_pos (by linarith)
    have h1 : HasDerivAt (fun x : ℝ ↦ c * x ^ (-(p - 1)))
        (c * (-(p - 1) * v ^ (-(p - 1) - 1))) v := by
      simpa using ((hasDerivAt_id v).rpow_const (p := -(p - 1)) (Or.inl hv0.ne')).const_mul c
    have h2 : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ (-a))
        (-a * (Real.log v) ^ (-a - 1) * v⁻¹) v := by
      convert ((Real.hasDerivAt_log hv0.ne').rpow_const (p := -a) (Or.inl hlog.ne')) using 1
      ring
    convert h1.mul h2 using 1
    dsimp only [g', c]
    have hp_sub : -(p - 1) - 1 = -p := by ring
    have hv_mul : v ^ (-(p - 1)) * v⁻¹ = v ^ (-p) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hv0]; ring_nf
    rw [hp_sub, Real.rpow_sub_one hlog.ne']
    calc -(2 ^ (-a)) * v ^ (-p) * (Real.log v) ^ (-a) * (1 + a / ((p - 1) * Real.log v))
        = -(2 ^ (-a)) * v ^ (-p) * (Real.log v) ^ (-a) -
            (2 ^ (-a) / (p - 1)) * v ^ (-p) * (a * ((Real.log v) ^ (-a) / Real.log v)) := by
          field_simp [hpm.ne', hlog.ne']; ring
      _ = 2 ^ (-a) / (p - 1) * (-(p - 1) * v ^ (-p)) * (Real.log v) ^ (-a) +
            2 ^ (-a) / (p - 1) * v ^ (-(p - 1)) *
              (-a * ((Real.log v) ^ (-a) / Real.log v) * v⁻¹) := by
          rw [← hv_mul]; field_simp [hpm.ne', hlog.ne']; ring
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_rpow_atTop (-a) hpm).tendsto_div_nhds_zero
    refine (by simpa using h0.const_mul c : Tendsto (fun v : ℝ ↦ c * ((Real.log v) ^ (-a) /
      v ^ (p - 1))) atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    dsimp only [g]
    rw [Real.rpow_neg hv.le, div_eq_mul_inv]; ring
  have hfac1 : Tendsto (fun v : ℝ ↦ 1 + a / ((p - 1) * Real.log v)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun v : ℝ ↦ a / ((p - 1) * Real.log v)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hpm Real.tendsto_log_atTop)
    simpa using tendsto_const_nhds.add h0
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hfac1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  let a0 : ℝ := max 2 M₀
  have hlog_ratio : Tendsto (fun v : ℝ ↦ Real.log (2 + v ^ 2) / (2 * Real.log v)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun v : ℝ ↦ Real.log (1 + 2 / v ^ 2) / (2 * Real.log v)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun v : ℝ ↦ Real.log (1 + 2 / v ^ 2)) atTop (𝓝 0) := by
        have hv2 : Tendsto (fun v : ℝ ↦ 1 + (2 : ℝ) / v ^ 2) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add
            ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
              (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
        simpa only [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hv2
      exact hnum.div_atTop (Tendsto.const_mul_atTop zero_lt_two Real.tendsto_log_atTop)
    refine (by simpa using tendsto_const_nhds.add h1 :
      Tendsto (fun v : ℝ ↦ 1 + Real.log (1 + 2 / v ^ 2) / (2 * Real.log v)) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with v hv
    have hv0 : 0 < v := zero_lt_one.trans hv
    have hlogv : Real.log v ≠ 0 := (Real.log_pos hv).ne'
    have hfac : 2 + v ^ 2 = v ^ 2 * (1 + 2 / v ^ 2) := by field_simp [hv0.ne']; ring
    rw [hfac, Real.log_mul (pow_ne_zero 2 hv0.ne') (by positivity), Real.log_pow]
    push_cast; field_simp [hlogv]
  have hlim_deriv : Tendsto (fun v : ℝ ↦ (-(nonlinearity p a v)⁻¹) / g' v) atTop (𝓝 1) := by
    have hrpow : Tendsto (fun v : ℝ ↦ (Real.log (2 + v ^ 2) / (2 * Real.log v)) ^ (-a))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.one_rpow] using
        (Real.continuousAt_rpow_const 1 (-a) (Or.inl one_ne_zero)).tendsto.comp hlog_ratio
    have hrpow_div : Tendsto (fun v : ℝ ↦
        (Real.log (2 + v ^ 2) / (2 * Real.log v)) ^ (-a) /
          (1 + a / ((p - 1) * Real.log v))) atTop (𝓝 1) := by
      have hd := hrpow.div hfac1 one_ne_zero
      rwa [div_one] at hd
    refine hrpow_div.congr' ?_
    filter_upwards [eventually_gt_atTop a0] with v hv
    have hv2 : 2 < v := lt_of_le_of_lt (le_max_left 2 M₀) hv
    have hv0 : 0 < v := by linarith
    have hlogv : 0 < Real.log v := Real.log_pos (by linarith)
    have hfac_pos : 0 < 1 + a / ((p - 1) * Real.log v) := by
      linarith [hM₀ v (le_trans (le_max_right 2 M₀) hv.le)]
    dsimp only [g']
    rw [nonlinearity_eq_rpow_mul_log_of_pos hp a hv0, mul_inv, ← Real.rpow_neg hv0.le,
      ← Real.rpow_neg (log_two_add_sq_pos v).le,
      Real.div_rpow (log_two_add_sq_pos v).le (by positivity),
      Real.mul_rpow zero_le_two hlogv.le]
    have h2pow : ((2 : ℝ) ^ (-a)) ≠ 0 := by positivity
    have hvpow : v ^ (-p) ≠ 0 := (Real.rpow_pos_of_pos hv0 _).ne'
    have hlpow : (Real.log v) ^ (-a) ≠ 0 := (Real.rpow_pos_of_pos hlogv _).ne'
    rw [div_eq_mul_inv ((Real.log (2 + v ^ 2)) ^ (-a)), mul_inv]
    field_simp [h2pow, hvpow, hlpow, hfac_pos.ne']
  have hshift : Tendsto (fun x : ℝ ↦ odeTailIntegral p a (x + a0) / g (x + a0)) atTop (𝓝 1) := by
    refine lhopital_atTop_nhds_zero_div
      (f := fun x ↦ odeTailIntegral p a (x + a0))
      (f' := fun x ↦ -(nonlinearity p a (x + a0))⁻¹)
      (g := fun x ↦ g (x + a0)) (g' := fun x ↦ g' (x + a0))
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      ((tendsto_odeTailIntegral_atTop hp a).comp
        (tendsto_atTop_add_const_right atTop a0 tendsto_id))
      (hg0.comp (tendsto_atTop_add_const_right atTop a0 tendsto_id))
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      (hlim_deriv.comp (tendsto_atTop_add_const_right atTop a0 tendsto_id))
    · have hx0 : 0 < x + a0 := by linarith [le_max_left (2 : ℝ) M₀]
      have hd := (hasDerivAt_odeTailIntegral hp a hx0).comp x ((hasDerivAt_id x).add_const a0)
      simpa only [Function.comp_def, id_eq, mul_one] using hd
    · have hx2 : 2 ≤ x + a0 := by linarith [le_max_left (2 : ℝ) M₀]
      have hd := (hg_deriv (x + a0) hx2).comp x ((hasDerivAt_id x).add_const a0)
      simpa only [Function.comp_def, id_eq, mul_one] using hd
    · have hx2 : 2 ≤ x + a0 := by linarith [le_max_left (2 : ℝ) M₀]
      have hx0 : 0 < x + a0 := by linarith
      have hlog : 0 < Real.log (x + a0) := Real.log_pos (by linarith)
      dsimp only [g]; positivity
    · have hx2 : 2 ≤ x + a0 := by linarith [le_max_left (2 : ℝ) M₀]
      have hx0 : 0 < x + a0 := by linarith
      have hlog : 0 < Real.log (x + a0) := Real.log_pos (by linarith)
      have hfac_pos : 0 < 1 + a / ((p - 1) * Real.log (x + a0)) := by
        linarith [hM₀ (x + a0) (by linarith [le_max_right (2 : ℝ) M₀])]
      dsimp only [g']
      have hpos_prod : 0 < 2 ^ (-a) * (x + a0) ^ (-p) * (Real.log (x + a0)) ^ (-a) *
          (1 + a / ((p - 1) * Real.log (x + a0))) := by positivity
      linarith
  refine (hshift.comp (tendsto_atTop_add_const_right atTop (-a0) tendsto_id)).congr fun v ↦ ?_
  simp only [Function.comp_def, id_eq, neg_add_cancel_right, g, c]

/-- Repaired sharp asymptotic equivalence `\eqref{equivv}`:
$\lim_{t \to T^-} \frac{v_T(t)}{\kappa_a \psi_T(t)} = 1$ for every $p > 1$, $a \in \mathbb{R}$,
and $T : \mathbb{R}$, where $\kappa_a = \big(2^{-a} / (p - 1)^{1 - a}\big)^{1/(p - 1)}$. -/
theorem tendsto_odeBlowUpSol_div_odeKappa_mul_odeRatePsi {p : ℝ} (hp : 1 < p) (a T : ℝ) :
    Tendsto (fun t ↦ odeBlowUpSol p a T t / (odeKappa p a * odeRatePsi p a T t))
      (𝓝[<] T) (𝓝 1) := by
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have htail_v := (tendsto_odeTailIntegral_div hp a).comp (tendsto_odeBlowUpSol_nhdsLT hp a T)
  -- Step 1: `-Real.log (T - t) / ((p - 1) * Real.log (odeBlowUpSol p a T t)) → 1` as `t → T⁻`.
  have hlog_equiv : Tendsto (fun t ↦ -Real.log (T - t) /
      ((p - 1) * Real.log (odeBlowUpSol p a T t))) (𝓝[<] T) (𝓝 1) := by
    have hlog_tail : Tendsto (fun v : ℝ ↦ -Real.log (odeTailIntegral p a v) /
        ((p - 1) * Real.log v)) atTop (𝓝 1) := by
      let c : ℝ := 2 ^ (-a) / (p - 1)
      have hc : 0 < c := by dsimp only [c]; positivity
      have hlog_ratio : Tendsto (fun v : ℝ ↦ Real.log (odeTailIntegral p a v /
          (c * v ^ (-(p - 1)) * (Real.log v) ^ (-a)))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_odeTailIntegral_div hp a)
      have hdiv1 : Tendsto (fun v : ℝ ↦ Real.log (odeTailIntegral p a v /
          (c * v ^ (-(p - 1)) * (Real.log v) ^ (-a))) / ((p - 1) * Real.log v)) atTop (𝓝 0) :=
        hlog_ratio.div_atTop (Tendsto.const_mul_atTop hpm Real.tendsto_log_atTop)
      have hdiv2 : Tendsto (fun v : ℝ ↦ Real.log c / ((p - 1) * Real.log v)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hpm Real.tendsto_log_atTop)
      have hdiv3 : Tendsto (fun v : ℝ ↦ (-a * Real.log (Real.log v)) / ((p - 1) * Real.log v))
          atTop (𝓝 0) := by
        have hll : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
          simpa using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
        have hll_mul : Tendsto (fun v : ℝ ↦ (-a / (p - 1)) * (Real.log (Real.log v) / Real.log v))
            atTop (𝓝 0) := by
          simpa using (hll.comp Real.tendsto_log_atTop).const_mul (-a / (p - 1))
        refine hll_mul.congr' ?_
        filter_upwards [eventually_gt_atTop (2 : ℝ)] with v hv
        field_simp [hpm.ne', (Real.log_pos (by linarith : 1 < v)).ne']
      have hsum : Tendsto (fun v : ℝ ↦ 1 -
          Real.log (odeTailIntegral p a v / (c * v ^ (-(p - 1)) * (Real.log v) ^ (-a))) /
            ((p - 1) * Real.log v) -
          Real.log c / ((p - 1) * Real.log v) -
          (-a * Real.log (Real.log v)) / ((p - 1) * Real.log v)) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds.sub hdiv1).sub hdiv2).sub hdiv3
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with v hv
      have hv0 : 0 < v := by linarith
      have hlogv : 0 < Real.log v := Real.log_pos (by linarith)
      have hPhi : 0 < odeTailIntegral p a v := odeTailIntegral_pos hp a hv0
      have hden : 0 < c * v ^ (-(p - 1)) * (Real.log v) ^ (-a) := by positivity
      rw [Real.log_div hPhi.ne' hden.ne',
        Real.log_mul (mul_pos hc (Real.rpow_pos_of_pos hv0 _)).ne'
          (Real.rpow_pos_of_pos hlogv _).ne',
        Real.log_mul hc.ne' (Real.rpow_pos_of_pos hv0 _).ne',
        Real.log_rpow hv0, Real.log_rpow hlogv]
      field_simp [hpm.ne', hlogv.ne']; ring
    refine (hlog_tail.comp (tendsto_odeBlowUpSol_nhdsLT hp a T)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [Function.comp_def]
    rw [odeTailIntegral_odeBlowUpSol hp a T ht]
  -- Step 2: Combine `(T - t) / (...) → 1` and `(-log(T - t) / ((p - 1) log v)) ^ a → 1`, then raise
  -- to `-1 / (p - 1)`.
  have hlog_pow : Tendsto (fun t ↦ (-Real.log (T - t) /
      ((p - 1) * Real.log (odeBlowUpSol p a T t))) ^ a) (𝓝[<] T) (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 a (Or.inl one_ne_zero)).tendsto.comp hlog_equiv
  have hprod : Tendsto (fun t ↦ (odeTailIntegral p a (odeBlowUpSol p a T t) /
      ((2 ^ (-a) / (p - 1)) * (odeBlowUpSol p a T t) ^ (-(p - 1)) *
        (Real.log (odeBlowUpSol p a T t)) ^ (-a))) *
      (-Real.log (T - t) / ((p - 1) * Real.log (odeBlowUpSol p a T t))) ^ a)
      (𝓝[<] T) (𝓝 1) := by
    simpa only [Function.comp_def, mul_one] using htail_v.mul hlog_pow
  have hrpow : Tendsto (fun t ↦ ((odeTailIntegral p a (odeBlowUpSol p a T t) /
      ((2 ^ (-a) / (p - 1)) * (odeBlowUpSol p a T t) ^ (-(p - 1)) *
        (Real.log (odeBlowUpSol p a T t)) ^ (-a))) *
      (-Real.log (T - t) / ((p - 1) * Real.log (odeBlowUpSol p a T t))) ^ a) ^ (1 / (p - 1)))
      (𝓝[<] T) (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (1 / (p - 1)) (Or.inl one_ne_zero)).tendsto.comp hprod
  have hv_gt2 : ∀ᶠ t in 𝓝[<] T, 2 < odeBlowUpSol p a T t :=
    (tendsto_odeBlowUpSol_nhdsLT hp a T).eventually_gt_atTop 2
  refine hrpow.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith : T - 1 < T), hv_gt2] with t ht hv2
  have htT : t < T := ht.2
  have hsub : 0 < T - t := sub_pos.mpr htT
  have hsub1 : T - t < 1 := by linarith [ht.1]
  have hnlog : 0 < -Real.log (T - t) := neg_pos.mpr (Real.log_neg hsub hsub1)
  set v := odeBlowUpSol p a T t
  have hv0 : 0 < v := by linarith
  have hlogv : 0 < Real.log v := Real.log_pos (by linarith)
  rw [odeTailIntegral_odeBlowUpSol hp a T htT]
  have hbase : ((T - t) / ((2 ^ (-a) / (p - 1)) * v ^ (-(p - 1)) * (Real.log v) ^ (-a))) *
      (-Real.log (T - t) / ((p - 1) * Real.log v)) ^ a =
      (((T - t) * (-Real.log (T - t)) ^ a) /
        ((2 ^ (-a) / (p - 1) ^ (1 - a)) * v ^ (-(p - 1)))) := by
    rw [Real.div_rpow hnlog.le (mul_pos hpm hlogv).le, Real.mul_rpow hpm.le hlogv.le,
      Real.rpow_sub hpm, Real.rpow_one, Real.rpow_neg hlogv.le]
    have h1 : (Real.log v) ^ a ≠ 0 := (Real.rpow_pos_of_pos hlogv a).ne'
    have h2 : (p - 1) ^ a ≠ 0 := (Real.rpow_pos_of_pos hpm a).ne'
    have h3 : v ^ (-(p - 1)) ≠ 0 := (Real.rpow_pos_of_pos hv0 _).ne'
    have h4 : (2 : ℝ) ^ (-a) ≠ 0 := by positivity
    field_simp [hpm.ne', h1, h2, h3, h4]
  rw [hbase, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow hsub.le (Real.rpow_nonneg hnlog.le a),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hv0.le _),
    ← Real.rpow_mul hnlog.le, ← Real.rpow_mul hv0.le,
    show -(p - 1) * (1 / (p - 1)) = -1 by field_simp [hpm.ne'],
    show a * (1 / (p - 1)) = a / (p - 1) by ring,
    Real.rpow_neg_one, ← odeKappa_def]
  have hpsi_inv : (T - t) ^ (1 / (p - 1)) * (-Real.log (T - t)) ^ (a / (p - 1)) =
      (odeRatePsi p a T t)⁻¹ := by
    rw [odeRatePsi_def, Real.rpow_neg hsub.le, Real.rpow_neg hnlog.le, mul_inv, inv_inv, inv_inv]
  rw [hpsi_inv]
  have hk_ne : odeKappa p a ≠ 0 := (odeKappa_pos hp a).ne'
  have hpsi_ne : odeRatePsi p a T t ≠ 0 := (odeRatePsi_pos p a htT hsub1).ne'
  field_simp [hk_ne, hpsi_ne, hv0.ne']

/-- Counterexample to the printed constant `(2^a / (p - 1)^{1 - a})^{1/(p - 1)}` in `\eqref{equivv}`
(line 370 of `main.tex`): for every $p > 1$, $a \ne 0$, and $T : \mathbb{R}$, the ratio of
$v_T(t)$ to the printed expression does not converge to $1$ as $t \to T^-$ (it converges to
$2^{-2a/(p - 1)} \ne 1$). -/
theorem not_tendsto_odeBlowUpSol_div_printed_odeKappa {p a : ℝ} (hp : 1 < p) (ha : a ≠ 0)
    (T : ℝ) :
    ¬ Tendsto (fun t ↦ odeBlowUpSol p a T t /
        (((2 ^ a / (p - 1) ^ (1 - a)) ^ (1 / (p - 1))) * odeRatePsi p a T t))
      (𝓝[<] T) (𝓝 1) := by
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have htrue := tendsto_odeBlowUpSol_div_odeKappa_mul_odeRatePsi hp a T
  have hratio : odeKappa p a / ((2 ^ a / (p - 1) ^ (1 - a)) ^ (1 / (p - 1))) =
      (2 : ℝ) ^ (-2 * a / (p - 1)) := by
    rw [odeKappa_def, ← Real.div_rpow (by positivity) (by positivity)]
    have hden : (p - 1) ^ (1 - a) ≠ 0 := (Real.rpow_pos_of_pos hpm _).ne'
    have h2a : (2 : ℝ) ^ a ≠ 0 := by positivity
    have hinner : (2 ^ (-a) / (p - 1) ^ (1 - a)) / (2 ^ a / (p - 1) ^ (1 - a)) =
        (2 : ℝ) ^ (-2 * a) := by
      rw [div_div_div_cancel_right₀ hden, ← Real.rpow_sub zero_lt_two,
        show -a - a = -2 * a by ring]
    rw [hinner, ← Real.rpow_mul zero_le_two, show -2 * a * (1 / (p - 1)) = -2 * a / (p - 1) by ring]
  have hactual : Tendsto (fun t ↦ odeBlowUpSol p a T t /
      (((2 ^ a / (p - 1) ^ (1 - a)) ^ (1 / (p - 1))) * odeRatePsi p a T t))
      (𝓝[<] T) (𝓝 ((2 : ℝ) ^ (-2 * a / (p - 1)))) := by
    have hmul : Tendsto (fun t ↦ (odeBlowUpSol p a T t / (odeKappa p a * odeRatePsi p a T t)) *
        (odeKappa p a / ((2 ^ a / (p - 1) ^ (1 - a)) ^ (1 / (p - 1)))))
        (𝓝[<] T) (𝓝 ((2 : ℝ) ^ (-2 * a / (p - 1)))) := by
      simpa only [one_mul, hratio] using
        htrue.mul_const (odeKappa p a / ((2 ^ a / (p - 1) ^ (1 - a)) ^ (1 / (p - 1))))
    refine hmul.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : T - 1 < T)] with t ht
    have hk_ne : odeKappa p a ≠ 0 := (odeKappa_pos hp a).ne'
    have hpsi_ne : odeRatePsi p a T t ≠ 0 := (odeRatePsi_pos p a ht.2 (by linarith [ht.1])).ne'
    have hpk_ne : ((2 ^ a / (p - 1) ^ (1 - a)) ^ (1 / (p - 1)) : ℝ) ≠ 0 := by positivity
    field_simp [hk_ne, hpsi_ne, hpk_ne]
  intro hfalse
  have heq : (2 : ℝ) ^ (-2 * a / (p - 1)) = 1 := tendsto_nhds_unique hactual hfalse
  have hexp_ne : -2 * a / (p - 1) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) ha) hpm.ne'
  rcases lt_or_gt_of_ne hexp_ne with hneg | hpos
  · exact (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hneg).ne heq
  · exact (Real.one_lt_rpow one_lt_two hpos).ne' heq

/-- Concrete specialization of `not_tendsto_odeBlowUpSol_div_printed_odeKappa` at $p = 2, a = 1,
T = 1$ (which satisfies `IsSubcritical N 2` for $N \le 5$): the printed constant is $2$, whereas
$v_1(t) / \psi_1(t) \to 1 / 2$. -/
theorem not_tendsto_odeBlowUpSol_div_printed_odeKappa_two_one :
    ¬ Tendsto (fun t ↦ odeBlowUpSol 2 1 1 t /
        (((2 ^ (1 : ℝ) / (2 - 1 : ℝ) ^ (1 - 1 : ℝ)) ^ (1 / (2 - 1 : ℝ))) * odeRatePsi 2 1 1 t))
      (𝓝[<] 1) (𝓝 1) :=
  not_tendsto_odeBlowUpSol_div_printed_odeKappa one_lt_two one_ne_zero 1

/-! ### Part 4: Spatially homogeneous PDE blow-up witness (intended-domain non-vacuity) -/

/-- Spatially homogeneous finite-time blow-up solution $u(t, x) = v_T(t)$ of `\eqref{gen}` on
$\mathbb{R}^N$. -/
def homogeneousBlowUpSol (N : ℕ) (p a T : ℝ) : ℝ → EuclideanSpace ℝ (Fin N) → ℝ :=
  fun t _ ↦ odeBlowUpSol p a T t

theorem homogeneousBlowUpSol_def (N : ℕ) (p a T t : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    homogeneousBlowUpSol N p a T t x = odeBlowUpSol p a T t := by rfl

/-- For every dimension $N \in \mathbb{N}$, $p > 1$, $a \in \mathbb{R}$, and $T > 0$,
`homogeneousBlowUpSol N p a T` is a genuine classical and mild finite-time blow-up solution
satisfying `IsSemilinearHeatBlowUpSol N p a T`. -/
theorem isSemilinearHeatBlowUpSol_homogeneousBlowUpSol (N : ℕ) {p a T : ℝ}
    (hp : 1 < p) (hT : 0 < T) :
    IsSemilinearHeatBlowUpSol N p a T (homogeneousBlowUpSol N p a T) := by
  rw [isSemilinearHeatBlowUpSol_iff]
  refine ⟨hT, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact memLp_top_const (odeBlowUpSol p a T 0)
  · have hcont : ContinuousOn (odeBlowUpSol p a T) (Ioo 0 T) :=
      (continuousOn_odeBlowUpSol hp a T).mono Ioo_subset_Iio_self
    exact hcont.comp continuousOn_fst fun q hq ↦ hq.1
  · intro t _
    exact contDiff_const
  · intro t₁ ht₁
    refine ⟨odeBlowUpSol p a T t₁, (odeBlowUpSol_pos hp a T ht₁.2).le, fun t ht _ ↦ ?_⟩
    rw [homogeneousBlowUpSol_def, abs_of_pos (odeBlowUpSol_pos hp a T (ht.2.trans_lt ht₁.2))]
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_odeBlowUpSol hp a T (hlt.trans ht₁.2) ht₁.2 hlt).le
  · intro t ht x
    rw [homogeneousBlowUpSol_def]
    have hcauchy : TauCeti.heatCauchyPotential (homogeneousBlowUpSol N p a T 0) t x =
        odeBlowUpSol p a T 0 := by
      rw [TauCeti.heatCauchyPotential_def]
      simp only [homogeneousBlowUpSol_def, integral_smul_const,
        TauCeti.integral_heatKernel one_pos, one_smul]
    have hduhamel : TauCeti.heatDuhamelPotential
        (fun s y ↦ nonlinearity p a (homogeneousBlowUpSol N p a T s y)) t x =
        odeBlowUpSol p a T t - odeBlowUpSol p a T 0 := by
      have hfun : (fun s (y : EuclideanSpace ℝ (Fin N)) ↦
          nonlinearity p a (homogeneousBlowUpSol N p a T s y)) =
          fun s _ ↦ nonlinearity p a (odeBlowUpSol p a T s) := rfl
      rw [TauCeti.heatDuhamelPotential_def]
      have hcongr : ∫ s in (0 : ℝ)..t,
          (TauCeti.heatKernel (t - s) ⋆
            fun y : EuclideanSpace ℝ (Fin N) ↦
              nonlinearity p a (homogeneousBlowUpSol N p a T s y)) x =
          ∫ s in (0 : ℝ)..t, nonlinearity p a (odeBlowUpSol p a T s) := by
        refine intervalIntegral.integral_congr_ae_restrict ?_
        rw [Set.uIoc_of_le ht.1.le, ← restrict_Ioo_eq_restrict_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [MeasureTheory.convolution_def]
        simp only [ContinuousLinearMap.lsmul_apply, homogeneousBlowUpSol_def, smul_eq_mul]
        rw [integral_mul_const, TauCeti.integral_heatKernel (sub_pos.mpr hs.2), one_mul]
      rw [hcongr]
      have hcont_v : ContinuousOn (odeBlowUpSol p a T) (Icc 0 t) :=
        (continuousOn_odeBlowUpSol hp a T).mono fun s hs ↦ lt_of_le_of_lt hs.2 ht.2
      have hint_fv : IntervalIntegrable
          (fun s ↦ nonlinearity p a (odeBlowUpSol p a T s)) volume 0 t :=
        ((continuous_nonlinearity hp a).comp_continuousOn hcont_v).intervalIntegrable_of_Icc ht.1.le
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hcont_v
        (fun s hs ↦ hasDerivAt_odeBlowUpSol hp a T (hs.2.trans ht.2)) hint_fv
    rw [hcauchy, hduhamel]; ring
  · intro t ht x
    have hlap : Δ (homogeneousBlowUpSol N p a T t) x = 0 := by
      change Δ (fun _ : EuclideanSpace ℝ (Fin N) ↦ odeBlowUpSol p a T t) x = 0
      simp
    rw [hlap, zero_add]
    exact hasDerivAt_odeBlowUpSol hp a T ht.2
  · have htop : Tendsto (fun t ↦ ENNReal.ofReal (odeBlowUpSol p a T t)) (𝓝[<] T) (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp (tendsto_odeBlowUpSol_nhdsLT hp a T)
    refine htop.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpos := odeBlowUpSol_pos hp a T ht
    have heq : homogeneousBlowUpSol N p a T t = fun _ ↦ odeBlowUpSol p a T t := rfl
    rw [heq, eLpNorm_exponent_top aestronglyMeasurable_const,
      eLpNormEssSup_const (odeBlowUpSol p a T t) (NeZero.ne volume),
      Real.eNorm_eq_ofReal hpos.le]

/-- `homogeneousBlowUpSol N p a T` blows up at the Type I rate for all $p > 1$ and $T > 0$. -/
theorem isTypeIBlowUp_homogeneousBlowUpSol (N : ℕ) {p a T : ℝ} (hp : 1 < p) (hT : 0 < T) :
    IsTypeIBlowUp N p a T (homogeneousBlowUpSol N p a T) := by
  rw [isTypeIBlowUp_iff_exists_eLpNorm_le_odeRatePsi]
  have hlim := tendsto_odeBlowUpSol_div_odeKappa_mul_odeRatePsi hp a T
  have hev : {t | odeBlowUpSol p a T t / (odeKappa p a * odeRatePsi p a T t) < 2} ∈ 𝓝[<] T :=
    hlim.eventually (Iio_mem_nhds one_lt_two)
  rw [mem_nhdsLT_iff_exists_Ioo_subset] at hev
  obtain ⟨s, hsT, hs_sub⟩ := hev
  have hsT' : s < T := hsT
  let t₀ : ℝ := max 0 (max (T - 1 / 2) ((s + T) / 2))
  have ht₀_T : t₀ < T := max_lt hT (max_lt (by linarith) (by linarith))
  refine ⟨t₀, ⟨le_max_left _ _, ht₀_T⟩, ?_, 2 * odeKappa p a,
    mul_pos zero_lt_two (odeKappa_pos hp a), fun t ht ↦ ?_⟩
  · have : T - 1 / 2 ≤ t₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  · have hst : s < t := by
      have : (s + T) / 2 ≤ t₀ := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith [ht.1]
    have hsub1 : T - t < 1 := by
      have : T - 1 / 2 ≤ t₀ := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith [ht.1]
    have hden_pos : 0 < odeKappa p a * odeRatePsi p a T t :=
      mul_pos (odeKappa_pos hp a) (odeRatePsi_pos p a ht.2 hsub1)
    have hlt2 : odeBlowUpSol p a T t < 2 * (odeKappa p a * odeRatePsi p a T t) :=
      (div_lt_iff₀ hden_pos).mp (hs_sub ⟨hst, ht.2⟩)
    have hv_pos := odeBlowUpSol_pos hp a T ht.2
    have heq : homogeneousBlowUpSol N p a T t = fun _ ↦ odeBlowUpSol p a T t := rfl
    rw [heq, eLpNorm_exponent_top aestronglyMeasurable_const,
      eLpNormEssSup_const (odeBlowUpSol p a T t) (NeZero.ne volume),
      Real.eNorm_eq_ofReal hv_pos.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Joint non-vacuity of the main theorem hypotheses: for every spatial dimension $N$,
subcritical exponent $p$ (`IsSubcritical N p`), $a \in \mathbb{R}$, and blow-up time $T > 0$,
there exists a genuine Type I finite-time blow-up solution satisfying `IsSemilinearHeatBlowUpSol`.
-/
theorem exists_isSemilinearHeatBlowUpSol (N : ℕ) {p : ℝ} (hp : IsSubcritical N p) (a : ℝ)
    {T : ℝ} (hT : 0 < T) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ,
      IsSemilinearHeatBlowUpSol N p a T u ∧ IsTypeIBlowUp N p a T u := by
  have hp1 : 1 < p := (isSubcritical_iff N p).mp hp |>.1
  exact ⟨homogeneousBlowUpSol N p a T,
    isSemilinearHeatBlowUpSol_homogeneousBlowUpSol N hp1 hT,
    isTypeIBlowUp_homogeneousBlowUpSol N hp1 hT⟩

/-! ### Part 5: Parabolic comparison lower bound $\|u(t)\|_{L^\infty} \ge v_T(t)$ (Remark 2) -/

private lemma ae_abs_le_of_eLpNorm_top_le {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hgm : AEStronglyMeasurable g volume) {M : ℝ}
    (hM : 0 ≤ M) (hg : eLpNorm g ⊤ volume ≤ ENNReal.ofReal M) :
    ∀ᵐ y, |g y| ≤ M := by
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume)] with y hy
  rw [← eLpNorm_exponent_top hgm] at hy
  have hle := hy.trans hg
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hM] at hle

/-- Parabolic comparison principle against spatially homogeneous supersolutions on
$[t_0, t_1] \times \mathbb{R}^N$: if $u$ satisfies `IsSemilinearHeatBlowUpSol N p a T u` and
$|u(t_0, x)| \le V(t_0)$ everywhere for $0 < t_0 \le t_1 < T$, where $V'(t) = f(V(t))$ and
$V \ge 0$ on $[t_0, t_1]$, then $|u(t, x)| \le V(t)$ on $[t_0, t_1] \times \mathbb{R}^N$. -/
private lemma abs_le_homogeneous_supersol_on_Icc {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ < T)
    {V : ℝ → ℝ} (hV_cont : ContinuousOn V (Icc t₀ t₁))
    (hV_deriv : ∀ t ∈ Ioo t₀ t₁, HasDerivAt V (nonlinearity p a (V t)) t)
    (hinit : ∀ x, |u t₀ x| ≤ V t₀) :
    ∀ t ∈ Icc t₀ t₁, ∀ x, |u t x| ≤ V t := by
  rcases eq_or_lt_of_le ht₀₁ with rfl | hlt
  · intro t ht x
    obtain rfl : t = t₀ := le_antisymm ht.2 ht.1
    exact hinit x
  obtain ⟨Mu, hMu0, hMu⟩ := hu.bounded_on_Ioc t₁ ⟨ht₀.trans hlt, ht₁⟩
  obtain ⟨MV_raw, hMV_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hV_cont
  let M : ℝ := max Mu (|MV_raw| + 1)
  have hM0 : 0 ≤ M := le_trans hMu0 (le_max_left _ _)
  obtain ⟨K, hKlip⟩ := exists_lipschitzOnWith_nonlinearity hp a M
  rw [lipschitzOnWith_iff_dist_le_mul] at hKlip
  let τ : ℝ := t₁ - t₀
  have hτ : 0 < τ := sub_pos.mpr hlt
  have hone_side : ∀ (w : ℝ → EuclideanSpace ℝ (Fin N) → ℝ),
      ContinuousOn (Function.uncurry w) (Ioo 0 T ×ˢ univ) →
      (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (w t)) →
      (∀ t ∈ Ioc 0 t₁, ∀ x, |w t x| ≤ Mu) →
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ w s x) (Δ (w t) x + nonlinearity p a (w t x)) t) →
      (∀ x, w t₀ x ≤ V t₀) →
      ∀ s ∈ Icc 0 τ, ∀ x, w (t₀ + s) x ≤ V (t₀ + s) := by
    intro w hw_cont hw_cd hw_bd hw_deriv hw_init
    set U : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s x ↦ w (t₀ + s) x
    set W : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s _ ↦ V (t₀ + s)
    let aMat : ℝ → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ := fun _ _ ↦ 1
    let bVec : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun _ _ ↦ 0
    let cCoef : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s x ↦
      if U s x = W s x then 0
      else (nonlinearity p a (U s x) - nonlinearity p a (W s x)) / (U s x - W s x)
    have hsub_mem : ∀ s ∈ Icc 0 τ, t₀ + s ∈ Icc t₀ t₁ ∧ t₀ + s ∈ Ioc 0 t₁ := fun s hs ↦
      ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    have hsub_Ioo : ∀ s ∈ Ioo 0 τ, t₀ + s ∈ Ioo t₀ t₁ ∧ t₀ + s ∈ Ioo 0 T := fun s hs ↦
      ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    have hUW_mem : ∀ s ∈ Icc 0 τ, ∀ x, U s x ∈ Icc (-M) M ∧ W s x ∈ Icc (-M) M := by
      intro s hs x
      have hU : |U s x| ≤ M := (hw_bd (t₀ + s) (hsub_mem s hs).2 x).trans (le_max_left _ _)
      have hW : |W s x| ≤ M := by
        have h1 := hMV_raw (t₀ + s) (hsub_mem s hs).1
        rw [Real.norm_eq_abs] at h1
        exact (h1.trans (le_trans (le_abs_self MV_raw) (by linarith))).trans (le_max_right _ _)
      exact ⟨abs_le.mp hU, abs_le.mp hW⟩
    have hc_le : ∀ ⦃s⦄, s ∈ Ioo 0 τ → ∀ x, cCoef s x ≤ K := by
      intro s hs x
      dsimp only [cCoef]
      split_ifs with heq
      · exact K.coe_nonneg
      · have hmem := hUW_mem s ⟨hs.1.le, hs.2.le⟩ x
        have hlip := hKlip (U s x) hmem.1 (W s x) hmem.2
        rw [Real.dist_eq, Real.dist_eq] at hlip
        have hpos_diff : 0 < |U s x - W s x| := abs_pos.mpr (sub_ne_zero.mpr heq)
        calc (nonlinearity p a (U s x) - nonlinearity p a (W s x)) / (U s x - W s x)
            ≤ |(nonlinearity p a (U s x) - nonlinearity p a (W s x)) / (U s x - W s x)| :=
              le_abs_self _
          _ = |nonlinearity p a (U s x) - nonlinearity p a (W s x)| / |U s x - W s x| :=
              abs_div _ _
          _ ≤ K := (div_le_iff₀ hpos_diff).mpr hlip
    have hlap_eq_sum : ∀ (g : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)),
        ∑ i, ∑ j, (1 : Matrix (Fin N) (Fin N) ℝ) i j *
          fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        Δ g x := by
      intro g x
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin N) ℝ)]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    refine TauCeti.PDE.le_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_le_initial
      (a := aMat) (b := bVec) (c := cCoef) (Lam := (N : ℝ)) (β := 0) (γ := K)
      ?_ ?_ ?_ hc_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro _ _ _ ξ
      simp only [aMat, Matrix.toQuadraticForm'_apply, Matrix.one_mulVec, dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ.ofLp i)
    · intro _ _ x
      simp only [aMat, Matrix.trace_one, Fintype.card_fin]
      nlinarith [sq_nonneg ‖x‖]
    · intro _ _ _; simp [bVec]
    · refine hw_cont.comp (by fun_prop : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        (t₀ + q.1, q.2)) (Icc 0 τ ×ˢ univ)) fun q hq ↦ ?_
      exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, trivial⟩
    · exact (hV_cont.comp (by fun_prop : ContinuousOn (fun s : ℝ ↦ t₀ + s) (Icc 0 τ))
        fun s hs ↦ (hsub_mem s hs).1).comp continuousOn_fst fun q hq ↦ hq.1
    · refine ⟨2 * M, ?_⟩
      rintro _ ⟨⟨s, x⟩, ⟨hs, -⟩, rfl⟩
      obtain ⟨hU, hW⟩ := hUW_mem s hs x
      simp only [Function.uncurry_apply_pair, Pi.sub_apply]
      linarith [hU.2, hW.1]
    · intro s hs x
      exact (hw_cd (t₀ + s) (hsub_Ioo s hs).2).contDiffAt
    · intro _ _ _
      exact contDiffAt_const
    · intro s hs x
      exact ((hw_deriv (t₀ + s) (hsub_Ioo s hs).2 x).comp s
        ((hasDerivAt_id s).const_add t₀)).differentiableAt
    · intro s hs _
      exact ((hV_deriv (t₀ + s) (hsub_Ioo s hs).1).comp s
        ((hasDerivAt_id s).const_add t₀)).differentiableAt
    · intro s hs x
      have hdU : deriv (fun r ↦ U r x) s = Δ (U s) x + nonlinearity p a (U s x) := by
        have hcomp := ((hw_deriv (t₀ + s) (hsub_Ioo s hs).2 x).comp s
          ((hasDerivAt_id s).const_add t₀)).deriv
        simpa only [Function.comp_def, id_eq, mul_one] using hcomp
      have hdW : deriv (fun r ↦ W r x) s = nonlinearity p a (W s x) := by
        have hcomp := ((hV_deriv (t₀ + s) (hsub_Ioo s hs).1).comp s
          ((hasDerivAt_id s).const_add t₀)).deriv
        simpa only [Function.comp_def, id_eq, mul_one] using hcomp
      have hlapW : Δ (W s) x = 0 := by
        change Δ (fun _ : EuclideanSpace ℝ (Fin N) ↦ V (t₀ + s)) x = 0
        simp
      dsimp only [aMat, bVec]
      rw [hlap_eq_sum (U s) x, hlap_eq_sum (W s) x, hdU, hdW, hlapW, map_zero, map_zero,
        add_zero, zero_add, zero_add]
      have hc_diff : cCoef s x * (U s x - W s x) =
          nonlinearity p a (U s x) - nonlinearity p a (W s x) := by
        dsimp only [cCoef]
        split_ifs with heq
        · simp [heq]
        · exact div_mul_cancel₀ _ (sub_ne_zero.mpr heq)
      linarith
    · intro x
      simpa [U, W] using hw_init x
  intro t ht x
  have hs : t - t₀ ∈ Icc 0 τ := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 t₀⟩
  have h1 := hone_side u hu.continuousOn hu.contDiff_two
    (fun r hr y ↦ hMu r hr y) hu.hasDerivAt (fun y ↦ (abs_le.mp (hinit y)).2) (t - t₀) hs x
  have h2 := hone_side (-u)
    (hu.continuousOn.neg.congr fun _ _ ↦ rfl)
    (fun r hr ↦ (hu.contDiff_two r hr).neg)
    (fun r hr y ↦ by simpa using hMu r hr y)
    (fun r hr y ↦ by
      have hd : HasDerivAt (fun s ↦ (-u) s y) (-(Δ (u r) y + nonlinearity p a (u r y))) r :=
        (hu.hasDerivAt r hr y).neg
      have hlap : Δ ((-u) r) y = -Δ (u r) y := by
        change Δ (-(u r)) y = -Δ (u r) y
        rw [congrFun laplacian_neg y, Pi.neg_apply]
      refine hd.congr_deriv ?_
      rw [hlap]
      simp only [Pi.neg_apply, nonlinearity_neg]
      ring)
    (fun y ↦ by simpa using (neg_le.mp (abs_le.mp (hinit y)).1)) (t - t₀) hs x
  simp only [add_sub_cancel, Pi.neg_apply] at h1 h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- If $\|u(0)\|_{L^\infty} \le M_0$, the mild representation gives a short-time $L^\infty$ bound
$|u(t, x)| \le M_0 + \varepsilon$ for sufficiently small $t > 0$. -/
private lemma limsup_sup_abs_le_initial_of_mild {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hu₀ : eLpNorm (u 0) ⊤ volume ≤ ENNReal.ofReal M₀) :
    ∀ ε > 0, ∃ δ ∈ Ioo 0 T, ∀ t ∈ Ioo 0 δ, ∀ x, |u t x| ≤ M₀ + ε := by
  intro ε hε
  let t₁ : ℝ := T / 2
  have ht₁ : t₁ ∈ Ioo 0 T := ⟨half_pos hu.blowUpTime_pos, half_lt_self hu.blowUpTime_pos⟩
  obtain ⟨Mu, hMu0, hMu⟩ := hu.bounded_on_Ioc t₁ ht₁
  obtain ⟨Mf_raw, hMf_raw⟩ := (isCompact_Icc (a := -Mu) (b := Mu)).exists_bound_of_continuousOn
    (continuous_nonlinearity hp a).continuousOn
  let Mf : ℝ := max Mf_raw 1
  have hMf_pos : 0 < Mf := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := min t₁ (ε / Mf)
  have hδ_pos : 0 < δ := lt_min ht₁.1 (div_pos hε hMf_pos)
  have hδ_T : δ < T := (min_le_left _ _).trans_lt ht₁.2
  refine ⟨δ, ⟨hδ_pos, hδ_T⟩, fun t ht x ↦ ?_⟩
  have ht_Ioo : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hδ_T⟩
  have hae0 : ∀ᵐ y, ‖u 0 y‖ ≤ M₀ := by
    simpa only [Real.norm_eq_abs] using
      ae_abs_le_of_eLpNorm_top_le hu.memLp_zero.aestronglyMeasurable hM₀ hu₀
  have hcauchy : |TauCeti.heatCauchyPotential (u 0) t x| ≤ M₀ := by
    rw [TauCeti.heatCauchyPotential_eq_convolution (u 0) ht.1 x, ← Real.norm_eq_abs]
    exact TauCeti.norm_heatKernel_convolution_le ht.1 hae0 x
  have hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
      ∀ᵐ y : EuclideanSpace ℝ (Fin N), ‖nonlinearity p a (u s y)‖ ≤ Mf := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ae_of_all _ fun y ↦ ?_
    have hs_Ioc : s ∈ Ioc 0 t₁ := ⟨hs.1, (hs.2.trans ht.2).le.trans (min_le_left _ _)⟩
    exact (hMf_raw (u s y) (abs_le.mp (hMu s hs_Ioc y))).trans (le_max_left _ _)
  have hduhamel : |TauCeti.heatDuhamelPotential (fun s y ↦ nonlinearity p a (u s y)) t x| ≤
      Mf * t := by
    rw [← Real.norm_eq_abs]
    exact TauCeti.norm_heatDuhamelPotential_le ht.1.le hfM x
  have hMft : Mf * t < ε := by
    have ht_div : t < ε / Mf := ht.2.trans_le (min_le_right _ _)
    exact (lt_div_iff₀' hMf_pos).mp ht_div
  rw [hu.mild_eq t ht_Ioo x]
  linarith [abs_add_le (TauCeti.heatCauchyPotential (u 0) t x)
    (TauCeti.heatDuhamelPotential (fun s y ↦ nonlinearity p a (u s y)) t x)]

/-- Comparison lower bound on finite-time blow-up solutions (Remark 2, lines 812–819 of
`main.tex`): for every $N \in \mathbb{N}$, $p > 1$, $a \in \mathbb{R}$, $T : \mathbb{R}$, and
every blow-up solution $u$ satisfying `IsSemilinearHeatBlowUpSol N p a T u`, one has
$\|u(t)\|_{L^\infty(\mathbb{R}^N)} \ge v_T(t)$ for all $t \in [0, T)$. -/
theorem odeBlowUpSol_le_eLpNorm_of_isSemilinearHeatBlowUpSol {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    ENNReal.ofReal (odeBlowUpSol p a T t) ≤ eLpNorm (u t) ⊤ volume := by
  by_contra hlt
  push Not at hlt
  have hlt_top : eLpNorm (u t) ⊤ volume < ⊤ := hlt.trans_le le_top
  let M₀ : ℝ := (eLpNorm (u t) ⊤ volume).toReal
  have hM₀_nn : 0 ≤ M₀ := ENNReal.toReal_nonneg
  have hu_eq_M₀ : ENNReal.ofReal M₀ = eLpNorm (u t) ⊤ volume :=
    ENNReal.ofReal_toReal hlt_top.ne
  have hM₀_lt : M₀ < odeBlowUpSol p a T t := by
    by_contra hge
    push Not at hge
    exact hlt.not_ge (hu_eq_M₀ ▸ ENNReal.ofReal_le_ofReal hge)
  -- Choose `V₀ ∈ (M₀, v_T(t))` so `V₀ > 0`, and shift the ODE blow-up time to `T' > T`.
  let V₀ : ℝ := (M₀ + odeBlowUpSol p a T t) / 2
  have hV₀_gt : M₀ < V₀ := by dsimp only [V₀]; linarith
  have hV₀_lt : V₀ < odeBlowUpSol p a T t := by dsimp only [V₀]; linarith
  have hV₀_pos : 0 < V₀ := lt_of_le_of_lt hM₀_nn hV₀_gt
  let T' : ℝ := t + odeTailIntegral p a V₀
  have hTT' : T < T' := by
    have hanti := strictAntiOn_odeTailIntegral hp a hV₀_pos (odeBlowUpSol_pos hp a T ht.2) hV₀_lt
    rw [odeTailIntegral_odeBlowUpSol hp a T ht.2] at hanti
    dsimp only [T']; linarith
  have hvT'_t : odeBlowUpSol p a T' t = V₀ := by
    have : t = T' - odeTailIntegral p a V₀ := by dsimp only [T']; ring
    rw [this]
    exact odeBlowUpSol_odeTailIntegral hp a T' hV₀_pos
  -- Establish a starting time `t₀ ∈ (t, T)` where `|u t₀ x| ≤ odeBlowUpSol p a T' t₀` for all `x`.
  have hexists_t₀ : ∃ t₀ ∈ Ioo 0 T, t ≤ t₀ ∧ ∀ x, |u t₀ x| ≤ odeBlowUpSol p a T' t₀ := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · obtain ⟨δ, hδ, hsmall⟩ := limsup_sup_abs_le_initial_of_mild hp hu hM₀_nn hu_eq_M₀.symm.le
        (V₀ - M₀) (sub_pos.mpr hV₀_gt)
      let t₀ : ℝ := δ / 2
      have ht₀_Ioo : t₀ ∈ Ioo 0 δ := ⟨half_pos hδ.1, half_lt_self hδ.1⟩
      have h0T' : 0 < T' := hu.blowUpTime_pos.trans hTT'
      refine ⟨t₀, ⟨ht₀_Ioo.1, ht₀_Ioo.2.trans hδ.2⟩, ht₀_Ioo.1.le, fun x ↦ ?_⟩
      have h1 : |u t₀ x| ≤ V₀ := by linarith [hsmall t₀ ht₀_Ioo x]
      have h2 : V₀ < odeBlowUpSol p a T' t₀ := by
        rw [← hvT'_t]
        exact strictMonoOn_odeBlowUpSol hp a T' h0T'
          ((ht₀_Ioo.2.trans hδ.2).trans hTT') ht₀_Ioo.1
      exact h1.trans h2.le
    · -- For `0 < t < T`, `u t` is continuous so `|u t x| ≤ M₀` everywhere!
      have hcont_ut : Continuous (u t) := (hu.contDiff_two t ⟨ht_pos, ht.2⟩).continuous
      have hae : ∀ᵐ x, |u t x| ≤ M₀ :=
        ae_abs_le_of_eLpNorm_top_le hcont_ut.aestronglyMeasurable hM₀_nn hu_eq_M₀.symm.le
      have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin N) | |u t x| ≤ M₀} :=
        isClosed_le hcont_ut.abs continuous_const
      have hall : ∀ x, |u t x| ≤ M₀ := fun x ↦ by
        have hdense : Dense {y : EuclideanSpace ℝ (Fin N) | |u t y| ≤ M₀} :=
          (volume : Measure (EuclideanSpace ℝ (Fin N))).dense_of_ae hae
        have hmem : x ∈ closure {y : EuclideanSpace ℝ (Fin N) | |u t y| ≤ M₀} := hdense x
        rwa [hclosed.closure_eq] at hmem
      exact ⟨t, ⟨ht_pos, ht.2⟩, le_rfl, fun x ↦ (hall x).trans (hvT'_t ▸ hV₀_gt.le)⟩
  obtain ⟨t₀, ht₀, _, hinit_t₀⟩ := hexists_t₀
  -- Now compare `u` with `odeBlowUpSol p a T'` on `[t₀, s]` for every `s ∈ [t₀, T)`!
  let B : ℝ := odeBlowUpSol p a T' T
  have hev_le : ∀ᶠ s in 𝓝[<] T, eLpNorm (u s) ⊤ volume ≤ ENNReal.ofReal B := by
    filter_upwards [Ioo_mem_nhdsLT ht₀.2] with s hs
    have hpt : ∀ x, |u s x| ≤ odeBlowUpSol p a T' s :=
      abs_le_homogeneous_supersol_on_Icc hp hu ht₀.1 hs.1.le hs.2
        ((continuousOn_odeBlowUpSol hp a T').mono fun r hr ↦ lt_of_le_of_lt hr.2 (hs.2.trans hTT'))
        (fun r hr ↦ hasDerivAt_odeBlowUpSol hp a T' (hr.2.trans (hs.2.trans hTT')))
        hinit_t₀ s ⟨hs.1.le, le_rfl⟩
    have hmono : odeBlowUpSol p a T' s < B :=
      strictMonoOn_odeBlowUpSol hp a T' (hs.2.trans hTT') hTT' hs.2
    have hcont_us : Continuous (u s) := (hu.contDiff_two s ⟨ht₀.1.trans hs.1, hs.2⟩).continuous
    rw [eLpNorm_exponent_top hcont_us.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hpt x).trans hmono.le
  -- Contradicts `eLpNorm (u s) ⊤ volume → ⊤` as `s → T⁻`!
  have hev_gt : ∀ᶠ s in 𝓝[<] T, ENNReal.ofReal B < eLpNorm (u s) ⊤ volume :=
    hu.tendsto_eLpNorm_top.eventually (Ioi_mem_nhds ENNReal.ofReal_lt_top)
  obtain ⟨s, hs1, hs2⟩ := (hev_le.and hev_gt).exists
  exact hs2.not_ge hs1

end Papers.arxiv_2102_00768

end
