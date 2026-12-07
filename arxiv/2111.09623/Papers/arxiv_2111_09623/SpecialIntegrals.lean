module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of a
   Mathieu-exponential series", arXiv:2111.09623 (v2), https://arxiv.org/abs/2111.09623. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.PoincareScale
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2111_09623.BesselKSlit
public import Papers.arxiv_2111_09623.LaplaceMathieuBase
public import Papers.arxiv_2111_09623.LaplaceMathieuStruve
public import Papers.arxiv_2111_09623.PoissonBessel
public import Papers.arxiv_2111_09623.Struve

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Special Integrals and Sectorial Poincaré Asymptotics for $J_\mu(a; \lambda)$

This umbrella-and-asymptotics module re-exports `BesselKSlit`, `PoissonBessel`, `Struve`,
`LaplaceMathieuBase`, and `LaplaceMathieuStruve`, and proves in Lean with standard axioms the
uniform sectorial $O(\|a\|^{-2\mu - 2N})$ error bounds and all-orders Poincaré asymptotic
expansion of $J_\mu(a; \lambda)$ on $\overline{\Sigma}_{\pi / 2 - \delta}$ for all
$\mu \in \mathbb{R}$ and $\lambda > 0$.

## Main declarations

* `Papers.arxiv_2111_09623.laplaceMathieuAsympCoeff`,
  `Papers.arxiv_2111_09623.laplaceMathieuAsympTerm`,
  `Papers.arxiv_2111_09623.laplaceMathieuAsympTerm_eq_pochhammer`.
* `Papers.arxiv_2111_09623.exists_norm_laplaceMathieuIntegral_sub_sum_le`,
  `Papers.arxiv_2111_09623.hasAllOrdersPoincareExpansion_laplaceMathieuIntegral`,
  `Papers.arxiv_2111_09623.hasAllOrdersPoincareExpansion_laplaceMathieuIntegral_ray`.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Section 4 (lines 429–431):
  all-orders asymptotic expansion of $J_\mu(a; \lambda)$ as $|a| \to \infty$ in
  $|\arg a| \le \pi / 2 - \delta$ for all $\mu \in \mathbb{R}$.

## Formalization Notes

None (see `LaplaceMathieuBase` for the $\lambda = 0$, $\mu \le 1 / 2$ convergence erratum).
-/

public section

noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

/-! ### 2.2. Uniform sectorial all-orders Poincaré asymptotics of $J_\mu(a; \lambda)$ -/

/-- $k$-th asymptotic coefficient $c_k(\mu, \lambda) =
\frac{(-1)^k (2k)!\,(\mu)_k}{k!\,\lambda^{2k + 1}}$ of the large-$a$ Poincaré expansion of
$J_\mu(a; \lambda)$. -/
noncomputable def laplaceMathieuAsympCoeff (μ lam : ℝ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * (((2 * k).factorial : ℂ) * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
    ((k.factorial : ℂ) * (lam : ℂ) ^ (2 * k + 1)))

/-- Unfolding formula for `laplaceMathieuAsympCoeff`. -/
theorem laplaceMathieuAsympCoeff_def (μ lam : ℝ) (k : ℕ) :
    laplaceMathieuAsympCoeff μ lam k =
      (-1 : ℂ) ^ k * (((2 * k).factorial : ℂ) * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
        ((k.factorial : ℂ) * (lam : ℂ) ^ (2 * k + 1))) := by
  rfl

/-- $k$-th asymptotic term
$\frac{(-1)^k (2k)!\,(\mu)_k}{k!\,\lambda^{2k + 1} a^{2\mu + 2k}} =
\frac{a^{1 - 2\mu}}{2} \frac{(-1)^k (1 / 2)_k (\mu)_k}{(1 / 2 \cdot \lambda a)^{2k + 1}}$
of $J_\mu(a; \lambda)$. -/
noncomputable def laplaceMathieuAsympTerm (μ lam : ℝ) (a : ℂ) (k : ℕ) : ℂ :=
  laplaceMathieuAsympCoeff μ lam k * a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ)

/-- Unfolding formula for `laplaceMathieuAsympTerm`. -/
theorem laplaceMathieuAsympTerm_def (μ lam : ℝ) (a : ℂ) (k : ℕ) :
    laplaceMathieuAsympTerm μ lam a k =
      laplaceMathieuAsympCoeff μ lam k * a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) := by
  rfl

private lemma two_pow_two_mul_factorial_mul_pochhammer_half (k : ℕ) :
    (2 : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) =
      ((2 * k).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, show 2 * (k + 1) = 2 * k + 2 by omega,
      pow_add, Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k)]
    push_cast
    linear_combination (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ih

/-- Algebraic equivalence between the explicit factorial form `laplaceMathieuAsympTerm` and the
Pochhammer half-argument series of `main.tex` Section 4 (line 430) on $\Sigma_{\pi / 2}$. -/
theorem laplaceMathieuAsympTerm_eq_pochhammer (μ : ℝ) {lam : ℝ} (hlam : 0 < lam) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (k : ℕ) :
    laplaceMathieuAsympTerm μ lam a k =
      a ^ ((1 - 2 * μ : ℝ) : ℂ) / 2 *
        ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval (1 / 2 : ℝ)) *
          Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
          ((1 / 2 : ℂ) * (lam : ℂ) * a) ^ (2 * k + 1)) := by
  have ha0 : a ≠ 0 := (Complex.mem_openSector_iff.mp ha).1
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hpow : a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) =
      a ^ ((1 - 2 * μ : ℝ) : ℂ) / a ^ (2 * k + 1) := by
    rw [← Complex.cpow_natCast a (2 * k + 1), div_eq_mul_inv, ← Complex.cpow_neg,
      ← Complex.cpow_add _ _ ha0]
    congr 1; push_cast; ring
  have hfac := congrArg Complex.ofReal (two_pow_two_mul_factorial_mul_pochhammer_half k)
  push_cast at hfac
  rw [laplaceMathieuAsympTerm_def, laplaceMathieuAsympCoeff_def, hpow, ← hfac]
  have hkf : (k.factorial : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hpow_ne : a ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ ha0
  have h2pow : ((1 / 2 : ℂ) * (lam : ℂ) * a) ^ (2 * k + 1) =
      (2 : ℂ)⁻¹ * ((2 : ℂ) ^ (2 * k))⁻¹ * (lam : ℂ) ^ (2 * k + 1) * a ^ (2 * k + 1) := by
    rw [mul_pow, mul_pow, pow_succ (1 / 2 : ℂ), one_div, inv_pow]
    ring
  rw [h2pow]
  field_simp [hkf, hlam0, hpow_ne, pow_ne_zero (2 * k) (two_ne_zero : (2 : ℂ) ≠ 0)]

private lemma one_add_mul_div_sq_mem_slitPlane {z : ℂ} (hz : 0 < z.re) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : 1 + (s : ℂ) * ((t : ℂ) / z) ^ 2 ∈ Complex.slitPlane := by
  let w : ℂ := (t : ℂ) / z
  change 1 + (s : ℂ) * w ^ 2 ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  have hre_eq : (1 + (s : ℂ) * w ^ 2).re = 1 + s * (w.re ^ 2 - w.im ^ 2) := by
    simp [sq, Complex.mul_re]
  have him_eq : (1 + (s : ℂ) * w ^ 2).im = 2 * s * w.re * w.im := by
    simp [sq, Complex.mul_im, Complex.mul_re]
    ring
  rcases eq_or_ne t 0 with rfl | ht0
  · left; simp [w]
  · have hw_re : w.re ≠ 0 := by
      have h1 : w.re = t * z.re / Complex.normSq z := by
        simp [w, Complex.div_re]
      rw [h1]
      exact div_ne_zero (mul_ne_zero ht0 hz.ne')
        (Complex.normSq_pos.mpr fun h0 ↦ by simp [h0] at hz).ne'
    rcases eq_or_ne s 0 with rfl | hs0
    · left; simp
    · rcases eq_or_ne w.im 0 with hw_im | hw_im
      · left; rw [hre_eq, hw_im]; nlinarith [sq_nonneg w.re]
      · right; rw [him_eq]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hs0) hw_re) hw_im

lemma cpow_sq_add_sq_inv_eq {w : ℂ} (hw : 0 < w.re) (μ : ℝ) (t : ℝ) :
    (((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ))⁻¹ =
      w ^ (-(2 * μ : ℝ) : ℂ) * (1 + ((t : ℂ) / w) ^ 2) ^ (-(μ : ℂ)) := by
  have h1_mem : ∀ z : ℂ, 0 < z.re → 1 + ((t : ℂ) / z) ^ 2 ∈ Complex.slitPlane := fun z hz ↦ by
    simpa using one_add_mul_div_sq_mem_slitPlane hz zero_le_one t
  have hL : AnalyticOnNhd ℂ (fun z : ℂ ↦ (((t : ℂ) ^ 2 + z ^ 2) ^ (μ : ℂ))⁻¹)
      {z : ℂ | 0 < z.re} := by
    intro z hz
    have hsp := norm_sq_add_sq_mem_slitPlane hz t
    have hpow : AnalyticAt ℂ (fun u : ℂ ↦ ((t : ℂ) ^ 2 + u ^ 2) ^ (μ : ℂ)) z :=
      (analyticAt_const.add (analyticAt_id.pow 2)).cpow analyticAt_const hsp
    have hne : ((t : ℂ) ^ 2 + z ^ 2) ^ (μ : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hsp)]; exact Complex.exp_ne_zero _
    exact hpow.inv hne
  have hR : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ z ^ (-(2 * μ : ℝ) : ℂ) * (1 + ((t : ℂ) / z) ^ 2) ^ (-(μ : ℂ)))
      {z : ℂ | 0 < z.re} := by
    intro z hz
    have hz_sp : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz)
    have h1 : AnalyticAt ℂ (fun u : ℂ ↦ u ^ (-(2 * μ : ℝ) : ℂ)) z :=
      analyticAt_id.cpow analyticAt_const hz_sp
    have h2 : AnalyticAt ℂ (fun u : ℂ ↦ (1 + ((t : ℂ) / u) ^ 2) ^ (-(μ : ℂ))) z :=
      (analyticAt_const.add ((analyticAt_const.div analyticAt_id
        (Complex.slitPlane_ne_zero hz_sp)).pow 2)).cpow analyticAt_const (h1_mem z hz)
    exact h1.mul h2
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
      (((t : ℂ) ^ 2 + z ^ 2) ^ (μ : ℂ))⁻¹ =
        z ^ (-(2 * μ : ℝ) : ℂ) * (1 + ((t : ℂ) / z) ^ 2) ^ (-(μ : ℂ)) := by
    let seq : ℕ → ℂ := fun n ↦ ((1 + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)
    have htend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun n : ℕ ↦ 1 + ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
          have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by
              rw [one_div, Nat.cast_add, Nat.cast_one]
          simpa using tendsto_const_nhds.add hinv
        exact (Complex.continuous_ofReal.tendsto 1).comp h0
      · filter_upwards with n h1
        have hr : 1 + ((n + 1 : ℕ) : ℝ)⁻¹ = 1 := Complex.ofReal_inj.mp (by simpa [seq] using h1)
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith
    refine htend.frequently (Frequently.of_forall fun n ↦ ?_)
    let x : ℝ := 1 + ((n + 1 : ℕ) : ℝ)⁻¹
    have hx : 0 < x := by positivity
    have hpos : 0 < t ^ 2 + x ^ 2 := by positivity
    have h1x : 0 < 1 + (t / x) ^ 2 := by positivity
    have hrew : t ^ 2 + x ^ 2 = x ^ 2 * (1 + (t / x) ^ 2) := by field_simp [hx.ne']; ring
    have hr_eq : ((t ^ 2 + x ^ 2) ^ μ)⁻¹ = x ^ (-(2 * μ)) * (1 + (t / x) ^ 2) ^ (-μ) := by
      rw [← Real.rpow_neg hpos.le, hrew, Real.mul_rpow (sq_nonneg x) h1x.le,
        ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
      congr 2; ring
    have hc_eq := congrArg Complex.ofReal hr_eq
    rw [Complex.ofReal_inv, Complex.ofReal_cpow hpos.le, Complex.ofReal_mul,
      Complex.ofReal_cpow hx.le, Complex.ofReal_cpow h1x.le] at hc_eq
    change (((t : ℂ) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ))⁻¹ =
      (x : ℂ) ^ (-(2 * μ : ℝ) : ℂ) * (1 + ((t : ℂ) / (x : ℂ)) ^ 2) ^ (-(μ : ℂ))
    push_cast at hc_eq ⊢
    exact hc_eq
  exact hL.eqOn_of_preconnected_of_frequently_eq hR (convex_halfSpace_re_gt 0).isPreconnected
    (by simp : (1 : ℂ) ∈ _) hfreq hw

lemma closedSector_mem_openSector {δ : ℝ} (hδ0 : 0 < δ)
    {a : ℂ} (ha : a ∈ Complex.closedSector (Real.pi / 2 - δ)) (ha0 : a ≠ 0) :
    a ∈ Complex.openSector (Real.pi / 2) := by
  rw [Complex.mem_closedSector_iff] at ha
  rcases ha with rfl | harg
  · exact absurd rfl ha0
  · exact Complex.mem_openSector_iff.mpr ⟨ha0, by linarith⟩

lemma sin_le_norm_one_add_mul_div_sq {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2)
    {a : ℂ} (ha : a ∈ Complex.closedSector (Real.pi / 2 - δ)) (ha0 : a ≠ 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    Real.sin δ ≤ ‖1 + (s : ℂ) * ((t : ℂ) / a) ^ 2‖ ∧
      1 + (s : ℂ) * ((t : ℂ) / a) ^ 2 ∈ Complex.slitPlane := by
  have ha_open : a ∈ Complex.openSector (Real.pi / 2) := closedSector_mem_openSector hδ0 ha ha0
  have hre : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha_open
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  have hsp : 1 + (s : ℂ) * ((t : ℂ) / a) ^ 2 ∈ Complex.slitPlane :=
    one_add_mul_div_sq_mem_slitPlane hre hs.1 t
  refine ⟨?_, hsp⟩
  -- Norm bound: |1 + r e^{-2iθ}| ≥ sin δ
  set r : ℝ := s * (t ^ 2 / ‖a‖ ^ 2)
  have hr : 0 ≤ r := mul_nonneg hs.1 (div_nonneg (sq_nonneg t) (sq_nonneg _))
  let θ : ℝ := Complex.arg a
  have hθ_le : |θ| ≤ Real.pi / 2 - δ := by
    rcases Complex.mem_closedSector_iff.mp ha with rfl | harg
    · exact absurd rfl ha0
    · exact harg
  have hcos_sin_sq : Real.sin δ ^ 2 ≤ ‖1 + (s : ℂ) * ((t : ℂ) / a) ^ 2‖ ^ 2 := by
    have ha_polar : a = (‖a‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I a).symm
    have hrew : (1 : ℂ) + (s : ℂ) * ((t : ℂ) / a) ^ 2 =
        ((1 + r * Real.cos (2 * θ) : ℝ) : ℂ) + ((-r * Real.sin (2 * θ) : ℝ) : ℂ) * Complex.I := by
      have hdiv_sq : ((t : ℂ) / a) ^ 2 =
          ((t ^ 2 / ‖a‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((-(2 * θ) : ℝ) : ℂ) * Complex.I) := by
        conv_lhs => rw [ha_polar]
        rw [div_eq_mul_inv, mul_inv, ← Complex.exp_neg, mul_pow, mul_pow, inv_pow,
          ← Complex.exp_nat_mul,
          show (2 : ℕ) * -((θ : ℂ) * Complex.I) = ((-(2 * θ) : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
        push_cast; ring
      rw [hdiv_sq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      dsimp only [r]
      push_cast; ring
    rw [hrew, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      mul_one, add_zero, zero_add]
    have hid : (1 + r * Real.cos (2 * θ)) * (1 + r * Real.cos (2 * θ)) +
        (-r * Real.sin (2 * θ)) * (-r * Real.sin (2 * θ)) =
        (r + Real.cos (2 * θ)) ^ 2 + Real.sin (2 * θ) ^ 2 := by
      linear_combination (r ^ 2 - 1) * Real.sin_sq_add_cos_sq (2 * θ)
    rw [hid]
    rcases le_or_gt (Real.pi / 4) |θ| with hbig | hsmall
    · have h2θ_lo : Real.pi / 2 ≤ 2 * |θ| := by linarith
      have h2θ_hi : 2 * |θ| ≤ Real.pi - 2 * δ := by linarith
      have habs_sin : |Real.sin (2 * θ)| = Real.sin (2 * |θ|) := by
        have hnn : 0 ≤ Real.sin (2 * |θ|) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rcases le_total 0 θ with hθ0 | hθ0
        · rw [abs_of_nonneg hθ0] at hnn ⊢
          exact abs_of_nonneg hnn
        · rw [abs_of_nonpos hθ0] at hnn ⊢
          rw [show 2 * θ = -(2 * (-θ)) by ring, Real.sin_neg, abs_neg, abs_of_nonneg hnn]
      have hsin_le : Real.sin (Real.pi - 2 * δ) ≤ |Real.sin (2 * θ)| := by
        rw [habs_sin, ← Real.sin_pi_sub (Real.pi - 2 * δ), ← Real.sin_pi_sub (2 * |θ|)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      rw [Real.sin_pi_sub] at hsin_le
      have hsin_2δ : Real.sin δ ≤ Real.sin (2 * δ) := by
        rw [Real.sin_two_mul]
        have hcos_half : 1 / 2 ≤ Real.cos δ := by
          have hpi3 : δ < Real.pi / 3 := by linarith [Real.pi_pos]
          rw [← Real.cos_pi_div_three]
          exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0.le (by linarith [Real.pi_pos]) hpi3.le
        nlinarith
      have hsin_δ : Real.sin δ ≤ |Real.sin (2 * θ)| := hsin_2δ.trans hsin_le
      calc Real.sin δ ^ 2 ≤ |Real.sin (2 * θ)| ^ 2 :=
            pow_le_pow_left₀ hsin_pos.le hsin_δ 2
        _ = Real.sin (2 * θ) ^ 2 := sq_abs _
        _ ≤ (r + Real.cos (2 * θ)) ^ 2 + Real.sin (2 * θ) ^ 2 := by
            linarith [sq_nonneg (r + Real.cos (2 * θ))]
    · have hcos_nn : 0 ≤ Real.cos (2 * θ) := by
        rw [← Real.cos_abs (2 * θ), abs_mul, abs_of_pos two_pos]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg θ], by linarith⟩
      calc Real.sin δ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hsin_pos.le (Real.sin_le_one δ) 2
        _ = 1 := one_pow 2
        _ ≤ 1 + 2 * r * Real.cos (2 * θ) + r ^ 2 := by
            linarith [mul_nonneg (by positivity : 0 ≤ 2 * r) hcos_nn, sq_nonneg r]
        _ = (r + Real.cos (2 * θ)) ^ 2 + Real.sin (2 * θ) ^ 2 := by
            have hsc := Real.sin_sq_add_cos_sq (2 * θ); nlinarith
  nlinarith [norm_nonneg (1 + (s : ℂ) * ((t : ℂ) / a) ^ 2)]

lemma cpow_one_add_taylor (μ : ℝ) (N : ℕ) {w : ℂ}
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, 1 + (s : ℂ) * w ∈ Complex.slitPlane) :
    (1 + w) ^ (-(μ : ℂ)) -
      ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
        (k.factorial : ℂ) * w ^ k =
      if N = 0 then (1 + w) ^ (-(μ : ℂ))
      else ((-1 : ℂ) ^ N * Complex.ofReal ((ascPochhammer ℝ N).eval μ) /
          ((N - 1).factorial : ℂ)) *
        w ^ N * ∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) ^ (N - 1) *
          (1 + (s : ℂ) * w) ^ (-((μ + (N : ℝ) : ℝ) : ℂ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases eq_or_ne N 0 with rfl | hN
    · simp only [zero_add, Finset.sum_range_one, pow_zero, ascPochhammer_zero, ascPochhammer_one,
        Polynomial.eval_one, Polynomial.eval_X, Complex.ofReal_one, Nat.factorial_zero,
        Nat.cast_one, div_one, mul_one, one_mul, Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self,
        pow_one]
      have hd : ∀ s ∈ Icc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ (1 + (x : ℂ) * w) ^ (-(μ : ℂ)))
            ((-(μ : ℂ)) * w * (1 + (s : ℂ) * w) ^ (-((μ + 1 : ℝ) : ℂ))) s := by
        intro s hs
        have hlin : HasDerivAt (fun x : ℝ ↦ 1 + (x : ℂ) * w) w s := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w).const_add 1
        have hcp := ((hasDerivAt_id (1 + (s : ℂ) * w)).cpow_const (c := -(μ : ℂ)) (hw s hs)).comp
          s hlin
        refine hcp.congr_deriv ?_
        rw [id_eq, show -(μ : ℂ) - 1 = -((μ + 1 : ℝ) : ℂ) by push_cast; ring]; ring
      have hint : IntervalIntegrable
          (fun s : ℝ ↦ (-(μ : ℂ)) * w * (1 + (s : ℂ) * w) ^ (-((μ + 1 : ℝ) : ℂ))) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le zero_le_one]
        refine continuousOn_const.mul fun s hs ↦ ?_
        exact (((by fun_prop : Continuous fun x : ℝ ↦ 1 + (x : ℂ) * w).continuousAt).cpow
          continuousAt_const (Complex.mem_slitPlane_iff.mp (hw s hs))).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hd s (by rwa [uIcc_of_le zero_le_one] at hs)) hint
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero,
        Complex.one_cpow] at hftc
      rw [intervalIntegral.integral_const_mul] at hftc
      rw [← hftc]
      ring
    · rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
      simp only [hN, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
      let u : ℝ → ℂ := fun s ↦ (1 + (s : ℂ) * w) ^ (-((μ + (N : ℝ) : ℝ) : ℂ))
      let v : ℝ → ℂ := fun s ↦ -(((1 - s : ℝ) : ℂ) ^ N) / (N : ℂ)
      let u' : ℝ → ℂ := fun s ↦
        -((μ : ℂ) + (N : ℂ)) * w * (1 + (s : ℂ) * w) ^ (-((μ + ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ))
      let v' : ℝ → ℂ := fun s ↦ ((1 - s : ℝ) : ℂ) ^ (N - 1)
      have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hu_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' s) s := by
        intro s hs
        have hlin : HasDerivAt (fun x : ℝ ↦ 1 + (x : ℂ) * w) w s := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w).const_add 1
        have hcp := ((hasDerivAt_id (1 + (s : ℂ) * w)).cpow_const
          (c := -((μ + (N : ℝ) : ℝ) : ℂ)) (hw s hs)).comp s hlin
        refine hcp.congr_deriv ?_
        rw [id_eq, show -((μ + (N : ℝ) : ℝ) : ℂ) - 1 =
          -((μ + ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring]
        dsimp only [u']; push_cast; ring
      have hv_d : ∀ s : ℝ, HasDerivAt v (v' s) s := fun s ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ)) (-1) s := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_sub 1).congr_deriv (by simp)
        have hpow := (hlin.pow N).neg.div_const (N : ℂ)
        refine hpow.congr_deriv ?_
        dsimp only [v']
        field_simp [hN_c]
      have hu_cont : ContinuousOn u (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        intro s hs
        exact (((by fun_prop : Continuous fun x : ℝ ↦ 1 + (x : ℂ) * w).continuousAt).cpow
          continuousAt_const (Complex.mem_slitPlane_iff.mp (hw s hs))).continuousWithinAt
      have hv_cont : ContinuousOn v (uIcc 0 1) := by
        dsimp [v]
        exact (by fun_prop :
          Continuous fun s : ℝ ↦ -(((1 - s : ℝ) : ℂ) ^ N) / (N : ℂ)).continuousOn
      have hu'_int : IntervalIntegrable u' volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le zero_le_one]
        refine continuousOn_const.mul fun s hs ↦ ?_
        exact (((by fun_prop : Continuous fun x : ℝ ↦ 1 + (x : ℂ) * w).continuousAt).cpow
          continuousAt_const (Complex.mem_slitPlane_iff.mp (hw s hs))).continuousWithinAt
      have hv'_int : IntervalIntegrable v' volume 0 1 :=
        (by fun_prop : Continuous v').continuousOn.intervalIntegrable
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu_cont hv_cont
        (fun s hs ↦ hu_d s (mem_Icc_of_Ioo (by
          rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hs; exact hs)))
        (fun s _ ↦ hv_d s) hu'_int hv'_int
      have hcongr_lhs : ∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) ^ (N - 1) *
            (1 + (s : ℂ) * w) ^ (-((μ + (N : ℝ) : ℝ) : ℂ)) =
          ∫ s in (0 : ℝ)..1, u s * v' s :=
        intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
      have hu0 : u 0 = 1 := by simp [u]
      have hv0 : v 0 = -1 / (N : ℂ) := by simp [v]
      have hv1 : v 1 = 0 := by simp [v, hN]
      have hcongr_rhs : ∫ s in (0 : ℝ)..1, u' s * v s =
          (((μ : ℂ) + (N : ℂ)) * w / (N : ℂ)) *
            ∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) ^ N *
              (1 + (s : ℂ) * w) ^ (-((μ + ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp only [u', v]; field_simp [hN_c]
      rw [hcongr_lhs, hibp, hv1, mul_zero, hu0, hv0, hcongr_rhs]
      have hfac_eq : (N.factorial : ℂ) = (N : ℂ) * ((N - 1).factorial : ℂ) := by
        cases N with
        | zero => exact absurd rfl hN
        | succ m => rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; ring
      have hfac_ne1 : ((N - 1).factorial : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      rw [ascPochhammer_succ_eval, pow_succ (-1 : ℂ), pow_succ w, hfac_eq]
      push_cast
      field_simp [hN_c, hfac_ne1]
      ring

/-- Uniform sectorial all-orders error estimate for $J_\mu(a; \lambda)$ (`main.tex` Section 4,
lines 429–431): for every $\mu \in \mathbb{R}$, $\lambda > 0$, $0 < \delta < \pi / 2$, and
$N \in \mathbb{N}$, there exists $C \ge 0$ such that for every
$a \in \overline{\Sigma}_{\pi / 2 - \delta}$ with $1 \le \|a\|$,
$\|J_\mu(a; \lambda) - \sum_{k < N} \text{laplaceMathieuAsympTerm}\,\mu\,\lambda\,a\,k\|
\le C \|a\|^{-2\mu - 2N}$. -/
theorem exists_norm_laplaceMathieuIntegral_sub_sum_le (μ : ℝ) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℂ},
      a ∈ Complex.closedSector (Real.pi / 2 - δ) → 1 ≤ ‖a‖ →
      ‖laplaceMathieuIntegral μ a lam -
          ∑ k ∈ Finset.range N, laplaceMathieuAsympTerm μ lam a k‖ ≤
        C * ‖a‖ ^ (-2 * μ - 2 * (N : ℝ)) := by
  let M : ℕ := ⌈max 0 (-(μ + (N : ℝ)))⌉₊
  have hM : max 0 (-(μ + (N : ℝ))) ≤ (M : ℝ) := Nat.le_ceil _
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  let S₀ : ℝ := max 1 ((Real.sin δ) ^ (-(μ + (N : ℝ))))
  have hS₀_ge1 : 1 ≤ S₀ := le_max_left 1 _
  have hS₀_pos : 0 < S₀ := zero_lt_one.trans_le hS₀_ge1
  let K₀ : ℝ :=
    if N = 0 then S₀
    else |(ascPochhammer ℝ N).eval μ| / ((N - 1).factorial : ℝ) * S₀
  let I₀ : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * t ^ (2 * N) * (t ^ 2 + 1) ^ M
  have hI₀_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-lam * t) * t ^ (2 * N) * (t ^ 2 + 1) ^ M) (Ioi 0) := by
    refine (integrableOn_exp_neg_mul_one_add_sq_pow hlam (N + M)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (by positivity)]
    have ht_le : t ^ (2 * N) ≤ (t ^ 2 + 1) ^ N := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg t) (by linarith) N
    calc Real.exp (-lam * t) * t ^ (2 * N) * (t ^ 2 + 1) ^ M
        ≤ Real.exp (-lam * t) * (t ^ 2 + 1) ^ N * (t ^ 2 + 1) ^ M := by gcongr
      _ = Real.exp (-lam * t) * (t ^ 2 + 1) ^ (N + M) := by rw [pow_add]; ring
  have hI₀_nn : 0 ≤ I₀ :=
    setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ by positivity
  have hK₀_nn : 0 ≤ K₀ := by
    dsimp [K₀]; split_ifs <;> positivity
  refine ⟨K₀ * I₀, mul_nonneg hK₀_nn hI₀_nn, fun {a} ha_sec ha1 ↦ ?_⟩
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have ha_open : a ∈ Complex.openSector (Real.pi / 2) :=
    closedSector_mem_openSector hδ0 ha_sec ha0
  have ha_re : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha_open
  have hterm_int (k : ℕ) : IntegrableOn (fun t : ℝ ↦
      a ^ (-(2 * μ : ℝ) : ℂ) * (Complex.exp (-(lam : ℂ) * (t : ℂ)) *
        ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) / (k.factorial : ℂ) *
          (((t : ℂ) / a) ^ 2) ^ k))) (Ioi 0) := by
    have hg : IntegrableOn (fun x : ℝ ↦
        (a ^ (-(2 * μ : ℝ) : ℂ) *
          ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
            (k.factorial : ℂ) / a ^ (2 * k))) *
          (((x ^ (2 * (k : ℝ)) * Real.exp (-lam * x ^ (1 : ℝ)) : ℝ) : ℂ))) (Ioi 0) :=
      ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2 * (k : ℝ)) (b := lam)
        (by linarith [k.cast_nonneg (α := ℝ)] : -1 < 2 * (k : ℝ)) one_pos hlam).ofReal
        (𝕜 := ℂ)).const_mul _
    refine hg.congr_fun (fun t (_ : 0 < t) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_one, show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    push_cast
    rw [← pow_mul, div_pow]
    ring
  have hterm_val (k : ℕ) : ∫ t in Ioi (0 : ℝ),
      a ^ (-(2 * μ : ℝ) : ℂ) * (Complex.exp (-(lam : ℂ) * (t : ℂ)) *
        ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) / (k.factorial : ℂ) *
          (((t : ℂ) / a) ^ 2) ^ k)) = laplaceMathieuAsympTerm μ lam a k := by
    have hcongr : ∀ t ∈ Ioi (0 : ℝ),
        a ^ (-(2 * μ : ℝ) : ℂ) * (Complex.exp (-(lam : ℂ) * (t : ℂ)) *
          ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) / (k.factorial : ℂ) *
            (((t : ℂ) / a) ^ 2) ^ k)) =
          (a ^ (-(2 * μ : ℝ) : ℂ) / a ^ (2 * k) *
            ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) / (k.factorial : ℂ))) *
            (((t ^ (2 * k : ℝ) * Real.exp (-lam * t) : ℝ) : ℂ)) := fun t (_ : 0 < t) ↦ by
      rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      push_cast
      rw [← pow_mul, div_pow]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, integral_complex_ofReal]
    have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (by positivity : 0 < (((2 * k : ℕ) : ℝ) + 1)) hlam
    have hgam_eq : ∫ t in Ioi (0 : ℝ), t ^ (2 * (k : ℝ)) * Real.exp (-lam * t) =
        ((2 * k).factorial : ℝ) / lam ^ (2 * k + 1) := by
      have hcongr_gam : ∫ t in Ioi (0 : ℝ), t ^ (2 * (k : ℝ)) * Real.exp (-lam * t) =
          ∫ t in Ioi (0 : ℝ), t ^ ((((2 * k : ℕ) : ℝ) + 1) - 1) * Real.exp (-(lam * t)) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          rw [add_sub_cancel_right, show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
            neg_mul]
      rw [hcongr_gam, hgam, Real.Gamma_nat_eq_factorial,
        show (((2 * k : ℕ) : ℝ) + 1) = ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, one_div, inv_pow]
      ring
    rw [show (fun t : ℝ ↦ t ^ (2 * (k : ℝ)) * Real.exp (-lam * t)) =
        fun t : ℝ ↦ t ^ (2 * k : ℝ) * Real.exp (-lam * t) from rfl, hgam_eq]
    have hpow_a : a ^ (-(2 * μ : ℝ) : ℂ) / a ^ (2 * k) =
        a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.cpow_natCast a (2 * k), div_eq_mul_inv, ← Complex.cpow_neg,
        ← Complex.cpow_add _ _ ha0]
      congr 1; push_cast; ring
    rw [laplaceMathieuAsympTerm_def, laplaceMathieuAsympCoeff_def, ← hpow_a]
    push_cast; ring
  have hsum_int : IntegrableOn (fun t : ℝ ↦ ∑ k ∈ Finset.range N,
      a ^ (-(2 * μ : ℝ) : ℂ) * (Complex.exp (-(lam : ℂ) * (t : ℂ)) *
        ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) / (k.factorial : ℂ) *
          (((t : ℂ) / a) ^ 2) ^ k))) (Ioi 0) :=
    integrable_finsetSum _ fun k _ ↦ hterm_int k
  have hJ_int := integrableOn_laplaceMathieuIntegral μ hlam ha_open
  have hdiff_eq : laplaceMathieuIntegral μ a lam -
      ∑ k ∈ Finset.range N, laplaceMathieuAsympTerm μ lam a k =
      ∫ t in Ioi (0 : ℝ),
        a ^ (-(2 * μ : ℝ) : ℂ) * Complex.exp (-(lam : ℂ) * (t : ℂ)) *
          ((1 + ((t : ℂ) / a) ^ 2) ^ (-(μ : ℂ)) -
            ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
              (k.factorial : ℂ) * (((t : ℂ) / a) ^ 2) ^ k) := by
    rw [laplaceMathieuIntegral_def]
    have hsum_val : ∑ k ∈ Finset.range N, laplaceMathieuAsympTerm μ lam a k =
        ∫ t in Ioi (0 : ℝ), ∑ k ∈ Finset.range N,
          a ^ (-(2 * μ : ℝ) : ℂ) * (Complex.exp (-(lam : ℂ) * (t : ℂ)) *
            ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) / (k.factorial : ℂ) *
              (((t : ℂ) / a) ^ 2) ^ k)) := by
      rw [integral_finsetSum _ fun k _ ↦ hterm_int k]
      exact Finset.sum_congr rfl fun k _ ↦ (hterm_val k).symm
    rw [hsum_val, ← integral_sub hJ_int hsum_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [div_eq_mul_inv (Complex.exp (-(lam : ℂ) * (t : ℂ))), cpow_sq_add_sq_inv_eq ha_re μ t,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hrem_bd : ∀ t ∈ Ioi (0 : ℝ),
      ‖a ^ (-(2 * μ : ℝ) : ℂ) * Complex.exp (-(lam : ℂ) * (t : ℂ)) *
        ((1 + ((t : ℂ) / a) ^ 2) ^ (-(μ : ℂ)) -
          ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
            (k.factorial : ℂ) * (((t : ℂ) / a) ^ 2) ^ k)‖ ≤
      (K₀ * ‖a‖ ^ (-2 * μ - 2 * (N : ℝ))) *
        (Real.exp (-lam * t) * t ^ (2 * N) * (t ^ 2 + 1) ^ M) := by
    intro t (ht : 0 < t)
    have hhw : ∀ s ∈ Icc (0 : ℝ) 1, 1 + (s : ℂ) * ((t : ℂ) / a) ^ 2 ∈ Complex.slitPlane :=
      fun s hs ↦ (sin_le_norm_one_add_mul_div_sq hδ0 hδ ha_sec ha0 hs t).2
    have htay := cpow_one_add_taylor μ N hhw
    have ha_norm : ‖a ^ (-(2 * μ : ℝ) : ℂ)‖ = ‖a‖ ^ (-2 * μ) := by
      rw [← Complex.ofReal_neg, Complex.norm_cpow_real]; ring_nf
    have hexp_norm : ‖Complex.exp (-(lam : ℂ) * (t : ℂ))‖ = Real.exp (-lam * t) := by
      rw [Complex.norm_exp]; simp
    have hcpow_bd : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖(1 + (s : ℂ) * ((t : ℂ) / a) ^ 2) ^ (-((μ + (N : ℝ) : ℝ) : ℂ))‖ ≤
          S₀ * (t ^ 2 + 1) ^ M := by
      intro s hs
      have hlow := (sin_le_norm_one_add_mul_div_sq hδ0 hδ ha_sec ha0 hs t).1
      have hupp : ‖1 + (s : ℂ) * ((t : ℂ) / a) ^ 2‖ ≤ t ^ 2 + 1 := by
        have hdiv : ‖(t : ℂ) / a‖ ≤ t := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
          simpa using div_le_div_of_nonneg_left ht.le zero_lt_one ha1
        calc ‖1 + (s : ℂ) * ((t : ℂ) / a) ^ 2‖
            ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ)‖ * ‖(t : ℂ) / a‖ ^ 2 :=
              (norm_add_le _ _).trans (by rw [norm_mul, norm_pow])
          _ ≤ 1 + 1 * t ^ 2 := by
              rw [norm_one, Complex.norm_real, Real.norm_of_nonneg hs.1]
              exact add_le_add le_rfl (mul_le_mul hs.2
                (pow_le_pow_left₀ (norm_nonneg _) hdiv 2) (by positivity) zero_le_one)
          _ = t ^ 2 + 1 := by ring
      rw [← Complex.ofReal_neg, Complex.norm_cpow_real]
      rcases le_or_gt 0 (μ + (N : ℝ)) with hge | hlt
      · have hle : ‖1 + (s : ℂ) * ((t : ℂ) / a) ^ 2‖ ^ (-(μ + (N : ℝ))) ≤
            (Real.sin δ) ^ (-(μ + (N : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos hsin_pos hlow (by linarith)
        have hle_S₀ : (Real.sin δ) ^ (-(μ + (N : ℝ))) ≤ S₀ := le_max_right 1 _
        exact (hle.trans hle_S₀).trans (le_mul_of_one_le_right hS₀_pos.le
          (one_le_pow₀ (by linarith [sq_nonneg t])))
      · have hle1 : ‖1 + (s : ℂ) * ((t : ℂ) / a) ^ 2‖ ^ (-(μ + (N : ℝ))) ≤
            (t ^ 2 + 1) ^ (-(μ + (N : ℝ))) :=
          Real.rpow_le_rpow (norm_nonneg _) hupp (by linarith)
        have hle2 : (t ^ 2 + 1) ^ (-(μ + (N : ℝ))) ≤ (t ^ 2 + 1) ^ M := by
          rw [← Real.rpow_natCast (t ^ 2 + 1) M]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg t])
            (hM.trans' (le_max_right 0 _))
        exact (hle1.trans hle2).trans (le_mul_of_one_le_left (by positivity) hS₀_ge1)
    rw [norm_mul, norm_mul, ha_norm, hexp_norm, htay]
    by_cases hN0 : N = 0
    · subst hN0
      simp only [↓reduceIte]
      have h1 := hcpow_bd 1 ⟨zero_le_one, le_rfl⟩
      rw [Complex.ofReal_one, one_mul, Nat.cast_zero, add_zero] at h1
      dsimp only [K₀]
      simp only [↓reduceIte, Nat.cast_zero, mul_zero, sub_zero, pow_zero, mul_one]
      calc ‖a‖ ^ (-2 * μ) * Real.exp (-lam * t) * ‖(1 + ((t : ℂ) / a) ^ 2) ^ (-(μ : ℂ))‖
          ≤ ‖a‖ ^ (-2 * μ) * Real.exp (-lam * t) * (S₀ * (t ^ 2 + 1) ^ M) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (S₀ * ‖a‖ ^ (-2 * μ)) * (Real.exp (-lam * t) * (t ^ 2 + 1) ^ M) := by ring
    · simp only [hN0, ↓reduceIte]
      have hint_bd : ‖∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) ^ (N - 1) *
            (1 + (s : ℂ) * ((t : ℂ) / a) ^ 2) ^ (-((μ + (N : ℝ) : ℝ) : ℂ))‖ ≤
          S₀ * (t ^ 2 + 1) ^ M := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
          (f := fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) ^ (N - 1) *
            (1 + (s : ℂ) * ((t : ℂ) / a) ^ 2) ^ (-((μ + (N : ℝ) : ℝ) : ℂ)))
          (C := S₀ * (t ^ 2 + 1) ^ M)
          fun s hs ↦ by
            rw [uIoc_of_le zero_le_one] at hs
            have h1s : ‖((1 - s : ℝ) : ℂ) ^ (N - 1)‖ ≤ 1 := by
              rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.2])]
              exact pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
            rw [norm_mul]
            calc ‖((1 - s : ℝ) : ℂ) ^ (N - 1)‖ *
                  ‖(1 + (s : ℂ) * ((t : ℂ) / a) ^ 2) ^ (-((μ + (N : ℝ) : ℝ) : ℂ))‖
                ≤ 1 * (S₀ * (t ^ 2 + 1) ^ M) :=
                  mul_le_mul h1s (hcpow_bd s ⟨hs.1.le, hs.2⟩) (norm_nonneg _) zero_le_one
              _ = S₀ * (t ^ 2 + 1) ^ M := one_mul _
        simpa using hle
      have hpref_norm : ‖(-1 : ℂ) ^ N * Complex.ofReal ((ascPochhammer ℝ N).eval μ) /
            ((N - 1).factorial : ℂ)‖ =
          |(ascPochhammer ℝ N).eval μ| / ((N - 1).factorial : ℝ) := by
        rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_natCast]
      have hw_norm : ‖(((t : ℂ) / a) ^ 2) ^ N‖ = t ^ (2 * N) * ‖a‖ ^ (-2 * (N : ℝ)) := by
        rw [← pow_mul, mul_comm 2 N, norm_pow, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ht.le, div_eq_mul_inv, mul_pow, inv_pow, ← Real.rpow_natCast ‖a‖,
          ← Real.rpow_neg (norm_nonneg a)]
        congr 2; push_cast; ring
      have hpow_comb : ‖a‖ ^ (-2 * μ) * ‖a‖ ^ (-2 * (N : ℝ)) = ‖a‖ ^ (-2 * μ - 2 * (N : ℝ)) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; ring
      rw [norm_mul, norm_mul, hpref_norm, hw_norm]
      dsimp only [K₀]; simp only [hN0, ↓reduceIte]
      calc ‖a‖ ^ (-2 * μ) * Real.exp (-lam * t) *
            (|(ascPochhammer ℝ N).eval μ| / ((N - 1).factorial : ℝ) *
              (t ^ (2 * N) * ‖a‖ ^ (-2 * (N : ℝ))) *
              ‖∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) ^ (N - 1) *
                (1 + (s : ℂ) * ((t : ℂ) / a) ^ 2) ^ (-((μ + (N : ℝ) : ℝ) : ℂ))‖)
          ≤ ‖a‖ ^ (-2 * μ) * Real.exp (-lam * t) *
              (|(ascPochhammer ℝ N).eval μ| / ((N - 1).factorial : ℝ) *
                (t ^ (2 * N) * ‖a‖ ^ (-2 * (N : ℝ))) *
                (S₀ * (t ^ 2 + 1) ^ M)) := by
            gcongr
        _ = (|(ascPochhammer ℝ N).eval μ| / ((N - 1).factorial : ℝ) * S₀ *
              (‖a‖ ^ (-2 * μ) * ‖a‖ ^ (-2 * (N : ℝ)))) *
              (Real.exp (-lam * t) * t ^ (2 * N) * (t ^ 2 + 1) ^ M) := by ring
        _ = (|(ascPochhammer ℝ N).eval μ| / ((N - 1).factorial : ℝ) * S₀ *
              ‖a‖ ^ (-2 * μ - 2 * (N : ℝ))) *
              (Real.exp (-lam * t) * t ^ (2 * N) * (t ^ 2 + 1) ^ M) := by rw [hpow_comb]
  rw [hdiff_eq]
  have hint_rem : IntegrableOn (fun t : ℝ ↦
      a ^ (-(2 * μ : ℝ) : ℂ) * Complex.exp (-(lam : ℂ) * (t : ℂ)) *
        ((1 + ((t : ℂ) / a) ^ 2) ^ (-(μ : ℂ)) -
          ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
            (k.factorial : ℂ) * (((t : ℂ) / a) ^ 2) ^ k)) (Ioi 0) := by
    have heq : (fun t : ℝ ↦ a ^ (-(2 * μ : ℝ) : ℂ) * Complex.exp (-(lam : ℂ) * (t : ℂ)) *
          ((1 + ((t : ℂ) / a) ^ 2) ^ (-(μ : ℂ)) -
            ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
              (k.factorial : ℂ) * (((t : ℂ) / a) ^ 2) ^ k)) =
        fun t : ℝ ↦ Complex.exp (-(lam : ℂ) * (t : ℂ)) / ((t : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ) -
          ∑ k ∈ Finset.range N, a ^ (-(2 * μ : ℝ) : ℂ) * (Complex.exp (-(lam : ℂ) * (t : ℂ)) *
            ((-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) / (k.factorial : ℂ) *
              (((t : ℂ) / a) ^ 2) ^ k)) := by
      ext t; rw [div_eq_mul_inv (Complex.exp (-(lam : ℂ) * (t : ℂ))),
        cpow_sq_add_sq_inv_eq ha_re μ t, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    rw [heq]; exact hJ_int.sub hsum_int
  calc ‖∫ t in Ioi (0 : ℝ), a ^ (-(2 * μ : ℝ) : ℂ) * Complex.exp (-(lam : ℂ) * (t : ℂ)) *
          ((1 + ((t : ℂ) / a) ^ 2) ^ (-(μ : ℂ)) -
            ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
              (k.factorial : ℂ) * (((t : ℂ) / a) ^ 2) ^ k)‖
      ≤ ∫ t in Ioi (0 : ℝ), ‖a ^ (-(2 * μ : ℝ) : ℂ) * Complex.exp (-(lam : ℂ) * (t : ℂ)) *
          ((1 + ((t : ℂ) / a) ^ 2) ^ (-(μ : ℂ)) -
            ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * Complex.ofReal ((ascPochhammer ℝ k).eval μ) /
              (k.factorial : ℂ) * (((t : ℂ) / a) ^ 2) ^ k)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), (K₀ * ‖a‖ ^ (-2 * μ - 2 * (N : ℝ))) *
          (Real.exp (-lam * t) * t ^ (2 * N) * (t ^ 2 + 1) ^ M) :=
        setIntegral_mono_on hint_rem.norm (hI₀_int.const_mul _) measurableSet_Ioi hrem_bd
    _ = (K₀ * I₀) * ‖a‖ ^ (-2 * μ - 2 * (N : ℝ)) := by rw [integral_const_mul]; dsimp [I₀]; ring

/-- All-orders sectorial Poincaré asymptotic expansion of $J_\mu(a; \lambda)$ on
$\overline{\Sigma}_{\pi / 2 - \delta}$ as $\|a\| \to \infty$ for every $\mu \in \mathbb{R}$,
$\lambda > 0$, and $0 < \delta < \pi / 2$. -/
theorem hasAllOrdersPoincareExpansion_laplaceMathieuIntegral (μ : ℝ) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) :
    HasAllOrdersPoincareExpansion
      (Filter.comap norm atTop ⊓ 𝓟 (Complex.closedSector (Real.pi / 2 - δ)))
      (fun k a ↦ a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
      (fun a ↦ laplaceMathieuIntegral μ a lam)
      (laplaceMathieuAsympCoeff μ lam) := by
  intro N
  obtain ⟨C, _, hbd⟩ := exists_norm_laplaceMathieuIntegral_sub_sum_le μ hlam hδ0 hδ N
  rw [Asymptotics.hasPoincareExpansion_iff, Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  have h1 : ∀ᶠ a : ℂ in Filter.comap norm atTop ⊓ 𝓟 (Complex.closedSector (Real.pi / 2 - δ)),
      1 ≤ ‖a‖ :=
    mem_inf_of_left (mem_comap.mpr ⟨Ici 1, mem_atTop 1, fun _ h ↦ h⟩)
  have h2 : ∀ᶠ a : ℂ in Filter.comap norm atTop ⊓ 𝓟 (Complex.closedSector (Real.pi / 2 - δ)),
      a ∈ Complex.closedSector (Real.pi / 2 - δ) :=
    mem_inf_of_right (mem_principal_self _)
  filter_upwards [h1, h2] with a ha1 ha_sec
  have hrew :
      (fun k : ℕ ↦ a ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ) • laplaceMathieuAsympCoeff μ lam k) =
        fun k : ℕ ↦ laplaceMathieuAsympTerm μ lam a k := by
    ext k; rw [smul_eq_mul, mul_comm, laplaceMathieuAsympTerm_def]
  rw [hrew, ← Complex.ofReal_neg, Complex.norm_cpow_real,
    show -(2 * μ + 2 * (N : ℝ)) = -2 * μ - 2 * (N : ℝ) by ring]
  exact hbd ha_sec ha1

/-- All-orders Poincaré asymptotic expansion of $r \mapsto J_\mu(r w; \lambda)$ along any ray
$w \in \Sigma_{\pi / 2}$ as $r \to +\infty$ for every $\mu \in \mathbb{R}$ and $\lambda > 0$. -/
theorem hasAllOrdersPoincareExpansion_laplaceMathieuIntegral_ray (μ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) {w : ℂ} (hw : w ∈ Complex.openSector (Real.pi / 2)) :
    HasAllOrdersPoincareExpansion atTop
      (fun k (r : ℝ) ↦ ((r : ℂ) * w) ^ (-(2 * μ + 2 * (k : ℝ) : ℝ) : ℂ))
      (fun r : ℝ ↦ laplaceMathieuIntegral μ ((r : ℂ) * w) lam)
      (laplaceMathieuAsympCoeff μ lam) := by
  have hw' := Complex.mem_openSector_iff.mp hw
  set δ : ℝ := (Real.pi / 2 - |w.arg|) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith [hw'.2]
  have hδ : δ < Real.pi / 2 := by dsimp [δ]; linarith [abs_nonneg w.arg]
  have hw_closed : w ∈ Complex.closedSector (Real.pi / 2 - δ) :=
    Complex.mem_closedSector_iff.mpr (Or.inr (by dsimp [δ]; linarith))
  have htend : Tendsto (fun r : ℝ ↦ (r : ℂ) * w) atTop
      (Filter.comap norm atTop ⊓ 𝓟 (Complex.closedSector (Real.pi / 2 - δ))) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
    · have hnorm : Tendsto (fun r : ℝ ↦ ‖(r : ℂ) * w‖) atTop atTop := by
        have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw'.1
        exact (Tendsto.atTop_mul_const hpos tendsto_id).congr'
          ((eventually_ge_atTop 0).mono fun r hr ↦ by
            dsimp only [id]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr])
      simpa [Function.comp_def] using hnorm
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [Complex.mem_closedSector_iff] at hw_closed ⊢
      rcases hw_closed with rfl | harg
      · left; simp
      · right; rwa [Complex.arg_real_mul _ hr]
  intro N
  exact ((hasAllOrdersPoincareExpansion_laplaceMathieuIntegral μ hlam hδ0 hδ N).comp_tendsto
    htend).congr_left fun _ ↦ rfl

end Papers.arxiv_2111_09623

end

