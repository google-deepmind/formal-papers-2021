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

public import Papers.arxiv_2102_00768.GMSBootstrap

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lyapunov Functional, Improved Energy Bounds, and Uniform Lower Bound

Constructs and controls the exact decreasing Lyapunov functional
$L(w(s), s) = \exp((p + 3) / \sqrt{s}) L_0(w(s), s) + \theta / s^{3/4}$ (`lyapunovFunctional`)
for similarity solutions $w_{x_0, T}$ of $\partial_t u = \Delta u + |u|^{p-1} u \log^a(2 + u^2)$
in the Sobolev-subcritical range from Hamza–Zaag (`arXiv:2102.00768v2`):

- **Lemma 3.1 (`\label{lemmain}`)**: `exists_gaussianWeight_rpow_poly_bound` transfers the
  translation-uniform ball $L^r(\mathbf{B}_R)$ polynomial bound to $L^r_\rho(\mathbb{R}^N)$ via
  the $\mathbb{Z}^N$ Gaussian covering bound for every $r \in [2, 2^*(N))$ and every $N \ge 0$.
- **Lemma 3.2 (`\label{lemmain1}`)**: `exists_gaussianWeight_log_nonlinearity_bound` bounds
  $\int |w|^{p+1} \log^a(2 + \phi^2 w^2) \log(2 + w^2) \rho\,dy$ using $L^p$ interpolation and
  Lemma 3.1 with exponent $\varepsilon \in (0, 1)$ small enough that $\sigma_3 \varepsilon < 1/4$.
- **Lemma 3.3 (`\label{2018lem31}`)**: `exists_deriv_naturalEnergy_improved_le` refines the
  natural energy differential inequality to $O(s^{-(a + 7/4)})$ nonlinear error and $O(s^{-7/4})$
  remainder via `exists_chi1_pointwise_bound` and Lemma 3.2.
- **Theorem 1 (`\label{t1}`)**: `exists_lyapunovFunctional_deriv_le` establishes the pointwise
  differential inequality $\frac{d}{ds} L(w(s), s) \le -\frac{1}{2} \int (\partial_s w)^2 \rho$
  and its unit-slab integral dissipation inequality on $[s, s + 1]$.
- **Lemma 3.4 (`\label{L19}`)**: `exists_lyapunovFunctional_lower_bound_of_nonincreasing` and
  `exists_lyapunovFunctional_lower_bound` establish the universal lower bound
  $L(w(s), s) \ge -M_{10}$ with $M_{10} > 0$ depending only on $(N, p, a)$ via comparison with a
  superlinear blow-up ODE.

## Main declarations

- `exists_gaussianWeight_rpow_poly_bound`: Lemma 3.1 (`\label{lemmain}`, `\eqref{claim01}`).
- `exists_gaussianWeight_log_nonlinearity_bound`: Lemma 3.2 (`\label{lemmain1}`,
  `\eqref{claim1}`).
- `exists_deriv_naturalEnergy_improved_le`: Lemma 3.3 (`\label{2018lem31}`, `\eqref{E01}`).
- `exists_lyapunovFunctional_deriv_le`: Theorem 1 (`\label{t1}`, `\eqref{t1lyap}`).
- `exists_lyapunovFunctional_lower_bound_of_nonincreasing`,
  `exists_lyapunovFunctional_lower_bound`: repaired Lemma 3.4 (`\label{L19}`, `\eqref{posi1}`).

## Source correspondence

Formalizes Section 3.2 (`\label{lemmain}`–`\label{L19}`, `\eqref{claim01}`, `\eqref{claim1}`,
`\eqref{E01}`, `\eqref{2018id2}`–`\eqref{sigma11dec18}`, `\eqref{14jan1}`–`\eqref{17dec2}`,
`\eqref{t1lyap}`, `\eqref{posi1}`) in `main.tex`
(`arXiv:2102.00768v2`).

## Formalization notes

- `\eqref{2018id8}`: the remainder $\chi_2(s)$ carries the coefficient $2a / ((p - 1) s)$ on
  $F_1(\phi w)$ and $F_2(\phi w)$ rather than $a / ((p - 1) s)$.
- `\eqref{14jan1}`–`\eqref{17dec2}`: $L_0(w, s) = E(w, s) + \frac{2}{\sqrt{s}} J(w, s)$ rather
  than $E + \frac{1}{\sqrt{s}} J$, and $\frac{d}{ds}(\theta s^{-3/4}) = -\frac{3\theta}{4}
  s^{-7/4}$ rather than $-\frac{4\theta}{3} s^{-7/4}$.
- Lemma 3.4 (`\label{L19}`, `\eqref{posi1}`): the universal lower bound holds for the Section 3
  Lyapunov functional $L(w(s), s) \ge -M_{10}$ (not $N_{m_0}$, which is already bounded below by
  $-1$).
-/

public section
noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2102_00768

/-! ### Part 1: Elementary bounds and Lemma 3.1 (`\label{lemmain}`) -/

private lemma log_two_add_sq_pos''' (u : ℝ) : 0 < Real.log (2 + u ^ 2) :=
  Real.log_pos (by nlinarith only [sq_nonneg u])

private lemma log_two_add_phi_sq_pos (p a s z : ℝ) :
    0 < Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2) := by
  rw [← mul_pow]; exact log_two_add_sq_pos''' _

private lemma abs_rpow_mul_abs_rpow (x : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    |x| ^ r₁ * |x| ^ r₂ = |x| ^ (r₁ + r₂) := by
  by_cases hx : x = 0
  · simp [hx, Real.zero_rpow hr₁.ne', Real.zero_rpow hr₂.ne',
      Real.zero_rpow (add_pos hr₁ hr₂).ne']
  · rw [← Real.rpow_add (abs_pos.mpr hx)]

private lemma rpow_mul_sqrt {r : ℝ} (hr : 0 < r) (q : ℝ) :
    r ^ q * Real.sqrt r = r ^ (q + 1 / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr]

private lemma hasDerivAt_const_div_rpow {c q r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun τ : ℝ ↦ c / τ ^ q) (-(c * q) / r ^ (q + 1)) r := by
  have heq : (fun τ : ℝ ↦ c / τ ^ q) =ᶠ[𝓝 r] fun τ ↦ c * τ ^ (-q) := by
    filter_upwards [eventually_gt_nhds hr] with τ hτ
    rw [div_eq_mul_inv, ← Real.rpow_neg hτ.le]
  refine (((hasDerivAt_id r).rpow_const (p := -q) (Or.inl hr.ne')).const_mul c
    |>.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [id_eq, show -q - 1 = -(q + 1) by ring, Real.rpow_neg hr.le, div_eq_mul_inv]; ring

private lemma integrable_mul_gaussianWeight_of_bdd {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : AEStronglyMeasurable f volume) {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ y, |f y| ≤ C) :
    Integrable (fun y ↦ f y * gaussianWeight y) volume :=
  integrable_mul_gaussianWeight_of_bound (C := C) (k := 0) hf fun y ↦ by
    rw [pow_zero]; exact (hbd y).trans (le_mul_of_one_le_right hC (by norm_num))

private lemma log_two_add_sq_le_const_add_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ z : ℝ, Real.log (2 + z ^ 2) ≤ C + |z| ^ δ := by
  let k : ℝ := δ / 2; let C : ℝ := Real.log 3 + 2 * δ⁻¹ * |Real.log k|
  have hk : 0 < k := half_pos hδ
  have hC : 0 < C := by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); positivity
  refine ⟨C, hC, fun z ↦ ?_⟩
  rcases le_or_gt |z| 1 with hz | hz
  · have h1 := Real.log_le_log (by positivity : 0 < 2 + z ^ 2)
      (by nlinarith only [sq_abs z, hz, abs_nonneg z] : 2 + z ^ 2 ≤ 3)
    have h2 : 0 ≤ 2 * δ⁻¹ * |Real.log k| := by positivity
    linarith only [h1, h2, Real.rpow_nonneg (abs_nonneg z) δ]
  · have hz0 : 0 < |z| := zero_lt_one.trans hz
    have h3 : 2 + z ^ 2 ≤ 3 * |z| ^ 2 := by
      rw [sq_abs]; nlinarith only [sq_abs z, hz, abs_nonneg z]
    have h1 := (Real.log_le_log (by positivity) h3).trans_eq
      (by rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hz0.ne'), Real.log_pow])
    push_cast at h1
    have h2 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (mul_pos hk (Real.rpow_pos_of_pos hz0 δ))) (inv_pos.mpr hδ).le
    rw [Real.log_mul hk.ne' (Real.rpow_pos_of_pos hz0 δ).ne', Real.log_rpow hz0] at h2
    have hk1 : δ⁻¹ * (k * |z| ^ δ - 1) ≤ 1 / 2 * |z| ^ δ := by
      rw [mul_sub, ← mul_assoc, show δ⁻¹ * k = 1 / 2 by dsimp only [k]; field_simp [hδ.ne']]
      linarith only [inv_pos.mpr hδ]
    have hm : δ⁻¹ * (Real.log k + δ * Real.log |z|) = δ⁻¹ * Real.log k + Real.log |z| := by
      field_simp [hδ.ne']
    rw [hm] at h2; dsimp only [C]
    nlinarith only [h1, h2, hk1, neg_le_abs (Real.log k), inv_pos.mpr hδ]

private lemma log_le_four_rpow_quarter {s : ℝ} (hs : 1 ≤ s) :
    Real.log s ≤ 4 * s ^ (1 / 4 : ℝ) := by
  have hs0 : 0 < s := by linarith only [hs]
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hs0 (1 / 4 : ℝ))
  rw [Real.log_rpow hs0] at h1; linarith only [h1]

private lemma exp_neg_le_two_div_sq {s : ℝ} (hs : 1 ≤ s) : Real.exp (-s) ≤ 2 / s ^ 2 := by
  have hs0 : 0 < s := by linarith only [hs]
  have ht := Real.pow_div_factorial_le_exp s hs0.le 2
  rw [Nat.factorial_two, Nat.cast_two] at ht
  rw [Real.exp_neg, le_div_iff₀ (sq_pos_of_pos hs0), inv_mul_le_iff₀ (Real.exp_pos s)]
  linarith only [ht]

private lemma exists_scaled_rpow_log_upper_eps {p : ℝ} (hp : 1 < p) (a : ℝ) {ε : ℝ}
    (hε : ε ∈ Ioo 0 (p - 1)) :
    ∃ C > (0 : ℝ), ∀ s ≥ (1 : ℝ), ∀ z : ℝ,
      s ^ (-a) * |z| ^ (p + 1 + ε) * (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a ≤
        C * (1 + |z| ^ (p + 1 + 2 * ε)) := by
  obtain ⟨C₀, hC₀, h_eq⟩ := exists_scaled_potential_equiv_bounds hp a
  obtain ⟨C₁, hC₁, h_up_all⟩ := exists_scaled_potential_upper hp a
  obtain ⟨Cε, hCε, h_up⟩ := h_up_all ε hε
  refine ⟨C₀ * (Cε + C₀ + C₁), by positivity, fun s hs z ↦ ?_⟩
  let L := Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)
  have hC₀_mul : s ^ (-a) * |z| ^ (p + 1) * L ^ a ≤ C₀ * (Cε + C₀ + C₁ * |z| ^ (p + 1 + ε)) := by
    have hm := mul_le_mul_of_nonneg_left (h_eq s hs z).1 hC₀.le
    rw [← mul_assoc, mul_inv_cancel₀ hC₀.ne', one_mul] at hm
    have hC₀e : C₀ * Real.exp (-s) ≤ C₀ :=
      mul_le_of_le_one_right hC₀.le (Real.exp_le_one_iff.mpr (by linarith only [hs]))
    have hu := h_up s hs z; rw [show p + ε + 1 = p + 1 + ε by ring] at hu
    exact hm.trans (mul_le_mul_of_nonneg_left (by linarith only [hu, hC₀e]) hC₀.le)
  have hz_ε := mul_le_mul_of_nonneg_right hC₀_mul (Real.rpow_nonneg (abs_nonneg z) ε)
  rw [show s ^ (-a) * |z| ^ (p + 1) * L ^ a * |z| ^ ε =
      s ^ (-a) * (|z| ^ (p + 1) * |z| ^ ε) * L ^ a by ring,
    abs_rpow_mul_abs_rpow z (by linarith only [hp]) hε.1] at hz_ε
  have h_zε : |z| ^ ε ≤ 1 + |z| ^ (p + 1 + 2 * ε) := by
    rcases le_or_gt |z| 1 with hz1 | hz1
    · linarith only [Real.rpow_le_one (abs_nonneg z) hz1 hε.1.le,
        Real.rpow_nonneg (abs_nonneg z) (p + 1 + 2 * ε)]
    · linarith only [Real.rpow_le_rpow_of_exponent_le hz1.le
        (by linarith only [hp, hε.1] : ε ≤ p + 1 + 2 * ε)]
  have hm1 := mul_le_mul_of_nonneg_left h_zε (by positivity : 0 ≤ C₀ * (Cε + C₀))
  have hm2 := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one : |z| ^ (p + 1 + 2 * ε) ≤ 1 + |z| ^ (p + 1 + 2 * ε))
    (by positivity : 0 ≤ C₀ * C₁)
  have hz2 : |z| ^ (p + 1 + ε) * |z| ^ ε = |z| ^ (p + 1 + 2 * ε) := by
    rw [abs_rpow_mul_abs_rpow z (by linarith only [hp, hε.1]) hε.1]; congr 1; ring
  dsimp only [L] at hz_ε; nlinarith only [hz_ε, hz2, hm1, hm2]

/-- Lemma 3.1 (`\label{lemmain}`, `\eqref{claim01}`): for every dimension $N \ge 0$,
Sobolev-subcritical $p$, and $r \in [2, 2^*(N))$ (`IsBelowSobolevConj N r`), the weighted
$L^r_\rho$ norm of $w_{x_0, T}(s)$ grows at most polynomially as $M_1 s^{\sigma r}$ with
threshold $(c_0, S_1, \sigma)$ independent of $r$, $T$, $u$, and $x_0$. -/
theorem exists_gaussianWeight_rpow_poly_bound {N : ℕ} {p a : ℝ}
    (hp : IsSubcritical N p) :
    ∃ c₀ ≥ (1 : ℝ), ∃ S₁ ≥ (1 : ℝ), ∃ σ > (0 : ℝ),
      ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        ∀ {r : ℝ}, IsBelowSobolevConj N r →
          ∃ M₁ > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
            max (c₀ - Real.log T) S₁ ≤ s →
            let w := similarityTransform p a T x₀ u
            Integrable (fun y ↦ |w s y| ^ r * gaussianWeight y) volume ∧
            ∫ y, |w s y| ^ r * gaussianWeight y ≤ M₁ * s ^ (σ * r) := by
  have hp1 : 1 < p := (isSubcritical_iff N p).mp hp |>.1
  let R_cov : ℝ := Real.sqrt (N : ℝ) / 2 + 1
  obtain ⟨c₀, hc₀, S₁, hS₁, σ, hσ, hball⟩ :=
    exists_ball_sobolev_poly_bound (N := N) (a := a) hp (R := R_cov) (by positivity)
  refine ⟨c₀, hc₀, S₁, hS₁, σ, hσ, fun {T u} hu {r} hr ↦ ?_⟩
  have hr2 : 2 ≤ r := (isBelowSobolevConj_iff N r).mp hr |>.1
  have hr_pos : 0 < r := by linarith only [hr2]
  obtain ⟨K₂, hK₂, hK₂_bd⟩ := hball hu hr
  obtain ⟨C_cov, hC_cov, hcov⟩ := exists_gaussianWeight_integral_le_of_uniform_ball_bound
    (N := N) (by linarith only [hr2] : 1 ≤ r)
  refine ⟨C_cov * K₂ ^ r, by positivity, fun x₀ {s} hs ↦ ?_⟩; intro w
  have hs0 : 0 < s := by linarith only [hS₁, le_max_right (c₀ - Real.log T) S₁, hs]
  have hsT : -Real.log T < s := by linarith only [hc₀, le_max_left (c₀ - Real.log T) S₁, hs]
  have h_unif : ∀ z : EuclideanSpace ℝ (Fin N),
      ∫ y in Metric.ball 0 R_cov, |w s (y + z)| ^ r ≤ K₂ ^ r * s ^ (σ * r) := fun z ↦ by
    simp_rw [show ∀ y, w s (y + z) =
      similarityTransform p a T (x₀ + Real.exp (-s / 2) • z) u s y from
      fun y ↦ similarityTransform_add_right p a T x₀ u s y z]
    have hnn : 0 ≤ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R_cov,
        |similarityTransform p a T (x₀ + Real.exp (-s / 2) • z) u s y| ^ r :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hnn (1 / r))
      (hK₂_bd (x₀ + Real.exp (-s / 2) • z) hs) hr_pos.le
    rwa [← Real.rpow_mul hnn, one_div_mul_cancel hr_pos.ne', Real.rpow_one,
      Real.mul_rpow hK₂.le (Real.rpow_nonneg hs0.le _), ← Real.rpow_mul hs0.le] at hp
  obtain ⟨hint, hbd⟩ := hcov (w s)
    (contDiff_three_similarityTransform hp1 x₀ hu hsT).continuous (by positivity) h_unif
  exact ⟨hint, hbd.trans_eq (by ring)⟩

/-! ### Part 2: Lemma 3.2 (`\label{lemmain1}`) -/

private lemma integrable_w_rpow_log_a_gaussianWeight {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s)
    {q : ℝ} (hq : 0 ≤ q) :
    let w := similarityTransform p a T x₀ u
    Integrable (fun y ↦ |w s y| ^ q *
      (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) volume := by
  intro w; obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs0 hsT le_rfl
  have hw := (contDiff_three_similarityTransform hp x₀ hu hsT).continuous
  have hlog_pos : ∀ y, 0 < Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2) :=
    fun y ↦ log_two_add_phi_sq_pos p a s (w s y)
  have hlog_c : Continuous (fun y ↦ Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) :=
    (continuous_const.add (continuous_const.mul (hw.pow 2))).log fun y ↦
      ne_of_gt (by change 0 < 2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2; positivity)
  let Lmax := Real.log (2 + (scalingPhi p a s) ^ 2 * B ^ 2)
  refine integrable_mul_gaussianWeight_of_bdd (C := B ^ q * max ((Real.log 2) ^ a) (Lmax ^ a))
    ((hw.abs.rpow_const fun _ ↦ Or.inr hq).mul
      (hlog_c.rpow_const fun y ↦ Or.inl (hlog_pos y).ne')).aestronglyMeasurable
    (mul_nonneg (Real.rpow_nonneg hB.le q) ((Real.rpow_nonneg (Real.log_pos
      (by norm_num : (1 : ℝ) < 2)).le a).trans (le_max_left _ _))) fun y ↦ ?_
  rw [abs_of_nonneg (by have := hlog_pos y; positivity)]
  have hwb : |w s y| ≤ B := ((hsub x₀).1 s ⟨le_rfl, le_rfl⟩ y).1
  have hsq : (w s y) ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hwb 2
  have hLa : (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a ≤
      max ((Real.log 2) ^ a) (Lmax ^ a) := by
    rcases le_or_gt 0 a with ha | ha
    · exact (Real.rpow_le_rpow (hlog_pos y).le (Real.log_le_log (by positivity)
        (by nlinarith only [hsq, sq_nonneg (scalingPhi p a s)])) ha).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (Real.log_pos (by norm_num)) (Real.log_le_log
        (by norm_num) (by nlinarith only [sq_nonneg (scalingPhi p a s * w s y)])) ha.le).trans
        (le_max_left _ _)
  exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hwb hq) hLa
    (Real.rpow_nonneg (hlog_pos y).le a) (by positivity)

private lemma integrable_w_rpow_log_a_mul_log_gaussianWeight {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    Integrable (fun y ↦ |w s y| ^ (p + 1) *
      (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a *
      Real.log (2 + (w s y) ^ 2) * gaussianWeight y) volume := by
  intro w; obtain ⟨B, _, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs0 hsT le_rfl
  have hw := (contDiff_three_similarityTransform hp x₀ hu hsT).continuous
  have hlogw_c : Continuous (fun y ↦ Real.log (2 + (w s y) ^ 2)) := (continuous_const.add
    (hw.pow 2)).log fun y ↦ ne_of_gt (by change 0 < 2 + (w s y) ^ 2; positivity)
  have h_base := integrable_w_rpow_log_a_gaussianWeight hp x₀ hu hs0 hsT (q := p + 1)
    (by linarith only [hp])
  refine (h_base.const_mul (Real.log (2 + B ^ 2))).mono'
    ((h_base.aestronglyMeasurable.mul hlogw_c.aestronglyMeasurable).congr
      (ae_of_all _ fun y ↦ by dsimp only [Pi.mul_apply]; ring)) (ae_of_all _ fun y ↦ ?_)
  have hsq : (w s y) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hsub x₀).1 s ⟨le_rfl, le_rfl⟩ y).1 2
  have hlogw_le := Real.log_le_log (by positivity : 0 < 2 + (w s y) ^ 2)
    (by linarith only [hsq] : 2 + (w s y) ^ 2 ≤ 2 + B ^ 2)
  have := (log_two_add_phi_sq_pos p a s (w s y)).le; have := (gaussianWeight_pos y).le
  have := (log_two_add_sq_pos''' (w s y)).le
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right hlogw_le (by positivity : 0 ≤ |w s y| ^ (p + 1) *
    (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y)).trans_eq'
    (by ring)

private lemma memLp_rpow_of_integrable_nonneg {N : ℕ} {q : ℝ} (hq : 1 < q)
    {h : EuclideanSpace ℝ (Fin N) → ℝ} (hh_nn : ∀ y, 0 ≤ h y) (hh_int : Integrable h volume) :
    MemLp (fun y ↦ (h y) ^ (1 / q)) (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith only [hq]
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  refine (memLp_norm_rpow_iff (p := ENNReal.ofReal q) (q := ENNReal.ofReal q)
    ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity : 0 ≤ 1 / q)
      ).comp_aestronglyMeasurable hh_int.aestronglyMeasurable) hq_ne0 ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.div_self hq_ne0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq0.le,
    memLp_one_iff_integrable]
  exact hh_int.congr (ae_of_all _ fun y ↦ by
    dsimp only [Function.comp_apply, id_eq]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hh_nn y) _),
      ← Real.rpow_mul (hh_nn y), one_div_mul_cancel hq0.ne', Real.rpow_one])

private lemma rpow_mul_const_holder_eq {x C r₁ r₂ ε : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (x ^ r₁ * C) ^ (1 - ε) * (x ^ r₂ * C) ^ ε = x ^ (r₁ * (1 - ε) + r₂ * ε) * C := by
  rcases eq_or_lt_of_le hx with rfl | hx0
  · simp [Real.zero_rpow hr₁.ne', Real.zero_rpow hr₂.ne', Real.zero_rpow (sub_pos.mpr hε1).ne',
      Real.zero_rpow hε0.ne',
      Real.zero_rpow (add_pos (mul_pos hr₁ (sub_pos.mpr hε1)) (mul_pos hr₂ hε0)).ne']
  rcases eq_or_lt_of_le hC with rfl | hC0
  · simp [Real.zero_rpow (sub_pos.mpr hε1).ne', Real.zero_rpow hε0.ne']
  rw [Real.mul_rpow (by positivity) hC, Real.mul_rpow (by positivity) hC,
    ← Real.rpow_mul hx, ← Real.rpow_mul hx,
    show x ^ (r₁ * (1 - ε)) * C ^ (1 - ε) * (x ^ (r₂ * ε) * C ^ ε) =
      (x ^ (r₁ * (1 - ε)) * x ^ (r₂ * ε)) * (C ^ (1 - ε) * C ^ ε) by ring,
    ← Real.rpow_add hx0, ← Real.rpow_add hC0, sub_add_cancel, Real.rpow_one]

private lemma rpow_one_sub_mul_rpow_le_add {X Y ε : ℝ} (hX : 0 ≤ X) (hY : 0 < Y)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) : X ^ (1 - ε) * Y ^ ε ≤ X + Y := by
  by_cases hXY : X ≤ Y
  · refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hX hXY (sub_pos.mpr hε1).le)
      (Real.rpow_nonneg hY.le ε)).trans ?_
    rw [← Real.rpow_add hY, sub_add_cancel, Real.rpow_one]; exact le_add_of_nonneg_left hX
  · refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hY.le (le_of_not_ge hXY) hε0)
      (Real.rpow_nonneg hX (1 - ε))).trans ?_
    rw [← Real.rpow_add (hY.trans_le (le_of_not_ge hXY)), sub_add_cancel, Real.rpow_one]
    exact le_add_of_nonneg_right hY.le

/-- Lemma 3.2 (`\label{lemmain1}`, `\eqref{claim1}`): controls the weighted logarithmic
nonlinearity with an extra factor $\log(2 + w^2)$ by $M_3 s^{1/4} \int |w|^{p+1} L^a \rho +
M_3 s^{a + 1/4}$. -/
theorem exists_gaussianWeight_log_nonlinearity_bound {N : ℕ} {p a : ℝ}
    (hp : IsSubcritical N p) :
    ∃ c₀ ≥ (1 : ℝ), ∃ S₁ ≥ (1 : ℝ),
      ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        ∃ M₃ > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
          max (c₀ - Real.log T) S₁ ≤ s →
          let w := similarityTransform p a T x₀ u
          Integrable (fun y ↦ |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a *
            Real.log (2 + (w s y) ^ 2) * gaussianWeight y) volume ∧
          ∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a *
            Real.log (2 + (w s y) ^ 2) * gaussianWeight y ≤
            M₃ * s ^ (1 / 4 : ℝ) *
              (∫ y, |w s y| ^ (p + 1) *
                (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a *
                gaussianWeight y) +
              M₃ * s ^ (a + 1 / 4 : ℝ) := by
  have hp1 : 1 < p := (isSubcritical_iff N p).mp hp |>.1
  have hbelow := (isBelowSobolevConj_iff N (p + 1)).mp hp.isBelowSobolevConj_add_one
  let gap : ℝ := if hN : 3 ≤ N then (2 * (N : ℝ) / ((N : ℝ) - 2) - (p + 1)) / 4 else 1 / 4
  have hgap_pos : 0 < gap := by
    dsimp only [gap]; split_ifs with hN
    exacts [div_pos (sub_pos.mpr (hbelow.2 hN)) (by norm_num), by norm_num]
  let ε₄ : ℝ := min (1 / 2) (min ((p - 1) / 3) gap)
  have hε₄_pos : 0 < ε₄ := lt_min (by norm_num) (lt_min (by linarith only [hp1]) hgap_pos)
  obtain ⟨c₀, hc₀, S₁, hS₁, σ, hσ, h31⟩ := exists_gaussianWeight_rpow_poly_bound (a := a) hp
  let σ₃ : ℝ := σ * (p + 1 + 2 * ε₄)
  have hσ₃_pos : 0 < σ₃ := by dsimp only [σ₃]; positivity
  let ε : ℝ := min ε₄ (1 / (8 * σ₃))
  have hε_pos : 0 < ε := lt_min hε₄_pos (by positivity)
  have hε_le : ε ≤ ε₄ := min_le_left _ _
  have hε_lt1 : ε < 1 := hε_le.trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hε_mem : ε ∈ Ioo 0 (p - 1) := ⟨hε_pos, lt_of_le_of_lt
    (hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith only [hp1])⟩
  have hσ₃_ε : σ₃ * ε ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right ε₄ (1 / (8 * σ₃))) hσ₃_pos.le
    rw [show σ₃ * (1 / (8 * σ₃)) = 1 / 8 by field_simp [hσ₃_pos.ne']] at h; linarith only [h]
  have hbelow_eps : IsBelowSobolevConj N (p + 1 + 2 * ε) := by
    rw [isBelowSobolevConj_iff]; refine ⟨by linarith only [hp1, hε_pos], fun hN ↦ ?_⟩
    have h1 : ε₄ ≤ gap := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [gap] at h1; simp only [hN, ↓reduceDIte] at h1
    linarith only [hε_le.trans h1, hbelow.2 hN]
  obtain ⟨C_log, hC_log, hlog_bd⟩ := log_two_add_sq_le_const_add_rpow (sq_pos_of_pos hε_pos)
  obtain ⟨C_up, hC_up, h_up_bd⟩ := exists_scaled_rpow_log_upper_eps hp1 a hε_mem
  let Mρ : ℝ := ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y
  have hMρ : 0 ≤ Mρ := integral_gaussianWeight_pos.le
  refine ⟨c₀, hc₀, S₁, hS₁, fun {T u} hu ↦ ?_⟩
  obtain ⟨M_high, hM_high, h_high_bd⟩ := h31 hu hbelow_eps
  let K_h : ℝ := (C_up * (Mρ + M_high)) ^ ε
  have hK_nn : 0 ≤ K_h := Real.rpow_nonneg (mul_nonneg hC_up.le (add_nonneg hMρ hM_high.le)) ε
  let M₃ : ℝ := C_log + K_h
  refine ⟨M₃, by dsimp only [M₃]; linarith only [hC_log, hK_nn], fun x₀ {s} hs ↦ ?_⟩; intro w
  have hs1 : 1 ≤ s := hS₁.trans ((le_max_right _ _).trans hs)
  have hs0 : 0 < s := by linarith only [hs1]
  have hsT : -Real.log T < s := by linarith only [hc₀, le_max_left (c₀ - Real.log T) S₁, hs]
  have hint_main := integrable_w_rpow_log_a_mul_log_gaussianWeight hp1 x₀ hu hs0 hsT
  refine ⟨hint_main, ?_⟩
  have hint_1 := integrable_w_rpow_log_a_gaussianWeight hp1 x₀ hu hs0 hsT (q := p + 1)
    (by linarith only [hp1])
  have hint_eps2 := integrable_w_rpow_log_a_gaussianWeight hp1 x₀ hu hs0 hsT (q := p + 1 + ε ^ 2)
    (by positivity)
  have hint_eps := integrable_w_rpow_log_a_gaussianWeight hp1 x₀ hu hs0 hsT (q := p + 1 + ε)
    (by linarith only [hp1, hε_pos])
  let L : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)
  have hL_pos : ∀ y, 0 < L y := fun y ↦ log_two_add_phi_sq_pos p a s (w s y)
  have hsplit : ∫ y, |w s y| ^ (p + 1) * (L y) ^ a * Real.log (2 + (w s y) ^ 2) *
        gaussianWeight y ≤
      C_log * (∫ y, |w s y| ^ (p + 1) * (L y) ^ a * gaussianWeight y) +
      ∫ y, |w s y| ^ (p + 1 + ε ^ 2) * (L y) ^ a * gaussianWeight y := by
    rw [← integral_const_mul, ← integral_add (hint_1.const_mul C_log) hint_eps2]
    refine integral_mono hint_main ((hint_1.const_mul C_log).add hint_eps2) fun y ↦ ?_
    have hfac_nn : 0 ≤ |w s y| ^ (p + 1) * (L y) ^ a * gaussianWeight y := by
      have := hL_pos y; have := gaussianWeight_pos y; positivity
    have h_eq1 : |w s y| ^ (p + 1) * (L y) ^ a * gaussianWeight y * |w s y| ^ (ε ^ 2) =
        |w s y| ^ (p + 1 + ε ^ 2) * (L y) ^ a * gaussianWeight y := by
      rw [mul_comm, ← mul_assoc, ← mul_assoc, mul_comm (|w s y| ^ (ε ^ 2)),
        abs_rpow_mul_abs_rpow _ (by linarith only [hp1]) (sq_pos_of_pos hε_pos)]
    dsimp only [Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_left (hlog_bd (w s y)) hfac_nn, h_eq1]
  let p₁ : ℝ := 1 / (1 - ε); let p₂ : ℝ := 1 / ε
  have hpq : p₁.HolderConjugate p₂ := ⟨by dsimp only [p₁, p₂]; simp,
    by dsimp only [p₁]; positivity, by dsimp only [p₂]; positivity⟩
  let h₁ : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ |w s y| ^ (p + 1) * (L y) ^ a * gaussianWeight y
  let h₂ : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ |w s y| ^ (p + 1 + ε) * (L y) ^ a * gaussianWeight y
  have hh₁_nn : ∀ y, 0 ≤ h₁ y := fun y ↦ by
    have := hL_pos y; have := gaussianWeight_pos y; dsimp only [h₁]; positivity
  have hh₂_nn : ∀ y, 0 ≤ h₂ y := fun y ↦ by
    have := hL_pos y; have := gaussianWeight_pos y; dsimp only [h₂]; positivity
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun y ↦ Real.rpow_nonneg (hh₁_nn y) (1 / p₁))
    (ae_of_all _ fun y ↦ Real.rpow_nonneg (hh₂_nn y) (1 / p₂))
    (memLp_rpow_of_integrable_nonneg
      (one_lt_one_div (sub_pos.mpr hε_lt1) (by linarith only [hε_pos])) hh₁_nn hint_1)
    (memLp_rpow_of_integrable_nonneg (one_lt_one_div hε_pos hε_lt1) hh₂_nn hint_eps)
  have hfg_eq : (fun y ↦ (h₁ y) ^ (1 / p₁) * (h₂ y) ^ (1 / p₂)) =
      fun y ↦ |w s y| ^ (p + 1 + ε ^ 2) * (L y) ^ a * gaussianWeight y := by
    ext y; dsimp only [h₁, h₂, p₁, p₂]; rw [one_div_one_div, one_div_one_div]
    have h := rpow_mul_const_holder_eq (abs_nonneg (w s y))
      (mul_nonneg (Real.rpow_nonneg (hL_pos y).le a) (gaussianWeight_pos y).le)
      (r₁ := p + 1) (r₂ := p + 1 + ε) (by linarith only [hp1]) (by linarith only [hp1, hε_pos])
      hε_pos hε_lt1 (ε := ε)
    rw [show (p + 1) * (1 - ε) + (p + 1 + ε) * ε = p + 1 + ε ^ 2 by ring] at h
    simpa only [mul_assoc] using h
  have hf_pow : (fun y ↦ ((h₁ y) ^ (1 / p₁)) ^ p₁) = h₁ := funext fun y ↦ by
    rw [← Real.rpow_mul (hh₁_nn y), one_div_mul_cancel (by positivity), Real.rpow_one]
  have hg_pow : (fun y ↦ ((h₂ y) ^ (1 / p₂)) ^ p₂) = h₂ := funext fun y ↦ by
    rw [← Real.rpow_mul (hh₂_nn y), one_div_mul_cancel (by positivity), Real.rpow_one]
  rw [hfg_eq, hf_pow, hg_pow, show 1 / p₁ = 1 - ε by dsimp only [p₁]; simp,
    show 1 / p₂ = ε by dsimp only [p₂]; simp] at hholder
  obtain ⟨hint_high, h_high_s⟩ := h_high_bd x₀ hs
  have hh₂_bd : ∫ y, h₂ y ≤ C_up * (Mρ + M_high) * s ^ (a + σ₃) := by
    have hmono : s ^ (-a) * ∫ y, h₂ y ≤
        C_up * (Mρ + ∫ y, |w s y| ^ (p + 1 + 2 * ε) * gaussianWeight y) := by
      rw [← integral_const_mul, ← integral_add integrable_gaussianWeight hint_high,
        ← integral_const_mul]
      refine integral_mono (hint_eps.const_mul _)
        ((integrable_gaussianWeight.add hint_high).const_mul C_up) fun y ↦ ?_
      have hm := mul_le_mul_of_nonneg_right (h_up_bd s hs1 (w s y)) (gaussianWeight_pos y).le
      dsimp only [h₂, L, Pi.add_apply]; nlinarith only [hm]
    have h_inner : Mρ + ∫ y, |w s y| ^ (p + 1 + 2 * ε) * gaussianWeight y ≤
        (Mρ + M_high) * s ^ σ₃ := by
      have hm1 := le_mul_of_one_le_right hMρ (Real.one_le_rpow hs1 hσ₃_pos.le)
      have hm2 : M_high * s ^ (σ * (p + 1 + 2 * ε)) ≤ M_high * s ^ σ₃ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs1
          (mul_le_mul_of_nonneg_left (by linarith only [hε_le]) hσ.le)) hM_high.le
      dsimp only [w] at h_high_s ⊢; linarith only [h_high_s, hm1, hm2]
    have hm := mul_le_mul_of_nonneg_left
      (hmono.trans (mul_le_mul_of_nonneg_left h_inner hC_up.le)) (Real.rpow_nonneg hs0.le a)
    rw [← mul_assoc, ← Real.rpow_add hs0, add_neg_cancel, Real.rpow_zero, one_mul] at hm
    exact hm.trans_eq (by rw [Real.rpow_add hs0]; ring)
  let X : ℝ := ∫ y, h₁ y; have hX_nn : 0 ≤ X := integral_nonneg hh₁_nn
  have hh₂_rpow : (∫ y, h₂ y) ^ ε ≤ K_h * s ^ (a * ε) * s ^ (σ₃ * ε) := by
    have hp := Real.rpow_le_rpow (integral_nonneg hh₂_nn) hh₂_bd hε_pos.le
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hs0.le _), Real.rpow_add hs0,
      Real.mul_rpow (Real.rpow_nonneg hs0.le a) (Real.rpow_nonneg hs0.le σ₃),
      ← Real.rpow_mul hs0.le, ← Real.rpow_mul hs0.le] at hp
    exact hp.trans_eq (by dsimp only [K_h]; ring)
  have habsorb : X ^ (1 - ε) * s ^ (a * ε) ≤ X + s ^ a := by
    rw [Real.rpow_mul hs0.le]
    exact rpow_one_sub_mul_rpow_le_add hX_nn (Real.rpow_pos_of_pos hs0 a) hε_pos.le hε_lt1
  have h_fin1 : s ^ (σ₃ * ε) ≤ s ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 hσ₃_ε
  have h_fin2 : s ^ (σ₃ * ε) * s ^ a ≤ s ^ (a + 1 / 4 : ℝ) := by
    rw [← Real.rpow_add hs0]
    exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith only [hσ₃_ε])
  have h_eps2_fin : ∫ y, |w s y| ^ (p + 1 + ε ^ 2) * (L y) ^ a * gaussianWeight y ≤
      K_h * s ^ (1 / 4 : ℝ) * X + K_h * s ^ (a + 1 / 4 : ℝ) := by
    have hcomb := hholder.trans (mul_le_mul_of_nonneg_left hh₂_rpow (Real.rpow_nonneg hX_nn _))
    have hm2 := mul_le_mul_of_nonneg_left habsorb (by positivity : 0 ≤ K_h * s ^ (σ₃ * ε))
    have hf1x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_fin1 hK_nn) hX_nn
    nlinarith only [hcomb, hm2, hf1x, mul_le_mul_of_nonneg_left h_fin2 hK_nn]
  have hClog_s := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC_log.le
    (Real.one_le_rpow hs1 (by norm_num : (0 : ℝ) ≤ 1 / 4))) hX_nn
  have hKh_s := mul_le_mul_of_nonneg_right
    (by dsimp only [M₃]; linarith only [hC_log] : K_h ≤ M₃) (Real.rpow_nonneg hs0.le (a + 1 / 4))
  dsimp only [X, h₁, L, w, M₃] at hsplit h_eps2_fin hClog_s hKh_s ⊢
  nlinarith only [hsplit, h_eps2_fin, hClog_s, hKh_s]

/-! ### Part 3: Improved natural energy derivative (Lemma 3.3, `\label{2018lem31}`) -/

private lemma integrable_comp_mul_w_gaussianWeight {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun y ↦ g (scalingPhi p a s * similarityTransform p a T x₀ u s y) *
      gaussianWeight y) volume := by
  obtain ⟨B, _, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs0 hsT le_rfl
  have hw := (contDiff_three_similarityTransform hp x₀ hu hsT).continuous
  let Umax : ℝ := |scalingPhi p a s| * B
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -Umax) (b := Umax)).exists_bound_of_continuousOn
    hg.continuousOn
  have hU0 : 0 ≤ Umax :=
    mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans ((hsub x₀).1 s ⟨le_rfl, le_rfl⟩ 0).1)
  refine integrable_mul_gaussianWeight_of_bdd
    (hg.comp (continuous_const.mul hw)).aestronglyMeasurable
    ((norm_nonneg (g 0)).trans (hM 0 ⟨neg_nonpos.mpr hU0, hU0⟩)) fun y ↦
      Real.norm_eq_abs _ ▸ hM _ (abs_le.mp ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left ((hsub x₀).1 s ⟨le_rfl, le_rfl⟩ y).1 (abs_nonneg _))))

private lemma integrable_w_mul_deriv_w_gaussianWeight {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    Integrable (fun y ↦ w s y * deriv (fun τ ↦ w τ y) s * gaussianWeight y) volume := by
  intro w; obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hs0 hsT le_rfl
  exact integrable_mul_gaussianWeight_of_bound (C := B ^ 2) (k := 1)
    ((contDiff_three_similarityTransform hp x₀ hu hsT).continuous.mul
      (contDiff_one_deriv_similarityTransform hp x₀ hu hs0 hsT).continuous).aestronglyMeasurable
    fun y ↦ by rw [abs_mul, pow_one]; exact (mul_le_mul ((hsub x₀).1 s ⟨le_rfl, le_rfl⟩ y).1
      ((hsub x₀).1 s ⟨le_rfl, le_rfl⟩ y).2.2.2.2.2.1 (abs_nonneg _) hB.le).trans_eq (by ring)

private lemma mul_integral_w_deriv_le {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s)
    (c : ℝ) :
    let w := similarityTransform p a T x₀ u
    c * (∫ y, w s y * deriv (fun τ ↦ w τ y) s * gaussianWeight y) ≤
      1 / 2 * (∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) +
      1 / 2 * c ^ 2 * (∫ y, (w s y) ^ 2 * gaussianWeight y) := by
  intro w
  have hdt := integrable_deriv_w_sq_gaussianWeight hp x₀ hu hs0 hsT
  have hw2 := integrable_w_sq_gaussianWeight hp x₀ hu hs0 hsT
  have hwdt := integrable_w_mul_deriv_w_gaussianWeight hp x₀ hu hs0 hsT
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hdt.const_mul _) (hw2.const_mul _)]
  refine integral_mono (hwdt.const_mul _) ((hdt.const_mul _).add (hw2.const_mul _)) fun y ↦ ?_
  have hpt : c * (w s y * deriv (fun τ ↦ w τ y) s) ≤
      1 / 2 * (deriv (fun τ ↦ w τ y) s) ^ 2 + 1 / 2 * c ^ 2 * (w s y) ^ 2 := by
    nlinarith only [sq_nonneg (deriv (fun τ ↦ w τ y) s - c * w s y)]
  have hm := mul_le_mul_of_nonneg_right hpt (gaussianWeight_pos y).le
  dsimp only [Pi.add_apply, w]; nlinarith only [hm]

private lemma naturalEnergy_nl_corr_pointwise_eq {p a s z : ℝ} (hp : 1 < p) (hs0 : 0 < s) :
    let U := scalingPhi p a s * z
    let L := Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)
    let W := Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))
    (p + 1) / (p - 1) * W * (potential p a U - U * nonlinearity p a U / (p + 1)) -
      2 * a / ((p - 1) * s) * W * (potential p a U - U * nonlinearity p a U / 2) =
      a / ((p + 1) * s ^ (a + 1)) * |z| ^ (p + 1) * L ^ (a - 1) * (L - 2 * s / (p - 1)) +
      (((p + 1) / (p - 1) - 2 * a / ((p - 1) * s)) * (W * potentialSecondCorr p a U) -
        2 * a / ((p - 1) * s) * (W * potentialFirstCorr p a U)) := by
  intro U L W
  have hpm : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'; have hp1 : p + 1 ≠ 0 := by linarith only [hp]
  have hL_pos : 0 < L := log_two_add_phi_sq_pos p a s z
  have hsc : W * (U * nonlinearity p a U) = s ^ (-a) * |z| ^ (p + 1) * L ^ a :=
    scaling_nonlinearity_identity hp a hs0 z
  have hF : potential p a U = U * nonlinearity p a U / (p + 1) +
      potentialFirstCorr p a U + potentialSecondCorr p a U := by
    rw [potentialSecondCorr_def]; ring
  have hF1 : W * potentialFirstCorr p a U =
      -(2 * a / (p + 1) ^ 2) * (s ^ (-a) * |z| ^ (p + 1) * L ^ (a - 1)) := by
    have hU2 : 2 + U ^ 2 = 2 + (scalingPhi p a s) ^ 2 * z ^ 2 := by dsimp only [U]; ring
    rw [potentialFirstCorr_def, hU2, Real.rpow_sub_one hL_pos.ne' a]
    calc W * (-(2 * a / (p + 1) ^ 2) * |U| ^ (p + 1) * (L ^ a * L⁻¹))
        = -(2 * a / (p + 1) ^ 2) * (W * (|U| ^ (p + 1) * L ^ a)) * L⁻¹ := by ring
      _ = -(2 * a / (p + 1) ^ 2) * (W * (U * nonlinearity p a U)) * L⁻¹ := by
        dsimp only [L]; rw [← hU2, ← mul_nonlinearity_eq hp a U]
      _ = _ := by rw [hsc]; ring
  have h1 : (p + 1) / (p - 1) * W * (potential p a U - U * nonlinearity p a U / (p + 1)) -
        2 * a / ((p - 1) * s) * W * (potential p a U - U * nonlinearity p a U / 2) =
      (p + 1) / (p - 1) * (W * potentialFirstCorr p a U) + a / ((p + 1) * s) *
        (W * (U * nonlinearity p a U)) + (((p + 1) / (p - 1) - 2 * a / ((p - 1) * s)) *
        (W * potentialSecondCorr p a U) - 2 * a / ((p - 1) * s) * (W * potentialFirstCorr p a U))
      := by rw [hF]; field_simp [hpm, hp1, hs0.ne']; ring
  rw [h1, hF1, hsc]; congr 1
  rw [Real.rpow_sub_one hL_pos.ne' a, Real.rpow_add_one hs0.ne', Real.rpow_neg hs0.le a]
  field_simp [hpm, hp1, hs0.ne', (Real.rpow_pos_of_pos hs0 a).ne', hL_pos.ne']; ring

private lemma exists_naturalEnergy_nl_corr_le {N : ℕ} {p a : ℝ} (hp : IsSubcritical N p) :
    ∃ c₀ ≥ (1 : ℝ), ∃ S₂ ≥ (1 : ℝ),
      ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        ∃ M_c > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
          max (c₀ - Real.log T) S₂ ≤ s →
          let w := similarityTransform p a T x₀ u
          let W := Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))
          (p + 1) / (p - 1) * W *
            (∫ y, (potential p a (scalingPhi p a s * w s y) -
              scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / (p + 1)) *
              gaussianWeight y) -
          2 * a / ((p - 1) * s) * W *
            (∫ y, (potential p a (scalingPhi p a s * w s y) -
              scalingPhi p a s * w s y * nonlinearity p a (scalingPhi p a s * w s y) / 2) *
              gaussianWeight y) ≤
            M_c / s ^ (a + 7 / 4) * (∫ y, |w s y| ^ (p + 1) *
              (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a *
              gaussianWeight y) +
            M_c / s ^ (7 / 4 : ℝ) := by
  have hp1 : 1 < p := (isSubcritical_iff N p).mp hp |>.1
  have hpm : 0 < p - 1 := sub_pos.mpr hp1; have hp1' : 0 < p + 1 := by linarith only [hp1]
  obtain ⟨c₀, hc₀, S₁, hS₁, h32⟩ := exists_gaussianWeight_log_nonlinearity_bound (a := a) hp
  obtain ⟨S_chi, hS_chi, C_chi, hC_chi, hchi⟩ := exists_chi1_pointwise_bound hp1 a
  obtain ⟨C_f1, hC_f1, hf1⟩ := exists_scaled_potentialFirstCorr_bound hp1 a
  obtain ⟨C_f2, hC_f2, hf2⟩ := exists_scaled_potentialSecondCorr_bound hp1 a
  let S₂ : ℝ := max S₁ S_chi; let Mρ : ℝ := ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y
  have hMρ_nn : 0 ≤ Mρ := integral_gaussianWeight_pos.le
  let c_f1 : ℝ := 2 * |a| / (p - 1) * C_f1
  let c_f2 : ℝ := ((p + 1) / (p - 1) + 2 * |a| / (p - 1)) * C_f2
  have hc_f_nn : 0 ≤ c_f1 + c_f2 := by dsimp only [c_f1, c_f2]; positivity
  refine ⟨c₀, hc₀, S₂, hS₁.trans (le_max_left _ _), fun {T u} hu ↦ ?_⟩
  obtain ⟨M₃, hM₃, h32_bd⟩ := h32 hu
  let M_c : ℝ := C_chi * (M₃ + 4) + c_f1 + c_f2 + C_chi * (M₃ + Mρ) + 2 * (c_f1 + c_f2) * Mρ + 1
  refine ⟨M_c, by dsimp only [M_c, c_f1, c_f2]; positivity, fun x₀ {s} hs ↦ ?_⟩; intro w W
  have hsS₁ : max (c₀ - Real.log T) S₁ ≤ s :=
    max_le ((le_max_left _ _).trans hs) ((le_max_left _ _).trans ((le_max_right _ _).trans hs))
  have hsS_chi : S_chi ≤ s := (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  have hs1 : 1 ≤ s := hS₁.trans ((le_max_right _ _).trans hsS₁)
  have hs0 : 0 < s := by linarith only [hs1]
  have hsT : -Real.log T < s := by linarith only [hc₀, le_max_left (c₀ - Real.log T) S₂, hs]
  have hw := (contDiff_three_similarityTransform hp1 x₀ hu hsT).continuous
  let U : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ scalingPhi p a s * w s y
  let L : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)
  let fnl : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ |w s y| ^ (p + 1) * (L y) ^ a * gaussianWeight y
  have hL_pos : ∀ y, 0 < L y := fun y ↦ log_two_add_phi_sq_pos p a s (w s y)
  have hL_c : Continuous L := (continuous_const.add (continuous_const.mul (hw.pow 2))).log
    fun y ↦ ne_of_gt (by change 0 < 2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2; positivity)
  have hint_nl : Integrable fnl volume :=
    integrable_scaled_log_nonlinearity_gaussianWeight hp1 x₀ hu hs0 hsT
  obtain ⟨hint_nl_log, h32_s⟩ := h32_bd x₀ hsS₁; set I_nl := ∫ y, fnl y
  let t_chi : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (a / ((p + 1) * s ^ (a + 1)) *
    |w s y| ^ (p + 1) * (L y) ^ (a - 1) * (L y - 2 * s / (p - 1))) * gaussianWeight y
  let t_rem : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (((p + 1) / (p - 1) - 2 * a /
    ((p - 1) * s)) * (W * potentialSecondCorr p a (U y)) - 2 * a / ((p - 1) * s) *
    (W * potentialFirstCorr p a (U y))) * gaussianWeight y
  let dom_chi : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (C_chi / s ^ 2) * gaussianWeight y +
    (C_chi / s ^ (a + 2)) * (|w s y| ^ (p + 1) * (L y) ^ a * Real.log (2 + (w s y) ^ 2) *
      gaussianWeight y) + (C_chi * Real.log s / s ^ (a + 2)) * fnl y
  have htchi_le : ∀ y, |t_chi y| ≤ dom_chi y := fun y ↦ by
    have hpt := mul_le_mul_of_nonneg_right (hchi s hsS_chi (w s y)) (gaussianWeight_pos y).le
    rw [abs_mul, abs_of_pos (gaussianWeight_pos y)]
    exact hpt.trans_eq (by dsimp only [dom_chi, fnl, L]; ring)
  have hdom12 : Integrable (fun y ↦ (C_chi / s ^ 2) * gaussianWeight y + (C_chi / s ^ (a + 2)) *
      (|w s y| ^ (p + 1) * (L y) ^ a * Real.log (2 + (w s y) ^ 2) * gaussianWeight y)) volume :=
    (integrable_gaussianWeight.const_mul _).add (hint_nl_log.const_mul _)
  have hint_chi : Integrable t_chi volume := (hdom12.add (hint_nl.const_mul _)).mono'
    ((((continuous_const.mul (hw.abs.rpow_const fun _ ↦ Or.inr (by linarith only [hp1]))).mul
      (hL_c.rpow_const fun y ↦ Or.inl (hL_pos y).ne')).mul
      (hL_c.sub continuous_const)).aestronglyMeasurable.mul
      integrable_gaussianWeight.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs, Pi.add_apply] using htchi_le y)
  have hint_rem : Integrable t_rem volume :=
    (((integrable_comp_mul_w_gaussianWeight hp1 x₀ hu hs0 hsT
      (continuous_potentialSecondCorr hp1 a)).const_mul
      (((p + 1) / (p - 1) - 2 * a / ((p - 1) * s)) * W)).sub
      ((integrable_comp_mul_w_gaussianWeight hp1 x₀ hu hs0 hsT
        (continuous_potentialFirstCorr hp1 a)).const_mul (2 * a / ((p - 1) * s) * W))).congr
      (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply, t_rem, U, w]; ring)
  have h1_int := integrable_potential_sub_nonlinearity_gaussianWeight hp1 x₀ hu hs0 hsT
  have h2_int : Integrable (fun y ↦ (potential p a (U y) -
      U y * nonlinearity p a (U y) / 2) * gaussianWeight y) volume := by
    refine (h1_int.sub (hint_nl.const_mul (W⁻¹ * (p - 1) / (2 * (p + 1)) * s ^ (-a)))).congr
      (ae_of_all _ fun y ↦ ?_)
    have hW_ne : W ≠ 0 := by dsimp only [W]; positivity
    have hsc := scaling_nonlinearity_identity hp1 a hs0 (w s y)
    have hsc' : U y * nonlinearity p a (U y) =
        W⁻¹ * (s ^ (-a) * |w s y| ^ (p + 1) * (L y) ^ a) := by
      rw [show W⁻¹ * (s ^ (-a) * |w s y| ^ (p + 1) * (L y) ^ a) =
        W⁻¹ * (W * (U y * nonlinearity p a (U y))) by exact congrArg (W⁻¹ * ·) hsc.symm,
        ← mul_assoc, inv_mul_cancel₀ hW_ne, one_mul]
    dsimp only [Pi.sub_apply, fnl, U, L, w] at hsc' ⊢
    rw [hsc']; field_simp [hW_ne, hp1'.ne']; ring
  have hid : (p + 1) / (p - 1) * W * (∫ y, (potential p a (U y) -
          U y * nonlinearity p a (U y) / (p + 1)) * gaussianWeight y) -
      2 * a / ((p - 1) * s) * W * (∫ y, (potential p a (U y) -
          U y * nonlinearity p a (U y) / 2) * gaussianWeight y) =
      (∫ y, t_chi y) + (∫ y, t_rem y) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (h1_int.const_mul _) (h2_int.const_mul _), ← integral_add hint_chi hint_rem]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hpt := naturalEnergy_nl_corr_pointwise_eq hp1 (a := a) hs0 (z := w s y)
    dsimp only [t_chi, t_rem, U, W, L] at hpt ⊢; linear_combination (gaussianWeight y) * hpt
  have hs_a74_le := Real.rpow_le_rpow_of_exponent_le hs1 (by linarith only : a + 7 / 4 ≤ a + 2)
  have hs_a74_pos : 0 < s ^ (a + 7 / 4 : ℝ) := Real.rpow_pos_of_pos hs0 _
  have hs_2_74 : s ^ (7 / 4 : ℝ) ≤ s ^ 2 := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
  have hnl_nn : 0 ≤ I_nl := integral_nonneg fun y ↦ by
    have := (hL_pos y).le; have := gaussianWeight_pos y; dsimp only [fnl]; positivity
  have hchi_le : ∫ y, t_chi y ≤
      (C_chi * (M₃ + 4)) / s ^ (a + 7 / 4) * I_nl + (C_chi * (M₃ + Mρ)) / s ^ (7 / 4 : ℝ) := by
    have h1 := integral_mono hint_chi (hdom12.add (hint_nl.const_mul _)) fun y ↦
      (le_abs_self _).trans (by simpa only [Pi.add_apply] using htchi_le y)
    dsimp only [L, w, I_nl, fnl, Pi.add_apply] at hdom12 h1 ⊢
    rw [integral_add hdom12 (hint_nl.const_mul _),
      integral_add (integrable_gaussianWeight.const_mul _) (hint_nl_log.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at h1
    have hs_split : s ^ (a + 2) = s ^ (a + 7 / 4 : ℝ) * s ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hs0]; congr 1; ring
    have hs_split2 : s ^ (a + 2) = s ^ (a + 1 / 4 : ℝ) * s ^ (7 / 4 : ℝ) := by
      rw [← Real.rpow_add hs0]; congr 1; ring
    have ht_log := mul_le_mul_of_nonneg_left h32_s (by positivity : 0 ≤ C_chi / s ^ (a + 2))
    rw [mul_add, show C_chi / s ^ (a + 2) * (M₃ * s ^ (1 / 4 : ℝ) * I_nl) =
        (C_chi * M₃) / s ^ (a + 7 / 4) * I_nl by
        rw [hs_split]; field_simp [hs_a74_pos.ne', (Real.rpow_pos_of_pos hs0 (1 / 4 : ℝ)).ne'],
      show C_chi / s ^ (a + 2) * (M₃ * s ^ (a + 1 / 4 : ℝ)) = (C_chi * M₃) / s ^ (7 / 4 : ℝ) by
        rw [hs_split2]
        field_simp [(Real.rpow_pos_of_pos hs0 (a + 1 / 4)).ne', (Real.rpow_pos_of_pos hs0 _).ne']]
      at ht_log
    have ht_logs : C_chi * Real.log s / s ^ (a + 2) * I_nl ≤
        (4 * C_chi) / s ^ (a + 7 / 4) * I_nl := mul_le_mul_of_nonneg_right (by
      rw [hs_split, div_le_div_iff₀ (by positivity) hs_a74_pos]
      nlinarith only [mul_le_mul_of_nonneg_left (log_le_four_rpow_quarter hs1) hC_chi.le,
        hs_a74_pos]) hnl_nn
    have ht_s2 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hC_chi.le (Real.rpow_pos_of_pos hs0 _) hs_2_74) hMρ_nn
    dsimp only [I_nl, fnl, L, w, Mρ] at h1 ht_log ⊢
    linarith only [h1, ht_log, ht_logs, ht_s2, (by ring : (C_chi * M₃) / s ^ (a + 7 / 4) * I_nl +
      (4 * C_chi) / s ^ (a + 7 / 4) * I_nl = (C_chi * (M₃ + 4)) / s ^ (a + 7 / 4) * I_nl),
      (by ring : C_chi / s ^ (7 / 4 : ℝ) * Mρ + (C_chi * M₃) / s ^ (7 / 4 : ℝ) =
        (C_chi * (M₃ + Mρ)) / s ^ (7 / 4 : ℝ))]
  have hrem_le : ∫ y, t_rem y ≤
      (c_f1 + c_f2) / s ^ (a + 7 / 4) * I_nl + 2 * (c_f1 + c_f2) * Mρ / s ^ (7 / 4 : ℝ) := by
    have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
    let c₁ : ℝ := 2 * |a| / ((p - 1) * s)
    let c₂ : ℝ := |(p + 1) / (p - 1) - 2 * a / ((p - 1) * s)|
    have hc1 : c₁ ≤ 2 * |a| / (p - 1) :=
      div_le_div_of_nonneg_left (by positivity) hpm (le_mul_of_one_le_right hpm.le hs1)
    have h_c1 : |2 * a / ((p - 1) * s)| = c₁ := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hpm, abs_of_pos hs0]
    have hc2 : c₂ ≤ (p + 1) / (p - 1) + 2 * |a| / (p - 1) := (abs_sub _ _).trans (by
      rw [abs_of_pos (div_pos hp1' hpm), h_c1]; dsimp only [c₁]; linarith only [hc1])
    have hsa2_a1 : s ^ (a + 1) * s = s ^ (a + 2) := by rw [← Real.rpow_add_one hs0.ne']; ring_nf
    have h_s_exp : (c_f1 + c_f2) * Real.exp (-s) ≤ 2 * (c_f1 + c_f2) / s ^ (7 / 4 : ℝ) :=
      (mul_le_mul_of_nonneg_left ((exp_neg_le_two_div_sq hs1).trans (div_le_div_of_nonneg_left
        zero_le_two (Real.rpow_pos_of_pos hs0 _) hs_2_74)) hc_f_nn).trans_eq (by ring)
    have hpt : ∀ y, t_rem y ≤ (2 * (c_f1 + c_f2) / s ^ (7 / 4 : ℝ)) * gaussianWeight y +
        ((c_f1 + c_f2) / s ^ (a + 7 / 4)) * fnl y := fun y ↦ by
      have h1a : c₁ * (W * |potentialFirstCorr p a (U y)|) ≤
          c_f1 * Real.exp (-s) + c_f1 / s ^ (a + 2) * (|w s y| ^ (p + 1) * (L y) ^ a) := by
        have hm := mul_le_mul_of_nonneg_left (hf1 s hs1 (w s y)) (by positivity : 0 ≤ c₁)
        have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hC_f1.le)
          (Real.exp_pos (-s)).le
        have hn : c₁ * (C_f1 / s ^ (a + 1) * |w s y| ^ (p + 1) * (L y) ^ a) =
            c_f1 / s ^ (a + 2) * (|w s y| ^ (p + 1) * (L y) ^ a) := by
          dsimp only [c₁, c_f1]; rw [← hsa2_a1]
          field_simp [hpm.ne', hs0.ne', (Real.rpow_pos_of_pos hs0 (a + 1)).ne']
        dsimp only [W, L, U, c₁, c_f1] at hm he ⊢; linarith only [hm, he, hn]
      have h2a : c₂ * (W * |potentialSecondCorr p a (U y)|) ≤
          c_f2 * Real.exp (-s) + c_f2 / s ^ (a + 2) * (|w s y| ^ (p + 1) * (L y) ^ a) :=
        (mul_le_mul hc2 (hf2 s hs1 (w s y)) (mul_nonneg hW_nn (abs_nonneg _))
          (by positivity)).trans_eq (by dsimp only [c_f2, W, L, U]; ring)
      have h_tr : t_rem y ≤ (c₂ * (W * |potentialSecondCorr p a (U y)|) +
          c₁ * (W * |potentialFirstCorr p a (U y)|)) * gaussianWeight y := by
        refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((abs_sub _ _).trans_eq ?_))
          (gaussianWeight_pos y).le
        rw [abs_mul (_ - _), abs_mul W, abs_mul (2 * a / _), abs_mul W, h_c1, abs_of_nonneg hW_nn]
      have h_s_nl := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc_f_nn hs_a74_pos
        hs_a74_le) (by have := (hL_pos y).le; positivity : 0 ≤ |w s y| ^ (p + 1) * (L y) ^ a)
      have h_in : c₂ * (W * |potentialSecondCorr p a (U y)|) + c₁ * (W * |potentialFirstCorr p a
            (U y)|) ≤ 2 * (c_f1 + c_f2) / s ^ (7 / 4 : ℝ) + (c_f1 + c_f2) / s ^ (a + 7 / 4) *
            (|w s y| ^ (p + 1) * (L y) ^ a) := by
        linarith only [h1a, h2a, h_s_exp, h_s_nl, (by ring : c_f1 / s ^ (a + 2) *
          (|w s y| ^ (p + 1) * (L y) ^ a) + c_f2 / s ^ (a + 2) * (|w s y| ^ (p + 1) * (L y) ^ a) =
          (c_f1 + c_f2) / s ^ (a + 2) * (|w s y| ^ (p + 1) * (L y) ^ a))]
      exact (h_tr.trans (mul_le_mul_of_nonneg_right h_in (gaussianWeight_pos y).le)).trans_eq
        (by dsimp only [fnl]; ring)
    have hmono := integral_mono hint_rem
      ((integrable_gaussianWeight.const_mul _).add (hint_nl.const_mul _)) hpt
    dsimp only [Pi.add_apply, I_nl, fnl, L, w, Mρ] at hmono ⊢
    rw [integral_add (integrable_gaussianWeight.const_mul _) (hint_nl.const_mul _),
      integral_const_mul, integral_const_mul] at hmono; exact hmono.trans_eq (by ring)
  have hm_nl := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by
    dsimp only [M_c]; linarith only [(by positivity :
      0 ≤ C_chi * (M₃ + Mρ) + 2 * (c_f1 + c_f2) * Mρ)] :
    C_chi * (M₃ + 4) + (c_f1 + c_f2) ≤ M_c) hs_a74_pos.le) hnl_nn
  have hm_sc := div_le_div_of_nonneg_right (by dsimp only [M_c]; linarith only
    [(by dsimp only [c_f1, c_f2]; positivity : 0 ≤ C_chi * (M₃ + 4) + c_f1 + c_f2)] :
    C_chi * (M₃ + Mρ) + 2 * (c_f1 + c_f2) * Mρ ≤ M_c) (Real.rpow_pos_of_pos hs0 (7 / 4 : ℝ)).le
  dsimp only [W, U, I_nl, fnl, L, w] at hid hchi_le hrem_le hm_nl hm_sc ⊢
  linarith only [hid, hchi_le, hrem_le, hm_nl, hm_sc, (by ring : (C_chi * (M₃ + 4)) /
    s ^ (a + 7 / 4) * I_nl + (c_f1 + c_f2) / s ^ (a + 7 / 4) * I_nl =
    (C_chi * (M₃ + 4) + (c_f1 + c_f2)) / s ^ (a + 7 / 4) * I_nl), (by ring : (C_chi * (M₃ + Mρ))
    / s ^ (7 / 4 : ℝ) + 2 * (c_f1 + c_f2) * Mρ / s ^ (7 / 4 : ℝ) =
    (C_chi * (M₃ + Mρ) + 2 * (c_f1 + c_f2) * Mρ) / s ^ (7 / 4 : ℝ))]

/-- Lemma 3.3 (`\label{2018lem31}`, `\eqref{E01}`): improved similarity-time differential
inequality for the natural weighted energy $E(w(s), s)$. -/
theorem exists_deriv_naturalEnergy_improved_le {N : ℕ} {p a : ℝ}
    (hp : IsSubcritical N p) :
    ∃ c₀ ≥ (1 : ℝ), ∃ S₂ ≥ (1 : ℝ),
      ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        ∃ M₇ > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
          max (c₀ - Real.log T) S₂ ≤ s →
          let w := similarityTransform p a T x₀ u
          DifferentiableAt ℝ (fun τ ↦ naturalEnergy p a τ (w τ)) s ∧
          deriv (fun τ ↦ naturalEnergy p a τ (w τ)) s ≤
            -(1 / 2) * (∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) +
            M₇ / s ^ (a + 7 / 4) * (∫ y, |w s y| ^ (p + 1) *
              (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a *
              gaussianWeight y) +
            M₇ / s ^ 2 * (∫ y, (w s y) ^ 2 * gaussianWeight y) +
            M₇ / s ^ (7 / 4 : ℝ) := by
  have hp1 : 1 < p := (isSubcritical_iff N p).mp hp |>.1
  have hpm : 0 < p - 1 := sub_pos.mpr hp1
  obtain ⟨c₀, hc₀, S₂, hS₂, h_corr⟩ := exists_naturalEnergy_nl_corr_le hp
  refine ⟨c₀, hc₀, S₂, hS₂, fun {T u} hu ↦ ?_⟩; obtain ⟨M_c, hM_c, hcorr⟩ := h_corr hu
  let M₇ : ℝ := max M_c ((a / (p - 1)) ^ 2 / 2 + 1)
  refine ⟨M₇, lt_of_lt_of_le hM_c (le_max_left _ _), fun x₀ {s} hs ↦ ?_⟩; intro w
  have hs0 : 0 < s := by linarith only [hS₂, le_max_right (c₀ - Real.log T) S₂, hs]
  have hsT : -Real.log T < s := by linarith only [hc₀, le_max_left (c₀ - Real.log T) S₂, hs]
  have hder := hasDerivAt_naturalEnergy hp1 x₀ hu hs0 hsT; refine ⟨hder.differentiableAt, ?_⟩
  rw [hder.deriv]; have hy := mul_integral_w_deriv_le hp1 x₀ hu hs0 hsT (a / ((p - 1) * s))
  rw [show 1 / 2 * (a / ((p - 1) * s)) ^ 2 = ((a / (p - 1)) ^ 2 / 2) / s ^ 2 by
    field_simp [hpm.ne', hs0.ne']] at hy
  have hnl_nn : 0 ≤ ∫ y, |w s y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2))
      ^ a * gaussianWeight y := integral_nonneg fun y ↦ by
    have := (log_two_add_phi_sq_pos p a s (w s y)).le; have := gaussianWeight_pos y; positivity
  have hw2_nn : 0 ≤ ∫ y, (w s y) ^ 2 * gaussianWeight y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg (w s y)) (gaussianWeight_pos y).le
  have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _ : M_c ≤ M₇)
    (Real.rpow_nonneg hs0.le (a + 7 / 4))) hnl_nn
  have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ((le_add_of_nonneg_right
    zero_le_one).trans (le_max_right _ _) : (a / (p - 1)) ^ 2 / 2 ≤ M₇) (sq_nonneg s)) hw2_nn
  have h3 := div_le_div_of_nonneg_right (le_max_left _ _ : M_c ≤ M₇)
    (Real.rpow_nonneg hs0.le (7 / 4 : ℝ))
  have hcorr_s := hcorr x₀ hs; dsimp only [w] at hy hcorr_s h1 h2 ⊢
  rw [mul_assoc ((p + 1) / (p - 1)), mul_assoc (2 * a / ((p - 1) * s))]
  linarith only [hy, hcorr_s, h1, h2, h3]

/-! ### Part 4: Theorem 1 — Lyapunov functional differential and slab inequalities -/

private lemma hasDerivAt_two_div_sqrt {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun τ : ℝ ↦ 2 / Real.sqrt τ) (-(1 / (s * Real.sqrt s))) s := by
  refine ((hasDerivAt_const_div_rpow (c := 2) (q := 1 / 2) hs).congr_of_eventuallyEq
    ((eventually_gt_nhds hs).mono fun τ hτ ↦ by rw [Real.sqrt_eq_rpow])).congr_deriv ?_
  rw [Real.rpow_add hs, Real.rpow_one, ← Real.sqrt_eq_rpow]; ring

private lemma hasDerivAt_quadraticFunctional_wdt {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    (x₀ : EuclideanSpace ℝ (Fin N)) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) {s : ℝ} (hs0 : 0 < s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    HasDerivAt (fun τ ↦ quadraticFunctional τ (w τ))
      (1 / (2 * s ^ 2) * (∫ y, (w s y) ^ 2 * gaussianWeight y) -
        1 / s * ∫ y, w s y * deriv (fun τ ↦ w τ y) s * gaussianWeight y) s := by
  intro w
  have hcoef : HasDerivAt (fun τ : ℝ ↦ -(1 / (2 * τ))) (1 / (2 * s ^ 2)) s :=
    (((hasDerivAt_id s).inv hs0.ne').const_mul (-(1 / 2 : ℝ)) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp only [Pi.inv_apply, id_eq]; ring)).congr_deriv
      (by simp only [id_eq]; field_simp [hs0.ne'])
  rw [show (fun τ ↦ quadraticFunctional τ (w τ)) =
      fun τ ↦ -(1 / (2 * τ)) * ∫ y, (w τ y) ^ 2 * gaussianWeight y from
      funext fun τ ↦ quadraticFunctional_def τ (w τ)]
  refine (hcoef.mul (hasDerivAt_integral_sq_mul_gaussianWeight hp x₀ hu hs0 hsT)).congr_deriv ?_
  field_simp [hs0.ne']; ring

private lemma lyapunovFunctional_antitoneOn {N : ℕ} {p a T θ c₀ S₃ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (x₀ : EuclideanSpace ℝ (Fin N))
    (h_mon : ∀ {r : ℝ}, max (c₀ - Real.log T) S₃ ≤ r →
      DifferentiableAt ℝ (fun τ ↦ lyapunovFunctional p a θ τ
        (similarityTransform p a T x₀ u τ)) r ∧
      deriv (fun τ ↦ lyapunovFunctional p a θ τ (similarityTransform p a T x₀ u τ)) r ≤ 0)
    {s τ : ℝ} (hs : max (c₀ - Real.log T) S₃ ≤ s) (hsτ : s ≤ τ) :
    lyapunovFunctional p a θ τ (similarityTransform p a T x₀ u τ) ≤
      lyapunovFunctional p a θ s (similarityTransform p a T x₀ u s) := by
  have hmono : MonotoneOn
      (fun t ↦ -lyapunovFunctional p a θ t (similarityTransform p a T x₀ u t)) (Icc s τ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc s τ)
      (fun r hr ↦ (h_mon (hs.trans hr.1)).1.fun_neg.continuousAt.continuousWithinAt)
      (fun r hr ↦ (h_mon (hs.trans (interior_subset hr).1)).1.fun_neg.differentiableWithinAt)
      fun r hr ↦ by
        have hr_pt := h_mon (hs.trans (interior_subset hr).1)
        rw [(hr_pt.1.hasDerivAt.fun_neg).deriv]; linarith only [hr_pt.2]
  exact neg_le_neg_iff.mp (hmono (left_mem_Icc.mpr hsτ) (right_mem_Icc.mpr hsτ) hsτ)

/-- Theorem 1 (`\label{t1}`, `\eqref{17dec1}`, `\eqref{17dec2}`, `\eqref{t1lyap}`): the
Lyapunov functional `lyapunovFunctional p a θ s (w s)` decreases along similarity trajectories
with pointwise and unit-slab dissipation bounds. -/
theorem exists_lyapunovFunctional_deriv_le {N : ℕ} {p a : ℝ}
    (hp : IsSubcritical N p) :
    ∃ c₀ ≥ (1 : ℝ), ∃ S₂ ≥ (1 : ℝ),
      ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        ∃ S₃ ≥ S₂, ∃ θ > (0 : ℝ),
          ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
            max (c₀ - Real.log T) S₃ ≤ s →
            let w := similarityTransform p a T x₀ u
            DifferentiableAt ℝ (fun τ ↦ lyapunovFunctional p a θ τ (w τ)) s ∧
            deriv (fun τ ↦ lyapunovFunctional p a θ τ (w τ)) s ≤
              -(1 / 2) * ∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y ∧
            lyapunovFunctional p a θ (s + 1) (w (s + 1)) -
              lyapunovFunctional p a θ s (w s) ≤
              -(1 / 2) * ∫ τ in Icc s (s + 1),
                ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y := by
  have hp1 : 1 < p := (isSubcritical_iff N p).mp hp |>.1
  have hpm : 0 < p - 1 := sub_pos.mpr hp1
  have hp1' : 0 < p + 1 := by linarith only [hp1]
  have hp3 : 0 < p + 3 := by linarith only [hp1]
  obtain ⟨c₀, hc₀, S₂, hS₂, h_corr⟩ := exists_naturalEnergy_nl_corr_le hp
  obtain ⟨C_J, hC_J, hJ_der⟩ := exists_deriv_quadraticFunctional_le (N := N) hp1 (a := a)
  let C_w2 : ℝ := (a / (p - 1)) ^ 2 + 1 + C_J + 1 + (p + 3) / 2
  refine ⟨c₀, hc₀, S₂, hS₂, fun {T u} hu ↦ ?_⟩
  obtain ⟨M_c, hM_c, hcorr⟩ := h_corr hu
  let M₉ : ℝ := M_c + 2 * C_J
  let S₃ : ℝ := max S₂ (max ((4 * C_w2) ^ 2) ((2 * (p + 1) * (M_c + C_J) / (p - 1)) ^ 4))
  let θ : ℝ := (4 / 3 : ℝ) * M₉ * Real.exp (p + 3) + 1
  have hS₃_ge_S₂ : S₂ ≤ S₃ := le_max_left _ _
  refine ⟨S₃, hS₃_ge_S₂, θ, by dsimp only [θ, M₉]; positivity, fun x₀ {s} hs ↦ ?_⟩; intro w
  have hpt_deriv : ∀ {r : ℝ}, max (c₀ - Real.log T) S₃ ≤ r →
      DifferentiableAt ℝ (fun τ ↦ lyapunovFunctional p a θ τ (w τ)) r ∧
      deriv (fun τ ↦ lyapunovFunctional p a θ τ (w τ)) r ≤
        -(1 / 2) * ∫ y, (deriv (fun τ ↦ w τ y) r) ^ 2 * gaussianWeight y := by
    intro r hr
    have hr_S₃ : S₃ ≤ r := (le_max_right _ _).trans hr
    have hr_S₂ : max (c₀ - Real.log T) S₂ ≤ r :=
      max_le ((le_max_left _ _).trans hr) (hS₃_ge_S₂.trans hr_S₃)
    have hr1 : 1 ≤ r := hS₂.trans (hS₃_ge_S₂.trans hr_S₃)
    have hr0 : 0 < r := by linarith only [hr1]
    have hrT : -Real.log T < r := by linarith only [hc₀, le_max_left (c₀ - Real.log T) S₃, hr]
    have hL₀ : DifferentiableAt ℝ (fun τ ↦ lyapunovBase p a τ (w τ)) r ∧
        deriv (fun τ ↦ lyapunovBase p a τ (w τ)) r ≤
          -(1 / 2) * (∫ y, (deriv (fun τ ↦ w τ y) r) ^ 2 * gaussianWeight y) +
          (p + 3) / (2 * r * Real.sqrt r) * lyapunovBase p a r (w r) +
          M₉ / r ^ (7 / 4 : ℝ) := by
      have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
      have hsq_ge1 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr hr1
      have hE_ha := hasDerivAt_naturalEnergy hp1 x₀ hu hr0 hrT
      have hJ_ha1 := hasDerivAt_quadraticFunctional_wdt hp1 x₀ hu hr0 hrT
      obtain ⟨_, hJ_le⟩ := hJ_der hu x₀ hr1 hrT
      have hL₀_ha : HasDerivAt (fun τ ↦ lyapunovBase p a τ (w τ))
          (deriv (fun τ ↦ naturalEnergy p a τ (w τ)) r +
            (2 / Real.sqrt r) * deriv (fun τ ↦ quadraticFunctional τ (w τ)) r -
            1 / (r * Real.sqrt r) * quadraticFunctional r (w r)) r :=
        ((hE_ha.differentiableAt.hasDerivAt.add ((hasDerivAt_two_div_sqrt hr0).mul
          hJ_ha1.differentiableAt.hasDerivAt)).congr_of_eventuallyEq
          ((eventually_gt_nhds hr0).mono fun τ hτ ↦
            lyapunovBase_eq_naturalEnergy_add_quadraticFunctional p a hτ (w τ))).congr_deriv
          (by ring)
      refine ⟨hL₀_ha.differentiableAt, ?_⟩; rw [hL₀_ha.deriv]
      set I_dt := ∫ y, (deriv (fun τ ↦ w τ y) r) ^ 2 * gaussianWeight y
      set I_gw := ∫ y, ‖∇ (w r) y‖ ^ 2 * gaussianWeight y
      set I_w2 := ∫ y, (w r y) ^ 2 * gaussianWeight y
      set I_wdt := ∫ y, w r y * deriv (fun τ ↦ w τ y) r * gaussianWeight y
      set I_nl := ∫ y, |w r y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a r) ^ 2 * (w r y) ^ 2)) ^ a * gaussianWeight y
      have hI_w2_nn : 0 ≤ I_w2 :=
        integral_nonneg fun y ↦ mul_nonneg (sq_nonneg (w r y)) (gaussianWeight_pos y).le
      have hI_nl_nn : 0 ≤ I_nl := integral_nonneg fun y ↦ by
        have := (log_two_add_phi_sq_pos p a r (w r y)).le
        have := gaussianWeight_pos y; positivity
      let c_dt : ℝ := a / ((p - 1) * r) - 1 / (r * Real.sqrt r)
      have hc_dt_bd : 1 / 2 * c_dt ^ 2 ≤ ((a / (p - 1)) ^ 2 + 1) / r ^ 2 := by
        have hsq : 1 / 2 * c_dt ^ 2 ≤ (a / ((p - 1) * r)) ^ 2 + (1 / (r * Real.sqrt r)) ^ 2 := by
          dsimp only [c_dt]
          nlinarith only [sq_nonneg (a / ((p - 1) * r) + 1 / (r * Real.sqrt r))]
        have h2 : (1 / (r * Real.sqrt r)) ^ 2 ≤ 1 / r ^ 2 := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hr0.le]
          exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hr0)
            (le_mul_of_one_le_right (sq_nonneg r) hr1)
        rw [add_div]; linarith only [hsq, h2, (by field_simp [hpm.ne', hr0.ne'] :
          (a / ((p - 1) * r)) ^ 2 = (a / (p - 1)) ^ 2 / r ^ 2)]
      have hyoung : c_dt * I_wdt ≤ 1 / 2 * I_dt + ((a / (p - 1)) ^ 2 + 1) / r ^ 2 * I_w2 := by
        have hy0 := mul_integral_w_deriv_le hp1 x₀ hu hr0 hrT c_dt
        dsimp only [I_dt, I_w2, I_wdt, w] at hy0 ⊢
        linarith only [hy0, mul_le_mul_of_nonneg_right hc_dt_bd hI_w2_nn]
      have hE_split : deriv (fun τ ↦ naturalEnergy p a τ (w τ)) r ≤
          -I_dt + a / ((p - 1) * r) * I_wdt + M_c / r ^ (a + 7 / 4) * I_nl +
            M_c / r ^ (7 / 4 : ℝ) := by
        rw [hE_ha.deriv]; have hE_nl := hcorr x₀ hr_S₂
        dsimp only [w, I_dt, I_wdt, I_nl] at hE_nl ⊢
        rw [mul_assoc ((p + 1) / (p - 1)), mul_assoc (2 * a / ((p - 1) * r))]
        linarith only [hE_nl]
      have hr_52 : r ^ 2 * Real.sqrt r = r ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_two, rpow_mul_sqrt hr0]; norm_num
      have hr_a32 : r ^ (a + 1) * Real.sqrt r = r ^ (a + 3 / 2 : ℝ) := by
        rw [rpow_mul_sqrt hr0, show a + 1 + 1 / 2 = a + 3 / 2 by ring]
      have hr_a52 : r ^ (a + 2) * Real.sqrt r = r ^ (a + 5 / 2 : ℝ) := by
        rw [rpow_mul_sqrt hr0, show a + 2 + 1 / 2 = a + 5 / 2 by ring]
      have hr_sq_sq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
      have hJ1 := mul_le_mul_of_nonneg_left hJ_le (by positivity : 0 ≤ 1 / Real.sqrt r)
      rw [show naturalEnergy p a r (w r) = lyapunovBase p a r (w r) + 1 / (r * Real.sqrt r) * I_w2
        by rw [lyapunovBase_def]; dsimp only [I_w2]; ring] at hJ1
      have h_J1_eq : (1 / Real.sqrt r) * ((p + 3) / (2 * r) * (lyapunovBase p a r (w r) +
            1 / (r * Real.sqrt r) * I_w2) - (p - 1) / (4 * r) * I_gw - 1 / (4 * r) * I_w2 -
            (p - 1) / (2 * (p + 1) * r ^ (a + 1)) * I_nl + C_J / r ^ (a + 2) * I_nl +
            C_J / r ^ 2 * I_w2 + C_J * Real.exp (-r)) =
          (p + 3) / (2 * r * Real.sqrt r) * lyapunovBase p a r (w r) +
            (p + 3) / (2 * r ^ 3) * I_w2 - (p - 1) / (4 * r * Real.sqrt r) * I_gw -
            1 / (4 * r * Real.sqrt r) * I_w2 - (p - 1) / (2 * (p + 1) * r ^ (a + 3 / 2)) * I_nl +
            C_J / r ^ (a + 5 / 2) * I_nl + C_J / r ^ (5 / 2 : ℝ) * I_w2 +
            C_J / Real.sqrt r * Real.exp (-r) := by
        rw [← hr_52, ← hr_a32, ← hr_a52,
          show r ^ 3 = r ^ 2 * (Real.sqrt r * Real.sqrt r) by rw [hr_sq_sq]; ring]
        field_simp [hr0.ne', hsq_pos.ne', hpm.ne', hp1'.ne',
          (Real.rpow_pos_of_pos hr0 (a + 1)).ne', (Real.rpow_pos_of_pos hr0 (a + 2)).ne']
      have h_J2_eq : (1 / Real.sqrt r) * (1 / (2 * r ^ 2) * I_w2 - 1 / r * I_wdt) -
          1 / (r * Real.sqrt r) * (-(1 / (2 * r)) * I_w2) =
          -(1 / (r * Real.sqrt r) * I_wdt) + 1 / r ^ (5 / 2 : ℝ) * I_w2 := by rw [← hr_52]; ring
      have h_gw_np : -((p - 1) / (4 * r * Real.sqrt r) * I_gw) ≤ 0 := by
        have : 0 ≤ I_gw :=
          integral_nonneg fun y ↦ mul_nonneg (sq_nonneg ‖∇ (w r) y‖) (gaussianWeight_pos y).le
        rw [neg_nonpos]; positivity
      have h_w2_le : ((a / (p - 1)) ^ 2 + 1) / r ^ 2 * I_w2 + C_J / r ^ (5 / 2 : ℝ) * I_w2 +
          1 / r ^ (5 / 2 : ℝ) * I_w2 + (p + 3) / (2 * r ^ 3) * I_w2 -
          1 / (4 * r * Real.sqrt r) * I_w2 ≤ 0 := by
        have hr_2_52 : r ^ 2 ≤ r ^ (5 / 2 : ℝ) := by
          rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
        have h3 : (p + 3) / (2 * r ^ 3) ≤ ((p + 3) / 2) / r ^ 2 := by
          rw [show (p + 3) / (2 * r ^ 3) = ((p + 3) / 2) / r ^ 3 by ring]
          exact div_le_div_of_nonneg_left (by positivity : 0 ≤ (p + 3) / 2) (sq_pos_of_pos hr0)
            (pow_le_pow_right₀ hr1 (by norm_num : 2 ≤ 3))
        have h4_le : 4 * C_w2 ≤ Real.sqrt r := by
          have hp := Real.sqrt_le_sqrt (((le_max_left _ _).trans (le_max_right _ _)).trans hr_S₃)
          rwa [Real.sqrt_sq (by dsimp only [C_w2]; positivity)] at hp
        have h_abs_c : C_w2 / r ^ 2 ≤ 1 / (4 * r * Real.sqrt r) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hr0) (by positivity)]
          calc C_w2 * (4 * r * Real.sqrt r) = (4 * C_w2) * r * Real.sqrt r := by ring
            _ ≤ Real.sqrt r * r * Real.sqrt r := by gcongr
            _ = 1 * r ^ 2 := by rw [mul_assoc, mul_comm r, ← mul_assoc, hr_sq_sq]; ring
        have h_sum_c : ((a / (p - 1)) ^ 2 + 1) / r ^ 2 + C_J / r ^ (5 / 2 : ℝ) +
            1 / r ^ (5 / 2 : ℝ) + (p + 3) / (2 * r ^ 3) ≤ C_w2 / r ^ 2 := by
          have h1 := div_le_div_of_nonneg_left hC_J.le (sq_pos_of_pos hr0) hr_2_52
          have h2 := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hr0) hr_2_52
          rw [show C_w2 / r ^ 2 = ((a / (p - 1)) ^ 2 + 1) / r ^ 2 + C_J / r ^ 2 + 1 / r ^ 2 +
            ((p + 3) / 2) / r ^ 2 by dsimp only [C_w2]; ring]; linarith only [h1, h2, h3]
        linarith only [mul_le_mul_of_nonneg_right (h_sum_c.trans h_abs_c) hI_w2_nn]
      have h_nl_le : M_c / r ^ (a + 7 / 4) * I_nl + C_J / r ^ (a + 5 / 2) * I_nl -
          (p - 1) / (2 * (p + 1) * r ^ (a + 3 / 2)) * I_nl ≤ 0 := by
        have h1 := div_le_div_of_nonneg_left hC_J.le (Real.rpow_pos_of_pos hr0 _)
          (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num : a + 7 / 4 ≤ a + 5 / 2))
        have h_s14 : 2 * (p + 1) * (M_c + C_J) / (p - 1) ≤ r ^ (1 / 4 : ℝ) := by
          have hp := Real.rpow_le_rpow (by positivity)
            (((le_max_right _ _).trans (le_max_right _ _)).trans hr_S₃)
            (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rwa [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
            show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
        have h_abs_c : (M_c + C_J) / r ^ (a + 7 / 4) ≤
            (p - 1) / (2 * (p + 1) * r ^ (a + 3 / 2)) := by
          rw [show r ^ (a + 7 / 4 : ℝ) = r ^ (a + 3 / 2 : ℝ) * r ^ (1 / 4 : ℝ) by
              rw [← Real.rpow_add hr0]; congr 1; ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hpm).mp h_s14)
            (Real.rpow_nonneg hr0.le (a + 3 / 2))]
        rw [add_div] at h_abs_c
        nlinarith only [mul_le_mul_of_nonneg_right (by linarith only [h1, h_abs_c] :
          M_c / r ^ (a + 7 / 4) + C_J / r ^ (a + 5 / 2) ≤
            (p - 1) / (2 * (p + 1) * r ^ (a + 3 / 2))) hI_nl_nn]
      have h_sc_le : M_c / r ^ (7 / 4 : ℝ) + C_J / Real.sqrt r * Real.exp (-r) ≤
          M₉ / r ^ (7 / 4 : ℝ) := by
        have hexp_74 : Real.exp (-r) ≤ 2 / r ^ (7 / 4 : ℝ) := (exp_neg_le_two_div_sq hr1).trans
          (div_le_div_of_nonneg_left zero_le_two (Real.rpow_pos_of_pos hr0 _)
            (by rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)))
        have h1 := mul_le_mul (div_le_self hC_J.le hsq_ge1) hexp_74 (Real.exp_pos (-r)).le hC_J.le
        dsimp only [M₉]; rw [add_div]
        linarith only [h1, (by ring : C_J * (2 / r ^ (7 / 4 : ℝ)) = 2 * C_J / r ^ (7 / 4 : ℝ))]
      have h_c_dt : -I_dt + a / ((p - 1) * r) * I_wdt - 1 / (r * Real.sqrt r) * I_wdt =
          -I_dt + c_dt * I_wdt := by dsimp only [c_dt]; ring
      rw [show (2 / Real.sqrt r) * deriv (fun τ ↦ quadraticFunctional τ (w τ)) r =
          (1 / Real.sqrt r) * deriv (fun τ ↦ quadraticFunctional τ (w τ)) r +
          (1 / Real.sqrt r) * (1 / (2 * r ^ 2) * I_w2 - 1 / r * I_wdt) by
            dsimp only [I_w2, I_wdt]; rw [← hJ_ha1.deriv]; ring, quadraticFunctional_def r (w r)]
      rw [h_J1_eq] at hJ1
      dsimp only [w, I_dt, I_gw, I_w2, I_wdt, I_nl] at hE_split hJ1 h_J2_eq hyoung h_gw_np
      dsimp only [w, I_dt, I_gw, I_w2, I_wdt, I_nl] at h_w2_le h_nl_le h_sc_le h_c_dt ⊢
      linarith only [hE_split, hJ1, h_J2_eq, hyoung, h_gw_np, h_w2_le, h_nl_le, h_sc_le, h_c_dt]
    obtain ⟨hL₀_diff, hL₀_le⟩ := hL₀
    have hexp_ha : HasDerivAt (fun τ ↦ Real.exp ((p + 3) / Real.sqrt τ))
        (Real.exp ((p + 3) / Real.sqrt r) * (-(p + 3) / (2 * r * Real.sqrt r))) r :=
      (((hasDerivAt_two_div_sqrt hr0).const_mul ((p + 3) / 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by ring) |>.congr_deriv (by ring)).exp
    have hθ_ha : HasDerivAt (fun τ : ℝ ↦ θ / τ ^ (3 / 4 : ℝ))
        (-(3 * θ / 4) / r ^ (7 / 4 : ℝ)) r :=
      (hasDerivAt_const_div_rpow (c := θ) (q := 3 / 4) hr0).congr_deriv
        (by rw [show (3 / 4 : ℝ) + 1 = 7 / 4 by norm_num]; ring)
    have hL_ha : HasDerivAt (fun τ ↦ lyapunovFunctional p a θ τ (w τ))
        ((Real.exp ((p + 3) / Real.sqrt r) * (-(p + 3) / (2 * r * Real.sqrt r))) *
            lyapunovBase p a r (w r) +
          Real.exp ((p + 3) / Real.sqrt r) * deriv (fun τ ↦ lyapunovBase p a τ (w τ)) r +
          -(3 * θ / 4) / r ^ (7 / 4 : ℝ)) r :=
      ((hexp_ha.mul hL₀_diff.hasDerivAt).add hθ_ha).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ lyapunovFunctional_def p a θ τ (w τ))
    refine ⟨hL_ha.differentiableAt, ?_⟩; rw [hL_ha.deriv]
    have hm1 := mul_le_mul_of_nonneg_left hL₀_le (Real.exp_pos ((p + 3) / Real.sqrt r)).le
    have hdt_nn : 0 ≤ (1 / 2 : ℝ) * ∫ y, (deriv (fun τ ↦ w τ y) r) ^ 2 * gaussianWeight y :=
      mul_nonneg (by norm_num) (integral_nonneg fun y ↦
        mul_nonneg (sq_nonneg (deriv (fun τ ↦ w τ y) r)) (gaussianWeight_pos y).le)
    have hdt_le := mul_le_mul_of_nonneg_right
      (Real.one_le_exp (by positivity : 0 ≤ (p + 3) / Real.sqrt r)) hdt_nn
    have hrem_le : Real.exp ((p + 3) / Real.sqrt r) * (M₉ / r ^ (7 / 4 : ℝ)) +
        -(3 * θ / 4) / r ^ (7 / 4 : ℝ) ≤ 0 := by
      have hm2 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (div_le_self hp3.le (Real.one_le_sqrt.mpr hr1))) (by dsimp only [M₉]; positivity : 0 ≤ M₉)
      have hdiv := div_nonpos_of_nonpos_of_nonneg (by dsimp only [θ]; linarith only [hm2] :
        M₉ * Real.exp ((p + 3) / Real.sqrt r) - 3 * θ / 4 ≤ 0)
        (Real.rpow_nonneg hr0.le (7 / 4 : ℝ))
      linarith only [hdiv, (by ring : Real.exp ((p + 3) / Real.sqrt r) * (M₉ / r ^ (7 / 4 : ℝ)) +
        -(3 * θ / 4) / r ^ (7 / 4 : ℝ) =
        (M₉ * Real.exp ((p + 3) / Real.sqrt r) - 3 * θ / 4) / r ^ (7 / 4 : ℝ))]
    dsimp only [w] at hm1 hdt_le ⊢
    linarith only [hm1, hdt_le, hrem_le, (by ring : Real.exp ((p + 3) / Real.sqrt r) *
        (-(1 / 2) * ∫ y, (deriv (fun τ ↦ w τ y) r) ^ 2 * gaussianWeight y) =
      -(Real.exp ((p + 3) / Real.sqrt r) *
        ((1 / 2) * ∫ y, (deriv (fun τ ↦ w τ y) r) ^ 2 * gaussianWeight y))),
      (by ring : (Real.exp ((p + 3) / Real.sqrt r) * (-(p + 3) / (2 * r * Real.sqrt r))) *
        lyapunovBase p a r (w r) + Real.exp ((p + 3) / Real.sqrt r) *
        ((p + 3) / (2 * r * Real.sqrt r) * lyapunovBase p a r (w r)) = 0)]
  obtain ⟨hL_diff, hL_deriv⟩ := hpt_deriv hs; refine ⟨hL_diff, hL_deriv, ?_⟩
  have hs0 : 0 < s := by
    linarith only [hS₂, hS₃_ge_S₂, le_max_right (c₀ - Real.log T) S₃, hs]
  have hsT : -Real.log T < s := by linarith only [hc₀, le_max_left (c₀ - Real.log T) S₃, hs]
  have hs_le : s ≤ s + 1 := le_add_of_nonneg_right zero_le_one
  let D : ℝ → ℝ := fun τ ↦ (1 / 2) * ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y
  have hD_cont : ContinuousOn D (Icc s (s + 1)) := continuousOn_const.mul
    (continuousOn_integral_deriv_w_sq_gaussianWeight hp1 x₀ hu hs0 hsT hs_le)
  have hP_ha : ∀ τ ∈ interior (Icc s (s + 1)), HasDerivAt (fun t ↦ ∫ r in s..t, D r) (D τ) τ := by
    intro τ hτ; rw [interior_Icc] at hτ
    exact intervalIntegral.integral_hasDerivAt_right ((hD_cont.mono (by
      rw [uIcc_of_le hτ.1.le]; exact Icc_subset_Icc_right hτ.2.le)).intervalIntegrable)
      ((hD_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
        (μ := volume) isOpen_Ioo τ hτ)
      (hD_cont.continuousAt (Icc_mem_nhds hτ.1 hτ.2))
  have hF_mono : MonotoneOn (fun τ ↦ -lyapunovFunctional p a θ τ (w τ) - ∫ r in s..τ, D r)
      (Icc s (s + 1)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc s (s + 1)) (ContinuousOn.sub (fun τ hτ ↦
      (hpt_deriv (hs.trans hτ.1)).1.neg.continuousAt.continuousWithinAt) (by
        simpa [uIcc_of_le hs_le] using intervalIntegral.continuousOn_primitive_interval
          (a := s) (b := s + 1) (by simpa [uIcc_of_le hs_le] using
            hD_cont.integrableOn_Icc (μ := volume))))
      (fun τ hτ ↦ ((hpt_deriv (hs.trans (interior_subset hτ).1)).1.neg.fun_sub
        (hP_ha τ hτ).differentiableAt).differentiableWithinAt) fun τ hτ ↦ by
        have h_pt := hpt_deriv (hs.trans (interior_subset hτ).1)
        rw [(h_pt.1.hasDerivAt.fun_neg.fun_sub (hP_ha τ hτ)).deriv]
        dsimp only [D]; linarith only [h_pt.2]
  have hFs := hF_mono (left_mem_Icc.mpr hs_le) (right_mem_Icc.mpr hs_le) hs_le
  dsimp only at hFs
  rw [intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_of_le hs_le,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc] at hFs
  dsimp only [D] at hFs; rw [integral_const_mul] at hFs; linarith only [hFs]

/-! ### Part 5: Repaired Lemma 3.4 — Universal lower bound on $L$ (`\label{L19}`) -/

private lemma lyapunovBase_split {N : ℕ} {p a T τ : ℝ} (hp : 1 < p)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (x₀ : EuclideanSpace ℝ (Fin N)) (hτ0 : 0 < τ) (hτT : -Real.log T < τ) :
    let w := similarityTransform p a T x₀ u
    let W := Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1))
    lyapunovBase p a τ (w τ) =
      1 / 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
      (1 / (2 * (p - 1)) - 1 / (τ * Real.sqrt τ)) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) -
      1 / (p + 1) * τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) -
      W * ∫ y, (potential p a (scalingPhi p a τ * w τ y) -
        scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
        gaussianWeight y := by
  intro w W; have hp1 : 0 < p + 1 := by linarith only [hp]
  have ht1 := (integrable_grad_w_sq_gaussianWeight hp x₀ hu hτ0 hτT).const_mul (1 / 2 : ℝ)
  have ht2 := (integrable_w_sq_gaussianWeight hp x₀ hu hτ0 hτT).const_mul (1 / (2 * (p - 1)))
  have ht3 := (integrable_scaled_log_nonlinearity_gaussianWeight hp x₀ hu hτ0 hτT).const_mul
    (1 / (p + 1) * τ ^ (-a))
  have ht4 := (integrable_potential_sub_nonlinearity_gaussianWeight hp x₀ hu hτ0 hτT).const_mul W
  have h12 : Integrable (fun y ↦ 1 / 2 * (‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
      1 / (2 * (p - 1)) * ((w τ y) ^ 2 * gaussianWeight y)) volume := ht1.add ht2
  have h123 : Integrable (fun y ↦ (1 / 2 * (‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
      1 / (2 * (p - 1)) * ((w τ y) ^ 2 * gaussianWeight y)) - (1 / (p + 1) * τ ^ (-a)) *
      (|w τ y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a *
        gaussianWeight y)) volume := h12.sub ht3
  have hpt : ∀ y, (1 / 2 * ‖∇ (w τ) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w τ y) ^ 2 -
      W * potential p a (scalingPhi p a τ * w τ y)) * gaussianWeight y =
      ((1 / 2 * (‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
        1 / (2 * (p - 1)) * ((w τ y) ^ 2 * gaussianWeight y)) - (1 / (p + 1) * τ ^ (-a)) *
        (|w τ y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a *
          gaussianWeight y)) - W * ((potential p a (scalingPhi p a τ * w τ y) -
        scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
        gaussianWeight y) := fun y ↦ by
    have hsc := scaling_nonlinearity_identity hp a hτ0 (w τ y)
    rw [show Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1)) = W from rfl] at hsc
    rw [show (1 / (p + 1) * τ ^ (-a)) * (|w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) =
        1 / (p + 1) * (τ ^ (-a) * |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a) * gaussianWeight y by ring,
      ← hsc]
    field_simp [hp1.ne']; ring
  dsimp only [w] at ht1 ht2 ht3 ht4 h12 h123 hpt ⊢
  rw [lyapunovBase_def, naturalEnergy_def, integral_congr_ae (ae_of_all _ hpt),
    integral_sub h123 ht4, integral_sub h12 ht3, integral_add ht1 ht2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]; ring

/-- Repaired Lemma 3.4 (`\label{L19}`, `\eqref{posi1}`): any non-increasing Lyapunov functional
`lyapunovFunctional p a θ s (w s)` with `θ ≥ 0` satisfies the universal lower bound `-M₁₀ ≤ L`
above `max (c₀ - Real.log T) (max S₃ S_ode)`, where `M₁₀` and `S_ode` depend only on
`(N, p, a)`. -/
theorem exists_lyapunovFunctional_lower_bound_of_nonincreasing {N : ℕ} {p a : ℝ} (hp : 1 < p) :
    ∃ M₁₀ > (0 : ℝ), ∃ S_ode ≥ (1 : ℝ),
      ∀ {T c₀ S₃ θ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        1 ≤ c₀ → 1 ≤ S₃ → 0 ≤ θ →
        IsSemilinearHeatBlowUpSol N p a T u →
        ∀ (x₀ : EuclideanSpace ℝ (Fin N)),
          let w := similarityTransform p a T x₀ u
          (∀ {s : ℝ}, max (c₀ - Real.log T) S₃ ≤ s →
            DifferentiableAt ℝ (fun τ ↦ lyapunovFunctional p a θ τ (w τ)) s ∧
            deriv (fun τ ↦ lyapunovFunctional p a θ τ (w τ)) s ≤ 0) →
          ∀ {s : ℝ}, max (c₀ - Real.log T) (max S₃ S_ode) ≤ s →
            -M₁₀ ≤ lyapunovFunctional p a θ s (w s) := by
  have hpm : 0 < p - 1 := sub_pos.mpr hp; have hp1 : 0 < p + 1 := by linarith only [hp]
  let m : ℝ := (p + 3) / 2; let q : ℝ := (p + 3) / 4
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  obtain ⟨C_sub, hC_sub, hsub_bd⟩ := exists_scaled_potential_sub_main_bound hp a
  obtain ⟨C_lh, hC_lh, hlh_bd⟩ := exists_scaled_log_nonlinearity_lower_half hp a
  let Mwt : ℝ := ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y
  have hMwt_pos : 0 < Mwt := integral_gaussianWeight_pos
  let Mρ : ℝ := max 1 Mwt; have hMρ_bd : Mwt ≤ Mρ := le_max_right 1 Mwt
  let c_ode : ℝ := (p - 1) / (4 * (p + 1)) * C_lh * Mwt ^ (1 - q)
  let C_const : ℝ := (p + 3) / 2 * C_sub * Mρ + (p - 1) / (4 * (p + 1)) * C_lh * Mρ + 1
  let S_ode : ℝ := max 1 (max (8 * (|a| / (p - 1) + (p + 3) / 2) + 1)
    (4 * (p + 1) * ((p + 3) / 2) * C_sub / (p - 1) + 1))
  let M₁₀ : ℝ := Real.exp (p + 3) * (C_const + 1) / m + 1
  have hS_ode_ge1 : 1 ≤ S_ode := le_max_left _ _
  have hM₁₀_pos : 0 < M₁₀ := by dsimp only [M₁₀, C_const, Mρ]; positivity
  obtain ⟨T_star, _, hblow⟩ := exists_blowUp_horizon_of_superlinear_ode
    (c := 2 * c_ode) (q := q) (by dsimp only [c_ode]; positivity) (by dsimp only [q]; linarith)
  refine ⟨M₁₀, hM₁₀_pos, S_ode, hS_ode_ge1, fun {T c₀ S₃ θ u} hc₀ hS₃ hθ hu x₀ ↦ ?_⟩
  intro w h_mon s₀ hs₀; by_contra hlt; push Not at hlt
  let I : ℝ → ℝ := fun τ ↦ ∫ y, (w τ y) ^ 2 * gaussianWeight y
  let I' : ℝ → ℝ := fun τ ↦ 2 * ∫ y, w τ y * deriv (fun r ↦ w r y) τ * gaussianWeight y
  have hs₀_S₃ : max (c₀ - Real.log T) S₃ ≤ s₀ :=
    max_le ((le_max_left _ _).trans hs₀) ((le_max_left _ _).trans ((le_max_right _ _).trans hs₀))
  have hI_nn : ∀ τ ∈ Icc s₀ (s₀ + T_star), 0 ≤ I τ := fun _ _ ↦
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
  have hI_der : ∀ τ ∈ Icc s₀ (s₀ + T_star), HasDerivAt I (I' τ) τ := fun τ hτ ↦
    hasDerivAt_integral_sq_mul_gaussianWeight hp x₀ hu
      (by linarith only [hS₃, le_max_right (c₀ - Real.log T) S₃, hs₀_S₃, hτ.1])
      (by linarith only [hc₀, le_max_left (c₀ - Real.log T) S₃, hs₀_S₃, hτ.1])
  have hode : ∀ τ ∈ Icc s₀ (s₀ + T_star), 1 + (2 * c_ode) * (I τ) ^ q ≤ I' τ := fun τ hτ ↦ by
    have hτ_Sode : S_ode ≤ τ :=
      ((le_max_right S₃ S_ode).trans ((le_max_right _ _).trans hs₀)).trans hτ.1
    have hτ1 : 1 ≤ τ := hS_ode_ge1.trans hτ_Sode; have hτ0 : 0 < τ := by linarith only [hτ1]
    have hτT : -Real.log T < τ := by
      linarith only [hc₀, le_max_left (c₀ - Real.log T) S₃, hs₀_S₃.trans hτ.1]
    have hτ_w2 : 8 * (|a| / (p - 1) + (p + 3) / 2) + 1 ≤ τ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hτ_Sode
    have hτ_nl : 4 * (p + 1) * ((p + 3) / 2) * C_sub / (p - 1) + 1 ≤ τ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hτ_Sode
    have hL_le := lyapunovFunctional_antitoneOn x₀ (fun {r} hr ↦ h_mon hr) hs₀_S₃ hτ.1
    have hL₀_le : m * lyapunovBase p a τ (w τ) ≤ -(C_const + 1) := by
      have hL_neg : Real.exp ((p + 3) / Real.sqrt τ) * lyapunovBase p a τ (w τ) < -M₁₀ := by
        have hθ_nn : 0 ≤ θ / τ ^ (3 / 4 : ℝ) := div_nonneg hθ (Real.rpow_nonneg hτ0.le _)
        rw [lyapunovFunctional_def] at hL_le; linarith only [hL_le, hlt, hθ_nn]
      have hL₀_neg : lyapunovBase p a τ (w τ) ≤ 0 := le_of_not_gt fun hpos ↦ by
        linarith only [mul_nonneg (Real.exp_pos ((p + 3) / Real.sqrt τ)).le hpos.le,
          hL_neg, hM₁₀_pos]
      have hexp_le := Real.exp_le_exp.mpr
        (div_le_self (by linarith only [hp] : 0 ≤ p + 3) (Real.one_le_sqrt.mpr hτ1))
      have h1 : Real.exp (p + 3) * lyapunovBase p a τ (w τ) ≤
          Real.exp (p + 3) * (-(C_const + 1) / m) := by
        have hM : Real.exp (p + 3) * (C_const + 1) / m ≤ M₁₀ := by dsimp only [M₁₀]; linarith only
        linarith only [mul_le_mul_of_nonpos_right hexp_le hL₀_neg, hL_neg, hM, (by ring :
          Real.exp (p + 3) * (-(C_const + 1) / m) = -(Real.exp (p + 3) * (C_const + 1) / m))]
      exact (mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ (Real.exp_pos (p + 3))).mp h1)
        hm_pos.le).trans_eq (by field_simp [hm_pos.ne'])
    have h_low : c_ode * (∫ y, (w τ y) ^ 2 * gaussianWeight y) ^ q - C_const ≤
        (∫ y, w τ y * deriv (fun r ↦ w r y) τ * gaussianWeight y) +
          m * lyapunovBase p a τ (w τ) := by
      let W : ℝ := Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1))
      have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
      have hint_nl := integrable_scaled_log_nonlinearity_gaussianWeight hp x₀ hu hτ0 hτT
      have hint_rem := integrable_potential_sub_nonlinearity_gaussianWeight hp x₀ hu hτ0 hτT
      set I_gw := ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y
      set I_w2 := ∫ y, (w τ y) ^ 2 * gaussianWeight y
      set I_nl := ∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y
      set I_rem := ∫ y, (potential p a (scalingPhi p a τ * w τ y) -
        scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
        gaussianWeight y
      have halg : (∫ y, w τ y * deriv (fun r ↦ w r y) τ * gaussianWeight y) +
            m * lyapunovBase p a τ (w τ) =
          (p - 1) / 4 * I_gw + (1 / 4 + a / ((p - 1) * τ) - m / (τ * Real.sqrt τ)) * I_w2 +
          (p - 1) / (2 * (p + 1)) * (τ ^ (-a) * I_nl) - m * W * I_rem := by
        rw [integral_mul_deriv_similarityTransform_gaussianWeight_eq hp x₀ hu hτ0 hτT,
          lyapunovBase_split hp hu x₀ hτ0 hτT]
        dsimp only [m, W, I_gw, I_w2, I_nl, I_rem]
        field_simp [hpm.ne', hp1.ne', hτ0.ne', (Real.sqrt_pos.mpr hτ0).ne']; ring
      have h_gw_nn : 0 ≤ (p - 1) / 4 * I_gw := mul_nonneg (by positivity)
        (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg ‖∇ (w τ) y‖) (gaussianWeight_pos y).le)
      have h_w2_nn : 0 ≤ (1 / 4 + a / ((p - 1) * τ) - m / (τ * Real.sqrt τ)) * I_w2 := by
        have h1 : |a / ((p - 1) * τ)| = (|a| / (p - 1)) / τ := by
          rw [abs_div, abs_mul, abs_of_pos hpm, abs_of_pos hτ0, div_div]
        have h2 : m / (τ * Real.sqrt τ) ≤ m / τ := div_le_div_of_nonneg_left hm_pos.le hτ0
          (le_mul_of_one_le_right hτ0.le (Real.one_le_sqrt.mpr hτ1))
        have h3 : (|a| / (p - 1) + m) / τ ≤ 1 / 8 := by
          rw [div_le_iff₀ hτ0]; dsimp only [m] at hτ_w2 ⊢; linarith only [hτ_w2]
        rw [add_div] at h3
        exact mul_nonneg (by linarith only [(abs_le.mp h1.le).1, h2, h3])
          (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg (w τ y)) (gaussianWeight_pos y).le)
      have hrem_bd : m * W * I_rem ≤
          (p - 1) / (4 * (p + 1)) * (τ ^ (-a) * I_nl) + m * C_sub * Mρ := by
        have hτ_le_nl : m * C_sub / τ ≤ (p - 1) / (4 * (p + 1)) := by
          rw [div_le_iff₀ hτ0, show (p - 1) / (4 * (p + 1)) * τ = τ * (p - 1) / (4 * (p + 1)) by
            ring, le_div_iff₀ (by positivity : 0 < 4 * (p + 1))]
          have hmul := (div_le_iff₀ hpm).mp (le_trans (le_add_of_nonneg_right zero_le_one) hτ_nl)
          dsimp only [m]; linarith only [hmul]
        have hmono : m * W * I_rem ≤ (p - 1) / (4 * (p + 1)) * (τ ^ (-a) * I_nl) +
            (m * C_sub * Real.exp (-τ)) * Mwt := by
          dsimp only [I_rem, I_nl, Mwt]
          rw [← integral_const_mul (μ := volume) (m * W), ← mul_assoc ((p - 1) / (4 * (p + 1))),
            ← integral_const_mul (μ := volume) ((p - 1) / (4 * (p + 1)) * τ ^ (-a)),
            ← integral_const_mul (μ := volume) (m * C_sub * Real.exp (-τ)),
            ← integral_add (hint_nl.const_mul _) (integrable_gaussianWeight.const_mul _)]
          refine integral_mono (hint_rem.const_mul _)
            ((hint_nl.const_mul _).add (integrable_gaussianWeight.const_mul _)) fun y ↦ ?_
          let rem_y : ℝ := potential p a (scalingPhi p a τ * w τ y) -
            scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)
          let nl_y : ℝ := |w τ y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a
          have h2 := mul_le_mul_of_nonneg_left (hsub_bd τ hτ1 (w τ y)) hm_pos.le
          have hc_nl : m * C_sub / τ ^ (a + 1) * nl_y ≤
              (p - 1) / (4 * (p + 1)) * τ ^ (-a) * nl_y := by
            rw [show m * C_sub / τ ^ (a + 1) = (m * C_sub / τ) * τ ^ (-a) by
              rw [Real.rpow_add hτ0, Real.rpow_one, Real.rpow_neg hτ0.le]; field_simp [hτ0.ne']]
            have := (log_two_add_phi_sq_pos p a τ (w τ y)).le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ_le_nl
              (Real.rpow_nonneg hτ0.le (-a))) (by positivity : 0 ≤ nl_y)
          have h_abs := mul_le_mul_of_nonneg_left (le_abs_self rem_y) (mul_nonneg hm_pos.le hW_nn)
          have h_in : m * W * rem_y ≤
              (p - 1) / (4 * (p + 1)) * τ ^ (-a) * nl_y + m * C_sub * Real.exp (-τ) := by
            dsimp only [nl_y, rem_y, W] at h2 hc_nl h_abs ⊢
            linarith only [h_abs, h2, hc_nl, (by ring : m * (C_sub * Real.exp (-τ) + C_sub /
              τ ^ (a + 1) * (|w τ y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a τ) ^ 2 *
                (w τ y) ^ 2)) ^ a)) = m * C_sub * Real.exp (-τ) + m * C_sub / τ ^ (a + 1) *
              (|w τ y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a))]
          have h_in2 := mul_le_mul_of_nonneg_right h_in (gaussianWeight_pos y).le
          dsimp only [rem_y, nl_y, Pi.add_apply, w] at h_in2 ⊢
          rw [← mul_assoc (m * W)]; exact h_in2.trans_eq (by ring)
        have h1 := mul_le_mul hMρ_bd (Real.exp_le_one_iff.mpr (by linarith only [hτ0]))
          (Real.exp_pos (-τ)).le (hMwt_pos.le.trans hMρ_bd)
        linarith only [hmono, mul_le_mul_of_nonneg_left h1 (mul_nonneg hm_pos.le hC_sub.le)]
      have hq_nn : (0 : ℝ) ≤ (p + 3) / 2 := by positivity
      have hint_half : Integrable (fun y ↦ |w τ y| ^ ((p + 3) / 2) * gaussianWeight y) := by
        obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hτ0 hτT le_rfl
        exact integrable_mul_gaussianWeight_of_bdd
          ((contDiff_three_similarityTransform hp x₀ hu hτT).continuous.abs.rpow_const
            fun _ ↦ Or.inr hq_nn).aestronglyMeasurable (Real.rpow_nonneg hB.le _) fun y ↦ by
            rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            exact Real.rpow_le_rpow (abs_nonneg _) ((hsub x₀).1 τ ⟨le_rfl, le_rfl⟩ y).1 hq_nn
      have hnl_lh : C_lh * (∫ y, |w τ y| ^ ((p + 3) / 2) * gaussianWeight y) - C_lh * Mρ ≤
          τ ^ (-a) * I_nl := by
        have hmono_lh := integral_mono
          ((hint_half.const_mul C_lh).sub (integrable_gaussianWeight.const_mul C_lh))
          (hint_nl.const_mul (τ ^ (-a))) fun y ↦ by
            have h1 := mul_le_mul_of_nonneg_right (hlh_bd τ hτ1 (w τ y)) (gaussianWeight_pos y).le
            dsimp only [Pi.sub_apply]; nlinarith only [h1, gaussianWeight_pos y, hC_lh]
        dsimp only [Pi.sub_apply] at hmono_lh
        rw [integral_sub (hint_half.const_mul C_lh) (integrable_gaussianWeight.const_mul C_lh),
          integral_const_mul, integral_const_mul, integral_const_mul] at hmono_lh
        dsimp only [I_nl, Mwt] at hmono_lh ⊢
        linarith only [mul_le_mul_of_nonneg_left hMρ_bd hC_lh.le, hmono_lh]
      have hjensen : Mwt ^ (1 - q) * I_w2 ^ q ≤
          ∫ y, |w τ y| ^ ((p + 3) / 2) * gaussianWeight y := by
        have hrhs : (fun y ↦ ((w τ y) ^ 2) ^ q * gaussianWeight y) =
            fun y ↦ |w τ y| ^ ((p + 3) / 2) * gaussianWeight y := funext fun y ↦ by
          rw [← sq_abs, ← Real.rpow_natCast |w τ y| 2, ← Real.rpow_mul (abs_nonneg _),
            show ((2 : ℕ) : ℝ) * q = (p + 3) / 2 by dsimp only [q]; push_cast; ring]
        simpa only [hrhs] using rpow_integral_mul_le_integral_rpow_mul (q := q)
          (by dsimp only [q]; linarith only [hp]) (wt := gaussianWeight)
          (f := fun y ↦ (w τ y) ^ 2) (fun y ↦ (gaussianWeight_pos y).le) (fun y ↦ sq_nonneg _)
          hMwt_pos integrable_gaussianWeight (integrable_w_sq_gaussianWeight hp x₀ hu hτ0 hτT)
          (hrhs ▸ hint_half)
      have h_nl_half : (p - 1) / (2 * (p + 1)) * (τ ^ (-a) * I_nl) =
          (p - 1) / (4 * (p + 1)) * (τ ^ (-a) * I_nl) +
          (p - 1) / (4 * (p + 1)) * (τ ^ (-a) * I_nl) := by field_simp [hp1.ne']; ring
      have h_low1 := mul_le_mul_of_nonneg_left (hnl_lh.trans' (sub_le_sub_right
        (mul_le_mul_of_nonneg_left hjensen hC_lh.le) (C_lh * Mρ)))
        (by positivity : 0 ≤ (p - 1) / (4 * (p + 1)))
      rw [halg, h_nl_half]; dsimp only [c_ode, C_const, m, q, I_w2] at hrem_bd h_low1 ⊢
      nlinarith only [h_gw_nn, h_w2_nn, hrem_bd, h_low1]
    have h_I'_eq : 2 * (∫ y, w τ y * deriv (fun r ↦ w r y) τ * gaussianWeight y) = I' τ := rfl
    dsimp only [I, w] at h_low hL₀_le ⊢; linarith only [h_low, hL₀_le, h_I'_eq]
  exact hblow hI_nn hI_der hode

/-- Repaired Lemma 3.4 (`\label{L19}`, `\eqref{posi1}`): combines Theorem 1 with the universal
lower bound `-M₁₀ ≤ lyapunovFunctional p a θ s (w s)`, with `c₀, S₂, M₁₀` depending strictly on
`(N, p, a)`. -/
theorem exists_lyapunovFunctional_lower_bound {N : ℕ} {p a : ℝ}
    (hp : IsSubcritical N p) :
    ∃ c₀ ≥ (1 : ℝ), ∃ S₂ ≥ (1 : ℝ), ∃ M₁₀ > (0 : ℝ),
      ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        ∃ S₄ ≥ S₂, ∃ θ > (0 : ℝ),
          ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
            max (c₀ - Real.log T) S₄ ≤ s →
            let w := similarityTransform p a T x₀ u
            DifferentiableAt ℝ (fun τ ↦ lyapunovFunctional p a θ τ (w τ)) s ∧
            deriv (fun τ ↦ lyapunovFunctional p a θ τ (w τ)) s ≤
              -(1 / 2) * ∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y ∧
            lyapunovFunctional p a θ (s + 1) (w (s + 1)) -
              lyapunovFunctional p a θ s (w s) ≤
              -(1 / 2) * ∫ τ in Icc s (s + 1),
                ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y ∧
            -M₁₀ ≤ lyapunovFunctional p a θ s (w s) := by
  have hp1 : 1 < p := (isSubcritical_iff N p).mp hp |>.1
  obtain ⟨c₀, hc₀, S₂, hS₂, h_deriv⟩ := exists_lyapunovFunctional_deriv_le (a := a) hp
  obtain ⟨M₁₀, hM₁₀, S_ode, _, h_low⟩ :=
    exists_lyapunovFunctional_lower_bound_of_nonincreasing (N := N) (a := a) hp1
  refine ⟨c₀, hc₀, S₂, hS₂, M₁₀, hM₁₀, fun {T u} hu ↦ ?_⟩
  obtain ⟨S₃, hS₃, θ, hθ, h_pt⟩ := h_deriv hu
  refine ⟨max S₃ S_ode, hS₃.trans (le_max_left _ _), θ, hθ, fun x₀ {s} hs ↦ ?_⟩
  obtain ⟨hdiff, hder, hslab⟩ := h_pt x₀ (max_le ((le_max_left _ _).trans hs)
    ((le_max_left _ _).trans ((le_max_right _ _).trans hs)))
  refine ⟨hdiff, hder, hslab, h_low hc₀ (hS₂.trans hS₃) hθ.le hu x₀ (fun {r} hr ↦ ?_) hs⟩
  obtain ⟨hr_diff, hr_der, _⟩ := h_pt x₀ hr
  have hint_nn : 0 ≤ (1 / 2 : ℝ) *
      ∫ y, (deriv (fun τ ↦ similarityTransform p a T x₀ u τ y) r) ^ 2 * gaussianWeight y :=
    mul_nonneg (by norm_num) (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg
      (deriv (fun τ ↦ similarityTransform p a T x₀ u τ y) r)) (gaussianWeight_pos y).le)
  exact ⟨hr_diff, by linarith only [hr_der, hint_nn]⟩

end Papers.arxiv_2102_00768

end
