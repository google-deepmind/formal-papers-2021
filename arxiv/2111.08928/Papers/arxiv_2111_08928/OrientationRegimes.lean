module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Akrout, Volodymyr Shyianov, Faouzi
   Bellili, Amine Mezghani, Robert W. Heath, "Achievable Rate of Near-Field Communications Based
   on Physically Consistent Models", arXiv:2111.08928 (v2), https://arxiv.org/abs/2111.08928.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08928.ChuAntennaCircuit
public import Papers.arxiv_2111_08928.NoisyTwoPortModel
public import Papers.arxiv_2111_08928.MutualImpedance
public import Papers.arxiv_2111_08928.AchievableRate
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Colinear and Parallel Orientation Regimes, Crossing Threshold, and Far-Field Consistency

This module formalizes Section VI of *Achievable Rate of Near-Field Communications Based on
Physically Consistent Models* (`arXiv:2111.08928v2`) under standard Lean axioms.

We formalize the non-overlapping Chu sphere condition, the colinear ($\beta = 0, \gamma = \pi$)
and parallel ($\beta = \pi/2, \gamma = 3\pi/2$) dipole orientation configurations, closed-form
squared magnitudes of their coupling factors, the exact analytical crossing threshold
$k_0 d = \sqrt{(5 + \sqrt{37})/2}$ ($d / \lambda \in (0.37, 0.38)$), exact algebraic consistency
between the parallel near-field mutual impedance and the Friis far-field mutual impedance for
equatorial Chu dipole gains $G_{\mathrm{T}} = G_{\mathrm{R}} = 3/2$, concrete intended-domain
non-vacuity on the $25\,\mathrm{GHz}$ millimeter-wave benchmark parameters, and an unconditional
$25\,\mathrm{GHz}$ far-field Chu passband instantiation of `exists_waterFilling_ge_uniformPassband`.

## Main declarations

* `Papers.arxiv_2111_08928.IsNonOverlappingChuSpheres`,
  `Papers.arxiv_2111_08928.isNonOverlappingChuSpheres_iff`: non-overlapping Chu sphere condition
  $a_{\mathrm{T}} + a_{\mathrm{R}} \le d$.
* `Papers.arxiv_2111_08928.colinearAngularFactor`,
  `Papers.arxiv_2111_08928.parallelAngularFactor`,
  `Papers.arxiv_2111_08928.chuColinearMutualImpedance`,
  `Papers.arxiv_2111_08928.chuParallelMutualImpedance`: colinear and parallel angular factors and
  near-field Chu mutual impedances, with closed-form squared magnitudes
  (`norm_sq_colinearAngularFactor`, `norm_sq_parallelAngularFactor`).
* `Papers.arxiv_2111_08928.nearFieldCrossingWavenumberDistance`,
  `Papers.arxiv_2111_08928.nearFieldCrossingElectricalDistance`,
  `Papers.arxiv_2111_08928.norm_sq_colinear_gt_parallel_iff`,
  `Papers.arxiv_2111_08928.norm_sq_chuColinear_gt_chuParallel_iff`,
  `Papers.arxiv_2111_08928.nearFieldCrossingElectricalDistance_bounds`: exact analytical
  colinear-to-parallel crossing threshold and enclosure $d / \lambda \in (0.37, 0.38)$.
* `Papers.arxiv_2111_08928.norm_sq_chuParallelMutualImpedance_eq_farField`: exact near-field to
  far-field consistency identity for equatorial Chu dipole gains $G_{\mathrm{T}} = G_{\mathrm{R}} =
  3/2$.
* `Papers.arxiv_2111_08928.section6_benchmark_nonvacuity`,
  `Papers.arxiv_2111_08928.section6_benchmark_waterFilling_nonvacuity`: concrete millimeter-wave
  intended-domain non-vacuity, strict positivity check ($f_{\mathrm{c}} = 25\,\mathrm{GHz}$), and
  existence of a budget-achieving water-filling threshold dominating uniform passband allocation.

## Source correspondence

* Section VI (``, ``,
  ``, ``, ``,
  ``, ``, ``,
  Figs. 7–13, lines 688–916): `IsNonOverlappingChuSpheres`, `colinearAngularFactor`,
  `parallelAngularFactor`, `chuColinearMutualImpedance`, `chuParallelMutualImpedance`,
  `norm_sq_colinearAngularFactor`, `norm_sq_parallelAngularFactor`,
  `nearFieldCrossingWavenumberDistance`, `nearFieldCrossingElectricalDistance`,
  `norm_sq_colinear_gt_parallel_iff`, `norm_sq_colinear_eq_parallel_iff`,
  `norm_sq_colinear_lt_parallel_iff`, `norm_sq_chuColinear_gt_chuParallel_iff`,
  `nearFieldCrossingElectricalDistance_bounds`,
  `norm_sq_chuParallelMutualImpedance_eq_farField`, `section6_benchmark_nonvacuity`,
  `section6_benchmark_waterFilling_nonvacuity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_08928

/-! ### Section VI: Colinear and Parallel Configurations, Crossing Threshold, and Far-Field Limit -/

/-- Non-overlapping Chu sphere condition $a_{\mathrm{T}} + a_{\mathrm{R}} \le d$ ensuring that the
transmit and receive spheres of radii $a_{\mathrm{T}}$ and $a_{\mathrm{R}}$ separated by distance
$d$ do not intersect in the near-field region. -/
def IsNonOverlappingChuSpheres (a_T a_R d : ℝ) : Prop :=
  a_T + a_R ≤ d

/-- Unfolding lemma for `IsNonOverlappingChuSpheres`. -/
theorem isNonOverlappingChuSpheres_def (a_T a_R d : ℝ) :
    IsNonOverlappingChuSpheres a_T a_R d = (a_T + a_R ≤ d) := by
  rfl

@[simp, grind =]
theorem isNonOverlappingChuSpheres_iff (a_T a_R d : ℝ) :
    IsNonOverlappingChuSpheres a_T a_R d ↔ a_T + a_R ≤ d := by
  rfl

/-- Near-field angular coupling factor specialized to the colinear dipole orientation
$(\beta, \gamma) = (0, \pi)$. -/
noncomputable def colinearAngularFactor (k₀ d : ℝ) : ℂ :=
  nearFieldAngularFactor k₀ d 0 Real.pi

/-- Unfolding lemma for `colinearAngularFactor`. -/
theorem colinearAngularFactor_def (k₀ d : ℝ) :
    colinearAngularFactor k₀ d = nearFieldAngularFactor k₀ d 0 Real.pi := by
  rfl

/-- Near-field angular coupling factor specialized to the parallel dipole orientation
$(\beta, \gamma) = (\pi / 2, 3 \pi / 2)$. -/
noncomputable def parallelAngularFactor (k₀ d : ℝ) : ℂ :=
  nearFieldAngularFactor k₀ d (Real.pi / 2) (3 * Real.pi / 2)

/-- Unfolding lemma for `parallelAngularFactor`. -/
theorem parallelAngularFactor_def (k₀ d : ℝ) :
    parallelAngularFactor k₀ d =
      nearFieldAngularFactor k₀ d (Real.pi / 2) (3 * Real.pi / 2) := by
  rfl

/-- Near-field Chu mutual impedance specialized to the colinear dipole configuration
$(\beta, \gamma) = (0, \pi)$. -/
noncomputable def chuColinearMutualImpedance
    (k₀ c f R_ChuT R_ChuR d : ℝ) : ℂ :=
  chuNearFieldMutualImpedance k₀ c f R_ChuT R_ChuR d 0 Real.pi

/-- Unfolding lemma for `chuColinearMutualImpedance`. -/
theorem chuColinearMutualImpedance_def
    (k₀ c f R_ChuT R_ChuR d : ℝ) :
    chuColinearMutualImpedance k₀ c f R_ChuT R_ChuR d =
      chuNearFieldMutualImpedance k₀ c f R_ChuT R_ChuR d 0 Real.pi := by
  rfl

/-- Near-field Chu mutual impedance specialized to the parallel dipole configuration
$(\beta, \gamma) = (\pi / 2, 3 \pi / 2)$. -/
noncomputable def chuParallelMutualImpedance
    (k₀ c f R_ChuT R_ChuR d : ℝ) : ℂ :=
  chuNearFieldMutualImpedance k₀ c f R_ChuT R_ChuR d (Real.pi / 2) (3 * Real.pi / 2)

/-- Unfolding lemma for `chuParallelMutualImpedance`. -/
theorem chuParallelMutualImpedance_def
    (k₀ c f R_ChuT R_ChuR d : ℝ) :
    chuParallelMutualImpedance k₀ c f R_ChuT R_ChuR d =
      chuNearFieldMutualImpedance k₀ c f R_ChuT R_ChuR d (Real.pi / 2) (3 * Real.pi / 2) := by
  rfl

/-- Closed-form squared magnitude of the colinear near-field angular factor for $k_0 d \neq 0$:
$$\|\text{colinearAngularFactor } k_0 \, d\|^2 = \frac{1 + (k_0 d)^2}{(k_0 d)^6}.$$ -/
theorem norm_sq_colinearAngularFactor {k₀ d : ℝ} (hkd : k₀ * d ≠ 0) :
    ‖colinearAngularFactor k₀ d‖ ^ 2 = (1 + (k₀ * d) ^ 2) / (k₀ * d) ^ 6 := by
  rw [colinearAngularFactor_def, nearFieldAngularFactor_def]
  have hk_mul_d : (k₀ : ℂ) * (d : ℂ) = ((k₀ * d : ℝ) : ℂ) := by push_cast; rfl
  rw [hk_mul_d]
  set x : ℝ := k₀ * d
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkd
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    calc
      (Complex.I : ℂ) ^ 3 = (Complex.I : ℂ) ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  have hnorm_exp : ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
    rw [show (-Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-x)
  simp only [Real.sin_zero, Real.cos_zero, Real.cos_pi, Complex.ofReal_zero, Complex.ofReal_one,
    Complex.ofReal_neg, mul_zero, zero_mul, zero_add]
  rw [norm_mul, hnorm_exp, mul_one]
  have hfac :
      -1 * (1 : ℂ) * (1 / (Complex.I * (x : ℂ)) ^ 2 + 1 / (Complex.I * (x : ℂ)) ^ 3) =
        (((1 / x ^ 2 : ℝ) : ℂ) - Complex.I * ((1 / x ^ 3 : ℝ) : ℂ)) := by
    push_cast
    simp only [mul_pow, hI2, hI3]
    field_simp [hxc, hI]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hfac, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_self, sub_zero, Complex.sub_im, Complex.mul_im,
    one_mul, zero_sub]
  field_simp [hkd]
  ring

/-- Closed-form squared magnitude of the parallel near-field angular factor for $k_0 d \neq 0$:
$$\|\text{parallelAngularFactor } k_0 \, d\|^2 =
\frac{1 - (k_0 d)^2 + (k_0 d)^4}{4 (k_0 d)^6}.$$ -/
theorem norm_sq_parallelAngularFactor {k₀ d : ℝ} (hkd : k₀ * d ≠ 0) :
    ‖parallelAngularFactor k₀ d‖ ^ 2 =
      (1 - (k₀ * d) ^ 2 + (k₀ * d) ^ 4) / (4 * (k₀ * d) ^ 6) := by
  rw [parallelAngularFactor_def, nearFieldAngularFactor_def]
  have hk_mul_d : (k₀ : ℂ) * (d : ℂ) = ((k₀ * d : ℝ) : ℂ) := by push_cast; rfl
  rw [hk_mul_d]
  set x : ℝ := k₀ * d
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkd
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    calc (Complex.I : ℂ) ^ 3 = (Complex.I : ℂ) ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  have hnorm_exp : ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
    rw [show (-Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-x)
  simp only [Real.sin_pi_div_two, hsin3, Real.cos_pi_div_two, Complex.ofReal_zero,
    Complex.ofReal_one, Complex.ofReal_neg, mul_zero, zero_mul, add_zero]
  rw [norm_mul, hnorm_exp, mul_one]
  have hfac :
      (1 / 2 : ℂ) * 1 * -1 *
          (1 / (Complex.I * (x : ℂ)) + 1 / (Complex.I * (x : ℂ)) ^ 2 +
            1 / (Complex.I * (x : ℂ)) ^ 3) =
        (((1 / (2 * x ^ 2) : ℝ) : ℂ) +
          Complex.I * (((1 / (2 * x) - 1 / (2 * x ^ 3) : ℝ) : ℂ))) := by
    push_cast
    simp only [mul_pow, hI2, hI3]
    field_simp [hxc, hI]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hfac, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    one_mul, zero_add]
  field_simp [hkd]
  ring

/-- Exact dimensionless wavenumber-distance threshold
$$(k_0 d)_{\star} = \sqrt{\frac{5 + \sqrt{37}}{2}}$$
at which the colinear and parallel near-field mutual impedance magnitudes cross. -/
noncomputable def nearFieldCrossingWavenumberDistance : ℝ :=
  Real.sqrt ((5 + Real.sqrt 37) / 2)

/-- Unfolding lemma for `nearFieldCrossingWavenumberDistance`. -/
theorem nearFieldCrossingWavenumberDistance_def :
    nearFieldCrossingWavenumberDistance = Real.sqrt ((5 + Real.sqrt 37) / 2) := by
  rfl

/-- Exact electrical distance threshold
$$\left(\frac{d}{\lambda}\right)_{\star} = \frac{(k_0 d)_{\star}}{2 \pi} =
\frac{1}{2 \pi} \sqrt{\frac{5 + \sqrt{37}}{2}} \approx 0.3747$$
separating the colinear-dominant near-field regime from the parallel-dominant radiative and
far-field regimes. -/
noncomputable def nearFieldCrossingElectricalDistance : ℝ :=
  nearFieldCrossingWavenumberDistance / (2 * Real.pi)

/-- Unfolding lemma for `nearFieldCrossingElectricalDistance`. -/
theorem nearFieldCrossingElectricalDistance_def :
    nearFieldCrossingElectricalDistance =
      nearFieldCrossingWavenumberDistance / (2 * Real.pi) := by
  rfl

private theorem nearFieldCrossingWavenumberDistance_pos :
    0 < nearFieldCrossingWavenumberDistance := by
  unfold nearFieldCrossingWavenumberDistance; positivity

private theorem nearFieldCrossingWavenumberDistance_sq :
    nearFieldCrossingWavenumberDistance ^ 2 = (5 + Real.sqrt 37) / 2 := by
  unfold nearFieldCrossingWavenumberDistance; exact Real.sq_sqrt (by positivity)

private theorem quartic_crossing_factorization (x : ℝ) :
    3 + 5 * x ^ 2 - x ^ 4 =
      (nearFieldCrossingWavenumberDistance ^ 2 - x ^ 2) *
        (x ^ 2 + (Real.sqrt 37 - 5) / 2) := by
  rw [nearFieldCrossingWavenumberDistance_sq]
  have h37 : Real.sqrt 37 ^ 2 = 37 := Real.sq_sqrt (by norm_num)
  calc 3 + 5 * x ^ 2 - x ^ 4
      = 3 + 5 * x ^ 2 - x ^ 4 + (Real.sqrt 37 ^ 2 - 37) / 4 := by rw [h37]; ring
    _ = ((5 + Real.sqrt 37) / 2 - x ^ 2) * (x ^ 2 + (Real.sqrt 37 - 5) / 2) := by ring

private theorem quartic_second_factor_pos (x : ℝ) :
    0 < x ^ 2 + (Real.sqrt 37 - 5) / 2 := by
  have hsqrt : (5 : ℝ) < Real.sqrt 37 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [sq_nonneg x]

/-- For $k_0 > 0$ and $d > 0$, the colinear near-field angular factor has strictly larger magnitude
than the parallel near-field angular factor if and only if
$k_0 d < \text{nearFieldCrossingWavenumberDistance}$. -/
theorem norm_sq_colinear_gt_parallel_iff {k₀ d : ℝ} (hk₀ : 0 < k₀) (hd : 0 < d) :
    ‖parallelAngularFactor k₀ d‖ ^ 2 < ‖colinearAngularFactor k₀ d‖ ^ 2 ↔
      k₀ * d < nearFieldCrossingWavenumberDistance := by
  have hkd : 0 < k₀ * d := mul_pos hk₀ hd
  rw [norm_sq_colinearAngularFactor hkd.ne', norm_sq_parallelAngularFactor hkd.ne']
  have hdenom : 0 < 4 * (k₀ * d) ^ 6 := by positivity
  have hdiff :
      (1 + (k₀ * d) ^ 2) / (k₀ * d) ^ 6 -
          (1 - (k₀ * d) ^ 2 + (k₀ * d) ^ 4) / (4 * (k₀ * d) ^ 6) =
        (3 + 5 * (k₀ * d) ^ 2 - (k₀ * d) ^ 4) / (4 * (k₀ * d) ^ 6) := by
    field_simp [hkd.ne']; ring
  rw [← sub_pos, hdiff, div_pos_iff_of_pos_right hdenom,
    quartic_crossing_factorization (k₀ * d),
    mul_pos_iff_of_pos_right (quartic_second_factor_pos (k₀ * d)), sub_pos,
    sq_lt_sq, abs_of_pos hkd, abs_of_pos nearFieldCrossingWavenumberDistance_pos]

/-- For $k_0 > 0$ and $d > 0$, the colinear and parallel near-field angular factors have equal
squared magnitude if and only if $k_0 d = \text{nearFieldCrossingWavenumberDistance}$. -/
theorem norm_sq_colinear_eq_parallel_iff {k₀ d : ℝ} (hk₀ : 0 < k₀) (hd : 0 < d) :
    ‖colinearAngularFactor k₀ d‖ ^ 2 = ‖parallelAngularFactor k₀ d‖ ^ 2 ↔
      k₀ * d = nearFieldCrossingWavenumberDistance := by
  have hkd : 0 < k₀ * d := mul_pos hk₀ hd
  rw [norm_sq_colinearAngularFactor hkd.ne', norm_sq_parallelAngularFactor hkd.ne']
  have hdenom : (4 * (k₀ * d) ^ 6 : ℝ) ≠ 0 := by positivity
  have hdiff :
      (1 + (k₀ * d) ^ 2) / (k₀ * d) ^ 6 -
          (1 - (k₀ * d) ^ 2 + (k₀ * d) ^ 4) / (4 * (k₀ * d) ^ 6) =
        (3 + 5 * (k₀ * d) ^ 2 - (k₀ * d) ^ 4) / (4 * (k₀ * d) ^ 6) := by
    field_simp [hkd.ne']; ring
  rw [← sub_eq_zero, hdiff, div_eq_zero_iff, or_iff_left hdenom,
    quartic_crossing_factorization (k₀ * d), mul_eq_zero,
    or_iff_left (quartic_second_factor_pos (k₀ * d)).ne', sub_eq_zero, eq_comm,
    sq_eq_sq_iff_abs_eq_abs, abs_of_pos hkd,
    abs_of_pos nearFieldCrossingWavenumberDistance_pos]

/-- For $k_0 > 0$ and $d > 0$, the parallel near-field angular factor has strictly larger magnitude
than the colinear near-field angular factor if and only if
$\text{nearFieldCrossingWavenumberDistance} < k_0 d$. -/
theorem norm_sq_colinear_lt_parallel_iff {k₀ d : ℝ} (hk₀ : 0 < k₀) (hd : 0 < d) :
    ‖colinearAngularFactor k₀ d‖ ^ 2 < ‖parallelAngularFactor k₀ d‖ ^ 2 ↔
      nearFieldCrossingWavenumberDistance < k₀ * d := by
  have hkd : 0 < k₀ * d := mul_pos hk₀ hd
  rw [norm_sq_colinearAngularFactor hkd.ne', norm_sq_parallelAngularFactor hkd.ne']
  have hdenom : 0 < 4 * (k₀ * d) ^ 6 := by positivity
  have hdiff :
      (1 - (k₀ * d) ^ 2 + (k₀ * d) ^ 4) / (4 * (k₀ * d) ^ 6) -
          (1 + (k₀ * d) ^ 2) / (k₀ * d) ^ 6 =
        (-(3 + 5 * (k₀ * d) ^ 2 - (k₀ * d) ^ 4)) / (4 * (k₀ * d) ^ 6) := by
    field_simp [hkd.ne']; ring
  rw [← sub_pos, hdiff, div_pos_iff_of_pos_right hdenom,
    quartic_crossing_factorization (k₀ * d), ← neg_mul,
    mul_pos_iff_of_pos_right (quartic_second_factor_pos (k₀ * d)), neg_sub, sub_pos,
    sq_lt_sq, abs_of_pos hkd, abs_of_pos nearFieldCrossingWavenumberDistance_pos]

/-- Transfer of the colinear-versus-parallel crossing threshold to the Chu near-field mutual
impedances `chuColinearMutualImpedance` and `chuParallelMutualImpedance` for positive physical
parameters. -/
theorem norm_sq_chuColinear_gt_chuParallel_iff
    {k₀ c f R_ChuT R_ChuR d : ℝ}
    (hk₀ : 0 < k₀) (hc : 0 < c) (hf : 0 < f)
    (hRT : 0 < R_ChuT) (hRR : 0 < R_ChuR) (hd : 0 < d) :
    ‖chuParallelMutualImpedance k₀ c f R_ChuT R_ChuR d‖ ^ 2 <
        ‖chuColinearMutualImpedance k₀ c f R_ChuT R_ChuR d‖ ^ 2 ↔
      k₀ * d < nearFieldCrossingWavenumberDistance := by
  rw [chuParallelMutualImpedance_def, chuColinearMutualImpedance_def,
    chuNearFieldMutualImpedance_def, chuNearFieldMutualImpedance_def,
    ← colinearAngularFactor_def, ← parallelAngularFactor_def,
    norm_mul, norm_mul, mul_pow, mul_pow]
  have hpre_pos :
      0 < ‖-(((3 * k₀ ^ 2 * c ^ 2 / (4 * Real.pi ^ 2 * f ^ 2) *
          Real.sqrt (R_ChuT * R_ChuR) : ℝ) : ℂ))‖ ^ 2 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have : 0 < Real.pi := Real.pi_pos
    positivity
  rw [mul_lt_mul_iff_right₀ hpre_pos]
  exact norm_sq_colinear_gt_parallel_iff hk₀ hd

/-- When $k_0 = \text{wavenumber } c \, f = 2 \pi f / c$, the colinear-versus-parallel crossing
condition $k_0 d < \text{nearFieldCrossingWavenumberDistance}$ is equivalent to
$d / \lambda < \text{nearFieldCrossingElectricalDistance}$ where $\lambda = \text{wavelength } c \,
f$. -/
theorem wavenumber_mul_lt_crossing_iff_electricalDistance_lt (c f d : ℝ) :
    wavenumber c f * d < nearFieldCrossingWavenumberDistance ↔
      d / wavelength c f < nearFieldCrossingElectricalDistance := by
  rw [wavenumber_eq_two_pi_div_wavelength, nearFieldCrossingElectricalDistance_def]
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [div_mul_eq_mul_div, mul_div_assoc, lt_div_iff₀' h2pi]

/-- Numerical enclosure of the analytical near-field/far-field crossing threshold:
$$0.37 < \text{nearFieldCrossingElectricalDistance} < 0.38,$$
establishing the electrical distance threshold $d / \lambda \approx 0.38$. -/
theorem nearFieldCrossingElectricalDistance_bounds :
    (0.37 : ℝ) < nearFieldCrossingElectricalDistance ∧
      nearFieldCrossingElectricalDistance < 0.38 := by
  rw [nearFieldCrossingElectricalDistance_def, nearFieldCrossingWavenumberDistance_def]
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
  constructor
  · rw [lt_div_iff₀ hpi_pos]
    have h1 : 0.37 * (2 * Real.pi) < 2.324784 := by linarith
    have h2 : (2.324784 : ℝ) < Real.sqrt ((5 + Real.sqrt 37) / 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.324784)]
      refine Real.sqrt_lt_sqrt (by norm_num) ?_
      have h3 : (5.809241293312 : ℝ) < Real.sqrt 37 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5.809241293312)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    linarith
  · rw [div_lt_iff₀ hpi_pos]
    have h1 : 2.38754 < 0.38 * (2 * Real.pi) := by linarith
    have h2 : Real.sqrt ((5 + Real.sqrt 37) / 2) < 2.38754 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.38754)]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      have h3 : Real.sqrt 37 < 6.4006945032 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6.4006945032)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    linarith

/-- Squared magnitude of `chuCurrentDividerFactor` in terms of the wavenumber $k_0 = 2 \pi f / c$:
$$\|\text{chuCurrentDividerFactor } a_{\mathrm{T}} \, c \, f\|^2 =
\frac{(k_0 a_{\mathrm{T}})^2}{1 + (k_0 a_{\mathrm{T}})^2}.$$ -/
theorem norm_sq_chuCurrentDividerFactor {a_T c f : ℝ} (hc : c ≠ 0) :
    ‖chuCurrentDividerFactor a_T c f‖ ^ 2 =
      (wavenumber c f * a_T) ^ 2 / (1 + (wavenumber c f * a_T) ^ 2) := by
  rw [chuCurrentDividerFactor_def, wavenumber_def, norm_div, div_pow, norm_mul,
    Complex.norm_I, one_mul]
  have hnum :
      ‖(2 : ℂ) * (Real.pi : ℂ) * (f : ℂ) * (a_T : ℂ)‖ ^ 2 = (2 * Real.pi * f * a_T) ^ 2 := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) * (f : ℂ) * (a_T : ℂ) =
      ((2 * Real.pi * f * a_T : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hden :
      ‖(c : ℂ) + Complex.I * ((2 : ℂ) * (Real.pi : ℂ) * (f : ℂ) * (a_T : ℂ))‖ ^ 2 =
        c ^ 2 + (2 * Real.pi * f * a_T) ^ 2 := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) * (f : ℂ) * (a_T : ℂ) =
      ((2 * Real.pi * f * a_T : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [hnum, hden]
  field_simp [hc]

/-- Squared magnitude of `chuReceiveParallelImpedance` in terms of the wavenumber
$k_0 = 2 \pi f / c$:
$$\|\text{chuReceiveParallelImpedance } a_{\mathrm{R}} \, c \, R_2 \, f\|^2 =
R_2^2 \frac{(k_0 a_{\mathrm{R}})^2}{1 + (k_0 a_{\mathrm{R}})^2}.$$ -/
theorem norm_sq_chuReceiveParallelImpedance {a_R c R₂ f : ℝ}
    (ha_R : a_R ≠ 0) (hc : c ≠ 0) :
    ‖chuReceiveParallelImpedance a_R c R₂ f‖ ^ 2 =
      R₂ ^ 2 * (wavenumber c f * a_R) ^ 2 / (1 + (wavenumber c f * a_R) ^ 2) := by
  rw [chuReceiveParallelImpedance_def, wavenumber_def, norm_div, div_pow, norm_mul,
    Complex.norm_I, one_mul]
  have hnum :
      ‖(2 : ℂ) * (Real.pi : ℂ) * (f : ℂ) * (R₂ : ℂ)‖ ^ 2 = (2 * Real.pi * f * R₂) ^ 2 := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) * (f : ℂ) * (R₂ : ℂ) =
      ((2 * Real.pi * f * R₂ : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hden :
      ‖Complex.I * ((2 : ℂ) * (Real.pi : ℂ) * (f : ℂ)) + ((c / a_R : ℝ) : ℂ)‖ ^ 2 =
        (c / a_R) ^ 2 + (2 * Real.pi * f) ^ 2 := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) * (f : ℂ) =
      ((2 * Real.pi * f : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [hnum, hden]
  field_simp [ha_R, hc]

/-- Squared magnitude of `chuFarFieldMutualImpedance` expressed directly in terms of the transmit
and receive Chu radiation resistances $\Re[Z_{\mathrm{T}}^{\mathrm{Chu}}(f)]$ and
$\Re[Z_{\mathrm{R}}^{\mathrm{Chu}}(f)]$:
$$\|Z_{\mathrm{RT}}^{\mathrm{Chu,FF}}(f)\|^2 =
\frac{G_{\mathrm{T}} G_{\mathrm{R}}}{(k_0 d)^2}
\Re[Z_{\mathrm{T}}^{\mathrm{Chu}}(f)] \Re[Z_{\mathrm{R}}^{\mathrm{Chu}}(f)].$$ -/
theorem norm_sq_chuFarFieldMutualImpedance_eq_mul_re_chuImpedance
    {a_T a_R c d G_T G_R R₁ R₂ f : ℝ}
    (ha_T : 0 < a_T) (ha_R : 0 < a_R) (hc : 0 < c) (hd : 0 < d)
    (hGT : 0 ≤ G_T) (hGR : 0 ≤ G_R) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hf : 0 < f) :
    ‖chuFarFieldMutualImpedance a_T a_R c d G_T G_R R₁ R₂ f‖ ^ 2 =
      G_T * G_R / (wavenumber c f * d) ^ 2 *
        (chuImpedance a_T c R₁ f).re * (chuImpedance a_R c R₂ f).re := by
  have hfriis :
      ‖(friisCurrentRatio c f d G_T G_R R₁ R₂ : ℂ)‖ ^ 2 =
        (c / (2 * Real.pi * f * d)) ^ 2 * (G_T * G_R * R₁ / R₂) := by
    rw [friisCurrentRatio_def, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (by positivity)]
  rw [chuFarFieldMutualImpedance_def, norm_mul, norm_mul, mul_pow, mul_pow,
    norm_sq_chuCurrentDividerFactor hc.ne',
    norm_sq_chuReceiveParallelImpedance ha_R.ne' hc.ne', hfriis,
    re_chuImpedance ha_T.ne' hc.ne' hR₁.ne' hf.ne',
    re_chuImpedance ha_R.ne' hc.ne' hR₂.ne' hf.ne', wavenumber_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hc.ne', hf.ne', hd.ne', hR₂.ne', hpi]

/-- **Exact near-field to far-field consistency identity**: in the parallel dipole configuration
$(\beta, \gamma) = (\pi / 2, 3 \pi / 2)$ with equatorial Chu $\mathrm{TM}_1$ dipole gains
$G_{\mathrm{T}} = G_{\mathrm{R}} = 3 / 2$ and wavenumber $k_0 = 2 \pi f / c$, the squared magnitude
of the near-field mutual impedance `chuParallelMutualImpedance` equals the squared magnitude of the
Friis far-field mutual impedance `chuFarFieldMutualImpedance` multiplied by the rational near-field
correction factor $1 - (k_0 d)^{-2} + (k_0 d)^{-4}$. -/
theorem norm_sq_chuParallelMutualImpedance_eq_farField
    {a_T a_R c d R₁ R₂ f : ℝ}
    (ha_T : 0 < a_T) (ha_R : 0 < a_R) (hc : 0 < c) (hd : 0 < d)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hf : 0 < f) :
    ‖chuParallelMutualImpedance (wavenumber c f) c f
        (chuImpedance a_T c R₁ f).re (chuImpedance a_R c R₂ f).re d‖ ^ 2 =
      ‖chuFarFieldMutualImpedance a_T a_R c d (3 / 2) (3 / 2) R₁ R₂ f‖ ^ 2 *
        (1 - 1 / (wavenumber c f * d) ^ 2 + 1 / (wavenumber c f * d) ^ 4) := by
  have hk₀ : 0 < wavenumber c f := wavenumber_pos hc hf
  have hkd : wavenumber c f * d ≠ 0 := (mul_pos hk₀ hd).ne'
  have hRT_pos : 0 < (chuImpedance a_T c R₁ f).re := (re_chuImpedance_pos ha_T hc hR₁ hf).1
  have hRR_pos : 0 < (chuImpedance a_R c R₂ f).re := (re_chuImpedance_pos ha_R hc hR₂ hf).1
  rw [chuParallelMutualImpedance_def, chuNearFieldMutualImpedance_def,
    ← parallelAngularFactor_def, norm_mul, mul_pow, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, norm_sq_parallelAngularFactor hkd,
    norm_sq_chuFarFieldMutualImpedance_eq_mul_re_chuImpedance ha_T ha_R hc hd
      (by norm_num) (by norm_num) hR₁ hR₂ hf]
  have hpre :
      3 * (wavenumber c f) ^ 2 * c ^ 2 / (4 * Real.pi ^ 2 * f ^ 2) = 3 := by
    rw [wavenumber_def]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hc.ne', hf.ne', hpi]; ring
  rw [hpre, mul_pow, Real.sq_sqrt (mul_pos hRT_pos hRR_pos).le]
  field_simp [hkd]
  ring

/-- Concrete intended-domain non-vacuity and positivity verification on millimeter-wave
benchmark parameters ($f_{\mathrm{c}} = 25\,\mathrm{GHz}$, $W = 0.2 f_{\mathrm{c}}$,
$c = 3 \times 10^8\,\mathrm{m/s}$, $T = 300\,\mathrm{K}$,
$k_{\mathrm{b}} = 1.38 \times 10^{-23}\,\mathrm{J/K}$, $N_{\mathrm{f}} = 3$,
$R = R_{\mathrm{in}} = 50\,\Omega$, $a_{\mathrm{T}} = a_{\mathrm{R}} = \lambda_{\mathrm{c}} / 20 =
6 \times 10^{-4}\,\mathrm{m}$, $d = 4 \times 10^{-3}\,\mathrm{m}$, $\beta = 1$,
$G_{\mathrm{T}} = G_{\mathrm{R}} = 3 / 2$):
the Chu spheres are non-overlapping ($a_{\mathrm{T}} + a_{\mathrm{R}} \le d$), the carrier frequency
lies inside the passband, and both the far-field and near-field (colinear and parallel) SISO channel
powers and effective noise PSDs are strictly positive. -/
theorem section6_benchmark_nonvacuity :
    let f_c : ℝ := 25e9
    let W : ℝ := 0.2 * f_c
    let c : ℝ := 3e8
    let T : ℝ := 300
    let k_b : ℝ := 1.38e-23
    let N_f : ℝ := 3
    let R : ℝ := 50
    let a : ℝ := c / (20 * f_c)
    let d : ℝ := 4e-3
    let β : ℝ := 1
    IsNonOverlappingChuSpheres a a d ∧
      f_c ∈ passband f_c W ∧
      0 < chuFarFieldChannelPower β R R a a c d (3 / 2) (3 / 2) R R f_c ∧
      0 < chuFarFieldNoisePSD k_b T R R N_f β a a c d (3 / 2) (3 / 2) R R f_c ∧
      0 < chuNearFieldChannelPower β R R a a c R R d 0 Real.pi f_c ∧
      0 < chuNearFieldNoisePSD k_b T R R N_f β a a c R R d 0 Real.pi f_c ∧
      0 < chuNearFieldChannelPower β R R a a c R R d
            (Real.pi / 2) (3 * Real.pi / 2) f_c ∧
      0 < chuNearFieldNoisePSD k_b T R R N_f β a a c R R d
            (Real.pi / 2) (3 * Real.pi / 2) f_c := by
  dsimp only
  set f_c : ℝ := 25e9
  set W : ℝ := 0.2 * f_c
  set c : ℝ := 3e8
  set T : ℝ := 300
  set k_b : ℝ := 1.38e-23
  set N_f : ℝ := 3
  set R : ℝ := 50
  set a : ℝ := c / (20 * f_c)
  set d : ℝ := 4e-3
  set β : ℝ := 1
  have hfc : 0 < f_c := by positivity
  have hc : 0 < c := by positivity
  have hR : 0 < R := by positivity
  have ha : 0 < a := by positivity
  have hd : 0 < d := by positivity
  have hkb : 0 < k_b := by positivity
  have hT : 0 < T := by positivity
  have hNf : 1 < N_f := by norm_num [N_f]
  have hβ : β ≠ 0 := by norm_num [β]
  have hspheres : IsNonOverlappingChuSpheres a a d := by
    rw [isNonOverlappingChuSpheres_iff]; norm_num [a, c, f_c, d]
  have hpass : f_c ∈ passband f_c W := by
    rw [passband_def, Set.mem_Icc]; constructor <;> norm_num [W, f_c]
  have hZre : 0 < (chuImpedance a c R f_c).re := (re_chuImpedance_pos ha hc hR hfc).1
  have hRT_pos : 0 < R + (chuImpedance a c R f_c).re := by linarith
  have hRT_sq : (chuImpedance a c R f_c).re ^ 2 <
      (R + (chuImpedance a c R f_c).re) * (R + (chuImpedance a c R f_c).re) := by nlinarith
  have hDet_FF :
      sisoDeterminant R R (chuImpedance a c R f_c) 0 (chuImpedance a c R f_c) ≠ 0 :=
    sisoDeterminant_unilateral_ne_zero hRT_pos hRT_pos
  have hZRT_FF :
      chuFarFieldMutualImpedance a a c d (3 / 2) (3 / 2) R R f_c ≠ 0 :=
    chuFarFieldMutualImpedance_ne_zero ha ha hc hd (by norm_num) (by norm_num) hR hR hfc
  have hFF_pow :
      0 < chuFarFieldChannelPower β R R a a c d (3 / 2) (3 / 2) R R f_c := by
    rw [chuFarFieldChannelPower_def]; exact sisoChannelPower_pos hβ hR.ne' hZRT_FF hDet_FF
  have hFF_noise :
      0 < chuFarFieldNoisePSD k_b T R R N_f β a a c d (3 / 2) (3 / 2) R R f_c := by
    rw [chuFarFieldNoisePSD_def]
    exact sisoEffectiveNoisePSD_pos_of_N_f_gt_one hkb hT hR hR hNf.le
      (sisoNoiseNumeratorX_nonneg_of_unilateral hZre.le hZre.le) hDet_FF (Or.inl hNf)
  set x : ℝ := wavenumber c f_c * d
  have hx_gt_two : 2 < x := by
    dsimp [x]; rw [wavenumber_def]
    have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
    have hval : 2 * Real.pi * f_c / c * d = (2 / 3 : ℝ) * Real.pi := by
      norm_num [f_c, c, d]; ring
    linarith
  have hx_pos : 0 < x := by linarith
  have hx2 : 4 < x ^ 2 := by nlinarith
  have hx24 : 4 * x ^ 2 < x ^ 4 := by
    have : x ^ 2 * x ^ 2 = x ^ 4 := by ring
    nlinarith
  have hx6 : 4 * x ^ 4 < x ^ 6 := by
    have : x ^ 4 * x ^ 2 = x ^ 6 := by ring
    nlinarith
  have hpre_eq :
      3 * (wavenumber c f_c) ^ 2 * c ^ 2 / (4 * Real.pi ^ 2 * f_c ^ 2) *
        Real.sqrt ((chuImpedance a c R f_c).re * (chuImpedance a c R f_c).re) =
      3 * (chuImpedance a c R f_c).re := by
    rw [Real.sqrt_mul_self hZre.le, wavenumber_def]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hc.ne', hfc.ne', hpi]; ring
  have hcol_norm_lt :
      ‖chuNearFieldMutualImpedance (wavenumber c f_c) c f_c
          (chuImpedance a c R f_c).re (chuImpedance a c R f_c).re d 0 Real.pi‖ ^ 2 <
        (chuImpedance a c R f_c).re ^ 2 := by
    rw [chuNearFieldMutualImpedance_def, ← colinearAngularFactor_def,
      norm_mul, mul_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      hpre_eq, norm_sq_colinearAngularFactor hx_pos.ne']
    have hbound : 9 * ((1 + x ^ 2) / x ^ 6) < 1 := by
      rw [mul_div_assoc', div_lt_one (by positivity)]
      linarith
    have hrew :
        (3 * (chuImpedance a c R f_c).re) ^ 2 * ((1 + x ^ 2) / x ^ 6) =
          (chuImpedance a c R f_c).re ^ 2 * (9 * ((1 + x ^ 2) / x ^ 6)) := by ring
    rw [hrew]
    exact mul_lt_of_lt_one_right (sq_pos_of_pos hZre) hbound
  have hpar_norm_lt :
      ‖chuNearFieldMutualImpedance (wavenumber c f_c) c f_c
          (chuImpedance a c R f_c).re (chuImpedance a c R f_c).re d
          (Real.pi / 2) (3 * Real.pi / 2)‖ ^ 2 <
        (chuImpedance a c R f_c).re ^ 2 := by
    rw [chuNearFieldMutualImpedance_def, ← parallelAngularFactor_def,
      norm_mul, mul_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      hpre_eq, norm_sq_parallelAngularFactor hx_pos.ne']
    have hbound : 9 * ((1 - x ^ 2 + x ^ 4) / (4 * x ^ 6)) < 1 := by
      rw [mul_div_assoc', div_lt_one (by positivity)]
      linarith
    have hrew :
        (3 * (chuImpedance a c R f_c).re) ^ 2 * ((1 - x ^ 2 + x ^ 4) / (4 * x ^ 6)) =
          (chuImpedance a c R f_c).re ^ 2 * (9 * ((1 - x ^ 2 + x ^ 4) / (4 * x ^ 6))) := by ring
    rw [hrew]
    exact mul_lt_of_lt_one_right (sq_pos_of_pos hZre) hbound
  have hDet_col :
      sisoDeterminant R R (chuImpedance a c R f_c)
        (chuNearFieldMutualImpedance (wavenumber c f_c) c f_c
          (chuImpedance a c R f_c).re (chuImpedance a c R f_c).re d 0 Real.pi)
        (chuImpedance a c R f_c) ≠ 0 :=
    sisoDeterminant_ne_zero_of_norm_sq_lt hRT_pos hRT_pos (lt_trans hcol_norm_lt hRT_sq)
  have hDet_par :
      sisoDeterminant R R (chuImpedance a c R f_c)
        (chuNearFieldMutualImpedance (wavenumber c f_c) c f_c
          (chuImpedance a c R f_c).re (chuImpedance a c R f_c).re d
          (Real.pi / 2) (3 * Real.pi / 2))
        (chuImpedance a c R f_c) ≠ 0 :=
    sisoDeterminant_ne_zero_of_norm_sq_lt hRT_pos hRT_pos (lt_trans hpar_norm_lt hRT_sq)
  have hNF_col_pow :
      0 < chuNearFieldChannelPower β R R a a c R R d 0 Real.pi f_c := by
    rw [chuNearFieldChannelPower_def]
    exact sisoChannelPower_pos hβ hR.ne'
      (chuNearFieldMutualImpedance_colinear_ne_zero (wavenumber_pos hc hfc) hc hfc hZre hZre hd)
      hDet_col
  have hNF_col_noise :
      0 < chuNearFieldNoisePSD k_b T R R N_f β a a c R R d 0 Real.pi f_c := by
    rw [chuNearFieldNoisePSD_def]
    refine sisoEffectiveNoisePSD_pos_of_N_f_gt_one hkb hT hR hR hNf.le ?_ hDet_col (Or.inl hNf)
    refine sisoNoiseNumeratorX_nonneg_of_reciprocal rfl hZre ?_
    have hre_le :
        (chuNearFieldMutualImpedance (wavenumber c f_c) c f_c
            (chuImpedance a c R f_c).re (chuImpedance a c R f_c).re d 0 Real.pi).re ^ 2 ≤
          ‖chuNearFieldMutualImpedance (wavenumber c f_c) c f_c
            (chuImpedance a c R f_c).re (chuImpedance a c R f_c).re d 0 Real.pi‖ ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq.mpr (by simpa using Complex.abs_re_le_norm _)
    linarith
  have hNF_par_pow :
      0 < chuNearFieldChannelPower β R R a a c R R d
            (Real.pi / 2) (3 * Real.pi / 2) f_c := by
    rw [chuNearFieldChannelPower_def]
    exact sisoChannelPower_pos hβ hR.ne'
      (chuNearFieldMutualImpedance_parallel_ne_zero (wavenumber_pos hc hfc) hc hfc hZre hZre hd)
      hDet_par
  have hNF_par_noise :
      0 < chuNearFieldNoisePSD k_b T R R N_f β a a c R R d
            (Real.pi / 2) (3 * Real.pi / 2) f_c := by
    rw [chuNearFieldNoisePSD_def]
    refine sisoEffectiveNoisePSD_pos_of_N_f_gt_one hkb hT hR hR hNf.le ?_ hDet_par (Or.inl hNf)
    refine sisoNoiseNumeratorX_nonneg_of_reciprocal rfl hZre ?_
    have hre_le :
        (chuNearFieldMutualImpedance (wavenumber c f_c) c f_c
            (chuImpedance a c R f_c).re (chuImpedance a c R f_c).re d
            (Real.pi / 2) (3 * Real.pi / 2)).re ^ 2 ≤
          ‖chuNearFieldMutualImpedance (wavenumber c f_c) c f_c
            (chuImpedance a c R f_c).re (chuImpedance a c R f_c).re d
            (Real.pi / 2) (3 * Real.pi / 2)‖ ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq.mpr (by simpa using Complex.abs_re_le_norm _)
    linarith
  exact ⟨hspheres, hpass, hFF_pow, hFF_noise, hNF_col_pow, hNF_col_noise,
    hNF_par_pow, hNF_par_noise⟩

private theorem continuousOn_chuImpedance {a c R : ℝ} (hc : 0 < c) (hR : R ≠ 0) (ha : a ≠ 0)
    {s : Set ℝ} (hs : s ⊆ Set.Ioi (0 : ℝ)) :
    ContinuousOn (chuImpedance a c R) s := by
  have hnum :
      ContinuousOn
        (fun f : ℝ ↦
          ((c : ℂ) ^ 2 * (R : ℂ) + Complex.I * (2 * Real.pi * f * c * a * R) -
            ((2 * Real.pi * f * a : ℝ) : ℂ) ^ 2 * (R : ℂ))) s := by
    have h1 : ContinuousOn (fun f : ℝ ↦ (c : ℂ) ^ 2 * (R : ℂ) +
        Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ) * (c : ℂ) * (a : ℂ) * (R : ℂ))) s :=
      continuousOn_const.add
        (continuousOn_const.mul
          ((((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
            continuousOn_const).mul continuousOn_const).mul continuousOn_const))
    have h2 :
        ContinuousOn (fun f : ℝ ↦ ((2 * Real.pi * f * a : ℝ) : ℂ) ^ 2 * (R : ℂ)) s :=
      (((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
        continuousOn_const).pow 2 |>.mul continuousOn_const).congr fun f _ ↦ by
          push_cast; rfl
    exact (h1.sub h2).congr fun f _ ↦ by push_cast; rfl
  have hden :
      ContinuousOn
        (fun f : ℝ ↦
          Complex.I * (2 * Real.pi * f * c * a) - ((2 * Real.pi * f * a : ℝ) : ℂ) ^ 2) s := by
    have h1 : ContinuousOn
        (fun f : ℝ ↦ Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ) * (c : ℂ) * (a : ℂ))) s :=
      continuousOn_const.mul
        (((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
          continuousOn_const).mul continuousOn_const)
    have h2 : ContinuousOn (fun f : ℝ ↦ ((2 * Real.pi * f * a : ℝ) : ℂ) ^ 2) s :=
      (((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
        continuousOn_const).pow 2).congr fun f _ ↦ by push_cast; rfl
    exact (h1.sub h2).congr fun f _ ↦ by push_cast; rfl
  have hrat : ContinuousOn (chuImpedanceRational a c R) s := by
    refine (hnum.div hden fun f hf ↦ ?_).congr fun f _ ↦ ?_
    · have hfp : 0 < f := hs hf
      intro h0
      have hfac :
          Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ) * (c : ℂ) * (a : ℂ)) -
              ((2 * (Real.pi : ℂ) * (f : ℂ) * (a : ℂ)) ^ 2) =
            Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ) * (a : ℂ)) *
              ((c : ℂ) + Complex.I * ((2 * Real.pi * f * a : ℝ) : ℂ)) := by
        push_cast
        linear_combination -((2 * (Real.pi : ℂ) * (f : ℂ) * (a : ℂ)) ^ 2) * Complex.I_sq
      have hmul0 :
          Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ) * (c : ℂ) * (a : ℂ)) -
              (2 * (Real.pi : ℂ) * (f : ℂ) * (a : ℂ)) ^ 2 = 0 := by
        simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using h0
      rw [hfac] at hmul0
      rcases mul_eq_zero.mp hmul0 with hL | hRr
      · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hfc : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfp.ne'
        have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
        exact (mul_ne_zero Complex.I_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hfc) hac)) hL
      · have hre := congrArg Complex.re hRr
        simp at hre
        linarith
    · rw [chuImpedanceRational_def]; rfl
  refine hrat.congr fun f hf ↦ ?_
  exact chuImpedance_eq_chuImpedanceRational ha hc.ne' hR (hs hf).ne'

private theorem continuousOn_chuFarFieldMutualImpedance
    {a_T a_R c d G_T G_R R₁ R₂ : ℝ} (hc : 0 < c) (hd : 0 < d) (ha_R : 0 < a_R)
    {s : Set ℝ} (hs : s ⊆ Set.Ioi (0 : ℝ)) :
    ContinuousOn (chuFarFieldMutualImpedance a_T a_R c d G_T G_R R₁ R₂) s := by
  have hdiv : ContinuousOn (chuCurrentDividerFactor a_T c) s := by
    refine ((continuousOn_const.mul
        ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
          continuousOn_const)).div
      (continuousOn_const.add
        (continuousOn_const.mul
          ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
            continuousOn_const))) fun f _ h0 ↦ ?_).congr fun f _ ↦ by
              rw [chuCurrentDividerFactor_def]; rfl
    change (c : ℂ) + Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ) * (a_T : ℂ)) = 0 at h0
    have hre : ((c : ℂ) + Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ) * (a_T : ℂ))).re = c := by
      rw [show (2 : ℂ) * (Real.pi : ℂ) * (f : ℂ) * (a_T : ℂ) =
        ((2 * Real.pi * f * a_T : ℝ) : ℂ) by push_cast; ring]; simp
    rw [h0, Complex.zero_re] at hre
    linarith
  have hfriis : ContinuousOn (fun f : ℝ ↦ (friisCurrentRatio c f d G_T G_R R₁ R₂ : ℂ)) s := by
    refine Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    refine ((continuousOn_const.div
      ((continuousOn_const.mul continuousOn_id).mul continuousOn_const) fun f hf ↦ ?_).mul
        continuousOn_const).congr fun f _ ↦ by
          rw [friisCurrentRatio_def]; rfl
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hfp : f ≠ 0 := (hs hf).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hfp) hd.ne'
  have hpar : ContinuousOn (chuReceiveParallelImpedance a_R c R₂) s := by
    refine ((continuousOn_const.mul
        ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
          continuousOn_const)).div
      ((continuousOn_const.mul
          (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)).add
        continuousOn_const) fun f _ h0 ↦ ?_).congr fun f _ ↦ by
          rw [chuReceiveParallelImpedance_def]; push_cast; rfl
    change Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ)) + (c : ℂ) / (a_R : ℂ) = 0 at h0
    have hre :
        (Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ)) + (c : ℂ) / (a_R : ℂ)).re = c / a_R := by
      rw [← Complex.ofReal_div,
        show (2 : ℂ) * (Real.pi : ℂ) * (f : ℂ) = ((2 * Real.pi * f : ℝ) : ℂ) by push_cast; ring]
      simp
    rw [h0, Complex.zero_re] at hre
    linarith [div_pos hc ha_R]
  refine ((hdiv.mul hfriis).mul hpar).congr fun f _ ↦ ?_
  rw [chuFarFieldMutualImpedance_def]; rfl

/-- Concrete Section VI benchmark non-vacuity for optimal water-filling power allocation on the
$25\,\mathrm{GHz}$ far-field Chu channel over `passband f_c W = [0.9 * f_c, 1.1 * f_c]` with
$P_{\max} = 1$: there exists a water-filling cutoff $\gamma_0 > 0$ attaining the exact passband
power budget $\int_{\mathrm{passband}} P_{\mathrm{t}}^{\star} = 1$ whose band-limited rate
dominates uniform passband allocation. -/
theorem section6_benchmark_waterFilling_nonvacuity :
    let f_c : ℝ := 25e9
    let W : ℝ := 0.2 * f_c
    let c : ℝ := 3e8
    let T : ℝ := 300
    let k_b : ℝ := 1.38e-23
    let N_f : ℝ := 3
    let R : ℝ := 50
    let a : ℝ := c / (20 * f_c)
    let d : ℝ := 4e-3
    let β : ℝ := 1
    let P_max : ℝ := 1
    let H : ℝ → ℂ := fun f ↦
      sisoChannelTransfer β R R (chuImpedance a c R f) 0
        (chuFarFieldMutualImpedance a a c d (3 / 2) (3 / 2) R R f) (chuImpedance a c R f)
    let N : ℝ → ℝ := fun f ↦
      chuFarFieldNoisePSD k_b T R R N_f β a a c d (3 / 2) (3 / 2) R R f
    ∃ γ₀ > 0,
      (∫ f in passband f_c W, waterFillingPSD (sisoChannelToNoiseRatio H N) γ₀ f) = P_max ∧
      sisoBandAchievableRate f_c W (fun _ ↦ uniformPassbandPSD P_max W) H N ≤
        waterFillingBandAchievableRate f_c W (sisoChannelToNoiseRatio H N) γ₀ := by
  dsimp only
  set f_c : ℝ := 25e9
  set W : ℝ := 0.2 * f_c
  set c : ℝ := 3e8
  set T : ℝ := 300
  set k_b : ℝ := 1.38e-23
  set N_f : ℝ := 3
  set R : ℝ := 50
  set a : ℝ := c / (20 * f_c)
  set d : ℝ := 4e-3
  set β : ℝ := 1
  set P_max : ℝ := 1
  set H : ℝ → ℂ := fun f ↦
    sisoChannelTransfer β R R (chuImpedance a c R f) 0
      (chuFarFieldMutualImpedance a a c d (3 / 2) (3 / 2) R R f) (chuImpedance a c R f)
  set N : ℝ → ℝ := fun f ↦
    chuFarFieldNoisePSD k_b T R R N_f β a a c d (3 / 2) (3 / 2) R R f
  have hW : 0 < W := by norm_num [W, f_c]
  have hPmax : 0 < P_max := by norm_num [P_max]
  have hc : 0 < c := by positivity
  have hR : 0 < R := by positivity
  have ha : 0 < a := by positivity
  have hd : 0 < d := by positivity
  have hkb : 0 < k_b := by positivity
  have hT : 0 < T := by positivity
  have hNf : 1 < N_f := by norm_num [N_f]
  have hβ : β ≠ 0 := by norm_num [β]
  have hPass_sub : passband f_c W ⊆ Set.Ioi (0 : ℝ) := by
    intro f hf
    rw [passband_def, Set.mem_Icc] at hf
    rw [Set.mem_Ioi]
    have hlow : 0 < f_c - W / 2 := by norm_num [W, f_c]
    linarith [hf.1]
  have hDet_pass :
      ∀ f ∈ passband f_c W,
        sisoDeterminant R R (chuImpedance a c R f) 0 (chuImpedance a c R f) ≠ 0 := by
    intro f hf
    have hfp : 0 < f := hPass_sub hf
    have hZre : 0 < (chuImpedance a c R f).re := (re_chuImpedance_pos ha hc hR hfp).1
    exact sisoDeterminant_unilateral_ne_zero (by linarith) (by linarith)
  have hZ_cont : ContinuousOn (chuImpedance a c R) (passband f_c W) :=
    continuousOn_chuImpedance hc hR.ne' ha.ne' hPass_sub
  have hZRT_cont :
      ContinuousOn (chuFarFieldMutualImpedance a a c d (3 / 2) (3 / 2) R R) (passband f_c W) :=
    continuousOn_chuFarFieldMutualImpedance hc hd ha hPass_sub
  have hDet_cont :
      ContinuousOn
        (fun f ↦ sisoDeterminant R R (chuImpedance a c R f) 0 (chuImpedance a c R f))
        (passband f_c W) := by
    have hadd : ContinuousOn (fun f ↦ (R : ℂ) + chuImpedance a c R f) (passband f_c W) :=
      continuousOn_const.add hZ_cont
    refine ((hadd.mul hadd).sub (continuousOn_const (c := (0 : ℂ)))).congr fun f _ ↦ ?_
    rw [sisoDeterminant_def]
    change ((R : ℂ) + chuImpedance a c R f) * ((R : ℂ) + chuImpedance a c R f) - 0 ^ 2 =
      ((R : ℂ) + chuImpedance a c R f) * ((R : ℂ) + chuImpedance a c R f) - 0
    ring
  have hH_cont : ContinuousOn H (passband f_c W) := by
    refine (((continuousOn_const (c := (β : ℂ) * (R : ℂ))).mul hZRT_cont).div
      hDet_cont hDet_pass).congr fun f _ ↦ ?_
    dsimp only [H]
    rw [sisoChannelTransfer_def]
    rfl
  have hY_cont :
      ContinuousOn
        (fun f ↦ sisoDenomSqY R R (chuImpedance a c R f) 0 (chuImpedance a c R f))
        (passband f_c W) := by
    refine ((hDet_cont.norm).pow 2).congr fun f _ ↦ ?_
    rw [sisoDenomSqY_def]; rfl
  have hX_cont :
      ContinuousOn
        (fun f ↦
          sisoNoiseNumeratorX R (chuImpedance a c R f) 0
            (chuFarFieldMutualImpedance a a c d (3 / 2) (3 / 2) R R f) (chuImpedance a c R f))
        (passband f_c W) := by
    have hZre_cont : ContinuousOn (fun f ↦ (chuImpedance a c R f).re) (passband f_c W) :=
      Complex.continuous_re.continuousOn.comp hZ_cont (Set.mapsTo_univ _ _)
    have hRZ_norm :
        ContinuousOn (fun f ↦ ‖(R : ℂ) + chuImpedance a c R f‖ ^ 2) (passband f_c W) :=
      ((continuousOn_const (c := (R : ℂ))).add hZ_cont).norm.pow 2
    refine ((((hZRT_cont.norm).pow 2).mul hZre_cont).add (hRZ_norm.mul hZre_cont)).congr
      fun f _ ↦ ?_
    rw [sisoNoiseNumeratorX_of_unilateral]; rfl
  have hN_cont : ContinuousOn N (passband f_c W) := by
    have hdiv :
        ContinuousOn
          (fun f ↦
            sisoNoiseNumeratorX R (chuImpedance a c R f) 0
              (chuFarFieldMutualImpedance a a c d (3 / 2) (3 / 2) R R f) (chuImpedance a c R f) /
            sisoDenomSqY R R (chuImpedance a c R f) 0 (chuImpedance a c R f))
          (passband f_c W) :=
      hX_cont.div hY_cont fun f hf ↦ (sisoDenomSqY_pos (hDet_pass f hf)).ne'
    refine ((continuousOn_const (c := k_b * T * (R / R))).mul
      ((continuousOn_const (c := N_f - 1)).add
        ((continuousOn_const (c := β ^ 2 * R)).mul hdiv))).congr fun f _ ↦ ?_
    dsimp only [N]
    rw [chuFarFieldNoisePSD_def, sisoEffectiveNoisePSD_def]
    rfl
  have hN_pos : ∀ f ∈ passband f_c W, 0 < N f := by
    intro f hf
    have hfp : 0 < f := hPass_sub hf
    have hZre : 0 < (chuImpedance a c R f).re := (re_chuImpedance_pos ha hc hR hfp).1
    dsimp only [N]
    rw [chuFarFieldNoisePSD_def]
    exact sisoEffectiveNoisePSD_pos_of_N_f_gt_one hkb hT hR hR hNf.le
      (sisoNoiseNumeratorX_nonneg_of_unilateral hZre.le hZre.le) (hDet_pass f hf) (Or.inl hNf)
  have hγ_cont : ContinuousOn (sisoChannelToNoiseRatio H N) (passband f_c W) := by
    refine (((hH_cont.norm).pow 2).div hN_cont fun f hf ↦ (hN_pos f hf).ne').congr
      fun f _ ↦ ?_
    rw [sisoChannelToNoiseRatio_def]; rfl
  have hγ_pos : ∀ f ∈ passband f_c W, 0 < sisoChannelToNoiseRatio H N f := by
    intro f hf
    have hfp : 0 < f := hPass_sub hf
    have hZRT_ne : chuFarFieldMutualImpedance a a c d (3 / 2) (3 / 2) R R f ≠ 0 :=
      chuFarFieldMutualImpedance_ne_zero ha ha hc hd (by norm_num) (by norm_num) hR hR hfp
    have hH_pow_pos : 0 < ‖H f‖ ^ 2 := by
      dsimp only [H]
      rw [norm_sq_sisoChannelTransfer_eq_sisoChannelPower]
      exact sisoChannelPower_pos hβ hR.ne' hZRT_ne (hDet_pass f hf)
    rw [sisoChannelToNoiseRatio_def]
    exact div_pos hH_pow_pos (hN_pos f hf)
  exact exists_waterFilling_ge_uniformPassband hW hPmax hγ_cont hγ_pos

end Papers.arxiv_2111_08928
