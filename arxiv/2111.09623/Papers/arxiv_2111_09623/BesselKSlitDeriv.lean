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

public import PaperLib.Analysis.Asymptotics.SectorCauchy
public import Papers.arxiv_2111_09623.BesselKSlit

import PaperLib.Analysis.SpecialFunctions.ComplexBesselK
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Slit-Plane Order Symmetry and Derivative Identities for `besselKSlit`

This module proves in Lean with standard axioms the analytic continuation to `Complex.slitPlane`
of the order symmetry $K_{-\nu}(z) = K_\nu(z)$ and the differentiation identity
$\frac{\mathrm{d}}{\mathrm{d}z}(z^\nu K_\nu(z)) = -z^\nu K_{\nu - 1}(z)$, together with the
branch-raw differentiation rule needed for the parameter-shift recurrences of Section 4
(`main.tex`, lines 469–475).

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Section 4 (lines 469–475).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology Real

namespace Papers.arxiv_2111_09623

private lemma slitPlane_eq_openSector_pi :
    Complex.slitPlane = Complex.openSector Real.pi := by
  ext z
  rw [Complex.mem_slitPlane_iff, Complex.mem_openSector_iff]
  constructor
  · intro hz
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr hz)
    have hne : z.arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi (Complex.mem_slitPlane_iff.mpr hz)
    have hlt : z.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi z) hne
    have hgt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
    exact ⟨hz0, abs_lt.mpr ⟨hgt, hlt⟩⟩
  · rintro ⟨hz0, harg⟩
    have hne : z.arg ≠ Real.pi := (abs_lt.mp harg).2.ne
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hre, him⟩
    have hlt : z.re < 0 := lt_of_le_of_ne hre fun h0 ↦ hz0 (Complex.ext h0 him)
    exact hne (Complex.arg_eq_pi_iff.mpr ⟨hlt, him⟩)

private lemma isPreconnected_slitPlane : IsPreconnected Complex.slitPlane := by
  rw [slitPlane_eq_openSector_pi]
  exact Complex.isPreconnected_openSector Real.pi

private lemma eqOn_slitPlane_of_eqOn_pos_re {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Complex.slitPlane) (hg : AnalyticOnNhd ℂ g Complex.slitPlane)
    (hpos : ∀ z : ℂ, 0 < z.re → f z = g z) : EqOn f g Complex.slitPlane := by
  have h1 : (1 : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one)
  let seq : ℕ → ℂ := fun n ↦ ((1 + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)
  have htend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [one_div]
      exact (Complex.continuous_ofReal.tendsto 1).comp (by simpa using tendsto_const_nhds.add hinv)
    · filter_upwards with n h1
      have hr : 1 + ((n + 1 : ℕ) : ℝ)⁻¹ = 1 := Complex.ofReal_inj.mp (by simpa [seq] using h1)
      have hpos' : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), f z = g z :=
    htend.frequently (Frequently.of_forall fun n ↦ by
      refine hpos (seq n) ?_
      dsimp only [seq]
      rw [Complex.ofReal_re]
      positivity)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_slitPlane h1 hfreq

/-- Order symmetry $K_{-\nu}(z) = K_\nu(z)$ for `besselKSlit` across `Complex.slitPlane`. -/
theorem besselKSlit_neg_left (ν : ℝ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselKSlit (-ν) z = besselKSlit ν z := by
  refine eqOn_slitPlane_of_eqOn_pos_re (analyticOnNhd_besselKSlit (-ν))
    (analyticOnNhd_besselKSlit ν) (fun w hw ↦ ?_) hz
  rw [besselKSlit_eq_besselK (-ν) hw, besselKSlit_eq_besselK ν hw, Complex.besselK_neg_left]

/-- Exact derivative identity
$\frac{\mathrm{d}}{\mathrm{d}w}\bigl(w^\nu K_\nu(w)\bigr) = - z^\nu K_{\nu - 1}(z)$
across `Complex.slitPlane` for all $\nu \in \mathbb{R}$. -/
theorem hasDerivAt_cpow_mul_besselKSlit (ν : ℝ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ ↦ w ^ (ν : ℂ) * besselKSlit ν w)
      (-(z ^ (ν : ℂ) * besselKSlit (ν - 1) z)) z := by
  let F : ℂ → ℂ := fun w ↦ w ^ (ν : ℂ) * besselKSlit ν w
  let G : ℂ → ℂ := fun w ↦ -(w ^ (ν : ℂ) * besselKSlit (ν - 1) w)
  have hF_ana : AnalyticOnNhd ℂ F Complex.slitPlane := fun w hw ↦
    (analyticAt_id.cpow analyticAt_const hw).mul (analyticOnNhd_besselKSlit ν w hw)
  have hG_ana : AnalyticOnNhd ℂ G Complex.slitPlane := fun w hw ↦
    ((analyticAt_id.cpow analyticAt_const hw).mul (analyticOnNhd_besselKSlit (ν - 1) w hw)).neg
  have hderiv_eq : deriv F z = G z := by
    refine eqOn_slitPlane_of_eqOn_pos_re hF_ana.deriv hG_ana (fun w hw ↦ ?_) hz
    have hw_sp : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw_sp
    have hev : F =ᶠ[𝓝 w] fun u : ℂ ↦ u ^ (ν : ℂ) * Complex.besselK ν u := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with u hu
      dsimp only [F]
      rw [besselKSlit_eq_besselK ν hu]
    have hd_pow : HasDerivAt (fun u : ℂ ↦ u ^ (ν : ℂ)) ((ν : ℂ) * w ^ ((ν : ℂ) - 1)) w := by
      simpa using (hasDerivAt_id w).cpow_const (c := (ν : ℂ)) hw_sp
    have hd_K : HasDerivAt (Complex.besselK ν)
        (((-ν : ℝ) : ℂ) / w * Complex.besselK ν w - Complex.besselK (-ν + 1) w) w := by
      have hcongr : Complex.besselK (-ν) = Complex.besselK ν :=
        funext fun u ↦ Complex.besselK_neg_left ν u
      have h1 := (Complex.differentiableAt_besselK (-ν) hw).hasDerivAt
      rw [hcongr] at h1
      have h2 := Complex.deriv_besselK (-ν) hw
      rw [hcongr] at h2
      exact h1.congr_deriv (h1.deriv.symm.trans h2)
    have hd_prod := (hd_pow.mul hd_K).congr_of_eventuallyEq hev
    rw [hd_prod.deriv]
    dsimp only [G]
    rw [Complex.ofReal_neg, show (-ν + 1 : ℝ) = -(ν - 1) by ring, Complex.besselK_neg_left,
      besselKSlit_eq_besselK (ν - 1) hw]
    have hpow_div : w ^ (ν : ℂ) / w = w ^ ((ν : ℂ) - 1) := by
      rw [div_eq_mul_inv, ← Complex.cpow_neg_one w, ← Complex.cpow_add _ _ hw0,
        ← sub_eq_add_neg]
    have hrew : (ν : ℂ) * w ^ ((ν : ℂ) - 1) * Complex.besselK ν w +
        w ^ (ν : ℂ) * (-(ν : ℂ) / w * Complex.besselK ν w - Complex.besselK (ν - 1) w) =
        ((ν : ℂ) * w ^ ((ν : ℂ) - 1) - (ν : ℂ) * (w ^ (ν : ℂ) / w)) * Complex.besselK ν w -
          w ^ (ν : ℂ) * Complex.besselK (ν - 1) w := by ring
    rw [hrew, hpow_div, sub_self, zero_mul, zero_sub]
  change HasDerivAt F (G z) z
  rw [← hderiv_eq]
  exact (hF_ana z hz).differentiableAt.hasDerivAt

/-- Multiplicativity of complex powers $(c a)^s = c^s a^s$ on the open right half-plane
$\Sigma_{\pi / 2}$. -/
theorem cpow_mul_of_mem_openSector {c a : ℂ}
    (hc : c ∈ Complex.openSector (Real.pi / 2))
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (s : ℂ) :
    (c * a) ^ s = c ^ s * a ^ s := by
  have hc0 : c ≠ 0 := (Complex.mem_openSector_iff.mp hc).1
  have ha0 : a ≠ 0 := (Complex.mem_openSector_iff.mp ha).1
  have hca0 : c * a ≠ 0 := mul_ne_zero hc0 ha0
  have hca_arg : c.arg + a.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h1 := abs_lt.mp (Complex.mem_openSector_iff.mp hc).2
    have h2 := abs_lt.mp (Complex.mem_openSector_iff.mp ha).2
    exact Set.mem_Ioc.mpr ⟨by linarith, by linarith⟩
  rw [Complex.cpow_def_of_ne_zero hca0, Complex.cpow_def_of_ne_zero hc0,
    Complex.cpow_def_of_ne_zero ha0, Complex.log_mul hc0 ha0 hca_arg, add_mul, Complex.exp_add]

/-- Differentiation identity for a single branch term
$z \mapsto z^{1 - 2\mu} K_{1/2 - \mu}(c z) / (c z)^{1/2 - \mu}$ on $\Sigma_{\pi / 2}$. -/
theorem hasDerivAt_cpow_mul_besselKSlit_div (μ : ℝ) {c a : ℂ}
    (hc : c ∈ Complex.openSector (Real.pi / 2)) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    HasDerivAt
      (fun z : ℂ ↦ z ^ ((1 - 2 * μ : ℝ) : ℂ) *
        (besselKSlit (1 / 2 - μ) (c * z) / (c * z) ^ ((1 / 2 - μ : ℝ) : ℂ)))
      (-a * (a ^ ((1 - 2 * (μ + 1) : ℝ) : ℂ) *
        (besselKSlit (1 / 2 - (μ + 1)) (c * a) /
          (c * a) ^ ((1 / 2 - (μ + 1) : ℝ) : ℂ)))) a := by
  let ν : ℝ := 1 / 2 - μ
  have hc0 : c ≠ 0 := (Complex.mem_openSector_iff.mp hc).1
  have ha0 : a ≠ 0 := (Complex.mem_openSector_iff.mp ha).1
  have hca_sp : c * a ∈ Complex.slitPlane := by
    have hm := Complex.mul_mem_openSector_add hc ha (by linarith [Real.pi_pos])
    rw [add_halves] at hm
    exact Complex.openSector_subset_slitPlane le_rfl hm
  have hc_pow_add : c ^ (-(2 * ν : ℝ) : ℂ) * c = c ^ ((1 - 2 * ν : ℝ) : ℂ) := by
    nth_rw 2 [← Complex.cpow_one c]
    rw [← Complex.cpow_add _ _ hc0]
    congr 1; push_cast; ring
  have hev : (fun z : ℂ ↦ z ^ ((1 - 2 * μ : ℝ) : ℂ) *
        (besselKSlit (1 / 2 - μ) (c * z) / (c * z) ^ ((1 / 2 - μ : ℝ) : ℂ))) =ᶠ[𝓝 a]
      fun z : ℂ ↦ c ^ (-(2 * ν : ℝ) : ℂ) * ((c * z) ^ (ν : ℂ) * besselKSlit ν (c * z)) := by
    filter_upwards [(Complex.isOpen_openSector (Real.pi / 2)).mem_nhds ha] with z hz
    have hz0 : z ≠ 0 := (Complex.mem_openSector_iff.mp hz).1
    have hcz : (c * z) ^ (ν : ℂ) = c ^ (ν : ℂ) * z ^ (ν : ℂ) :=
      cpow_mul_of_mem_openSector hc hz (ν : ℂ)
    have hc_rel1 : c ^ (-(2 * ν : ℝ) : ℂ) * (c ^ (ν : ℂ) * c ^ (ν : ℂ)) = 1 := by
      rw [← Complex.cpow_add _ _ hc0, ← Complex.cpow_add _ _ hc0,
        show (-(2 * ν : ℝ) : ℂ) + ((ν : ℂ) + (ν : ℂ)) = 0 by push_cast; ring,
        Complex.cpow_zero]
    have hz_split : z ^ ((1 - 2 * μ : ℝ) : ℂ) = z ^ (ν : ℂ) * z ^ (ν : ℂ) := by
      rw [← Complex.cpow_add _ _ hz0]; congr 1; dsimp [ν]; push_cast; ring
    have hc_ne : c ^ (ν : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hc0]; exact Complex.exp_ne_zero _
    have hz_ne : z ^ (ν : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hz0]; exact Complex.exp_ne_zero _
    change z ^ ((1 - 2 * μ : ℝ) : ℂ) *
        (besselKSlit ν (c * z) / (c * z) ^ (ν : ℂ)) =
      c ^ (-(2 * ν : ℝ) : ℂ) * ((c * z) ^ (ν : ℂ) * besselKSlit ν (c * z))
    rw [hcz, hz_split]
    calc (z ^ (ν : ℂ) * z ^ (ν : ℂ)) * (besselKSlit ν (c * z) / (c ^ (ν : ℂ) * z ^ (ν : ℂ)))
        = (z ^ (ν : ℂ) * (z ^ (ν : ℂ))⁻¹) * (z ^ (ν : ℂ) * besselKSlit ν (c * z)) *
            (1 * (c ^ (ν : ℂ))⁻¹) := by rw [div_eq_mul_inv, mul_inv]; ring
      _ = 1 * (z ^ (ν : ℂ) * besselKSlit ν (c * z)) *
            (c ^ (-(2 * ν : ℝ) : ℂ) * (c ^ (ν : ℂ) * c ^ (ν : ℂ)) * (c ^ (ν : ℂ))⁻¹) := by
          rw [mul_inv_cancel₀ hz_ne, hc_rel1]
      _ = c ^ (-(2 * ν : ℝ) : ℂ) * (c ^ (ν : ℂ) * z ^ (ν : ℂ) * besselKSlit ν (c * z)) *
            (c ^ (ν : ℂ) * (c ^ (ν : ℂ))⁻¹) := by ring
      _ = c ^ (-(2 * ν : ℝ) : ℂ) * (c ^ (ν : ℂ) * z ^ (ν : ℂ) * besselKSlit ν (c * z)) := by
          rw [mul_inv_cancel₀ hc_ne, mul_one]
  have hd_lin : HasDerivAt (fun z : ℂ ↦ c * z) c a := by
    simpa using (hasDerivAt_id a).const_mul c
  have hd_main := ((hasDerivAt_cpow_mul_besselKSlit ν hca_sp).comp a hd_lin).const_mul
    (c ^ (-(2 * ν : ℝ) : ℂ))
  refine (hd_main.congr_of_eventuallyEq hev).congr_deriv ?_
  have hca_p1 : (c * a) ^ (ν : ℂ) = c ^ (ν : ℂ) * a ^ (ν : ℂ) :=
    cpow_mul_of_mem_openSector hc ha (ν : ℂ)
  have hca_p2 : (c * a) ^ ((1 / 2 - (μ + 1) : ℝ) : ℂ) =
      c ^ ((ν - 1 : ℝ) : ℂ) * a ^ ((ν - 1 : ℝ) : ℂ) := by
    rw [show (1 / 2 - (μ + 1) : ℝ) = ν - 1 by dsimp [ν]; ring]
    exact cpow_mul_of_mem_openSector hc ha _
  have hc_rel : c ^ (-(2 * ν : ℝ) : ℂ) * c * c ^ (ν : ℂ) * c ^ ((ν - 1 : ℝ) : ℂ) = 1 := by
    rw [hc_pow_add, ← Complex.cpow_add _ _ hc0, ← Complex.cpow_add _ _ hc0]
    rw [show ((1 - 2 * ν : ℝ) : ℂ) + (ν : ℂ) + ((ν - 1 : ℝ) : ℂ) = 0 by push_cast; ring]
    exact Complex.cpow_zero c
  have ha_rel : a * a ^ ((1 - 2 * (μ + 1) : ℝ) : ℂ) =
      a ^ (ν : ℂ) * a ^ ((ν - 1 : ℝ) : ℂ) := by
    nth_rw 1 [← Complex.cpow_one a]
    rw [← Complex.cpow_add _ _ ha0, ← Complex.cpow_add _ _ ha0]
    congr 1; dsimp [ν]; push_cast; ring
  have hc1_ne : c ^ ((ν - 1 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hc0]; exact Complex.exp_ne_zero _
  have ha1_ne : a ^ ((ν - 1 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero ha0]; exact Complex.exp_ne_zero _
  rw [hca_p2, hca_p1, show (1 / 2 - (μ + 1) : ℝ) = ν - 1 by dsimp [ν]; ring]
  calc c ^ (-(2 * ν : ℝ) : ℂ) * (-(c ^ (ν : ℂ) * a ^ (ν : ℂ) * besselKSlit (ν - 1) (c * a)) * c)
      = -(c ^ (-(2 * ν : ℝ) : ℂ) * c * c ^ (ν : ℂ) * 1) *
          (a ^ (ν : ℂ) * 1 * besselKSlit (ν - 1) (c * a)) := by ring
    _ = -(c ^ (-(2 * ν : ℝ) : ℂ) * c * c ^ (ν : ℂ) *
          (c ^ ((ν - 1 : ℝ) : ℂ) * (c ^ ((ν - 1 : ℝ) : ℂ))⁻¹)) *
          (a ^ (ν : ℂ) * (a ^ ((ν - 1 : ℝ) : ℂ) * (a ^ ((ν - 1 : ℝ) : ℂ))⁻¹) *
            besselKSlit (ν - 1) (c * a)) := by
          rw [mul_inv_cancel₀ hc1_ne, mul_inv_cancel₀ ha1_ne, mul_one, mul_one]
    _ = -((c ^ (-(2 * ν : ℝ) : ℂ) * c * c ^ (ν : ℂ) * c ^ ((ν - 1 : ℝ) : ℂ)) *
          (c ^ ((ν - 1 : ℝ) : ℂ))⁻¹) *
          ((a ^ (ν : ℂ) * a ^ ((ν - 1 : ℝ) : ℂ)) * (a ^ ((ν - 1 : ℝ) : ℂ))⁻¹ *
            besselKSlit (ν - 1) (c * a)) := by ring
    _ = -(1 * (c ^ ((ν - 1 : ℝ) : ℂ))⁻¹) *
          ((a * a ^ ((1 - 2 * (μ + 1) : ℝ) : ℂ)) * (a ^ ((ν - 1 : ℝ) : ℂ))⁻¹ *
            besselKSlit (ν - 1) (c * a)) := by
          rw [hc_rel, ← ha_rel]
    _ = -a * (a ^ ((1 - 2 * (μ + 1) : ℝ) : ℂ) *
          (besselKSlit (ν - 1) (c * a) /
            (c ^ ((ν - 1 : ℝ) : ℂ) * a ^ ((ν - 1 : ℝ) : ℂ)))) := by
          rw [div_eq_mul_inv, mul_inv]; ring

end Papers.arxiv_2111_09623

end
