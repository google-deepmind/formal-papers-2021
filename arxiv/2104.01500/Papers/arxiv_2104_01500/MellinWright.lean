module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Faustino, "On Fundamental Solutions
   of Higher-Order Space-Fractional Dirac equations", arXiv:2104.01500,
   https://arxiv.org/abs/2104.01500, DOI: https://doi.org/10.1002/mma.7714. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FoxWright
public import Papers.arxiv_2104_01500.MellinBarnes
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Fox–Wright Series Expansion and Specializations of the Lévy Kernel

This module formalizes Section 3 of Nelson Faustino, *On Fundamental Solutions of Higher-Order
Space-Fractional Dirac equations* (`arXiv:2104.01500v2`):

* `levyMellinBarnes_poles_disjoint`, `tendsto_residue_levyMellinBarnes_natPow`,
  `tendsto_residue_levyMellinBarnes`: pole separation and simple-pole residue limits at
  $s = -n - 2k$ ($k \in \mathbb{N}$).
* `levyKernel_eq_foxWright11`, `levyKernel_eq_tsum_residues`: closed ${}_1\Psi_1$ Fox–Wright
  series (Eq. (28)) and infinite residue sum for $\alpha > 1$ and $\mathrm{Re}(\tau) > 0$.
* `levyKernel_skewTime_eq_foxWright11`, `levyKernel_skewTime_eq_tsum`,
  `exists_admissible_skewTime_typo_ne_levyKernel`, `levyKernel_two_eq_heatKernel`: rotated
  complex-time specializations (Remark 5, with a counterexample refuting the leftover
  $\tau^{-2/\alpha}$ typographical factor) and the $\alpha = 2$ Gaussian heat kernel reduction
  (Remark 6).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2104_01500

open MeasureTheory Filter Set
open scoped InnerProductSpace Real Topology

/-! ### 3. Residue Evaluation, Wright Series Expansion, and Specializations -/

/-- Disjointness of the left-half-plane Gamma poles $s = -n - 2k$ ($k \in \mathbb{N}$) from the
right-half-plane poles $s = \alpha m$ ($m \in \mathbb{N}$) for $\alpha > 0$ and $n \ge 1$. -/
theorem levyMellinBarnes_poles_disjoint {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) (k m : ℕ) :
    -(n : ℂ) - 2 * (k : ℂ) ≠ (α : ℂ) * (m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_im, mul_zero, sub_zero] at hre
  norm_num at hre
  have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h2 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have h3 : 0 ≤ α * (m : ℝ) := mul_nonneg hα.le (Nat.cast_nonneg m)
  linarith

/-- Residue limit at the simple pole $s = -n - 2k$ ($k \in \mathbb{N}$) of the Mellin–Barnes
integrand in natural-power form, valid for all $\alpha > 0$, $n \ge 1$, $x \neq 0$, and
$\mathrm{Re}(\tau) > 0$. -/
theorem tendsto_residue_levyMellinBarnes_natPow {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {τ : ℂ} (hτ : 0 < τ.re) (k : ℕ) :
    Tendsto
      (fun s : ℂ ↦ (s + (n : ℂ) + 2 * (k : ℂ)) * levyMellinBarnesIntegrand α n s *
        ((‖x‖ : ℂ) * τ ^ (-(1 / (α : ℂ))) / 2) ^ (-s))
      (𝓝[≠] (-(n : ℂ) - 2 * (k : ℂ)))
      (𝓝 (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        (2 * Complex.Gamma (((n : ℂ) + 2 * (k : ℂ)) / (α : ℂ)) /
          Complex.Gamma ((n : ℂ) / 2 + (k : ℂ))) *
        ((‖x‖ : ℂ) * τ ^ (-(1 / (α : ℂ))) / 2) ^ (n + 2 * k))) := by
  let s₀ : ℂ := -(n : ℂ) - 2 * (k : ℂ)
  let w : ℂ := (‖x‖ : ℂ) * τ ^ (-(1 / (α : ℂ))) / 2
  have hτ_ne : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hw_ne : w ≠ 0 := by
    dsimp [w]
    refine div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)) ?_)
      two_ne_zero
    rw [Complex.cpow_def_of_ne_zero hτ_ne]
    exact Complex.exp_ne_zero _
  have hs₀_2 : ((n : ℂ) + s₀) / 2 = -(k : ℂ) := by dsimp [s₀]; ring
  have hs₀_α : -s₀ / (α : ℂ) = ((n : ℂ) + 2 * (k : ℂ)) / (α : ℂ) := by dsimp [s₀]; ring
  have hs₀_n : -s₀ / 2 = (n : ℂ) / 2 + (k : ℂ) := by dsimp [s₀]; ring
  have hinv_diff : HasDerivAt (fun z : ℂ ↦ (Complex.Gamma z)⁻¹)
      ((-1 : ℂ) ^ k * (k.factorial : ℂ)) (-(k : ℂ)) :=
    Complex.hasDerivAt_inv_Gamma_neg_nat k
  have hslope_inv : Tendsto
      (fun z : ℂ ↦ (z - -(k : ℂ))⁻¹ * ((Complex.Gamma z)⁻¹ - (Complex.Gamma (-(k : ℂ)))⁻¹))
      (𝓝[≠] (-(k : ℂ))) (𝓝 ((-1 : ℂ) ^ k * (k.factorial : ℂ))) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hinv_diff
    have heq : slope (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) (-(k : ℂ)) =
        fun z : ℂ ↦ (z - -(k : ℂ))⁻¹ * ((Complex.Gamma z)⁻¹ - (Complex.Gamma (-(k : ℂ)))⁻¹) :=
      funext fun z ↦ by rw [slope_def_field, div_eq_mul_inv, mul_comm]
    rw [heq] at hs
    exact hs
  have hG_lim : Tendsto
      (fun s : ℂ ↦ (((n : ℂ) + s) / 2 + (k : ℂ)) * Complex.Gamma (((n : ℂ) + s) / 2))
      (𝓝[≠] s₀) (𝓝 ((-1 : ℂ) ^ k / (k.factorial : ℂ))) := by
    have hmap : Tendsto (fun s : ℂ ↦ ((n : ℂ) + s) / 2) (𝓝[≠] s₀) (𝓝[≠] (-(k : ℂ))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun s : ℂ ↦ ((n : ℂ) + s) / 2) s₀ := by fun_prop
        simpa [hs₀_2] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ s₀)
        intro heq
        apply hs
        change ((n : ℂ) + s) / 2 = -(k : ℂ) at heq
        dsimp only [s₀]
        linear_combination 2 * heq
    have hinv_lim := (hslope_inv.comp hmap).inv₀ (mul_ne_zero (pow_ne_zero k (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
    have hlim_eq : (((-1 : ℂ) ^ k * (k.factorial : ℂ))⁻¹) = (-1 : ℂ) ^ k / (k.factorial : ℂ) := by
      rw [mul_inv, div_eq_mul_inv,
        show ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k by
          rw [inv_eq_one_div, one_div, ← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num]]
    rw [hlim_eq] at hinv_lim
    refine hinv_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    dsimp only [Function.comp_def]
    rw [Complex.Gamma_neg_nat_eq_zero, inv_zero, sub_zero, sub_neg_eq_add, mul_inv,
      inv_inv, inv_inv, mul_comm]
  have hrest_cont : ContinuousAt
      (fun s : ℂ ↦ 2 * (Complex.Gamma (-s / (α : ℂ)) / Complex.Gamma (-s / 2)) * w ^ (-s)) s₀ := by
    have hne_α : ∀ m : ℕ, -s₀ / (α : ℂ) ≠ -(m : ℂ) := by
      intro m hm
      rw [hs₀_α] at hm
      have hre := congrArg Complex.re hm
      have hdiv_re : (((n : ℂ) + 2 * (k : ℂ)) / (α : ℂ)).re = ((n : ℝ) + 2 * (k : ℝ)) / α := by
        rw [show ((n : ℂ) + 2 * (k : ℂ)) / (α : ℂ) = (((n : ℝ) + 2 * (k : ℝ)) / α : ℝ) by
          push_cast; rfl, Complex.ofReal_re]
      rw [hdiv_re, Complex.neg_re, Complex.natCast_re] at hre
      have : (0 : ℝ) < ((n : ℝ) + 2 * (k : ℝ)) / α := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hne_2 : Complex.Gamma (-s₀ / 2) ≠ 0 := by
      rw [hs₀_n]
      refine Complex.Gamma_ne_zero_of_re_pos ?_
      rw [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.natCast_re]
      positivity
    have hana_num : AnalyticAt ℂ Complex.Gamma (-s₀ / (α : ℂ)) := Complex.analyticAt_Gamma hne_α
    have hana_den : AnalyticAt ℂ Complex.Gamma (-s₀ / 2) :=
      Complex.analyticAt_Gamma fun m hm ↦ by
        rw [hs₀_n] at hm
        have hre := congrArg Complex.re hm
        simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) m, Nat.one_le_cast (α := ℝ).mpr hn]
    have hd_num : ContinuousAt (fun s : ℂ ↦ Complex.Gamma (-s / (α : ℂ))) s₀ :=
      hana_num.continuousAt.comp (f := fun s : ℂ ↦ -s / (α : ℂ)) (by fun_prop)
    have hd_den : ContinuousAt (fun s : ℂ ↦ Complex.Gamma (-s / 2)) s₀ :=
      hana_den.continuousAt.comp (f := fun s : ℂ ↦ -s / 2) (by fun_prop)
    have hd_pow : ContinuousAt (fun s : ℂ ↦ w ^ (-s)) s₀ :=
      ((differentiableAt_id.neg.const_cpow (Or.inl hw_ne)).continuousAt)
    exact (continuousAt_const.mul (hd_num.div hd_den hne_2)).mul hd_pow
  have hprod_lim := hG_lim.mul (hrest_cont.tendsto.mono_left nhdsWithin_le_nhds)
  have htarget_eq : ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
      (2 * (Complex.Gamma (-s₀ / (α : ℂ)) / Complex.Gamma (-s₀ / 2)) * w ^ (-s₀)) =
      ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        (2 * Complex.Gamma (((n : ℂ) + 2 * (k : ℂ)) / (α : ℂ)) /
          Complex.Gamma ((n : ℂ) / 2 + (k : ℂ))) *
        w ^ (n + 2 * k) := by
    rw [hs₀_α, hs₀_n, show -s₀ = ((n + 2 * k : ℕ) : ℂ) by dsimp [s₀]; push_cast; ring,
      Complex.cpow_natCast]
    ring
  rw [htarget_eq] at hprod_lim
  refine hprod_lim.congr (fun s ↦ ?_)
  rw [levyMellinBarnesIntegrand_apply]
  dsimp only [w]
  ring

/-- Residue limit at the simple pole $s = -n - 2k$ ($k \in \mathbb{N}$) expressed with the
half-exponent $(\|x\|^2 \tau^{-2/\alpha}/4)^{n/2 + k}$ matching Eq. (27) when $\alpha \ge 1$
and $\mathrm{Re}(\tau) > 0$. -/
theorem tendsto_residue_levyMellinBarnes {α : ℝ} (hα : 1 ≤ α) {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {τ : ℂ} (hτ : 0 < τ.re) (k : ℕ) :
    Tendsto
      (fun s : ℂ ↦ (s + (n : ℂ) + 2 * (k : ℂ)) * levyMellinBarnesIntegrand α n s *
        ((‖x‖ : ℂ) * τ ^ (-(1 / (α : ℂ))) / 2) ^ (-s))
      (𝓝[≠] (-(n : ℂ) - 2 * (k : ℂ)))
      (𝓝 (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        (2 * Complex.Gamma (((n : ℂ) + 2 * (k : ℂ)) / (α : ℂ)) /
          Complex.Gamma ((n : ℂ) / 2 + (k : ℂ))) *
        ((‖x‖ : ℂ) ^ 2 * τ ^ (-(2 / (α : ℂ))) / 4) ^ ((n : ℂ) / 2 + (k : ℂ)))) := by
  have hα_pos : 0 < α := by linarith
  let w : ℂ := (‖x‖ : ℂ) * τ ^ (-(1 / (α : ℂ))) / 2
  have hτ_ne : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hτ_arg : |τ.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hτ)
  have hinv : α⁻¹ ≤ 1 := (inv_le_one_iff₀).mpr (Or.inr hα)
  have hφ_abs : |-α⁻¹ * τ.arg| < Real.pi / 2 := by
    rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hα_pos)]
    calc α⁻¹ * |τ.arg| ≤ 1 * |τ.arg| := mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
      _ < Real.pi / 2 := by simpa using hτ_arg
  have hlog_τ : Complex.log τ * -(1 / (α : ℂ)) =
      ((-α⁻¹ * (Complex.log τ).re : ℝ) : ℂ) + ((-α⁻¹ * τ.arg : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im (Complex.log τ), Complex.log_im]
    push_cast; field_simp [hα_pos.ne']; ring
  have hlog_τ_im : (Complex.log τ * -(1 / (α : ℂ))).im = -α⁻¹ * τ.arg := by
    rw [hlog_τ, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, mul_zero,
      add_zero]
  have hw_arg : |w.arg| < Real.pi / 2 := by
    let R : ℝ := ‖x‖ / 2 * Real.exp (-α⁻¹ * Real.log ‖τ‖)
    have hR_pos : 0 < R := by positivity
    have hw_eq : w = (R : ℂ) * Complex.exp (((-α⁻¹ * τ.arg : ℝ) : ℂ) * Complex.I) := by
      dsimp [w, R]
      rw [Complex.cpow_def_of_ne_zero hτ_ne, ← Complex.log_re, hlog_τ, Complex.exp_add,
        ← Complex.ofReal_exp]
      push_cast; ring
    rw [hw_eq, Complex.arg_real_mul _ hR_pos, Complex.arg_exp_mul_I,
      (toIocMod_eq_self Real.two_pi_pos).mpr
        ⟨by linarith [(abs_lt.mp hφ_abs).1, Real.pi_pos],
          by linarith [(abs_lt.mp hφ_abs).2, Real.pi_pos]⟩]
    exact hφ_abs
  have hw_sq : w ^ 2 = (‖x‖ : ℂ) ^ 2 * τ ^ (-(2 / (α : ℂ))) / 4 := by
    have hτ2 : (τ ^ (-(1 / (α : ℂ)))) ^ 2 = τ ^ (-(2 / (α : ℂ))) := by
      rw [← Complex.cpow_natCast (τ ^ (-(1 / (α : ℂ)))) 2, Nat.cast_ofNat,
        ← Complex.cpow_mul (2 : ℂ)
          (by rw [hlog_τ_im]; linarith [(abs_lt.mp hφ_abs).1, Real.pi_pos])
          (by rw [hlog_τ_im]; linarith [(abs_lt.mp hφ_abs).2, Real.pi_pos])]
      congr 1; ring
    dsimp [w]
    rw [show ((‖x‖ : ℂ) * τ ^ (-(1 / (α : ℂ))) / 2) ^ 2 =
        (((‖x‖ : ℂ) * τ ^ (-(1 / (α : ℂ)))) ^ 2) / 2 ^ 2 by ring,
      mul_pow, hτ2]
    norm_num
  have hpow_eq : w ^ (n + 2 * k) =
      ((‖x‖ : ℂ) ^ 2 * τ ^ (-(2 / (α : ℂ))) / 4) ^ ((n : ℂ) / 2 + (k : ℂ)) := by
    have hlog_w_im : (Complex.log w * (2 : ℂ)).im = 2 * w.arg := by
      conv_lhs => rw [← Complex.re_add_im (Complex.log w), Complex.log_im]
      simp [Complex.add_im, Complex.mul_im]; ring
    have hw_neg_pi : -Real.pi < (Complex.log w * (2 : ℂ)).im := by
      rw [hlog_w_im]; linarith [(abs_lt.mp hw_arg).1]
    have hw_le_pi : (Complex.log w * (2 : ℂ)).im ≤ Real.pi := by
      rw [hlog_w_im]; linarith [(abs_lt.mp hw_arg).2]
    calc w ^ (n + 2 * k) = w ^ ((2 : ℂ) * ((n : ℂ) / 2 + (k : ℂ))) := by
          rw [← Complex.cpow_natCast w (n + 2 * k)]; congr 1; push_cast; ring
      _ = (w ^ (2 : ℂ)) ^ ((n : ℂ) / 2 + (k : ℂ)) := Complex.cpow_mul _ hw_neg_pi hw_le_pi
      _ = (w ^ 2) ^ ((n : ℂ) / 2 + (k : ℂ)) := by rw [Complex.cpow_two]
      _ = ((‖x‖ : ℂ) ^ 2 * τ ^ (-(2 / (α : ℂ))) / 4) ^ ((n : ℂ) / 2 + (k : ℂ)) := by
          rw [hw_sq]
  rw [← hpow_eq]
  exact tendsto_residue_levyMellinBarnes_natPow hα_pos hn hx hτ k

private theorem levyKernel_ofReal_zero_eq {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) :
    levyKernel α n 0 (t : ℂ) =
      ((2 : ℂ) ^ (1 - (n : ℤ)) /
        ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (t : ℂ) ^ ((n : ℂ) / (α : ℂ)))) *
        (Complex.Gamma ((n : ℂ) / (α : ℂ)) / Complex.Gamma ((n : ℂ) / 2)) := by
  have hα_pos : 0 < α := by linarith
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨0, stdBasisVec n ⟨0, hn⟩, fun h ↦ by have hn0 := congr_arg norm h; simp at hn0⟩
  let f : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦ Complex.exp (-((t : ℂ) * ((‖ξ‖ ^ α : ℝ) : ℂ)))
  have hf_int : Integrable f volume := by
    simpa only [f, levySymbol_def, neg_mul] using integrable_levySymbol hα_pos n (by simpa using ht)
  have hrad : ∫ ξ : EuclideanSpace ℝ (Fin n), f ξ =
      ((∫ r in Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-t * r ^ α) : ℝ) : ℂ) *
        (((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ).toReal : ℂ) := by
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere f hf_int]
    have hcongr : EqOn
        (fun r : ℝ ↦ r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) •
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            f (r • (u : EuclideanSpace ℝ (Fin n)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
        (fun r : ℝ ↦ ((r ^ (n - 1) * Real.exp (-t * r ^ α) *
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ).toReal : ℝ) : ℂ))
        (Ioi 0) := fun r hr ↦ by
      have hr_pos : 0 < r := hr
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
      have hin : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          f (r • (u : EuclideanSpace ℝ (Fin n))) = (Real.exp (-t * r ^ α) : ℂ) := fun u ↦ by
        dsimp [f]
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere u, mul_one,
          Complex.ofReal_exp]
        push_cast; ring_nf
      simp only [hin, integral_const, Complex.real_smul, hfin, MeasureTheory.measureReal_def]
      push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_complex_ofReal (μ := volume.restrict (Ioi 0))
        (f := fun r : ℝ ↦ r ^ (n - 1) * Real.exp (-t * r ^ α) *
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ).toReal),
      integral_mul_const, Complex.ofReal_mul]
  have hsphere : (((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ).toReal : ℝ) =
      2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
    rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (by
      exact div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg Real.pi_pos.le _))
        (Real.Gamma_nonneg_of_nonneg (by positivity)))]
  have hgamma_int : ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-t * r ^ α) =
      t ^ (-(n : ℝ) / α) * (1 / α) * Real.Gamma ((n : ℝ) / α) := by
    have hq : -1 < ((n - 1 : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (n - 1)]
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := α) (q := ((n - 1 : ℕ) : ℝ)) hα_pos hq ht
    have hsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]; ring
    have hcongr : (fun r : ℝ ↦ r ^ (n - 1) * Real.exp (-t * r ^ α)) =
        fun r : ℝ ↦ r ^ ((n - 1 : ℕ) : ℝ) * Real.exp (-t * r ^ α) := by
      simp_rw [Real.rpow_natCast]
    rw [hcongr, h, hsub]
  rw [levyKernel_apply]
  have hzero : ∫ ξ : EuclideanSpace ℝ (Fin n),
      Complex.exp (Complex.I * (⟪(0 : EuclideanSpace ℝ (Fin n)), ξ⟫_ℝ : ℂ)) *
        Complex.exp (-(t : ℂ) * ((‖ξ‖ ^ α : ℝ) : ℂ)) =
      ∫ ξ : EuclideanSpace ℝ (Fin n), f ξ :=
    integral_congr_ae (Eventually.of_forall fun ξ ↦ by simp [f])
  rw [hzero, hrad, hsphere, hgamma_int, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have ht_ne : t ≠ 0 := ht.ne'
  have hG_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h2pi_pow : (2 * Real.pi) ^ (-(n : ℤ)) = (2 : ℝ) ^ (-(n : ℤ)) * Real.pi ^ (-(n : ℤ)) := by
    rw [← Real.rpow_intCast, Real.mul_rpow zero_le_two Real.pi_pos.le,
      Real.rpow_intCast, Real.rpow_intCast]
  have hpi_comb : Real.pi ^ (-(n : ℤ)) * Real.pi ^ ((n : ℝ) / 2) =
      (Real.pi ^ ((n : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_intCast, ← Real.rpow_add Real.pi_pos, ← Real.rpow_neg Real.pi_pos.le]
    congr 1; push_cast; ring
  have h2_comb : (2 : ℝ) ^ (-(n : ℤ)) * 2 = (2 : ℝ) ^ (1 - (n : ℤ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast (2 : ℝ) (1 - (n : ℤ)),
      ← Real.rpow_add_one two_ne_zero]
    congr 1; push_cast; ring
  have hreal_eq : (2 * Real.pi) ^ (-(n : ℤ)) * (t ^ (-(n : ℝ) / α) * (1 / α) *
      Real.Gamma ((n : ℝ) / α) * (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2))) =
      ((2 : ℝ) ^ (1 - (n : ℤ)) /
        (α * Real.pi ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) / α))) *
        (Real.Gamma ((n : ℝ) / α) / Real.Gamma ((n : ℝ) / 2)) := by
    rw [h2pi_pow, show -(n : ℝ) / α = -((n : ℝ) / α) by ring, Real.rpow_neg ht.le]
    calc (2 : ℝ) ^ (-(n : ℤ)) * Real.pi ^ (-(n : ℤ)) * ((t ^ ((n : ℝ) / α))⁻¹ * (1 / α) *
          Real.Gamma ((n : ℝ) / α) * (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)))
        = ((2 : ℝ) ^ (-(n : ℤ)) * 2) * (Real.pi ^ (-(n : ℤ)) * Real.pi ^ ((n : ℝ) / 2)) *
            ((t ^ ((n : ℝ) / α))⁻¹ * (1 / α)) *
            (Real.Gamma ((n : ℝ) / α) / Real.Gamma ((n : ℝ) / 2)) := by ring
      _ = (2 : ℝ) ^ (1 - (n : ℤ)) * (Real.pi ^ ((n : ℝ) / 2))⁻¹ *
            ((t ^ ((n : ℝ) / α))⁻¹ * α⁻¹) *
            (Real.Gamma ((n : ℝ) / α) / Real.Gamma ((n : ℝ) / 2)) := by
          rw [h2_comb, hpi_comb, one_div]
      _ = ((2 : ℝ) ^ (1 - (n : ℤ)) /
            (α * Real.pi ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) / α))) *
            (Real.Gamma ((n : ℝ) / α) / Real.Gamma ((n : ℝ) / 2)) := by
          field_simp [hα_pos.ne', hpi_ne, ht_ne]
  rw [hreal_eq]
  push_cast
  rw [Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_cpow ht.le,
    ← Complex.Gamma_ofReal ((n : ℝ) / α), ← Complex.Gamma_ofReal ((n : ℝ) / 2)]
  push_cast; rfl

private theorem levyKernel_ofReal_eq_foxWright11 {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    levyKernel α n x (t : ℂ) =
      ((2 : ℂ) ^ (1 - (n : ℤ)) /
        ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (t : ℂ) ^ ((n : ℂ) / (α : ℂ)))) *
        Complex.foxWright11 ((n : ℂ) / (α : ℂ)) (2 / α) ((n : ℂ) / 2) 1
          (-((‖x‖ : ℂ) ^ 2 * (t : ℂ) ^ (-(2 / (α : ℂ))) / 4)) := by
  by_cases hx : x = 0
  · subst hx
    rw [levyKernel_ofReal_zero_eq hα hn ht]
    simp only [norm_zero, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, zero_div, neg_zero, Complex.foxWright11_zero]
  · have hα_pos : 0 < α := by linarith
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hΔ : (-1 : ℝ) < 1 - 2 / α := by
      have : 2 / α < 2 := (div_lt_iff₀ hα_pos).mpr (by linarith)
      linarith
    have hsum_all := Real.hasSum_besselJ ((n : ℝ) / 2 - 1)
    let term_R : ℕ → ℝ → ℝ := fun k ρ ↦
      Real.exp (-t * (ρ / ‖x‖) ^ α) *
        (ρ ^ ((n : ℝ) / 2) * ((-1 : ℝ) ^ k * (ρ / 2) ^ (2 * k + ((n : ℝ) / 2 - 1)) /
          (k.factorial * Real.Gamma ((k : ℝ) + ((n : ℝ) / 2 - 1) + 1))))
    let F : ℕ → ℝ → ℂ := fun k ρ ↦ (term_R k ρ : ℂ)
    let b : ℝ := t * ‖x‖ ^ (-α)
    have hb_pos : 0 < b := mul_pos ht (Real.rpow_pos_of_pos hx_pos _)
    have hexp_eq : ∀ {ρ : ℝ}, 0 < ρ → t * (ρ / ‖x‖) ^ α = b * ρ ^ α := fun {ρ} hρ ↦ by
      dsimp [b]
      rw [div_eq_mul_inv, Real.mul_rpow hρ.le (inv_nonneg.mpr hx_pos.le),
        Real.inv_rpow hx_pos.le, Real.rpow_neg hx_pos.le]; ring
    have hterm_eq : ∀ (k : ℕ) {ρ : ℝ}, 0 < ρ →
        term_R k ρ = ((-1 : ℝ) ^ k * 2 ^ (-((2 * k : ℝ) + (n : ℝ) / 2 - 1)) /
          (k.factorial * Real.Gamma ((n : ℝ) / 2 + (k : ℝ)))) *
          (ρ ^ (2 * (k : ℝ) + (n : ℝ) - 1) * Real.exp (-b * ρ ^ α)) := fun k {ρ} hρ ↦ by
      dsimp [term_R]
      rw [show -t * (ρ / ‖x‖) ^ α = -(t * (ρ / ‖x‖) ^ α) by ring,
        hexp_eq hρ, Real.div_rpow hρ.le zero_le_two,
        div_eq_mul_inv (ρ ^ (2 * (k : ℝ) + ((n : ℝ) / 2 - 1))),
        ← Real.rpow_neg zero_le_two,
        show (k : ℝ) + ((n : ℝ) / 2 - 1) + 1 = (n : ℝ) / 2 + (k : ℝ) by ring]
      have hpow_ρ : ρ ^ ((n : ℝ) / 2) * ρ ^ (2 * (k : ℝ) + ((n : ℝ) / 2 - 1)) =
          ρ ^ (2 * (k : ℝ) + (n : ℝ) - 1) := by
        rw [← Real.rpow_add hρ]; congr 1; ring
      have hpow_2 : (2 : ℝ) ^ (-(2 * (k : ℝ) + ((n : ℝ) / 2 - 1))) =
          2 ^ (-((2 * k : ℝ) + (n : ℝ) / 2 - 1)) := by
        congr 1; ring
      calc Real.exp (-(b * ρ ^ α)) *
            (ρ ^ ((n : ℝ) / 2) * ((-1 : ℝ) ^ k * (ρ ^ (2 * (k : ℝ) + ((n : ℝ) / 2 - 1)) *
              (2 : ℝ) ^ (-(2 * (k : ℝ) + ((n : ℝ) / 2 - 1)))) /
              (k.factorial * Real.Gamma ((n : ℝ) / 2 + (k : ℝ)))))
          = ((-1 : ℝ) ^ k * (2 : ℝ) ^ (-(2 * (k : ℝ) + ((n : ℝ) / 2 - 1))) /
              (k.factorial * Real.Gamma ((n : ℝ) / 2 + (k : ℝ)))) *
              ((ρ ^ ((n : ℝ) / 2) * ρ ^ (2 * (k : ℝ) + ((n : ℝ) / 2 - 1))) *
                Real.exp (-b * ρ ^ α)) := by ring_nf
        _ = _ := by rw [hpow_ρ, hpow_2]
    have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioi 0)) := fun k ↦ by
      have hq : -1 < 2 * (k : ℝ) + (n : ℝ) - 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) k, Nat.one_le_cast (α := ℝ).mpr hn]
      have hdom_base :
          IntegrableOn (fun ρ : ℝ ↦ ρ ^ (2 * (k : ℝ) + (n : ℝ) - 1) * Real.exp (-b * ρ ^ α))
            (Ioi 0) volume := by
        by_contra hnot
        have hz : ∫ ρ in Ioi (0 : ℝ), ρ ^ (2 * (k : ℝ) + (n : ℝ) - 1) * Real.exp (-b * ρ ^ α) = 0 :=
          integral_undef hnot
        rw [integral_rpow_mul_exp_neg_mul_rpow hα_pos hq hb_pos] at hz
        exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hb_pos _) (one_div_pos.mpr hα_pos))
          (Real.Gamma_pos_of_pos (div_pos (by linarith) hα_pos))).ne' hz
      have hdom := hdom_base.const_mul
        ((-1 : ℝ) ^ k * 2 ^ (-((2 * k : ℝ) + (n : ℝ) / 2 - 1)) /
          (k.factorial * Real.Gamma ((n : ℝ) / 2 + (k : ℝ))))
      have hreal : Integrable (term_R k) (volume.restrict (Ioi 0)) :=
        IntegrableOn.congr_fun hdom (fun ρ hρ ↦ (hterm_eq k hρ).symm) measurableSet_Ioi
      exact hreal.ofReal
    have hF_norm_eval : ∀ k : ℕ, ∫ ρ in Ioi (0 : ℝ), ‖F k ρ‖ =
        (((2 : ℝ) ^ (1 - (n : ℝ)) * (2 ^ ((n : ℝ) / 2) * ‖x‖ ^ n) /
          (α * t ^ ((n : ℝ) / α))) *
          ‖Complex.foxWright11Coeff ((n : ℂ) / (α : ℂ)) (2 / α) ((n : ℂ) / 2) 1 k *
            (-((‖x‖ : ℂ) ^ 2 * (t : ℂ) ^ (-(2 / (α : ℂ))) / 4)) ^ k‖) := fun k ↦ by
      have hq : -1 < 2 * (k : ℝ) + (n : ℝ) - 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) k, Nat.one_le_cast (α := ℝ).mpr hn]
      have hcongr : EqOn (fun ρ : ℝ ↦ ‖F k ρ‖)
          (fun ρ : ℝ ↦ (2 ^ (-((2 * k : ℝ) + (n : ℝ) / 2 - 1)) /
            (k.factorial * Real.Gamma ((n : ℝ) / 2 + (k : ℝ)))) *
            (ρ ^ (2 * (k : ℝ) + (n : ℝ) - 1) * Real.exp (-b * ρ ^ α))) (Ioi 0) :=
        fun ρ hρ ↦ by
          dsimp [F]
          rw [Complex.norm_real, Real.norm_eq_abs, hterm_eq k hρ, abs_mul,
            abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos (Real.rpow_pos_of_pos two_pos _),
            abs_of_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
              (Real.Gamma_pos_of_pos (by positivity))),
            abs_of_pos (mul_pos (Real.rpow_pos_of_pos hρ _) (Real.exp_pos _))]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        integral_rpow_mul_exp_neg_mul_rpow hα_pos hq hb_pos]
      have hb_pow : b ^ (-(2 * (k : ℝ) + (n : ℝ) - 1 + 1) / α) =
          t ^ (-((n : ℝ) / α)) * t ^ (-((2 * (k : ℝ)) / α)) * ‖x‖ ^ (2 * k + n) := by
        have h1 : -(2 * (k : ℝ) + (n : ℝ) - 1 + 1) / α =
            -(((n : ℝ) + 2 * (k : ℝ)) / α) := by ring
        dsimp [b]
        rw [h1, Real.mul_rpow ht.le (Real.rpow_nonneg hx_pos.le _),
          ← Real.rpow_mul hx_pos.le,
          show -α * -(((n : ℝ) + 2 * (k : ℝ)) / α) = ((2 * k + n : ℕ) : ℝ) by
            push_cast; field_simp [hα_pos.ne']; ring,
          Real.rpow_natCast, show -(((n : ℝ) + 2 * (k : ℝ)) / α) =
            -((n : ℝ) / α) + -(2 * (k : ℝ) / α) by ring,
          Real.rpow_add ht]
      have hG_num_pos : 0 < Real.Gamma ((n : ℝ) / α + 2 / α * (k : ℝ)) :=
        Real.Gamma_pos_of_pos (by positivity)
      have hG_den_pos : 0 < Real.Gamma ((n : ℝ) / 2 + 1 * (k : ℝ)) :=
        Real.Gamma_pos_of_pos (by positivity)
      have hcoeff_norm :
          ‖Complex.foxWright11Coeff ((n : ℂ) / (α : ℂ)) (2 / α) ((n : ℂ) / 2) 1 k *
            (-((‖x‖ : ℂ) ^ 2 * (t : ℂ) ^ (-(2 / (α : ℂ))) / 4)) ^ k‖ =
          (Real.Gamma ((n : ℝ) / α + 2 / α * (k : ℝ)) /
            Real.Gamma ((n : ℝ) / 2 + 1 * (k : ℝ)) / k.factorial) *
            ((‖x‖ ^ 2 * t ^ (-(2 / α)) / 4) ^ k) := by
        rw [show ((n : ℂ) / (α : ℂ)) = (((n : ℝ) / α : ℝ) : ℂ) by push_cast; rfl,
          show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
          show -(2 / (α : ℂ)) = ((-(2 / α) : ℝ) : ℂ) by push_cast; rfl,
          norm_mul, Complex.foxWright11Coeff_ofReal, Complex.norm_real,
          Real.norm_of_nonneg (by positivity),
          norm_pow, norm_neg, norm_div, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hx_pos.le, ← Complex.ofReal_cpow ht.le, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), Complex.norm_ofNat]
      rw [hcoeff_norm, hb_pow, show (2 * (k : ℝ) + (n : ℝ) - 1 + 1) / α =
          (n : ℝ) / α + 2 / α * (k : ℝ) by ring]
      have h2_pow : (2 : ℝ) ^ (-((2 * (k : ℝ)) + (n : ℝ) / 2 - 1)) =
          2 ^ (1 - (n : ℝ) / 2) * (4⁻¹ : ℝ) ^ k := by
        rw [← Real.rpow_natCast (4⁻¹ : ℝ) k, show (4⁻¹ : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
        congr 1; ring
      have h2_split : (2 : ℝ) ^ (1 - (n : ℝ)) =
          (2 : ℝ) ^ (1 - (n : ℝ) / 2) * ((2 : ℝ) ^ ((n : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]; congr 1; ring
      rw [h2_pow, show 1 * (k : ℝ) = (k : ℝ) by ring,
        show t ^ (-((2 * (k : ℝ)) / α)) = (t ^ (-(2 / α))) ^ k by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; ring,
        show ‖x‖ ^ (2 * k + n) = (‖x‖ ^ 2) ^ k * ‖x‖ ^ n by rw [pow_add, pow_mul],
        Real.rpow_neg ht.le]
      have hdiv4 : ((4⁻¹ : ℝ) ^ k) = ((4 : ℝ) ^ k)⁻¹ := inv_pow 4 k
      have hmul4 : (‖x‖ ^ 2 * t ^ (-(2 / α)) / 4) ^ k =
          (‖x‖ ^ 2) ^ k * (t ^ (-(2 / α))) ^ k / 4 ^ k := by
        rw [div_pow, mul_pow]
      rw [hmul4, hdiv4]
      calc 2 ^ (1 - (n : ℝ) / 2) * ((4 : ℝ) ^ k)⁻¹ /
              (k.factorial * Real.Gamma ((n : ℝ) / 2 + k)) *
            ((t ^ ((n : ℝ) / α))⁻¹ * (t ^ (-(2 / α))) ^ k * ((‖x‖ ^ 2) ^ k * ‖x‖ ^ n) *
              (1 / α) * Real.Gamma ((n : ℝ) / α + 2 / α * k))
          = (2 ^ (1 - (n : ℝ) / 2) * ((2 : ℝ) ^ ((n : ℝ) / 2))⁻¹) *
              (2 ^ ((n : ℝ) / 2) * ‖x‖ ^ n) / (α * t ^ ((n : ℝ) / α)) *
              (Real.Gamma ((n : ℝ) / α + 2 / α * k) / Real.Gamma ((n : ℝ) / 2 + k) / k.factorial *
                ((‖x‖ ^ 2) ^ k * (t ^ (-(2 / α))) ^ k / 4 ^ k)) := by
            have h2n_ne : (2 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
            field_simp [h2n_ne]
        _ = _ := by rw [← h2_split]
    have hsum_norm : Summable fun k : ℕ ↦ ∫ ρ in Ioi (0 : ℝ), ‖F k ρ‖ := by
      simp_rw [hF_norm_eval]
      exact (Complex.summable_norm_foxWright11 (by positivity) zero_lt_one hΔ
        (-((‖x‖ : ℂ) ^ 2 * (t : ℂ) ^ (-(2 / (α : ℂ))) / 4))).mul_left _
    have htsum_eq : ∑' k : ℕ, ∫ ρ in Ioi (0 : ℝ), F k ρ =
        ∫ ρ in Ioi (0 : ℝ), ∑' k : ℕ, F k ρ :=
      MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm
    have hcongr_bessel : EqOn
        (fun ρ : ℝ ↦ Complex.exp (-(t : ℂ) * (((ρ / ‖x‖) ^ α : ℝ) : ℂ)) *
          ((ρ ^ ((n : ℝ) / 2) * Real.besselJ ((n : ℝ) / 2 - 1) ρ : ℝ) : ℂ))
        (fun ρ : ℝ ↦ ∑' k : ℕ, F k ρ) (Ioi 0) := fun ρ _ ↦ by
      have hterm_sum : HasSum (fun k : ℕ ↦ term_R k ρ)
          (Real.exp (-t * (ρ / ‖x‖) ^ α) *
            (ρ ^ ((n : ℝ) / 2) * Real.besselJ ((n : ℝ) / 2 - 1) ρ)) :=
        ((hsum_all ρ).mul_left (ρ ^ ((n : ℝ) / 2))).mul_left (Real.exp (-t * (ρ / ‖x‖) ^ α))
      change Complex.exp (-(t : ℂ) * (((ρ / ‖x‖) ^ α : ℝ) : ℂ)) *
          ((ρ ^ ((n : ℝ) / 2) * Real.besselJ ((n : ℝ) / 2 - 1) ρ : ℝ) : ℂ) =
          ∑' k : ℕ, (term_R k ρ : ℂ)
      rw [show -(t : ℂ) * (((ρ / ‖x‖) ^ α : ℝ) : ℂ) = ((-(t * (ρ / ‖x‖) ^ α) : ℝ) : ℂ) by
          push_cast; ring,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul,
        show Real.exp (-(t * (ρ / ‖x‖) ^ α)) *
            (ρ ^ ((n : ℝ) / 2) * Real.besselJ ((n : ℝ) / 2 - 1) ρ) =
          Real.exp (-t * (ρ / ‖x‖) ^ α) *
            (ρ ^ ((n : ℝ) / 2) * Real.besselJ ((n : ℝ) / 2 - 1) ρ) by ring_nf,
        ← hterm_sum.tsum_eq, Complex.ofReal_tsum]
    have hF_eval : ∀ k : ℕ, ∫ ρ in Ioi (0 : ℝ), F k ρ =
        (((2 : ℝ) ^ (1 - (n : ℝ)) * (2 ^ ((n : ℝ) / 2) * ‖x‖ ^ n) /
          (α * t ^ ((n : ℝ) / α)) : ℝ) : ℂ) *
          (Complex.foxWright11Coeff ((n : ℂ) / (α : ℂ)) (2 / α) ((n : ℂ) / 2) 1 k *
            (-((‖x‖ : ℂ) ^ 2 * (t : ℂ) ^ (-(2 / (α : ℂ))) / 4)) ^ k) := fun k ↦ by
      have hq : -1 < 2 * (k : ℝ) + (n : ℝ) - 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) k, Nat.one_le_cast (α := ℝ).mpr hn]
      have hreal_int : ∫ ρ in Ioi (0 : ℝ), term_R k ρ =
          ((2 : ℝ) ^ (1 - (n : ℝ)) * (2 ^ ((n : ℝ) / 2) * ‖x‖ ^ n) /
            (α * t ^ ((n : ℝ) / α))) *
            ((Real.Gamma ((n : ℝ) / α + 2 / α * k) /
                Real.Gamma ((n : ℝ) / 2 + 1 * k) / k.factorial) *
              (-((‖x‖ ^ 2 * t ^ (-(2 / α)) / 4))) ^ k) := by
        rw [setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ hterm_eq k hρ,
          integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow hα_pos hq hb_pos]
        have hb_pow : b ^ (-(2 * (k : ℝ) + (n : ℝ) - 1 + 1) / α) =
            (t ^ ((n : ℝ) / α))⁻¹ * (t ^ (-(2 / α))) ^ k * ((‖x‖ ^ 2) ^ k * ‖x‖ ^ n) := by
          dsimp [b]
          rw [show -(2 * (k : ℝ) + (n : ℝ) - 1 + 1) / α =
              -(((n : ℝ) + 2 * (k : ℝ)) / α) by ring,
            Real.mul_rpow ht.le (Real.rpow_nonneg hx_pos.le _), ← Real.rpow_mul hx_pos.le,
            show -α * -(((n : ℝ) + 2 * (k : ℝ)) / α) = ((2 * k + n : ℕ) : ℝ) by
              push_cast; field_simp [hα_pos.ne']; ring,
            Real.rpow_natCast, show -(((n : ℝ) + 2 * (k : ℝ)) / α) =
              -((n : ℝ) / α) + -(2 * (k : ℝ) / α) by ring,
            Real.rpow_add ht, Real.rpow_neg ht.le, show t ^ (-((2 * (k : ℝ)) / α)) =
              (t ^ (-(2 / α))) ^ k by
              rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; ring,
            show ‖x‖ ^ (2 * k + n) = (‖x‖ ^ 2) ^ k * ‖x‖ ^ n by rw [pow_add, pow_mul]]
        have h2_pow : (2 : ℝ) ^ (-((2 * (k : ℝ)) + (n : ℝ) / 2 - 1)) =
            2 ^ (1 - (n : ℝ) / 2) * (4⁻¹ : ℝ) ^ k := by
          rw [← Real.rpow_natCast (4⁻¹ : ℝ) k, show (4⁻¹ : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
          congr 1; ring
        have h2_split : (2 : ℝ) ^ (1 - (n : ℝ)) =
            (2 : ℝ) ^ (1 - (n : ℝ) / 2) * ((2 : ℝ) ^ ((n : ℝ) / 2))⁻¹ := by
          rw [← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]; congr 1; ring
        have h2n_ne : (2 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
        rw [hb_pow, h2_pow, show (2 * (k : ℝ) + (n : ℝ) - 1 + 1) / α =
            (n : ℝ) / α + 2 / α * k by ring,
          show 1 * (k : ℝ) = (k : ℝ) by ring, h2_split]
        have h4 : (4⁻¹ : ℝ) ^ k = (4 ^ k)⁻¹ := inv_pow 4 k
        have hneg_pow : (-((‖x‖ ^ 2) * (t ^ (-(2 / α))) / 4)) ^ k =
            (-1 : ℝ) ^ k * ((‖x‖ ^ 2) ^ k * (t ^ (-(2 / α))) ^ k / 4 ^ k) := by
          rw [show -(‖x‖ ^ 2 * t ^ (-(2 / α)) / 4) =
            (-1) * (‖x‖ ^ 2 * t ^ (-(2 / α)) / 4) by ring, mul_pow, div_pow, mul_pow]
        rw [h4, hneg_pow]
        field_simp [h2n_ne]
      dsimp only [F]
      rw [integral_complex_ofReal (f := term_R k) (μ := volume.restrict (Ioi 0)), hreal_int,
        Complex.ofReal_mul, Complex.ofReal_mul,
        show ((n : ℂ) / (α : ℂ)) = (((n : ℝ) / α : ℝ) : ℂ) by push_cast; rfl,
        show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.foxWright11Coeff_ofReal]
      congr 1
      push_cast
      rw [show -(2 / (α : ℂ)) = ((-(2 / α) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_cpow ht.le]
    rw [levyKernel_eq_sphericalBessel hα_pos hn hx (by simpa using ht : 0 < (t : ℂ).re),
      setIntegral_congr_fun measurableSet_Ioi hcongr_bessel, ← htsum_eq]
    simp_rw [hF_eval]
    rw [tsum_mul_left, ← Complex.foxWright11_apply, ← mul_assoc, ← Complex.ofReal_mul]
    congr 1
    have h2n_ne : (2 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hx_ne : ‖x‖ ^ n ≠ 0 := pow_ne_zero n hx_pos.ne'
    have hpi_ne : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have ht_ne : t ^ ((n : ℝ) / α) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    have h2pi_rpow : (2 * Real.pi) ^ ((n : ℝ) / 2) =
        (2 : ℝ) ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) :=
      Real.mul_rpow zero_le_two Real.pi_pos.le
    have h2_int_eq : (2 : ℝ) ^ (1 - (n : ℝ)) = (2 : ℝ) ^ (1 - (n : ℤ)) := by
      rw [← Real.rpow_intCast (2 : ℝ) (1 - (n : ℤ))]; congr 1; push_cast; ring
    have hreal_pre : (((2 * Real.pi) ^ ((n : ℝ) / 2) * ‖x‖ ^ n)⁻¹) *
        ((2 : ℝ) ^ (1 - (n : ℝ)) * (2 ^ ((n : ℝ) / 2) * ‖x‖ ^ n) / (α * t ^ ((n : ℝ) / α))) =
        (2 : ℝ) ^ (1 - (n : ℤ)) / (α * Real.pi ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) / α)) := by
      rw [h2pi_rpow, h2_int_eq]
      field_simp [h2n_ne, hx_ne, hpi_ne, hα_pos.ne', ht_ne]
    rw [hreal_pre]
    push_cast
    rw [Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_cpow ht.le]
    push_cast; rfl

/-- Closed ${}_1\Psi_1$ Fox–Wright series representation of $K_{\alpha,n}(x, \tau)$ (Eq. (28))
across $\alpha > 1$, $n \ge 1$, $x \in \mathbb{R}^n$, and $\mathrm{Re}(\tau) > 0$. -/
theorem levyKernel_eq_foxWright11 {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {τ : ℂ} (hτ : 0 < τ.re) :
    levyKernel α n x τ =
      ((2 : ℂ) ^ (1 - (n : ℤ)) /
        ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * τ ^ ((n : ℂ) / (α : ℂ)))) *
        Complex.foxWright11 ((n : ℂ) / (α : ℂ)) (2 / α) ((n : ℂ) / 2) 1
          (-((‖x‖ : ℂ) ^ 2 * τ ^ (-(2 / (α : ℂ))) / 4)) := by
  have hα_pos : 0 < α := by linarith
  have hΔ : (-1 : ℝ) < 1 - 2 / α := by
    have : 2 / α < 2 := (div_lt_iff₀ hα_pos).mpr (by linarith)
    linarith
  let RHS : ℂ → ℂ := fun w ↦
    ((2 : ℂ) ^ (1 - (n : ℤ)) /
      ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * w ^ ((n : ℂ) / (α : ℂ)))) *
      Complex.foxWright11 ((n : ℂ) / (α : ℂ)) (2 / α) ((n : ℂ) / 2) 1
        (-((‖x‖ : ℂ) ^ 2 * w ^ (-(2 / (α : ℂ))) / 4))
  have hRHS_ana : AnalyticOnNhd ℂ RHS {w : ℂ | 0 < w.re} := by
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hopen
    have hw_slit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw
    have hd_pow1 : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ ((n : ℂ) / (α : ℂ))) w :=
      differentiableAt_id.cpow_const hw_slit
    have hd_pow2 : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ (-(2 / (α : ℂ)))) w :=
      differentiableAt_id.cpow_const hw_slit
    have hden_ne : (α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * w ^ ((n : ℂ) / (α : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hα_pos.ne') ?_) ?_
      · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
        exact Complex.exp_ne_zero _
      · rw [Complex.cpow_def_of_ne_zero hw_ne]; exact Complex.exp_ne_zero _
    have hd_arg : DifferentiableAt ℂ (fun u : ℂ ↦ -((‖x‖ : ℂ) ^ 2 * u ^ (-(2 / (α : ℂ))) / 4)) w :=
      ((hd_pow2.const_mul _).div_const _).neg
    have hd_fw : DifferentiableAt ℂ
        (fun u : ℂ ↦ Complex.foxWright11 ((n : ℂ) / (α : ℂ)) (2 / α) ((n : ℂ) / 2) 1
          (-((‖x‖ : ℂ) ^ 2 * u ^ (-(2 / (α : ℂ))) / 4))) w :=
      (Complex.differentiable_foxWright11 (by positivity) zero_lt_one hΔ _).comp w hd_arg
    exact ((differentiableAt_const _).div
      (hd_pow1.const_mul ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2))) hden_ne |>.mul
      hd_fw).differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), levyKernel α n x z = RHS z := by
    let seq : ℕ → ℂ := fun k ↦ ((1 + ((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have hlim : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
      · have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp
          (by simpa using tendsto_const_nhds.add h0)
      · intro heq
        have hre := Complex.ofReal_injective heq
        have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ :=
          inv_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one)
        linarith
    exact hlim.frequently ((Eventually.of_forall fun k : ℕ ↦
      levyKernel_ofReal_eq_foxWright11 hα hn x
        (add_pos zero_lt_one (inv_pos.mpr (by positivity)) :
          0 < 1 + ((k : ℝ) + 1)⁻¹)).frequently)
  exact (analyticOnNhd_levyKernel_tau hα_pos n x).eqOn_of_preconnected_of_frequently_eq hRHS_ana
    (convex_halfSpace_re_gt 0).isPreconnected (by simp) hfreq hτ

/-- Infinite residue-sum expansion of $K_{\alpha,n}(x, \tau)$ for $\alpha > 1$, $n \ge 1$,
$x \neq 0$, and $\mathrm{Re}(\tau) > 0$. -/
theorem levyKernel_eq_tsum_residues {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {τ : ℂ} (hτ : 0 < τ.re) :
    levyKernel α n x τ =
      (1 / ((α : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (‖x‖ : ℂ) ^ n)) *
        ∑' k : ℕ, ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
          (2 * Complex.Gamma (((n : ℂ) + 2 * (k : ℂ)) / (α : ℂ)) /
            Complex.Gamma ((n : ℂ) / 2 + (k : ℂ))) *
          ((‖x‖ : ℂ) ^ 2 * τ ^ (-(2 / (α : ℂ))) / 4) ^ ((n : ℂ) / 2 + (k : ℂ)) := by
  have hα_pos : 0 < α := by linarith
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hτ_ne : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  let u : ℂ := (‖x‖ : ℂ) ^ 2 * τ ^ (-(2 / (α : ℂ))) / 4
  have hu_ne : u ≠ 0 := by
    refine div_ne_zero (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx_pos.ne')) ?_)
      (by norm_num)
    rw [Complex.cpow_def_of_ne_zero hτ_ne]; exact Complex.exp_ne_zero _
  have hu_half : u ^ ((n : ℂ) / 2) =
      ((‖x‖ : ℂ) / 2) ^ n * τ ^ (-((n : ℂ) / (α : ℂ))) := by
    let z₀ : ℂ := (‖x‖ : ℂ) * τ ^ (-(1 / (α : ℂ))) / 2
    have hτ_arg : |τ.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hτ)
    have hinv : α⁻¹ ≤ 1 := (inv_le_one_iff₀).mpr (Or.inr hα.le)
    have hφ_abs : |-α⁻¹ * τ.arg| < Real.pi / 2 := by
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hα_pos)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hinv).trans_lt hτ_arg
    have hlog_τ : Complex.log τ * -(1 / (α : ℂ)) =
        ((-α⁻¹ * (Complex.log τ).re : ℝ) : ℂ) + ((-α⁻¹ * τ.arg : ℝ) : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im (Complex.log τ), Complex.log_im]
      push_cast; field_simp [hα_pos.ne']; ring
    have hlog_τ_im : (Complex.log τ * -(1 / (α : ℂ))).im = -α⁻¹ * τ.arg := by
      rw [hlog_τ, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, mul_zero,
        add_zero]
    have hτ2 : (τ ^ (-(1 / (α : ℂ)))) ^ 2 = τ ^ (-(2 / (α : ℂ))) := by
      rw [← Complex.cpow_natCast (τ ^ (-(1 / (α : ℂ)))) 2, Nat.cast_ofNat,
        ← Complex.cpow_mul (2 : ℂ)
          (by rw [hlog_τ_im]; linarith [(abs_lt.mp hφ_abs).1, Real.pi_pos])
          (by rw [hlog_τ_im]; linarith [(abs_lt.mp hφ_abs).2, Real.pi_pos])]
      congr 1; ring
    have hτn : (τ ^ (-(1 / (α : ℂ)))) ^ n = τ ^ (-((n : ℂ) / (α : ℂ))) := by
      rw [← Complex.cpow_natCast (τ ^ (-(1 / (α : ℂ)))) n,
        ← Complex.cpow_mul (n : ℂ)
          (by rw [hlog_τ_im]; linarith [(abs_lt.mp hφ_abs).1, Real.pi_pos])
          (by rw [hlog_τ_im]; linarith [(abs_lt.mp hφ_abs).2, Real.pi_pos])]
      congr 1; ring
    have hz₀_sq : z₀ ^ 2 = u := by
      dsimp [z₀, u]
      rw [show ((‖x‖ : ℂ) * τ ^ (-(1 / (α : ℂ))) / 2) ^ 2 =
          (((‖x‖ : ℂ) * τ ^ (-(1 / (α : ℂ)))) ^ 2) / 2 ^ 2 by ring,
        mul_pow, hτ2]
      norm_num
    let R : ℝ := ‖x‖ / 2 * Real.exp (-α⁻¹ * Real.log ‖τ‖)
    have hR_pos : 0 < R := by positivity
    have hz₀_eq : z₀ = (R : ℂ) * Complex.exp (((-α⁻¹ * τ.arg : ℝ) : ℂ) * Complex.I) := by
      dsimp [z₀, R]
      rw [Complex.cpow_def_of_ne_zero hτ_ne, ← Complex.log_re, hlog_τ, Complex.exp_add,
        ← Complex.ofReal_exp]
      push_cast; ring
    have hz₀_arg : |z₀.arg| < Real.pi / 2 := by
      rw [hz₀_eq, Complex.arg_real_mul _ hR_pos, Complex.arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr
          ⟨by linarith [(abs_lt.mp hφ_abs).1, Real.pi_pos],
            by linarith [(abs_lt.mp hφ_abs).2, Real.pi_pos]⟩]
      exact hφ_abs
    have hlog_z0_im : (Complex.log z₀ * (2 : ℂ)).im = 2 * z₀.arg := by
      conv_lhs => rw [← Complex.re_add_im (Complex.log z₀), Complex.log_im]
      simp [Complex.add_im, Complex.mul_im]; ring
    have hz0_neg_pi : -Real.pi < (Complex.log z₀ * (2 : ℂ)).im := by
      rw [hlog_z0_im]; linarith [(abs_lt.mp hz₀_arg).1]
    have hz0_le_pi : (Complex.log z₀ * (2 : ℂ)).im ≤ Real.pi := by
      rw [hlog_z0_im]; linarith [(abs_lt.mp hz₀_arg).2]
    have hpow_z0 : (z₀ ^ 2) ^ ((n : ℂ) / 2) = z₀ ^ n := by
      rw [← Complex.cpow_natCast z₀ 2, Nat.cast_ofNat,
        ← Complex.cpow_mul ((n : ℂ) / 2) hz0_neg_pi hz0_le_pi,
        show (2 : ℂ) * ((n : ℂ) / 2) = (n : ℂ) by ring, Complex.cpow_natCast]
    rw [← hz₀_sq, hpow_z0]
    dsimp [z₀]
    rw [show (‖x‖ : ℂ) * τ ^ (-(1 / (α : ℂ))) / 2 =
        ((‖x‖ : ℂ) / 2) * τ ^ (-(1 / (α : ℂ))) by ring, mul_pow, hτn]
  rw [levyKernel_eq_foxWright11 hα hn x hτ, Complex.foxWright11_apply, ← tsum_mul_left,
    ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [Complex.foxWright11Coeff_apply]
  have hu_pow : u ^ ((n : ℂ) / 2 + (k : ℂ)) = u ^ ((n : ℂ) / 2) * u ^ k := by
    rw [Complex.cpow_add _ _ hu_ne, Complex.cpow_natCast]
  have h2_ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hpi_ne : (Real.pi : ℂ) ^ ((n : ℂ) / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    exact Complex.exp_ne_zero _
  have hx_ne : (‖x‖ : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hx_pos.ne')
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  have hτ_pow_ne : τ ^ ((n : ℂ) / (α : ℂ)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hτ_ne]; exact Complex.exp_ne_zero _
  have hτ_inv : τ ^ (-((n : ℂ) / (α : ℂ))) = (τ ^ ((n : ℂ) / (α : ℂ)))⁻¹ :=
    Complex.cpow_neg τ _
  have h2_int : (2 : ℂ) ^ (1 - (n : ℤ)) = 2 * ((2 : ℂ) ^ n)⁻¹ := by
    rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast, div_eq_mul_inv]
  rw [hu_pow, hu_half, hτ_inv, h2_int, div_pow, ← mul_assoc,
    show (-((‖x‖ : ℂ) ^ 2 * τ ^ (-(2 / (α : ℂ))) / 4)) ^ k = (-1 : ℂ) ^ k * u ^ k by
      dsimp only [u]; rw [← neg_one_mul, mul_pow]]
  rw [show (n : ℂ) / (α : ℂ) + ((2 / α : ℝ) : ℂ) * (k : ℂ) =
      ((n : ℂ) + 2 * (k : ℂ)) / (α : ℂ) by push_cast; ring,
    show (n : ℂ) / 2 + ((1 : ℝ) : ℂ) * (k : ℂ) = (n : ℂ) / 2 + (k : ℂ) by push_cast; ring]
  field_simp [h2_ne, hpi_ne, hx_ne, hα_ne, hτ_pow_ne]

private theorem skewTime_cpow_ofReal {t θ c : ℝ} (ht : 0 < t) (hθ : |θ| < 1) :
    ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) ^ (c : ℂ) =
      ((t ^ c : ℝ) : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2 * (c : ℂ)) := by
  let φ : ℝ := Real.pi * θ / 2
  have hφ_abs : |φ| < Real.pi / 2 := by
    dsimp [φ]
    rw [abs_div, abs_mul, abs_two, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  let w : ℂ := (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hw_eq : (t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2) = w := by
    dsimp [w, φ]; push_cast; ring_nf
  have hw_ne : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') (Complex.exp_ne_zero _)
  have hw_norm : ‖w‖ = t := by
    dsimp [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hw_arg : w.arg = φ := by
    dsimp [w]
    rw [Complex.arg_real_mul _ ht, Complex.arg_exp_mul_I,
      (toIocMod_eq_self Real.two_pi_pos).mpr
        ⟨by linarith [(abs_lt.mp hφ_abs).1, Real.pi_pos],
          by linarith [(abs_lt.mp hφ_abs).2, Real.pi_pos]⟩]
  rw [hw_eq, Complex.cpow_def_of_ne_zero hw_ne]
  have hlog : Complex.log w * (c : ℂ) =
      ((c * Real.log t : ℝ) : ℂ) + (Complex.I * Real.pi * θ / 2 * (c : ℂ)) := by
    conv_lhs => rw [← Complex.re_add_im (Complex.log w), Complex.log_re, hw_norm,
      Complex.log_im, hw_arg]
    dsimp [φ]; push_cast; ring
  rw [hlog, Complex.exp_add, ← Complex.ofReal_exp, mul_comm c (Real.log t),
    ← Real.rpow_def_of_pos ht]

/-- Closed ${}_1\Psi_1$ Fox–Wright series for rotated complex time
$\tau = t e^{i \pi \theta / 2}$ (Remark 5, with $t^{-2/\alpha}$). -/
theorem levyKernel_skewTime_eq_foxWright11 {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n)
    {t θ : ℝ} (ht : 0 < t) (hθ : |θ| < 1) (x : EuclideanSpace ℝ (Fin n)) :
    levyKernel α n x ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) =
      (((2 : ℝ) ^ (1 - (n : ℤ)) / (α * Real.pi ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) / α)) : ℝ) : ℂ) *
        (Complex.exp (-(Complex.I * Real.pi * θ / α * ((n : ℂ) / 2))) *
          Complex.foxWright11 ((n : ℂ) / (α : ℂ)) (2 / α) ((n : ℂ) / 2) 1
            (-(((‖x‖ ^ 2 * t ^ (-(2 / α)) / 4 : ℝ) : ℂ) *
              Complex.exp (-(Complex.I * Real.pi * θ / α))))) := by
  have hτ_re := re_skewTime_pos ht hθ
  have h1 : ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) ^ ((n : ℂ) / (α : ℂ)) =
      ((t ^ ((n : ℝ) / α) : ℝ) : ℂ) *
        Complex.exp (Complex.I * Real.pi * θ / α * ((n : ℂ) / 2)) := by
    rw [show (n : ℂ) / (α : ℂ) = (((n : ℝ) / α : ℝ) : ℂ) by push_cast; rfl,
      skewTime_cpow_ofReal ht hθ]
    congr 2; push_cast; ring
  have h2 : ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) ^ (-(2 / (α : ℂ))) =
      ((t ^ (-(2 / α)) : ℝ) : ℂ) * Complex.exp (-(Complex.I * Real.pi * θ / α)) := by
    rw [show -(2 / (α : ℂ)) = ((-(2 / α) : ℝ) : ℂ) by push_cast; rfl,
      skewTime_cpow_ofReal ht hθ]
    congr 2; push_cast; ring
  rw [levyKernel_eq_foxWright11 hα hn x hτ_re, h1, h2]
  have h2_cast : (2 : ℂ) ^ (1 - (n : ℤ)) = (((2 : ℝ) ^ (1 - (n : ℤ)) : ℝ) : ℂ) := by
    push_cast; rfl
  have hpi_cast : (Real.pi : ℂ) ^ ((n : ℂ) / 2) = ((Real.pi ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow Real.pi_pos.le]
  rw [h2_cast, hpi_cast]
  have h_arg : -((‖x‖ : ℂ) ^ 2 * (((t ^ (-(2 / α)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * Real.pi * θ / α))) / 4) =
      -(((‖x‖ ^ 2 * t ^ (-(2 / α)) / 4 : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * Real.pi * θ / α))) := by
    push_cast; ring
  rw [h_arg]
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hpi_ne : ((Real.pi ^ ((n : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have ht_ne : ((t ^ ((n : ℝ) / α) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht _).ne'
  have hexp_ne : Complex.exp (Complex.I * Real.pi * θ / α * ((n : ℂ) / 2)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hexp_inv : (Complex.exp (Complex.I * Real.pi * θ / α * ((n : ℂ) / 2)))⁻¹ =
      Complex.exp (-(Complex.I * Real.pi * θ / α * ((n : ℂ) / 2))) :=
    (Complex.exp_neg _).symm
  have hsplit : (((2 : ℝ) ^ (1 - (n : ℤ)) : ℝ) : ℂ) /
        ((α : ℂ) * ((Real.pi ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          (((t ^ ((n : ℝ) / α) : ℝ) : ℂ) *
            Complex.exp (Complex.I * Real.pi * θ / α * ((n : ℂ) / 2)))) *
        Complex.foxWright11 ((n : ℂ) / (α : ℂ)) (2 / α) ((n : ℂ) / 2) 1
          (-(((‖x‖ ^ 2 * t ^ (-(2 / α)) / 4 : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * Real.pi * θ / α)))) =
      (((2 : ℝ) ^ (1 - (n : ℤ)) : ℝ) : ℂ) /
          ((α : ℂ) * ((Real.pi ^ ((n : ℝ) / 2) : ℝ) : ℂ) * ((t ^ ((n : ℝ) / α) : ℝ) : ℂ)) *
          (Complex.exp (-(Complex.I * Real.pi * θ / α * ((n : ℂ) / 2))) *
            Complex.foxWright11 ((n : ℂ) / (α : ℂ)) (2 / α) ((n : ℂ) / 2) 1
              (-(((‖x‖ ^ 2 * t ^ (-(2 / α)) / 4 : ℝ) : ℂ) *
                Complex.exp (-(Complex.I * Real.pi * θ / α))))) := by
    rw [← hexp_inv]
    field_simp [hα_ne, hpi_ne, ht_ne, hexp_ne]
  have hrhs_eq : (((2 : ℝ) ^ (1 - (n : ℤ)) : ℝ) : ℂ) /
        ((α : ℂ) * ((Real.pi ^ ((n : ℝ) / 2) : ℝ) : ℂ) * ((t ^ ((n : ℝ) / α) : ℝ) : ℂ)) =
      (((2 : ℝ) ^ (1 - (n : ℤ)) / (α * Real.pi ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) / α)) : ℝ) :
        ℂ) := by
    push_cast; rfl
  rw [hsplit, hrhs_eq]

/-- Expanded infinite-series representation for rotated complex time
$\tau = t e^{i \pi \theta / 2}$ (Remark 5, with corrected $t^{-2/\alpha}$). -/
theorem levyKernel_skewTime_eq_tsum {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n)
    {t θ : ℝ} (ht : 0 < t) (hθ : |θ| < 1) (x : EuclideanSpace ℝ (Fin n)) :
    levyKernel α n x ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) =
      (((2 : ℝ) ^ (1 - (n : ℤ)) / (α * Real.pi ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) / α)) : ℝ) : ℂ) *
        ∑' k : ℕ, (Complex.Gamma (((n : ℂ) + 2 * (k : ℂ)) / (α : ℂ)) /
          Complex.Gamma ((n : ℂ) / 2 + (k : ℂ))) *
          ((-(((‖x‖ ^ 2 * t ^ (-(2 / α)) / 4 : ℝ) : ℂ))) ^ k *
            Complex.exp (-(Complex.I * (Real.pi * θ / α) * ((n : ℂ) / 2 + (k : ℂ)))) /
              (k.factorial : ℂ)) := by
  rw [levyKernel_skewTime_eq_foxWright11 hα hn ht hθ x, Complex.foxWright11_apply, ← tsum_mul_left]
  refine congrArg _ (congrArg tsum (funext fun k ↦ ?_))
  rw [Complex.foxWright11Coeff_apply,
    show ((1 : ℝ) : ℂ) * (k : ℂ) = (k : ℂ) by push_cast; ring,
    show (n : ℂ) / (α : ℂ) + (2 / α : ℝ) * (k : ℂ) = ((n : ℂ) + 2 * (k : ℂ)) / (α : ℂ) by
      push_cast; ring,
    show -(((‖x‖ ^ 2 * t ^ (-(2 / α)) / 4 : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * Real.pi * θ / α))) =
      (-(((‖x‖ ^ 2 * t ^ (-(2 / α)) / 4 : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * Real.pi * θ / α)) by ring,
    mul_pow, ← Complex.exp_nat_mul,
    show Complex.exp (-(Complex.I * Real.pi * θ / α * ((n : ℂ) / 2))) *
        (Complex.Gamma (((n : ℂ) + 2 * (k : ℂ)) / (α : ℂ)) /
          Complex.Gamma ((n : ℂ) / 2 + (k : ℂ)) / (k.factorial : ℂ) *
          ((-(((‖x‖ ^ 2 * t ^ (-(2 / α)) / 4 : ℝ) : ℂ))) ^ k *
            Complex.exp ((k : ℂ) * -(Complex.I * Real.pi * θ / α)))) =
      (Complex.Gamma (((n : ℂ) + 2 * (k : ℂ)) / (α : ℂ)) /
        Complex.Gamma ((n : ℂ) / 2 + (k : ℂ))) *
        ((-(((‖x‖ ^ 2 * t ^ (-(2 / α)) / 4 : ℝ) : ℂ))) ^ k *
          (Complex.exp (-(Complex.I * Real.pi * θ / α * ((n : ℂ) / 2))) *
            Complex.exp ((k : ℂ) * -(Complex.I * Real.pi * θ / α))) / (k.factorial : ℂ)) by ring,
    ← Complex.exp_add]
  congr 4; ring

/-- Counterexample showing that replacing $t^{-2/\alpha}$ by $\tau^{-2/\alpha}$ in the displayed
${}_1\Psi_1$ formula of Remark 5 (`arXiv:2104.01500v2`, line 565) fails on admissible parameters
$m = 1, \alpha = 3, \theta = 1/2, t = 1, n = 1$. -/
theorem exists_admissible_skewTime_typo_ne_levyKernel :
    ∃ (m : ℕ) (α θ t : ℝ) (n : ℕ), 1 ≤ m ∧ 1 < α ∧ 1 ≤ n ∧
      IsAdmissibleOrderSkewness m α θ ∧ 0 < t ∧ |θ| < 1 ∧
      ∃ x : EuclideanSpace ℝ (Fin n), x ≠ 0 ∧
        let τ : ℂ := (t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)
        levyKernel α n x τ ≠
          (((2 : ℝ) ^ (1 - (n : ℤ)) / (α * Real.pi ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) / α)) : ℝ) :
              ℂ) *
            (Complex.exp (-(Complex.I * Real.pi * θ / α * ((n : ℂ) / 2))) *
              Complex.foxWright11 ((n : ℂ) / (α : ℂ)) (2 / α) ((n : ℂ) / 2) 1
                (-(((‖x‖ : ℂ) ^ 2 * τ ^ (-(2 / (α : ℂ))) / 4) *
                  Complex.exp (-(Complex.I * Real.pi * θ / α))))) := by
  refine ⟨1, 3, 1 / 2, 1, 1, le_rfl, by norm_num, le_rfl, ?_, zero_lt_one, by norm_num, ?_⟩
  · rw [isAdmissibleOrderSkewness_iff]
    norm_num
  · by_contra hcontra
    push Not at hcontra
    let F : ℂ → ℂ := Complex.foxWright11 ((1 : ℂ) / 3) (2 / 3) ((1 : ℂ) / 2) 1
    let e₁ : ℂ := Complex.exp (-(Complex.I * Real.pi / 6))
    let e₂ : ℂ := Complex.exp (-(Complex.I * Real.pi / 3))
    let τ : ℂ := (1 : ℂ) * Complex.exp (Complex.I * Real.pi * (1 / 2 : ℝ) / 2)
    have hτ2 : τ ^ (-(2 / (3 : ℂ))) = e₁ := by
      dsimp [τ, e₁]
      rw [show -(2 / (3 : ℂ)) = ((-(2 / 3) : ℝ) : ℂ) by push_cast; rfl,
        show (1 : ℂ) * Complex.exp (Complex.I * Real.pi * ((1 / 2 : ℝ) : ℂ) / 2) =
          ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * Real.pi * ((1 / 2 : ℝ) : ℂ) / 2) by rfl,
        skewTime_cpow_ofReal (θ := 1 / 2) zero_lt_one (by norm_num),
        Real.one_rpow, Complex.ofReal_one, one_mul]
      congr 2; push_cast; ring
    have he₂_eq : τ ^ (-(2 / (3 : ℂ))) *
        Complex.exp (-(Complex.I * Real.pi * ((1 / 2 : ℝ) : ℂ) / 3)) = e₂ := by
      rw [hτ2]
      dsimp [e₁, e₂]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hF_agree : ∀ u : ℝ, 0 < u → F ((u : ℂ) * (-e₁)) = F ((u : ℂ) * (-e₂)) := by
      intro u hu
      let r : ℝ := 2 * √u
      have hr_pos : 0 < r := mul_pos two_pos (Real.sqrt_pos.mpr hu)
      let x : EuclideanSpace ℝ (Fin 1) := r • stdBasisVec 1 0
      have hx_ne : x ≠ 0 := smul_ne_zero hr_pos.ne' (by
        intro h0
        have := congrArg norm h0
        rw [norm_stdBasisVec, norm_zero] at this
        norm_num at this)
      have hx_norm : ‖x‖ = r := by
        rw [norm_smul, norm_stdBasisVec, mul_one, Real.norm_of_nonneg hr_pos.le]
      have hx_sq : ‖x‖ ^ 2 / 4 = u := by
        rw [hx_norm]; dsimp [r]; rw [mul_pow, Real.sq_sqrt hu.le]; ring
      have heq := hcontra x hx_ne
      dsimp only at heq
      rw [not_not, levyKernel_skewTime_eq_foxWright11 (α := 3) (n := 1) (t := 1) (θ := 1 / 2)
        (by norm_num) le_rfl zero_lt_one (by norm_num) x] at heq
      have hpre_ne : (((2 : ℝ) ^ (1 - (1 : ℤ)) /
          (3 * Real.pi ^ ((1 : ℝ) / 2) * (1 : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * Real.pi * ((1 / 2 : ℝ) : ℂ) / 3 * ((1 : ℂ) / 2))) ≠ 0 := by
        refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero ?_ ?_)) (Complex.exp_ne_zero _)
        · norm_num
        · positivity
      have heq' :
          Complex.foxWright11 ((1 : ℂ) / (3 : ℝ)) (2 / 3) ((1 : ℂ) / 2) 1
            (-(((‖x‖ ^ 2 * (1 : ℝ) ^ (-(2 / (3 : ℝ))) / 4 : ℝ) : ℂ) *
              Complex.exp (-(Complex.I * Real.pi * ((1 / 2 : ℝ) : ℂ) / (3 : ℝ))))) =
          Complex.foxWright11 ((1 : ℂ) / (3 : ℝ)) (2 / 3) ((1 : ℂ) / 2) 1
            (-(((‖x‖ : ℂ) ^ 2 * τ ^ (-(2 / (3 : ℂ))) / 4) *
              Complex.exp (-(Complex.I * Real.pi * ((1 / 2 : ℝ) : ℂ) / (3 : ℝ))))) := by
        refine mul_left_cancel₀ hpre_ne ?_
        rw [← mul_assoc] at heq
        exact by simpa only [τ, Nat.cast_one, mul_assoc, Complex.ofReal_ofNat,
          Complex.ofReal_one] using heq
      have h1_arg : -(((‖x‖ ^ 2 * (1 : ℝ) ^ (-(2 / (3 : ℝ))) / 4 : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * Real.pi * ((1 / 2 : ℝ) : ℂ) / 3))) = (u : ℂ) * (-e₁) := by
        rw [Real.one_rpow, mul_one, ← hx_sq]
        dsimp [e₁]; push_cast; ring_nf
      have h2_arg : -(((‖x‖ : ℂ) ^ 2 * τ ^ (-(2 / (3 : ℂ))) / 4) *
          Complex.exp (-(Complex.I * Real.pi * ((1 / 2 : ℝ) : ℂ) / 3))) = (u : ℂ) * (-e₂) := by
        rw [show (‖x‖ : ℂ) ^ 2 * τ ^ (-(2 / (3 : ℂ))) / 4 *
            Complex.exp (-(Complex.I * Real.pi * ((1 / 2 : ℝ) : ℂ) / 3)) =
            (((‖x‖ ^ 2 / 4 : ℝ) : ℂ) * (τ ^ (-(2 / (3 : ℂ))) *
              Complex.exp (-(Complex.I * Real.pi * ((1 / 2 : ℝ) : ℂ) / 3)))) by push_cast; ring,
          hx_sq, he₂_eq]
        ring
      dsimp only [F]
      rw [← h1_arg, ← h2_arg]
      exact heq'
    have hps := Complex.hasFPowerSeriesOnBall_foxWright11
      (a := ((1 : ℂ) / 3)) (α := 2 / 3) (b := ((1 : ℂ) / 2)) (β := 1)
      (by norm_num) zero_lt_one (by norm_num)
    have hderiv_F : HasDerivAt F
        (Complex.foxWright11Coeff ((1 : ℂ) / 3) (2 / 3) ((1 : ℂ) / 2) 1 1) 0 := by
      have h1 := hps.hasFPowerSeriesAt.hasDerivAt
      simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, pow_one, mul_one]
        using h1
    let c₁ : ℂ := Complex.foxWright11Coeff ((1 : ℂ) / 3) (2 / 3) ((1 : ℂ) / 2) 1 1
    have hd1 : HasDerivAt (fun u : ℝ ↦ F ((u : ℂ) * (-e₁))) (c₁ * (-e₁)) 0 := by
      have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * (-e₁)) (1 * (-e₁)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (-e₁)
      have hderiv_F' : HasDerivAt F c₁ ((0 : ℝ) * (-e₁) : ℂ) := by
        simpa only [Complex.ofReal_zero, zero_mul] using hderiv_F
      have hcomp : HasDerivAt (fun u : ℝ ↦ F ((u : ℂ) * (-e₁))) ((1 * (-e₁)) • c₁) 0 :=
        HasDerivAt.scomp (0 : ℝ) hderiv_F' hlin
      rwa [one_mul, smul_eq_mul, mul_comm] at hcomp
    have hd2 : HasDerivAt (fun u : ℝ ↦ F ((u : ℂ) * (-e₂))) (c₁ * (-e₂)) 0 := by
      have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * (-e₂)) (1 * (-e₂)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (-e₂)
      have hderiv_F' : HasDerivAt F c₁ ((0 : ℝ) * (-e₂) : ℂ) := by
        simpa only [Complex.ofReal_zero, zero_mul] using hderiv_F
      have hcomp : HasDerivAt (fun u : ℝ ↦ F ((u : ℂ) * (-e₂))) ((1 * (-e₂)) • c₁) 0 :=
        HasDerivAt.scomp (0 : ℝ) hderiv_F' hlin
      rwa [one_mul, smul_eq_mul, mul_comm] at hcomp
    have hs1 := hd1.tendsto_slope_zero_right
    have hs2 := hd2.tendsto_slope_zero_right
    have hs_eq : (fun t : ℝ ↦ t⁻¹ • (F ((↑(0 + t) : ℂ) * (-e₁)) - F ((0 : ℂ) * (-e₁)))) =ᶠ[𝓝[>] 0]
        (fun t : ℝ ↦ t⁻¹ • (F ((↑(0 + t) : ℂ) * (-e₂)) - F ((0 : ℂ) * (-e₂)))) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [zero_add, hF_agree u hu]
      simp only [zero_mul]
    have hderiv_eq : c₁ * (-e₁) = c₁ * (-e₂) := tendsto_nhds_unique (hs1.congr' hs_eq) hs2
    have hc₁_ne : c₁ ≠ 0 := by
      dsimp [c₁]
      rw [Complex.foxWright11Coeff_apply]
      have hnum : Complex.Gamma ((1 : ℂ) / 3 + ((2 / 3 : ℝ) : ℂ) * (1 : ℕ)) = 1 := by
        rw [show (1 : ℂ) / 3 + ((2 / 3 : ℝ) : ℂ) * (1 : ℕ) = 1 by push_cast; ring,
          Complex.Gamma_one]
      have hden : Complex.Gamma ((1 : ℂ) / 2 + ((1 : ℝ) : ℂ) * (1 : ℕ)) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by simp; norm_num)
      rw [hnum]
      exact div_ne_zero (div_ne_zero one_ne_zero hden) (by simp)
    have he_eq : e₁ = e₂ := neg_inj.mp (mul_left_cancel₀ hc₁_ne hderiv_eq)
    have hre := congrArg Complex.re he_eq
    have hre1 : e₁.re = Real.cos (Real.pi / 6) := by
      dsimp [e₁]
      rw [show -(Complex.I * Real.pi / 6) = ((-(Real.pi / 6) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hre2 : e₂.re = Real.cos (Real.pi / 3) := by
      dsimp [e₂]
      rw [show -(Complex.I * Real.pi / 3) = ((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [hre1, hre2, Real.cos_pi_div_six, Real.cos_pi_div_three] at hre
    have hsq : (√(3 : ℝ) / 2) ^ 2 = (1 / 2 : ℝ) ^ 2 := congrArg (· ^ 2) hre
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- Gaussian heat kernel specialization at $\alpha = 2$ and $\tau = t > 0$:
$K_{2,n}(x, t) = (4 \pi t)^{-n/2} e^{-\|x\|^2 / (4 t)}$. -/
theorem levyKernel_two_eq_heatKernel {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 < t) :
    levyKernel 2 n x (t : ℂ) =
      (((4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / (4 * t))) : ℝ) : ℂ) := by
  have hτ : 0 < (t : ℂ).re := by simpa using ht
  have hre_pos : 0 < ((n : ℂ) / 2).re := by
    rw [show (n : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    positivity
  rw [levyKernel_eq_foxWright11 (α := 2) (by norm_num) hn x hτ,
    show (2 : ℂ) / ((2 : ℝ) : ℂ) = (1 : ℂ) by norm_num,
    show (2 : ℝ) / 2 = (1 : ℝ) by norm_num,
    show ((n : ℂ) / ((2 : ℝ) : ℂ)) = ((n : ℂ) / 2) by rfl,
    Complex.foxWright11_self_eq_exp_of_re_pos hre_pos zero_le_one]
  have hexp_arg : -((‖x‖ : ℂ) ^ 2 * (t : ℂ) ^ (-(1 : ℂ)) / 4) =
      ((-(‖x‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
    rw [Complex.cpow_neg_one]
    push_cast; ring
  have hpre : (2 : ℂ) ^ (1 - (n : ℤ)) /
      ((2 : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (t : ℂ) ^ ((n : ℂ) / 2)) =
      (((4 * Real.pi * t) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) := by
    have h4pi_eq : (4 * Real.pi * t) ^ (-(n : ℝ) / 2) =
        (2 : ℝ) ^ (-(n : ℝ)) * Real.pi ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) := by
      rw [Real.mul_rpow (by positivity) ht.le, Real.mul_rpow zero_le_four Real.pi_pos.le,
        show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
        show 2 * (-(n : ℝ) / 2) = -(n : ℝ) by ring]
    rw [h4pi_eq, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow zero_le_two, Complex.ofReal_cpow Real.pi_pos.le,
      Complex.ofReal_cpow ht.le]
    have h2n : (2 : ℂ) ^ (1 - (n : ℤ)) / (2 : ℂ) = (2 : ℂ) ^ (-(n : ℂ)) := by
      rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast, div_div, mul_comm ((2 : ℂ) ^ n),
        ← div_div, div_self two_ne_zero, one_div, ← Complex.cpow_natCast (2 : ℂ) n,
        ← Complex.cpow_neg]
    have hpi : ((Real.pi : ℂ) ^ ((n : ℂ) / 2))⁻¹ = (Real.pi : ℂ) ^ ((-(n : ℝ) / 2 : ℝ) : ℂ) := by
      rw [← Complex.cpow_neg]; congr 1; push_cast; ring
    have ht' : ((t : ℂ) ^ ((n : ℂ) / 2))⁻¹ = (t : ℂ) ^ ((-(n : ℝ) / 2 : ℝ) : ℂ) := by
      rw [← Complex.cpow_neg]; congr 1; push_cast; ring
    rw [show (2 : ℂ) ^ (1 - (n : ℤ)) /
        ((2 : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (t : ℂ) ^ ((n : ℂ) / 2)) =
        ((2 : ℂ) ^ (1 - (n : ℤ)) / (2 : ℂ)) *
          ((Real.pi : ℂ) ^ ((n : ℂ) / 2))⁻¹ * ((t : ℂ) ^ ((n : ℂ) / 2))⁻¹ by ring,
      h2n, hpi, ht', Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  rw [hexp_arg, ← Complex.ofReal_exp]
  rw [show ((2 : ℂ) ^ (1 - (n : ℤ)) /
      (((2 : ℝ) : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (t : ℂ) ^ ((n : ℂ) / 2))) =
      ((2 : ℂ) ^ (1 - (n : ℤ)) /
      ((2 : ℂ) * (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (t : ℂ) ^ ((n : ℂ) / 2))) by rfl,
    hpre, Complex.ofReal_mul]

end Papers.arxiv_2104_01500
