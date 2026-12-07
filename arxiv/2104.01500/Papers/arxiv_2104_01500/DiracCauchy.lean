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

public import Papers.arxiv_2104_01500.LevyKernel
public import Papers.arxiv_2104_01500.RieszHilbert
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Fundamental Solutions of the Space-Fractional Dirac Cauchy Problem (Theorem 1)

This module formalizes Section 1.2 (Theorem 1, Remarks 1 and 2) and Section 4.1 of Nelson
Faustino, *On Fundamental Solutions of Higher-Order Space-Fractional Dirac equations*
(`arXiv:2104.01500v2`):

* `spaceFracDiracSymbol`: the Fourier-space symbol
  $e^{-t e^{i\pi\theta/2}|\xi|^\alpha} \chi_-(\xi) +
   e^{-t e^{-i\pi\theta/2}|\xi|^\alpha} \chi_+(\xi)$, its initial condition at $t = 0$, its
  exponential power-series expansion (Eq. (33)), its Fourier-space evolution ODE (Eq. (32)), and
  its $L^\infty$/$L^1$/$L^p$ estimates on the closed and open admissibility regimes.
* `spaceFracDiracKernel`, `spaceFracDiracDist`, `levyKernelProjPlusDist`,
  `levyKernelProjMinusDist`: the physical-space fundamental solution $\Phi_\alpha(x, t; \theta)$
  and its tempered-distribution extension (together with the distributional projections
  $\frac{1}{2}(I \pm \mathcal{H})K_{\alpha,n}(\cdot, \tau)$) across the full closed admissibility
  range $|\theta| \le \min\{\alpha - 2m, 2m + 2 - \alpha\}$ and $t \ge 0$, **Theorem 1** in
  $\mathcal{S}'$ (closed range), pointwise and Bochner $L^p$ forms on $|\theta| < 1$,
  verification of the space-fractional Dirac Cauchy problem (Eq. (7)) both pointwise and in
  $\mathcal{S}'$, and specializations at $\theta = 0$ and $\alpha = 2m$.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2104_01500

open MeasureTheory Complex Filter Set
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal SchwartzMap TemperedDistribution
  FourierTransform Topology

/-! ### 1. Fourier-Space Cauchy Problem & Exponential Representation (Section 4.1) -/

/-- Fourier-space symbol of the space-fractional Dirac fundamental solution
$\Phi_\alpha(\cdot, t; \theta)$:
$e^{-t e^{i\pi\theta/2}|\xi|^\alpha}\chi_-(\xi) +
e^{-t e^{-i\pi\theta/2}|\xi|^\alpha}\chi_+(\xi)$. -/
noncomputable def spaceFracDiracSymbol (α : ℝ) (n : ℕ) (t θ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ComplexClifford n :=
  levySymbol α n ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) ξ • rieszProjNeg n ξ +
    levySymbol α n ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)) ξ • rieszProjPos n ξ

theorem spaceFracDiracSymbol_def (α : ℝ) (n : ℕ) (t θ : ℝ) :
    spaceFracDiracSymbol α n t θ = fun ξ ↦
      levySymbol α n ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) ξ • rieszProjNeg n ξ +
        levySymbol α n ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)) ξ •
          rieszProjPos n ξ := by rfl

@[simp] theorem spaceFracDiracSymbol_apply (α : ℝ) (n : ℕ) (t θ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    spaceFracDiracSymbol α n t θ ξ =
      levySymbol α n ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) ξ • rieszProjNeg n ξ +
        levySymbol α n ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)) ξ •
          rieszProjPos n ξ := by rfl

theorem spaceFracDiracSymbol_zero_time (α : ℝ) (n : ℕ) (θ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    spaceFracDiracSymbol α n 0 θ ξ = 1 := by
  rw [spaceFracDiracSymbol_apply, levySymbol_apply, levySymbol_apply, Complex.ofReal_zero,
    zero_mul, neg_zero, zero_mul, Complex.exp_zero, one_smul]
  have h0 : -(0 * Complex.exp (-Complex.I * Real.pi * θ / 2)) * ((‖ξ‖ ^ α : ℝ) : ℂ) = 0 := by simp
  rw [h0, Complex.exp_zero, one_smul, add_comm, rieszProjPos_add_rieszProjNeg]

theorem spaceFracDiracSymbol_zero_xi {α : ℝ} (hα : 0 < α) (n : ℕ) (t θ : ℝ) :
    spaceFracDiracSymbol α n t θ 0 = 1 := by
  rw [spaceFracDiracSymbol_apply, levySymbol_zero_xi hα, levySymbol_zero_xi hα, one_smul,
    one_smul, add_comm, rieszProjPos_add_rieszProjNeg]

theorem spaceFracDiracSymbol_theta_zero (α : ℝ) (n : ℕ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    spaceFracDiracSymbol α n t 0 ξ =
      algebraMap ℂ (ComplexClifford n) (levySymbol α n (t : ℂ) ξ) := by
  rw [spaceFracDiracSymbol_apply, Complex.ofReal_zero, mul_zero, zero_div]
  have hneg0 : -Complex.I * (Real.pi : ℂ) * 0 / 2 = 0 := by simp
  rw [hneg0, Complex.exp_zero, mul_one, ← smul_add, add_comm (rieszProjNeg n ξ),
    rieszProjPos_add_rieszProjNeg, Algebra.algebraMap_eq_smul_one]

/-- Exponential series representation (Eq. 33) of `spaceFracDiracSymbol` for $\xi \neq 0$. -/
theorem spaceFracDiracSymbol_eq_tsum (α : ℝ) (n : ℕ) (t θ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    spaceFracDiracSymbol α n t θ ξ =
      ∑' k : ℕ, ((-1 : ℂ) ^ k * (t : ℂ) ^ k * ((‖ξ‖ ^ α : ℝ) : ℂ) ^ k / (k.factorial : ℂ)) •
        (Complex.exp (Complex.I * Real.pi * θ / 2) • rieszProjNeg n ξ +
          Complex.exp (-Complex.I * Real.pi * θ / 2) • rieszProjPos n ξ) ^ k := by
  let z₁ : ℂ := -((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) * ((‖ξ‖ ^ α : ℝ) : ℂ)
  let z₂ : ℂ := -((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)) * ((‖ξ‖ ^ α : ℝ) : ℂ)
  have hexp : spaceFracDiracSymbol α n t θ ξ = NormedSpace.exp (z₁ • rieszProjNeg n ξ +
      z₂ • rieszProjPos n ξ) := by
    rw [exp_rieszProj_linear_comb n hξ z₁ z₂, spaceFracDiracSymbol_apply, levySymbol_apply,
      levySymbol_apply]
  let c : ℂ := -((t : ℂ) * ((‖ξ‖ ^ α : ℝ) : ℂ))
  have hfac : z₁ • rieszProjNeg n ξ + z₂ • rieszProjPos n ξ =
      c • (Complex.exp (Complex.I * Real.pi * θ / 2) • rieszProjNeg n ξ +
        Complex.exp (-Complex.I * Real.pi * θ / 2) • rieszProjPos n ξ) := by
    rw [smul_add, smul_smul, smul_smul]; congr 2 <;> (dsimp [z₁, z₂, c]; ring)
  rw [hexp, hfac, congr_fun (NormedSpace.exp_eq_tsum ℂ) _]
  refine tsum_congr fun k ↦ ?_
  rw [smul_pow, smul_smul]; congr 1
  dsimp [c]; rw [div_eq_inv_mul, neg_mul_eq_neg_mul, neg_pow]; ring

/-- Exponential formula $\exp(-t|\xi|^\alpha (e^{i\pi\theta/2}\chi_-(\xi) +
e^{-i\pi\theta/2}\chi_+(\xi)))$ for `spaceFracDiracSymbol` at $\xi \neq 0$. -/
theorem spaceFracDiracSymbol_eq_exp (α : ℝ) (n : ℕ) (t θ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    spaceFracDiracSymbol α n t θ ξ =
      NormedSpace.exp ((-(t : ℂ) * ((‖ξ‖ ^ α : ℝ) : ℂ)) •
        (Complex.exp (Complex.I * Real.pi * θ / 2) • rieszProjNeg n ξ +
          Complex.exp (-Complex.I * Real.pi * θ / 2) • rieszProjPos n ξ)) := by
  let z₁ : ℂ := -((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) * ((‖ξ‖ ^ α : ℝ) : ℂ)
  let z₂ : ℂ := -((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)) * ((‖ξ‖ ^ α : ℝ) : ℂ)
  rw [spaceFracDiracSymbol_apply, levySymbol_apply, levySymbol_apply,
    ← exp_rieszProj_linear_comb n hξ z₁ z₂]
  congr 1; rw [smul_add, smul_smul, smul_smul]; congr 2 <;> (dsimp [z₁, z₂]; ring)

/-- Exact Fourier-space evolution ODE (Eq. 32) in idempotent form for $\xi \neq 0$. -/
theorem hasDerivAt_spaceFracDiracSymbol_time_idem (α : ℝ) (n : ℕ) (t θ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ spaceFracDiracSymbol α n s θ ξ)
      (-(‖ξ‖ ^ α : ℝ) • (Complex.exp (Complex.I * Real.pi * θ / 2) • rieszProjNeg n ξ +
        Complex.exp (-Complex.I * Real.pi * θ / 2) • rieszProjPos n ξ) *
        spaceFracDiracSymbol α n t θ ξ) t := by
  let ePos : ℂ := Complex.exp (Complex.I * Real.pi * θ / 2)
  let eNeg : ℂ := Complex.exp (-Complex.I * Real.pi * θ / 2)
  let r : ℂ := ((‖ξ‖ ^ α : ℝ) : ℂ)
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-((s : ℂ) * ePos) * r))
      (-(ePos * r) * Complex.exp (-((t : ℂ) * ePos) * r)) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ -((s : ℂ) * ePos) * r) (-(ePos * r)) t := by
      have hid := (hasDerivAt_id t).ofReal_comp
      simpa using ((hid.mul_const ePos).neg).mul_const r
    convert ha.cexp using 1; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-((s : ℂ) * eNeg) * r))
      (-(eNeg * r) * Complex.exp (-((t : ℂ) * eNeg) * r)) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ -((s : ℂ) * eNeg) * r) (-(eNeg * r)) t := by
      have hid := (hasDerivAt_id t).ofReal_comp
      simpa using ((hid.mul_const eNeg).neg).mul_const r
    convert ha.cexp using 1; ring
  have hsum := (h1.smul_const (rieszProjNeg n ξ)).add (h2.smul_const (rieszProjPos n ξ))
  convert hsum using 1
  · ext s; simp [spaceFracDiracSymbol_apply, levySymbol_apply, ePos, eNeg, r]
  · rw [spaceFracDiracSymbol_apply, levySymbol_apply, levySymbol_apply]
    simp only [ePos, eNeg, r]
    rw [neg_smul, ← neg_smul (‖ξ‖ ^ α : ℝ), RCLike.real_smul_eq_coe_smul (K := ℂ), smul_add,
      smul_smul, smul_smul, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, rieszProjNeg_sq n hξ, rieszProjPos_sq n hξ,
      rieszProjNeg_mul_rieszProjPos n hξ, rieszProjPos_mul_rieszProjNeg n hξ, smul_zero, smul_zero,
      add_zero, zero_add]
    congr 2 <;> (congr 1; dsimp [ePos, eNeg, r]; push_cast; ring)

/-- Exact Fourier-space evolution ODE (Eq. 32) in polar Riesz–Hilbert form for $\xi \neq 0$. -/
theorem hasDerivAt_spaceFracDiracSymbol_time (α : ℝ) (n : ℕ) (t θ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ spaceFracDiracSymbol α n s θ ξ)
      (-(‖ξ‖ ^ α : ℝ) • ((Real.cos (Real.pi * θ / 2) : ℂ) • (1 : ComplexClifford n) +
        (Complex.I * Real.sin (Real.pi * θ / 2)) • rieszHilbertSymbol n ξ) *
        spaceFracDiracSymbol α n t θ ξ) t := by
  rw [polar_rieszHilbertSymbol_eq_rieszProj]
  exact hasDerivAt_spaceFracDiracSymbol_time_idem α n t θ hξ

private theorem measurable_rieszProjNeg (n : ℕ) : Measurable (rieszProjNeg n) := by
  rw [funext (rieszProjNeg_eq_add_rieszHilbertSymbol n)]
  exact (measurable_const.add (measurable_rieszHilbertSymbol n)).const_smul (2⁻¹ : ℂ)

private theorem measurable_rieszProjPos (n : ℕ) : Measurable (rieszProjPos n) := by
  rw [funext (rieszProjPos_eq_sub_rieszHilbertSymbol n)]
  exact (measurable_const.sub (measurable_rieszHilbertSymbol n)).const_smul (2⁻¹ : ℂ)

theorem measurable_spaceFracDiracSymbol (α : ℝ) (n : ℕ) (t θ : ℝ) :
    Measurable (spaceFracDiracSymbol α n t θ) := by
  rw [spaceFracDiracSymbol_def]
  have hm1 : Measurable (levySymbol α n ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2))) :=
    by
      rw [levySymbol_def]
      exact Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_norm.pow_const α)))
  have hm2 : Measurable (levySymbol α n ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2))) :=
    by
      rw [levySymbol_def]
      exact Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_norm.pow_const α)))
  exact (hm1.smul (measurable_rieszProjNeg n)).add (hm2.smul (measurable_rieszProjPos n))

theorem continuousOn_spaceFracDiracSymbol {α : ℝ} (hα : 0 < α) (n : ℕ) (t θ : ℝ) :
    ContinuousOn (spaceFracDiracSymbol α n t θ) {0}ᶜ := by
  rw [spaceFracDiracSymbol_def]
  have hcont_vec : Continuous (cliffordVec n) :=
    (cliffordVec n).continuous_of_finiteDimensional
  have hcont_proj : ContinuousOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (‖ξ‖ : ℂ)⁻¹ • cliffordVec n ξ) {0}ᶜ :=
    ((Complex.continuous_ofReal.comp continuous_norm).continuousOn.inv₀
      fun ξ hξ ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)).smul
      hcont_vec.continuousOn
  have hneg_c : ContinuousOn (rieszProjNeg n) {0}ᶜ := by
    rw [funext (rieszProjNeg_apply n)]
    have hsmul : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (2⁻¹ : ℂ) • (1 - (Complex.I * (‖ξ‖ : ℂ)⁻¹) • cliffordVec n ξ)) =
        fun ξ ↦ (2⁻¹ : ℂ) • (1 - Complex.I • ((‖ξ‖ : ℂ)⁻¹ • cliffordVec n ξ)) :=
      funext fun ξ ↦ by rw [smul_smul]
    rw [hsmul]
    exact ((continuousOn_const.sub (hcont_proj.const_smul Complex.I)).const_smul (2⁻¹ : ℂ))
  have hpos_c : ContinuousOn (rieszProjPos n) {0}ᶜ := by
    rw [funext (rieszProjPos_apply n)]
    have hsmul : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (2⁻¹ : ℂ) • (1 + (Complex.I * (‖ξ‖ : ℂ)⁻¹) • cliffordVec n ξ)) =
        fun ξ ↦ (2⁻¹ : ℂ) • (1 + Complex.I • ((‖ξ‖ : ℂ)⁻¹ • cliffordVec n ξ)) :=
      funext fun ξ ↦ by rw [smul_smul]
    rw [hsmul]
    exact ((continuousOn_const.add (hcont_proj.const_smul Complex.I)).const_smul (2⁻¹ : ℂ))
  exact ((continuous_levySymbol hα n _).continuousOn.smul hneg_c).add
    ((continuous_levySymbol hα n _).continuousOn.smul hpos_c)

theorem norm_rieszProjNeg_le (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : ‖rieszProjNeg n ξ‖ ≤ 1 := by
  rw [rieszProjNeg_eq_add_rieszHilbertSymbol, norm_smul, norm_inv, Complex.norm_ofNat]
  calc (2⁻¹ : ℝ) * ‖(1 : ComplexClifford n) + rieszHilbertSymbol n ξ‖
      ≤ (2⁻¹ : ℝ) * (‖(1 : ComplexClifford n)‖ + ‖rieszHilbertSymbol n ξ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (2⁻¹ : ℝ) * (1 + 1) := by
        gcongr
        · rw [norm_one_complexClifford]
        · exact norm_rieszHilbertSymbol_le n ξ
    _ = 1 := by norm_num

theorem norm_rieszProjPos_le (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : ‖rieszProjPos n ξ‖ ≤ 1 := by
  rw [rieszProjPos_eq_sub_rieszHilbertSymbol, norm_smul, norm_inv, Complex.norm_ofNat]
  calc (2⁻¹ : ℝ) * ‖(1 : ComplexClifford n) - rieszHilbertSymbol n ξ‖
      ≤ (2⁻¹ : ℝ) * (‖(1 : ComplexClifford n)‖ + ‖rieszHilbertSymbol n ξ‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ (2⁻¹ : ℝ) * (1 + 1) := by
        gcongr
        · rw [norm_one_complexClifford]
        · exact norm_rieszHilbertSymbol_le n ξ
    _ = 1 := by norm_num

/-- Uniform norm bound $\left\|\mathcal{F}\Phi_\alpha(\xi, t; \theta)\right\| \le 2$ across the
closed admissibility range $2m \le \alpha < 2m + 2$,
$|\theta| \le \min\{\alpha - 2m, 2m + 2 - \alpha\}$, and $t \ge 0$. -/
theorem norm_spaceFracDiracSymbol_le {m : ℕ} {α θ t : ℝ} (n : ℕ)
    (hadm : IsAdmissibleOrderSkewness m α θ) (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖spaceFracDiracSymbol α n t θ ξ‖ ≤ 2 := by
  rw [spaceFracDiracSymbol_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h1 : ‖levySymbol α n ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) ξ‖ ≤ 1 :=
    norm_levySymbol_le_one α n (re_skewTime_nonneg_of_isAdmissible hadm ht) ξ
  have h2 : ‖levySymbol α n ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)) ξ‖ ≤ 1 :=
    norm_levySymbol_le_one α n (re_skewTime_neg_nonneg_of_isAdmissible hadm ht) ξ
  have hb1 : ‖levySymbol α n ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) ξ‖ *
      ‖rieszProjNeg n ξ‖ ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul h1 (norm_rieszProjNeg_le n ξ) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hb2 : ‖levySymbol α n ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)) ξ‖ *
      ‖rieszProjPos n ξ‖ ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul h2 (norm_rieszProjPos_le n ξ) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  linarith

theorem memLp_spaceFracDiracSymbol_top {m : ℕ} {α θ t : ℝ} (n : ℕ)
    (hadm : IsAdmissibleOrderSkewness m α θ) (ht : 0 ≤ t) :
    MemLp (spaceFracDiracSymbol α n t θ) ∞ volume :=
  memLp_top_of_bound (measurable_spaceFracDiracSymbol α n t θ).aestronglyMeasurable 2
    (Eventually.of_forall (norm_spaceFracDiracSymbol_le n hadm ht))

theorem norm_spaceFracDiracSymbol_le_of_pos {α : ℝ} (n : ℕ) {t θ : ℝ} (_ht : 0 < t)
    (_hθ : |θ| < 1) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖spaceFracDiracSymbol α n t θ ξ‖ ≤
      2 * Real.exp (-(t * Real.cos (Real.pi * θ / 2)) * ‖ξ‖ ^ α) := by
  rw [spaceFracDiracSymbol_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_levySymbol, norm_levySymbol, re_skewTime_eq, re_skewTime_neg_eq]
  have hn1 : Real.exp (-(t * Real.cos (Real.pi * θ / 2)) * ‖ξ‖ ^ α) * ‖rieszProjNeg n ξ‖ ≤
      Real.exp (-(t * Real.cos (Real.pi * θ / 2)) * ‖ξ‖ ^ α) :=
    mul_le_of_le_one_right (Real.exp_nonneg _) (norm_rieszProjNeg_le n ξ)
  have hn2 : Real.exp (-(t * Real.cos (Real.pi * θ / 2)) * ‖ξ‖ ^ α) * ‖rieszProjPos n ξ‖ ≤
      Real.exp (-(t * Real.cos (Real.pi * θ / 2)) * ‖ξ‖ ^ α) :=
    mul_le_of_le_one_right (Real.exp_nonneg _) (norm_rieszProjPos_le n ξ)
  linarith

theorem integrable_rpow_mul_norm_spaceFracDiracSymbol {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (n : ℕ) {t θ : ℝ} (ht : 0 < t) (hθ : |θ| < 1) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖ξ‖ ^ β * ‖spaceFracDiracSymbol α n t θ ξ‖) volume := by
  have hc : 0 < t * Real.cos (Real.pi * θ / 2) := by
    rw [← re_skewTime_eq]; exact re_skewTime_pos ht hθ
  have hmeas : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ β * ‖spaceFracDiracSymbol α n t θ ξ‖) volume :=
    ((measurable_norm.pow_const β).mul
      (continuous_norm.measurable.comp
        (measurable_spaceFracDiracSymbol α n t θ))).aestronglyMeasurable
  refine ((integrable_rpow_mul_exp_neg_rpow hα hc hβ).const_mul 2).mono' hmeas
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (norm_nonneg _))]
  calc ‖ξ‖ ^ β * ‖spaceFracDiracSymbol α n t θ ξ‖
      ≤ ‖ξ‖ ^ β * (2 * Real.exp (-(t * Real.cos (Real.pi * θ / 2)) * ‖ξ‖ ^ α)) :=
        mul_le_mul_of_nonneg_left (norm_spaceFracDiracSymbol_le_of_pos n ht hθ ξ)
          (Real.rpow_nonneg (norm_nonneg _) _)
    _ = 2 * (‖ξ‖ ^ β * Real.exp (-(t * Real.cos (Real.pi * θ / 2)) * ‖ξ‖ ^ α)) := by ring

theorem integrable_spaceFracDiracSymbol {α : ℝ} (hα : 0 < α) (n : ℕ) {t θ : ℝ}
    (ht : 0 < t) (hθ : |θ| < 1) :
    Integrable (spaceFracDiracSymbol α n t θ) volume := by
  refine (integrable_norm_iff
    (measurable_spaceFracDiracSymbol α n t θ).aestronglyMeasurable).mp ?_
  simpa using integrable_rpow_mul_norm_spaceFracDiracSymbol hα le_rfl n ht hθ

/-! ### 2. Physical-Space Fundamental Solution, Theorem 1, and Cauchy Problem -/

/-- Space-fractional Dirac fundamental solution
$\Phi_\alpha(x, t; \theta) = \mathcal{F}^{-1}(a_{\alpha,n}(\cdot, t; \theta))(x)$. -/
noncomputable def spaceFracDiracKernel (α : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (t θ : ℝ) : ComplexClifford n :=
  paperFourierInv (spaceFracDiracSymbol α n t θ) x

theorem spaceFracDiracKernel_def (α : ℝ) (n : ℕ) :
    spaceFracDiracKernel α n = fun x t θ ↦ paperFourierInv (spaceFracDiracSymbol α n t θ) x := by
  rfl

@[simp] theorem spaceFracDiracKernel_apply (α : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (t θ : ℝ) :
    spaceFracDiracKernel α n x t θ = paperFourierInv (spaceFracDiracSymbol α n t θ) x := by rfl

theorem spaceFracDiracKernel_theta_zero (α : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    spaceFracDiracKernel α n x t 0 = levyKernelClifford α n x (t : ℂ) := by
  rw [spaceFracDiracKernel_apply, levyKernelClifford_apply, levyKernel_eq_paperFourierInv,
    paperFourierInv_apply, paperFourierInv_apply]
  have hsym : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) •
      spaceFracDiracSymbol α n t 0 ξ) = fun ξ ↦
      Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) •
        algebraMap ℂ (ComplexClifford n) (levySymbol α n (t : ℂ) ξ) :=
    funext fun ξ ↦ by rw [spaceFracDiracSymbol_theta_zero]
  rw [hsym]
  let algLI : ℂ →ₗᵢ[ℂ] ComplexClifford n :=
    { toLinearMap := Algebra.linearMap ℂ (ComplexClifford n)
      norm_map' := fun z ↦ by
        rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, norm_smul,
          norm_one_complexClifford, mul_one] }
  have heq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) •
        algebraMap ℂ (ComplexClifford n) (levySymbol α n (t : ℂ) ξ)) =
      fun ξ ↦ algLI (Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • levySymbol α n (t : ℂ) ξ) := by
    ext ξ
    simp only [algLI, LinearIsometry.coe_mk, Algebra.linearMap_apply,
      Algebra.algebraMap_eq_smul_one, smul_smul, smul_eq_mul]
  change ((2 * Real.pi) ^ (-(n : ℤ))) • _ = algLI _
  rw [heq, algLI.integral_comp_comm,
    RCLike.real_smul_eq_coe_smul (K := ℂ) ((2 * Real.pi) ^ (-(n : ℤ))), ← map_smul]
  rfl

private theorem paperFourier_levyKernelClifford_eq {α : ℝ} (hα : 1 < α) (n : ℕ) {τ : ℂ}
    (hτ : 0 < τ.re) (ξ : EuclideanSpace ℝ (Fin n)) :
    paperFourier (fun y ↦ levyKernelClifford α n y τ) ξ =
      algebraMap ℂ (ComplexClifford n) (levySymbol α n τ ξ) := by
  let algCLM := (Algebra.linearMap ℂ (ComplexClifford n)).toContinuousLinearMap
  have hint : Integrable (fun y ↦ Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) •
      levyKernel α n y τ) volume := by
    refine (integrable_levyKernel hα n hτ).norm.mono' ?_ (Eventually.of_forall fun y ↦ ?_)
    · exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)))).aestronglyMeasurable.smul
        (continuous_levyKernel (zero_lt_one.trans hα) n hτ).aestronglyMeasurable)
    · rw [norm_smul, Complex.norm_exp,
        show (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
  have hcomp := algCLM.integral_comp_comm hint
  rw [paperFourier_apply]
  have heq : (fun y ↦ Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) • levyKernelClifford α n y τ) =
      fun y ↦ algCLM (Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) • levyKernel α n y τ) := by
    ext y; simp [algCLM, levyKernelClifford_apply, Algebra.algebraMap_eq_smul_one, smul_smul]
  rw [heq, hcomp]
  have hpf := paperFourier_levyKernel_eq hα n hτ ξ
  rw [paperFourier_apply] at hpf
  change algCLM (∫ x, Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • levyKernel α n x τ) = _
  rw [hpf]; rfl

/-- Pointwise **Theorem 1** (Section 1.2) for general $\alpha > 1$,
$t > 0$, $|\theta| < 1$:
$\Phi_\alpha(x, t; \theta) = \frac{1}{2}(I + \mathcal{H})K_{\alpha,n}(x, t e^{i\pi\theta/2}) +
\frac{1}{2}(I - \mathcal{H})K_{\alpha,n}(x, t e^{-i\pi\theta/2})$. -/
theorem spaceFracDiracKernel_eq_rieszHilbert_levyKernel_of_one_lt {α : ℝ} (hα : 1 < α) (n : ℕ)
    {θ t : ℝ} (hθ : |θ| < 1) (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    spaceFracDiracKernel α n x t θ =
      (2⁻¹ : ℂ) • (levyKernelClifford α n x ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) +
        rieszHilbertFun n (fun y ↦ levyKernelClifford α n y
          ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2))) x) +
      (2⁻¹ : ℂ) • (levyKernelClifford α n x ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)) -
        rieszHilbertFun n (fun y ↦ levyKernelClifford α n y
          ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2))) x) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  let τ₁ : ℂ := (t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)
  let τ₂ : ℂ := (t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)
  have hτ₁ : 0 < τ₁.re := re_skewTime_pos ht hθ
  have hτ₂ : 0 < τ₂.re := re_skewTime_neg_pos ht hθ
  let algCLM := (Algebra.linearMap ℂ (ComplexClifford n)).toContinuousLinearMap
  have hK₁_cont : Continuous (fun y ↦ levyKernelClifford α n y τ₁) := by
    rw [show (fun y ↦ levyKernelClifford α n y τ₁) = fun y ↦ algCLM (levyKernel α n y τ₁) from
      funext fun y ↦ by rw [levyKernelClifford_apply]; rfl]
    exact algCLM.continuous.comp (continuous_levyKernel hα0 n hτ₁)
  have hK₂_cont : Continuous (fun y ↦ levyKernelClifford α n y τ₂) := by
    rw [show (fun y ↦ levyKernelClifford α n y τ₂) = fun y ↦ algCLM (levyKernel α n y τ₂) from
      funext fun y ↦ by rw [levyKernelClifford_apply]; rfl]
    exact algCLM.continuous.comp (continuous_levyKernel hα0 n hτ₂)
  have hK₁_int : Integrable (fun y ↦ levyKernelClifford α n y τ₁) volume :=
    integrable_levyKernelClifford hα n hτ₁
  have hK₂_int : Integrable (fun y ↦ levyKernelClifford α n y τ₂) volume :=
    integrable_levyKernelClifford hα n hτ₂
  have hF₁_eq := paperFourier_levyKernelClifford_eq hα n hτ₁
  have hF₂_eq := paperFourier_levyKernelClifford_eq hα n hτ₂
  have hF₁_int : Integrable (paperFourier (fun y ↦ levyKernelClifford α n y τ₁)) volume := by
    rw [funext hF₁_eq]; exact algCLM.integrable_comp (integrable_levySymbol hα0 n hτ₁)
  have hF₂_int : Integrable (paperFourier (fun y ↦ levyKernelClifford α n y τ₂)) volume := by
    rw [funext hF₂_eq]; exact algCLM.integrable_comp (integrable_levySymbol hα0 n hτ₂)
  rw [rieszProjNeg_paperFourierInv_eq hK₁_cont hK₁_int hF₁_int x,
    rieszProjPos_paperFourierInv_eq hK₂_cont hK₂_int hF₂_int x]
  have heq₁ : (fun ξ ↦ rieszProjNeg n ξ * paperFourier (fun y ↦ levyKernelClifford α n y τ₁) ξ) =
      fun ξ ↦ levySymbol α n τ₁ ξ • rieszProjNeg n ξ := funext fun ξ ↦ by
    rw [hF₁_eq ξ, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  have heq₂ : (fun ξ ↦ rieszProjPos n ξ * paperFourier (fun y ↦ levyKernelClifford α n y τ₂) ξ) =
      fun ξ ↦ levySymbol α n τ₂ ξ • rieszProjPos n ξ := funext fun ξ ↦ by
    rw [hF₂_eq ξ, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  rw [heq₁, heq₂, spaceFracDiracKernel_apply, paperFourierInv_apply, paperFourierInv_apply,
    paperFourierInv_apply, ← smul_add]
  have hi1 : Integrable (fun ξ ↦ Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) •
      (levySymbol α n τ₁ ξ • rieszProjNeg n ξ)) volume := by
    refine Integrable.mono' (integrable_levySymbol hα0 n hτ₁).norm ?_
      (Eventually.of_forall fun ξ ↦ ?_)
    · exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).aestronglyMeasurable.smul
        ((continuous_levySymbol hα0 n τ₁).aestronglyMeasurable.smul
          (measurable_rieszProjNeg n).aestronglyMeasurable))
    · rw [norm_smul, norm_smul, Complex.norm_exp,
        show (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_rieszProjNeg_le n ξ)
  have hi2 : Integrable (fun ξ ↦ Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) •
      (levySymbol α n τ₂ ξ • rieszProjPos n ξ)) volume := by
    refine Integrable.mono' (integrable_levySymbol hα0 n hτ₂).norm ?_
      (Eventually.of_forall fun ξ ↦ ?_)
    · exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).aestronglyMeasurable.smul
        ((continuous_levySymbol hα0 n τ₂).aestronglyMeasurable.smul
          (measurable_rieszProjPos n).aestronglyMeasurable))
    · rw [norm_smul, norm_smul, Complex.norm_exp,
        show (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_rieszProjPos_le n ξ)
  rw [← integral_add hi1 hi2]; congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [spaceFracDiracSymbol_apply, smul_add]

/-- **Theorem 1 (Section 1.2, Pointwise form)** for $m \ge 1$, $n \ge 1$,
$2m \le \alpha < 2m + 2$, $|\theta| \le \min\{\alpha - 2m, 2m + 2 - \alpha\}$ with $|\theta| < 1$,
and $t > 0$. -/
theorem spaceFracDiracKernel_eq_rieszHilbert_levyKernel {m n : ℕ} {α θ t : ℝ} (hm : 1 ≤ m)
    (_ : 1 ≤ n) (hadm : IsAdmissibleOrderSkewness m α θ) (hθ : |θ| < 1) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    spaceFracDiracKernel α n x t θ =
      (2⁻¹ : ℂ) • (levyKernelClifford α n x ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) +
        rieszHilbertFun n (fun y ↦ levyKernelClifford α n y
          ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2))) x) +
      (2⁻¹ : ℂ) • (levyKernelClifford α n x ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)) -
        rieszHilbertFun n (fun y ↦ levyKernelClifford α n y
          ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2))) x) :=
  spaceFracDiracKernel_eq_rieszHilbert_levyKernel_of_one_lt
    (one_lt_alpha_of_isAdmissible hm hadm) n hθ ht x

/-- Distributional fundamental solution $\Phi_\alpha(\cdot, t; \theta) \in
\mathcal{S}'(\mathbb{R}^n; \mathbb{C} \otimes \mathcal{C}\ell_{0,n})$ defined on the full closed
admissibility range $|\theta| \le \min\{\alpha - 2m, 2m + 2 - \alpha\}$ and $t \ge 0$ (including
the imaginary-time boundary $|\theta| = 1$). -/
noncomputable def spaceFracDiracDist {m : ℕ} (α : ℝ) (n : ℕ) (t θ : ℝ)
    (hadm : IsAdmissibleOrderSkewness m α θ) (ht : 0 ≤ t) :
    𝓢'(EuclideanSpace ℝ (Fin n), ComplexClifford n) :=
  paperFourierInvDist (ComplexClifford n) n (MeasureTheory.Lp.toTemperedDistribution
    ((memLp_spaceFracDiracSymbol_top n hadm ht).toLp (spaceFracDiracSymbol α n t θ)))

theorem spaceFracDiracDist_def {m : ℕ} (α : ℝ) (n : ℕ) (t θ : ℝ)
    (hadm : IsAdmissibleOrderSkewness m α θ) (ht : 0 ≤ t) :
    spaceFracDiracDist α n t θ hadm ht =
      paperFourierInvDist (ComplexClifford n) n (MeasureTheory.Lp.toTemperedDistribution
        ((memLp_spaceFracDiracSymbol_top n hadm ht).toLp (spaceFracDiracSymbol α n t θ))) := by
  rfl

@[simp] theorem spaceFracDiracDist_apply {m : ℕ} (α : ℝ) (n : ℕ) (t θ : ℝ)
    (hadm : IsAdmissibleOrderSkewness m α θ) (ht : 0 ≤ t)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    spaceFracDiracDist α n t θ hadm ht φ =
      ∫ ξ, paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ •
        spaceFracDiracSymbol α n t θ ξ := by
  rw [spaceFracDiracDist_def, paperFourierInvDist_apply_apply,
    MeasureTheory.Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_spaceFracDiracSymbol_top n hadm ht).coeFn_toLp] with ξ hξ
  rw [hξ, coe_paperFourierInvSchwartz]

private theorem measurable_levySymbol' (α : ℝ) (n : ℕ) (τ : ℂ) :
    Measurable (levySymbol α n τ) := by
  rw [levySymbol_def]
  exact Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp (measurable_norm.pow_const α)))

theorem memLp_levySymbol_smul_rieszProjNeg_top (α : ℝ) (n : ℕ) {τ : ℂ}
    (hτ : 0 ≤ τ.re) :
    MemLp (fun ξ ↦ levySymbol α n τ ξ • rieszProjNeg n ξ) ∞ volume := by
  refine memLp_top_of_bound
    ((measurable_levySymbol' α n τ).smul (measurable_rieszProjNeg n)).aestronglyMeasurable
    1 (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_smul]
  calc ‖levySymbol α n τ ξ‖ * ‖rieszProjNeg n ξ‖
      ≤ 1 * 1 := mul_le_mul (norm_levySymbol_le_one α n hτ ξ) (norm_rieszProjNeg_le n ξ)
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem memLp_levySymbol_smul_rieszProjPos_top (α : ℝ) (n : ℕ) {τ : ℂ}
    (hτ : 0 ≤ τ.re) :
    MemLp (fun ξ ↦ levySymbol α n τ ξ • rieszProjPos n ξ) ∞ volume := by
  refine memLp_top_of_bound
    ((measurable_levySymbol' α n τ).smul (measurable_rieszProjPos n)).aestronglyMeasurable
    1 (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_smul]
  calc ‖levySymbol α n τ ξ‖ * ‖rieszProjPos n ξ‖
      ≤ 1 * 1 := mul_le_mul (norm_levySymbol_le_one α n hτ ξ) (norm_rieszProjPos_le n ξ)
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Distributional projection $\frac{1}{2}(I + \mathcal{H}) K_{\alpha,n}(\cdot, \tau) =
\mathcal{F}^{-1}(\chi_-(\xi)\, e^{-\tau \|\xi\|^\alpha}) \in
\mathcal{S}'(\mathbb{R}^n; \mathbb{C} \otimes \mathcal{C}\ell_{0,n})$ defined for all
$\mathrm{Re}(\tau) \ge 0$ (including the imaginary-time boundary $\mathrm{Re}(\tau) = 0$). -/
noncomputable def levyKernelProjPlusDist (α : ℝ) (n : ℕ) (τ : ℂ) (hτ : 0 ≤ τ.re) :
    𝓢'(EuclideanSpace ℝ (Fin n), ComplexClifford n) :=
  paperFourierInvDist (ComplexClifford n) n (MeasureTheory.Lp.toTemperedDistribution
    ((memLp_levySymbol_smul_rieszProjNeg_top α n hτ).toLp
      (fun ξ ↦ levySymbol α n τ ξ • rieszProjNeg n ξ)))

theorem levyKernelProjPlusDist_def (α : ℝ) (n : ℕ) (τ : ℂ) (hτ : 0 ≤ τ.re) :
    levyKernelProjPlusDist α n τ hτ =
      paperFourierInvDist (ComplexClifford n) n (MeasureTheory.Lp.toTemperedDistribution
        ((memLp_levySymbol_smul_rieszProjNeg_top α n hτ).toLp
          (fun ξ ↦ levySymbol α n τ ξ • rieszProjNeg n ξ))) := by rfl

@[simp] theorem levyKernelProjPlusDist_apply (α : ℝ) (n : ℕ) (τ : ℂ) (hτ : 0 ≤ τ.re)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    levyKernelProjPlusDist α n τ hτ φ =
      ∫ ξ, paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ •
        (levySymbol α n τ ξ • rieszProjNeg n ξ) := by
  rw [levyKernelProjPlusDist_def, paperFourierInvDist_apply_apply,
    MeasureTheory.Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_levySymbol_smul_rieszProjNeg_top α n hτ).coeFn_toLp] with ξ hξ
  rw [hξ, coe_paperFourierInvSchwartz]

/-- Distributional projection $\frac{1}{2}(I - \mathcal{H}) K_{\alpha,n}(\cdot, \tau) =
\mathcal{F}^{-1}(\chi_+(\xi)\, e^{-\tau \|\xi\|^\alpha}) \in
\mathcal{S}'(\mathbb{R}^n; \mathbb{C} \otimes \mathcal{C}\ell_{0,n})$ defined for all
$\mathrm{Re}(\tau) \ge 0$ (including the imaginary-time boundary $\mathrm{Re}(\tau) = 0$). -/
noncomputable def levyKernelProjMinusDist (α : ℝ) (n : ℕ) (τ : ℂ) (hτ : 0 ≤ τ.re) :
    𝓢'(EuclideanSpace ℝ (Fin n), ComplexClifford n) :=
  paperFourierInvDist (ComplexClifford n) n (MeasureTheory.Lp.toTemperedDistribution
    ((memLp_levySymbol_smul_rieszProjPos_top α n hτ).toLp
      (fun ξ ↦ levySymbol α n τ ξ • rieszProjPos n ξ)))

theorem levyKernelProjMinusDist_def (α : ℝ) (n : ℕ) (τ : ℂ) (hτ : 0 ≤ τ.re) :
    levyKernelProjMinusDist α n τ hτ =
      paperFourierInvDist (ComplexClifford n) n (MeasureTheory.Lp.toTemperedDistribution
        ((memLp_levySymbol_smul_rieszProjPos_top α n hτ).toLp
          (fun ξ ↦ levySymbol α n τ ξ • rieszProjPos n ξ))) := by rfl

@[simp] theorem levyKernelProjMinusDist_apply (α : ℝ) (n : ℕ) (τ : ℂ) (hτ : 0 ≤ τ.re)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    levyKernelProjMinusDist α n τ hτ φ =
      ∫ ξ, paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ •
        (levySymbol α n τ ξ • rieszProjPos n ξ) := by
  rw [levyKernelProjMinusDist_def, paperFourierInvDist_apply_apply,
    MeasureTheory.Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_levySymbol_smul_rieszProjPos_top α n hτ).coeFn_toLp] with ξ hξ
  rw [hξ, coe_paperFourierInvSchwartz]

/-- **Theorem 1 (Section 1.2, Distributional form across the full closed admissibility range)**:
for all $2m \le \alpha < 2m + 2$, $|\theta| \le \min\{\alpha - 2m, 2m + 2 - \alpha\}$ (including
the imaginary-time boundary $|\theta| = 1$), and $t \ge 0$,
$\Phi_\alpha(\cdot, t; \theta) =
\frac{1}{2}(I + \mathcal{H}) K_{\alpha,n}(\cdot, t e^{i\pi\theta/2}) +
\frac{1}{2}(I - \mathcal{H}) K_{\alpha,n}(\cdot, t e^{-i\pi\theta/2})$ in
$\mathcal{S}'(\mathbb{R}^n; \mathbb{C} \otimes \mathcal{C}\ell_{0,n})$. -/
theorem spaceFracDiracDist_eq_add_levyKernelProjDist {m : ℕ} (α : ℝ) (n : ℕ) (t θ : ℝ)
    (hadm : IsAdmissibleOrderSkewness m α θ) (ht : 0 ≤ t) :
    spaceFracDiracDist α n t θ hadm ht =
      levyKernelProjPlusDist α n ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2))
          (re_skewTime_nonneg_of_isAdmissible hadm ht) +
        levyKernelProjMinusDist α n ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2))
          (re_skewTime_neg_nonneg_of_isAdmissible hadm ht) := by
  ext φ
  rw [spaceFracDiracDist_apply, add_apply,
    levyKernelProjPlusDist_apply, levyKernelProjMinusDist_apply]
  have hψ_int : Integrable (paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ)) volume := by
    rw [← coe_paperFourierInvSchwartz]; exact (paperFourierInvSchwartz ℂ n φ).integrable
  have hi1 : Integrable (fun ξ ↦ paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ •
      (levySymbol α n ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) ξ •
        rieszProjNeg n ξ)) volume := by
    refine hψ_int.norm.mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
    · exact ((coe_paperFourierInvSchwartz φ ▸ (paperFourierInvSchwartz ℂ n φ).continuous.measurable
          |>.aestronglyMeasurable).smul
        ((measurable_levySymbol' α n _).smul (measurable_rieszProjNeg n)).aestronglyMeasurable)
    · rw [norm_smul, norm_smul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      calc ‖levySymbol α n ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) ξ‖ *
            ‖rieszProjNeg n ξ‖
          ≤ 1 * 1 := mul_le_mul
            (norm_levySymbol_le_one α n (re_skewTime_nonneg_of_isAdmissible hadm ht) ξ)
            (norm_rieszProjNeg_le n ξ) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hi2 : Integrable (fun ξ ↦ paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ •
      (levySymbol α n ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)) ξ •
        rieszProjPos n ξ)) volume := by
    refine hψ_int.norm.mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
    · exact ((coe_paperFourierInvSchwartz φ ▸ (paperFourierInvSchwartz ℂ n φ).continuous.measurable
          |>.aestronglyMeasurable).smul
        ((measurable_levySymbol' α n _).smul (measurable_rieszProjPos n)).aestronglyMeasurable)
    · rw [norm_smul, norm_smul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      calc ‖levySymbol α n ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)) ξ‖ *
            ‖rieszProjPos n ξ‖
          ≤ 1 * 1 := mul_le_mul
            (norm_levySymbol_le_one α n (re_skewTime_neg_nonneg_of_isAdmissible hadm ht) ξ)
            (norm_rieszProjPos_le n ξ) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  rw [← integral_add hi1 hi2]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [spaceFracDiracSymbol_apply, smul_add]

theorem integral_smul_spaceFracDiracKernel_schwartz {α : ℝ} (hα : 0 < α) (n : ℕ) {t θ : ℝ}
    (ht : 0 < t) (hθ : |θ| < 1) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x, φ x • spaceFracDiracKernel α n x t θ) =
      ∫ ξ, paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ •
        spaceFracDiracSymbol α n t θ ξ := by
  let F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ComplexClifford n :=
    fun p ↦ (φ p.1 * Complex.exp (Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ))) •
      spaceFracDiracSymbol α n t θ p.2
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        φ p.1 * Complex.exp (Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ))) (volume.prod volume) :=
      ((φ.continuous.measurable.comp measurable_fst).mul
        (Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp
            (Continuous.inner continuous_fst continuous_snd).measurable)))).aestronglyMeasurable
    exact h1.smul
      ((measurable_spaceFracDiracSymbol α n t θ).comp measurable_snd).aestronglyMeasurable
  have hF_int : Integrable F (volume.prod volume) :=
    ((φ.integrable (μ := volume)).norm.mul_prod
      (integrable_spaceFracDiracSymbol hα n ht hθ).norm).mono' hF_meas
      (Eventually.of_forall fun p ↦ by
        dsimp [F]; rw [norm_smul, norm_mul, Complex.norm_exp,
          show (Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero, mul_one])
  have hlhs : (∫ x, φ x • spaceFracDiracKernel α n x t θ) =
      ((2 * Real.pi) ^ (-(n : ℤ))) • ∫ x, ∫ ξ, F (x, ξ) := by
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [spaceFracDiracKernel_apply, paperFourierInv_apply, smul_comm, ← integral_smul]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp [F]; rw [← smul_smul]
  rw [hlhs, integral_integral_swap hF_int, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [paperFourierInv_apply, smul_assoc, ← integral_smul_const]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp [F]; rw [mul_comm (φ x), real_inner_comm]

theorem continuous_spaceFracDiracKernel {α : ℝ} (hα : 0 < α) (n : ℕ) {t θ : ℝ}
    (ht : 0 < t) (hθ : |θ| < 1) :
    Continuous (fun x ↦ spaceFracDiracKernel α n x t θ) := by
  let g : EuclideanSpace ℝ (Fin n) → ComplexClifford n :=
    fun η ↦ spaceFracDiracSymbol α n t θ ((2 * Real.pi) • η)
  have heq : (fun x ↦ spaceFracDiracKernel α n x t θ) = fun x ↦ 𝓕 g (-x) := funext fun x ↦ by
    rw [spaceFracDiracKernel_apply, paperFourierInv_eq_fourierInv, Real.fourierInv_eq_fourier_neg]
  rw [heq]
  have hg_int : Integrable g volume := by
    let h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
      Homeomorph.smul (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne')
    rw [show g = spaceFracDiracSymbol α n t θ ∘ h from rfl,
      ← h.measurableEmbedding.integrable_map_iff,
      show (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = ((2 * Real.pi) • ·) from rfl,
      Measure.map_addHaar_smul volume Real.two_pi_pos.ne']
    exact (integrable_spaceFracDiracSymbol hα n ht hθ).smul_measure ENNReal.ofReal_ne_top
  exact hg_int.continuous_fourier.comp continuous_neg

theorem memLp_spaceFracDiracKernel_top {α : ℝ} (hα : 0 < α) (n : ℕ) {t θ : ℝ}
    (ht : 0 < t) (hθ : |θ| < 1) :
    MemLp (fun x ↦ spaceFracDiracKernel α n x t θ) ∞ volume := by
  refine memLp_top_of_bound (continuous_spaceFracDiracKernel hα n ht hθ).aestronglyMeasurable
    ((2 * Real.pi) ^ (-(n : ℤ)) * ∫ ξ, ‖spaceFracDiracSymbol α n t θ ξ‖)
    (Eventually.of_forall fun x ↦ ?_)
  rw [spaceFracDiracKernel_apply, paperFourierInv_apply, norm_smul, Real.norm_of_nonneg
    (zpow_nonneg Real.two_pi_pos.le _)]
  refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg Real.two_pi_pos.le _)
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall
    fun ξ ↦ ?_))
  dsimp only; rw [norm_smul, Complex.norm_exp,
    show (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]

theorem spaceFracDiracDist_eq_toTemperedDistribution {m : ℕ} {α θ t : ℝ} (hα : 0 < α) (n : ℕ)
    (hadm : IsAdmissibleOrderSkewness m α θ) (ht : 0 < t) (hθ : |θ| < 1) :
    spaceFracDiracDist α n t θ hadm ht.le =
      lpToTemperedDistribution n ∞
        ((memLp_spaceFracDiracKernel_top hα n ht hθ).toLp
          (fun x ↦ spaceFracDiracKernel α n x t θ)) := by
  ext φ
  rw [spaceFracDiracDist_apply, lpToTemperedDistribution_apply_apply,
    ← integral_smul_spaceFracDiracKernel_schwartz hα n ht hθ φ]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_spaceFracDiracKernel_top hα n ht hθ).coeFn_toLp] with x hx
  rw [hx]

/-- **Theorem 1 (`L^p` spectral projection form, `1 < p < ∞`)**: for $\alpha > 1$, $t > 0$,
$|\theta| < 1$, and $1 < p < \infty$, the sum of the two bounded spectral projections
$\frac{1}{2}(I + \mathcal{H})K_{\alpha,n}(\cdot, t e^{i\pi\theta/2}) +
\frac{1}{2}(I - \mathcal{H})K_{\alpha,n}(\cdot, t e^{-i\pi\theta/2})$ in $L^p$ equals
$\Phi_\alpha(\cdot, t; \theta)$ almost everywhere. -/
theorem spaceFracDiracKernel_ae_eq_rieszProjOp_lp {α : ℝ} (hα : 1 < α) (n : ℕ) {t θ : ℝ}
    (ht : 0 < t) (hθ : |θ| < 1) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    let τ₁ : ℂ := (t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)
    let τ₂ : ℂ := (t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)
    let K₁p : MemLp (fun y ↦ levyKernelClifford α n y τ₁) p volume :=
      memLp_levyKernelClifford hα n (re_skewTime_pos ht hθ) Fact.out
    let K₂p : MemLp (fun y ↦ levyKernelClifford α n y τ₂) p volume :=
      memLp_levyKernelClifford hα n (re_skewTime_neg_pos ht hθ) Fact.out
    (⇑(rieszProjOpPlus n p hp1 hp_top (K₁p.toLp _) +
      rieszProjOpMinus n p hp1 hp_top (K₂p.toLp _))) =ᵐ[volume]
      fun x ↦ spaceFracDiracKernel α n x t θ := by
  intro τ₁ τ₂ K₁p K₂p
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hτ₁ : 0 < τ₁.re := re_skewTime_pos ht hθ
  have hτ₂ : 0 < τ₂.re := re_skewTime_neg_pos ht hθ
  let algCLM := (Algebra.linearMap ℂ (ComplexClifford n)).toContinuousLinearMap
  have hK₁_int : Integrable (fun y ↦ levyKernelClifford α n y τ₁) volume :=
    integrable_levyKernelClifford hα n hτ₁
  have hK₂_int : Integrable (fun y ↦ levyKernelClifford α n y τ₂) volume :=
    integrable_levyKernelClifford hα n hτ₂
  have hK₁_2 : MemLp (fun y ↦ levyKernelClifford α n y τ₁) 2 volume :=
    memLp_levyKernelClifford hα n hτ₁ (by norm_num)
  have hK₂_2 : MemLp (fun y ↦ levyKernelClifford α n y τ₂) 2 volume :=
    memLp_levyKernelClifford hα n hτ₂ (by norm_num)
  have hF₁_int : Integrable (paperFourier (fun y ↦ levyKernelClifford α n y τ₁)) volume := by
    rw [funext (paperFourier_levyKernelClifford_eq hα n hτ₁)]
    exact algCLM.integrable_comp (integrable_levySymbol hα0 n hτ₁)
  have hF₂_int : Integrable (paperFourier (fun y ↦ levyKernelClifford α n y τ₂)) volume := by
    rw [funext (paperFourier_levyKernelClifford_eq hα n hτ₂)]
    exact algCLM.integrable_comp (integrable_levySymbol hα0 n hτ₂)
  let op1 := rieszProjOpPlus n p hp1 hp_top (K₁p.toLp _)
  let op2 := rieszProjOpMinus n p hp1 hp_top (K₂p.toLp _)
  have hae1 : (op1 : EuclideanSpace ℝ (Fin n) → ComplexClifford n) =ᵐ[volume]
      fun x ↦ (2⁻¹ : ℂ) • (levyKernelClifford α n x τ₁ +
        rieszHilbertFun n (fun y ↦ levyKernelClifford α n y τ₁) x) := by
    dsimp [op1]; rw [rieszProjOpPlus_apply]
    filter_upwards [Lp.coeFn_smul (2⁻¹ : ℂ)
        (K₁p.toLp _ + rieszHilbertLp n p hp1 hp_top (K₁p.toLp _)),
      Lp.coeFn_add (K₁p.toLp _) (rieszHilbertLp n p hp1 hp_top (K₁p.toLp _)), K₁p.coeFn_toLp,
      rieszHilbertLp_ae_eq_rieszHilbertFun p hp1 hp_top hK₁_int hK₁_2 K₁p hF₁_int]
      with x h1 h2 h3 h4
    rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, h4]
  have hae2 : (op2 : EuclideanSpace ℝ (Fin n) → ComplexClifford n) =ᵐ[volume]
      fun x ↦ (2⁻¹ : ℂ) • (levyKernelClifford α n x τ₂ -
        rieszHilbertFun n (fun y ↦ levyKernelClifford α n y τ₂) x) := by
    dsimp [op2]; rw [rieszProjOpMinus_apply]
    filter_upwards [Lp.coeFn_smul (2⁻¹ : ℂ)
        (K₂p.toLp _ - rieszHilbertLp n p hp1 hp_top (K₂p.toLp _)),
      Lp.coeFn_sub (K₂p.toLp _) (rieszHilbertLp n p hp1 hp_top (K₂p.toLp _)), K₂p.coeFn_toLp,
      rieszHilbertLp_ae_eq_rieszHilbertFun p hp1 hp_top hK₂_int hK₂_2 K₂p hF₂_int]
      with x h1 h2 h3 h4
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4]
  filter_upwards [Lp.coeFn_add op1 op2, hae1, hae2] with x hsum h1 h2
  rw [hsum, Pi.add_apply, h1, h2,
    ← spaceFracDiracKernel_eq_rieszHilbert_levyKernel_of_one_lt hα n hθ ht x]

/-- Bochner $L^p$ membership of $\Phi_\alpha(\cdot, t; \theta)$ for $1 < p \le \infty$ when
$\alpha > 1$, $t > 0$, and $|\theta| < 1$ (Remark 7). -/
theorem memLp_spaceFracDiracKernel {α : ℝ} (hα : 1 < α) (n : ℕ) {t θ : ℝ} (ht : 0 < t)
    (hθ : |θ| < 1) {p : ℝ≥0∞} (hp1 : 1 < p) :
    MemLp (fun x ↦ spaceFracDiracKernel α n x t θ) p volume := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact memLp_spaceFracDiracKernel_top (zero_lt_one.trans hα) n ht hθ
  · have _ : Fact (1 ≤ p) := ⟨hp1.le⟩
    exact (Lp.memLp _).ae_eq (spaceFracDiracKernel_ae_eq_rieszProjOp_lp hα n ht hθ p hp1 hp_top)

/-- Bochner $L^p$ membership and distributional identification for admissible parameters ($m \ge 1$,
$1 < p < \infty$, $t > 0$, $|\theta| < 1$, Remark 7). -/
theorem spaceFracDiracDist_eq_lpToTemperedDistribution_rieszProjOp {m : ℕ} {α θ t : ℝ}
    (hm : 1 ≤ m) (hadm : IsAdmissibleOrderSkewness m α θ) (hθ : |θ| < 1) (ht : 0 < t)
    (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    let τ₁ : ℂ := (t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)
    let τ₂ : ℂ := (t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)
    let hα : 1 < α := one_lt_alpha_of_isAdmissible hm hadm
    let K₁p : MemLp (fun y ↦ levyKernelClifford α n y τ₁) p volume :=
      memLp_levyKernelClifford hα n (re_skewTime_pos ht hθ) Fact.out
    let K₂p : MemLp (fun y ↦ levyKernelClifford α n y τ₂) p volume :=
      memLp_levyKernelClifford hα n (re_skewTime_neg_pos ht hθ) Fact.out
    spaceFracDiracDist α n t θ hadm ht.le =
      lpToTemperedDistribution n p (rieszProjOpPlus n p hp1 hp_top (K₁p.toLp _) +
        rieszProjOpMinus n p hp1 hp_top (K₂p.toLp _)) := by
  intro τ₁ τ₂ hα K₁p K₂p
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [spaceFracDiracDist_eq_toTemperedDistribution hα0 n hadm ht hθ]
  ext φ
  rw [lpToTemperedDistribution_apply_apply, lpToTemperedDistribution_apply_apply]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_spaceFracDiracKernel_top hα0 n ht hθ).coeFn_toLp,
    spaceFracDiracKernel_ae_eq_rieszProjOp_lp hα n ht hθ p hp1 hp_top] with x hx1 hx2
  rw [hx1, hx2]

/-- Compatibility of `levyKernelProjPlusDist` with the bounded $L^p$ spectral projection
$\frac{1}{2}(I + \mathcal{H}) K_{\alpha,n}(\cdot, \tau)$ when $\alpha > 1$, $\mathrm{Re}(\tau) > 0$,
and $1 < p < \infty$. -/
theorem levyKernelProjPlusDist_eq_lpToTemperedDistribution {α : ℝ} (hα : 1 < α) (n : ℕ)
    {τ : ℂ} (hτ : 0 < τ.re) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    let Kp : MemLp (fun y ↦ levyKernelClifford α n y τ) p volume :=
      memLp_levyKernelClifford hα n hτ Fact.out
    levyKernelProjPlusDist α n τ hτ.le =
      lpToTemperedDistribution n p (rieszProjOpPlus n p hp1 hp_top (Kp.toLp _)) := by
  intro Kp
  have hα0 : 0 < α := zero_lt_one.trans hα
  let algCLM := (Algebra.linearMap ℂ (ComplexClifford n)).toContinuousLinearMap
  have hK_cont : Continuous (fun y ↦ levyKernelClifford α n y τ) := by
    rw [show (fun y ↦ levyKernelClifford α n y τ) = fun y ↦ algCLM (levyKernel α n y τ) from
      funext fun y ↦ by rw [levyKernelClifford_apply]; rfl]
    exact algCLM.continuous.comp (continuous_levyKernel hα0 n hτ)
  have hK_int : Integrable (fun y ↦ levyKernelClifford α n y τ) volume :=
    integrable_levyKernelClifford hα n hτ
  have hK_2 : MemLp (fun y ↦ levyKernelClifford α n y τ) 2 volume :=
    memLp_levyKernelClifford hα n hτ (by norm_num)
  have hF_eq := paperFourier_levyKernelClifford_eq hα n hτ
  have hF_int : Integrable (paperFourier (fun y ↦ levyKernelClifford α n y τ)) volume := by
    rw [funext hF_eq]; exact algCLM.integrable_comp (integrable_levySymbol hα0 n hτ)
  have hae : (⇑(rieszProjOpPlus n p hp1 hp_top (Kp.toLp _)) :
      EuclideanSpace ℝ (Fin n) → ComplexClifford n) =ᵐ[volume]
      fun x ↦ paperFourierInv (fun ξ ↦ levySymbol α n τ ξ • rieszProjNeg n ξ) x := by
    rw [rieszProjOpPlus_apply]
    filter_upwards [Lp.coeFn_smul (2⁻¹ : ℂ) (Kp.toLp _ + rieszHilbertLp n p hp1 hp_top (Kp.toLp _)),
      Lp.coeFn_add (Kp.toLp _) (rieszHilbertLp n p hp1 hp_top (Kp.toLp _)), Kp.coeFn_toLp,
      rieszHilbertLp_ae_eq_rieszHilbertFun p hp1 hp_top hK_int hK_2 Kp hF_int]
      with x h1 h2 h3 h4
    rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, h4,
      rieszProjNeg_paperFourierInv_eq hK_cont hK_int hF_int x]
    congr 1; ext ξ
    rw [hF_eq ξ, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  ext φ
  rw [levyKernelProjPlusDist_apply, lpToTemperedDistribution_apply_apply]
  have hcongr : (∫ x, φ x • (rieszProjOpPlus n p hp1 hp_top (Kp.toLp _)) x) =
      ∫ x, φ x • paperFourierInv (fun ξ ↦ levySymbol α n τ ξ • rieszProjNeg n ξ) x :=
    integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hcongr]
  let F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ComplexClifford n :=
    fun q ↦ (φ q.1 * Complex.exp (Complex.I * (⟪q.1, q.2⟫_ℝ : ℂ))) •
      (levySymbol α n τ q.2 • rieszProjNeg n q.2)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    (((φ.continuous.measurable.comp measurable_fst).mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          (Continuous.inner continuous_fst continuous_snd).measurable)))).aestronglyMeasurable.smul
      (((measurable_levySymbol' α n τ).smul
        (measurable_rieszProjNeg n)).comp measurable_snd).aestronglyMeasurable)
  have hF_int2 : Integrable F (volume.prod volume) :=
    ((φ.integrable (μ := volume)).norm.mul_prod (integrable_levySymbol hα0 n hτ).norm).mono'
      hF_meas (Eventually.of_forall fun q ↦ by
        dsimp [F]
        rw [norm_smul, norm_smul, norm_mul, Complex.norm_exp,
          show (Complex.I * (⟪q.1, q.2⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero, mul_one]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (norm_nonneg _) (norm_rieszProjNeg_le n q.2)) (norm_nonneg _))
  have hlhs : (∫ x, φ x • paperFourierInv (fun ξ ↦ levySymbol α n τ ξ • rieszProjNeg n ξ) x) =
      ((2 * Real.pi) ^ (-(n : ℤ))) • ∫ x, ∫ ξ, F (x, ξ) := by
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [paperFourierInv_apply, smul_comm, ← integral_smul]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp [F]; rw [← smul_smul]
  rw [hlhs, integral_integral_swap hF_int2, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [paperFourierInv_apply, smul_assoc, ← integral_smul_const]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp [F]; rw [mul_comm (φ x), real_inner_comm]

/-- Compatibility of `levyKernelProjMinusDist` with the bounded $L^p$ spectral projection
$\frac{1}{2}(I - \mathcal{H}) K_{\alpha,n}(\cdot, \tau)$ when $\alpha > 1$, $\mathrm{Re}(\tau) > 0$,
and $1 < p < \infty$. -/
theorem levyKernelProjMinusDist_eq_lpToTemperedDistribution {α : ℝ} (hα : 1 < α) (n : ℕ)
    {τ : ℂ} (hτ : 0 < τ.re) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    let Kp : MemLp (fun y ↦ levyKernelClifford α n y τ) p volume :=
      memLp_levyKernelClifford hα n hτ Fact.out
    levyKernelProjMinusDist α n τ hτ.le =
      lpToTemperedDistribution n p (rieszProjOpMinus n p hp1 hp_top (Kp.toLp _)) := by
  intro Kp
  have hα0 : 0 < α := zero_lt_one.trans hα
  let algCLM := (Algebra.linearMap ℂ (ComplexClifford n)).toContinuousLinearMap
  have hK_cont : Continuous (fun y ↦ levyKernelClifford α n y τ) := by
    rw [show (fun y ↦ levyKernelClifford α n y τ) = fun y ↦ algCLM (levyKernel α n y τ) from
      funext fun y ↦ by rw [levyKernelClifford_apply]; rfl]
    exact algCLM.continuous.comp (continuous_levyKernel hα0 n hτ)
  have hK_int : Integrable (fun y ↦ levyKernelClifford α n y τ) volume :=
    integrable_levyKernelClifford hα n hτ
  have hK_2 : MemLp (fun y ↦ levyKernelClifford α n y τ) 2 volume :=
    memLp_levyKernelClifford hα n hτ (by norm_num)
  have hF_eq := paperFourier_levyKernelClifford_eq hα n hτ
  have hF_int : Integrable (paperFourier (fun y ↦ levyKernelClifford α n y τ)) volume := by
    rw [funext hF_eq]; exact algCLM.integrable_comp (integrable_levySymbol hα0 n hτ)
  have hae : (⇑(rieszProjOpMinus n p hp1 hp_top (Kp.toLp _)) :
      EuclideanSpace ℝ (Fin n) → ComplexClifford n) =ᵐ[volume]
      fun x ↦ paperFourierInv (fun ξ ↦ levySymbol α n τ ξ • rieszProjPos n ξ) x := by
    rw [rieszProjOpMinus_apply]
    filter_upwards [Lp.coeFn_smul (2⁻¹ : ℂ) (Kp.toLp _ - rieszHilbertLp n p hp1 hp_top (Kp.toLp _)),
      Lp.coeFn_sub (Kp.toLp _) (rieszHilbertLp n p hp1 hp_top (Kp.toLp _)), Kp.coeFn_toLp,
      rieszHilbertLp_ae_eq_rieszHilbertFun p hp1 hp_top hK_int hK_2 Kp hF_int]
      with x h1 h2 h3 h4
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4,
      rieszProjPos_paperFourierInv_eq hK_cont hK_int hF_int x]
    congr 1; ext ξ
    rw [hF_eq ξ, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  ext φ
  rw [levyKernelProjMinusDist_apply, lpToTemperedDistribution_apply_apply]
  have hcongr : (∫ x, φ x • (rieszProjOpMinus n p hp1 hp_top (Kp.toLp _)) x) =
      ∫ x, φ x • paperFourierInv (fun ξ ↦ levySymbol α n τ ξ • rieszProjPos n ξ) x :=
    integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hcongr]
  let F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ComplexClifford n :=
    fun q ↦ (φ q.1 * Complex.exp (Complex.I * (⟪q.1, q.2⟫_ℝ : ℂ))) •
      (levySymbol α n τ q.2 • rieszProjPos n q.2)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    (((φ.continuous.measurable.comp measurable_fst).mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          (Continuous.inner continuous_fst continuous_snd).measurable)))).aestronglyMeasurable.smul
      (((measurable_levySymbol' α n τ).smul
        (measurable_rieszProjPos n)).comp measurable_snd).aestronglyMeasurable)
  have hF_int2 : Integrable F (volume.prod volume) :=
    ((φ.integrable (μ := volume)).norm.mul_prod (integrable_levySymbol hα0 n hτ).norm).mono'
      hF_meas (Eventually.of_forall fun q ↦ by
        dsimp [F]
        rw [norm_smul, norm_smul, norm_mul, Complex.norm_exp,
          show (Complex.I * (⟪q.1, q.2⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero, mul_one]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (norm_nonneg _) (norm_rieszProjPos_le n q.2)) (norm_nonneg _))
  have hlhs : (∫ x, φ x • paperFourierInv (fun ξ ↦ levySymbol α n τ ξ • rieszProjPos n ξ) x) =
      ((2 * Real.pi) ^ (-(n : ℤ))) • ∫ x, ∫ ξ, F (x, ξ) := by
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [paperFourierInv_apply, smul_comm, ← integral_smul]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp [F]; rw [← smul_smul]
  rw [hlhs, integral_integral_swap hF_int2, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [paperFourierInv_apply, smul_assoc, ← integral_smul_const]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp [F]; rw [mul_comm (φ x), real_inner_comm]

/-! ### 2a. Verification of the Cauchy Problem Eq. (7) & Specializations -/

/-- Exact Plancherel Fourier identity for the fundamental solution $\Phi_\alpha(\cdot, t; \theta)$
in $L^2$: $(\mathcal{F}_{L^2} \Phi_\alpha(\cdot, t; \theta))(\xi) =
\text{spaceFracDiracSymbol}\,\alpha\,n\,t\,\theta\,\xi$ almost everywhere. -/
private theorem paperFourierL2_spaceFracDiracKernel_ae {α : ℝ} (hα : 1 < α) (n : ℕ) {t θ : ℝ}
    (ht : 0 < t) (hθ : |θ| < 1) :
    ∀ᵐ ξ : EuclideanSpace ℝ (Fin n),
      paperFourierL2 n
        ((memLp_spaceFracDiracKernel hα n ht hθ (by norm_num)).toLp
          (fun x ↦ spaceFracDiracKernel α n x t θ)) ξ =
        spaceFracDiracSymbol α n t θ ξ := by
  let τ₁ : ℂ := (t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)
  let τ₂ : ℂ := (t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)
  have hτ₁ : 0 < τ₁.re := re_skewTime_pos ht hθ
  have hτ₂ : 0 < τ₂.re := re_skewTime_neg_pos ht hθ
  have hK₁_int : Integrable (fun y ↦ levyKernelClifford α n y τ₁) volume :=
    integrable_levyKernelClifford hα n hτ₁
  have hK₂_int : Integrable (fun y ↦ levyKernelClifford α n y τ₂) volume :=
    integrable_levyKernelClifford hα n hτ₂
  have hK₁_2 : MemLp (fun y ↦ levyKernelClifford α n y τ₁) 2 volume :=
    memLp_levyKernelClifford hα n hτ₁ (by norm_num)
  have hK₂_2 : MemLp (fun y ↦ levyKernelClifford α n y τ₂) 2 volume :=
    memLp_levyKernelClifford hα n hτ₂ (by norm_num)
  let Φ2 : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (memLp_spaceFracDiracKernel hα n ht hθ (by norm_num)).toLp
      (fun x ↦ spaceFracDiracKernel α n x t θ)
  have hΦ2_eq : Φ2 = rieszProjOpPlus n 2 (by norm_num) (by norm_num) (hK₁_2.toLp _) +
      rieszProjOpMinus n 2 (by norm_num) (by norm_num) (hK₂_2.toLp _) :=
    Lp.ext ((memLp_spaceFracDiracKernel hα n ht hθ (by norm_num)).coeFn_toLp.trans
      (spaceFracDiracKernel_ae_eq_rieszProjOp_lp hα n ht hθ 2 (by norm_num) (by norm_num)).symm)
  let F := (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n))
    (ComplexClifford n)).toContinuousLinearEquiv.toContinuousLinearMap
  have hF_op1 : F (rieszProjOpPlus n 2 (by norm_num) (by norm_num) (hK₁_2.toLp _)) =
      (2⁻¹ : ℂ) • (F (hK₁_2.toLp _) + F (rieszHilbertL2 n (hK₁_2.toLp _))) := by
    rw [rieszProjOpPlus_apply, rieszHilbertLp_two, map_smul, map_add]
  have hF_op2 : F (rieszProjOpMinus n 2 (by norm_num) (by norm_num) (hK₂_2.toLp _)) =
      (2⁻¹ : ℂ) • (F (hK₂_2.toLp _) - F (rieszHilbertL2 n (hK₂_2.toLp _))) := by
    rw [rieszProjOpMinus_apply, rieszHilbertLp_two, map_smul, map_sub]
  have hF_tot : ⇑(𝓕 Φ2 : Lp (ComplexClifford n) 2 volume) =ᵐ[volume]
      fun η ↦ spaceFracDiracSymbol α n t θ ((2 * Real.pi) • η) := by
    change ⇑(F Φ2) =ᵐ[volume] _
    rw [hΦ2_eq, map_add, hF_op1, hF_op2]
    filter_upwards [Lp.coeFn_add
        ((2⁻¹ : ℂ) • (F (hK₁_2.toLp _) + F (rieszHilbertL2 n (hK₁_2.toLp _))))
        ((2⁻¹ : ℂ) • (F (hK₂_2.toLp _) - F (rieszHilbertL2 n (hK₂_2.toLp _)))),
      Lp.coeFn_smul (2⁻¹ : ℂ) (F (hK₁_2.toLp _) + F (rieszHilbertL2 n (hK₁_2.toLp _))),
      Lp.coeFn_smul (2⁻¹ : ℂ) (F (hK₂_2.toLp _) - F (rieszHilbertL2 n (hK₂_2.toLp _))),
      Lp.coeFn_add (F (hK₁_2.toLp _)) (F (rieszHilbertL2 n (hK₁_2.toLp _))),
      Lp.coeFn_sub (F (hK₂_2.toLp _)) (F (rieszHilbertL2 n (hK₂_2.toLp _))),
      hK₁_int.coeFn_fourier_toLp hK₁_2, hK₂_int.coeFn_fourier_toLp hK₂_2,
      fourier_rieszHilbertL2_ae n (hK₁_2.toLp _),
      fourier_rieszHilbertL2_ae n (hK₂_2.toLp _)]
      with η ha1 ha2 ha3 ha4 ha5 hk1 hk2 hr1 hr2
    rw [ha1, Pi.add_apply, ha2, ha3, Pi.smul_apply, Pi.smul_apply, ha4, ha5, Pi.add_apply,
      Pi.sub_apply]
    change (2⁻¹ : ℂ) • ((𝓕 (hK₁_2.toLp _)) η + (𝓕 (rieszHilbertL2 n (hK₁_2.toLp _))) η) +
      (2⁻¹ : ℂ) • ((𝓕 (hK₂_2.toLp _)) η - (𝓕 (rieszHilbertL2 n (hK₂_2.toLp _))) η) = _
    rw [hr1, hr2, hk1, hk2, fourier_eq_paperFourier, fourier_eq_paperFourier,
      paperFourier_levyKernelClifford_eq hα n hτ₁, paperFourier_levyKernelClifford_eq hα n hτ₂,
      ← rieszHilbertSymbol_smul n Real.two_pi_pos η,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      mul_smul_comm, mul_one, mul_smul_comm, mul_one]
    rw [spaceFracDiracSymbol_apply, rieszProjNeg_eq_add_rieszHilbertSymbol,
      rieszProjPos_eq_sub_rieszHilbertSymbol]
    simp only [smul_add, smul_sub, ← smul_assoc, smul_eq_mul]
    simp only [mul_comm (2⁻¹ : ℂ)]
    rfl
  have hae_scale : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n),
      (𝓕 Φ2 : Lp (ComplexClifford n) 2 volume) ((2 * Real.pi)⁻¹ • ξ) =
        spaceFracDiracSymbol α n t θ ξ := by
    refine (QuasiMeasurePreserving.ae
      ⟨(measurable_id.const_smul ((2 * Real.pi)⁻¹ : ℝ)).aemeasurable,
        Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ ?_⟩ hF_tot).mono fun ξ hξ ↦ ?_
    · change (Measure.map (fun x : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi)⁻¹ • x) volume) s = 0
      rw [Measure.map_addHaar_smul volume (inv_ne_zero Real.two_pi_pos.ne'), smul_apply, h0,
        smul_zero]
    · change (𝓕 Φ2 : Lp (ComplexClifford n) 2 volume) ((2 * Real.pi)⁻¹ • ξ) =
          spaceFracDiracSymbol α n t θ ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ)) at hξ
      rwa [smul_inv_smul₀ Real.two_pi_pos.ne'] at hξ
  filter_upwards [hae_scale] with ξ hξ
  change paperFourierL2 n Φ2 ξ = _; rw [paperFourierL2_apply, hξ]

/-- Verification of the space-fractional Dirac evolution equation (Eq. (7)):
for $\alpha > 1$, $t > 0$, $|\theta| < 1$, and all $x \in \mathbb{R}^n$,
$\partial_t \Phi_\alpha(x, t; \theta) =
-(-\Delta)^{\alpha/2} \exp\left(\frac{i\pi\theta}{2}\mathcal{H}\right)
\Phi_\alpha(\cdot, t; \theta)(x)$
when `n ≥ 1`. -/
theorem hasDerivAt_spaceFracDiracKernel_time {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n)
    {t θ : ℝ} (ht : 0 < t) (hθ : |θ| < 1) (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s : ℝ ↦ spaceFracDiracKernel α n x s θ)
      (-fracLaplacianFromL2 α
        (fracRieszHilbertL2 n θ ((memLp_spaceFracDiracKernel hα n ht hθ (by norm_num)).toLp
          (fun y ↦ spaceFracDiracKernel α n y t θ))) x) t := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  let r₀ : ℝ := t / 2
  have hr₀ : 0 < r₀ := half_pos ht
  let cθ : ℝ := Real.cos (Real.pi * θ / 2)
  have hcθ : 0 < cθ := by
    have heq : cθ = ((1 : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)).re := by
      rw [one_mul]
      simpa using (re_skewTime_eq 1 θ).symm
    rw [heq]; simpa using re_skewTime_pos one_pos hθ
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ComplexClifford n := fun s ξ ↦
    Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • spaceFracDiracSymbol α n s θ ξ
  let F' : ℝ → EuclideanSpace ℝ (Fin n) → ComplexClifford n := fun s ξ ↦
    Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) •
      (-(‖ξ‖ ^ α : ℝ) • ((Real.cos (Real.pi * θ / 2) : ℂ) • (1 : ComplexClifford n) +
        (Complex.I * Real.sin (Real.pi * θ / 2)) • rieszHilbertSymbol n ξ) *
        spaceFracDiracSymbol α n s θ ξ)
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun s ↦
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).aestronglyMeasurable.smul
        (measurable_spaceFracDiracSymbol α n s θ).aestronglyMeasurable)
  have hF_int : Integrable (F t) volume := by
    refine Integrable.mono' (integrable_spaceFracDiracSymbol hα0 n ht hθ).norm ?_
      (Eventually.of_forall fun ξ ↦ ?_)
    · exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).aestronglyMeasurable.smul
        (measurable_spaceFracDiracSymbol α n t θ).aestronglyMeasurable)
    · rw [norm_smul, Complex.norm_exp, show (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)).re = 0 by simp,
        Real.exp_zero, one_mul]
  have hF'_meas : AEStronglyMeasurable (F' t) volume := by
    have h1 : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) volume :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).aestronglyMeasurable
    have h2 : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        -(‖ξ‖ ^ α : ℝ) • ((Real.cos (Real.pi * θ / 2) : ℂ) • (1 : ComplexClifford n) +
          (Complex.I * Real.sin (Real.pi * θ / 2)) • rieszHilbertSymbol n ξ)) := by
      have hm_pow : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ -(‖ξ‖ ^ α)) :=
        (measurable_norm.pow_const α).neg
      have hm_mat : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (Real.cos (Real.pi * θ / 2) : ℂ) • (1 : ComplexClifford n) +
            (Complex.I * Real.sin (Real.pi * θ / 2)) • rieszHilbertSymbol n ξ) :=
        Measurable.add measurable_const
          ((measurable_rieszHilbertSymbol n).const_smul
            (Complex.I * (Real.sin (Real.pi * θ / 2) : ℂ)))
      exact hm_pow.smul hm_mat
    exact h1.smul ((h2.mul (measurable_spaceFracDiracSymbol α n t θ)).aestronglyMeasurable)
  have h_lip : ∀ᵐ ξ ∂volume, ∀ s ∈ Metric.ball t r₀,
      ‖F' s ξ‖ ≤ (2 * Real.sqrt (2 ^ n) * 2) * (‖ξ‖ ^ α * Real.exp (-(r₀ * cθ) * ‖ξ‖ ^ α)) := by
    refine Eventually.of_forall fun ξ s hs ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_pos : r₀ ≤ s := by dsimp [r₀] at hs ⊢; linarith [(abs_lt.mp hs).1]
    have hs_gt : 0 < s := hr₀.trans_le hs_pos
    let Mξ : ComplexClifford n :=
      (Real.cos (Real.pi * θ / 2) : ℂ) • (1 : ComplexClifford n) +
        (Complex.I * Real.sin (Real.pi * θ / 2)) • rieszHilbertSymbol n ξ
    have hMξ : ‖Mξ‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_one_complexClifford, mul_one,
        norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |Real.cos (Real.pi * θ / 2)| ≤ 1 := Real.abs_cos_le_one _
      have h2 : |Real.sin (Real.pi * θ / 2)| * ‖rieszHilbertSymbol n ξ‖ ≤ 1 := by
        calc |Real.sin (Real.pi * θ / 2)| * ‖rieszHilbertSymbol n ξ‖
            ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (norm_rieszHilbertSymbol_le n ξ)
              (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      linarith
    have hsym_le : ‖spaceFracDiracSymbol α n s θ ξ‖ ≤ 2 * Real.exp (-(r₀ * cθ) * ‖ξ‖ ^ α) := by
      refine (norm_spaceFracDiracSymbol_le_of_pos n hs_gt hθ ξ).trans ?_
      gcongr
    dsimp [F']
    rw [norm_smul, Complex.norm_exp, show (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)).re = 0 by simp,
      Real.exp_zero, one_mul]
    calc ‖-(‖ξ‖ ^ α : ℝ) • Mξ * spaceFracDiracSymbol α n s θ ξ‖
        ≤ Real.sqrt (2 ^ n) * ‖-(‖ξ‖ ^ α : ℝ) • Mξ‖ * ‖spaceFracDiracSymbol α n s θ ξ‖ :=
          norm_mul_le n _ _
      _ = Real.sqrt (2 ^ n) * (‖ξ‖ ^ α * ‖Mξ‖) * ‖spaceFracDiracSymbol α n s θ ξ‖ := by
          rw [neg_smul, norm_neg, norm_smul,
            Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      _ ≤ Real.sqrt (2 ^ n) * (‖ξ‖ ^ α * 2) * (2 * Real.exp (-(r₀ * cθ) * ‖ξ‖ ^ α)) := by
          gcongr
      _ = (2 * Real.sqrt (2 ^ n) * 2) * (‖ξ‖ ^ α * Real.exp (-(r₀ * cθ) * ‖ξ‖ ^ α)) := by ring
  have hbound_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (2 * Real.sqrt (2 ^ n) * 2) * (‖ξ‖ ^ α * Real.exp (-(r₀ * cθ) * ‖ξ‖ ^ α))) volume :=
    (integrable_rpow_mul_exp_neg_rpow hα0 (mul_pos hr₀ hcθ) hα0.le).const_mul _
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨0, stdBasisVec n ⟨0, hn⟩, fun h ↦ by have hn0 := congr_arg norm h; simp at hn0⟩
  have hae_ne : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume, ξ ≠ 0 :=
    Measure.ae_ne volume (0 : EuclideanSpace ℝ (Fin n))
  have h_diff : ∀ᵐ ξ ∂volume, ∀ s ∈ Metric.ball t r₀,
      HasDerivAt (fun u ↦ F u ξ) (F' s ξ) s := by
    filter_upwards [hae_ne] with ξ hξ s _
    exact (hasDerivAt_spaceFracDiracSymbol_time α n s θ hξ).const_smul
      (Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)))
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hr₀)
    hF_meas hF_int hF'_meas h_lip hbound_int h_diff).2
  have hderiv := hderiv_int.const_smul ((2 * Real.pi) ^ (-(n : ℤ)))
  change HasDerivAt (fun s : ℝ ↦ ((2 * Real.pi) ^ (-(n : ℤ))) • ∫ ξ, F s ξ) _ t at hderiv
  rw [show (fun s : ℝ ↦ ((2 * Real.pi) ^ (-(n : ℤ))) • ∫ ξ, F s ξ) =
      fun s ↦ spaceFracDiracKernel α n x s θ from funext fun s ↦ by
        rw [spaceFracDiracKernel_apply, paperFourierInv_apply]] at hderiv
  have hrhs : ((2 * Real.pi) ^ (-(n : ℤ))) • ∫ ξ, F' t ξ =
      -fracLaplacianFromL2 α (fracRieszHilbertL2 n θ
        ((memLp_spaceFracDiracKernel hα n ht hθ (by norm_num)).toLp
          (fun y ↦ spaceFracDiracKernel α n y t θ))) x := by
    rw [fracLaplacianFromL2_apply, paperFourierInv_apply, ← smul_neg, ← integral_neg]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [paperFourierL2_fracRieszHilbertL2_ae hn θ
        ((memLp_spaceFracDiracKernel hα n ht hθ (by norm_num)).toLp
          (fun y ↦ spaceFracDiracKernel α n y t θ)),
      paperFourierL2_spaceFracDiracKernel_ae hα n ht hθ, hae_ne] with ξ h1 h2 hξ
    dsimp only [F']
    rw [h1, h2, exp_rieszHilbertSymbol n hξ θ, neg_smul, neg_mul, smul_neg, smul_mul_assoc]
  exact hrhs ▸ hderiv

/-- Distributional initial condition (Eq. (7)) $\lim_{t \to 0^+} \int_{\mathbb{R}^n}
\varphi(x)\,\Phi_\alpha(x, t; \theta)\,dx = \varphi(0) \cdot 1$ for all $\alpha > 0$,
$|\theta| < 1$, and $\varphi \in \mathcal{S}(\mathbb{R}^n; \mathbb{C})$. -/
theorem tendsto_spaceFracDiracKernel_schwartz_zero {α : ℝ} (hα : 0 < α) (n : ℕ) {θ : ℝ}
    (hθ : |θ| < 1) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Tendsto (fun t : ℝ ↦ ∫ x, φ x • spaceFracDiracKernel α n x t θ) (𝓝[>] 0)
      (𝓝 (φ 0 • (1 : ComplexClifford n))) := by
  have hcongr : (fun t : ℝ ↦ ∫ x, φ x • spaceFracDiracKernel α n x t θ) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ ∫ ξ, paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ •
        spaceFracDiracSymbol α n t θ ξ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact integral_smul_spaceFracDiracKernel_schwartz hα n (mem_Ioi.mp ht) hθ φ
  refine Tendsto.congr' hcongr.symm ?_
  have hψ_int : Integrable (paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ)) volume := by
    rw [← coe_paperFourierInvSchwartz]; exact (paperFourierInvSchwartz ℂ n φ).integrable
  have htarget : φ 0 • (1 : ComplexClifford n) =
      ∫ ξ, paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ • (1 : ComplexClifford n) := by
    have hinv := congr_fun (paperFourier_paperFourierInv_schwartz φ) 0
    rw [paperFourier_apply] at hinv
    have hphi0 : φ 0 = ∫ ξ, paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
      simpa using hinv.symm
    rw [hphi0, integral_smul_const]
  rw [htarget]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ξ ↦ 2 * ‖paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖) ?_ ?_
    (hψ_int.norm.const_mul 2) ?_
  · filter_upwards [self_mem_nhdsWithin] with t _
    exact hψ_int.aestronglyMeasurable.smul
      (measurable_spaceFracDiracSymbol α n t θ).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hre : 0 < t * Real.cos (Real.pi * θ / 2) := by
      rw [← re_skewTime_eq]; exact re_skewTime_pos (mem_Ioi.mp ht) hθ
    filter_upwards with ξ
    rw [norm_smul, mul_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_spaceFracDiracSymbol_le_of_pos n (mem_Ioi.mp ht) hθ ξ).trans ?_
    exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by
      nlinarith [Real.rpow_nonneg (norm_nonneg ξ) α]))
  · filter_upwards with ξ
    have hcont : Continuous (fun t : ℝ ↦ spaceFracDiracSymbol α n t θ ξ) := by
      rw [funext fun t ↦ spaceFracDiracSymbol_apply α n t θ ξ]
      have hc1 : Continuous (fun t : ℝ ↦
          levySymbol α n ((t : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) ξ) := by
        rw [funext fun t ↦ levySymbol_apply α n _ ξ]
        exact Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.mul continuous_const).neg).mul continuous_const)
      have hc2 : Continuous (fun t : ℝ ↦
          levySymbol α n ((t : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)) ξ) := by
        rw [funext fun t ↦ levySymbol_apply α n _ ξ]
        exact Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.mul continuous_const).neg).mul continuous_const)
      exact (hc1.smul continuous_const).add (hc2.smul continuous_const)
    have hlim : Tendsto (fun t : ℝ ↦ spaceFracDiracSymbol α n t θ ξ) (𝓝[>] 0) (𝓝 1) :=
      (spaceFracDiracSymbol_zero_time α n θ ξ) ▸
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.smul hlim

/-- Exact distributional initial value $\Phi_\alpha(\cdot, 0; \theta) = \delta$ (Eq. (7))
across the full closed admissibility range $|\theta| \le \min\{\alpha - 2m, 2m + 2 - \alpha\}$. -/
theorem spaceFracDiracDist_zero_time {m : ℕ} (α : ℝ) (n : ℕ) (θ : ℝ)
    (hadm : IsAdmissibleOrderSkewness m α θ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    spaceFracDiracDist α n 0 θ hadm le_rfl φ = φ 0 • (1 : ComplexClifford n) := by
  rw [spaceFracDiracDist_apply]
  simp_rw [spaceFracDiracSymbol_zero_time]
  rw [integral_smul_const]
  have hinv := congr_fun (paperFourier_paperFourierInv_schwartz φ) 0
  rw [paperFourier_apply] at hinv
  have hphi0 : φ 0 = ∫ ξ, paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
    simpa using hinv.symm
  rw [hphi0]

/-- Distributional initial convergence $\lim_{t \to 0^+} \Phi_\alpha(\cdot, t; \theta) = \delta$
on $\mathcal{S}(\mathbb{R}^n; \mathbb{C})$ (Eq. (7)) across the full closed admissibility range
$2m \le \alpha < 2m + 2$, $|\theta| \le \min\{\alpha - 2m, 2m + 2 - \alpha\}$ (including the
imaginary-time boundary $|\theta| = 1$). -/
theorem tendsto_spaceFracDiracDist_schwartz_zero {m : ℕ} (α : ℝ) (n : ℕ) (θ : ℝ)
    (hadm : IsAdmissibleOrderSkewness m α θ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Tendsto (fun s : ℝ ↦ if hs : 0 ≤ s then spaceFracDiracDist α n s θ hadm hs φ else 0)
      (𝓝[>] 0) (𝓝 (φ 0 • (1 : ComplexClifford n))) := by
  have hcongr :
      (fun s : ℝ ↦ if hs : 0 ≤ s then spaceFracDiracDist α n s θ hadm hs φ else 0) =ᶠ[𝓝[>] 0]
      fun s : ℝ ↦ ∫ ξ, paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ •
        spaceFracDiracSymbol α n s θ ξ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    split_ifs with h_nn
    · rw [spaceFracDiracDist_apply]
    · exact absurd (mem_Ioi.mp hs).le h_nn
  refine Tendsto.congr' hcongr.symm ?_
  have hψ_int : Integrable (paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ)) volume := by
    rw [← coe_paperFourierInvSchwartz]; exact (paperFourierInvSchwartz ℂ n φ).integrable
  have htarget : φ 0 • (1 : ComplexClifford n) =
      ∫ ξ, paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ • (1 : ComplexClifford n) := by
    have hinv := congr_fun (paperFourier_paperFourierInv_schwartz φ) 0
    rw [paperFourier_apply] at hinv
    have hphi0 : φ 0 = ∫ ξ, paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
      simpa using hinv.symm
    rw [hphi0, integral_smul_const]
  rw [htarget]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ξ ↦ 2 * ‖paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖) ?_ ?_
    (hψ_int.norm.const_mul 2) ?_
  · filter_upwards [self_mem_nhdsWithin] with s _
    exact hψ_int.aestronglyMeasurable.smul
      (measurable_spaceFracDiracSymbol α n s θ).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards with ξ
    rw [norm_smul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left
      (norm_spaceFracDiracSymbol_le n hadm (mem_Ioi.mp hs).le ξ) (norm_nonneg _)
  · filter_upwards with ξ
    have hcont : Continuous (fun s : ℝ ↦ spaceFracDiracSymbol α n s θ ξ) := by
      rw [funext fun s ↦ spaceFracDiracSymbol_apply α n s θ ξ]
      have hc1 : Continuous (fun s : ℝ ↦
          levySymbol α n ((s : ℂ) * Complex.exp (Complex.I * Real.pi * θ / 2)) ξ) := by
        rw [funext fun s ↦ levySymbol_apply α n _ ξ]
        exact Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.mul continuous_const).neg).mul continuous_const)
      have hc2 : Continuous (fun s : ℝ ↦
          levySymbol α n ((s : ℂ) * Complex.exp (-Complex.I * Real.pi * θ / 2)) ξ) := by
        rw [funext fun s ↦ levySymbol_apply α n _ ξ]
        exact Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.mul continuous_const).neg).mul continuous_const)
      exact (hc1.smul continuous_const).add (hc2.smul continuous_const)
    have hlim : Tendsto (fun s : ℝ ↦ spaceFracDiracSymbol α n s θ ξ) (𝓝[>] 0) (𝓝 1) :=
      (spaceFracDiracSymbol_zero_time α n θ ξ) ▸
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.smul hlim

/-- Distributional Cauchy evolution ODE (Eq. (7)) in $\mathcal{S}'$ across the full closed
admissibility range $m \ge 1$, $n \ge 1$, $2m \le \alpha < 2m + 2$,
$|\theta| \le \min\{\alpha - 2m, 2m + 2 - \alpha\}$ (including $|\theta| = 1$), and $t > 0$. -/
theorem hasDerivAt_spaceFracDiracDist_time {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {α θ t : ℝ}
    (hadm : IsAdmissibleOrderSkewness m α θ) (ht : 0 < t)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    HasDerivAt (fun s : ℝ ↦ if hs : 0 ≤ s then spaceFracDiracDist α n s θ hadm hs φ else 0)
      (∫ ξ, paperFourierInv (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ •
        (-(‖ξ‖ ^ α : ℝ) • ((Real.cos (Real.pi * θ / 2) : ℂ) • (1 : ComplexClifford n) +
          (Complex.I * Real.sin (Real.pi * θ / 2)) • rieszHilbertSymbol n ξ) *
          spaceFracDiracSymbol α n t θ ξ)) t := by
  have hα : 1 < α := one_lt_alpha_of_isAdmissible hm hadm
  have hα0 : 0 < α := zero_lt_one.trans hα
  let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := paperFourierInvSchwartz ℂ n φ
  let r₀ : ℝ := t / 2
  have hr₀ : 0 < r₀ := half_pos ht
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ComplexClifford n := fun s ξ ↦
    (ψ ξ) • spaceFracDiracSymbol α n s θ ξ
  let F' : ℝ → EuclideanSpace ℝ (Fin n) → ComplexClifford n := fun s ξ ↦
    (ψ ξ) • (-(‖ξ‖ ^ α : ℝ) • ((Real.cos (Real.pi * θ / 2) : ℂ) • (1 : ComplexClifford n) +
      (Complex.I * Real.sin (Real.pi * θ / 2)) • rieszHilbertSymbol n ξ) *
      spaceFracDiracSymbol α n s θ ξ)
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun s ↦
      ψ.continuous.aestronglyMeasurable.smul
        (measurable_spaceFracDiracSymbol α n s θ).aestronglyMeasurable
  have hF_int : Integrable (F t) volume := by
    refine (ψ.integrable (μ := volume)).norm.const_mul 2 |>.mono' (hF_meas.self_of_nhds)
      (Eventually.of_forall fun ξ ↦ ?_)
    dsimp [F]; rw [norm_smul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (norm_spaceFracDiracSymbol_le n hadm ht.le ξ) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' t) volume := by
    have hm_pow : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ -(‖ξ‖ ^ α)) :=
      (measurable_norm.pow_const α).neg
    have hm_mat : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (Real.cos (Real.pi * θ / 2) : ℂ) • (1 : ComplexClifford n) +
          (Complex.I * Real.sin (Real.pi * θ / 2)) • rieszHilbertSymbol n ξ) :=
      Measurable.add measurable_const
        ((measurable_rieszHilbertSymbol n).const_smul
          (Complex.I * (Real.sin (Real.pi * θ / 2) : ℂ)))
    exact ψ.continuous.aestronglyMeasurable.smul
      (((hm_pow.smul hm_mat).mul (measurable_spaceFracDiracSymbol α n t θ)).aestronglyMeasurable)
  have h_lip : ∀ᵐ ξ ∂volume, ∀ s ∈ Metric.ball t r₀,
      ‖F' s ξ‖ ≤ (4 * Real.sqrt (2 ^ n)) * (‖ξ‖ ^ α * ‖ψ ξ‖) := by
    refine Eventually.of_forall fun ξ s hs ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_nn : 0 ≤ s := by dsimp [r₀] at hs; linarith [(abs_lt.mp hs).1]
    let Mξ : ComplexClifford n :=
      (Real.cos (Real.pi * θ / 2) : ℂ) • (1 : ComplexClifford n) +
        (Complex.I * Real.sin (Real.pi * θ / 2)) • rieszHilbertSymbol n ξ
    have hMξ : ‖Mξ‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_one_complexClifford, mul_one,
        norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |Real.cos (Real.pi * θ / 2)| ≤ 1 := Real.abs_cos_le_one _
      have h2 : |Real.sin (Real.pi * θ / 2)| * ‖rieszHilbertSymbol n ξ‖ ≤ 1 := by
        calc |Real.sin (Real.pi * θ / 2)| * ‖rieszHilbertSymbol n ξ‖
            ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (norm_rieszHilbertSymbol_le n ξ)
              (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      linarith
    dsimp [F']
    rw [norm_smul]
    calc ‖ψ ξ‖ * ‖-(‖ξ‖ ^ α : ℝ) • Mξ * spaceFracDiracSymbol α n s θ ξ‖
        ≤ ‖ψ ξ‖ * (Real.sqrt (2 ^ n) * ‖-(‖ξ‖ ^ α : ℝ) • Mξ‖ *
            ‖spaceFracDiracSymbol α n s θ ξ‖) := by gcongr; exact norm_mul_le n _ _
      _ = ‖ψ ξ‖ * (Real.sqrt (2 ^ n) * (‖ξ‖ ^ α * ‖Mξ‖) *
            ‖spaceFracDiracSymbol α n s θ ξ‖) := by
          rw [neg_smul, norm_neg, norm_smul,
            Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      _ ≤ ‖ψ ξ‖ * (Real.sqrt (2 ^ n) * (‖ξ‖ ^ α * 2) * 2) := by
          gcongr; exact norm_spaceFracDiracSymbol_le n hadm hs_nn ξ
      _ = (4 * Real.sqrt (2 ^ n)) * (‖ξ‖ ^ α * ‖ψ ξ‖) := by ring
  have hpow_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ α * ‖ψ ξ‖) volume := by
    let k : ℕ := Nat.ceil α
    have hk_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ k * ‖ψ ξ‖) volume :=
      ψ.integrable_pow_mul volume k
    refine ((ψ.integrable (μ := volume)).norm.add hk_int).mono'
      ((measurable_norm.pow_const α).mul ψ.continuous.norm.measurable).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
    have hle_sum : ‖ξ‖ ^ α ≤ 1 + ‖ξ‖ ^ k := by
      rcases le_or_gt ‖ξ‖ 1 with hle | hgt
      · have hle1 : ‖ξ‖ ^ α ≤ 1 := Real.rpow_le_one (norm_nonneg _) hle hα0.le
        linarith [pow_nonneg (norm_nonneg ξ) k]
      · have hk_ge : α ≤ (k : ℝ) := Nat.le_ceil α
        have hle_k : ‖ξ‖ ^ α ≤ ‖ξ‖ ^ k := by
          simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hgt.le hk_ge
        linarith
    calc ‖ξ‖ ^ α * ‖ψ ξ‖
        ≤ (1 + ‖ξ‖ ^ k) * ‖ψ ξ‖ := mul_le_mul_of_nonneg_right hle_sum (norm_nonneg _)
      _ = ((fun a ↦ ‖ψ a‖) + fun ξ ↦ ‖ξ‖ ^ k * ‖ψ ξ‖) ξ := by dsimp; ring
  have hbound_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (4 * Real.sqrt (2 ^ n)) * (‖ξ‖ ^ α * ‖ψ ξ‖)) volume := hpow_int.const_mul _
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨0, stdBasisVec n ⟨0, hn⟩, fun h ↦ by have hn0 := congr_arg norm h; simp at hn0⟩
  have hae_ne : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume, ξ ≠ 0 :=
    Measure.ae_ne volume (0 : EuclideanSpace ℝ (Fin n))
  have h_diff : ∀ᵐ ξ ∂volume, ∀ s ∈ Metric.ball t r₀,
      HasDerivAt (fun u ↦ F u ξ) (F' s ξ) s := by
    filter_upwards [hae_ne] with ξ hξ s _
    exact (hasDerivAt_spaceFracDiracSymbol_time α n s θ hξ).const_smul (ψ ξ)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hr₀)
    hF_meas hF_int hF'_meas h_lip hbound_int h_diff).2
  have hcongr : (fun s : ℝ ↦ ∫ ξ, F s ξ) =ᶠ[𝓝 t]
      fun s : ℝ ↦ if hs : 0 ≤ s then spaceFracDiracDist α n s θ hadm hs φ else 0 := by
    filter_upwards [Metric.ball_mem_nhds t hr₀] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_nn : 0 ≤ s := by dsimp [r₀] at hs; linarith [(abs_lt.mp hs).1]
    split_ifs
    rw [spaceFracDiracDist_apply]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp [F, ψ]; rw [coe_paperFourierInvSchwartz]
  have hderiv' := hderiv.congr_of_eventuallyEq hcongr.symm
  convert hderiv' using 2 with ξ
  dsimp [F', ψ]; rw [coe_paperFourierInvSchwartz]

/-- Higher-order polyharmonic heat specialization (Remark 2):
for $\alpha = 2m$ ($m \ge 1$) and $\theta = 0$, `(m, 2m, 0)` is admissible and
$\Phi_{2m}(x, t; 0) = K_{2m, n}(x, t)$. -/
theorem spaceFracDiracKernel_two_mul_nat_theta_zero {m : ℕ} (_ : 1 ≤ m) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    IsAdmissibleOrderSkewness m (2 * (m : ℝ)) 0 ∧
      spaceFracDiracKernel (2 * (m : ℝ)) n x t 0 =
        levyKernelClifford (2 * (m : ℝ)) n x (t : ℂ) := by
  refine ⟨?_, spaceFracDiracKernel_theta_zero _ n x t⟩
  rw [isAdmissibleOrderSkewness_iff]
  refine ⟨le_rfl, by linarith, ?_⟩
  rw [abs_zero]
  exact le_min (by linarith) (by linarith)


end Papers.arxiv_2104_01500
