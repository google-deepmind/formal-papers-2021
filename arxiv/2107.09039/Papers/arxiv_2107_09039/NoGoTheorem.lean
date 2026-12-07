module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Mera, Tomoki Ozawa, "Engineering
   geometrically flat Chern bands with Fubini-Study K\"ahler structure", arXiv:2107.09039 (v2),
   https://arxiv.org/abs/2107.09039, DOI: https://doi.org/10.1103/PhysRevB.104.115160. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09039.ThetaSections
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Finite-Band Flat Kähler No-Go Theorem

Formalization of Sections 3–4 of Appendix C (*No-go theorem: impossibility of having nontrivial flat
Kähler bands for finite total number of bands*) of Mera and Ozawa (`arXiv:2107.09039v2`), building
on `ThetaSections` and verified completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Unconditional holomorphic factor and `k₁`-averaged Gaussian comb**: construction of a global
   holomorphic factor `C(z)` from `f^* ω_FS = ω` via harmonic conjugation and Liouville's theorem,
   and exact diagonalization of the `k₁`-average of `F(k₁ + τ k₂)` into `gaussianComb`.
2. **Poisson summation and impossibility**: exact `L²`-norm formula, strict positivity of the
   `C`-th Fourier mode of `gaussianComb` whenever `A ≠ 0`, concluding
   `no_flat_kahler_band_of_factor` and `no_flat_kahler_band_finite`.
-/

public section

namespace Papers.arxiv_2107_09039

open scoped ComplexConjugate

noncomputable section

/-! ### Private Theta and Fourier Helpers -/

private def cTau (C : ℕ+) (τ : UpperHalfPlane) : UpperHalfPlane :=
  ⟨(C : ℂ) * (τ : ℂ), by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr C.pos) τ.im_pos⟩

private noncomputable def thetaTerm (C : ℕ+) (l : Fin C) (τ : UpperHalfPlane) (z : ℂ) (m : ℤ) :
    ℂ :=
  Complex.exp (Complex.I * Real.pi * (τ : ℂ) * (((C : ℤ) * m + (l : ℤ) : ℤ) : ℂ) ^ 2 / (C : ℂ) +
    Complex.I * (((C : ℤ) * m + (l : ℤ) : ℤ) : ℂ) * z)

private lemma thetaBasisSection_hasSum_term (C : ℕ+) (l : Fin C) (τ : UpperHalfPlane) (z : ℂ) :
    HasSum (thetaTerm C l τ z) (thetaBasisSection C l τ z) := by
  have hC : (C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.ne_zero
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  rw [thetaBasisSection_apply]
  refine (hasSum_thetaChar ((l : ℝ) / (C : ℝ)) 0 ((C : ℂ) * z / (2 * Real.pi))
    (cTau C τ)).congr_fun fun n ↦ ?_
  dsimp only [thetaTerm]; congr 1
  simp only [cTau, UpperHalfPlane.coe_mk, Complex.ofReal_zero, add_zero, Complex.ofReal_div,
    Complex.ofReal_natCast]
  push_cast; field_simp [hC, h2pi]

private lemma differentiable_thetaBasisSection (C : ℕ+) (l : ℕ) (τ : UpperHalfPlane) :
    Differentiable ℂ (thetaBasisSection C l τ) := by
  have hfun : thetaBasisSection C l τ = fun z ↦
      thetaChar ((l : ℝ) / (C : ℝ)) 0 ((C : ℂ) * z / (2 * Real.pi)) (cTau C τ) := by
    ext z; exact thetaBasisSection_apply C l τ z
  rw [hfun]
  have hd := differentiable_thetaChar ((l : ℝ) / (C : ℝ)) 0 (cTau C τ)
  exact fun z ↦ (hd _).comp z ((differentiableAt_id.const_mul _).div_const _)

private def intSplitEquiv (C : ℕ+) : ℤ × Fin C ≃ ℤ where
  toFun p := (C : ℤ) * p.1 + (p.2 : ℤ)
  invFun m := (m / (C : ℤ), ⟨(m % (C : ℤ)).toNat, by
    have hCpos : (0 : ℤ) < (C : ℤ) := Int.natCast_pos.mpr C.pos
    have h0 : 0 ≤ m % (C : ℤ) := Int.emod_nonneg m hCpos.ne'
    have hlt : m % (C : ℤ) < (C : ℤ) := Int.emod_lt_of_pos m hCpos
    omega⟩)
  left_inv p := by
    have hCpos : (0 : ℤ) < (C : ℤ) := Int.natCast_pos.mpr C.pos
    have h0 : 0 ≤ (p.2 : ℤ) := Int.natCast_nonneg _
    have hlt : (p.2 : ℤ) < (C : ℤ) := Int.ofNat_lt.mpr p.2.isLt
    ext
    · dsimp only
      rw [Int.mul_comm, Int.mul_add_ediv_right _ _ hCpos.ne', Int.ediv_eq_zero_of_lt h0 hlt,
        add_zero]
    · simp [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 hlt]
  right_inv m := by
    have hCpos : (0 : ℤ) < (C : ℤ) := Int.natCast_pos.mpr C.pos
    dsimp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg m hCpos.ne')]
    exact Int.mul_ediv_add_emod m (C : ℤ)

private lemma fourier_two_pi_apply (m : ℤ) (x : ℝ) :
    fourier (T := 2 * Real.pi) m (x : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  congr 1; push_cast; field_simp [hpi]

private lemma norm_fourier_two_pi (m : ℤ) (x : ℝ) :
    ‖fourier (T := 2 * Real.pi) m (x : AddCircle (2 * Real.pi))‖ = 1 := by
  rw [fourier_two_pi_apply,
    show Complex.I * (m : ℂ) * (x : ℂ) = (((m : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma summable_exp_neg_sq {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Summable (fun m : ℤ ↦ Real.exp (-a * (m : ℝ) ^ 2 + |(m : ℝ)| * |y|)) := by
  refine (summable_pow_mul_jacobiTheta₂_term_bound (|y| / (2 * Real.pi))
    (div_pos ha Real.pi_pos) 0).congr fun m ↦ ?_
  simp only [pow_zero, one_mul, Int.cast_abs]; congr 1; field_simp [Real.pi_ne_zero]; ring

private lemma intCast_sq_re_im (q : ℤ) :
    ((q : ℂ) ^ 2).re = (q : ℝ) ^ 2 ∧ ((q : ℂ) ^ 2).im = 0 := by norm_cast

/-! ### 1. Unconditional Holomorphic Factor and `k₁`-Averaged Gaussian Comb -/

/-- Pre-quantum Hermitian fiber metric `h_*^C(z) = exp(-(C / (2π τ₂)) Im(z)²)`
(`main.tex:733, 741`). -/
def gaussianWeight (C : ℕ+) (τ : UpperHalfPlane) (z : ℂ) : ℝ :=
  Real.exp (-((C : ℝ) / (2 * Real.pi * τ.im)) * z.im ^ 2)

theorem gaussianWeight_def (C : ℕ+) (τ : UpperHalfPlane) (z : ℂ) :
    gaussianWeight C τ z = Real.exp (-((C : ℝ) / (2 * Real.pi * τ.im)) * z.im ^ 2) := by
  rw [gaussianWeight]

@[simp]
theorem gaussianWeight_apply (C : ℕ+) (τ : UpperHalfPlane) (z : ℂ) :
    gaussianWeight C τ z = Real.exp (-((C : ℝ) / (2 * Real.pi * τ.im)) * z.im ^ 2) := by
  rw [gaussianWeight]

theorem gaussianWeight_pos (C : ℕ+) (τ : UpperHalfPlane) (z : ℂ) :
    0 < gaussianWeight C τ z := Real.exp_pos _

/-- Flat target Kähler symplectic density `ω_{12} = C / (4π)` (`main.tex:722`). -/
def flatKahlerDensity (C : ℕ+) : ℝ := (C : ℝ) / (4 * Real.pi)

theorem flatKahlerDensity_def (C : ℕ+) :
    flatKahlerDensity C = (C : ℝ) / (4 * Real.pi) := by rw [flatKahlerDensity]

@[simp]
theorem flatKahlerDensity_apply (C : ℕ+) :
    flatKahlerDensity C = (C : ℝ) / (4 * Real.pi) := by rw [flatKahlerDensity]

/-- Pullback Fubini–Study symplectic density `(i/2) ∂∂̄ log(∑_j |Z_j|²) =`
`(τ₂ / 4) Δ log(∑_j |Z_j|²)` in `(k₁, k₂)` coordinates (`main.tex:386, 736`). -/
def fubiniStudyPullbackDensity {n : ℕ} (Z : Fin n → ℂ → ℂ) (τ : UpperHalfPlane) (z : ℂ) : ℝ :=
  (τ.im / 4) * Laplacian.laplacian (fun w ↦ Real.log (∑ j : Fin n, Complex.normSq (Z j w))) z

theorem fubiniStudyPullbackDensity_def {n : ℕ} (Z : Fin n → ℂ → ℂ) (τ : UpperHalfPlane)
    (z : ℂ) : fubiniStudyPullbackDensity Z τ z = (τ.im / 4) *
      Laplacian.laplacian (fun w ↦ Real.log (∑ j : Fin n, Complex.normSq (Z j w))) z := by
  rw [fubiniStudyPullbackDensity]

@[simp]
theorem fubiniStudyPullbackDensity_apply {n : ℕ} (Z : Fin n → ℂ → ℂ) (τ : UpperHalfPlane)
    (z : ℂ) : fubiniStudyPullbackDensity Z τ z = (τ.im / 4) *
      Laplacian.laplacian (fun w ↦ Real.log (∑ j : Fin n, Complex.normSq (Z j w))) z := by
  rw [fubiniStudyPullbackDensity]

private lemma contDiff_gaussianWeight (C : ℕ+) (τ : UpperHalfPlane) :
    ContDiff ℝ ⊤ (gaussianWeight C τ) :=
  ((Complex.imCLM.contDiff.pow 2).const_smul (-((C : ℝ) / (2 * Real.pi * τ.im)))).exp

private lemma contDiff_normSq_of_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ContDiff ℝ ⊤ (fun w ↦ Complex.normSq (f w)) := by
  have hC : ContDiff ℝ ⊤ f := (((Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
    hf.differentiableOn).contDiff (n := ⊤)).restrict_scalars ℝ
  rw [show (fun w ↦ Complex.normSq (f w)) = fun w ↦ (f w).re ^ 2 + (f w).im ^ 2 by
    ext w; simp [Complex.normSq_apply, sq]]
  exact ((Complex.reCLM.contDiff.comp hC).pow 2).add ((Complex.imCLM.contDiff.comp hC).pow 2)

private lemma laplacian_fun_add {f g : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiffAt ℝ 2 g z) :
    Laplacian.laplacian (fun w ↦ f w + g w) z =
      Laplacian.laplacian f z + Laplacian.laplacian g z := hf.laplacian_add hg

private lemma laplacian_log_gaussianWeight (C : ℕ+) (τ : UpperHalfPlane) (z : ℂ) :
    Laplacian.laplacian (fun w ↦ Real.log (gaussianWeight C τ w)) z =
      -((C : ℝ) / (Real.pi * τ.im)) := by
  have heq : (fun w ↦ Real.log (gaussianWeight C τ w)) =
      fun w ↦ -((C : ℝ) / (2 * Real.pi * τ.im)) * w.im ^ 2 := by
    ext w; simp [gaussianWeight_apply]
  rw [heq]
  let c : ℝ := -((C : ℝ) / (2 * Real.pi * τ.im))
  have hf_smooth : ContDiff ℝ ⊤ (fun w : ℂ ↦ c * w.im ^ 2) :=
    (Complex.imCLM.contDiff.pow 2).const_smul c
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun w : ℂ ↦ c * w.im ^ 2)) z :=
    (hf_smooth.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdiff]
  have hfderiv : ∀ w : ℂ, fderiv ℝ (fun u : ℂ ↦ c * u.im ^ 2) w = (2 * c * w.im) • Complex.imCLM :=
    fun w ↦ by
      have hsq : HasFDerivAt (fun u : ℂ ↦ u.im ^ 2) ((2 * w.im) • Complex.imCLM) w := by
        simpa [smul_smul, mul_comm] using (Complex.imCLM.hasFDerivAt (x := w)).pow 2
      simpa [smul_smul, mul_assoc, mul_comm, mul_left_comm] using (hsq.const_mul c).fderiv
  have h1 : (fun w ↦ fderiv ℝ (fun u : ℂ ↦ c * u.im ^ 2) w 1) = fun _ ↦ 0 := by
    ext w; rw [hfderiv w]; simp
  have hI : (fun w ↦ fderiv ℝ (fun u : ℂ ↦ c * u.im ^ 2) w Complex.I) =
      fun w ↦ 2 * c * w.im := by ext w; rw [hfderiv w]; simp
  have hdI : HasFDerivAt (fun w ↦ 2 * c * w.im) ((2 * c) • Complex.imCLM) z := by
    simpa [smul_eq_mul] using (Complex.imCLM.hasFDerivAt (x := z)).const_mul (2 * c)
  rw [h1, hI, fderiv_const_apply, zero_apply, zero_add, hdI.fderiv]
  simp only [smul_apply, Complex.imCLM_apply, Complex.I_im, smul_eq_mul, mul_one, c]
  field_simp [Real.pi_ne_zero, τ.im_pos.ne']

/-- Exact Bergman–Kähler potential identity `-(τ₂ / 4) Δ log F = ω₁₂ - (f^* ω_FS)₁₂`
(`main.tex:736–741`) for `F = |C(z)|² h_*^C(z) ∑_j |Z_j(z)|²`. -/
theorem ddbar_log_bergman_eq_flat_sub_pullback {n : ℕ} (C : ℕ+) (τ : UpperHalfPlane)
    {Z : Fin n → ℂ → ℂ} (hZ : ∀ j, Differentiable ℂ (Z j)) (hZ_ne : ∀ z, ∃ j, Z j z ≠ 0)
    {factor : ℂ → ℂ} (hfac_diff : Differentiable ℂ factor) (hfac_ne : ∀ z, factor z ≠ 0)
    (z : ℂ) :
    -(τ.im / 4) * Laplacian.laplacian (fun w ↦ Real.log (Complex.normSq (factor w) *
        gaussianWeight C τ w * ∑ j : Fin n, Complex.normSq (Z j w))) z =
      flatKahlerDensity C - fubiniStudyPullbackDensity Z τ z := by
  let S : ℂ → ℝ := fun w ↦ ∑ j : Fin n, Complex.normSq (Z j w)
  have hS_pos : ∀ w, 0 < S w := fun w ↦ let ⟨j, hj⟩ := hZ_ne w
    Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg _)
      ⟨j, Finset.mem_univ j, Complex.normSq_pos.mpr hj⟩
  have hfac_an : AnalyticOnNhd ℂ factor Set.univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hfac_diff.differentiableOn
  have hfac_log : Laplacian.laplacian (fun w ↦ Real.log (Complex.normSq (factor w))) z = 0 := by
    have heq : (fun w ↦ Real.log (Complex.normSq (factor w))) =
        (2 : ℝ) • (fun w ↦ Real.log ‖factor w‖) := by
      ext w
      rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_eq_norm_sq, Real.log_pow, Nat.cast_ofNat]
    have hharm := (hfac_an z (Set.mem_univ z)).harmonicAt_log_norm (hfac_ne z)
    simp [heq, InnerProductSpace.laplacian_smul (2 : ℝ) hharm.1, hharm.2.eq_of_nhds]
  have hlog_split : (fun w ↦ Real.log (Complex.normSq (factor w) * gaussianWeight C τ w * S w)) =
      fun w ↦ Real.log (Complex.normSq (factor w)) +
        (Real.log (gaussianWeight C τ w) + Real.log (S w)) := by
    ext w; rw [Real.log_mul (mul_pos (Complex.normSq_pos.mpr (hfac_ne w))
      (gaussianWeight_pos C τ w)).ne' (hS_pos w).ne', Real.log_mul
      (Complex.normSq_pos.mpr (hfac_ne w)).ne' (gaussianWeight_pos C τ w).ne', add_assoc]
  have hc1 : ContDiffAt ℝ 2 (fun w ↦ Real.log (Complex.normSq (factor w))) z :=
    ((contDiff_normSq_of_diff hfac_diff).log fun w ↦
      (Complex.normSq_pos.mpr (hfac_ne w)).ne').contDiffAt.of_le (by norm_num)
  have hc2 : ContDiffAt ℝ 2 (fun w ↦ Real.log (gaussianWeight C τ w)) z :=
    ((contDiff_gaussianWeight C τ).log fun w ↦
      (gaussianWeight_pos C τ w).ne').contDiffAt.of_le (by norm_num)
  have hc3 : ContDiffAt ℝ 2 (fun w ↦ Real.log (S w)) z :=
    ((ContDiff.sum fun j _ ↦ contDiff_normSq_of_diff (hZ j)).log fun w ↦
      (hS_pos w).ne').contDiffAt.of_le (by norm_num)
  change -(τ.im / 4) * Laplacian.laplacian
    (fun w ↦ Real.log (Complex.normSq (factor w) * gaussianWeight C τ w * S w)) z = _
  rw [hlog_split, laplacian_fun_add hc1 (hc2.add hc3), laplacian_fun_add hc2 hc3, hfac_log,
    zero_add, laplacian_log_gaussianWeight C τ z, flatKahlerDensity_apply,
    fubiniStudyPullbackDensity_apply]
  field_simp [τ.im_pos.ne', Real.pi_ne_zero]; ring

private lemma exists_const_phase_of_normSq_shift {n : ℕ} {ψ : Fin n → ℂ → ℂ}
    (hψ_diff : ∀ j, Differentiable ℂ (ψ j)) (hψ_ne : ∀ w, ∃ j, ψ j w ≠ 0)
    (G : ℂ) (eBase : ℂ → ℂ) (he_diff : Differentiable ℂ eBase) (he_ne : ∀ w, eBase w ≠ 0)
    (hshift : ∀ w, ∃ c' : ℂ, ∀ j : Fin n, ψ j (w + G) = c' * eBase w * ψ j w)
    (hnorm : ∀ w, (∑ j : Fin n, Complex.normSq (ψ j (w + G))) =
      Complex.normSq (eBase w) * ∑ j : Fin n, Complex.normSq (ψ j w)) :
    ∃ α : ℝ, ∀ j w, ψ j (w + G) = Complex.exp (Complex.I * (α : ℂ)) * eBase w * ψ j w := by
  let μ : ℂ → ℂ := fun w ↦
    let j₀ := (hψ_ne w).choose; ψ j₀ (w + G) / (eBase w * ψ j₀ w)
  have hμ_eq : ∀ w j, ψ j (w + G) = μ w * eBase w * ψ j w := fun w j ↦ by
    obtain ⟨c', hc'⟩ := hshift w
    have hne : eBase w * ψ (hψ_ne w).choose w ≠ 0 := mul_ne_zero (he_ne w) (hψ_ne w).choose_spec
    have hval : μ w = c' := by
      dsimp only [μ]
      rw [hc' _, show c' * eBase w * ψ (hψ_ne w).choose w = c' * (eBase w * ψ (hψ_ne w).choose w)
        by ring, mul_div_cancel_right₀ _ hne]
    rw [hval, hc' j]
  have hμ_norm : ∀ w, ‖μ w‖ = 1 := fun w ↦ by
    have hsum : ∑ j : Fin n, Complex.normSq (ψ j (w + G)) = Complex.normSq (μ w) *
        (Complex.normSq (eBase w) * ∑ j : Fin n, Complex.normSq (ψ j w)) := by
      simp_rw [hμ_eq w, Complex.normSq_mul, Finset.mul_sum]; congr 1; ext j; ring
    rw [hnorm w] at hsum; obtain ⟨j, hj⟩ := hψ_ne w
    have hpos : Complex.normSq (eBase w) * ∑ i : Fin n, Complex.normSq (ψ i w) ≠ 0 :=
      (mul_pos (Complex.normSq_pos.mpr (he_ne w))
        (Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (ψ i w))
          ⟨j, Finset.mem_univ j, Complex.normSq_pos.mpr hj⟩)).ne'
    have hns1 : Complex.normSq (μ w) = 1 := mul_right_cancel₀ hpos (by simpa using hsum.symm)
    rw [← Complex.sq_norm, sq_eq_one_iff] at hns1
    exact hns1.resolve_right (by linarith [norm_nonneg (μ w)])
  have hμ_diff : Differentiable ℂ μ := fun z₀ ↦ by
    obtain ⟨j₀, hj₀⟩ := hψ_ne z₀
    have hev : ∀ᶠ w in nhds z₀, μ w = ψ j₀ (w + G) / (eBase w * ψ j₀ w) := by
      filter_upwards [(hψ_diff j₀).continuous.continuousAt.eventually_ne hj₀] with w hw
      exact (eq_div_iff (mul_ne_zero (he_ne w) hw)).mpr (by rw [hμ_eq w j₀]; ring)
    exact (((hψ_diff j₀).comp (differentiable_id.add_const _) z₀).div
      ((he_diff z₀).mul (hψ_diff j₀ z₀)) (mul_ne_zero (he_ne z₀) hj₀)).congr_of_eventuallyEq hev
  have hμ_bdd : Bornology.IsBounded (Set.range μ) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨w, rfl⟩; exact (hμ_norm w).le⟩
  refine ⟨Complex.arg (μ 0), fun j w ↦ ?_⟩
  rw [hμ_eq w j, hμ_diff.apply_eq_apply_of_bounded hμ_bdd w 0]
  have hnorm0 := Complex.norm_mul_exp_arg_mul_I (μ 0)
  rw [hμ_norm 0, Complex.ofReal_one, one_mul,
    mul_comm (Complex.arg (μ 0) : ℂ) Complex.I] at hnorm0
  rw [hnorm0]

/-- Unconditional existence of the holomorphic normalizing factor `C(z)` and flat unitary twists
`(α, β)` for any projectively doubly periodic flat Kähler band `Z` (`main.tex:736–743`). -/
theorem exists_holo_factor_of_flatKahler {n : ℕ} (C : ℕ+) (τ : UpperHalfPlane)
    {Z : Fin n → ℂ → ℂ} (hZ_diff : ∀ j, Differentiable ℂ (Z j))
    (hZ_ne : ∀ z : ℂ, ∃ j : Fin n, Z j z ≠ 0)
    (hper₁ : ∀ z : ℂ, ∃ c₁ : ℂ, c₁ ≠ 0 ∧ ∀ j : Fin n, Z j (z + 2 * Real.pi) = c₁ * Z j z)
    (hper₂ : ∀ z : ℂ,
      ∃ c₂ : ℂ, c₂ ≠ 0 ∧ ∀ j : Fin n, Z j (z + 2 * Real.pi * (τ : ℂ)) = c₂ * Z j z)
    (hflat : ∀ z : ℂ, fubiniStudyPullbackDensity Z τ z = flatKahlerDensity C) :
    ∃ (factor : ℂ → ℂ) (α β : ℝ),
      Differentiable ℂ factor ∧ (∀ z, factor z ≠ 0) ∧
        (∀ j : Fin n, IsTwistedThetaBundleSection C τ α β (fun z ↦ factor z * Z j z)) ∧
        (∀ z : ℂ, Complex.normSq (factor z) * gaussianWeight C τ z *
          (∑ j : Fin n, Complex.normSq (Z j z)) = 1) := by
  let S : ℂ → ℝ := fun w ↦ ∑ j : Fin n, Complex.normSq (Z j w)
  have hS_pos : ∀ w, 0 < S w := fun w ↦ let ⟨j, hj⟩ := hZ_ne w
    Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg _)
      ⟨j, Finset.mem_univ j, Complex.normSq_pos.mpr hj⟩
  let u : ℂ → ℝ := fun w ↦ Real.log (gaussianWeight C τ w * S w)
  have hu_split : u = fun w ↦ Real.log (gaussianWeight C τ w) + Real.log (S w) := by
    ext w; exact Real.log_mul (gaussianWeight_pos C τ w).ne' (hS_pos w).ne'
  have hc_gw : ContDiff ℝ 2 (fun w ↦ Real.log (gaussianWeight C τ w)) :=
    ((contDiff_gaussianWeight C τ).log fun w ↦ (gaussianWeight_pos C τ w).ne').of_le (by norm_num)
  have hc_S : ContDiff ℝ 2 (fun w ↦ Real.log (S w)) :=
    ((ContDiff.sum fun j _ ↦ contDiff_normSq_of_diff (hZ_diff j)).log fun w ↦
      (hS_pos w).ne').of_le (by norm_num)
  have hu_harm : InnerProductSpace.HarmonicOnNhd u Set.univ := fun z _ ↦ by
    refine ⟨by rw [hu_split]; exact (hc_gw.add hc_S).contDiffAt,
      Filter.Eventually.of_forall fun w ↦ ?_⟩
    rw [hu_split, laplacian_fun_add hc_gw.contDiffAt hc_S.contDiffAt,
      laplacian_log_gaussianWeight C τ w]
    have hw := hflat w; rw [fubiniStudyPullbackDensity_apply, flatKahlerDensity_apply] at hw
    have him : τ.im ≠ 0 := τ.im_pos.ne'
    have hlapS : Laplacian.laplacian (fun x ↦ Real.log (S x)) w = (C : ℝ) / (Real.pi * τ.im) := by
      apply mul_left_cancel₀ (div_ne_zero him (by norm_num : (4 : ℝ) ≠ 0))
      calc (τ.im / 4) * Laplacian.laplacian (fun x ↦ Real.log (S x)) w
          = (C : ℝ) / (4 * Real.pi) := hw
        _ = (τ.im / 4) * ((C : ℝ) / (Real.pi * τ.im)) := by field_simp [him, Real.pi_ne_zero]
    simp only [Pi.zero_apply]; linarith
  obtain ⟨G, hG_an, hG_re⟩ := hu_harm.exists_analyticOnNhd_univ_re_eq
  have hG_diff : Differentiable ℂ G := differentiableOn_univ.mp hG_an.differentiableOn
  let factor : ℂ → ℂ := fun w ↦ Complex.exp (-G w / 2)
  have hfac_diff : Differentiable ℂ factor := (hG_diff.neg.div_const 2).cexp
  have hfac_ne : ∀ w, factor w ≠ 0 := fun w ↦ Complex.exp_ne_zero _
  have hnorm_eq : ∀ w, Complex.normSq (factor w) * gaussianWeight C τ w * S w = 1 := fun w ↦ by
    have hns : Complex.normSq (factor w) = Real.exp (-u w) := by
      dsimp only [factor]; rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, ← Real.exp_nat_mul]
      congr 1; have hGw : (G w).re = u w := congr_fun hG_re w; simp [hGw]; ring
    rw [hns, mul_assoc, ← Real.exp_log (mul_pos (gaussianWeight_pos C τ w) (hS_pos w)),
      ← Real.exp_add]
    simp [u]
  let ψ : Fin n → ℂ → ℂ := fun j w ↦ factor w * Z j w
  have hψ_diff : ∀ j, Differentiable ℂ (ψ j) := fun j ↦ hfac_diff.mul (hZ_diff j)
  have hψ_ne : ∀ w, ∃ j, ψ j w ≠ 0 := fun w ↦ let ⟨j, hj⟩ := hZ_ne w
    ⟨j, mul_ne_zero (hfac_ne w) hj⟩
  have hψ_norm : ∀ w, (∑ j : Fin n, Complex.normSq (ψ j w)) = (gaussianWeight C τ w)⁻¹ := fun w ↦ by
    have hgw := (gaussianWeight_pos C τ w).ne'
    have heq : (∑ j : Fin n, Complex.normSq (ψ j w)) = Complex.normSq (factor w) * S w := by
      simp only [ψ, Complex.normSq_mul, S, Finset.mul_sum]
    rw [heq]; exact mul_left_cancel₀ hgw (by
      calc gaussianWeight C τ w * (Complex.normSq (factor w) * S w) =
          Complex.normSq (factor w) * gaussianWeight C τ w * S w := by ring
        _ = 1 := hnorm_eq w
        _ = gaussianWeight C τ w * (gaussianWeight C τ w)⁻¹ := (mul_inv_cancel₀ hgw).symm)
  obtain ⟨α, hα⟩ := exists_const_phase_of_normSq_shift hψ_diff hψ_ne (2 * Real.pi) (fun _ ↦ 1)
    (differentiable_const _) (fun _ ↦ one_ne_zero)
    (fun w ↦ let ⟨c₁, _, hc₁⟩ := hper₁ w
      ⟨c₁ * factor (w + 2 * Real.pi) / factor w, fun j ↦ by
        dsimp only [ψ]; rw [hc₁ j]; field_simp [hfac_ne w]⟩)
    (fun w ↦ by rw [hψ_norm, hψ_norm, Complex.normSq_one, one_mul]; simp [gaussianWeight_apply])
  let eC : ℂ → ℂ := fun w ↦
    Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (C : ℂ) - Complex.I * (C : ℂ) * w)
  obtain ⟨β, hβ⟩ := exists_const_phase_of_normSq_shift hψ_diff hψ_ne (2 * Real.pi * (τ : ℂ)) eC
    ((differentiable_id.const_mul _).const_sub _).cexp (fun _ ↦ Complex.exp_ne_zero _)
    (fun w ↦ let ⟨c₂, _, hc₂⟩ := hper₂ w
      have heC : eC w ≠ 0 := Complex.exp_ne_zero _
      ⟨c₂ * factor (w + 2 * Real.pi * (τ : ℂ)) / (factor w * eC w), fun j ↦ by
        dsimp only [ψ]; rw [hc₂ j]; field_simp [hfac_ne w, heC]⟩)
    (fun w ↦ by
      have heC_norm : Complex.normSq (eC w) =
          gaussianWeight C τ w / gaussianWeight C τ (w + 2 * Real.pi * (τ : ℂ)) := by
        dsimp only [eC, gaussianWeight]
        rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_sub]
        congr 1
        have hre : (-Real.pi * Complex.I * (τ : ℂ) * (C : ℂ) - Complex.I * (C : ℂ) * w).re =
            Real.pi * τ.im * (C : ℝ) + (C : ℝ) * w.im := by simp [Complex.mul_re]
        have him_shift : (w + 2 * Real.pi * (τ : ℂ)).im = w.im + 2 * Real.pi * τ.im := by
          simp [Complex.mul_im]
        rw [hre, him_shift]; field_simp [Real.pi_ne_zero, τ.im_pos.ne']; ring
      rw [hψ_norm, hψ_norm, heC_norm]
      field_simp [(gaussianWeight_pos C τ _).ne', (gaussianWeight_pos C τ w).ne'])
  exact ⟨factor, α, β, hfac_diff, hfac_ne,
    fun j ↦ (isTwistedThetaBundleSection_iff _ _ _ _ _).mpr
      ⟨hψ_diff j, fun w ↦ by simpa using hα j w, hβ j⟩, hnorm_eq⟩

/-- `C`-fold periodic Gaussian comb arising from the `k₁`-average of `F(k₁, k₂)`
(`main.tex:791`). -/
def gaussianComb (C : ℕ+) (τ : UpperHalfPlane) (w : Fin C → ℝ) (k₂ : ℝ) : ℝ :=
  ∑ l : Fin C, w l * ∑' m : ℤ, Real.exp (-((C : ℝ) * τ.im / (2 * Real.pi)) *
    (k₂ + 2 * Real.pi / (C : ℝ) * ((l : ℝ) + (m : ℝ) * (C : ℝ))) ^ 2)

theorem gaussianComb_def (C : ℕ+) (τ : UpperHalfPlane) (w : Fin C → ℝ) (k₂ : ℝ) :
    gaussianComb C τ w k₂ =
      ∑ l : Fin C, w l * ∑' m : ℤ, Real.exp (-((C : ℝ) * τ.im / (2 * Real.pi)) *
        (k₂ + 2 * Real.pi / (C : ℝ) * ((l : ℝ) + (m : ℝ) * (C : ℝ))) ^ 2) := by
  rw [gaussianComb]

@[simp]
theorem gaussianComb_apply (C : ℕ+) (τ : UpperHalfPlane) (w : Fin C → ℝ) (k₂ : ℝ) :
    gaussianComb C τ w k₂ =
      ∑ l : Fin C, w l * ∑' m : ℤ, Real.exp (-((C : ℝ) * τ.im / (2 * Real.pi)) *
        (k₂ + 2 * Real.pi / (C : ℝ) * ((l : ℝ) + (m : ℝ) * (C : ℝ))) ^ 2) := by
  rw [gaussianComb]

private lemma norm_thetaTerm (C : ℕ+) (l : Fin C) (τ : UpperHalfPlane) (k₁ k₂ : ℝ) (m : ℤ) :
    ‖thetaTerm C l τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ)) m‖ =
      Real.exp (-Real.pi * τ.im / (C : ℝ) * (((C : ℤ) * m + (l : ℤ) : ℤ) : ℝ) ^ 2 -
        (((C : ℤ) * m + (l : ℤ) : ℤ) : ℝ) * τ.im * k₂) := by
  dsimp only [thetaTerm]; rw [Complex.norm_exp]; congr 1
  let q : ℤ := (C : ℤ) * m + (l : ℤ)
  have hq2 := intCast_sq_re_im q
  have him : ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ)).im = τ.im * k₂ := by simp
  rw [show Complex.I * Real.pi * (τ : ℂ) * (q : ℂ) ^ 2 / (C : ℂ) =
    Complex.I * Real.pi * (τ : ℂ) * (q : ℂ) ^ 2 * (((C : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; ring]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hq2.1, hq2.2, him, zero_mul, one_mul,
    mul_zero, sub_self, sub_zero]
  dsimp only [q]; push_cast; ring

private lemma summable_norm_thetaTerm_k (C : ℕ+) (l : Fin C) (τ : UpperHalfPlane) (k₂ : ℝ) :
    Summable (fun m : ℤ ↦
      Real.exp (-Real.pi * τ.im / (C : ℝ) * (((C : ℤ) * m + (l : ℤ) : ℤ) : ℝ) ^ 2 -
        (((C : ℤ) * m + (l : ℤ) : ℤ) : ℝ) * τ.im * k₂)) := by
  have hinj : Function.Injective (fun m : ℤ ↦ (C : ℤ) * m + (l : ℤ)) :=
    fun a b hab ↦ mul_left_cancel₀ (Int.natCast_ne_zero.mpr C.ne_zero) (add_right_cancel hab)
  have hcomp := (summable_exp_neg_sq (div_pos (mul_pos Real.pi_pos τ.im_pos)
    (Nat.cast_pos.mpr C.pos)) (τ.im * k₂)).comp_injective hinj
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun m ↦ ?_) hcomp
  apply Real.exp_le_exp.mpr; dsimp only [Function.comp_def]
  have heq : -(Real.pi * τ.im / (C : ℝ)) * (((C : ℤ) * m + (l : ℤ) : ℤ) : ℝ) ^ 2 =
      -Real.pi * τ.im / (C : ℝ) * (((C : ℤ) * m + (l : ℤ) : ℤ) : ℝ) ^ 2 := by ring
  have hle : -((((C : ℤ) * m + (l : ℤ) : ℤ) : ℝ) * τ.im * k₂) ≤
      |(((C : ℤ) * m + (l : ℤ) : ℤ) : ℝ)| * |τ.im * k₂| := by
    rw [mul_assoc, ← abs_mul]; exact neg_le_abs _
  linarith

private noncomputable def thetaK2 (C : ℕ+) (l : Fin C) (τ : UpperHalfPlane) (k₂ : ℝ) (m : ℤ) :
    ℂ :=
  Complex.exp (Complex.I * Real.pi * (τ : ℂ) * (((C : ℤ) * m + (l : ℤ) : ℤ) : ℂ) ^ 2 / (C : ℂ) +
    Complex.I * (((C : ℤ) * m + (l : ℤ) : ℤ) : ℂ) * (τ : ℂ) * (k₂ : ℂ))

private lemma gw_mul_norm_sq_thetaK2 (C : ℕ+) (l : Fin C) (τ : UpperHalfPlane) (k₂ : ℝ) (m : ℤ) :
    gaussianWeight C τ ((τ : ℂ) * (k₂ : ℂ)) * ‖thetaK2 C l τ k₂ m‖ ^ 2 =
      Real.exp (-((C : ℝ) * τ.im / (2 * Real.pi)) *
        (k₂ + 2 * Real.pi / (C : ℝ) * ((l : ℝ) + (m : ℝ) * (C : ℝ))) ^ 2) := by
  let q : ℤ := (C : ℤ) * m + (l : ℤ)
  have hnorm : ‖thetaK2 C l τ k₂ m‖ ^ 2 =
      Real.exp (-2 * Real.pi * τ.im * (q : ℝ) ^ 2 / (C : ℝ) - 2 * (q : ℝ) * τ.im * k₂) := by
    dsimp only [thetaK2]; rw [Complex.norm_exp, ← Real.exp_nat_mul]; congr 1
    have hq2 := intCast_sq_re_im q
    rw [show Complex.I * Real.pi * (τ : ℂ) * (q : ℂ) ^ 2 / (C : ℂ) +
        Complex.I * (q : ℂ) * (τ : ℂ) * (k₂ : ℂ) =
      Complex.I * Real.pi * (τ : ℂ) * (q : ℂ) ^ 2 * (((C : ℝ)⁻¹ : ℝ) : ℂ) +
        Complex.I * (q : ℂ) * (τ : ℂ) * (k₂ : ℂ) by push_cast; ring]
    simp [Complex.add_re, Complex.mul_re, hq2.1, hq2.2]; ring
  rw [hnorm, gaussianWeight_apply, ← Real.exp_add]; congr 1
  have hC_R : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr C.ne_zero
  have hqR : (q : ℝ) = (l : ℝ) + (m : ℝ) * (C : ℝ) := by dsimp only [q]; push_cast; ring
  rw [hqR]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    UpperHalfPlane.coe_im]
  field_simp [hC_R, Real.pi_ne_zero]; ring

/-- Exact `k₁`-average orthogonality and diagonal Gaussian-comb identity (`main.tex:782–788`). -/
theorem intervalIntegral_thetaBasisSection_mul_conj (C : ℕ+) (τ : UpperHalfPlane)
    (l l' : Fin C) (k₂ : ℝ) :
    (1 / (2 * Real.pi : ℂ)) *
        ∫ k₁ in (0 : ℝ)..(2 * Real.pi),
          ((gaussianWeight C τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ)) : ℝ) : ℂ) *
            (thetaBasisSection C l τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ)) *
              star (thetaBasisSection C l' τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ)))) =
      if l = l' then
        ((∑' m : ℤ, Real.exp (-((C : ℝ) * τ.im / (2 * Real.pi)) *
          (k₂ + 2 * Real.pi / (C : ℝ) * ((l : ℝ) + (m : ℝ) * (C : ℝ))) ^ 2) : ℝ) : ℂ)
      else 0 := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  let gw : ℝ := gaussianWeight C τ ((τ : ℂ) * (k₂ : ℂ))
  have hgw_eq : ∀ k₁ : ℝ, gaussianWeight C τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ)) = gw :=
    fun k₁ ↦ by simp [gw, gaussianWeight_apply]
  let B₁ : ℤ → ℝ := fun m ↦
    Real.exp (-Real.pi * τ.im / (C : ℝ) * (((C : ℤ) * m + (l : ℤ) : ℤ) : ℝ) ^ 2 -
      (((C : ℤ) * m + (l : ℤ) : ℤ) : ℝ) * τ.im * k₂)
  let B₂ : ℤ → ℝ := fun m ↦
    Real.exp (-Real.pi * τ.im / (C : ℝ) * (((C : ℤ) * m + (l' : ℤ) : ℤ) : ℝ) ^ 2 -
      (((C : ℤ) * m + (l' : ℤ) : ℤ) : ℝ) * τ.im * k₂)
  have hB₁_sum : Summable B₁ := summable_norm_thetaTerm_k C l τ k₂
  have hB₂_sum : Summable B₂ := summable_norm_thetaTerm_k C l' τ k₂
  let term : ℤ × ℤ → ℝ → ℂ := fun p k₁ ↦
    (gw : ℂ) * (thetaTerm C l τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ)) p.1 *
      star (thetaTerm C l' τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ)) p.2))
  have hsum_k₁ : ∀ k₁ : ℝ,
      ((gaussianWeight C τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ)) : ℝ) : ℂ) *
          (thetaBasisSection C l τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ)) *
            star (thetaBasisSection C l' τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ)))) =
        ∑' p : ℤ × ℤ, term p k₁ := fun k₁ ↦ by
    have hs1 := thetaBasisSection_hasSum_term C l τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ))
    have hs2 := (thetaBasisSection_hasSum_term C l' τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ))).star
    have hn1 : Summable (fun m ↦ ‖thetaTerm C l τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ)) m‖) := by
      simp_rw [norm_thetaTerm]; exact hB₁_sum
    have hn2 :
        Summable (fun m ↦ ‖star (thetaTerm C l' τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ)) m)‖) := by
      simp_rw [norm_star, norm_thetaTerm]; exact hB₂_sum
    rw [hgw_eq k₁, ← hs1.tsum_eq, ← hs2.tsum_eq, tsum_mul_tsum_of_summable_norm hn1 hn2,
      ← tsum_mul_left]
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have hterm_int : ∀ p : ℤ × ℤ, MeasureTheory.Integrable (term p) μ :=
    fun p ↦ (by dsimp only [term, thetaTerm]; fun_prop : Continuous (term p)).integrableOn_Ioc
  have hnorm_sum : Summable (fun p : ℤ × ℤ ↦ ∫ k₁ : ℝ, ‖term p k₁‖ ∂μ) := by
    have hconst_int : ∀ p : ℤ × ℤ,
        ∫ k₁ : ℝ, ‖term p k₁‖ ∂μ = (2 * Real.pi * |gw|) * (B₁ p.1 * B₂ p.2) := fun p ↦ by
      have heq : (fun k₁ ↦ ‖term p k₁‖) = fun _ ↦ |gw| * (B₁ p.1 * B₂ p.2) := by
        ext k₁; dsimp only [term, B₁, B₂]
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, norm_thetaTerm,
          norm_thetaTerm]
      rw [heq, MeasureTheory.integral_const, MeasureTheory.Measure.real_def,
        MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc,
        sub_zero, ENNReal.toReal_ofReal h2pi_pos.le, smul_eq_mul]; ring
    simp_rw [hconst_int]
    have hprod : Summable (fun p : ℤ × ℤ ↦ B₁ p.1 * B₂ p.2) :=
      (summable_prod_of_nonneg (f := fun p : ℤ × ℤ ↦ B₁ p.1 * B₂ p.2)
        (fun p ↦ mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))).mpr
        ⟨fun x ↦ hB₂_sum.mul_left (B₁ x),
          by simp_rw [tsum_mul_left]; exact hB₁_sum.mul_right (∑' y, B₂ y)⟩
    exact hprod.mul_left (2 * Real.pi * |gw|)
  rw [intervalIntegral.integral_of_le h2pi_pos.le]
  simp_rw [hsum_k₁]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hnorm_sum]
  have hsingle : ∀ p : ℤ × ℤ,
      (1 / (2 * Real.pi : ℂ)) * ∫ k₁ : ℝ, term p k₁ ∂μ =
        if (C : ℤ) * p.1 + (l : ℤ) = (C : ℤ) * p.2 + (l' : ℤ) then
          ((Real.exp (-((C : ℝ) * τ.im / (2 * Real.pi)) *
            (k₂ + 2 * Real.pi / (C : ℝ) * ((l : ℝ) + (p.1 : ℝ) * (C : ℝ))) ^ 2) : ℝ) : ℂ)
        else 0 := fun p ↦ by
    rw [← intervalIntegral.integral_of_le h2pi_pos.le]
    let q₁ : ℤ := (C : ℤ) * p.1 + (l : ℤ)
    let q₂ : ℤ := (C : ℤ) * p.2 + (l' : ℤ)
    let c₁ : ℂ := thetaK2 C l τ k₂ p.1
    let c₂ : ℂ := thetaK2 C l' τ k₂ p.2
    have hsplit : ∀ k₁ : ℝ, term p k₁ =
        ((gw : ℂ) * (c₁ * star c₂)) * Complex.exp (Complex.I * ((q₁ - q₂ : ℤ) : ℂ) * (k₁ : ℂ)) := by
      intro k₁; dsimp only [term, thetaTerm]
      have hT1 : Complex.exp (Complex.I * Real.pi * (τ : ℂ) * (q₁ : ℂ) ^ 2 / (C : ℂ) +
          Complex.I * (q₁ : ℂ) * ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ))) =
          c₁ * Complex.exp (Complex.I * (q₁ : ℂ) * (k₁ : ℂ)) := by
        dsimp only [c₁, thetaK2]; rw [← Complex.exp_add]; congr 1; ring
      have hT2 : star (Complex.exp (Complex.I * Real.pi * (τ : ℂ) * (q₂ : ℂ) ^ 2 / (C : ℂ) +
          Complex.I * (q₂ : ℂ) * ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ)))) =
          star c₂ * Complex.exp (-Complex.I * (q₂ : ℂ) * (k₁ : ℂ)) := by
        dsimp only [c₂, thetaK2]
        simp_rw [Complex.star_def, ← Complex.exp_conj]; rw [← Complex.exp_add]
        congr 1
        simp only [map_add, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
          map_pow, map_intCast, map_natCast, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        dsimp only [q₂]; push_cast; ring
      rw [hT1, hT2, show (gw : ℂ) * (c₁ * Complex.exp (Complex.I * (q₁ : ℂ) * (k₁ : ℂ)) *
          (star c₂ * Complex.exp (-Complex.I * (q₂ : ℂ) * (k₁ : ℂ)))) =
        ((gw : ℂ) * (c₁ * star c₂)) * (Complex.exp (Complex.I * (q₁ : ℂ) * (k₁ : ℂ)) *
          Complex.exp (-Complex.I * (q₂ : ℂ) * (k₁ : ℂ))) by ring, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hsplit, intervalIntegral.integral_const_mul]
    split_ifs with hq
    · have hq0 : q₁ - q₂ = 0 := sub_eq_zero.mpr hq
      simp only [hq0, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      have hcancel : (1 / (2 * Real.pi : ℂ)) * ((gw : ℂ) * (c₁ * star c₂) *
          (((2 * Real.pi : ℝ) : ℂ) * 1)) = (gw : ℂ) * (c₁ * star c₂) := by
        push_cast; field_simp [Real.pi_ne_zero]
      have hc21 : c₂ = c₁ := by dsimp only [c₁, c₂, thetaK2]; rw [hq.symm]
      rw [hcancel, hc21, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (gw_mul_norm_sq_thetaK2 C l τ k₂ p.1)
    · have hne : Complex.I * ((q₁ - q₂ : ℤ) : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hq))
      rw [integral_exp_mul_complex hne]
      have hexp2pi :
          Complex.exp (Complex.I * ((q₁ - q₂ : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        rw [show Complex.I * ((q₁ - q₂ : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          ((q₁ - q₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      rw [hexp2pi, show Complex.exp (Complex.I * ((q₁ - q₂ : ℤ) : ℂ) * (0 : ℝ)) = 1 by simp,
        sub_self, zero_div, mul_zero, mul_zero]
  have hcond_eq : ∀ p : ℤ × ℤ,
      ((C : ℤ) * p.1 + (l : ℤ) = (C : ℤ) * p.2 + (l' : ℤ)) ↔ (l = l' ∧ p.1 = p.2) := fun p ↦
    ⟨fun h ↦ let hinj := (intSplitEquiv C).injective (by simpa [intSplitEquiv] using h)
      ⟨(Prod.mk.inj hinj).2, (Prod.mk.inj hinj).1⟩, fun ⟨hll, hp⟩ ↦ by rw [hll, hp]⟩
  rw [← tsum_mul_left]; simp_rw [hsingle, hcond_eq]
  by_cases hll' : l = l'
  · subst hll'; simp only [ite_true, true_and]
    have hsum_diag : Summable (fun p : ℤ × ℤ ↦ if p.1 = p.2 then
        ((Real.exp (-((C : ℝ) * τ.im / (2 * Real.pi)) *
          (k₂ + 2 * Real.pi / (C : ℝ) * ((l : ℝ) + (p.1 : ℝ) * (C : ℝ))) ^ 2) : ℝ) : ℂ)
        else 0) := by
      have hinj : Function.Injective (fun m : ℤ ↦ (m, m)) := fun _ _ h ↦ (Prod.mk.inj h).1
      rw [← hinj.summable_iff (by
        rintro ⟨a, b⟩ hne; simp [show a ≠ b from fun h ↦ hne ⟨a, h ▸ rfl⟩])]
      refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        ((summable_norm_thetaTerm_k C l τ (2 * k₂)).mul_left gw)).of_norm
      simp only [Function.comp_def, ite_true, Complex.norm_real, ← gw_mul_norm_sq_thetaK2,
        Real.norm_of_nonneg (mul_nonneg (gaussianWeight_pos _ _ _).le (sq_nonneg _))]
      change gaussianWeight C τ ((τ : ℂ) * (k₂ : ℂ)) * ‖thetaK2 C l τ k₂ m‖ ^ 2 ≤
        gaussianWeight C τ ((τ : ℂ) * (k₂ : ℂ)) *
          Real.exp (-Real.pi * τ.im / (C : ℝ) * (((C : ℤ) * m + (l : ℤ) : ℤ) : ℝ) ^ 2 -
            (((C : ℤ) * m + (l : ℤ) : ℤ) : ℝ) * τ.im * (2 * k₂))
      dsimp only [thetaK2]; rw [Complex.norm_exp, ← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (gaussianWeight_pos _ _ _).le
      have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr C.pos
      have hquad : 0 ≤ Real.pi * τ.im / (C : ℝ) * (((C : ℤ) * m + (l : ℤ) : ℤ) : ℝ) ^ 2 := by
        positivity
      let q : ℤ := (C : ℤ) * m + (l : ℤ)
      have hq2 := intCast_sq_re_im q
      have hre : (Complex.I * Real.pi * (τ : ℂ) * (q : ℂ) ^ 2 / (C : ℂ) +
          Complex.I * (q : ℂ) * (τ : ℂ) * (k₂ : ℂ)).re =
          -Real.pi * τ.im / (C : ℝ) * (q : ℝ) ^ 2 - (q : ℝ) * τ.im * k₂ := by
        rw [show Complex.I * Real.pi * (τ : ℂ) * (q : ℂ) ^ 2 / (C : ℂ) =
          Complex.I * Real.pi * (τ : ℂ) * (q : ℂ) ^ 2 * (((C : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; ring]
        simp [Complex.add_re, Complex.mul_re, hq2.1, hq2.2]; ring
      change ((2 : ℕ) : ℝ) * _ ≤ _
      rw [hre]; dsimp only [q] at hquad ⊢; push_cast at hquad ⊢
      have hle_zero :
          -Real.pi * τ.im / (C : ℝ) * ((C : ℝ) * (m : ℝ) + (l : ℝ)) ^ 2 ≤ 0 := by
        calc -Real.pi * τ.im / (C : ℝ) * ((C : ℝ) * (m : ℝ) + (l : ℝ)) ^ 2
            = -(Real.pi * τ.im / (C : ℝ) * ((C : ℝ) * (m : ℝ) + (l : ℝ)) ^ 2) := by ring
          _ ≤ 0 := neg_nonpos.mpr hquad
      linarith
    rw [hsum_diag.tsum_prod]; simp_rw [tsum_ite_eq']; rw [Complex.ofReal_tsum]
  · simp [hll']

/-- Exact `k₁`-average of `F(k₁, k₂)` reduces to `gaussianComb` (`main.tex:791`). -/
theorem intervalIntegral_bergman_eq_gaussianComb {n : ℕ} (C : ℕ+) (τ : UpperHalfPlane)
    (A : Fin n → Fin C → ℂ) (k₂ : ℝ) :
    (1 / (2 * Real.pi)) *
        ∫ k₁ in (0 : ℝ)..(2 * Real.pi),
          gaussianWeight C τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ)) *
            ∑ j : Fin n,
              Complex.normSq
                (∑ l : Fin C, A j l * thetaBasisSection C l τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ))) =
      gaussianComb C τ (fun l ↦ ∑ j : Fin n, Complex.normSq (A j l)) k₂ := by
  let a : Fin C → ℝ → ℂ := fun l k₁ ↦
    thetaBasisSection C l τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ))
  let gw : ℝ → ℝ := fun k₁ ↦ gaussianWeight C τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ))
  have ha_cont : ∀ l, Continuous (a l) := fun l ↦
    (differentiable_thetaBasisSection C l τ).continuous.comp
      (Complex.continuous_ofReal.add continuous_const)
  have hgw_cont : Continuous gw :=
    (contDiff_gaussianWeight C τ).continuous.comp (Complex.continuous_ofReal.add continuous_const)
  have hexpand : ∀ k₁ : ℝ,
      ((gw k₁ * ∑ j : Fin n, Complex.normSq (∑ l : Fin C, A j l * a l k₁) : ℝ) : ℂ) =
        ∑ j : Fin n, ∑ l : Fin C, ∑ l' : Fin C,
          (A j l * star (A j l')) * ((gw k₁ : ℂ) * (a l k₁ * star (a l' k₁))) := fun k₁ ↦ by
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.mul_conj, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; simp only [map_mul, ← Complex.star_def]
    refine Finset.sum_congr rfl fun l' _ ↦ by ring
  have hint_ll' (l l' : Fin C) :
      IntervalIntegrable (fun k₁ ↦ (gw k₁ : ℂ) * (a l k₁ * star (a l' k₁)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Complex.continuous_ofReal.comp hgw_cont).mul
      ((ha_cont l).mul ((ha_cont l').star))).intervalIntegrable 0 (2 * Real.pi)
  let term3 (t : Fin n × (Fin C × Fin C)) (k₁ : ℝ) : ℂ :=
    (A t.1 t.2.1 * star (A t.1 t.2.2)) * ((gw k₁ : ℂ) * (a t.2.1 k₁ * star (a t.2.2 k₁)))
  have hflat_sum : ∀ k₁ : ℝ,
      (∑ j : Fin n, ∑ l : Fin C, ∑ l' : Fin C,
        (A j l * star (A j l')) * ((gw k₁ : ℂ) * (a l k₁ * star (a l' k₁)))) =
      ∑ t : Fin n × (Fin C × Fin C), term3 t k₁ := fun k₁ ↦ by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_prod_type]
  have hc_eq :
      ((1 / (2 * Real.pi) *
          ∫ k₁ in (0 : ℝ)..(2 * Real.pi),
            gw k₁ * ∑ j : Fin n, Complex.normSq (∑ l : Fin C, A j l * a l k₁) : ℝ) : ℂ) =
        ∑ j : Fin n, ∑ l : Fin C, ∑ l' : Fin C,
          (A j l * star (A j l')) *
            ((1 / (2 * Real.pi : ℂ)) *
              ∫ k₁ in (0 : ℝ)..(2 * Real.pi), (gw k₁ : ℂ) * (a l k₁ * star (a l' k₁))) := by
    push_cast
    rw [← intervalIntegral.integral_ofReal,
      intervalIntegral.integral_congr fun k₁ _ ↦ (hexpand k₁).trans (hflat_sum k₁),
      intervalIntegral.integral_finsetSum fun t _ ↦ (hint_ll' t.2.1 t.2.2).const_mul _,
      Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    dsimp only [term3]; rw [intervalIntegral.integral_const_mul]; ring
  dsimp only [a, gw] at hc_eq
  simp_rw [intervalIntegral_thetaBasisSection_mul_conj C τ _ _ k₂, mul_ite, mul_zero,
    Finset.sum_ite_eq] at hc_eq
  simp only [Finset.mem_univ, ite_true] at hc_eq
  have hre := congr_arg Complex.re hc_eq
  simp only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im, mul_zero,
    sub_zero] at hre
  rw [hre, Finset.sum_comm, gaussianComb_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [← Finset.sum_mul, Complex.normSq_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, sq]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### 2. Poisson Summation and the Finite-Band Flat Kähler No-Go Theorem -/

private lemma norm_poissonTerm_le (C : ℕ+) (τ : UpperHalfPlane) (l : Fin C) (k₂ : ℝ) (q : ℤ) :
    ‖fourier (T := 2 * Real.pi) q (k₂ : AddCircle (2 * Real.pi)) •
        (((1 / Real.sqrt (2 * (C : ℝ) * τ.im) : ℝ) : ℂ) *
          Complex.exp (-Real.pi * (q : ℂ) ^ 2 / (2 * (C : ℝ) * (τ.im : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * (l : ℂ) / (C : ℂ)))‖ ≤
      (1 / Real.sqrt (2 * (C : ℝ) * τ.im)) *
        Real.exp (-Real.pi / (2 * (C : ℝ) * τ.im) * (q : ℝ) ^ 2) := by
  have h2Ctau_pos : 0 < 2 * (C : ℝ) * τ.im := by positivity
  rw [smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_fourier_two_pi, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp,
    show 2 * Real.pi * Complex.I * (q : ℂ) * (l : ℂ) / (C : ℂ) =
      ((2 * Real.pi * (q : ℝ) * (l : ℝ) / (C : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have hq2 := intCast_sq_re_im q
  rw [show -Real.pi * (q : ℂ) ^ 2 / (2 * (C : ℝ) * (τ.im : ℂ)) =
    -Real.pi * (q : ℂ) ^ 2 * (((2 * (C : ℝ) * τ.im)⁻¹ : ℝ) : ℂ) by push_cast; ring]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, hq2.1, hq2.2]
  apply le_of_eq; ring_nf

/-- Poisson summation Fourier expansion of `gaussianComb C τ w` on `AddCircle (2 * Real.pi)`. -/
theorem gaussianComb_fourier_series (C : ℕ+) (τ : UpperHalfPlane) (w : Fin C → ℝ) :
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let c : ℤ → ℂ := fun q ↦ ((1 / Real.sqrt (2 * (C : ℝ) * τ.im) : ℝ) : ℂ) *
      Complex.exp (-Real.pi * (q : ℂ) ^ 2 / (2 * (C : ℝ) * (τ.im : ℂ))) *
      ∑ l : Fin C, (w l : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * (l : ℂ) / (C : ℂ))
    Summable (fun q : ℤ ↦ ‖c q‖) ∧ ∀ k₂ : ℝ, (gaussianComb C τ w k₂ : ℂ) =
      ∑' q : ℤ, fourier (T := 2 * Real.pi) q (k₂ : AddCircle (2 * Real.pi)) • c q := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  intro _ c
  have hC_ne : (C : ℝ) ≠ 0 := (Nat.cast_pos.mpr C.pos).ne'
  have h2Ctau_pos : 0 < 2 * (C : ℝ) * τ.im := by positivity
  have hgauss : Summable (fun q : ℤ ↦
      Real.exp (-Real.pi / (2 * (C : ℝ) * τ.im) * (q : ℝ) ^ 2)) := by
    simpa [neg_div, neg_mul] using summable_exp_neg_sq (div_pos Real.pi_pos h2Ctau_pos) 0
  have hsum_c : Summable (fun q : ℤ ↦ ‖c q‖) := by
    let M : ℝ := (1 / Real.sqrt (2 * (C : ℝ) * τ.im)) * ∑ l : Fin C, |w l|
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) (hgauss.mul_left M)
    dsimp only [c]; rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Complex.norm_exp]
    have hq2 := intCast_sq_re_im q
    have hre : (-Real.pi * (q : ℂ) ^ 2 / (2 * (C : ℝ) * (τ.im : ℂ))).re =
        -Real.pi / (2 * (C : ℝ) * τ.im) * (q : ℝ) ^ 2 := by
      rw [show -Real.pi * (q : ℂ) ^ 2 / (2 * (C : ℝ) * (τ.im : ℂ)) =
        -Real.pi * (q : ℂ) ^ 2 * (((2 * (C : ℝ) * τ.im)⁻¹ : ℝ) : ℂ) by push_cast; ring]
      simp [Complex.mul_re, hq2.1, hq2.2]; ring
    have hsum_le : ‖∑ l : Fin C, (w l : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * (l : ℂ) / (C : ℂ))‖ ≤
          ∑ l : Fin C, |w l| := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show 2 * Real.pi * Complex.I * (q : ℂ) * (l : ℂ) / (C : ℂ) =
          ((2 * Real.pi * (q : ℝ) * (l : ℝ) / (C : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hre]
    calc 1 / Real.sqrt (2 * (C : ℝ) * τ.im) *
          Real.exp (-Real.pi / (2 * (C : ℝ) * τ.im) * (q : ℝ) ^ 2) * _
        ≤ 1 / Real.sqrt (2 * (C : ℝ) * τ.im) *
            Real.exp (-Real.pi / (2 * (C : ℝ) * τ.im) * (q : ℝ) ^ 2) * ∑ l : Fin C, |w l| := by
          gcongr
      _ = M * Real.exp (-Real.pi / (2 * (C : ℝ) * τ.im) * (q : ℝ) ^ 2) := by ring
  refine ⟨hsum_c, fun k₂ ↦ ?_⟩
  have hsingle : ∀ l : Fin C,
      ((∑' m : ℤ, Real.exp (-((C : ℝ) * τ.im / (2 * Real.pi)) *
        (k₂ + 2 * Real.pi / (C : ℝ) * ((l : ℝ) + (m : ℝ) * (C : ℝ))) ^ 2) : ℝ) : ℂ) =
        ∑' q : ℤ, fourier (T := 2 * Real.pi) q (k₂ : AddCircle (2 * Real.pi)) •
          (((1 / Real.sqrt (2 * (C : ℝ) * τ.im) : ℝ) : ℂ) *
            Complex.exp (-Real.pi * (q : ℂ) ^ 2 / (2 * (C : ℝ) * (τ.im : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * (l : ℂ) / (C : ℂ))) := fun l ↦ by
    let aR : ℝ := 1 / (2 * (C : ℝ) * τ.im)
    let a : ℂ := (aR : ℂ)
    let x : ℝ := k₂ / (2 * Real.pi) + (l : ℝ) / (C : ℝ)
    let b : ℂ := -Complex.I * (x : ℂ)
    have ha_re : 0 < a.re := by rw [Complex.ofReal_re]; exact one_div_pos.mpr h2Ctau_pos
    have hpoisson := Complex.tsum_exp_neg_quadratic ha_re b
    have hsqrt : (1 / a ^ (1 / 2 : ℂ)) = ((Real.sqrt (2 * (C : ℝ) * τ.im) : ℝ) : ℂ) := by
      have ha_cpow : a ^ (1 / 2 : ℂ) = ((Real.sqrt aR : ℝ) : ℂ) := by
        rw [show a ^ (1 / 2 : ℂ) = ((aR : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) by
          dsimp only [a]; push_cast; rfl,
          ← Complex.ofReal_cpow (one_div_pos.mpr h2Ctau_pos).le, ← Real.sqrt_eq_rpow]
      rw [ha_cpow, ← Complex.ofReal_one, ← Complex.ofReal_div]
      congr 1; simp only [aR, one_div, Real.sqrt_inv, inv_inv]
    have hmul := congr_arg (((1 / Real.sqrt (2 * (C : ℝ) * τ.im) : ℝ) : ℂ) * ·) hpoisson
    rw [hsqrt, ← mul_assoc _ ((Real.sqrt (2 * (C : ℝ) * τ.im) : ℝ) : ℂ), ← Complex.ofReal_mul,
      one_div_mul_cancel (Real.sqrt_pos.mpr h2Ctau_pos).ne', Complex.ofReal_one, one_mul] at hmul
    have hrhs : (∑' m : ℤ, Complex.exp (-Real.pi / a * ((m : ℂ) + Complex.I * b) ^ 2)) =
        ((∑' m : ℤ, Real.exp (-((C : ℝ) * τ.im / (2 * Real.pi)) *
          (k₂ + 2 * Real.pi / (C : ℝ) * ((l : ℝ) + (m : ℝ) * (C : ℝ))) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; refine tsum_congr fun m ↦ ?_
      rw [Complex.ofReal_exp]; congr 1
      have hib : Complex.I * b = (x : ℂ) := by dsimp only [b]; rw [← mul_assoc]; simp
      rw [hib]; dsimp only [a, aR, x]; push_cast; field_simp [Real.pi_ne_zero, hC_ne]; ring
    rw [hrhs] at hmul
    rw [← hmul, ← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun q ↦ ?_
    simp only [Equiv.neg_apply, Int.cast_neg, neg_sq, smul_eq_mul, fourier_two_pi_apply]
    have hexp_eq : Complex.exp (Complex.I * (q : ℂ) * (k₂ : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * (l : ℂ) / (C : ℂ)) =
        Complex.exp (2 * Real.pi * b * (-q : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [b, x]; push_cast
      field_simp [Real.pi_ne_zero, hC_ne]
    rw [mul_left_comm (Complex.exp (Complex.I * (q : ℂ) * (k₂ : ℂ))), hexp_eq,
      Complex.exp_add, ← mul_assoc, show -Real.pi * a * (q : ℂ) ^ 2 =
        -Real.pi * (q : ℂ) ^ 2 / (2 * (C : ℝ) * (τ.im : ℂ)) by dsimp only [a, aR]; push_cast; ring]
  rw [gaussianComb_apply, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, hsingle, ← tsum_mul_left]
  have hsum_l : ∀ l : Fin C, Summable (fun q : ℤ ↦ (w l : ℂ) *
      (fourier (T := 2 * Real.pi) q (k₂ : AddCircle (2 * Real.pi)) •
        (((1 / Real.sqrt (2 * (C : ℝ) * τ.im) : ℝ) : ℂ) *
          Complex.exp (-Real.pi * (q : ℂ) ^ 2 / (2 * (C : ℝ) * (τ.im : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * (l : ℂ) / (C : ℂ))))) := fun l ↦ by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
      (hgauss.mul_left (|w l| / Real.sqrt (2 * (C : ℝ) * τ.im))))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |w l| * ‖_‖ ≤ |w l| * ((1 / Real.sqrt (2 * (C : ℝ) * τ.im)) *
          Real.exp (-Real.pi / (2 * (C : ℝ) * τ.im) * (q : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (norm_poissonTerm_le C τ l k₂ q) (abs_nonneg _)
      _ = (|w l| / Real.sqrt (2 * (C : ℝ) * τ.im)) *
            Real.exp (-Real.pi / (2 * (C : ℝ) * τ.im) * (q : ℝ) ^ 2) := by ring
  rw [← Summable.tsum_finsetSum fun l _ ↦ hsum_l l]
  refine tsum_congr fun q ↦ ?_
  dsimp only [c]; simp only [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Exact `L²`-norm / Brillouin-zone integral of `F(k)` (`main.tex:759–763`). -/
theorem intervalIntegral_sq_bergman_eq {n : ℕ} (C : ℕ+) (τ : UpperHalfPlane)
    (A : Fin n → Fin C → ℂ) :
    (1 / (2 * Real.pi) ^ 2) *
        ∫ k₂ in (0 : ℝ)..(2 * Real.pi), ∫ k₁ in (0 : ℝ)..(2 * Real.pi),
          gaussianWeight C τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ)) * ∑ j : Fin n, Complex.normSq
            (∑ l : Fin C, A j l * thetaBasisSection C l τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ))) =
      (∑ j : Fin n, ∑ l : Fin C, Complex.normSq (A j l)) / Real.sqrt (2 * (C : ℝ) * τ.im) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let w : Fin C → ℝ := fun l ↦ ∑ j : Fin n, Complex.normSq (A j l)
  obtain ⟨hsum_c, hseries⟩ := gaussianComb_fourier_series C τ w
  dsimp only at hsum_c hseries
  let c : ℤ → ℂ := fun q ↦ ((1 / Real.sqrt (2 * (C : ℝ) * τ.im) : ℝ) : ℂ) *
    Complex.exp (-Real.pi * (q : ℂ) ^ 2 / (2 * (C : ℝ) * (τ.im : ℂ))) *
    ∑ l : Fin C, (w l : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * (l : ℂ) / (C : ℂ))
  have hint_comb : (1 / (2 * Real.pi)) *
      ∫ k₂ in (0 : ℝ)..(2 * Real.pi), gaussianComb C τ w k₂ =
        (∑ l : Fin C, w l) / Real.sqrt (2 * (C : ℝ) * τ.im) := by
    let gC : AddCircle (2 * Real.pi) → ℂ := fun x ↦ ∑' q : ℤ, fourier (T := 2 * Real.pi) q x • c q
    have hfc0 := congr_fun (fourierCoeff_tsum_fourier_smul (T := 2 * Real.pi) hsum_c) 0
    have hfc_int : fourierCoeff gC 0 = (1 / (2 * Real.pi : ℂ)) *
        ∫ k₂ in (0 : ℝ)..(2 * Real.pi), (gaussianComb C τ w k₂ : ℂ) := by
      rw [fourierCoeff_eq_intervalIntegral gC 0 0, zero_add, Complex.real_smul]
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
      congr 1; refine intervalIntegral.integral_congr fun k₂ _ ↦ ?_
      change fourier (T := 2 * Real.pi) 0 (k₂ : AddCircle (2 * Real.pi)) •
        (∑' q : ℤ, fourier (T := 2 * Real.pi) q (k₂ : AddCircle (2 * Real.pi)) • c q) = _
      rw [← hseries k₂]; simp
    rw [hfc0] at hfc_int
    have hlhs : ((1 / Real.sqrt (2 * (C : ℝ) * τ.im) : ℝ) : ℂ) *
        Complex.exp (-Real.pi * ((0 : ℤ) : ℂ) ^ 2 / (2 * (C : ℝ) * (τ.im : ℂ))) *
        ∑ l : Fin C, (w l : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) * (l : ℂ) / (C : ℂ)) =
        (((∑ l : Fin C, w l) / Real.sqrt (2 * (C : ℝ) * τ.im) : ℝ) : ℂ) := by
      simp; ring
    rw [hlhs, intervalIntegral.integral_ofReal] at hfc_int
    have hre := congr_arg Complex.re hfc_int
    rw [Complex.ofReal_re, show (1 / (2 * Real.pi : ℂ)) *
      ((∫ k₂ in (0 : ℝ)..(2 * Real.pi), gaussianComb C τ w k₂ : ℝ) : ℂ) =
      (((1 / (2 * Real.pi)) * ∫ k₂ in (0 : ℝ)..(2 * Real.pi), gaussianComb C τ w k₂ : ℝ) : ℂ)
        by push_cast; ring, Complex.ofReal_re] at hre
    exact hre.symm
  have hinner : ∀ k₂ : ℝ, ∫ k₁ in (0 : ℝ)..(2 * Real.pi),
      gaussianWeight C τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ)) * ∑ j : Fin n, Complex.normSq
        (∑ l : Fin C, A j l * thetaBasisSection C l τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ))) =
      (2 * Real.pi) * gaussianComb C τ w k₂ := fun k₂ ↦ by
    have h := intervalIntegral_bergman_eq_gaussianComb C τ A k₂
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    calc ∫ k₁ in (0 : ℝ)..(2 * Real.pi), _
        = (2 * Real.pi) * ((1 / (2 * Real.pi)) * ∫ k₁ in (0 : ℝ)..(2 * Real.pi), _) := by
          field_simp [h2pi]
      _ = (2 * Real.pi) * gaussianComb C τ w k₂ := by rw [h]
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  rw [show (1 / (2 * Real.pi) ^ 2) * ((2 * Real.pi) * ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
    gaussianComb C τ w k₂) = (1 / (2 * Real.pi)) *
      ∫ k₂ in (0 : ℝ)..(2 * Real.pi), gaussianComb C τ w k₂ by
        field_simp [Real.pi_ne_zero], hint_comb, Finset.sum_comm]

/-- Strict positivity of the `C`-th Fourier mode of `gaussianComb` whenever `w ≥ 0` and
`∑ l, w l > 0`, ruling out constancy (`main.tex:791–794`). -/
theorem gaussianComb_not_const (C : ℕ+) (τ : UpperHalfPlane) {w : Fin C → ℝ}
    (hw_nonneg : ∀ l, 0 ≤ w l) (hw_pos : ∃ l, 0 < w l) :
    ¬ ∃ c₀ : ℝ, ∀ k₂ : ℝ, gaussianComb C τ w k₂ = c₀ := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rintro ⟨c₀, hc₀⟩
  obtain ⟨hsum_c, hseries⟩ := gaussianComb_fourier_series C τ w
  dsimp only at hsum_c hseries
  let coeff : ℤ → ℂ := fun q ↦ ((1 / Real.sqrt (2 * (C : ℝ) * τ.im) : ℝ) : ℂ) *
    Complex.exp (-Real.pi * (q : ℂ) ^ 2 / (2 * (C : ℝ) * (τ.im : ℂ))) *
    ∑ l : Fin C, (w l : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * (l : ℂ) / (C : ℂ))
  have hfun_eq : (fun x : AddCircle (2 * Real.pi) ↦
      ∑' q : ℤ, fourier (T := 2 * Real.pi) q x • coeff q) =
      fun _ : AddCircle (2 * Real.pi) ↦ (c₀ : ℂ) := by
    ext x; obtain ⟨k₂, rfl⟩ := QuotientAddGroup.mk_surjective x; rw [← hseries k₂, hc₀ k₂]
  have hfc := congr_arg (fun f : AddCircle (2 * Real.pi) → ℂ ↦ fourierCoeff f (C : ℤ)) hfun_eq
  rw [fourierCoeff_tsum_fourier_smul hsum_c, fourierCoeff_const, Pi.single_apply] at hfc
  change coeff (C : ℤ) = if (C : ℤ) = 0 then (c₀ : ℂ) else 0 at hfc
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by exact_mod_cast C.ne_zero)] at hfc
  have hcoeff_C : coeff (C : ℤ) = ((1 / Real.sqrt (2 * (C : ℝ) * τ.im) *
      Real.exp (-Real.pi * (C : ℝ) / (2 * τ.im)) * ∑ l : Fin C, w l : ℝ) : ℂ) := by
    dsimp only [coeff]
    have hC_C : (C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.ne_zero
    have hsum_1 : ∑ l : Fin C, (w l : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((C : ℤ) : ℂ) * (l : ℂ) / (C : ℂ)) =
        ((∑ l : Fin C, w l : ℝ) : ℂ) := by
      have hterm : ∀ l : Fin C,
          Complex.exp (2 * Real.pi * Complex.I * ((C : ℤ) : ℂ) * (l : ℂ) / (C : ℂ)) = 1 :=
        fun l ↦ by
          rw [show 2 * Real.pi * Complex.I * ((C : ℤ) : ℂ) * (l : ℂ) / (C : ℂ) =
            ((l : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hC_C],
            Complex.exp_int_mul_two_pi_mul_I]
      simp_rw [hterm, mul_one, ← Complex.ofReal_sum]
    have hexp_eq : Complex.exp (-Real.pi * ((C : ℤ) : ℂ) ^ 2 / (2 * (C : ℝ) * (τ.im : ℂ))) =
        ((Real.exp (-Real.pi * (C : ℝ) / (2 * τ.im)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1
      have hC_R : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr C.ne_zero
      push_cast; field_simp [hC_R, τ.im_pos.ne']
    rw [hsum_1, hexp_eq]; push_cast; ring
  rw [hcoeff_C, Complex.ofReal_eq_zero] at hfc
  obtain ⟨l₀, hl₀⟩ := hw_pos
  have hsum_pos : 0 < ∑ l : Fin C, w l :=
    Finset.sum_pos' (fun l _ ↦ hw_nonneg l) ⟨l₀, Finset.mem_univ l₀, hl₀⟩
  have hsqrt_pos : 0 < Real.sqrt (2 * (C : ℝ) * τ.im) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos (Nat.cast_pos.mpr C.pos)) τ.im_pos)
  exact (mul_pos (mul_pos (one_div_pos.mpr hsqrt_pos) (Real.exp_pos _)) hsum_pos).ne' hfc

/-- **No-go theorem (with explicit holomorphic factor `C(z)`, `main.tex:736–794`)**. -/
theorem no_flat_kahler_band_of_factor {n : ℕ} (C : ℕ+) (τ : UpperHalfPlane)
    {Z : Fin n → ℂ → ℂ} (hZ_ne : ∀ z : ℂ, ∃ j : Fin n, Z j z ≠ 0)
    {factor : ℂ → ℂ} (hfac_ne : ∀ z, factor z ≠ 0)
    (α β : ℝ) (hsec : ∀ j : Fin n, IsTwistedThetaBundleSection C τ α β (fun z ↦ factor z * Z j z))
    (hF_per : IsDoublyPeriodic τ (fun z ↦
      Complex.normSq (factor z) * gaussianWeight C τ z * ∑ j : Fin n, Complex.normSq (Z j z)))
    (hddbar : ∀ z : ℂ,
      TauCeti.wirtingerDeriv (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦
        (Real.log (Complex.normSq (factor y) * gaussianWeight C τ y *
          ∑ j : Fin n, Complex.normSq (Z j y)) : ℂ)) w 1) z 1 = 0) :
    False := by
  let F : ℂ → ℝ := fun z ↦
    Complex.normSq (factor z) * gaussianWeight C τ z * ∑ j : Fin n, Complex.normSq (Z j z)
  have hF_eq :
      F = fun z ↦ gaussianWeight C τ z * ∑ j : Fin n, Complex.normSq (factor z * Z j z) := by
    ext z; dsimp only [F]; simp only [Complex.normSq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hF_pos : ∀ z, 0 < F z := fun z ↦ let ⟨j, hj⟩ := hZ_ne z
    mul_pos (mul_pos (Complex.normSq_pos.mpr (hfac_ne z)) (gaussianWeight_pos C τ z))
      (Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg _)
        ⟨j, Finset.mem_univ j, Complex.normSq_pos.mpr hj⟩)
  have hF_smooth : ContDiff ℝ 2 F := by
    rw [hF_eq]; exact ((contDiff_gaussianWeight C τ).of_le (by norm_num)).mul
      (ContDiff.sum fun j _ ↦
        (contDiff_normSq_of_diff
          ((isTwistedThetaBundleSection_iff _ _ _ _ _).mp (hsec j)).1).of_le (by norm_num))
  have hF_const := doublyPeriodic_ddbar_log_zero_const hF_smooth hF_pos hF_per hddbar
  let γ : ℝ := -α / (2 * Real.pi)
  let w₀ : ℂ := ((β : ℂ) - (α : ℂ) * (τ : ℂ)) / (C : ℂ)
  let φ : Fin n → ℂ → ℂ :=
    fun j z ↦ Complex.exp (Complex.I * (γ : ℂ) * z) * (factor (z + w₀) * Z j (z + w₀))
  choose A hA_eq using fun j : Fin n ↦
    isThetaBundleSection_eq_sum_thetaBasisSection (isTwistedThetaBundleSection_reduction (hsec j))
  let B : ℝ := Real.exp (α ^ 2 * τ.im / (2 * Real.pi * (C : ℝ))) * F 0
  have hB_eq :
      ∀ z : ℂ, gaussianWeight C τ z * (∑ j : Fin n, Complex.normSq (φ j z)) = B := fun z ↦ by
    have hsum_F : (∑ j : Fin n, Complex.normSq (factor (z + w₀) * Z j (z + w₀))) =
        F 0 / gaussianWeight C τ (z + w₀) := by
      have heq : (∑ j : Fin n, Complex.normSq (factor (z + w₀) * Z j (z + w₀))) =
          Complex.normSq (factor (z + w₀)) * ∑ j : Fin n, Complex.normSq (Z j (z + w₀)) := by
        simp only [Complex.normSq_mul, Finset.mul_sum]
      rw [heq, ← hF_const (z + w₀) 0]; dsimp only [F]; field_simp [(gaussianWeight_pos C τ _).ne']
    have hsum_φ : (∑ j : Fin n, Complex.normSq (φ j z)) =
        Complex.normSq (Complex.exp (Complex.I * (γ : ℂ) * z)) *
          (F 0 / gaussianWeight C τ (z + w₀)) := by
      calc ∑ j : Fin n, Complex.normSq (φ j z)
          = Complex.normSq (Complex.exp (Complex.I * (γ : ℂ) * z)) *
              ∑ j : Fin n, Complex.normSq (factor (z + w₀) * Z j (z + w₀)) := by
            simp_rw [φ, Complex.normSq_mul, ← Finset.mul_sum]
        _ = _ := by rw [hsum_F]
    have hgw_ratio : gaussianWeight C τ z * Complex.normSq (Complex.exp (Complex.I * (γ : ℂ) * z)) /
        gaussianWeight C τ (z + w₀) = Real.exp (α ^ 2 * τ.im / (2 * Real.pi * (C : ℝ))) := by
      rw [gaussianWeight_apply, gaussianWeight_apply, Complex.normSq_eq_norm_sq, Complex.norm_exp,
        ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_sub]
      congr 1
      have hre : (Complex.I * (γ : ℂ) * z).re = -γ * z.im := by simp [Complex.mul_re]
      have hw_im : (z + w₀).im = z.im + (-α * τ.im / (C : ℝ)) := by
        dsimp only [w₀]; simp [Complex.add_im, Complex.mul_im]
      rw [hre, hw_im]; dsimp only [γ]
      field_simp [Real.pi_ne_zero, τ.im_pos.ne', (Nat.cast_pos.mpr C.pos).ne']; ring
    rw [hsum_φ]
    calc gaussianWeight C τ z * (Complex.normSq (Complex.exp (Complex.I * (γ : ℂ) * z)) *
          (F 0 / gaussianWeight C τ (z + w₀)))
        = (gaussianWeight C τ z * Complex.normSq (Complex.exp (Complex.I * (γ : ℂ) * z)) /
            gaussianWeight C τ (z + w₀)) * F 0 := by ring
      _ = B := by rw [hgw_ratio]
  have hconst_comb : ∀ k₂ : ℝ,
      gaussianComb C τ (fun l ↦ ∑ j : Fin n, Complex.normSq (A j l)) k₂ = B := fun k₂ ↦ by
    rw [← intervalIntegral_bergman_eq_gaussianComb C τ A k₂]
    have hint_eq : ∫ k₁ in (0 : ℝ)..(2 * Real.pi),
          gaussianWeight C τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ)) * ∑ j : Fin n, Complex.normSq
            (∑ l : Fin C, A j l * thetaBasisSection C l τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ))) =
        ∫ _ in (0 : ℝ)..(2 * Real.pi), B := by
      refine intervalIntegral.integral_congr fun k₁ _ ↦ ?_
      simp_rw [← hA_eq]; exact hB_eq ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ))
    rw [hint_eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  have hnonneg : ∀ l, 0 ≤ ∑ j : Fin n, Complex.normSq (A j l) :=
    fun l ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
  have hpos : ∃ l, 0 < ∑ j : Fin n, Complex.normSq (A j l) := by
    by_contra! hle
    have hA0 : ∀ j l, A j l = 0 := fun j l ↦ Complex.normSq_eq_zero.mp (le_antisymm
      ((Finset.single_le_sum (fun i _ ↦ Complex.normSq_nonneg (A i l)) (Finset.mem_univ j)).trans
        (le_antisymm (hle l) (hnonneg l)).le) (Complex.normSq_nonneg _))
    obtain ⟨j₀, hj₀⟩ := hZ_ne w₀
    have hφ0 : φ j₀ 0 ≠ 0 := by
      dsimp only [φ]; rw [zero_add]
      exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (hfac_ne w₀) hj₀)
    apply hφ0; dsimp only [φ]; rw [hA_eq j₀ 0]; simp [hA0]
  exact gaussianComb_not_const C τ hnonneg hpos ⟨B, hconst_comb⟩

/-- **Finite-Band Flat Kähler No-Go Theorem (`main.tex:711–795`)**: for any finite number of bands
`n : ℕ`, any positive integer Chern invariant `C : ℕ+`, and any flat complex structure
`τ : UpperHalfPlane`, there exists no holomorphic map `f : BZ² → ℂP^{n-1}` (represented by entire
nowhere-simultaneously-vanishing components `Z : Fin n → ℂ → ℂ` with projective double
periodicity) whose pullback Fubini–Study symplectic density is everywhere flat (`f^* ω_FS = ω`). -/
theorem no_flat_kahler_band_finite {n : ℕ} (C : ℕ+) (τ : UpperHalfPlane)
    (Z : Fin n → ℂ → ℂ) (hZ_diff : ∀ j, Differentiable ℂ (Z j))
    (hZ_ne : ∀ z : ℂ, ∃ j : Fin n, Z j z ≠ 0)
    (hper₁ : ∀ z : ℂ, ∃ c₁ : ℂ, c₁ ≠ 0 ∧ ∀ j : Fin n, Z j (z + 2 * Real.pi) = c₁ * Z j z)
    (hper₂ : ∀ z : ℂ,
      ∃ c₂ : ℂ, c₂ ≠ 0 ∧ ∀ j : Fin n, Z j (z + 2 * Real.pi * (τ : ℂ)) = c₂ * Z j z)
    (hflat : ∀ z : ℂ, fubiniStudyPullbackDensity Z τ z = flatKahlerDensity C) :
    False := by
  obtain ⟨factor, α, β, _, hfac_ne, hsec, hF_eq⟩ :=
    exists_holo_factor_of_flatKahler C τ hZ_diff hZ_ne hper₁ hper₂ hflat
  have hF_per : IsDoublyPeriodic τ (fun z ↦
      Complex.normSq (factor z) * gaussianWeight C τ z * ∑ j : Fin n, Complex.normSq (Z j z)) :=
    (isDoublyPeriodic_iff _ _).mpr ⟨fun z ↦ by rw [hF_eq, hF_eq], fun z ↦ by rw [hF_eq, hF_eq]⟩
  have hddbar : ∀ z : ℂ,
      TauCeti.wirtingerDeriv (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦
        (Real.log (Complex.normSq (factor y) * gaussianWeight C τ y *
          ∑ j : Fin n, Complex.normSq (Z j y)) : ℂ)) w 1) z 1 = 0 := fun z ↦ by
    simp_rw [hF_eq, Real.log_one, Complex.ofReal_zero]
    have hconj : (fun w : ℂ ↦ TauCeti.conjWirtingerDeriv (fun _ : ℂ ↦ (0 : ℂ)) w 1) = 0 := by
      ext w; rw [(differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero]; simp
    have h0 : (0 : ℂ → ℂ) = fun _ ↦ 0 := rfl
    rw [hconj, h0, (differentiableAt_const (0 : ℂ)).wirtingerDeriv_eq_fderiv]; simp
  exact no_flat_kahler_band_of_factor C τ hZ_ne hfac_ne α β hsec hF_per hddbar

end

end Papers.arxiv_2107_09039
