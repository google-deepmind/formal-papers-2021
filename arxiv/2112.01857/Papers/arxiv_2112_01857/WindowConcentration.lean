module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Chen, Hau-Tieng Wu, "Disentangling
   modes with crossover instantaneous frequencies by synchrosqueezed chirplet transforms, from
   theory to application", arXiv:2112.01857 (v2), https://arxiv.org/abs/2112.01857, DOI:
   https://doi.org/10.1016/j.acha.2022.08.004. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01857.HigherOrderWindowDecay
public import Papers.arxiv_2112_01857.SctAlgorithm
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Chirp-Rate Concentration at Instantaneous-Frequency Crossovers (Even Orders)

This module formalizes the higher-order Gaussian window infrastructure and the even-order cases of
Proposition 6 (`\label{vanishorder}`, `arxiv.tex:624-734`) of Chen and Wu (`arXiv:2112.01857v2`),
analyzing the chirp-rate reassignment rule `μ_f^{(g)}(t₀, ξ̄, λ)` at a crossover time `t₀` where
two linear chirps share the same instantaneous frequency `ξ̄ = ξ₁ + λ₁ t₀ = ξ₂ + λ₂ t₀` under
higher-order Gaussian windows `g(x) = x^n exp(-π α x²)`. The odd-order case and counterexamples to
the unguarded statement live in `Papers/arxiv-2112.01857/WindowConcentrationOdd.lean`.

## Main declarations

* `powGaussianWindow`: the general-order Gaussian window `x ↦ x^n exp(-π α x²)` in `𝓢(ℝ, ℂ)`.
* `iteratedDeriv_chirpletTransform_xi`, `chirpletTransform_mulXSchwartz_eq_iteratedDeriv`,
  `chirpletTransform_linearChirp_powGaussian`: exact frequency-derivative representation of the
  chirplet transform with monomial-weighted windows.
* `hermiteExpPoly`, `chirpParam`, `chirpPrefactor`, `evenModeCoeff`: Hermite-type polynomial and
  single-chirp coefficient infrastructure at an instantaneous-frequency crossover.
* `crossover_chirpRateReassign_evenPowGaussian`: exact closed-form deviation
  `μ_f^{(g)}(t₀, ξ̄, λ) - λ₁ = Re((λ₂ - λ₁) * w / (1 + w))` at a two-chirp crossover point.
* `vanishorder_even_repaired`, `vanishorder_even_uniform_repaired`: repaired forms of
  Proposition 6 for even-order Gaussian windows `g(x) = x^{2m} exp(-π α x²)` under a strict
  separation margin `((α² + (λ - λ₁)²) / (α² + (λ - λ₂)²)) ≤ η < 1` and non-degenerate
  denominator `M₂ ≠ 0`.

## Source correspondence

* `arxiv.tex` (`arXiv:2112.01857v2`), Section 3.3, Proposition 6
  (`\label{vanishorder}`, `arxiv.tex:624-734`).

## Formalization notes

* In `arxiv.tex:624-633` (Proposition 6), assuming only `|λ - λ₁| < |λ - λ₂|` without a strict
  separation margin `((α² + (λ - λ₁)²) / (α² + (λ - λ₂)²)) ≤ η < 1` allows the denominator
  `1 + w` to vanish as `λ → (λ₁ + λ₂)/2` (for instance at `n = 0, 1`, `α = 1/√3`, `λ₁ = 0`,
  `λ₂ = 2` as `λ → 1⁻`), making `|μ_f^{(g)}(t₀, ξ̄, λ) - λ₁|` unbounded; moreover, in
  `arxiv.tex:731`, the cross-term ratio `w` carries an `O(m)` factor when `λ₁ = 0` and
  `λ₂ ≠ 0`, so a uniform-in-`m` constant requires absorbing `(1 + m)` into an
  `O((1 + m) r^{(2m+3)/4})` bound (or weakening the exponent). See
  `WindowConcentrationOdd.lean` for the formal counterexamples.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_01857

open Complex Filter MeasureTheory Polynomial SchwartzMap Topology
open scoped Real

/-! ### General-order Gaussian windows and frequency derivatives -/

/-- The general-order Gaussian window `x ↦ x^n exp(-π α x²)` (`α > 0`) as a Schwartz function
in `𝓢(ℝ, ℂ)` (`arxiv.tex:625`). -/
def powGaussianWindow (n : ℕ) {α : ℝ} (hα : 0 < α) : 𝓢(ℝ, ℂ) :=
  mulXSchwartz n (gaussianWindow hα)

/-- Definitional equation for `powGaussianWindow`. -/
theorem powGaussianWindow_def (n : ℕ) {α : ℝ} (hα : 0 < α) :
    powGaussianWindow n hα = mulXSchwartz n (gaussianWindow hα) := by
  rw [powGaussianWindow]

/-- Pointwise evaluation of `powGaussianWindow`. -/
@[simp]
theorem powGaussianWindow_apply (n : ℕ) {α : ℝ} (hα : 0 < α) (x : ℝ) :
    powGaussianWindow n hα x = (x : ℂ) ^ n * Complex.exp (-Real.pi * α * x ^ 2) := by
  rw [powGaussianWindow_def, mulXSchwartz_apply, gaussianWindow_apply]

/-- Relation between `evenPowGaussianWindow m hα` and `powGaussianWindow (2 * m) hα`. -/
theorem evenPowGaussianWindow_eq_powGaussianWindow (m : ℕ) {α : ℝ} (hα : 0 < α) :
    evenPowGaussianWindow m hα = powGaussianWindow (2 * m) hα := by
  ext x
  simp [evenPowGaussianWindow_apply, powGaussianWindow_apply]

/-- Nonvanishing of `2 * π * i` in `ℂ`. -/
theorem two_pi_I_ne_zero' : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem mulXSchwartz_one_mulXSchwartz (n : ℕ) (g : 𝓢(ℝ, ℂ)) :
    mulXSchwartz 1 (mulXSchwartz n g) = mulXSchwartz (n + 1) g := by
  ext x
  simp only [mulXSchwartz_apply, pow_succ']
  ring

private theorem mulXSchwartz_one_mulXSchwartz_one (g : 𝓢(ℝ, ℂ)) :
    mulXSchwartz 1 (mulXSchwartz 1 g) = mulXSchwartz 2 g :=
  mulXSchwartz_one_mulXSchwartz 1 g

private theorem derivSchwartz_mulXSchwartz_one (g : 𝓢(ℝ, ℂ)) :
    derivSchwartz (mulXSchwartz 1 g) = g + mulXSchwartz 1 (derivSchwartz g) := by
  ext x
  simp only [derivSchwartz_apply, mulXSchwartz_apply, pow_one, add_apply]
  have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hmul : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * g y)
      (1 * g x + (x : ℂ) * deriv g x) x := hx.mul (g.hasDerivAt x)
  have hfun : (⇑(mulXSchwartz 1 g)) = fun y : ℝ ↦ (y : ℂ) * g y := by ext y; simp
  rw [hfun, hmul.deriv, one_mul]

private theorem mulXSchwartz_one_evenPowGaussianWindow (m : ℕ) {α : ℝ} (hα : 0 < α) :
    mulXSchwartz 1 (evenPowGaussianWindow m hα) = powGaussianWindow (2 * m + 1) hα := by
  rw [evenPowGaussianWindow_eq_powGaussianWindow, powGaussianWindow_def,
    mulXSchwartz_one_mulXSchwartz, powGaussianWindow_def]

/-- Derivative-free denominator `M₂` expressed directly in terms of the reassignment time
derivatives `∂_t T^{(g)}` and `∂_t T^{(x g)}`. -/
theorem sctDenomM2_eq_deriv_denom (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    sctDenomM2 f g t ξ lam =
      2 * Real.pi * Complex.I * chirpletTransform f g t ξ lam ^ 2 +
        2 * Real.pi * Complex.I *
          (chirpletTransform f g t ξ lam *
            deriv (fun s : ℝ ↦ chirpletTransform f (mulXSchwartz 1 g) s ξ lam) t -
          chirpletTransform f (mulXSchwartz 1 g) t ξ lam *
            deriv (fun s : ℝ ↦ chirpletTransform f g s ξ lam) t) := by
  rw [sctDenomM2_def]
  simp only [deriv_chirpletTransform_t]
  rw [derivSchwartz_mulXSchwartz_one, mulXSchwartz_one_mulXSchwartz_one,
    chirpletTransform_window_add]
  ring

/-- Iterated partial derivative in frequency `ξ` of `chirpletTransform f g t ξ lam`. -/
theorem iteratedDeriv_chirpletTransform_xi (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (n : ℕ)
    (t ξ lam : ℝ) :
    iteratedDeriv n (fun u : ℝ ↦ chirpletTransform f g t u lam) ξ =
      (-2 * Real.pi * Complex.I) ^ n * chirpletTransform f (mulXSchwartz n g) t ξ lam := by
  induction n generalizing ξ with
  | zero =>
    have h0 : mulXSchwartz 0 g = g := by ext x; simp [mulXSchwartz_apply]
    simp [h0]
  | succ n ih =>
    rw [iteratedDeriv_succ,
      show iteratedDeriv n (fun u : ℝ ↦ chirpletTransform f g t u lam) =
        fun u : ℝ ↦ (-2 * Real.pi * Complex.I) ^ n *
          chirpletTransform f (mulXSchwartz n g) t u lam from funext ih,
      deriv_const_mul_field, deriv_chirpletTransform_xi, mulXSchwartz_one_mulXSchwartz]
    ring

/-- Chirplet transform with window `x^n g(x)` expressed via `iteratedDeriv n` in `ξ`. -/
theorem chirpletTransform_mulXSchwartz_eq_iteratedDeriv (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ))
    (n : ℕ) (t ξ lam : ℝ) :
    chirpletTransform f (mulXSchwartz n g) t ξ lam =
      (-1 / (2 * Real.pi * Complex.I)) ^ n *
        iteratedDeriv n (fun u : ℝ ↦ chirpletTransform f g t u lam) ξ := by
  rw [iteratedDeriv_chirpletTransform_xi, ← mul_assoc, ← mul_pow]
  have h1 : (-1 / (2 * Real.pi * Complex.I) : ℂ) * (-2 * Real.pi * Complex.I) = 1 := by
    have hne := two_pi_I_ne_zero'
    field_simp [hne]
  rw [h1, one_pow, one_mul]

/-- Exact chirplet transform of a pure linear chirp with window `powGaussianWindow n hα`
(`arxiv.tex:647`). -/
theorem chirpletTransform_linearChirp_powGaussian {α : ℝ} (hα : 0 < α) (n : ℕ)
    (ξ₀ lam₀ t ξ lam : ℝ) :
    chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
      (powGaussianWindow n hα) t ξ lam =
    (-1 / (2 * Real.pi * Complex.I)) ^ n *
      iteratedDeriv n (fun u : ℝ ↦
        chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
          (gaussianWindow hα) t u lam) ξ := by
  rw [powGaussianWindow_def, chirpletTransform_mulXSchwartz_eq_iteratedDeriv]

/-! ### Hermite-type polynomials for repeated derivatives of complex Gaussians -/

/-- Hermite-type polynomial `H_n(c; X)` satisfying
`(d/dx)^n exp(c (x - a)^2) = H_n(c; x - a) exp(c (x - a)^2)`. -/
def hermiteExpPoly (c : ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | n + 1 => Polynomial.C (2 * c) * Polynomial.X * hermiteExpPoly c n +
      Polynomial.derivative (hermiteExpPoly c n)

/-- Base case `hermiteExpPoly c 0 = 1`. -/
@[simp]
theorem hermiteExpPoly_zero (c : ℂ) : hermiteExpPoly c 0 = 1 := by
  unfold hermiteExpPoly; rfl

/-- Recurrence relation for `hermiteExpPoly c (n + 1)`. -/
theorem hermiteExpPoly_succ (c : ℂ) (n : ℕ) :
    hermiteExpPoly c (n + 1) =
      Polynomial.C (2 * c) * Polynomial.X * hermiteExpPoly c n +
        Polynomial.derivative (hermiteExpPoly c n) := by
  conv_lhs => unfold hermiteExpPoly

/-- Polynomial derivative identity `(hermiteExpPoly c (n + 1))' = 2c(n + 1) hermiteExpPoly c n`.
-/
theorem hermiteExpPoly_derivative (c : ℂ) (n : ℕ) :
    Polynomial.derivative (hermiteExpPoly c (n + 1)) =
      Polynomial.C (2 * c * ((n + 1 : ℕ) : ℂ)) * hermiteExpPoly c n := by
  induction n with
  | zero =>
    simp only [hermiteExpPoly, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X, mul_one, derivative_one, add_zero, Nat.cast_one]
  | succ n ih =>
    rw [hermiteExpPoly_succ c (n + 1), derivative_add, derivative_mul, derivative_mul,
      derivative_C, zero_mul, zero_add, derivative_X, mul_one, ih, derivative_mul, derivative_C,
      zero_mul, zero_add]
    have hrec : Polynomial.C (2 * c) * Polynomial.X *
        (Polynomial.C (2 * c * ((n + 1 : ℕ) : ℂ)) * hermiteExpPoly c n) +
        Polynomial.C (2 * c * ((n + 1 : ℕ) : ℂ)) * Polynomial.derivative (hermiteExpPoly c n) =
        Polynomial.C (2 * c * ((n + 1 : ℕ) : ℂ)) * hermiteExpPoly c (n + 1) := by
      rw [hermiteExpPoly_succ c n]
      ring
    rw [add_assoc, hrec, ← add_mul, ← map_add]
    congr 2
    push_cast
    ring

/-- Two-step recurrence for the constant coefficient `(hermiteExpPoly c (n + 2)).coeff 0`. -/
theorem hermiteExpPoly_coeff_zero_succ_succ (c : ℂ) (n : ℕ) :
    (hermiteExpPoly c (n + 2)).coeff 0 =
      2 * c * ((n + 1 : ℕ) : ℂ) * (hermiteExpPoly c n).coeff 0 := by
  rw [hermiteExpPoly_succ c (n + 1), coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul_zero,
    mul_zero, zero_add, hermiteExpPoly_derivative, coeff_C_mul]

/-- Constant coefficient of `hermiteExpPoly c (2 * m + 1)` vanishes for all `m`. -/
theorem hermiteExpPoly_odd_coeff_zero (c : ℂ) (m : ℕ) :
    (hermiteExpPoly c (2 * m + 1)).coeff 0 = 0 := by
  induction m with
  | zero =>
    simp [hermiteExpPoly]
  | succ m ih =>
    have hidx : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [hidx, hermiteExpPoly_coeff_zero_succ_succ, ih, mul_zero]

/-- Closed product formula for the constant coefficient `(hermiteExpPoly c (2 * m)).coeff 0`. -/
theorem hermiteExpPoly_even_coeff_zero (c : ℂ) (m : ℕ) :
    (hermiteExpPoly c (2 * m)).coeff 0 =
      (∏ k ∈ Finset.range m, (2 * ((2 * k + 1 : ℕ) : ℂ))) * c ^ m := by
  induction m with
  | zero =>
    simp [hermiteExpPoly]
  | succ m ih =>
    have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [hidx, hermiteExpPoly_coeff_zero_succ_succ, ih, Finset.prod_range_succ, pow_succ]
    ring

/-- Linear coefficient of `hermiteExpPoly c (2 * m + 1)`. -/
theorem hermiteExpPoly_odd_coeff_one (c : ℂ) (m : ℕ) :
    (hermiteExpPoly c (2 * m + 1)).coeff 1 =
      2 * c * ((2 * m + 1 : ℕ) : ℂ) * (hermiteExpPoly c (2 * m)).coeff 0 := by
  have h1 : (hermiteExpPoly c (2 * m + 1)).coeff 1 =
      (Polynomial.derivative (hermiteExpPoly c (2 * m + 1))).coeff 0 := by
    rw [coeff_derivative]
    simp
  rw [h1, hermiteExpPoly_derivative, coeff_C_mul]

private lemma iteratedDeriv_cexp_quad_aux (c : ℂ) (a : ℝ) (n : ℕ) (u : ℝ) :
    iteratedDeriv n (fun x : ℝ ↦ Complex.exp (c * ((x - a : ℝ) : ℂ) ^ 2)) u =
      (hermiteExpPoly c n).eval ((u - a : ℝ) : ℂ) *
        Complex.exp (c * ((u - a : ℝ) : ℂ) ^ 2) := by
  induction n generalizing u with
  | zero =>
    simp [hermiteExpPoly]
  | succ n ih =>
    rw [iteratedDeriv_succ,
      show iteratedDeriv n (fun x : ℝ ↦ Complex.exp (c * ((x - a : ℝ) : ℂ) ^ 2)) =
        fun x : ℝ ↦ (hermiteExpPoly c n).eval ((x - a : ℝ) : ℂ) *
          Complex.exp (c * ((x - a : ℝ) : ℂ) ^ 2) from funext ih]
    have hx : HasDerivAt (fun x : ℝ ↦ ((x - a : ℝ) : ℂ)) 1 u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).sub_const (a : ℂ)
    have hP := (Polynomial.hasDerivAt (hermiteExpPoly c n) ((u - a : ℝ) : ℂ)).scomp u hx
    have hE := ((hx.fun_pow 2).const_mul c).cexp
    have hprod := (hP.fun_mul hE).deriv
    dsimp only [Function.comp_def] at hprod
    rw [hprod]
    simp only [hermiteExpPoly, eval_add, eval_mul, eval_C, eval_X, smul_eq_mul, Nat.cast_ofNat]
    ring

/-- Exact formula for the `n`-th derivative of a shifted complex Gaussian `exp(c (x - a)^2)`. -/
theorem iteratedDeriv_cexp_quad (c : ℂ) (a : ℝ) (n : ℕ) (u : ℝ) :
    iteratedDeriv n (fun x : ℝ ↦ Complex.exp (c * ((x - a : ℝ) : ℂ) ^ 2)) u =
      (hermiteExpPoly c n).eval ((u - a : ℝ) : ℂ) *
        Complex.exp (c * ((u - a : ℝ) : ℂ) ^ 2) :=
  iteratedDeriv_cexp_quad_aux c a n u

/-! ### Exact single-chirp evaluations and time derivatives at the IF line -/

/-- Complex chirp-rate parameter `z_j = α + i (λ - λ_j)` (`arxiv.tex:639`). -/
def chirpParam (α lam lam₀ : ℝ) : ℂ :=
  (α : ℂ) + Complex.I * (lam - lam₀)

/-- Definitional equation for `chirpParam`. -/
theorem chirpParam_def (α lam lam₀ : ℝ) :
    chirpParam α lam lam₀ = (α : ℂ) + Complex.I * (lam - lam₀) := by
  rw [chirpParam]

/-- Real part of `chirpParam`. -/
@[simp]
theorem chirpParam_re (α lam lam₀ : ℝ) : (chirpParam α lam lam₀).re = α := by
  simp [chirpParam]

/-- Imaginary part of `chirpParam`. -/
@[simp]
theorem chirpParam_im (α lam lam₀ : ℝ) : (chirpParam α lam lam₀).im = lam - lam₀ := by
  simp [chirpParam]

/-- Nonvanishing of `chirpParam` whenever `0 < α`. -/
theorem chirpParam_ne_zero {α : ℝ} (hα : 0 < α) (lam lam₀ : ℝ) :
    chirpParam α lam lam₀ ≠ 0 := by
  intro hz
  have hre : (chirpParam α lam lam₀).re = α := chirpParam_re α lam lam₀
  rw [hz, Complex.zero_re] at hre
  linarith

/-- Euclidean modulus of `chirpParam`. -/
theorem norm_chirpParam {α : ℝ} (hα : 0 < α) (lam lam₀ : ℝ) :
    ‖chirpParam α lam lam₀‖ = (α ^ 2 + (lam - lam₀) ^ 2) ^ (1 / 2 : ℝ) := by
  have hsum_pos : 0 < α ^ 2 + (lam - lam₀) ^ 2 := by positivity
  have hnormSq : Complex.normSq (chirpParam α lam lam₀) = α ^ 2 + (lam - lam₀) ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [chirpParam_re, chirpParam_im]
    ring
  have hsq : ‖chirpParam α lam lam₀‖ ^ 2 = α ^ 2 + (lam - lam₀) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hnormSq]
  rw [← hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

/-- Pre-exponential Gaussian chirplet factor at `(s, ξ₀ + λ₀ s, λ)` (`arxiv.tex:639`). -/
def chirpPrefactor (α ξ₀ lam₀ s lam : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ξ₀ * s + Real.pi * Complex.I * lam₀ * s ^ 2) *
    (Real.pi / (Real.pi * chirpParam α lam lam₀)) ^ (1 / 2 : ℂ)

/-- Definitional equation for `chirpPrefactor`. -/
theorem chirpPrefactor_def (α ξ₀ lam₀ s lam : ℝ) :
    chirpPrefactor α ξ₀ lam₀ s lam =
      Complex.exp (2 * Real.pi * Complex.I * ξ₀ * s + Real.pi * Complex.I * lam₀ * s ^ 2) *
        (Real.pi / (Real.pi * chirpParam α lam lam₀)) ^ (1 / 2 : ℂ) := by
  rw [chirpPrefactor]

/-- Modulus of `chirpPrefactor` when `0 < α`. -/
theorem norm_chirpPrefactor {α : ℝ} (hα : 0 < α) (ξ₀ lam₀ s lam : ℝ) :
    ‖chirpPrefactor α ξ₀ lam₀ s lam‖ = (α ^ 2 + (lam - lam₀) ^ 2) ^ (-(1 / 4 : ℝ)) := by
  have hct := norm_chirpletTransform_linearChirp_gaussian hα ξ₀ lam₀ s (ξ₀ + lam₀ * s) lam
  rw [chirpletTransform_linearChirp_gaussian hα] at hct
  have hzero : ((ξ₀ + lam₀ * s - ξ₀ - lam₀ * s : ℝ) : ℂ) = 0 := by
    push_cast; ring
  have hzero_r : ξ₀ + lam₀ * s - ξ₀ - lam₀ * s = 0 := by ring
  rw [hzero, zero_pow (by norm_num), mul_zero, zero_div, Complex.exp_zero, mul_one] at hct
  rw [hzero_r, zero_pow (by norm_num), mul_zero, zero_div, Real.exp_zero, mul_one] at hct
  simpa [chirpPrefactor, chirpParam] using hct

/-- Nonvanishing of `chirpPrefactor` whenever `0 < α`. -/
theorem chirpPrefactor_ne_zero {α : ℝ} (hα : 0 < α) (ξ₀ lam₀ s lam : ℝ) :
    chirpPrefactor α ξ₀ lam₀ s lam ≠ 0 := by
  intro hz
  have hnorm := norm_chirpPrefactor hα ξ₀ lam₀ s lam
  rw [hz, norm_zero] at hnorm
  have hpos : 0 < (α ^ 2 + (lam - lam₀) ^ 2) ^ (-(1 / 4 : ℝ)) := by positivity
  linarith

/-- Closed-form expression for the chirplet transform of a pure linear chirp with window
`powGaussianWindow n hα` (`arxiv.tex:648`). -/
theorem chirpletTransform_linearChirp_powGaussian_closed {α : ℝ} (hα : 0 < α) (n : ℕ)
    (ξ₀ lam₀ s u lam : ℝ) :
    chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
      (powGaussianWindow n hα) s u lam =
    (-1 / (2 * Real.pi * Complex.I)) ^ n * chirpPrefactor α ξ₀ lam₀ s lam *
      (hermiteExpPoly (-Real.pi / chirpParam α lam lam₀) n).eval
        ((u - (ξ₀ + lam₀ * s) : ℝ) : ℂ) *
      Complex.exp ((-Real.pi / chirpParam α lam lam₀) *
        ((u - (ξ₀ + lam₀ * s) : ℝ) : ℂ) ^ 2) := by
  rw [chirpletTransform_linearChirp_powGaussian]
  have hfun : (fun v : ℝ ↦
      chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
        (gaussianWindow hα) s v lam) =
      fun v : ℝ ↦ chirpPrefactor α ξ₀ lam₀ s lam *
        Complex.exp ((-Real.pi / chirpParam α lam lam₀) *
          ((v - (ξ₀ + lam₀ * s) : ℝ) : ℂ) ^ 2) := by
    ext v
    rw [chirpletTransform_linearChirp_gaussian hα]
    dsimp only [chirpPrefactor, chirpParam]
    congr 2
    push_cast
    ring
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_cexp_quad]
  ring

/-- Mode coefficient `B_j(t₀, ξ̄, λ)` at the instantaneous-frequency line `ξ̄ = ξ₀ + λ₀ t₀` for
even-order Gaussian window `g(x) = x^{2m} exp(-π α x²)` (`arxiv.tex:657`). -/
def evenModeCoeff (α : ℝ) (m : ℕ) (ξ₀ lam₀ t₀ lam : ℝ) : ℂ :=
  (-1 / (2 * Real.pi * Complex.I)) ^ (2 * m) * chirpPrefactor α ξ₀ lam₀ t₀ lam *
    (hermiteExpPoly (-Real.pi / chirpParam α lam lam₀) (2 * m)).coeff 0

/-- Definitional equation for `evenModeCoeff`. -/
theorem evenModeCoeff_def (α : ℝ) (m : ℕ) (ξ₀ lam₀ t₀ lam : ℝ) :
    evenModeCoeff α m ξ₀ lam₀ t₀ lam =
      (-1 / (2 * Real.pi * Complex.I)) ^ (2 * m) * chirpPrefactor α ξ₀ lam₀ t₀ lam *
        (hermiteExpPoly (-Real.pi / chirpParam α lam lam₀) (2 * m)).coeff 0 := by
  rw [evenModeCoeff]

/-- Exact modulus of `evenModeCoeff` when `0 < α`. -/
theorem norm_evenModeCoeff {α : ℝ} (hα : 0 < α) (m : ℕ) (ξ₀ lam₀ t₀ lam : ℝ) :
    ‖evenModeCoeff α m ξ₀ lam₀ t₀ lam‖ =
      (2 * Real.pi) ^ (-(2 * (m : ℝ))) *
        ‖∏ k ∈ Finset.range m, (2 * ((2 * k + 1 : ℕ) : ℂ))‖ * Real.pi ^ m *
        (α ^ 2 + (lam - lam₀) ^ 2) ^ (-((2 * (m : ℝ) + 1) / 4)) := by
  dsimp only [evenModeCoeff]
  rw [norm_mul, norm_mul, norm_pow, norm_chirpPrefactor hα, hermiteExpPoly_even_coeff_zero,
    norm_mul, norm_pow]
  set d : ℝ := α ^ 2 + (lam - lam₀) ^ 2
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have h1 : ‖(-1 / (2 * Real.pi * Complex.I) : ℂ)‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_div, norm_neg, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, one_div]
  have h2 : ‖(-Real.pi / chirpParam α lam lam₀ : ℂ)‖ = Real.pi * d ^ (-(1 / 2 : ℝ)) := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      norm_chirpParam hα, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_mul hd_pos.le]
    congr 2; norm_num
  rw [h1, h2, mul_pow, ← Real.rpow_natCast ((2 * Real.pi)⁻¹),
    ← Real.rpow_neg_one (2 * Real.pi), ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast (d ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul hd_pos.le]
  have hexp1 : (-1 : ℝ) * ((2 * m : ℕ) : ℝ) = -(2 * (m : ℝ)) := by push_cast; ring
  have hbase : d ^ (-(1 / 4 : ℝ)) * d ^ (-(1 / 2 : ℝ) * (m : ℝ)) =
      d ^ (-((2 * (m : ℝ) + 1) / 4)) := by
    rw [← Real.rpow_add hd_pos]; congr 1; ring
  rw [hexp1, ← hbase]
  ring

/-- Nonvanishing of `evenModeCoeff` whenever `0 < α`. -/
theorem evenModeCoeff_ne_zero {α : ℝ} (hα : 0 < α) (m : ℕ) (ξ₀ lam₀ t₀ lam : ℝ) :
    evenModeCoeff α m ξ₀ lam₀ t₀ lam ≠ 0 := by
  intro hz
  have hnorm := norm_evenModeCoeff hα m ξ₀ lam₀ t₀ lam
  rw [hz, norm_zero] at hnorm
  have hprod_ne : (∏ k ∈ Finset.range m, (2 * ((2 * k + 1 : ℕ) : ℂ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ mul_ne_zero (by norm_num) ?_
    exact Nat.cast_ne_zero.mpr (by omega)
  have hp1 : 0 < (2 * Real.pi) ^ (-(2 * (m : ℝ))) := by positivity
  have hp2 : 0 < ‖∏ k ∈ Finset.range m, (2 * ((2 * k + 1 : ℕ) : ℂ))‖ :=
    norm_pos_iff.mpr hprod_ne
  have hp3 : 0 < Real.pi ^ m := by positivity
  have hp4 : 0 < (α ^ 2 + (lam - lam₀) ^ 2) ^ (-((2 * (m : ℝ) + 1) / 4)) := by positivity
  have hpos : 0 < (2 * Real.pi) ^ (-(2 * (m : ℝ))) *
      ‖∏ k ∈ Finset.range m, (2 * ((2 * k + 1 : ℕ) : ℂ))‖ * Real.pi ^ m *
      (α ^ 2 + (lam - lam₀) ^ 2) ^ (-((2 * (m : ℝ) + 1) / 4)) := by positivity
  linarith

/-- Chirplet transform of a pure linear chirp with even-order Gaussian window at the IF line. -/
theorem chirpletTransform_linearChirp_evenPowGaussian_at_if {α : ℝ} (hα : 0 < α)
    (m : ℕ) (ξ₀ lam₀ t₀ lam : ℝ) :
    chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
      (evenPowGaussianWindow m hα) t₀ (ξ₀ + lam₀ * t₀) lam =
    evenModeCoeff α m ξ₀ lam₀ t₀ lam := by
  rw [evenPowGaussianWindow_eq_powGaussianWindow,
    chirpletTransform_linearChirp_powGaussian_closed hα]
  have hzero : ((ξ₀ + lam₀ * t₀ - (ξ₀ + lam₀ * t₀) : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [hzero, ← Polynomial.coeff_zero_eq_eval_zero, zero_pow (by norm_num), mul_zero,
    Complex.exp_zero, mul_one]
  rfl

private lemma chirpletTransform_linearChirp_mulX_evenPowGaussian_at_if {α : ℝ} (hα : 0 < α)
    (m : ℕ) (ξ₀ lam₀ t₀ lam : ℝ) :
    chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
      (mulXSchwartz 1 (evenPowGaussianWindow m hα)) t₀ (ξ₀ + lam₀ * t₀) lam = 0 := by
  rw [mulXSchwartz_one_evenPowGaussianWindow,
    chirpletTransform_linearChirp_powGaussian_closed hα]
  have hzero : ((ξ₀ + lam₀ * t₀ - (ξ₀ + lam₀ * t₀) : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [hzero, ← Polynomial.coeff_zero_eq_eval_zero, hermiteExpPoly_odd_coeff_zero, mul_zero,
    zero_mul]

private lemma deriv_t_chirpletTransform_linearChirp_evenPowGaussian_at_if {α : ℝ} (hα : 0 < α)
    (m : ℕ) (ξ₀ lam₀ t₀ lam : ℝ) :
    deriv (fun s : ℝ ↦
      chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
        (evenPowGaussianWindow m hα) s (ξ₀ + lam₀ * t₀) lam) t₀ =
    2 * Real.pi * Complex.I * ((ξ₀ + lam₀ * t₀ : ℝ) : ℂ) *
      evenModeCoeff α m ξ₀ lam₀ t₀ lam := by
  rw [(hasDerivAt_chirpletTransform_linearChirp_t (evenPowGaussianWindow m hα)
      ξ₀ lam₀ t₀ (ξ₀ + lam₀ * t₀) lam).deriv,
    chirpletTransform_linearChirp_evenPowGaussian_at_if hα,
    chirpletTransform_linearChirp_mulX_evenPowGaussian_at_if hα]
  push_cast
  ring

private lemma deriv_t_chirpletTransform_linearChirp_mulX_evenPowGaussian_at_if {α : ℝ}
    (hα : 0 < α) (m : ℕ) (ξ₀ lam₀ t₀ lam : ℝ) :
    deriv (fun s : ℝ ↦
      chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
        (mulXSchwartz 1 (evenPowGaussianWindow m hα)) s (ξ₀ + lam₀ * t₀) lam) t₀ =
    ((2 * (m : ℂ) + 1) * Complex.I * lam₀ / chirpParam α lam lam₀) *
      evenModeCoeff α m ξ₀ lam₀ t₀ lam := by
  let c : ℂ := -Real.pi / chirpParam α lam lam₀
  let P : Polynomial ℂ := hermiteExpPoly c (2 * m + 1)
  let δ : ℝ → ℂ := fun s ↦ (((ξ₀ + lam₀ * t₀) - (ξ₀ + lam₀ * s) : ℝ) : ℂ)
  let A : ℝ → ℂ := fun s ↦ (-1 / (2 * Real.pi * Complex.I)) ^ (2 * m + 1) *
    chirpPrefactor α ξ₀ lam₀ s lam * Complex.exp (c * δ s ^ 2)
  have hfun : (fun s : ℝ ↦
      chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
        (mulXSchwartz 1 (evenPowGaussianWindow m hα)) s (ξ₀ + lam₀ * t₀) lam) =
      fun s : ℝ ↦ A s * P.eval (δ s) := by
    ext s
    rw [mulXSchwartz_one_evenPowGaussianWindow,
      chirpletTransform_linearChirp_powGaussian_closed hα]
    dsimp only [A, P, c, δ]
    ring
  rw [hfun]
  have hδ : HasDerivAt δ (-lam₀) t₀ := by
    have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t₀ := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ ((ξ₀ + lam₀ * t₀ : ℝ) : ℂ) -
        (((ξ₀ : ℝ) : ℂ) + ((lam₀ : ℝ) : ℂ) * (s : ℂ))) (0 - (lam₀ : ℂ) * 1) t₀ :=
      (hasDerivAt_const t₀ (((ξ₀ + lam₀ * t₀ : ℝ) : ℂ))).sub
        ((hs.const_mul (lam₀ : ℂ)).const_add (ξ₀ : ℂ))
    convert hlin using 1
    · ext s; dsimp only [δ]; push_cast; ring
    · ring
  have hA_diff : DifferentiableAt ℝ A t₀ := by
    have hs : DifferentiableAt ℝ (fun s : ℝ ↦ (s : ℂ)) t₀ := Complex.ofRealCLM.differentiableAt
    have hpre : DifferentiableAt ℝ (fun s : ℝ ↦ chirpPrefactor α ξ₀ lam₀ s lam) t₀ := by
      unfold chirpPrefactor
      exact ((differentiableAt_const _ |>.mul hs |>.add
        (differentiableAt_const _ |>.mul (hs.pow 2))).cexp).mul (differentiableAt_const _)
    exact ((differentiableAt_const _).mul hpre).mul
      ((differentiableAt_const c).mul (hδ.differentiableAt.pow 2)).cexp
  have hP : HasDerivAt (fun s : ℝ ↦ P.eval (δ s))
      ((-lam₀ : ℂ) • (Polynomial.derivative P).eval (δ t₀)) t₀ :=
    (Polynomial.hasDerivAt P (δ t₀)).scomp t₀ hδ
  rw [(hA_diff.hasDerivAt.fun_mul hP).deriv, smul_eq_mul]
  have hδ0 : δ t₀ = 0 := by dsimp only [δ]; push_cast; ring
  rw [hδ0, ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero]
  have hP0 : P.coeff 0 = 0 := hermiteExpPoly_odd_coeff_zero c m
  have hP'0 : (Polynomial.derivative P).coeff 0 =
      2 * c * ((2 * m + 1 : ℕ) : ℂ) * (hermiteExpPoly c (2 * m)).coeff 0 := by
    rw [← hermiteExpPoly_odd_coeff_one c m]
    simp [P, Polynomial.coeff_derivative]
  rw [hP0, hP'0, mul_zero, zero_add]
  dsimp only [A, evenModeCoeff, c]
  rw [hδ0, zero_pow (by norm_num), mul_zero, Complex.exp_zero, mul_one, pow_succ]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2piI := two_pi_I_ne_zero'
  have hz := chirpParam_ne_zero hα lam lam₀
  have halg : (-1 / (2 * Real.pi * Complex.I) : ℂ) *
      (2 * (-Real.pi / chirpParam α lam lam₀) * ((2 * m + 1 : ℕ) : ℂ) * (-lam₀)) =
      (2 * (m : ℂ) + 1) * Complex.I * lam₀ / chirpParam α lam lam₀ := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hpi, h2piI, hz]
    push_cast
    linear_combination -((2 * (m : ℂ) + 1) * (lam₀ : ℂ)) * hI2
  calc (-1 / (2 * Real.pi * Complex.I)) ^ (2 * m) * (-1 / (2 * Real.pi * Complex.I)) *
        chirpPrefactor α ξ₀ lam₀ t₀ lam *
        (-lam₀ *
          (2 * (-Real.pi / chirpParam α lam lam₀) * ((2 * m + 1 : ℕ) : ℂ) *
            (hermiteExpPoly (-Real.pi / chirpParam α lam lam₀) (2 * m)).coeff 0))
      = ((-1 / (2 * Real.pi * Complex.I)) *
          (2 * (-Real.pi / chirpParam α lam lam₀) * ((2 * m + 1 : ℕ) : ℂ) * -lam₀)) *
        ((-1 / (2 * Real.pi * Complex.I)) ^ (2 * m) * chirpPrefactor α ξ₀ lam₀ t₀ lam *
          (hermiteExpPoly (-Real.pi / chirpParam α lam lam₀) (2 * m)).coeff 0) := by ring
    _ = _ := by rw [halg]

private lemma iteratedDeriv_two_t_chirpletTransform_linearChirp_evenPowGaussian_at_if
    {α : ℝ} (hα : 0 < α) (m : ℕ) (ξ₀ lam₀ t₀ lam : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦
      chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
        (evenPowGaussianWindow m hα) s (ξ₀ + lam₀ * t₀) lam) t₀ =
    ((2 * Real.pi * Complex.I * ((ξ₀ + lam₀ * t₀ : ℝ) : ℂ)) ^ 2 +
      2 * Real.pi * Complex.I * lam₀ *
        (1 + (2 * (m : ℂ) + 1) * Complex.I * lam₀ / chirpParam α lam lam₀)) *
      evenModeCoeff α m ξ₀ lam₀ t₀ lam := by
  let g := evenPowGaussianWindow m hα
  let f₀ := (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
  let ξ_bar := ξ₀ + lam₀ * t₀
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  have hfun : deriv (fun r : ℝ ↦ chirpletTransform f₀ g r ξ_bar lam) =
      fun s : ℝ ↦ (2 * Real.pi * Complex.I * ξ₀ + 2 * Real.pi * Complex.I * lam₀ * s) *
        chirpletTransform f₀ g s ξ_bar lam +
        2 * Real.pi * Complex.I * lam₀ * chirpletTransform f₀ (mulXSchwartz 1 g) s ξ_bar lam := by
    ext s
    exact (hasDerivAt_chirpletTransform_linearChirp_t g ξ₀ lam₀ s ξ_bar lam).deriv
  rw [hfun]
  have hd_lin : HasDerivAt
      (fun s : ℝ ↦ 2 * Real.pi * Complex.I * ξ₀ + 2 * Real.pi * Complex.I * lam₀ * (s : ℂ))
      (2 * Real.pi * Complex.I * lam₀) t₀ := by
    have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t₀ := Complex.ofRealCLM.hasDerivAt
    convert (hs.const_mul (2 * Real.pi * Complex.I * lam₀)).const_add
      (2 * Real.pi * Complex.I * ξ₀) using 1
    ring
  have hd1 := hd_lin.fun_mul (hasDerivAt_chirpletTransform_t f₀ g t₀ ξ_bar lam)
  have hd2 := (hasDerivAt_chirpletTransform_t f₀ (mulXSchwartz 1 g) t₀ ξ_bar lam).const_mul
    (2 * Real.pi * Complex.I * lam₀)
  rw [(hd1.fun_add hd2).deriv, ← deriv_chirpletTransform_t f₀ g t₀ ξ_bar lam,
    ← deriv_chirpletTransform_t f₀ (mulXSchwartz 1 g) t₀ ξ_bar lam]
  rw [chirpletTransform_linearChirp_evenPowGaussian_at_if hα,
    deriv_t_chirpletTransform_linearChirp_evenPowGaussian_at_if hα,
    deriv_t_chirpletTransform_linearChirp_mulX_evenPowGaussian_at_if hα]
  push_cast
  ring

/-! ### Exact two-component crossover reassignment identity -/

/-- Exact complex cross-term weight `w = U₂ / U₁` governing the chirp-rate reassignment deviation
at an instantaneous-frequency crossover (`arxiv.tex:724`). -/
def crossoverWeight {α : ℝ} (_hα : 0 < α) (m : ℕ) (ξ₁ lam₁ ξ₂ lam₂ t₀ lam : ℝ) : ℂ :=
  (evenModeCoeff α m ξ₂ lam₂ t₀ lam / evenModeCoeff α m ξ₁ lam₁ t₀ lam) *
    (((α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₂)) / chirpParam α lam lam₂) /
    (((α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)) / chirpParam α lam lam₁)

/-- Definitional equation for `crossoverWeight`. -/
theorem crossoverWeight_def {α : ℝ} (hα : 0 < α) (m : ℕ) (ξ₁ lam₁ ξ₂ lam₂ t₀ lam : ℝ) :
    crossoverWeight hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam =
      (evenModeCoeff α m ξ₂ lam₂ t₀ lam / evenModeCoeff α m ξ₁ lam₁ t₀ lam) *
        (((α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₂)) / chirpParam α lam lam₂) /
        (((α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)) / chirpParam α lam lam₁) := by
  rw [crossoverWeight]

/-- Nonvanishing of `α + i y` in `ℂ` whenever `0 < α`. -/
theorem norm_α_add_I_mul_ne_zero {α : ℝ} (hα : 0 < α) (y : ℝ) :
    ((α : ℂ) + Complex.I * (y : ℂ)) ≠ 0 := by
  intro hz
  have hre : ((α : ℂ) + Complex.I * (y : ℂ)).re = α := by simp
  rw [hz, Complex.zero_re] at hre
  linarith

/-- Exact modulus of `crossoverWeight` (`arxiv.tex:729`). -/
theorem norm_crossoverWeight {α : ℝ} (hα : 0 < α) (m : ℕ) (ξ₁ lam₁ ξ₂ lam₂ t₀ lam : ℝ) :
    ‖crossoverWeight hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam‖ =
      ((α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2)) ^ ((2 * (m : ℝ) + 3) / 4) *
        (‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₂)‖ /
          ‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)‖) := by
  rw [crossoverWeight_def, norm_div, norm_mul, norm_div, norm_div, norm_div,
    norm_evenModeCoeff hα m ξ₂ lam₂ t₀ lam, norm_evenModeCoeff hα m ξ₁ lam₁ t₀ lam,
    norm_chirpParam hα lam lam₂, norm_chirpParam hα lam lam₁]
  set d₁ : ℝ := α ^ 2 + (lam - lam₁) ^ 2
  set d₂ : ℝ := α ^ 2 + (lam - lam₂) ^ 2
  have h1_pos : 0 < d₁ := by dsimp only [d₁]; positivity
  have h2_pos : 0 < d₂ := by dsimp only [d₂]; positivity
  have hprod_ne : (∏ k ∈ Finset.range m, (2 * ((2 * k + 1 : ℕ) : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦
      mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  have hc_pos : 0 < (2 * Real.pi) ^ (-(2 * (m : ℝ))) *
      ‖∏ k ∈ Finset.range m, (2 * ((2 * k + 1 : ℕ) : ℂ))‖ * Real.pi ^ m := by
    have : 0 < ‖∏ k ∈ Finset.range m, (2 * ((2 * k + 1 : ℕ) : ℂ))‖ := norm_pos_iff.mpr hprod_ne
    positivity
  rw [mul_div_mul_left _ _ hc_pos.ne']
  have hratio1 : d₂ ^ (-((2 * (m : ℝ) + 1) / 4)) / d₁ ^ (-((2 * (m : ℝ) + 1) / 4)) =
      (d₁ / d₂) ^ ((2 * (m : ℝ) + 1) / 4) := by
    rw [Real.rpow_neg h2_pos.le, Real.rpow_neg h1_pos.le, inv_div_inv,
      Real.div_rpow h1_pos.le h2_pos.le]
  have hratio2 : d₁ ^ (1 / 2 : ℝ) / d₂ ^ (1 / 2 : ℝ) = (d₁ / d₂) ^ (1 / 2 : ℝ) :=
    (Real.div_rpow h1_pos.le h2_pos.le (1 / 2 : ℝ)).symm
  have hn1 : ‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)‖ ≠ 0 := by
    refine norm_ne_zero_iff.mpr ?_
    exact_mod_cast norm_α_add_I_mul_ne_zero hα (lam + 2 * (m : ℝ) * lam₁)
  have hp1 : d₁ ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  have hp2 : d₂ ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  calc d₂ ^ (-((2 * (m : ℝ) + 1) / 4)) / d₁ ^ (-((2 * (m : ℝ) + 1) / 4)) *
        (‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₂)‖ / d₂ ^ (1 / 2 : ℝ)) /
      (‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)‖ / d₁ ^ (1 / 2 : ℝ))
      = ((d₂ ^ (-((2 * (m : ℝ) + 1) / 4)) / d₁ ^ (-((2 * (m : ℝ) + 1) / 4))) *
          (d₁ ^ (1 / 2 : ℝ) / d₂ ^ (1 / 2 : ℝ))) *
        (‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₂)‖ /
          ‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)‖) := by
        field_simp [hp1, hp2, hn1]
    _ = ((d₁ / d₂) ^ ((2 * (m : ℝ) + 1) / 4) * (d₁ / d₂) ^ (1 / 2 : ℝ)) *
          (‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₂)‖ /
            ‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)‖) := by
        rw [hratio1, hratio2]
    _ = (d₁ / d₂) ^ ((2 * (m : ℝ) + 3) / 4) *
          (‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₂)‖ /
            ‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)‖) := by
        rw [← Real.rpow_add (by positivity)]; congr 2; ring

/-- Simplified modulus of `crossoverWeight` at order `m = 0` (`n = 0`, standard Gaussian window). -/
theorem norm_crossoverWeight_zero {α : ℝ} (hα : 0 < α) (ξ₁ lam₁ ξ₂ lam₂ t₀ lam : ℝ) :
    ‖crossoverWeight hα 0 ξ₁ lam₁ ξ₂ lam₂ t₀ lam‖ =
      ((α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2)) ^ (3 / 4 : ℝ) := by
  rw [norm_crossoverWeight hα 0]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  have hn : ‖(α : ℂ) + Complex.I * (lam : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (norm_α_add_I_mul_ne_zero hα lam)
  rw [div_self hn, mul_one]
  norm_num

private lemma two_chirp_sctDenomM2_and_numer_eq {α : ℝ} (hα : 0 < α) (m : ℕ)
    (ξ₁ lam₁ ξ₂ lam₂ t₀ lam : ℝ) (hξ : ξ₁ + lam₁ * t₀ = ξ₂ + lam₂ * t₀) :
    let f : 𝓢'(ℝ, ℂ) := (hasTemperateGrowth_linearChirp ξ₁ lam₁).toTemperedDistribution +
      (hasTemperateGrowth_linearChirp ξ₂ lam₂).toTemperedDistribution
    let g : 𝓢(ℝ, ℂ) := evenPowGaussianWindow m hα
    let ξ_bar : ℝ := ξ₁ + lam₁ * t₀
    let B₁ : ℂ := evenModeCoeff α m ξ₁ lam₁ t₀ lam
    let B₂ : ℂ := evenModeCoeff α m ξ₂ lam₂ t₀ lam
    let U₁ : ℂ := 2 * Real.pi * Complex.I *
      (((α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)) / chirpParam α lam lam₁) * B₁
    let U₂ : ℂ := 2 * Real.pi * Complex.I *
      (((α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₂)) / chirpParam α lam lam₂) * B₂
    chirpletTransform f g t₀ ξ_bar lam = B₁ + B₂ ∧
      sctDenomM2 f g t₀ ξ_bar lam = (B₁ + B₂) * (U₁ + U₂) ∧
      chirpRateReassign f g t₀ ξ_bar lam =
        (((B₁ + B₂) * (lam₁ * U₁ + lam₂ * U₂)) / ((B₁ + B₂) * (U₁ + U₂))).re := by
  intro f g ξ_bar B₁ B₂ U₁ U₂
  let f₁ := (hasTemperateGrowth_linearChirp ξ₁ lam₁).toTemperedDistribution
  let f₂ := (hasTemperateGrowth_linearChirp ξ₂ lam₂).toTemperedDistribution
  have hadd_fn : ∀ (w₀ : 𝓢(ℝ, ℂ)),
      (fun s : ℝ ↦ chirpletTransform f w₀ s ξ_bar lam) =
        (fun s : ℝ ↦ chirpletTransform f₁ w₀ s ξ_bar lam) +
          (fun s : ℝ ↦ chirpletTransform f₂ w₀ s ξ_bar lam) := fun w₀ ↦ by
    ext s; exact chirpletTransform_add f₁ f₂ w₀ s ξ_bar lam
  have hT_g : chirpletTransform f g t₀ ξ_bar lam = B₁ + B₂ := by
    dsimp only [f, g, ξ_bar, B₁, B₂]
    rw [chirpletTransform_add, chirpletTransform_linearChirp_evenPowGaussian_at_if hα, hξ,
      chirpletTransform_linearChirp_evenPowGaussian_at_if hα]
  have hT_xg : chirpletTransform f (mulXSchwartz 1 g) t₀ ξ_bar lam = 0 := by
    dsimp only [f, g, ξ_bar]
    rw [chirpletTransform_add, chirpletTransform_linearChirp_mulX_evenPowGaussian_at_if hα, hξ,
      chirpletTransform_linearChirp_mulX_evenPowGaussian_at_if hα, add_zero]
  have hdt_g : deriv (fun s : ℝ ↦ chirpletTransform f g s ξ_bar lam) t₀ =
      2 * Real.pi * Complex.I * (ξ_bar : ℂ) * (B₁ + B₂) := by
    rw [hadd_fn g, deriv_add (hasDerivAt_chirpletTransform_t f₁ g t₀ ξ_bar lam).differentiableAt
      (hasDerivAt_chirpletTransform_t f₂ g t₀ ξ_bar lam).differentiableAt]
    dsimp only [f₁, f₂, g, ξ_bar, B₁, B₂]
    rw [deriv_t_chirpletTransform_linearChirp_evenPowGaussian_at_if hα, hξ,
      deriv_t_chirpletTransform_linearChirp_evenPowGaussian_at_if hα]
    ring
  let K₁ : ℂ := ((2 * (m : ℂ) + 1) * Complex.I * lam₁ / chirpParam α lam lam₁) * B₁
  let K₂ : ℂ := ((2 * (m : ℂ) + 1) * Complex.I * lam₂ / chirpParam α lam lam₂) * B₂
  have hdt_xg : deriv (fun s : ℝ ↦ chirpletTransform f (mulXSchwartz 1 g) s ξ_bar lam) t₀ =
      K₁ + K₂ := by
    rw [hadd_fn (mulXSchwartz 1 g), deriv_add
      (hasDerivAt_chirpletTransform_t f₁ (mulXSchwartz 1 g) t₀ ξ_bar lam).differentiableAt
      (hasDerivAt_chirpletTransform_t f₂ (mulXSchwartz 1 g) t₀ ξ_bar lam).differentiableAt]
    dsimp only [f₁, f₂, g, ξ_bar, K₁, K₂, B₁, B₂]
    rw [deriv_t_chirpletTransform_linearChirp_mulX_evenPowGaussian_at_if hα, hξ,
      deriv_t_chirpletTransform_linearChirp_mulX_evenPowGaussian_at_if hα]
  have hdtt_g : iteratedDeriv 2 (fun s : ℝ ↦ chirpletTransform f g s ξ_bar lam) t₀ =
      (2 * Real.pi * Complex.I * (ξ_bar : ℂ)) ^ 2 * (B₁ + B₂) +
        2 * Real.pi * Complex.I * lam₁ * (B₁ + K₁) +
        2 * Real.pi * Complex.I * lam₂ * (B₂ + K₂) := by
    have hfun2 : deriv (fun s : ℝ ↦ chirpletTransform f g s ξ_bar lam) =
        (fun s : ℝ ↦ deriv (fun r : ℝ ↦ chirpletTransform f₁ g r ξ_bar lam) s) +
          (fun s : ℝ ↦ deriv (fun r : ℝ ↦ chirpletTransform f₂ g r ξ_bar lam) s) := by
      ext s
      rw [hadd_fn g]
      exact deriv_add (hasDerivAt_chirpletTransform_t f₁ g s ξ_bar lam).differentiableAt
        (hasDerivAt_chirpletTransform_t f₂ g s ξ_bar lam).differentiableAt
    rw [iteratedDeriv_succ', iteratedDeriv_one, hfun2,
      deriv_add (hasDerivAt_deriv_t_chirpletTransform_t f₁ g t₀ ξ_bar lam).differentiableAt
        (hasDerivAt_deriv_t_chirpletTransform_t f₂ g t₀ ξ_bar lam).differentiableAt]
    have hid2 : ∀ h : ℝ → ℂ, deriv (fun t' : ℝ ↦ deriv h t') t₀ = iteratedDeriv 2 h t₀ :=
      fun h ↦ by rw [iteratedDeriv_succ', iteratedDeriv_one]
    rw [hid2, hid2]
    dsimp only [f₁, f₂, g, ξ_bar, K₁, K₂, B₁, B₂]
    rw [iteratedDeriv_two_t_chirpletTransform_linearChirp_evenPowGaussian_at_if hα, hξ,
      iteratedDeriv_two_t_chirpletTransform_linearChirp_evenPowGaussian_at_if hα]
    ring
  have hU₁ : U₁ = 2 * Real.pi * Complex.I * (B₁ + K₁) := by
    have hz := chirpParam_ne_zero hα lam lam₁
    dsimp only [U₁, K₁]
    field_simp [hz]
    rw [chirpParam_def]
    ring
  have hU₂ : U₂ = 2 * Real.pi * Complex.I * (B₂ + K₂) := by
    have hz := chirpParam_ne_zero hα lam lam₂
    dsimp only [U₂, K₂]
    field_simp [hz]
    rw [chirpParam_def]
    ring
  have hden_eq : 2 * Real.pi * Complex.I * chirpletTransform f g t₀ ξ_bar lam ^ 2 +
      2 * Real.pi * Complex.I *
        (chirpletTransform f g t₀ ξ_bar lam *
          deriv (fun s : ℝ ↦ chirpletTransform f (mulXSchwartz 1 g) s ξ_bar lam) t₀ -
        chirpletTransform f (mulXSchwartz 1 g) t₀ ξ_bar lam *
          deriv (fun s : ℝ ↦ chirpletTransform f g s ξ_bar lam) t₀) =
      (B₁ + B₂) * (U₁ + U₂) := by
    rw [hT_g, hT_xg, hdt_xg, hU₁, hU₂]; ring
  have hnum_eq : chirpletTransform f g t₀ ξ_bar lam *
      iteratedDeriv 2 (fun s : ℝ ↦ chirpletTransform f g s ξ_bar lam) t₀ -
      deriv (fun s : ℝ ↦ chirpletTransform f g s ξ_bar lam) t₀ ^ 2 =
      (B₁ + B₂) * (lam₁ * U₁ + lam₂ * U₂) := by
    rw [hT_g, hdtt_g, hdt_g, hU₁, hU₂]; ring
  refine ⟨hT_g, ?_, ?_⟩
  · rw [sctDenomM2_eq_deriv_denom, hden_eq]
  · rw [chirpRateReassign_def, hnum_eq, hden_eq]

/-- **Exact two-component crossover identity (`arxiv.tex:724`)**: at a crossover time `t₀` where
`ξ̄ = ξ₁ + λ₁ t₀ = ξ₂ + λ₂ t₀` and `M₂(t₀, ξ̄, λ) ≠ 0`, the chirp-rate reassignment deviation
for `g(x) = x^{2m} exp(-π α x²)` satisfies
`μ_f^{(g)}(t₀, ξ̄, λ) - λ₁ = Re((λ₂ - λ₁) * w / (1 + w))`. -/
theorem crossover_chirpRateReassign_evenPowGaussian {α : ℝ} (hα : 0 < α) (m : ℕ)
    (ξ₁ lam₁ ξ₂ lam₂ t₀ lam : ℝ) (hξ : ξ₁ + lam₁ * t₀ = ξ₂ + lam₂ * t₀)
    (hM2 : sctDenomM2
      ((hasTemperateGrowth_linearChirp ξ₁ lam₁).toTemperedDistribution +
        (hasTemperateGrowth_linearChirp ξ₂ lam₂).toTemperedDistribution)
      (evenPowGaussianWindow m hα) t₀ (ξ₁ + lam₁ * t₀) lam ≠ 0) :
    let f : 𝓢'(ℝ, ℂ) := (hasTemperateGrowth_linearChirp ξ₁ lam₁).toTemperedDistribution +
      (hasTemperateGrowth_linearChirp ξ₂ lam₂).toTemperedDistribution
    let w : ℂ := crossoverWeight hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam
    1 + w ≠ 0 ∧
      chirpRateReassign f (evenPowGaussianWindow m hα) t₀ (ξ₁ + lam₁ * t₀) lam - lam₁ =
        (((lam₂ - lam₁ : ℝ) : ℂ) * (w / (1 + w))).re := by
  intro f w
  obtain ⟨_, hden, hreassign⟩ :=
    two_chirp_sctDenomM2_and_numer_eq hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam hξ
  set B₁ : ℂ := evenModeCoeff α m ξ₁ lam₁ t₀ lam
  set B₂ : ℂ := evenModeCoeff α m ξ₂ lam₂ t₀ lam
  set U₁ : ℂ := 2 * Real.pi * Complex.I *
    (((α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)) / chirpParam α lam lam₁) * B₁
  set U₂ : ℂ := 2 * Real.pi * Complex.I *
    (((α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₂)) / chirpParam α lam lam₂) * B₂
  rw [hden] at hM2
  have hBsum : B₁ + B₂ ≠ 0 := left_ne_zero_of_mul hM2
  have hUsum : U₁ + U₂ ≠ 0 := right_ne_zero_of_mul hM2
  have hU₁ : U₁ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_pi_I_ne_zero' ?_)
      (evenModeCoeff_ne_zero hα m ξ₁ lam₁ t₀ lam)
    exact div_ne_zero (by exact_mod_cast norm_α_add_I_mul_ne_zero hα (lam + 2 * (m : ℝ) * lam₁))
      (chirpParam_ne_zero hα lam lam₁)
  have hw_eq : w = U₂ / U₁ := by
    dsimp only [w, U₁, U₂, B₁, B₂]
    rw [crossoverWeight_def]
    have h2piI := two_pi_I_ne_zero'
    have hB₁ := evenModeCoeff_ne_zero hα m ξ₁ lam₁ t₀ lam
    have hz₁ := chirpParam_ne_zero hα lam lam₁
    have hz₂ := chirpParam_ne_zero hα lam lam₂
    have hn₁ : ((α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)) ≠ 0 := by
      exact_mod_cast norm_α_add_I_mul_ne_zero hα (lam + 2 * (m : ℝ) * lam₁)
    field_simp [h2piI, hB₁, hz₁, hz₂, hn₁]
  have h1w : 1 + w ≠ 0 := by
    rw [hw_eq, one_add_div hU₁]
    exact div_ne_zero hUsum hU₁
  refine ⟨h1w, ?_⟩
  rw [hreassign, mul_div_mul_left _ _ hBsum]
  have hdiff_c : (((lam₂ - lam₁ : ℝ) : ℂ) * (w / (1 + w))).re =
      ((lam₁ : ℂ) + ((lam₂ - lam₁ : ℝ) : ℂ) * (w / (1 + w))).re - lam₁ := by simp
  rw [hdiff_c]
  congr 2
  rw [hw_eq]
  field_simp [hU₁, hUsum]
  push_cast
  ring

/-! ### Repaired Proposition 6 under a strict separation margin -/

/-- Boundedness of `lam` on the sublevel set
`{λ | (α^2 + (λ - λ₁)^2) / (α^2 + (λ - λ₂)^2) ≤ η}` whenever `0 < α` and `η < 1`. -/
theorem exists_bound_of_ratio_le {α lam₁ lam₂ η : ℝ} (hα : 0 < α) (hη1 : η < 1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ lam : ℝ,
      (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2) ≤ η → |lam| ≤ R := by
  have h1η : 0 < 1 - η := by linarith
  let A : ℝ := 2 * (|lam₁| + |lam₂|)
  let B : ℝ := |1 - η| * α ^ 2 + lam₁ ^ 2 + |η| * lam₂ ^ 2
  refine ⟨max 1 ((A + B) / (1 - η)), by positivity, fun lam hle ↦ ?_⟩
  have hden_pos : 0 < α ^ 2 + (lam - lam₂) ^ 2 := by positivity
  rw [div_le_iff₀ hden_pos] at hle
  by_contra hgt
  push Not at hgt
  have hlam_gt1 : 1 < |lam| := lt_of_le_of_lt (le_max_left _ _) hgt
  have hlam_gt2 : (A + B) / (1 - η) < |lam| := lt_of_le_of_lt (le_max_right _ _) hgt
  have hquad : A + B < (1 - η) * |lam| := (div_lt_iff₀' h1η).mp hlam_gt2
  have hquad2 : (A + B) * |lam| < (1 - η) * lam ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg lam]
  have hlin : 2 * (lam₁ - η * lam₂) * lam ≤ A * |lam| := by
    have h1 : |2 * (lam₁ - η * lam₂) * lam| ≤ A * |lam| := by
      rw [abs_mul, abs_mul, Nat.abs_ofNat]
      have htri : |lam₁ - η * lam₂| ≤ |lam₁| + |lam₂| := by
        have hη_abs : |η| ≤ 1 := by
          have : η * (α ^ 2 + (lam - lam₂) ^ 2) ≥ 0 := by
            linarith [show 0 ≤ α ^ 2 + (lam - lam₁) ^ 2 by positivity]
          have hη0 : 0 ≤ η := nonneg_of_mul_nonneg_left this hden_pos
          rw [abs_of_nonneg hη0]; exact hη1.le
        calc |lam₁ - η * lam₂| ≤ |lam₁| + |η * lam₂| := abs_sub _ _
          _ = |lam₁| + |η| * |lam₂| := by rw [abs_mul]
          _ ≤ |lam₁| + 1 * |lam₂| := by gcongr
          _ = |lam₁| + |lam₂| := by ring
      dsimp only [A]
      nlinarith [abs_nonneg lam]
    exact (le_abs_self _).trans h1
  have hconst : η * α ^ 2 + η * lam₂ ^ 2 - α ^ 2 - lam₁ ^ 2 ≤ B := by
    have hB : B = (1 - η) * α ^ 2 + lam₁ ^ 2 + |η| * lam₂ ^ 2 := by
      dsimp only [B]; rw [abs_of_pos h1η]
    rw [hB]
    have h1 : η * α ^ 2 - α ^ 2 ≤ (1 - η) * α ^ 2 := by nlinarith [sq_nonneg α]
    have h2 : η * lam₂ ^ 2 ≤ |η| * lam₂ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self η) (sq_nonneg lam₂)
    have h3 : 0 ≤ lam₁ ^ 2 := sq_nonneg lam₁
    linarith
  have hB0 : 0 ≤ B := by positivity
  have hB_le : B ≤ B * |lam| := by nlinarith
  have hpoly : (1 - η) * lam ^ 2 ≤ 2 * (lam₁ - η * lam₂) * lam +
      (η * α ^ 2 + η * lam₂ ^ 2 - α ^ 2 - lam₁ ^ 2) := by
    linarith
  linarith

private lemma crossoverWeight_norm_bound_on_margin {α lam₁ lam₂ η : ℝ} (hα : 0 < α) (hη1 : η < 1) :
    ∃ C_q : ℝ, 0 < C_q ∧ ∀ (m : ℕ) (ξ₁ ξ₂ t₀ lam : ℝ),
      (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2) ≤ η →
      ‖crossoverWeight hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam‖ ≤
        C_q * (1 + (m : ℝ)) *
          ((α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2)) ^ ((2 * (m : ℝ) + 3) / 4) := by
  obtain ⟨R, hR0, hR⟩ := exists_bound_of_ratio_le (lam₁ := lam₁) (lam₂ := lam₂) hα hη1
  refine ⟨(α + R + 2 * |lam₂|) / α, by positivity, fun m ξ₁ ξ₂ t₀ lam hle ↦ ?_⟩
  rw [norm_crossoverWeight hα]
  have hden_ge : α ≤ ‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)‖ := by
    calc α = ((α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)).re := by simp
      _ ≤ ‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)‖ := Complex.re_le_norm _
  have hnum_le : ‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₂)‖ ≤
      (α + R + 2 * |lam₂|) * (1 + (m : ℝ)) := by
    have h1 : ‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₂)‖ ≤
        ‖(α : ℂ)‖ + ‖Complex.I * (lam + 2 * (m : ℂ) * lam₂)‖ := norm_add_le _ _
    have h2 : ‖(α : ℂ)‖ = α := by simp [Real.norm_of_nonneg hα.le]
    have h3 : ‖Complex.I * (lam + 2 * (m : ℂ) * lam₂)‖ = |lam + 2 * (m : ℝ) * lam₂| := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have : ((lam : ℂ) + 2 * (m : ℂ) * (lam₂ : ℂ)) = ((lam + 2 * (m : ℝ) * lam₂ : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    have h4 : |lam + 2 * (m : ℝ) * lam₂| ≤ R + 2 * (m : ℝ) * |lam₂| := by
      calc |lam + 2 * (m : ℝ) * lam₂| ≤ |lam| + |2 * (m : ℝ) * lam₂| := abs_add_le _ _
        _ = |lam| + 2 * (m : ℝ) * |lam₂| := by
            rw [abs_mul, abs_mul, Nat.abs_ofNat,
              show |(m : ℝ)| = (m : ℝ) from abs_of_nonneg (Nat.cast_nonneg m)]
        _ ≤ R + 2 * (m : ℝ) * |lam₂| := by gcongr; exact hR lam hle
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith [abs_nonneg lam₂]
  have hquot : ‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₂)‖ /
      ‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)‖ ≤
      ((α + R + 2 * |lam₂|) / α) * (1 + (m : ℝ)) := by
    rw [div_le_iff₀ (lt_of_lt_of_le hα hden_ge)]
    calc ‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₂)‖
        ≤ (α + R + 2 * |lam₂|) * (1 + (m : ℝ)) := hnum_le
      _ = ((α + R + 2 * |lam₂|) / α * (1 + (m : ℝ))) * α := by field_simp [hα.ne']
      _ ≤ ((α + R + 2 * |lam₂|) / α * (1 + (m : ℝ))) *
            ‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)‖ := by gcongr
  have hr_nn : 0 ≤ ((α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2)) ^
      ((2 * (m : ℝ) + 3) / 4) := by positivity
  calc ((α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2)) ^ ((2 * (m : ℝ) + 3) / 4) *
        (‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₂)‖ /
          ‖(α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)‖)
      ≤ ((α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2)) ^ ((2 * (m : ℝ) + 3) / 4) *
          (((α + R + 2 * |lam₂|) / α) * (1 + (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hquot hr_nn
    _ = ((α + R + 2 * |lam₂|) / α) * (1 + (m : ℝ)) *
          ((α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2)) ^ ((2 * (m : ℝ) + 3) / 4) := by
        ring

/-- Continuity of `λ ↦ (π / (π * (α + i (λ - λ₀)))) ^ (1 / 2)` for `0 < α`. -/
theorem continuous_cpow_half_chirpParam {α : ℝ} (hα : 0 < α) (lam₀ : ℝ) :
    Continuous (fun lam : ℝ ↦
      (Real.pi / (Real.pi * ((α : ℂ) + Complex.I * ((lam : ℂ) - (lam₀ : ℂ))))) ^ (1 / 2 : ℂ)) := by
  have hz : ∀ lam : ℝ, (α : ℂ) + Complex.I * ((lam : ℂ) - (lam₀ : ℂ)) ≠ 0 := fun lam ↦ by
    simpa [Complex.ofReal_sub] using norm_α_add_I_mul_ne_zero hα (lam - lam₀)
  refine Continuous.cpow (continuous_const.div (by fun_prop) fun lam ↦
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (hz lam))
    continuous_const fun lam ↦ ?_
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdiv : (Real.pi : ℂ) / (Real.pi * ((α : ℂ) + Complex.I * ((lam : ℂ) - (lam₀ : ℂ)))) =
      ((α : ℂ) + Complex.I * ((lam : ℂ) - (lam₀ : ℂ)))⁻¹ := by
    rw [div_mul_eq_div_div, div_self hpi, one_div]
  rw [hdiv]
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  rw [Complex.inv_re]
  have hre : ((α : ℂ) + Complex.I * ((lam : ℂ) - (lam₀ : ℂ))).re = α := by simp
  rw [hre]
  exact div_pos hα (Complex.normSq_pos.mpr (hz lam))

/-- Continuity in `λ` of `evenModeCoeff α m ξ₀ λ₀ t₀ λ` whenever `0 < α`. -/
theorem continuous_evenModeCoeff {α : ℝ} (hα : 0 < α) (m : ℕ) (ξ₀ lam₀ t₀ : ℝ) :
    Continuous (fun lam : ℝ ↦ evenModeCoeff α m ξ₀ lam₀ t₀ lam) := by
  simp_rw [evenModeCoeff_def, hermiteExpPoly_even_coeff_zero, chirpPrefactor_def, chirpParam_def]
  have hz : ∀ lam : ℝ, (α : ℂ) + Complex.I * ((lam : ℂ) - (lam₀ : ℂ)) ≠ 0 := fun lam ↦ by
    simpa [Complex.ofReal_sub] using norm_α_add_I_mul_ne_zero hα (lam - lam₀)
  have hc_cont : Continuous (fun lam : ℝ ↦
      -Real.pi / ((α : ℂ) + Complex.I * ((lam : ℂ) - (lam₀ : ℂ)))) :=
    continuous_const.div (by fun_prop) hz
  exact (continuous_const.mul
    (continuous_const.mul (continuous_cpow_half_chirpParam hα lam₀))).mul
    (continuous_const.mul (hc_cont.pow m))

private lemma exists_denom_lower_bound_fixed_order {α : ℝ} (hα : 0 < α) (m : ℕ)
    (ξ₁ lam₁ ξ₂ lam₂ t₀ η : ℝ) (hη1 : η < 1)
    (hξ : ξ₁ + lam₁ * t₀ = ξ₂ + lam₂ * t₀)
    (hM2 : ∀ lam : ℝ, (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2) ≤ η →
      sctDenomM2
        ((hasTemperateGrowth_linearChirp ξ₁ lam₁).toTemperedDistribution +
          (hasTemperateGrowth_linearChirp ξ₂ lam₂).toTemperedDistribution)
        (evenPowGaussianWindow m hα) t₀ (ξ₁ + lam₁ * t₀) lam ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ lam : ℝ,
      (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2) ≤ η →
      δ ≤ ‖1 + crossoverWeight hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam‖ := by
  let S : Set ℝ := {lam : ℝ | (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2) ≤ η}
  by_cases hS : S.Nonempty
  · obtain ⟨R, _, hR⟩ := exists_bound_of_ratio_le (lam₁ := lam₁) (lam₂ := lam₂) hα hη1
    have hratio_cont : Continuous (fun lam : ℝ ↦
        (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2)) :=
      (by fun_prop : Continuous fun lam : ℝ ↦ α ^ 2 + (lam - lam₁) ^ 2).div
        (by fun_prop : Continuous fun lam : ℝ ↦ α ^ 2 + (lam - lam₂) ^ 2)
        (fun lam ↦ by positivity)
    have hS_closed : IsClosed S := isClosed_le hratio_cont continuous_const
    have hS_sub : S ⊆ Set.Icc (-R) R := fun lam hlam ↦ abs_le.mp (hR lam hlam)
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed hS_sub
    have hw_cont :
        Continuous (fun lam : ℝ ↦ ‖1 + crossoverWeight hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam‖) := by
      have hcw : Continuous (fun lam : ℝ ↦ crossoverWeight hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam) := by
        have hfun : (fun lam : ℝ ↦ crossoverWeight hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam) =
            fun lam : ℝ ↦
              (evenModeCoeff α m ξ₂ lam₂ t₀ lam / evenModeCoeff α m ξ₁ lam₁ t₀ lam) *
                (((α : ℂ) + Complex.I * ((lam : ℂ) + 2 * (m : ℂ) * (lam₂ : ℂ))) /
                  ((α : ℂ) + Complex.I * ((lam : ℂ) - (lam₂ : ℂ)))) /
                (((α : ℂ) + Complex.I * ((lam : ℂ) + 2 * (m : ℂ) * (lam₁ : ℂ))) /
                  ((α : ℂ) + Complex.I * ((lam : ℂ) - (lam₁ : ℂ)))) := by
          ext lam
          rw [crossoverWeight_def, chirpParam_def, chirpParam_def]
        rw [hfun]
        have hz1 : ∀ lam : ℝ, (α : ℂ) + Complex.I * ((lam : ℂ) - (lam₁ : ℂ)) ≠ 0 := fun lam ↦ by
          simpa [Complex.ofReal_sub] using norm_α_add_I_mul_ne_zero hα (lam - lam₁)
        have hz2 : ∀ lam : ℝ, (α : ℂ) + Complex.I * ((lam : ℂ) - (lam₂ : ℂ)) ≠ 0 := fun lam ↦ by
          simpa [Complex.ofReal_sub] using norm_α_add_I_mul_ne_zero hα (lam - lam₂)
        have hn1 : ∀ lam : ℝ,
            ((α : ℂ) + Complex.I * ((lam : ℂ) + 2 * (m : ℂ) * (lam₁ : ℂ))) /
              ((α : ℂ) + Complex.I * ((lam : ℂ) - (lam₁ : ℂ))) ≠ 0 := fun lam ↦
          div_ne_zero (by exact_mod_cast norm_α_add_I_mul_ne_zero hα (lam + 2 * (m : ℝ) * lam₁))
            (hz1 lam)
        exact (((continuous_evenModeCoeff hα m ξ₂ lam₂ t₀).div
          (continuous_evenModeCoeff hα m ξ₁ lam₁ t₀)
          (fun lam ↦ evenModeCoeff_ne_zero hα m ξ₁ lam₁ t₀ lam)).mul
          ((by fun_prop : Continuous fun lam : ℝ ↦
              (α : ℂ) + Complex.I * ((lam : ℂ) + 2 * (m : ℂ) * (lam₂ : ℂ))).div
            (by fun_prop) hz2)).div
          ((by fun_prop : Continuous fun lam : ℝ ↦
              (α : ℂ) + Complex.I * ((lam : ℂ) + 2 * (m : ℂ) * (lam₁ : ℂ))).div
            (by fun_prop) hz1) hn1
      exact (continuous_const.add hcw).norm
    obtain ⟨lam₀, hlam₀_mem, hlam₀_min⟩ := hS_comp.exists_isMinOn hS hw_cont.continuousOn
    obtain ⟨h1w, _⟩ := crossover_chirpRateReassign_evenPowGaussian hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam₀
      hξ (hM2 lam₀ hlam₀_mem)
    exact ⟨‖1 + crossoverWeight hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam₀‖, norm_pos_iff.mpr h1w,
      fun lam hlam ↦ hlam₀_min hlam⟩
  · refine ⟨1, zero_lt_one, fun lam hlam ↦ absurd ⟨lam, hlam⟩ hS⟩

/-- **Repaired Proposition 6 (per even order `n = 2m`, `arxiv.tex:624-633`)**: for any fixed
even order `2m`, separation margin `η < 1`, and non-degenerate denominator `M₂ ≠ 0`, there
exists `c > 0` such that whenever `((α² + (λ - λ₁)²) / (α² + (λ - λ₂)²)) ≤ η`,
`|μ_f^{(g)}(t₀, ξ̄, λ) - λ₁| ≤ c * ((α² + (λ - λ₁)²) / (α² + (λ - λ₂)²))^{(2m + 1) / 4}`. -/
theorem vanishorder_even_repaired {α : ℝ} (hα : 0 < α) (m : ℕ)
    (ξ₁ lam₁ ξ₂ lam₂ t₀ η : ℝ) (hη1 : η < 1)
    (hξ : ξ₁ + lam₁ * t₀ = ξ₂ + lam₂ * t₀)
    (hM2 : ∀ lam : ℝ, (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2) ≤ η →
      sctDenomM2
        ((hasTemperateGrowth_linearChirp ξ₁ lam₁).toTemperedDistribution +
          (hasTemperateGrowth_linearChirp ξ₂ lam₂).toTemperedDistribution)
        (evenPowGaussianWindow m hα) t₀ (ξ₁ + lam₁ * t₀) lam ≠ 0) :
    let f : 𝓢'(ℝ, ℂ) := (hasTemperateGrowth_linearChirp ξ₁ lam₁).toTemperedDistribution +
      (hasTemperateGrowth_linearChirp ξ₂ lam₂).toTemperedDistribution
    ∃ c : ℝ, 0 < c ∧ ∀ lam : ℝ,
      (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2) ≤ η →
      |chirpRateReassign f (evenPowGaussianWindow m hα) t₀ (ξ₁ + lam₁ * t₀) lam - lam₁| ≤
        c * ((α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2)) ^ ((2 * (m : ℝ) + 1) / 4) :=
  by
  intro f
  obtain ⟨C_q, hCq_pos, hCq⟩ :=
    crossoverWeight_norm_bound_on_margin (lam₁ := lam₁) (lam₂ := lam₂) hα hη1
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_denom_lower_bound_fixed_order hα m ξ₁ lam₁ ξ₂ lam₂ t₀ η hη1 hξ hM2
  let c : ℝ := (|lam₂ - lam₁| + 1) * C_q * (1 + (m : ℝ)) / δ
  refine ⟨c, by positivity, fun lam hle ↦ ?_⟩
  obtain ⟨_, hdiff⟩ := crossover_chirpRateReassign_evenPowGaussian hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam
    hξ (hM2 lam hle)
  rw [hdiff]
  set r : ℝ := (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2)
  set w : ℂ := crossoverWeight hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hw_le : ‖w‖ ≤ C_q * (1 + (m : ℝ)) * r ^ ((2 * (m : ℝ) + 3) / 4) :=
    hCq m ξ₁ ξ₂ t₀ lam hle
  have h1w_ge : δ ≤ ‖1 + w‖ := hδ lam hle
  have hr_pow : r ^ ((2 * (m : ℝ) + 3) / 4) ≤ r ^ ((2 * (m : ℝ) + 1) / 4) := by
    by_cases hr1 : r ≤ 1
    · exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr1 (by linarith)
    · linarith
  calc |(((lam₂ - lam₁ : ℝ) : ℂ) * (w / (1 + w))).re|
      ≤ ‖((lam₂ - lam₁ : ℝ) : ℂ) * (w / (1 + w))‖ := Complex.abs_re_le_norm _
    _ = |lam₂ - lam₁| * (‖w‖ / ‖1 + w‖) := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (|lam₂ - lam₁| + 1) * ((C_q * (1 + (m : ℝ)) * r ^ ((2 * (m : ℝ) + 3) / 4)) / δ) := by
        have hq : ‖w‖ / ‖1 + w‖ ≤
            (C_q * (1 + (m : ℝ)) * r ^ ((2 * (m : ℝ) + 3) / 4)) / δ :=
          div_le_div₀ (by positivity) hw_le hδ_pos h1w_ge
        have h1 : |lam₂ - lam₁| ≤ |lam₂ - lam₁| + 1 := by linarith
        exact mul_le_mul h1 hq (by positivity) (by positivity)
    _ = c * r ^ ((2 * (m : ℝ) + 3) / 4) := by
        dsimp only [c]
        ring
    _ ≤ c * r ^ ((2 * (m : ℝ) + 1) / 4) :=
        mul_le_mul_of_nonneg_left hr_pow (by positivity)

/-- **Uniform-in-order repaired Proposition 6 (`arxiv.tex:624-633`)**: under a strict separation
margin `0 ≤ η < 1` and non-degenerate denominator `M₂ ≠ 0`, there exists a single constant `c > 0`
independent of BOTH `m : ℕ` and `λ : ℝ` such that
`|μ_f^{(g)}(t₀, ξ̄, λ) - λ₁| ≤ c * (1 + m) * ((α² + (λ - λ₁)²) / (α² + (λ - λ₂)²))^{(2m + 3) / 4}`.
-/
theorem vanishorder_even_uniform_repaired {α : ℝ} (hα : 0 < α)
    (ξ₁ lam₁ ξ₂ lam₂ t₀ η : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hξ : ξ₁ + lam₁ * t₀ = ξ₂ + lam₂ * t₀)
    (hM2 : ∀ (m : ℕ) (lam : ℝ), (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2) ≤ η →
      sctDenomM2
        ((hasTemperateGrowth_linearChirp ξ₁ lam₁).toTemperedDistribution +
          (hasTemperateGrowth_linearChirp ξ₂ lam₂).toTemperedDistribution)
        (evenPowGaussianWindow m hα) t₀ (ξ₁ + lam₁ * t₀) lam ≠ 0) :
    let f : 𝓢'(ℝ, ℂ) := (hasTemperateGrowth_linearChirp ξ₁ lam₁).toTemperedDistribution +
      (hasTemperateGrowth_linearChirp ξ₂ lam₂).toTemperedDistribution
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (lam : ℝ),
      (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2) ≤ η →
      |chirpRateReassign f (evenPowGaussianWindow m hα) t₀ (ξ₁ + lam₁ * t₀) lam - lam₁| ≤
        c * (1 + (m : ℝ)) *
          ((α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2)) ^ ((2 * (m : ℝ) + 3) / 4) :=
  by
  intro f
  obtain ⟨C_q, hCq_pos, hCq⟩ :=
    crossoverWeight_norm_bound_on_margin (lam₁ := lam₁) (lam₂ := lam₂) hα hη1
  have hlim : Tendsto (fun m : ℕ ↦ C_q * (1 + (m : ℝ)) * (η ^ (1 / 2 : ℝ)) ^ m) atTop (𝓝 0) := by
    have hη_sqrt_lt : η ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one hη0 hη1 (by norm_num)
    have hη_sqrt_nn : 0 ≤ η ^ (1 / 2 : ℝ) := Real.rpow_nonneg hη0 _
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hη_sqrt_nn hη_sqrt_lt
    have h2 : Tendsto (fun m : ℕ ↦ (m : ℝ) * (η ^ (1 / 2 : ℝ)) ^ m) atTop (𝓝 0) :=
      tendsto_self_mul_const_pow_of_lt_one hη_sqrt_nn hη_sqrt_lt
    have hfun : (fun m : ℕ ↦ C_q * (1 + (m : ℝ)) * (η ^ (1 / 2 : ℝ)) ^ m) =
        fun m : ℕ ↦ C_q * ((η ^ (1 / 2 : ℝ)) ^ m + (m : ℝ) * (η ^ (1 / 2 : ℝ)) ^ m) := by
      ext m; ring
    rw [hfun]
    simpa using (h1.add h2).const_mul C_q
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hlim) (1 / 2) (by norm_num))
  have hfin_δ : ∀ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ lam : ℝ,
      (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2) ≤ η →
      δ ≤ ‖1 + crossoverWeight hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam‖ := fun m ↦
    exists_denom_lower_bound_fixed_order hα m ξ₁ lam₁ ξ₂ lam₂ t₀ η hη1 hξ (hM2 m)
  choose δ_fn hδ_pos hδ_le using hfin_δ
  have hne_range : (Finset.range (M₀ + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let δ_min : ℝ := min (1 / 2) ((Finset.range (M₀ + 1)).inf' hne_range δ_fn)
  have hδ_min_pos : 0 < δ_min :=
    lt_min (by norm_num) ((Finset.lt_inf'_iff hne_range).mpr fun m _ ↦ hδ_pos m)
  let c : ℝ := (|lam₂ - lam₁| + 1) * C_q / δ_min
  refine ⟨c, by positivity, fun m lam hle ↦ ?_⟩
  obtain ⟨_, hdiff⟩ := crossover_chirpRateReassign_evenPowGaussian hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam
    hξ (hM2 m lam hle)
  rw [hdiff]
  set r : ℝ := (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2)
  set w : ℂ := crossoverWeight hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hw_le : ‖w‖ ≤ C_q * (1 + (m : ℝ)) * r ^ ((2 * (m : ℝ) + 3) / 4) :=
    hCq m ξ₁ ξ₂ t₀ lam hle
  have h1w_ge : δ_min ≤ ‖1 + w‖ := by
    by_cases hm : m ≤ M₀
    · have hmem : m ∈ Finset.range (M₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
      calc δ_min ≤ δ_fn m := (min_le_right _ _).trans (Finset.inf'_le δ_fn hmem)
        _ ≤ ‖1 + w‖ := hδ_le m lam hle
    · push Not at hm
      have hm_ge : M₀ ≤ m := hm.le
      have hr_pow : r ^ ((2 * (m : ℝ) + 3) / 4) ≤ (η ^ (1 / 2 : ℝ)) ^ m := by
        have h1 : r ^ ((2 * (m : ℝ) + 3) / 4) ≤ η ^ ((2 * (m : ℝ) + 3) / 4) :=
          Real.rpow_le_rpow hr_pos.le hle (by positivity)
        have h2 : η ^ ((2 * (m : ℝ) + 3) / 4) ≤ η ^ ((m : ℝ) / 2) := by
          by_cases hη_eq0 : η = 0
          · subst hη_eq0
            rw [Real.zero_rpow (by positivity)]
            exact Real.rpow_nonneg le_rfl _
          · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hη0 (Ne.symm hη_eq0))
              hη1.le (by linarith)
        have h3 : η ^ ((m : ℝ) / 2) = (η ^ (1 / 2 : ℝ)) ^ m := by
          rw [← Real.rpow_natCast (η ^ (1 / 2 : ℝ)), ← Real.rpow_mul hη0]
          congr 1; ring
        linarith
      have hw_half : ‖w‖ ≤ 1 / 2 := by
        have hM := hM₀ m hm_ge
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hM
        calc ‖w‖ ≤ C_q * (1 + (m : ℝ)) * r ^ ((2 * (m : ℝ) + 3) / 4) := hw_le
          _ ≤ C_q * (1 + (m : ℝ)) * (η ^ (1 / 2 : ℝ)) ^ m :=
              mul_le_mul_of_nonneg_left hr_pow (by positivity)
          _ ≤ 1 / 2 := hM.le
      have htri : 1 - ‖w‖ ≤ ‖1 + w‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-w)
        simpa [sub_neg_eq_add] using this
      exact (min_le_left _ _).trans (by linarith)
  calc |(((lam₂ - lam₁ : ℝ) : ℂ) * (w / (1 + w))).re|
      ≤ ‖((lam₂ - lam₁ : ℝ) : ℂ) * (w / (1 + w))‖ := Complex.abs_re_le_norm _
    _ = |lam₂ - lam₁| * (‖w‖ / ‖1 + w‖) := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (|lam₂ - lam₁| + 1) * ((C_q * (1 + (m : ℝ)) * r ^ ((2 * (m : ℝ) + 3) / 4)) / δ_min) := by
        have hq : ‖w‖ / ‖1 + w‖ ≤
            (C_q * (1 + (m : ℝ)) * r ^ ((2 * (m : ℝ) + 3) / 4)) / δ_min :=
          div_le_div₀ (by positivity) hw_le hδ_min_pos h1w_ge
        have h1 : |lam₂ - lam₁| ≤ |lam₂ - lam₁| + 1 := by linarith
        exact mul_le_mul h1 hq (by positivity) (by positivity)
    _ = c * (1 + (m : ℝ)) * r ^ ((2 * (m : ℝ) + 3) / 4) := by
        dsimp only [c]
        ring

/-! ### Complex square-root and crossover non-degeneracy helpers -/

/-- Squaring the principal complex square root `(z ^ (1 / 2 : ℂ)) ^ 2 = z` for `z ≠ 0`. -/
theorem cpow_half_sq {z : ℂ} (hz : z ≠ 0) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
  have hmul : ((2 : ℕ) : ℂ) * (Complex.log z * (1 / 2 : ℂ)) = Complex.log z := by
    push_cast; ring
  rw [hmul, Complex.exp_log hz]

/-- Sign preservation of the principal complex square root in the right half-plane `Re(u) > 0`. -/
theorem cpow_half_pos_re_signs {u : ℂ} (hre : 0 < u.re) :
    0 < (u ^ (1 / 2 : ℂ)).re ∧
      (0 < u.im → 0 < (u ^ (1 / 2 : ℂ)).im) ∧
      (u.im < 0 → (u ^ (1 / 2 : ℂ)).im < 0) := by
  let s : ℂ := u ^ (1 / 2 : ℂ)
  have hu_ne : u ≠ 0 := by intro h; rw [h, Complex.zero_re] at hre; linarith
  have hs_sq : s ^ 2 = u := cpow_half_sq hu_ne
  have hs_re_sq : s.re ^ 2 - s.im ^ 2 = u.re := by
    have := congr_arg Complex.re hs_sq
    simpa [sq, Complex.mul_re] using this
  have hs_im_prod : 2 * s.re * s.im = u.im := by
    have h := congr_arg Complex.im hs_sq
    simp only [sq, Complex.mul_im] at h
    linarith
  have hs_re_pos : 0 < s.re := by
    dsimp only [s]
    rw [Complex.cpow_def_of_ne_zero hu_ne]
    have hlog_re : (Complex.log u * (1 / 2 : ℂ)).re = Real.log ‖u‖ / 2 := by
      rw [Complex.mul_re]
      simp [Complex.log_re, div_eq_mul_inv]
    have hlog_im : (Complex.log u * (1 / 2 : ℂ)).im = Complex.arg u / 2 := by
      rw [Complex.mul_im]
      simp [Complex.log_im, div_eq_mul_inv]
    rw [Complex.exp_re, hlog_re, hlog_im]
    have harg_abs : |Complex.arg u| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    obtain ⟨harg_lo, harg_hi⟩ := abs_lt.mp harg_abs
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · linarith
    · linarith
  refine ⟨hs_re_pos, fun him ↦ ?_, fun him ↦ ?_⟩
  · nlinarith
  · nlinarith

/-- Nonvanishing of `sctDenomM2` at an even-order crossover point whenever `r ≠ 1` and
`1 + crossoverWeight ≠ 0`. -/
theorem sctDenomM2_ne_zero_of_crossover {α : ℝ} (hα : 0 < α) (m : ℕ)
    (ξ₁ lam₁ ξ₂ lam₂ t₀ lam : ℝ) (hξ : ξ₁ + lam₁ * t₀ = ξ₂ + lam₂ * t₀)
    (hr_ne1 : (α ^ 2 + (lam - lam₁) ^ 2) / (α ^ 2 + (lam - lam₂) ^ 2) ≠ 1)
    (h1w_ne : 1 + crossoverWeight hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam ≠ 0) :
    sctDenomM2
      ((hasTemperateGrowth_linearChirp ξ₁ lam₁).toTemperedDistribution +
        (hasTemperateGrowth_linearChirp ξ₂ lam₂).toTemperedDistribution)
      (evenPowGaussianWindow m hα) t₀ (ξ₁ + lam₁ * t₀) lam ≠ 0 := by
  obtain ⟨_, hden, _⟩ := two_chirp_sctDenomM2_and_numer_eq hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam hξ
  rw [hden]
  refine mul_ne_zero ?_ ?_
  · intro hB
    have hnorm : ‖evenModeCoeff α m ξ₂ lam₂ t₀ lam‖ = ‖evenModeCoeff α m ξ₁ lam₁ t₀ lam‖ := by
      rw [eq_neg_of_add_eq_zero_right hB, norm_neg]
    rw [norm_evenModeCoeff hα, norm_evenModeCoeff hα] at hnorm
    have hprod_ne : (∏ j ∈ Finset.range m, (2 * ((2 * j + 1 : ℕ) : ℂ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ mul_ne_zero (by norm_num) ?_
      exact Nat.cast_ne_zero.mpr (by omega)
    have hc_pos : 0 < (2 * Real.pi) ^ (-(2 * (m : ℝ))) *
        ‖∏ j ∈ Finset.range m, (2 * ((2 * j + 1 : ℕ) : ℂ))‖ * Real.pi ^ m := by
      have : 0 < ‖∏ j ∈ Finset.range m, (2 * ((2 * j + 1 : ℕ) : ℂ))‖ := norm_pos_iff.mpr hprod_ne
      positivity
    have hpow_eq := mul_left_cancel₀ hc_pos.ne' hnorm
    have h1 : 0 < α ^ 2 + (lam - lam₁) ^ 2 := by positivity
    have h2 : 0 < α ^ 2 + (lam - lam₂) ^ 2 := by positivity
    have hpow4 := congr_arg (fun x : ℝ ↦ x ^ (-4 / (2 * (m : ℝ) + 1))) hpow_eq
    rw [← Real.rpow_mul h2.le, ← Real.rpow_mul h1.le] at hpow4
    have hexp_cancel : -((2 * (m : ℝ) + 1) / 4) * (-4 / (2 * (m : ℝ) + 1)) = 1 := by
      field_simp [show (2 * (m : ℝ) + 1) ≠ 0 by positivity]
    rw [hexp_cancel, Real.rpow_one, Real.rpow_one] at hpow4
    exact hr_ne1 ((div_eq_one_iff_eq h2.ne').mpr hpow4.symm)
  · have hU₁ : 2 * Real.pi * Complex.I *
        (((α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)) / chirpParam α lam lam₁) *
        evenModeCoeff α m ξ₁ lam₁ t₀ lam ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_pi_I_ne_zero' ?_)
        (evenModeCoeff_ne_zero hα m ξ₁ lam₁ t₀ lam)
      exact div_ne_zero (by exact_mod_cast norm_α_add_I_mul_ne_zero hα (lam + 2 * (m : ℝ) * lam₁))
        (chirpParam_ne_zero hα lam lam₁)
    have hw_u : (2 * Real.pi * Complex.I *
        (((α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)) / chirpParam α lam lam₁) *
        evenModeCoeff α m ξ₁ lam₁ t₀ lam) +
        (2 * Real.pi * Complex.I *
        (((α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₂)) / chirpParam α lam lam₂) *
        evenModeCoeff α m ξ₂ lam₂ t₀ lam) =
        (2 * Real.pi * Complex.I *
        (((α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)) / chirpParam α lam lam₁) *
        evenModeCoeff α m ξ₁ lam₁ t₀ lam) *
          (1 + crossoverWeight hα m ξ₁ lam₁ ξ₂ lam₂ t₀ lam) := by
      rw [crossoverWeight_def]
      have h2piI := two_pi_I_ne_zero'
      have hB₁ := evenModeCoeff_ne_zero hα m ξ₁ lam₁ t₀ lam
      have hz₁ := chirpParam_ne_zero hα lam lam₁
      have hz₂ := chirpParam_ne_zero hα lam lam₂
      have hn₁ : ((α : ℂ) + Complex.I * (lam + 2 * (m : ℂ) * lam₁)) ≠ 0 := by
        exact_mod_cast norm_α_add_I_mul_ne_zero hα (lam + 2 * (m : ℝ) * lam₁)
      field_simp [h2piI, hB₁, hz₁, hz₂, hn₁]
    rw [hw_u]
    exact mul_ne_zero hU₁ h1w_ne

end Papers.arxiv_2112_01857
