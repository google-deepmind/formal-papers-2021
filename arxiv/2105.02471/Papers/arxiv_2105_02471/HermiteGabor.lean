module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhroshekhar Ghosh, Meixia Lin, Dongfang
   Sun, "Signal Analysis via the Stochastic Geometry of Spectrogram Level Sets",
   arXiv:2105.02471 (v2), https://arxiv.org/abs/2105.02471, DOI:
   https://doi.org/10.1109/TSP.2022.3153596. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties under
   Section 4(b) of CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Gabor.ShortTimeFourier
public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannTransform
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz

/-!
# Short-Time Fourier Transform, Bargmann Identity, and Hermite Modes

This module formalizes Section 2.1 (``) and Proposition 6
(``) of Ghosh, Lin, and Sun (`arXiv:2105.02471v2`):

1. **STFT and Spectrogram (`stftFun`, `stft`, `spectrogramFun`, `spectrogram`)**:
   the short-time Fourier transform $V_\phi f(u, v) = \langle f, M_v T_u \phi \rangle$ and
   spectrogram $S_\phi f(u, v) = |V_\phi f(u, v)|^2$ (Definition 1, ``,
   eq. `\eqref{eq: def_stft}`, eq. `\eqref{eq: def_spectrogram}`).
2. **Gaussian Window and Bargmann–Gabor Identity (`gaussianWindow`, `bargmannTransform`,
   `stft_gaussianWindow_eq_bargmann`)**: for the unit-norm Gaussian window
   $g(t) = 2^{1/4} e^{-\pi t^2}$, proves Proposition 1 (``):
   $V_g f(u, v) = \exp(-\pi i u v - \frac{\pi}{2}|z|^2) B f(\overline{z})$ with $z = u + i v$.
3. **Normalized Hermite Modes (`paperOrthogonalPoly`, `paperHermite`, `paperHermiteBasis`,
   `paperHermiteSchwartz`)**:
   defines the polynomials $H_k \in \mathbb{R}[X]$ orthonormal against $g(x) = 2^{1/4} e^{-\pi x^2}$
   (`integral_paperOrthogonalPoly_mul_gaussianWindow`) and the $L^2(\mathbb{R})$-normalized
   Hermite functions $h_k$ via the Rodrigues formula (eq. `\eqref{eq: def_hk}` with the
   square-root normalization $\sqrt{2^{2k - 1/2} \pi^k k!}$), identifies them with dilated
   `TauCeti.hermiteFunction` modes, constructs their `HilbertBasis` of $L^2(\mathbb{R}, \mathbb{C})$
   and Schwartz embeddings, and proves Proposition 2 (``):
   $V_g h_k(u, v) =
   \exp(-\pi i u v - \frac{\pi}{2}|z|^2) \frac{\pi^{k/2} \overline{z}^k}{\sqrt{k!}}$.
4. **Peak Spectrogram Value and Radial Decay Ratio (`hermitePeakValue`,
   `sSup_norm_stft_gaussianWindow_paperHermite`,
   `norm_stft_gaussianWindow_paperHermite_div_max_eq`)**:
   proves Proposition 6 (``, eq. `\eqref{eq: max_ratio}`):
   $\max_{u,v \in \mathbb{R}} |V_g h_k(u,v)| = \prod_{t=1}^k \sqrt{k / (e t)}$ attained on the
   circle $\sqrt{u^2 + v^2} = \sqrt{k / \pi}$, with radial profile
   $(1 + r)^k / e^{k(r + r^2 / 2)}$ at $\sqrt{u^2 + v^2} = (1 + r)\sqrt{k / \pi}$.

## Formalization Notes

* **`levelset.tex:239, 243` (`README.md#formalization-notes` §1)**: the printed Rodrigues expression
  for $H_k(x)$ has
  Gaussian factor $e^{\frac{3}{2}\pi x^2 - 2\pi x^2} = e^{-\frac{1}{2}\pi x^2}$ and at $k = 0$
  satisfies $\int_{\mathbb{R}} H_0(x)^2 g(x)\,dx = 2^{1/4} \neq 1$
  (`erratum_hermitePoly_k0_integral` in `SourceErrata.lean`); `paperOrthogonalPoly` defines the
  intended polynomials in $\mathbb{R}[X]$ satisfying $\int H_k(x) H_l(x) g(x)\,dx = \delta_{kl}$.
* **`levelset.tex:247, 250`, `\eqref{eq: def_hk}` (`README.md#formalization-notes` §2)**: the
  printed normalization
  denominator omits the square root on $2^{2k - 1/2} \pi^k k!$ (yielding $\|h_0\|_{L^2}^2 = \sqrt{2}
  \neq 1$, `erratum_hermiteFunction_k0_norm_sq` in `SourceErrata.lean`); `paperHermiteReal`
  includes `Real.sqrt` so that $\{h_k\}_{k \ge 0}$ is an orthonormal basis of $L^2(\mathbb{R})$
  with $B h_k(z) = \pi^{k/2} z^k / \sqrt{k!}$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology InnerProductSpace Polynomial
open scoped Real ENNReal NNReal ComplexConjugate SchwartzMap

namespace Papers.arxiv_2105_02471

/-! ### 1. Short-Time Fourier Transform and Spectrogram -/

/-- Pointwise short-time Fourier transform
`V_ϕ f(u, v) = ∫ t, f t * star (ϕ (t - u)) * exp (-2π i t v)`. -/
def stftFun (ϕ f : ℝ → ℂ) (u v : ℝ) : ℂ :=
  Gabor.stftFun ϕ f u v

/-- Unfolding lemma for `stftFun`. -/
theorem stftFun_def (ϕ f : ℝ → ℂ) (u v : ℝ) :
    stftFun ϕ f u v =
      ∫ t : ℝ, f t * star (ϕ (t - u)) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)) :=
  Gabor.stftFun_def ϕ f u v

/-- Pointwise evaluation of `stftFun`. -/
@[simp, grind =]
theorem stftFun_apply (ϕ f : ℝ → ℂ) (u v : ℝ) :
    stftFun ϕ f u v =
      ∫ t : ℝ, f t * star (ϕ (t - u)) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)) :=
  Gabor.stftFun_apply ϕ f u v

/-- Hilbert-space short-time Fourier transform on `L²(ℝ, ℂ)`:
`V_ϕ f(u, v) = ⟪M_v T_u ϕ, f⟫_ℂ`. -/
def stft (ϕ f : Lp ℂ 2 (volume : Measure ℝ)) (u v : ℝ) : ℂ :=
  Gabor.stft ϕ f u v

/-- Unfolding lemma for `stft`. -/
theorem stft_def (ϕ f : Lp ℂ 2 (volume : Measure ℝ)) (u v : ℝ) :
    stft ϕ f u v = ⟪Gabor.timeFreqShiftLp u v ϕ, f⟫_ℂ :=
  Gabor.stft_def ϕ f u v

/-- Pointwise evaluation of `stft`. -/
@[simp, grind =]
theorem stft_apply (ϕ f : Lp ℂ 2 (volume : Measure ℝ)) (u v : ℝ) :
    stft ϕ f u v = ⟪Gabor.timeFreqShiftLp u v ϕ, f⟫_ℂ :=
  Gabor.stft_apply ϕ f u v

/-- Integral representation of `stft` on `L²(ℝ, ℂ)`. -/
theorem stft_eq_integral (ϕ f : Lp ℂ 2 (volume : Measure ℝ)) (u v : ℝ) :
    stft ϕ f u v =
      ∫ t : ℝ, (f : ℝ → ℂ) t * star ((ϕ : ℝ → ℂ) (t - u)) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)) :=
  Gabor.stft_eq_integral ϕ f u v

/-- Compatibility between `stft` on `toLp` representatives and `stftFun`. -/
theorem stft_toLp_eq_stftFun {ϕ f : ℝ → ℂ} (hϕ : MemLp ϕ 2 volume) (hf : MemLp f 2 volume)
    (u v : ℝ) :
    stft (hϕ.toLp ϕ) (hf.toLp f) u v = stftFun ϕ f u v :=
  Gabor.stft_toLp_eq_stftFun hϕ hf u v

/-- Joint continuity of `(u, v) ↦ stft ϕ f u v` on `ℝ × ℝ`. -/
theorem continuous_stft (ϕ f : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous (fun p : ℝ × ℝ ↦ stft ϕ f p.1 p.2) :=
  Gabor.continuous_stft ϕ f

/-- Pointwise spectrogram `S_ϕ f(u, v) = ‖V_ϕ f(u, v)‖²`. -/
def spectrogramFun (ϕ f : ℝ → ℂ) (u v : ℝ) : ℝ :=
  ‖stftFun ϕ f u v‖ ^ 2

/-- Unfolding lemma for `spectrogramFun`. -/
theorem spectrogramFun_def (ϕ f : ℝ → ℂ) (u v : ℝ) :
    spectrogramFun ϕ f u v = ‖stftFun ϕ f u v‖ ^ 2 :=
  rfl

/-- Pointwise evaluation of `spectrogramFun`. -/
@[simp, grind =]
theorem spectrogramFun_apply (ϕ f : ℝ → ℂ) (u v : ℝ) :
    spectrogramFun ϕ f u v = ‖stftFun ϕ f u v‖ ^ 2 :=
  rfl

/-- Hilbert-space spectrogram `S_ϕ f(u, v) = ‖V_ϕ f(u, v)‖²` on `L²(ℝ, ℂ)`. -/
def spectrogram (ϕ f : Lp ℂ 2 (volume : Measure ℝ)) (u v : ℝ) : ℝ :=
  ‖stft ϕ f u v‖ ^ 2

/-- Unfolding lemma for `spectrogram`. -/
theorem spectrogram_def (ϕ f : Lp ℂ 2 (volume : Measure ℝ)) (u v : ℝ) :
    spectrogram ϕ f u v = ‖stft ϕ f u v‖ ^ 2 :=
  rfl

/-- Pointwise evaluation of `spectrogram`. -/
@[simp, grind =]
theorem spectrogram_apply (ϕ f : Lp ℂ 2 (volume : Measure ℝ)) (u v : ℝ) :
    spectrogram ϕ f u v = ‖stft ϕ f u v‖ ^ 2 :=
  rfl

/-! ### 2. Gaussian Window and Bargmann–Gabor Identity (Proposition 1) -/

/-- Canonical unit-norm Gaussian window `g(t) = 2^{1/4} exp (-π t²)`. -/
def gaussianWindow (t : ℝ) : ℂ :=
  Gabor.gaussianWindow t

/-- Unfolding lemma for `gaussianWindow`. -/
theorem gaussianWindow_def (t : ℝ) :
    gaussianWindow t =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (-Real.pi * (t : ℂ) ^ 2) := by
  rw [gaussianWindow, Gabor.gaussianWindow_def]
  congr 2
  push_cast
  ring

/-- Pointwise evaluation of `gaussianWindow`. -/
@[simp, grind =]
theorem gaussianWindow_apply (t : ℝ) :
    gaussianWindow t =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (-Real.pi * (t : ℂ) ^ 2) :=
  gaussianWindow_def t

/-- `gaussianWindow` as an element of `L²(ℝ, ℂ)`. -/
def gaussianWindowLp : Lp ℂ 2 (volume : Measure ℝ) :=
  Gabor.gaussianWindowLp

/-- Unfolding lemma for `gaussianWindowLp`. -/
theorem gaussianWindowLp_def :
    gaussianWindowLp = Gabor.gaussianWindowLp :=
  rfl

/-- `gaussianWindow` as a complex Schwartz function `𝓢(ℝ, ℂ)`. -/
def gaussianWindowSchwartz : 𝓢(ℝ, ℂ) :=
  Gabor.gaussianWindowSchwartz

/-- Pointwise evaluation of `gaussianWindowSchwartz`. -/
@[simp, grind =]
theorem gaussianWindowSchwartz_apply (t : ℝ) :
    gaussianWindowSchwartz t = gaussianWindow t :=
  Gabor.coe_gaussianWindowSchwartz ▸ rfl

/-- Pointwise Bargmann transform `B f(z) = 2^{1/4} ∫ f(t) exp(2π t z - π t² - (π/2) z²) dt`. -/
def bargmannIntegral (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
    ∫ t : ℝ, f t *
      Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 - (Real.pi / 2 : ℂ) * z ^ 2)

/-- Unfolding lemma for `bargmannIntegral`. -/
theorem bargmannIntegral_def (f : ℝ → ℂ) (z : ℂ) :
    bargmannIntegral f z =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        ∫ t : ℝ, f t *
          Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
            (Real.pi / 2 : ℂ) * z ^ 2) :=
  rfl

/-- Bargmann transform on `L²(ℝ, ℂ)`. -/
def bargmannTransform (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) : ℂ :=
  Gabor.bargmannTransformPi f z

/-- Unfolding lemma for `bargmannTransform`. -/
theorem bargmannTransform_def (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    bargmannTransform f z = Gabor.bargmannTransformPi f z :=
  rfl

/-- `gaussianWindowLp` has unit `L²` norm. -/
@[simp]
theorem norm_gaussianWindowLp : ‖gaussianWindowLp‖ = 1 :=
  Gabor.norm_gaussianWindowLp

/-- Integral representation of `bargmannTransform` on `L²(ℝ, ℂ)`. -/
theorem bargmannTransform_eq_integral (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    bargmannTransform f z = bargmannIntegral (f : ℝ → ℂ) z :=
  Gabor.bargmannTransformPi_apply f z

/-- Compatibility between `bargmannTransform` on `hf.toLp f` and `bargmannIntegral f`. -/
theorem bargmannTransform_toLp_eq_integral {f : ℝ → ℂ} (hf : MemLp f 2 volume) (z : ℂ) :
    bargmannTransform (hf.toLp f) z = bargmannIntegral f z := by
  rw [bargmannTransform_eq_integral, bargmannIntegral_def, bargmannIntegral_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht]

/-- Bargmann–Gabor identity on `L²(ℝ, ℂ)`: for `f ∈ L²(ℝ, ℂ)` and `u, v ∈ ℝ` with `z = u + i v`,
`V_g f(u, v) = exp (-π i u v - (π / 2) ‖z‖²) * B f(conj z)`. -/
theorem stft_gaussianWindow_eq_bargmann (f : Lp ℂ 2 (volume : Measure ℝ)) (u v : ℝ) :
    let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    stft gaussianWindowLp f u v =
      Complex.exp (-Real.pi * Complex.I * (u : ℂ) * (v : ℂ) -
        (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) * bargmannTransform f (conj z) := by
  intro z
  have hz_re : (conj z).re = u := by simp [z]
  have hz_im : -(conj z).im = v := by simp [z]
  have hnorm : ((‖conj z‖ : ℝ) : ℂ) = ((‖z‖ : ℝ) : ℂ) := by simp
  have hbg := Gabor.stft_gaussianWindowLp_mul_bargmannEta f (conj z)
  rw [hz_re, hz_im, Gabor.bargmannEta_apply, hz_re, show (conj z).im = -v by simp [z],
    hnorm] at hbg
  have hexp_inv :
      Complex.exp (-Real.pi * Complex.I * (u : ℂ) * ((-v : ℝ) : ℂ) +
        (Real.pi / 2 : ℂ) * ((‖z‖ : ℂ) ^ 2)) *
      Complex.exp (-Real.pi * Complex.I * (u : ℂ) * (v : ℂ) -
        (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  calc stft gaussianWindowLp f u v
      = (Gabor.stft Gabor.gaussianWindowLp f u v *
          Complex.exp (-Real.pi * Complex.I * (u : ℂ) * ((-v : ℝ) : ℂ) +
            (Real.pi / 2 : ℂ) * ((‖z‖ : ℂ) ^ 2))) *
          Complex.exp (-Real.pi * Complex.I * (u : ℂ) * (v : ℂ) -
            (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
          change Gabor.stft Gabor.gaussianWindowLp f u v = _
          rw [mul_assoc, hexp_inv, mul_one]
    _ = bargmannTransform f (conj z) *
          Complex.exp (-Real.pi * Complex.I * (u : ℂ) * (v : ℂ) -
            (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
          rw [hbg]; rfl
    _ = _ := mul_comm _ _

/-- Pointwise Bargmann–Gabor identity for `f` with `MemLp f 2 volume`:
`V_g f(u, v) = exp (-π i u v - (π / 2) ‖z‖²) * B f(conj z)`. -/
theorem stftFun_gaussianWindow_eq_bargmann {f : ℝ → ℂ} (hf : MemLp f 2 volume) (u v : ℝ) :
    let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    stftFun gaussianWindow f u v =
      Complex.exp (-Real.pi * Complex.I * (u : ℂ) * (v : ℂ) -
        (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) * bargmannIntegral f (conj z) := by
  intro z
  change stftFun Gabor.gaussianWindow f u v = _
  rw [← stft_toLp_eq_stftFun Gabor.memLp_two_gaussianWindow hf u v,
    ← Gabor.gaussianWindowLp_def, ← bargmannTransform_toLp_eq_integral hf (conj z)]
  exact stft_gaussianWindow_eq_bargmann (hf.toLp f) u v

/-! ### 3. Normalized Hermite Functions and Orthonormal Basis -/

/-- Real-valued $L^2(\mathbb{R})$-normalized Hermite function `h_k` defined via the Rodrigues
formula with normalization factor `√(2^{2k - 1/2} π^k k!)`:
`h_k(x) = ((-1)^k / √(2^{2k - 1/2} π^k k!)) * exp(π x²) * (d^k / dx^k)(exp(-2π x²))`. -/
def paperHermiteReal (k : ℕ) (x : ℝ) : ℝ :=
  ((-1 : ℝ) ^ k / Real.sqrt ((2 : ℝ) ^ ((2 * k : ℝ) - 1 / 2) * Real.pi ^ k * (k.factorial : ℝ))) *
    Real.exp (Real.pi * x ^ 2) *
    iteratedDeriv k (fun y : ℝ ↦ Real.exp (-2 * Real.pi * y ^ 2)) x

/-- Unfolding lemma for `paperHermiteReal`. -/
theorem paperHermiteReal_def (k : ℕ) (x : ℝ) :
    paperHermiteReal k x =
      ((-1 : ℝ) ^ k /
          Real.sqrt ((2 : ℝ) ^ ((2 * k : ℝ) - 1 / 2) * Real.pi ^ k * (k.factorial : ℝ))) *
        Real.exp (Real.pi * x ^ 2) *
        iteratedDeriv k (fun y : ℝ ↦ Real.exp (-2 * Real.pi * y ^ 2)) x :=
  rfl

/-- Complex-valued $L^2(\mathbb{R})$-normalized Hermite function `h_k : ℝ → ℂ`. -/
def paperHermite (k : ℕ) (x : ℝ) : ℂ :=
  ((paperHermiteReal k x : ℝ) : ℂ)

/-- Unfolding lemma for `paperHermite`. -/
theorem paperHermite_def (k : ℕ) (x : ℝ) :
    paperHermite k x = ((paperHermiteReal k x : ℝ) : ℂ) :=
  rfl

private lemma iteratedDeriv_comp_mul_const (c : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) (k : ℕ)
    (x : ℝ) :
    iteratedDeriv k (fun y : ℝ ↦ f (c * y)) x = c ^ k * iteratedDeriv k f (c * x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun y : ℝ ↦ f (c * y)) =
        fun y : ℝ ↦ c ^ k * iteratedDeriv k f (c * y) := funext ih
    have hd : HasDerivAt (fun y : ℝ ↦ c ^ k * iteratedDeriv k f (c * y))
        (c ^ k * (deriv (iteratedDeriv k f) (c * x) * c)) x := by
      have h1 : DifferentiableAt ℝ (iteratedDeriv k f) (c * x) :=
        hf.differentiable_iteratedDeriv k (by simp) (c * x)
      exact (h1.hasDerivAt.comp x (by simpa using (hasDerivAt_id x).const_mul c)).const_mul (c ^ k)
    rw [hfun, hd.deriv, pow_succ]
    ring

private lemma iteratedDeriv_exp_neg_two_pi_sq (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ ↦ Real.exp (-2 * Real.pi * y ^ 2)) x =
      (2 * Real.sqrt Real.pi) ^ k * (-1 : ℝ) ^ k *
        aeval (2 * Real.sqrt Real.pi * x) (hermite k) * Real.exp (-2 * Real.pi * x ^ 2) := by
  set c : ℝ := 2 * Real.sqrt Real.pi
  have hgaussian : ContDiff ℝ ⊤ (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) :=
    Real.contDiff_exp.comp (((contDiff_id.pow 2).div_const 2).neg)
  have hcomp : (fun y : ℝ ↦ Real.exp (-2 * Real.pi * y ^ 2)) =
      fun y : ℝ ↦ Real.exp (-((c * y) ^ 2 / 2)) := by
    ext y
    congr 1
    dsimp [c]
    rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  rw [hcomp, iteratedDeriv_comp_mul_const c (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) hgaussian k x,
    iteratedDeriv_eq_iterate, Polynomial.deriv_gaussian_eq_hermite_mul_gaussian]
  have hexp : -((c * x) ^ 2 / 2) = -2 * Real.pi * x ^ 2 := by
    dsimp [c]
    rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  rw [hexp]
  ring

private lemma sqrt_rodrigues_denom (k : ℕ) :
    Real.sqrt ((2 : ℝ) ^ ((2 * k : ℝ) - 1 / 2) * Real.pi ^ k * (k.factorial : ℝ)) =
      2 ^ k * (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.pi ^ ((k : ℝ) / 2) *
        Real.sqrt (k.factorial : ℝ) := by
  have h2pow : (2 : ℝ) ^ ((2 * k : ℝ) - 1 / 2) =
      ((2 : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, mul_comm (2 : ℝ) (k : ℝ),
      Real.rpow_mul zero_le_two, Real.rpow_natCast, Real.rpow_two]
  rw [h2pow, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity)]
  have hs1 : Real.sqrt (((2 : ℝ) ^ k) ^ 2) = 2 ^ k := Real.sqrt_sq (by positivity)
  have hs2 : Real.sqrt ((2 : ℝ) ^ (-(1 / 2 : ℝ))) = (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
    norm_num
  have hs3 : Real.sqrt (Real.pi ^ k) = Real.pi ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, mul_one_div]
  rw [hs1, hs2, hs3]

/-- Identification of `paperHermiteReal k` with the dilated `TauCeti.hermiteFunction k`:
`paperHermiteReal k x = (2π)^{1/4} * TauCeti.hermiteFunction k (√(2π) * x)`. -/
theorem paperHermiteReal_eq_hermiteFunction (k : ℕ) (x : ℝ) :
    paperHermiteReal k x =
      (2 * Real.pi) ^ (1 / 4 : ℝ) * TauCeti.hermiteFunction k (Real.sqrt (2 * Real.pi) * x) := by
  rw [paperHermiteReal, iteratedDeriv_exp_neg_two_pi_sq, sqrt_rodrigues_denom,
    TauCeti.hermiteFunction_def]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hsqrt_pi : (2 * Real.sqrt Real.pi) ^ k = 2 ^ k * Real.pi ^ ((k : ℝ) / 2) := by
    rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)) k,
      ← Real.rpow_mul Real.pi_pos.le, one_div_mul_eq_div]
  have harg : Real.sqrt (2 * Real.pi) * x * Real.sqrt 2 = 2 * Real.sqrt Real.pi * x := by
    rw [Real.sqrt_mul zero_le_two]
    calc Real.sqrt 2 * Real.sqrt Real.pi * x * Real.sqrt 2
        = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt Real.pi * x := by ring
      _ = 2 * Real.sqrt Real.pi * x := by rw [Real.mul_self_sqrt zero_le_two]
  have hexp1 : Real.exp (Real.pi * x ^ 2) * Real.exp (-2 * Real.pi * x ^ 2) =
      Real.exp (-((Real.sqrt (2 * Real.pi) * x) ^ 2 / 2)) := by
    rw [← Real.exp_add]
    congr 1
    rw [mul_pow, Real.sq_sqrt (mul_pos zero_lt_two Real.pi_pos).le]
    ring
  have hfac_den : Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi) =
      Real.sqrt (k.factorial : ℝ) * Real.pi ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow (Real.sqrt Real.pi),
      Real.sqrt_eq_rpow Real.pi, ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  have h2_quarter : ((2 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ = (2 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_neg zero_le_two, inv_inv]
  have h2pi_quarter : (2 * Real.pi) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * Real.pi ^ (1 / 4 : ℝ) :=
    Real.mul_rpow zero_le_two Real.pi_pos.le
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hpik_ne : Real.pi ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hpi4_ne : Real.pi ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  rw [hsqrt_pi, harg, hfac_den, h2pi_quarter]
  calc (-1 : ℝ) ^ k / (2 ^ k * (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.pi ^ ((k : ℝ) / 2) *
          Real.sqrt (k.factorial : ℝ)) *
        Real.exp (Real.pi * x ^ 2) *
        (2 ^ k * Real.pi ^ ((k : ℝ) / 2) * (-1 : ℝ) ^ k *
          aeval (2 * Real.sqrt Real.pi * x) (hermite k) * Real.exp (-2 * Real.pi * x ^ 2))
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (2 ^ k / 2 ^ k) *
          (Real.pi ^ ((k : ℝ) / 2) / Real.pi ^ ((k : ℝ) / 2)) *
          ((2 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ *
          (aeval (2 * Real.sqrt Real.pi * x) (hermite k) *
            (Real.exp (Real.pi * x ^ 2) * Real.exp (-2 * Real.pi * x ^ 2)) /
            Real.sqrt (k.factorial : ℝ)) := by ring
    _ = 1 * 1 * 1 * (2 : ℝ) ^ (1 / 4 : ℝ) *
          (aeval (2 * Real.sqrt Real.pi * x) (hermite k) *
            Real.exp (-((Real.sqrt (2 * Real.pi) * x) ^ 2 / 2)) /
            Real.sqrt (k.factorial : ℝ)) := by
          rw [hsign, div_self h2k_ne, div_self hpik_ne, h2_quarter, hexp1]
    _ = _ := by field_simp [hpi4_ne]

/-- Identification of `paperHermite k` with the `L²`-unitary dilation of
`Complex.scaledHermiteFunction k`:
`paperHermite k = Gabor.dilateFun (√π)⁻¹ (scaledHermiteFunction k)`. -/
theorem paperHermite_eq_dilate_scaledHermiteFunction (k : ℕ) (x : ℝ) :
    paperHermite k x =
      Gabor.dilateFun (Real.sqrt Real.pi)⁻¹ (Complex.scaledHermiteFunction k) x := by
  have hsqrt_inv : (Real.sqrt (Real.sqrt Real.pi)⁻¹)⁻¹ = Real.sqrt (Real.sqrt Real.pi) := by
    rw [Real.sqrt_inv, inv_inv]
  rw [paperHermite_def, paperHermiteReal_eq_hermiteFunction, Gabor.dilateFun_apply,
    Complex.scaledHermiteFunction_def, div_inv_eq_mul, ← Complex.ofReal_inv, hsqrt_inv,
    ← Complex.ofReal_mul]
  congr 1
  have h1 : Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (Real.sqrt 2) =
      (2 * Real.pi) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_mul zero_le_two,
      ← Real.mul_rpow Real.pi_pos.le zero_le_two, mul_comm Real.pi 2]
    norm_num
  have h2 : Real.sqrt 2 * (x * Real.sqrt Real.pi) = Real.sqrt (2 * Real.pi) * x := by
    rw [Real.sqrt_mul zero_le_two]; ring
  rw [← mul_assoc, h1, h2]

/-- The zeroth Hermite function `paperHermite 0` equals the Gaussian window `gaussianWindow`. -/
@[simp]
theorem paperHermite_zero (x : ℝ) :
    paperHermite 0 x = gaussianWindow x := by
  rw [paperHermite_def, paperHermiteReal_eq_hermiteFunction, TauCeti.hermiteFunction_zero,
    gaussianWindow_apply]
  have h1 : (2 * Real.pi) ^ (1 / 4 : ℝ) / Real.sqrt (Real.sqrt Real.pi) =
      (2 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow zero_le_two Real.pi_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul Real.pi_pos.le, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos Real.pi_pos _).ne']
  have h2 : -((Real.sqrt (2 * Real.pi) * x) ^ 2 / 2) = -Real.pi * x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_pos zero_lt_two Real.pi_pos).le]; ring
  rw [← mul_div_assoc, mul_div_right_comm, h1, h2, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

/-- Continuity of `paperHermite k`. -/
@[fun_prop]
theorem continuous_paperHermite (k : ℕ) : Continuous (paperHermite k) := by
  have heq : paperHermite k =
      fun x : ℝ ↦ (((2 * Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        ((TauCeti.hermiteFunction k (Real.sqrt (2 * Real.pi) * x) : ℝ) : ℂ) := by
    ext x
    rw [paperHermite_def, paperHermiteReal_eq_hermiteFunction, Complex.ofReal_mul]
  rw [heq]
  exact continuous_const.mul
    (Complex.continuous_ofReal.comp
      ((TauCeti.continuous_hermiteFunction k).comp (continuous_const.mul continuous_id)))

/-- `paperHermite k` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_two_paperHermite (k : ℕ) : MemLp (paperHermite k) 2 (volume : Measure ℝ) := by
  have hs_pos : 0 < (Real.sqrt Real.pi)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  have h1 := Gabor.coeFn_dilateLp_toLp hs_pos (Complex.memLp_two_scaledHermiteFunction k)
  refine (Lp.memLp _).ae_eq (h1.trans (.of_forall fun x ↦ ?_))
  exact (paperHermite_eq_dilate_scaledHermiteFunction k x).symm

/-- `paperHermite k` is integrable on `ℝ`. -/
theorem integrable_paperHermite (k : ℕ) : Integrable (paperHermite k) (volume : Measure ℝ) := by
  have heq : paperHermite k =
      fun x : ℝ ↦ (((2 * Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.ofRealCLM (TauCeti.hermiteFunction k (Real.sqrt (2 * Real.pi) * x)) := by
    ext x
    rw [paperHermite_def, paperHermiteReal_eq_hermiteFunction, Complex.ofReal_mul,
      Complex.ofRealCLM_apply]
  rw [heq]
  exact (Complex.ofRealCLM.integrable_comp
    ((TauCeti.integrable_hermiteFunction k).comp_mul_left'
      (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)).ne')).const_mul _

/-- Real-valued Schwartz embedding `paperHermiteSchwartzReal k : 𝓢(ℝ, ℝ)`. -/
def paperHermiteSchwartzReal (k : ℕ) : 𝓢(ℝ, ℝ) :=
  ((2 * Real.pi) ^ (1 / 4 : ℝ)) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      ({ toFun := fun x ↦ Real.sqrt (2 * Real.pi) * x
         invFun := fun x ↦ x / Real.sqrt (2 * Real.pi)
         left_inv := fun x ↦ by
           dsimp
           exact mul_div_cancel_left₀ x (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)).ne'
         right_inv := fun x ↦ by
           dsimp
           exact mul_div_cancel₀ x (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)).ne'
         map_add' := fun x y ↦ mul_add _ x y
         map_smul' := fun r x ↦ by dsimp; ring } : ℝ ≃ₗ[ℝ] ℝ).toContinuousLinearEquiv
      (TauCeti.hermiteSchwartzMap k)

/-- Pointwise evaluation of `paperHermiteSchwartzReal k`. -/
@[simp, grind =]
theorem paperHermiteSchwartzReal_apply (k : ℕ) (x : ℝ) :
    paperHermiteSchwartzReal k x = paperHermiteReal k x := by
  simp only [paperHermiteSchwartzReal, smul_apply, smul_eq_mul,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    TauCeti.hermiteSchwartzMap_apply, paperHermiteReal_eq_hermiteFunction]
  rfl

/-- Complex-valued Schwartz embedding `paperHermiteSchwartz k : 𝓢(ℝ, ℂ)` of `h_k`. -/
def paperHermiteSchwartz (k : ℕ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM (paperHermiteSchwartzReal k)

/-- Pointwise evaluation of `paperHermiteSchwartz k`. -/
@[simp, grind =]
theorem paperHermiteSchwartz_apply (k : ℕ) (x : ℝ) :
    paperHermiteSchwartz k x = paperHermite k x := by
  rw [paperHermiteSchwartz, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    paperHermiteSchwartzReal_apply, paperHermite_def]

/-- Orthonormal Hilbert basis `{h_k}_{k ∈ ℕ}` of `L²(ℝ, ℂ)`, obtained by transporting
`Complex.scaledHermiteHilbertBasis` under the unitary dilation `D_{(√π)⁻¹}`. -/
def paperHermiteBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.ofRepr
    ((Gabor.dilateLp (Real.sqrt Real.pi)⁻¹
      (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))).symm.trans
      Complex.scaledHermiteHilbertBasis.repr)

/-- The `k`-th Hermite function `h_k` as an element of `L²(ℝ, ℂ)`. -/
def paperHermiteLp (k : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  paperHermiteBasis k

/-- Unfolding lemma for `paperHermiteLp`. -/
theorem paperHermiteLp_def (k : ℕ) :
    paperHermiteLp k = paperHermiteBasis k :=
  rfl

/-- `paperHermiteLp k` is the `D_{(√π)⁻¹}`-image of `Complex.scaledHermiteHilbertBasis k`. -/
theorem paperHermiteLp_eq_dilate (k : ℕ) :
    paperHermiteLp k =
      Gabor.dilateLp (Real.sqrt Real.pi)⁻¹
        (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))
        (Complex.scaledHermiteHilbertBasis k) := by
  have h := paperHermiteBasis.repr_self k
  simp only [paperHermiteBasis, LinearIsometryEquiv.trans_apply] at h
  have h2 := congrArg Complex.scaledHermiteHilbertBasis.repr.symm h
  rw [LinearIsometryEquiv.symm_apply_apply, HilbertBasis.repr_symm_single] at h2
  exact (LinearIsometryEquiv.symm_apply_eq _).mp h2

/-- Almost-everywhere representative of `paperHermiteLp k`. -/
theorem coeFn_paperHermiteLp (k : ℕ) :
    (⇑(paperHermiteLp k) : ℝ → ℂ) =ᵐ[volume] paperHermite k := by
  have hs_pos : 0 < (Real.sqrt Real.pi)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  rw [paperHermiteLp_eq_dilate, Complex.scaledHermiteHilbertBasis_eq_toLp]
  filter_upwards [Gabor.coeFn_dilateLp_toLp hs_pos
    (Complex.memLp_two_scaledHermiteFunction k)] with x hx
  rw [hx, paperHermite_eq_dilate_scaledHermiteFunction]

/-- `paperHermiteLp k` equals `(memLp_two_paperHermite k).toLp (paperHermite k)`. -/
theorem paperHermiteLp_eq_toLp (k : ℕ) :
    paperHermiteLp k = (memLp_two_paperHermite k).toLp (paperHermite k) :=
  Lp.ext ((coeFn_paperHermiteLp k).trans (memLp_two_paperHermite k).coeFn_toLp.symm)

/-- Orthonormality of `{paperHermiteLp k}` in `L²(ℝ, ℂ)`. -/
theorem orthonormal_paperHermiteLp :
    Orthonormal ℂ paperHermiteLp :=
  paperHermiteBasis.orthonormal

/-- Inner product of `paperHermiteLp k` and `paperHermiteLp l` in `L²(ℝ, ℂ)`. -/
theorem inner_paperHermiteLp (k l : ℕ) :
    ⟪paperHermiteLp k, paperHermiteLp l⟫_ℂ = if k = l then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [inner_self_eq_norm_sq_to_K]
    have h1 : ‖paperHermiteLp k‖ = 1 := paperHermiteBasis.orthonormal.1 k
    rw [h1]
    norm_num
  · exact paperHermiteBasis.orthonormal.2 h

/-- Pointwise `L²(ℝ)` orthonormality of `paperHermite`:
`∫ x, paperHermite k x * star (paperHermite l x) = if k = l then 1 else 0`. -/
theorem integral_paperHermite_mul_star (k l : ℕ) :
    ∫ x : ℝ, paperHermite k x * star (paperHermite l x) = if k = l then 1 else 0 := by
  have h1 : ⟪paperHermiteLp l, paperHermiteLp k⟫_ℂ =
      ∫ x : ℝ, paperHermite k x * star (paperHermite l x) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_paperHermiteLp l, coeFn_paperHermiteLp k] with x hl hk
    rw [hl, hk, RCLike.inner_apply, starRingEnd_apply]
  rw [← h1, inner_paperHermiteLp]
  by_cases h : k = l <;> simp [h, eq_comm]

/-- `paperHermiteLp 0` equals `gaussianWindowLp`. -/
@[simp]
theorem paperHermiteLp_zero : paperHermiteLp 0 = gaussianWindowLp := by
  apply Lp.ext
  filter_upwards [coeFn_paperHermiteLp 0, Gabor.coeFn_gaussianWindowLp] with x hx1 hx2
  rw [hx1]
  change paperHermite 0 x = (⇑Gabor.gaussianWindowLp : ℝ → ℂ) x
  rw [hx2, paperHermite_zero, gaussianWindow_def, Gabor.gaussianWindow_def]
  congr 2
  push_cast
  ring

/-- Orthogonal Hermite polynomials `paperOrthogonalPoly k` with respect to the Gaussian window
weight `g(x) = 2^{1/4} exp(-π x²)`:
`∫ x, eval x (paperOrthogonalPoly k) * eval x (paperOrthogonalPoly l) *
  (gaussianWindow x).re = δ_{kl}`. -/
def paperOrthogonalPoly (k : ℕ) : ℝ[X] :=
  C ((2 : ℝ) ^ (-(1 / 8 : ℝ)) / Real.sqrt (k.factorial : ℝ)) *
    ((hermite k).map (algebraMap ℤ ℝ)).comp (C (Real.sqrt (2 * Real.pi)) * X)

/-- Unfolding lemma for `paperOrthogonalPoly`. -/
theorem paperOrthogonalPoly_def (k : ℕ) :
    paperOrthogonalPoly k =
      C ((2 : ℝ) ^ (-(1 / 8 : ℝ)) / Real.sqrt (k.factorial : ℝ)) *
        ((hermite k).map (algebraMap ℤ ℝ)).comp (C (Real.sqrt (2 * Real.pi)) * X) :=
  rfl

/-- Orthogonality of `paperOrthogonalPoly` with respect to `g(x) = 2^{1/4} exp(-π x²)`. -/
theorem integral_paperOrthogonalPoly_mul_gaussianWindow (k l : ℕ) :
    ∫ x : ℝ, eval x (paperOrthogonalPoly k) * eval x (paperOrthogonalPoly l) *
      (gaussianWindow x).re = if k = l then 1 else 0 := by
  have hs_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hre : ∀ x : ℝ, (gaussianWindow x).re = (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * x ^ 2) :=
    fun x ↦ by
      rw [gaussianWindow_apply, Complex.re_ofReal_mul]
      congr 1
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.exp_ofReal_re]
  have hfun : (fun x : ℝ ↦ eval x (paperOrthogonalPoly k) * eval x (paperOrthogonalPoly l) *
        (gaussianWindow x).re) =
      fun x : ℝ ↦ Real.sqrt Real.pi *
        (TauCeti.hermiteFunction k (Real.sqrt Real.pi * x) *
          TauCeti.hermiteFunction l (Real.sqrt Real.pi * x)) := by
    ext x
    have haeval : ∀ m : ℕ, eval (Real.sqrt (2 * Real.pi) * x) ((hermite m).map (algebraMap ℤ ℝ)) =
        aeval (Real.sqrt (2 * Real.pi) * x) (hermite m) := fun m ↦ by
      rw [Polynomial.eval_map, Polynomial.aeval_def]
    have hpoly : ∀ m : ℕ, eval x (paperOrthogonalPoly m) =
        (2 : ℝ) ^ (-(1 / 8 : ℝ)) / Real.sqrt (m.factorial : ℝ) *
          aeval (Real.sqrt (2 * Real.pi) * x) (hermite m) := fun m ↦ by
      rw [paperOrthogonalPoly, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, haeval m]
    rw [hre, hpoly k, hpoly l, TauCeti.hermiteFunction_def, TauCeti.hermiteFunction_def]
    have harg : Real.sqrt Real.pi * x * Real.sqrt 2 = Real.sqrt (2 * Real.pi) * x := by
      rw [Real.sqrt_mul zero_le_two]; ring
    have hfac_den : ∀ m : ℕ, Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi) =
        Real.sqrt (m.factorial : ℝ) * Real.pi ^ (1 / 4 : ℝ) := fun m ↦ by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow (Real.sqrt Real.pi),
        Real.sqrt_eq_rpow Real.pi, ← Real.rpow_mul Real.pi_pos.le]
      norm_num
    have hexp : Real.exp (-Real.pi * x ^ 2) =
        Real.exp (-((Real.sqrt Real.pi * x) ^ 2 / 2)) *
          Real.exp (-((Real.sqrt Real.pi * x) ^ 2 / 2)) := by
      rw [← Real.exp_add]
      congr 1
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
      ring
    have h2 : (2 : ℝ) ^ (-(1 / 8 : ℝ)) * (2 : ℝ) ^ (-(1 / 8 : ℝ)) * (2 : ℝ) ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      norm_num
    have hpi : Real.pi ^ (1 / 4 : ℝ) * Real.pi ^ (1 / 4 : ℝ) = Real.sqrt Real.pi := by
      rw [← Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow]
      norm_num
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := hs_pos.ne'
    rw [harg, hfac_den k, hfac_den l, hexp]
    calc ((2 : ℝ) ^ (-(1 / 8 : ℝ)) / Real.sqrt (k.factorial : ℝ) *
            aeval (Real.sqrt (2 * Real.pi) * x) (hermite k)) *
          ((2 : ℝ) ^ (-(1 / 8 : ℝ)) / Real.sqrt (l.factorial : ℝ) *
            aeval (Real.sqrt (2 * Real.pi) * x) (hermite l)) *
          ((2 : ℝ) ^ (1 / 4 : ℝ) *
            (Real.exp (-((Real.sqrt Real.pi * x) ^ 2 / 2)) *
              Real.exp (-((Real.sqrt Real.pi * x) ^ 2 / 2))))
        = ((2 : ℝ) ^ (-(1 / 8 : ℝ)) * (2 : ℝ) ^ (-(1 / 8 : ℝ)) * (2 : ℝ) ^ (1 / 4 : ℝ)) *
            ((Real.pi ^ (1 / 4 : ℝ) * Real.pi ^ (1 / 4 : ℝ)) / Real.sqrt Real.pi) *
            Real.sqrt Real.pi *
            ((aeval (Real.sqrt (2 * Real.pi) * x) (hermite k) *
              Real.exp (-((Real.sqrt Real.pi * x) ^ 2 / 2)) /
              (Real.sqrt (k.factorial : ℝ) * Real.pi ^ (1 / 4 : ℝ))) *
            (aeval (Real.sqrt (2 * Real.pi) * x) (hermite l) *
              Real.exp (-((Real.sqrt Real.pi * x) ^ 2 / 2)) /
              (Real.sqrt (l.factorial : ℝ) * Real.pi ^ (1 / 4 : ℝ)))) := by
            have h1 : Real.pi ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
            field_simp [hpi_ne, h1]
      _ = _ := by rw [h2, hpi, div_self hpi_ne, one_mul, one_mul]
  rw [hfun, integral_const_mul,
    Measure.integral_comp_mul_left (fun u : ℝ ↦ TauCeti.hermiteFunction k u *
      TauCeti.hermiteFunction l u) (Real.sqrt Real.pi),
    abs_inv, abs_of_pos hs_pos, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
  exact TauCeti.integral_hermiteFunction_mul_hermiteFunction k l

/-! ### 4. Bargmann and Gabor Transforms of Hermite Modes -/

/-- Bargmann transform of `paperHermiteLp k`:
`B h_k(z) = (π^{k/2} / √(k!)) * z^k`. -/
theorem bargmannTransform_paperHermiteLp (k : ℕ) (z : ℂ) :
    bargmannTransform (paperHermiteLp k) z =
      (((Real.pi ^ ((k : ℝ) / 2) / Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) * z ^ k := by
  have hs_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_inv : (Real.sqrt (Real.sqrt Real.pi)⁻¹)⁻¹ = Real.sqrt (Real.sqrt Real.pi) := by
    rw [Real.sqrt_inv, inv_inv]
  have hbg : bargmannTransform (paperHermiteLp k) z =
      Complex.bargmannIntegral (Complex.scaledHermiteFunction k) ((Real.sqrt Real.pi : ℂ) * z) := by
    rw [bargmannTransform_eq_integral, bargmannIntegral_def, Complex.bargmannIntegral_def]
    have hint_eq :
        ∫ t : ℝ, (paperHermiteLp k : ℝ → ℂ) t *
          Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
            (Real.pi / 2 : ℂ) * z ^ 2) =
        ∫ t : ℝ, (Real.sqrt (Real.sqrt Real.pi) : ℂ) *
          (Complex.scaledHermiteFunction k (Real.sqrt Real.pi * t) *
            Complex.exp (2 * ((Real.sqrt Real.pi * t : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℂ) * z) -
              ((Real.sqrt Real.pi * t : ℝ) : ℂ) ^ 2 - ((Real.sqrt Real.pi : ℂ) * z) ^ 2 / 2)) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_paperHermiteLp k] with t ht
      rw [ht, paperHermite_eq_dilate_scaledHermiteFunction, Gabor.dilateFun_apply,
        ← Complex.ofReal_inv, hsqrt_inv, div_inv_eq_mul, mul_comm t]
      have hsq : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
      have hexp : 2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
          (Real.pi / 2 : ℂ) * z ^ 2 =
          2 * ((Real.sqrt Real.pi * t : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℂ) * z) -
            ((Real.sqrt Real.pi * t : ℝ) : ℂ) ^ 2 - ((Real.sqrt Real.pi : ℂ) * z) ^ 2 / 2 := by
        push_cast
        linear_combination -(2 * (t : ℂ) * z - (t : ℂ) ^ 2 - z ^ 2 / 2) * hsq
      rw [hexp, mul_assoc]
    have hrhs_eq :
        (∫ x : ℝ, Complex.scaledHermiteFunction k x *
          Complex.bargmannKernel ((Real.sqrt Real.pi : ℂ) * z) x) =
        (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
          ∫ x : ℝ, Complex.scaledHermiteFunction k x *
            Complex.exp (2 * (x : ℂ) * ((Real.sqrt Real.pi : ℂ) * z) - (x : ℂ) ^ 2 -
              ((Real.sqrt Real.pi : ℂ) * z) ^ 2 / 2) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [Complex.bargmannKernel_apply]
      ring
    dsimp only
    rw [hint_eq, hrhs_eq, integral_const_mul,
      Measure.integral_comp_mul_left (fun x : ℝ ↦ Complex.scaledHermiteFunction k x *
        Complex.exp (2 * (x : ℂ) * ((Real.sqrt Real.pi : ℂ) * z) - (x : ℂ) ^ 2 -
          ((Real.sqrt Real.pi : ℂ) * z) ^ 2 / 2)) (Real.sqrt Real.pi),
      abs_inv, abs_of_pos hs_pos, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    rw [Real.div_rpow zero_le_two Real.pi_pos.le, div_eq_mul_inv,
      Real.sqrt_eq_rpow (Real.sqrt Real.pi), Real.sqrt_eq_rpow Real.pi,
      ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le, mul_assoc]
    congr 1
    rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_neg Real.pi_pos.le]
    congr 1
    norm_num
  rw [hbg, Complex.bargmannIntegral_scaledHermiteFunction, mul_pow, div_eq_mul_inv,
    mul_right_comm ((Real.sqrt Real.pi : ℂ) ^ k) (z ^ k) _]
  congr 1
  have hpi : ((Real.sqrt Real.pi : ℂ) ^ k) = ((Real.pi ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)) k,
      ← Real.rpow_mul Real.pi_pos.le, one_div_mul_eq_div]
  rw [hpi, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← div_eq_mul_inv]

/-- Pointwise Bargmann integral of `paperHermite k`:
`B h_k(z) = (π^{k/2} / √(k!)) * z^k`. -/
theorem bargmannIntegral_paperHermite (k : ℕ) (z : ℂ) :
    bargmannIntegral (paperHermite k) z =
      (((Real.pi ^ ((k : ℝ) / 2) / Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) * z ^ k := by
  rw [← bargmannTransform_toLp_eq_integral (memLp_two_paperHermite k) z,
    ← paperHermiteLp_eq_toLp k, bargmannTransform_paperHermiteLp]

/-- Gabor transform of the `k`-th Hermite mode `paperHermiteLp k` on `L²(ℝ, ℂ)`: for any `k ∈ ℕ`
and `u, v ∈ ℝ` with `z = u + i v`,
`V_g h_k(u, v) = exp(-π i u v - (π / 2) ‖z‖²) * (π^{k/2} (conj z)^k / √(k!))`. -/
theorem stft_gaussianWindow_paperHermiteLp (k : ℕ) (u v : ℝ) :
    let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    stft gaussianWindowLp (paperHermiteLp k) u v =
      Complex.exp (-Real.pi * Complex.I * (u : ℂ) * (v : ℂ) -
        (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) *
        ((((Real.pi ^ ((k : ℝ) / 2) / Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) * (conj z) ^ k) := by
  intro z
  rw [stft_gaussianWindow_eq_bargmann, bargmannTransform_paperHermiteLp]

/-- Pointwise Gabor transform of `paperHermite k`:
`V_g h_k(u, v) = exp(-π i u v - (π / 2) ‖z‖²) * (π^{k/2} (conj z)^k / √(k!))`. -/
theorem stftFun_gaussianWindow_paperHermite (k : ℕ) (u v : ℝ) :
    let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    stftFun gaussianWindow (paperHermite k) u v =
      Complex.exp (-Real.pi * Complex.I * (u : ℂ) * (v : ℂ) -
        (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) *
        ((((Real.pi ^ ((k : ℝ) / 2) / Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) * (conj z) ^ k) := by
  intro z
  change stftFun Gabor.gaussianWindow (paperHermite k) u v = _
  rw [← stft_toLp_eq_stftFun Gabor.memLp_two_gaussianWindow (memLp_two_paperHermite k) u v,
    ← Gabor.gaussianWindowLp_def, ← paperHermiteLp_eq_toLp k]
  exact stft_gaussianWindow_paperHermiteLp k u v

/-- Exact modulus of `V_g h_k(u, v)`:
`‖V_g h_k(u, v)‖ = exp(-(π / 2) ‖z‖²) * π^{k/2} ‖z‖^k / √(k!)`. -/
theorem norm_stft_gaussianWindow_paperHermiteLp (k : ℕ) (u v : ℝ) :
    let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    ‖stft gaussianWindowLp (paperHermiteLp k) u v‖ =
      Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2) *
        (Real.pi ^ ((k : ℝ) / 2) * ‖z‖ ^ k / Real.sqrt (k.factorial : ℝ)) := by
  dsimp only
  set z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
  rw [stft_gaussianWindow_paperHermiteLp, norm_mul, Complex.norm_exp, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow, Complex.norm_conj]
  have hre : (-Real.pi * Complex.I * (u : ℂ) * (v : ℂ) -
      (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)).re = -(Real.pi / 2) * ‖z‖ ^ 2 := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  rw [hre, div_mul_eq_mul_div]

/-! ### 5. Peak Spectrogram Value and Radial Decay Ratio -/

/-- Peak amplitude `∏_{t=1}^k √(k / (e t))` of `‖V_g h_k‖`. -/
def hermitePeakValue (k : ℕ) : ℝ :=
  ∏ t ∈ Finset.Icc 1 k, Real.sqrt ((k : ℝ) / (Real.exp 1 * (t : ℝ)))

/-- Unfolding lemma for `hermitePeakValue`. -/
theorem hermitePeakValue_def (k : ℕ) :
    hermitePeakValue k =
      ∏ t ∈ Finset.Icc 1 k, Real.sqrt ((k : ℝ) / (Real.exp 1 * (t : ℝ))) :=
  rfl

/-- `hermitePeakValue k` is strictly positive for every `k : ℕ`. -/
theorem hermitePeakValue_pos (k : ℕ) : 0 < hermitePeakValue k := by
  refine Finset.prod_pos fun t ht ↦ Real.sqrt_pos.mpr ?_
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have hk1 : 1 ≤ k := ht1.trans (Finset.mem_Icc.mp ht).2
  positivity

/-- Closed-form factorial identity for `hermitePeakValue k`:
`hermitePeakValue k = exp(-k / 2) * k^{k / 2} / √(k!)`. -/
theorem hermitePeakValue_eq_exp_mul_rpow_div_sqrt_factorial (k : ℕ) :
    hermitePeakValue k =
      Real.exp (-(k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2) / Real.sqrt (k.factorial : ℝ) := by
  have hfac_prod : (∏ t ∈ Finset.Ioc 0 k, (t : ℝ)) = (k.factorial : ℝ) := by
    rw [← Nat.cast_prod]
    congr 1
    induction k with
    | zero => simp
    | succ m ih =>
      have hIoc_succ : Finset.Ioc 0 (m + 1) = insert (m + 1) (Finset.Ioc 0 m) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc_succ, Finset.prod_insert (by simp), ih, Nat.factorial_succ, mul_comm]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hermitePeakValue]
  · have hprod_sq : (hermitePeakValue k) ^ 2 =
        (Real.exp (-(k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2) / Real.sqrt (k.factorial : ℝ)) ^ 2 := by
      rw [hermitePeakValue, ← Finset.prod_pow]
      have hsq : ∀ t ∈ Finset.Icc 1 k,
          (Real.sqrt ((k : ℝ) / (Real.exp 1 * (t : ℝ)))) ^ 2 =
            (k : ℝ) / (Real.exp 1 * (t : ℝ)) := fun t ht ↦ by
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        exact Real.sq_sqrt (by positivity)
      have hIcc : Finset.Icc 1 k = Finset.Ioc 0 k := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hexp : (2 : ℝ) * (-(k : ℝ) / 2) = -((k : ℝ) * 1) := by ring
      have hpow : (k : ℝ) / 2 * (2 : ℝ) = (k : ℝ) := by ring
      rw [Finset.prod_congr rfl hsq, Finset.prod_div_distrib, Finset.prod_const,
        Nat.card_Icc, Nat.add_sub_cancel, Finset.prod_mul_distrib, Finset.prod_const,
        Nat.card_Icc, Nat.add_sub_cancel, ← Real.exp_nat_mul, hIcc, hfac_prod]
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Real.exp_nat_mul,
        ← Real.rpow_natCast ((k : ℝ) ^ ((k : ℝ) / 2)), ← Real.rpow_mul (Nat.cast_nonneg k),
        Nat.cast_ofNat, hpow, Real.rpow_natCast, hexp, div_eq_mul_inv, mul_inv, ← Real.exp_neg,
        div_eq_mul_inv]
      ring
    have hrhs_nn : 0 ≤ Real.exp (-(k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2) /
        Real.sqrt (k.factorial : ℝ) := by positivity
    exact (sq_eq_sq₀ (hermitePeakValue_pos k).le hrhs_nn).mp hprod_sq

/-- Global upper bound `‖V_g h_k(u, v)‖ ≤ hermitePeakValue k` for all `k ∈ ℕ` and `u, v ∈ ℝ`. -/
theorem norm_stft_gaussianWindow_paperHermite_le (k : ℕ) (u v : ℝ) :
    ‖stft gaussianWindowLp (paperHermiteLp k) u v‖ ≤ hermitePeakValue k := by
  rw [norm_stft_gaussianWindow_paperHermiteLp, hermitePeakValue_eq_exp_mul_rpow_div_sqrt_factorial]
  set z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one,
      div_one, neg_zero, zero_div, Real.exp_zero, Real.rpow_zero]
    exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ‖z‖])
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    set y : ℝ := Real.pi * ‖z‖ ^ 2 / (k : ℝ)
    have hy_nn : 0 ≤ y := by positivity
    have hlog_ineq : y ≤ Real.exp (y - 1) := by
      linarith [Real.add_one_le_exp (y - 1)]
    have hpow_ineq : y ^ ((k : ℝ) / 2) ≤ (Real.exp (y - 1)) ^ ((k : ℝ) / 2) :=
      Real.rpow_le_rpow hy_nn hlog_ineq (by positivity)
    rw [← Real.exp_mul] at hpow_ineq
    have hy_rpow : y ^ ((k : ℝ) / 2) =
        Real.pi ^ ((k : ℝ) / 2) * ‖z‖ ^ k / (k : ℝ) ^ ((k : ℝ) / 2) := by
      dsimp [y]
      rw [Real.div_rpow (by positivity) hk_pos.le, Real.mul_rpow Real.pi_pos.le (sq_nonneg _),
        ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z), Nat.cast_ofNat,
        show (2 : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by ring, Real.rpow_natCast]
    have hexp_eq : (y - 1) * ((k : ℝ) / 2) = (Real.pi / 2) * ‖z‖ ^ 2 - (k : ℝ) / 2 := by
      dsimp [y]; field_simp [hk_pos.ne']
    rw [hy_rpow, hexp_eq, div_le_iff₀ (Real.rpow_pos_of_pos hk_pos _)] at hpow_ineq
    have hmul := mul_le_mul_of_nonneg_left hpow_ineq (Real.exp_pos (-(Real.pi / 2) * ‖z‖ ^ 2)).le
    conv_rhs at hmul => rw [← mul_assoc, ← Real.exp_add]
    have hexp_add : -(Real.pi / 2) * ‖z‖ ^ 2 + ((Real.pi / 2) * ‖z‖ ^ 2 - (k : ℝ) / 2) =
        -(k : ℝ) / 2 := by ring
    rw [hexp_add] at hmul
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmul (Real.sqrt_nonneg _)

/-- Attainment of the peak amplitude `hermitePeakValue k` on the circle `√(u² + v²) = √(k / π)`. -/
theorem norm_stft_gaussianWindow_paperHermite_eq_max_of_radius (k : ℕ) {u v : ℝ}
    (hr : Real.sqrt (u ^ 2 + v ^ 2) = Real.sqrt ((k : ℝ) / Real.pi)) :
    ‖stft gaussianWindowLp (paperHermiteLp k) u v‖ = hermitePeakValue k := by
  rw [norm_stft_gaussianWindow_paperHermiteLp, hermitePeakValue_eq_exp_mul_rpow_div_sqrt_factorial]
  set z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
  have hnorm_z : ‖z‖ = Real.sqrt ((k : ℝ) / Real.pi) := by
    have hz_norm : ‖z‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [z, sq]
    rw [hz_norm, hr]
  have hnorm_sq : ‖z‖ ^ 2 = (k : ℝ) / Real.pi := by
    rw [hnorm_z, Real.sq_sqrt (by positivity)]
  have hexp_arg : -(Real.pi / 2) * ‖z‖ ^ 2 = -(k : ℝ) / 2 := by
    rw [hnorm_sq]; field_simp [Real.pi_ne_zero]
  have hpow_eq : Real.pi ^ ((k : ℝ) / 2) * ‖z‖ ^ k = (k : ℝ) ^ ((k : ℝ) / 2) := by
    rw [hnorm_z, ← Real.rpow_natCast (Real.sqrt _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
      ← Real.mul_rpow Real.pi_pos.le (by positivity),
      mul_div_cancel₀ _ Real.pi_ne_zero]
  rw [hexp_arg, hpow_eq, mul_div_assoc]

/-- Exact global supremum of `‖V_g h_k(u, v)‖` over `(u, v) ∈ ℝ × ℝ`. -/
theorem sSup_norm_stft_gaussianWindow_paperHermite (k : ℕ) :
    sSup (Set.range fun p : ℝ × ℝ ↦ ‖stft gaussianWindowLp (paperHermiteLp k) p.1 p.2‖) =
      hermitePeakValue k := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨(0, 0), rfl⟩⟩ ?_
    rintro _ ⟨⟨u, v⟩, rfl⟩
    exact norm_stft_gaussianWindow_paperHermite_le k u v
  · have hbdd : BddAbove (Set.range fun p : ℝ × ℝ ↦
        ‖stft gaussianWindowLp (paperHermiteLp k) p.1 p.2‖) :=
      ⟨hermitePeakValue k, by
        rintro _ ⟨⟨u, v⟩, rfl⟩
        exact norm_stft_gaussianWindow_paperHermite_le k u v⟩
    have hr : Real.sqrt ((Real.sqrt ((k : ℝ) / Real.pi)) ^ 2 + (0 : ℝ) ^ 2) =
        Real.sqrt ((k : ℝ) / Real.pi) := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (Real.sqrt_nonneg _)]
    exact (norm_stft_gaussianWindow_paperHermite_eq_max_of_radius k hr).symm.trans_le
      (le_csSup hbdd ⟨(Real.sqrt ((k : ℝ) / Real.pi), 0), rfl⟩)

/-- Radial profile ratio `‖V_g h_k(u, v)‖ / hermitePeakValue k = (1 + r)^k / exp(k (r + r² / 2))`
whenever `√(u² + v²) - √(k / π) = r √(k / π)`. -/
theorem norm_stft_gaussianWindow_paperHermite_div_max_eq (k : ℕ) {u v r : ℝ}
    (hr : Real.sqrt (u ^ 2 + v ^ 2) - Real.sqrt ((k : ℝ) / Real.pi) =
      r * Real.sqrt ((k : ℝ) / Real.pi)) :
    ‖stft gaussianWindowLp (paperHermiteLp k) u v‖ / hermitePeakValue k =
      (1 + r) ^ k / Real.exp ((k : ℝ) * (r + r ^ 2 / 2)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have huv : u = 0 ∧ v = 0 := by
      have h0 : Real.sqrt (u ^ 2 + v ^ 2) = 0 := by simpa using hr
      have hsq : u ^ 2 + v ^ 2 = 0 := by
        have := congrArg (· ^ 2) h0
        simpa [Real.sq_sqrt (add_nonneg (sq_nonneg u) (sq_nonneg v))] using this
      exact ⟨by nlinarith [sq_nonneg v], by nlinarith [sq_nonneg u]⟩
    rcases huv with ⟨rfl, rfl⟩
    rw [norm_stft_gaussianWindow_paperHermiteLp]
    simp [hermitePeakValue]
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hrad : Real.sqrt (u ^ 2 + v ^ 2) = (1 + r) * Real.sqrt ((k : ℝ) / Real.pi) := by
      linarith
    have h1r_nn : 0 ≤ 1 + r := by
      have hpos : 0 < Real.sqrt ((k : ℝ) / Real.pi) := Real.sqrt_pos.mpr (by positivity)
      exact nonneg_of_mul_nonneg_left (hrad ▸ Real.sqrt_nonneg _) hpos
    rw [norm_stft_gaussianWindow_paperHermiteLp,
      hermitePeakValue_eq_exp_mul_rpow_div_sqrt_factorial]
    set z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    have hz_norm : ‖z‖ = (1 + r) * Real.sqrt ((k : ℝ) / Real.pi) := by
      have hz0 : ‖z‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [z, sq]
      rw [hz0, hrad]
    have hz_sq : ‖z‖ ^ 2 = (1 + r) ^ 2 * ((k : ℝ) / Real.pi) := by
      rw [hz_norm, mul_pow, Real.sq_sqrt (by positivity)]
    have hpow_z : Real.pi ^ ((k : ℝ) / 2) * ‖z‖ ^ k =
        (1 + r) ^ k * (k : ℝ) ^ ((k : ℝ) / 2) := by
      rw [hz_norm, mul_pow, mul_left_comm, ← Real.rpow_natCast (Real.sqrt _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
        ← Real.mul_rpow Real.pi_pos.le (by positivity), mul_div_cancel₀ _ Real.pi_ne_zero]
    have hexp_z : Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2) =
        Real.exp (-(k : ℝ) / 2) * Real.exp (-((k : ℝ) * (r + r ^ 2 / 2))) := by
      rw [← Real.exp_add]
      congr 1
      rw [hz_sq]
      field_simp [Real.pi_ne_zero]
      ring
    have hfac_ne : Real.sqrt (k.factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))).ne'
    have hkr_ne : (k : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
    have hexp_ne : Real.exp (-(k : ℝ) / 2) ≠ 0 := (Real.exp_pos _).ne'
    rw [hpow_z, hexp_z, Real.exp_neg, div_eq_mul_inv ((1 + r) ^ k) _]
    field_simp [hfac_ne, hkr_ne, hexp_ne]

end Papers.arxiv_2105_02471
