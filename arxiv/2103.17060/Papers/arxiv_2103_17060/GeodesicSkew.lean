module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masanari Kimura, Hideitsu Hino,
   "$\alpha$-Geodesical Skew Divergence", arXiv:2103.17060 (v4),
   https://arxiv.org/abs/2103.17060, DOI: https://doi.org/10.3390/e23050528. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_17060.Defs

/-!
# $f$-Interpolation and $\alpha$-Geodesical Skew Divergence

This module formalizes $f$-interpolation, discrete $\alpha$-divergence, $\alpha$- and dual
$(-\alpha)$-representations, normalized $\alpha$-geodesics, the $\alpha$-geodesical skew divergence
$D_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert q]$, its symmetrization
$\bar{D}_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert q]$, and all closed-form special-parameter
identities from Section 2 of Kimura and Hino, *$\alpha$-Geodesical Skew Divergence*,
`arXiv:2103.17060v4`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_17060.fMeanGen`, `Papers.arxiv_2103_17060.fMeanGenInv`,
  `Papers.arxiv_2103_17060.fInterp`: the $f$-mean generator $f_\alpha$, its inverse on
  $(0,\infty)$, and the $f$-interpolation $m_f^{(\lambda,\alpha)}(a,b)$, together with closed forms
  at $\alpha \in \{1, -1, 0, 3\}$.
- `Papers.arxiv_2103_17060.alphaDivergenceVec`, `Papers.arxiv_2103_17060.alphaRepr`,
  `Papers.arxiv_2103_17060.dualEtaFromTheta`, `Papers.arxiv_2103_17060.alphaGeodesicVec`:
  discrete $\alpha$-divergence, $\alpha$- and dual $(-\alpha)$-representations, and normalized
  $\alpha$-geodesics.
- `Papers.arxiv_2103_17060.alphaGeodesicSkewIntegrand`,
  `Papers.arxiv_2103_17060.alphaGeodesicSkewDiv`,
  `Papers.arxiv_2103_17060.symmAlphaGeodesicSkewDiv`: $\alpha$-geodesical skew divergence
  $D_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert q]$, its symmetrization
  $\bar{D}_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert q]$, and special-parameter reductions.

## Source correspondence

- `preprint.tex` lines 182–226 (`Definition 2.1`, eq. 10):
  $f$-interpolation and special $\alpha$-values.
- `preprint.tex` lines 391–399, 433–471 (`Definitions 2.7–2.9`): $\alpha$-divergence,
  $\alpha$-representation, dual coordinate $\eta_i$, and $\alpha$-geodesic.
- `preprint.tex` lines 478–523 (`Definitions 2.10–2.11`): $\alpha$-geodesical skew divergence,
  symmetrized $\alpha$-geodesical skew divergence, and special-case reductions.

## Formalization Notes

In `preprint.tex` line 453 (`Definition 2.9`), the normalizing factor of the discrete
$\alpha$-geodesic is written self-referentially as $c(t) = 1 / \sum_{i=1}^n r_i(t)$ after writing
$r_i(t) = c(t) f_\alpha^{-1}((1-t)f_\alpha(p_i) + t f_\alpha(q_i))$; `alphaGeodesicVec` normalizes
by the unnormalized $f$-interpolation sum $\sum_j m_f^{(t,\alpha)}(p_j, q_j)$ so that
$\sum_i r_i(t) = 1$. In `preprint.tex` line 496, the $\alpha = 3$ display writes
$D_{\mathrm{GS}}^{(3,\lambda)}[p \Vert q] = D_{\mathrm{S}}^{(\lambda)}[p \Vert q] + H(p) + H(q)$;
expanding $m_f^{(\lambda,3)}(p,q) = ((1-\lambda)p^{-1} + \lambda q^{-1})^{-1}$ cancels $\log p$
and yields $\int p \log((\lambda p + (1-\lambda)q)/q) \, d\mu$
(`alphaGeodesicSkewDiv_three_left`, with counterexample in `Properties.lean`).
-/

public section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2103_17060

section FInterpolationAndGeodesicSkew

/-- Generator $f_\alpha(x)$ of the $f$-mean (`preprint.tex` lines 194–197):
$f_\alpha(x) = \log x$ if $\alpha = 1$ and $x^{(1-\alpha)/2}$ if $\alpha \neq 1$. -/
@[nolint defsWithUnderscore]
noncomputable def fMeanGen (α x : ℝ) : ℝ :=
  if α = 1 then Real.log x else x ^ ((1 - α) / 2)

theorem fMeanGen_def (α x : ℝ) :
    fMeanGen α x = if α = 1 then Real.log x else x ^ ((1 - α) / 2) := by
  rfl

@[simp]
theorem fMeanGen_one (x : ℝ) : fMeanGen 1 x = Real.log x := by
  simp [fMeanGen]

theorem fMeanGen_of_ne_one {α : ℝ} (hα : α ≠ 1) (x : ℝ) :
    fMeanGen α x = x ^ ((1 - α) / 2) := by
  simp [fMeanGen, hα]

/-- Inverse generator $f_\alpha^{-1}(y)$ on $(0, \infty)$ (or $\mathbb{R}$ when $\alpha = 1$):
$\exp y$ if $\alpha = 1$ and $y^{2/(1-\alpha)}$ if $\alpha \neq 1$. -/
@[nolint defsWithUnderscore]
noncomputable def fMeanGenInv (α y : ℝ) : ℝ :=
  if α = 1 then Real.exp y else y ^ (2 / (1 - α))

theorem fMeanGenInv_def (α y : ℝ) :
    fMeanGenInv α y = if α = 1 then Real.exp y else y ^ (2 / (1 - α)) := by
  rfl

@[simp]
theorem fMeanGenInv_one (y : ℝ) : fMeanGenInv 1 y = Real.exp y := by
  simp [fMeanGenInv]

theorem fMeanGenInv_of_ne_one {α : ℝ} (hα : α ≠ 1) (y : ℝ) :
    fMeanGenInv α y = y ^ (2 / (1 - α)) := by
  simp [fMeanGenInv, hα]

/-- Two-sided inverse identity $f_\alpha^{-1}(f_\alpha(x)) = x$ for $x > 0$. -/
@[simp]
theorem fMeanGenInv_fMeanGen (α : ℝ) {x : ℝ} (hx : 0 < x) :
    fMeanGenInv α (fMeanGen α x) = x := by
  by_cases hα : α = 1
  · simp [hα, Real.exp_log hx]
  · have hne : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
    have hexp : (1 - α) / 2 * (2 / (1 - α)) = 1 := by
      field_simp [hne]
    rw [fMeanGen_of_ne_one hα, fMeanGenInv_of_ne_one hα, ← Real.rpow_mul hx.le, hexp,
      Real.rpow_one]

/-- Right inverse identity $f_\alpha(f_\alpha^{-1}(y)) = y$ for $y > 0$ (and all $y$ when
$\alpha = 1$). -/
@[simp]
theorem fMeanGen_fMeanGenInv (α : ℝ) {y : ℝ} (hy : 0 < y) :
    fMeanGen α (fMeanGenInv α y) = y := by
  by_cases hα : α = 1
  · simp [hα]
  · have hne : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
    have hexp : 2 / (1 - α) * ((1 - α) / 2) = 1 := by
      field_simp [hne]
    rw [fMeanGenInv_of_ne_one hα, fMeanGen_of_ne_one hα, ← Real.rpow_mul hy.le, hexp,
      Real.rpow_one]

/-- The $f$-interpolation $m_f^{(\lambda,\alpha)}(a,b) =
f_\alpha^{-1}((1-\lambda)f_\alpha(a) + \lambda f_\alpha(b))$ (`preprint.tex` Eq. (10), line 188).
-/
@[nolint defsWithUnderscore]
noncomputable def fInterp (lam α a b : ℝ) : ℝ :=
  fMeanGenInv α ((1 - lam) * fMeanGen α a + lam * fMeanGen α b)

theorem fInterp_def (lam α a b : ℝ) :
    fInterp lam α a b = fMeanGenInv α ((1 - lam) * fMeanGen α a + lam * fMeanGen α b) := by
  rfl

/-- Endpoint evaluation $m_f^{(0,\alpha)}(a,b) = a$ for $a > 0$. -/
@[simp]
theorem fInterp_zero_left (α : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    fInterp 0 α a b = a := by
  simp [fInterp, ha]

/-- Endpoint evaluation $m_f^{(1,\alpha)}(a,b) = b$ for $b > 0$. -/
@[simp]
theorem fInterp_one_left (α a : ℝ) {b : ℝ} (hb : 0 < b) :
    fInterp 1 α a b = b := by
  simp [fInterp, hb]

/-- Idempotence $m_f^{(\lambda,\alpha)}(a,a) = a$ for $a > 0$. -/
@[simp]
theorem fInterp_self (lam α : ℝ) {a : ℝ} (ha : 0 < a) :
    fInterp lam α a a = a := by
  have h : (1 - lam) * fMeanGen α a + lam * fMeanGen α a = fMeanGen α a := by ring
  rw [fInterp, h, fMeanGenInv_fMeanGen α ha]

/-- Weight-reflection symmetry $m_f^{(1-\lambda,\alpha)}(a,b) = m_f^{(\lambda,\alpha)}(b,a)$. -/
theorem fInterp_one_sub (lam α a b : ℝ) :
    fInterp (1 - lam) α a b = fInterp lam α b a := by
  rw [fInterp, fInterp]
  congr 1
  ring

/-- Special case $\alpha = 1$ ($e$-mixture / geometric interpolation, `preprint.tex` line 220). -/
theorem fInterp_one (lam a b : ℝ) :
    fInterp lam 1 a b = Real.exp ((1 - lam) * Real.log a + lam * Real.log b) := by
  simp [fInterp]

/-- Multiplicative power form $m_f^{(\lambda,1)}(a,b) = a^{1-\lambda} b^\lambda$ for $a, b > 0$. -/
theorem fInterp_one_eq_rpow (lam : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    fInterp lam 1 a b = a ^ (1 - lam) * b ^ lam := by
  rw [fInterp_one, Real.exp_add, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb,
    mul_comm (Real.log a), mul_comm (Real.log b)]

/-- Special case $\alpha = -1$ ($m$-mixture / arithmetic interpolation, `preprint.tex` line 221)
for $a, b > 0$ and $\lambda \in [0, 1]$. -/
theorem fInterp_neg_one {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    fInterp lam (-1) a b = (1 - lam) * a + lam * b := by
  have hpos : 0 ≤ (1 - lam) * a + lam * b :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hlam.2) ha.le) (mul_nonneg hlam.1 hb.le)
  rw [fInterp, fMeanGen_of_ne_one (by norm_num), fMeanGen_of_ne_one (by norm_num),
    fMeanGenInv_of_ne_one (by norm_num)]
  have hexp : (1 - (-1 : ℝ)) / 2 = 1 := by ring
  have hexp2 : (2 : ℝ) / (1 - (-1)) = 1 := by ring
  rw [hexp, Real.rpow_one, Real.rpow_one, hexp2, Real.rpow_one]

/-- Special case $\alpha = 0$ (Hellinger / root interpolation, `preprint.tex` line 222). -/
theorem fInterp_zero_alpha (lam a b : ℝ) :
    fInterp lam 0 a b = ((1 - lam) * √a + lam * √b) ^ 2 := by
  rw [fInterp, fMeanGen_of_ne_one zero_ne_one, fMeanGen_of_ne_one zero_ne_one,
    fMeanGenInv_of_ne_one zero_ne_one]
  have hexp : (1 - (0 : ℝ)) / 2 = 1 / 2 := by ring
  have hexp2 : (2 : ℝ) / (1 - 0) = (2 : ℕ) := by norm_num
  rw [hexp, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hexp2, Real.rpow_natCast]

/-- Special case $\alpha = 3$ (harmonic interpolation, `preprint.tex` line 223). -/
theorem fInterp_three (lam a b : ℝ) :
    fInterp lam 3 a b = ((1 - lam) * a⁻¹ + lam * b⁻¹)⁻¹ := by
  rw [fInterp, fMeanGen_of_ne_one (by norm_num), fMeanGen_of_ne_one (by norm_num),
    fMeanGenInv_of_ne_one (by norm_num)]
  have hexp1 : (1 - (3 : ℝ)) / 2 = -1 := by ring
  have hexp2 : (2 : ℝ) / (1 - 3) = -1 := by ring
  rw [hexp1, Real.rpow_neg_one, Real.rpow_neg_one, hexp2, Real.rpow_neg_one]

/-- Amari's discrete $\alpha$-divergence
$D_\alpha[\bm{p} \Vert \bm{q}] = \frac{4}{1-\alpha^2}\big(1 - \sum_i p_i^{(1-\alpha)/2}
q_i^{(1+\alpha)/2}\big)$ for $\alpha \neq \pm 1$ (`preprint.tex` line 396). -/
@[nolint defsWithUnderscore]
noncomputable def alphaDivergenceVec {ι : Type*} [Fintype ι] (α : ℝ) (p q : ι → ℝ) : ℝ :=
  (4 / (1 - α ^ 2)) * (1 - ∑ i : ι, p i ^ ((1 - α) / 2) * q i ^ ((1 + α) / 2))

theorem alphaDivergenceVec_def {ι : Type*} [Fintype ι] (α : ℝ) (p q : ι → ℝ) :
    alphaDivergenceVec α p q =
      (4 / (1 - α ^ 2)) * (1 - ∑ i : ι, p i ^ ((1 - α) / 2) * q i ^ ((1 + α) / 2)) := by
  rfl

/-- The $\alpha$-representation coordinate $\theta^i = f_\alpha(m_i)$ of a positive vector $m$
(`preprint.tex` line 437). -/
@[nolint defsWithUnderscore]
noncomputable def alphaRepr {ι : Type*} (α : ℝ) (m : ι → ℝ) (i : ι) : ℝ :=
  fMeanGen α (m i)

@[simp]
theorem alphaRepr_apply {ι : Type*} (α : ℝ) (m : ι → ℝ) (i : ι) :
    alphaRepr α m i = fMeanGen α (m i) := by
  rfl

/-- Dual $(-\alpha)$-coordinate $\eta_i = (\theta^i)^{(1+\alpha)/(1-\alpha)}$ (`preprint.tex`
line 468), which coincides with $f_{-\alpha}(m_i)$ for $\alpha \neq \pm 1$ and $m_i > 0$. -/
@[nolint defsWithUnderscore]
noncomputable def dualEtaFromTheta {ι : Type*} (α : ℝ) (θ : ι → ℝ) (i : ι) : ℝ :=
  (θ i) ^ ((1 + α) / (1 - α))

@[simp]
theorem dualEtaFromTheta_apply {ι : Type*} (α : ℝ) (θ : ι → ℝ) (i : ι) :
    dualEtaFromTheta α θ i = (θ i) ^ ((1 + α) / (1 - α)) := by
  rfl

/-- Compatibility $\eta_i = (\theta^i)^{(1+\alpha)/(1-\alpha)} = f_{-\alpha}(m_i)$ for
$\alpha \neq \pm 1$ and $m_i > 0$. -/
theorem dualEtaFromTheta_alphaRepr {ι : Type*} {α : ℝ} (hα1 : α ≠ 1) (hαn1 : α ≠ -1)
    {m : ι → ℝ} (hm : ∀ i, 0 < m i) (i : ι) :
    dualEtaFromTheta α (alphaRepr α m) i = alphaRepr (-α) m i := by
  have hne : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
  have hneg : -α ≠ 1 := fun h ↦ hαn1 (by linarith)
  rw [dualEtaFromTheta_apply, alphaRepr_apply, alphaRepr_apply, fMeanGen_of_ne_one hα1,
    fMeanGen_of_ne_one hneg, ← Real.rpow_mul (hm i).le]
  congr 1
  field_simp [hne]
  ring

/-- Normalized discrete $\alpha$-geodesic $r_i(t) = c(t) m_f^{(t,\alpha)}(p_i, q_i)$ with
$c(t) = \big(\sum_j m_f^{(t,\alpha)}(p_j, q_j)\big)^{-1}$ (`preprint.tex` lines 442–456). -/
@[nolint defsWithUnderscore]
noncomputable def alphaGeodesicVec {ι : Type*} [Fintype ι] (t α : ℝ) (p q : ι → ℝ) (i : ι) : ℝ :=
  fInterp t α (p i) (q i) / ∑ j : ι, fInterp t α (p j) (q j)

theorem alphaGeodesicVec_def {ι : Type*} [Fintype ι] (t α : ℝ) (p q : ι → ℝ) (i : ι) :
    alphaGeodesicVec t α p q i = fInterp t α (p i) (q i) / ∑ j : ι, fInterp t α (p j) (q j) := by
  rfl

/-- Pointwise integrand $p(x) \log(p(x) / m_f^{(\lambda,\alpha)}(p(x), q(x)))$ of the
$\alpha$-geodesical skew divergence. -/
@[nolint defsWithUnderscore]
noncomputable def alphaGeodesicSkewIntegrand {X : Type*} (α lam : ℝ) (p q : X → ℝ) (x : X) : ℝ :=
  p x * Real.log (p x / fInterp lam α (p x) (q x))

@[simp]
theorem alphaGeodesicSkewIntegrand_apply {X : Type*} (α lam : ℝ) (p q : X → ℝ) (x : X) :
    alphaGeodesicSkewIntegrand α lam p q x =
      p x * Real.log (p x / fInterp lam α (p x) (q x)) := by
  rfl

section GeodesicSkewMeasure

variable {X : Type*} [MeasurableSpace X]

/-- The $\alpha$-geodesical skew divergence
$D_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert q] =
\int_{\mathcal{X}} p \log(p / m_f^{(\lambda,\alpha)}(p,q)) \, d\mu$
between strictly positive probability densities $p, q \in \mathcal{P}(\mu)$
(`preprint.tex` lines 478–487). -/
@[nolint defsWithUnderscore]
noncomputable def alphaGeodesicSkewDiv {μ : Measure X} (α lam : ℝ) (p q : PosProbDensity μ) : ℝ :=
  ∫ x, alphaGeodesicSkewIntegrand α lam p q x ∂μ

theorem alphaGeodesicSkewDiv_def {μ : Measure X} (α lam : ℝ) (p q : PosProbDensity μ) :
    alphaGeodesicSkewDiv α lam p q =
      ∫ x, p x * Real.log (p x / fInterp lam α (p x) (q x)) ∂μ := by
  rfl

/-- Integral representation of `alphaGeodesicSkewDiv` directly over `alphaGeodesicSkewIntegrand`. -/
theorem alphaGeodesicSkewDiv_eq_integral_integrand {μ : Measure X} (α lam : ℝ)
    (p q : PosProbDensity μ) :
    alphaGeodesicSkewDiv α lam p q = ∫ x, alphaGeodesicSkewIntegrand α lam p q x ∂μ := by
  rfl

/-- Symmetrized $\alpha$-geodesical skew divergence
$\bar{D}_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert q] =
\frac{1}{2}\big(D_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert q] +
D_{\mathrm{GS}}^{(\alpha,\lambda)}[q \Vert p]\big)$ (`preprint.tex` lines 506–514). -/
@[nolint defsWithUnderscore]
noncomputable def symmAlphaGeodesicSkewDiv {μ : Measure X} (α lam : ℝ)
    (p q : PosProbDensity μ) : ℝ :=
  2⁻¹ * (alphaGeodesicSkewDiv α lam p q + alphaGeodesicSkewDiv α lam q p)

theorem symmAlphaGeodesicSkewDiv_def {μ : Measure X} (α lam : ℝ) (p q : PosProbDensity μ) :
    symmAlphaGeodesicSkewDiv α lam p q =
      2⁻¹ * (alphaGeodesicSkewDiv α lam p q + alphaGeodesicSkewDiv α lam q p) := by
  rfl

/-- Symmetry $\bar{D}_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert q] =
\bar{D}_{\mathrm{GS}}^{(\alpha,\lambda)}[q \Vert p]$. -/
theorem symmAlphaGeodesicSkewDiv_comm {μ : Measure X} (α lam : ℝ) (p q : PosProbDensity μ) :
    symmAlphaGeodesicSkewDiv α lam p q = symmAlphaGeodesicSkewDiv α lam q p := by
  rw [symmAlphaGeodesicSkewDiv_def, symmAlphaGeodesicSkewDiv_def, add_comm]

/-- Self-divergence $D_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert p] = 0$. -/
@[simp]
theorem alphaGeodesicSkewDiv_self {μ : Measure X} (α lam : ℝ) (p : PosProbDensity μ) :
    alphaGeodesicSkewDiv α lam p p = 0 := by
  rw [alphaGeodesicSkewDiv_def]
  have h : (fun x ↦ p x * Real.log (p x / fInterp lam α (p x) (p x))) = fun _ ↦ 0 := by
    ext x
    rw [fInterp_self lam α (p.pos x), div_self (p.ne_zero x), Real.log_one, mul_zero]
  rw [h, integral_zero]

@[simp]
theorem symmAlphaGeodesicSkewDiv_self {μ : Measure X} (α lam : ℝ) (p : PosProbDensity μ) :
    symmAlphaGeodesicSkewDiv α lam p p = 0 := by
  simp [symmAlphaGeodesicSkewDiv_def]

/-- Special case $\lambda = 1$:
$D_{\mathrm{GS}}^{(\alpha,1)}[p \Vert q] = D_{\mathrm{KL}}[p \Vert q]$
(`preprint.tex` line 491). -/
@[simp]
theorem alphaGeodesicSkewDiv_one_right {μ : Measure X} (α : ℝ) (p q : PosProbDensity μ) :
    alphaGeodesicSkewDiv α 1 p q = klIntegral μ p q := by
  rw [alphaGeodesicSkewDiv_def, klIntegral_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [fInterp_one_left α (p x) (q.pos x)]

/-- Special case $\lambda = 0$: $D_{\mathrm{GS}}^{(\alpha,0)}[p \Vert q] = 0$
(`preprint.tex` line 492). -/
@[simp]
theorem alphaGeodesicSkewDiv_zero_right {μ : Measure X} (α : ℝ) (p q : PosProbDensity μ) :
    alphaGeodesicSkewDiv α 0 p q = 0 := by
  rw [alphaGeodesicSkewDiv_def]
  have h : (fun x ↦ p x * Real.log (p x / fInterp 0 α (p x) (q x))) = fun _ ↦ 0 := by
    ext x
    rw [fInterp_zero_left α (p.pos x), div_self (p.ne_zero x), Real.log_one, mul_zero]
  rw [h, integral_zero]

/-- Special case $\alpha = 1$: $D_{\mathrm{GS}}^{(1,\lambda)}[p \Vert q] =
\lambda D_{\mathrm{KL}}[p \Vert q]$ (`preprint.tex` lines 493 and 825–833). -/
theorem alphaGeodesicSkewDiv_one_left {μ : Measure X} (lam : ℝ) (p q : PosProbDensity μ) :
    alphaGeodesicSkewDiv 1 lam p q = lam * klIntegral μ p q := by
  rw [alphaGeodesicSkewDiv_def, klIntegral_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hm_pos : 0 < Real.exp ((1 - lam) * Real.log (p x) + lam * Real.log (q x)) := Real.exp_pos _
  rw [fInterp_one, Real.log_div (p.ne_zero x) hm_pos.ne', Real.log_exp,
    Real.log_div (p.ne_zero x) (q.ne_zero x)]
  ring

/-- Special case $\alpha = -1$: $D_{\mathrm{GS}}^{(-1,\lambda)}[p \Vert q] =
D_{\mathrm{S}}^{(\lambda)}[p \Vert q]$ (`preprint.tex` line 494). -/
theorem alphaGeodesicSkewDiv_neg_one_left {μ : Measure X} {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (p q : PosProbDensity μ) :
    alphaGeodesicSkewDiv (-1) lam p q = skewIntegral μ lam p q := by
  rw [alphaGeodesicSkewDiv_def, skewIntegral_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [fInterp_neg_one hlam (p.pos x) (q.pos x)]

/-- Special case $\alpha = 0$: $D_{\mathrm{GS}}^{(0,\lambda)}[p \Vert q] =
\int p \log(p / ((1-\lambda)\sqrt{p} + \lambda\sqrt{q})^2) \, d\mu$ (`preprint.tex` line 495). -/
theorem alphaGeodesicSkewDiv_zero_left {μ : Measure X} (lam : ℝ)
    (p q : PosProbDensity μ) :
    alphaGeodesicSkewDiv 0 lam p q =
      ∫ x, p x * Real.log (p x / ((1 - lam) * √(p x) + lam * √(q x)) ^ 2) ∂μ := by
  rw [alphaGeodesicSkewDiv_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [fInterp_zero_alpha lam (p x) (q x)]

/-- Exact closed form at $\alpha = 3$ (repaired `preprint.tex` line 496):
$D_{\mathrm{GS}}^{(3,\lambda)}[p \Vert q] =
\int p \log\big(\frac{\lambda p + (1-\lambda) q}{q}\big) \, d\mu$. -/
theorem alphaGeodesicSkewDiv_three_left {μ : Measure X} (lam : ℝ)
    (p q : PosProbDensity μ) :
    alphaGeodesicSkewDiv 3 lam p q =
      ∫ x, p x * Real.log ((lam * p x + (1 - lam) * q x) / q x) ∂μ := by
  rw [alphaGeodesicSkewDiv_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [fInterp_three lam (p x) (q x)]
  congr 2
  have hp : p x ≠ 0 := p.ne_zero x
  have hq : q x ≠ 0 := q.ne_zero x
  field_simp [hp, hq]
  ring

/-- Symmetrized special case $\lambda = 1$: half of Jeffreys divergence
(`preprint.tex` line 518). -/
theorem symmAlphaGeodesicSkewDiv_one_right {μ : Measure X} (α : ℝ) (p q : PosProbDensity μ) :
    symmAlphaGeodesicSkewDiv α 1 p q = 2⁻¹ * (klIntegral μ p q + klIntegral μ q p) := by
  simp [symmAlphaGeodesicSkewDiv_def]

/-- Symmetrized special case $\alpha = -1, \lambda = 1/2$: exact agreement with the canonical
Jensen–Shannon divergence $D_{\mathrm{JS}}[p \Vert q]$ (`preprint.tex` line 519). -/
theorem symmAlphaGeodesicSkewDiv_neg_one_half {μ : Measure X} (p q : PosProbDensity μ) :
    symmAlphaGeodesicSkewDiv (-1) (2⁻¹ : ℝ) p q = jensenShannonDivergence p q := by
  have hlam : (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [symmAlphaGeodesicSkewDiv_def, alphaGeodesicSkewDiv_neg_one_left hlam,
    alphaGeodesicSkewDiv_neg_one_left hlam,
    jensenShannonDivergence_eq_half_add_klIntegral p q hlam, skewIntegral_def, skewIntegral_def,
    klIntegral_def, klIntegral_def]
  have h1 : (∫ x, p x * Real.log (p x / ((1 - 2⁻¹) * p x + 2⁻¹ * q x)) ∂μ) =
      ∫ x, p x * Real.log (p x / (p.mix 2⁻¹ hlam q) x) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [PosProbDensity.mix_apply]
  have h2 : (∫ x, q x * Real.log (q x / ((1 - 2⁻¹) * q x + 2⁻¹ * p x)) ∂μ) =
      ∫ x, q x * Real.log (q x / (p.mix 2⁻¹ hlam q) x) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [PosProbDensity.mix_apply]
    congr 3
    ring
  rw [h1, h2]

/-- Symmetrized special case $\alpha = -1$: the $\lambda$-Jensen–Shannon divergence
(`preprint.tex` line 520). -/
theorem symmAlphaGeodesicSkewDiv_neg_one_left {μ : Measure X} {lam : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) (p q : PosProbDensity μ) :
    symmAlphaGeodesicSkewDiv (-1) lam p q =
      2⁻¹ * (skewIntegral μ lam p q + skewIntegral μ lam q p) := by
  rw [symmAlphaGeodesicSkewDiv_def, alphaGeodesicSkewDiv_neg_one_left hlam,
    alphaGeodesicSkewDiv_neg_one_left hlam]

end GeodesicSkewMeasure

end FInterpolationAndGeodesicSkew

end Papers.arxiv_2103_17060
