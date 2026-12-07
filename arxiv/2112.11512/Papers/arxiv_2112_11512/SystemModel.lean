module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianxiong Wang, Mihai-Alin Badiu, Gaojie
   Chen, Justin P. Coon, "Performance Analysis of IOS-Assisted NOMA System with Channel
   Correlation and Phase Errors", arXiv:2112.11512 (v2), https://arxiv.org/abs/2112.11512.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.VonMises.Basic

/-!
# System Model for IOS-Assisted NOMA with Channel Correlation and Phase Errors

Formalization in Lean under standard Lean axioms of the system model of Wang, Badiu, Chen, and Coon
(arXiv:2112.11512v2): intelligent omni-surface (IOS) planar rectangular array geometry,
transmitting and reflecting diagonal phase-shift matrices, passive lossless energy conservation,
far-field plane-wave small-scale Rayleigh fading with spatial sinc correlation (including linear
half-wavelength uncorrelation), large-scale distance-dependent pathloss, NOMA and OMA signal and
SINR/SNR models, co-phasing optimality, von Mises channel-estimation and uniform quantization
phase-error models with their trigonometric moments, and post-adjustment composite channel gains
and average achievable rates.

## Main declarations

* `Papers.arxiv_2112_11512.numElements`, `Papers.arxiv_2112_11512.elementArea`,
  `Papers.arxiv_2112_11512.elemYIndex`, `Papers.arxiv_2112_11512.elemZIndex`,
  `Papers.arxiv_2112_11512.elemCoord`: planar rectangular IOS geometry on the $yOz$-plane and
  element coordinates $\mathbf{a}_n = [0, y(n)l, z(n)w + l_0]$.
* `Papers.arxiv_2112_11512.transMatrix`, `Papers.arxiv_2112_11512.reflMatrix`,
  `Papers.arxiv_2112_11512.IsPassiveIOS`: transmitting and reflecting diagonal phase-shift
  coefficient matrices $\mathbf{\Theta}, \mathbf{\Psi}$ and lossless energy conservation
  $\alpha^2 + \beta^2 = 1$ ($\mathbf{\Theta}\mathbf{\Theta}^H + \mathbf{\Psi}\mathbf{\Psi}^H = I$).
* `Papers.arxiv_2112_11512.waveVector`, `Papers.arxiv_2112_11512.arrayResponseVec`,
  `Papers.arxiv_2112_11512.multipathFading`, `Papers.arxiv_2112_11512.spatialCorrEntry`,
  `Papers.arxiv_2112_11512.spatialCorrMatrix`,
  `Papers.arxiv_2112_11512.spatialCorrMatrix_linear_halfWavelength_eq_one`,
  `Papers.arxiv_2112_11512.spatialCorrMatrixComplex`,
  `Papers.arxiv_2112_11512.fadingLaw`: far-field wave vector $\mathbf{v}(\varrho, \varphi)$,
  multi-path array response and empirical covariance identity, spatial sinc correlation matrix
  $[\mathbf{R}]_{m,n} = \mathrm{sinc}(\frac{2\pi}{\lambda}\|\mathbf{a}_m - \mathbf{a}_n\|)$,
  identity covariance on integer half-wavelength linear arrays, and proper complex Gaussian fading
  law $\mathcal{CN}(\mathbf{0}_N, \mathbf{R})$.
* `Papers.arxiv_2112_11512.pathloss`: large-scale pathloss
  $\eta_u = \Lambda_u / (d_b^\chi d_u^\chi)$ and strict anti-monotonicity with distance.
* `Papers.arxiv_2112_11512.IsValidNOMAPower`, `Papers.arxiv_2112_11512.nomaTransmitSignal`,
  `Papers.arxiv_2112_11512.cascadedChannel`, `Papers.arxiv_2112_11512.receivedSignalT`,
  `Papers.arxiv_2112_11512.receivedSignalR`, `Papers.arxiv_2112_11512.transmitSNR`,
  `Papers.arxiv_2112_11512.rawSINR_TtoR`, `Papers.arxiv_2112_11512.rawSNR_T`,
  `Papers.arxiv_2112_11512.rawSINR_R`: NOMA superimposed signal, cascaded IOS channels, received
  signals, and pre-adjustment SINR and SNR expressions.
* `Papers.arxiv_2112_11512.optimalPhase`, `Papers.arxiv_2112_11512.realisticPhase`,
  `Papers.arxiv_2112_11512.norm_sq_cascadedChannel_le`,
  `Papers.arxiv_2112_11512.norm_sq_cascadedChannel_optimalPhase`,
  `Papers.arxiv_2112_11512.rawSNR_T_le_optimalPhase`,
  `Papers.arxiv_2112_11512.rawSINR_TtoR_le_optimalPhase`,
  `Papers.arxiv_2112_11512.rawSINR_R_le_optimalPhase`: co-phasing phase shifts and proof that
  co-phasing maximizes the cascaded channel gain and all three user SNRs/SINRs.
* `Papers.arxiv_2112_11512.vonMisesPhaseErrorPDF`,
  `Papers.arxiv_2112_11512.vonMisesPhaseFactor`,
  `Papers.arxiv_2112_11512.quantizationHalfWidth`,
  `Papers.arxiv_2112_11512.quantizationPhaseErrorPDF`,
  `Papers.arxiv_2112_11512.quantizationPhaseFactor`: von Mises channel-estimation and $b$-bit
  uniform quantization phase-error densities, normalization on $[-\pi, \pi]$, and first cosine
  and sine trigonometric moments $\mathbb{E}[\cos \phi_n^u] = I_1(\kappa_u) / I_0(\kappa_u)$ and
  $\mathbb{E}[\cos \phi_n^u] = 2^b \sin(\pi / 2^b) / \pi$.
* `Papers.arxiv_2112_11512.compositeGain`, `Papers.arxiv_2112_11512.postSNR_T`,
  `Papers.arxiv_2112_11512.postSINR_TtoR`, `Papers.arxiv_2112_11512.postSINR_R`,
  `Papers.arxiv_2112_11512.rateLog2`, `Papers.arxiv_2112_11512.rateT`,
  `Papers.arxiv_2112_11512.rateR`, `Papers.arxiv_2112_11512.omaSNR`,
  `Papers.arxiv_2112_11512.omaRate`: post-adjustment composite channel gains $H_t, H_r$,
  trigonometric decomposition into diagonal and off-diagonal terms, NOMA average achievable rates
  $R_t, R_r$, and TDMA-based OMA benchmark SNRs and average achievable rates
  $\tilde{R}_t, \tilde{R}_r$.

## Source correspondence

* `irs.tex`, Section II (lines 146–315) and Footnote 5 (line 799):
  - Section II-A, Eq. (1)–(4): `numElements`, `elementArea`, `elemYIndex`,
    `elemZIndex`, `elemCoord`, `transMatrix`, `reflMatrix`, `IsPassiveIOS`.
  - Section II-B.1, Eq. (5)–(10b) and Footnote 5: `waveVector`,
    `arrayResponseVec`, `multipathFading`, `integral_multipathFading_outer`, `spatialCorrEntry`,
    `spatialCorrMatrix`, `spatialCorrMatrix_linear_mul_halfWavelength_eq_one`,
    `spatialCorrMatrix_linear_halfWavelength_eq_one`, `spatialCorrMatrixComplex`, `fadingLaw`.
  - Section II-B.2, Eq. (11): `pathloss`, `pathloss_pos`, `pathloss_lt_pathloss_of_lt`.
  - Section II-B.3, Eq. (12)–(16): `IsValidNOMAPower`, `nomaTransmitSignal`,
    `cascadedChannel`, `receivedSignalT`, `receivedSignalR`, `transmitSNR`, `rawSINR_TtoR`,
    `rawSNR_T`, `rawSINR_R`.
  - Section II-B.4, Eq. (17a)–(19) (and Eq. (32)–(33) moments): `optimalPhase`,
    `norm_sq_cascadedChannel_le`, `norm_sq_cascadedChannel_optimalPhase`, `realisticPhase`,
    `vonMisesPhaseErrorPDF`, `vonMisesPhaseFactor`, `integral_cos_mul_vonMisesPhaseErrorPDF`,
    `quantizationHalfWidth`, `quantizationPhaseErrorPDF`, `quantizationPhaseFactor`,
    `integral_cos_mul_quantizationPhaseErrorPDF_support`.
  - Section II-B.5 & Section II-C, Eq. (20a)–(25): `compositeGain`,
    `compositeGain_eq_add_sq`, `compositeGain_eq_diag_add_offDiag`, `postSNR_T`, `postSINR_TtoR`,
    `postSINR_R`, `rateLog2`, `rateT`, `rateR`, `omaSNR`, `omaRate`.

## Formalization Notes

* Section II-B.4, Eq. (17b) (`irs.tex`, line 261) prints
  $\bar{\psi}_n = -\arg(r_n) - \arg(g_n)$ instead of $-\arg(r_n) - \arg(h_n)$. Because User $R$'s
  cascaded channel is $\mathbf{r}^T \mathbf{\Psi} \mathbf{h}$, substituting $\arg(g_n)$ fails to
  co-phase $r_n h_n$ and strictly fails to maximize $\gamma_r$ in Eq. (16) (counterexample:
  `errata_eq17b_printed_psi_suboptimal`; sharp co-phasing optimum: `rawSINR_R_le_optimalPhase`).
* Section II-B.4 (`irs.tex`, line 271) writes curly braces
  $\{-\pi/2^b, \pi/2^b\}$ rather than the continuous interval $[-\pi/2^b, \pi/2^b]$ for the
  uniform $b$-bit quantization error support; a two-point uniform law has first cosine moment
  $\cos(\pi/2^b) < 2^b \sin(\pi/2^b)/\pi$ for all $b \ge 1$ (counterexample:
  `errata_quantization_twoPoint_lt_sinc`; continuous interval moment matching Eq. (33):
  `integral_cos_mul_quantizationPhaseErrorPDF_support`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Complex Matrix
open scoped Topology Real Matrix ComplexConjugate

namespace Papers.arxiv_2112_11512

/-! ### Section II-A: IOS Implementations (Eq. (1)–(4)) -/

/-- Total number of elements $N = N_h N_v$ of a planar rectangular IOS. -/
def numElements (N_h N_v : ℕ) : ℕ := N_h * N_v

/-- Unfolds `numElements`. -/
@[simp, grind =]
theorem numElements_def (N_h N_v : ℕ) : numElements N_h N_v = N_h * N_v := by rfl

/-- The total number of IOS elements is positive when $N_h > 0$ and $N_v > 0$. -/
theorem numElements_pos {N_h N_v : ℕ} (hNh : 0 < N_h) (hNv : 0 < N_v) :
    0 < numElements N_h N_v := Nat.mul_pos hNh hNv

/-- Area $S = l \times w$ of each rectangular IOS element. -/
def elementArea (l w : ℝ) : ℝ := l * w

/-- Unfolds `elementArea`. -/
@[simp, grind =]
theorem elementArea_def (l w : ℝ) : elementArea l w = l * w := by rfl

/-- The element area is positive when $l > 0$ and $w > 0$. -/
theorem elementArea_pos {l w : ℝ} (hl : 0 < l) (hw : 0 < w) : 0 < elementArea l w :=
  mul_pos hl hw

/-- Horizontal index $y(n) = (n - 1) \bmod N_h$ of the $n$-th (1-indexed) IOS element. -/
def elemYIndex (N_h n : ℕ) : ℕ := (n - 1) % N_h

/-- Vertical index $z(n) = \lfloor (n - 1) / N_h \rfloor$ of the $n$-th (1-indexed) IOS element. -/
def elemZIndex (N_h n : ℕ) : ℕ := (n - 1) / N_h

/-- Unfolds `elemYIndex`. -/
@[grind =]
theorem elemYIndex_def (N_h n : ℕ) : elemYIndex N_h n = (n - 1) % N_h := by rfl

/-- Unfolds `elemZIndex`. -/
@[grind =]
theorem elemZIndex_def (N_h n : ℕ) : elemZIndex N_h n = (n - 1) / N_h := by rfl

@[simp]
theorem elemYIndex_one (N_h : ℕ) : elemYIndex N_h 1 = 0 := by simp [elemYIndex]

@[simp]
theorem elemZIndex_one (N_h : ℕ) : elemZIndex N_h 1 = 0 := by simp [elemZIndex]

/-- Euclidean division decomposition $n - 1 = z(n) N_h + y(n)$ for the 1-indexed element $n$. -/
theorem elemZIndex_mul_add_elemYIndex (N_h n : ℕ) :
    elemZIndex N_h n * N_h + elemYIndex N_h n = n - 1 :=
  Nat.div_add_mod' (n - 1) N_h

/-- The horizontal index satisfies $y(n) < N_h$ whenever $N_h > 0$. -/
theorem elemYIndex_lt {N_h : ℕ} (hNh : 0 < N_h) (n : ℕ) : elemYIndex N_h n < N_h :=
  Nat.mod_lt (n - 1) hNh

/-- The vertical index satisfies $z(n) < N_v$ for every 1-indexed element $1 \le n \le N_h N_v$. -/
theorem elemZIndex_lt {N_h N_v n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ N_h * N_v) :
    elemZIndex N_h n < N_v := by
  rw [elemZIndex_def]; apply Nat.div_lt_of_lt_mul; omega

/-- Two 1-indexed elements have identical $(y(n), z(n))$ grid coordinates iff $m = n$. -/
theorem elemYZIndex_eq_iff {N_h m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (elemYIndex N_h m = elemYIndex N_h n ∧ elemZIndex N_h m = elemZIndex N_h n) ↔ m = n := by
  refine ⟨fun ⟨hy, hz⟩ ↦ ?_, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
  have h1 := elemZIndex_mul_add_elemYIndex N_h m
  have h2 := elemZIndex_mul_add_elemYIndex N_h n
  rw [hy, hz] at h1; omega

/-- The 2D index map $n \mapsto (y(n), z(n))$ is injective on $\{n \mid 1 \le n \le N_h N_v\}$. -/
theorem elemYZIndex_injOn (N_h N_v : ℕ) :
    Set.InjOn (fun n ↦ (elemYIndex N_h n, elemZIndex N_h n))
      {n | 1 ≤ n ∧ n ≤ N_h * N_v} := by
  intro m hm n hn hmn
  exact (elemYZIndex_eq_iff hm.1 hn.1).mp (Prod.mk.injEq .. ▸ hmn)

/-- Three-dimensional position vector $\mathbf{a}_n = [0, y(n)l, z(n)w + l_0] \in \mathbb{R}^3$ of
the $n$-th IOS element on the $yOz$-plane at building height $l_0$. -/
def elemCoord (N_h : ℕ) (l w l_0 : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, (elemYIndex N_h n : ℝ) * l, (elemZIndex N_h n : ℝ) * w + l_0]

/-- Unfolds `elemCoord`. -/
theorem elemCoord_def (N_h : ℕ) (l w l_0 : ℝ) (n : ℕ) :
    elemCoord N_h l w l_0 n =
      WithLp.toLp 2 ![0, (elemYIndex N_h n : ℝ) * l, (elemZIndex N_h n : ℝ) * w + l_0] := by rfl

@[simp]
theorem elemCoord_zero (N_h : ℕ) (l w l_0 : ℝ) (n : ℕ) : elemCoord N_h l w l_0 n 0 = 0 := by rfl

@[simp]
theorem elemCoord_one (N_h : ℕ) (l w l_0 : ℝ) (n : ℕ) :
    elemCoord N_h l w l_0 n 1 = (elemYIndex N_h n : ℝ) * l := by rfl

@[simp]
theorem elemCoord_two (N_h : ℕ) (l w l_0 : ℝ) (n : ℕ) :
    elemCoord N_h l w l_0 n 2 = (elemZIndex N_h n : ℝ) * w + l_0 := by rfl

/-- Squared Euclidean distance $\|\mathbf{a}_m - \mathbf{a}_n\|^2$ between IOS elements. -/
theorem norm_sub_elemCoord_sq (N_h : ℕ) (l w l_0 : ℝ) (m n : ℕ) :
    ‖elemCoord N_h l w l_0 m - elemCoord N_h l w l_0 n‖ ^ 2 =
      (((elemYIndex N_h m : ℝ) - elemYIndex N_h n) * l) ^ 2 +
        (((elemZIndex N_h m : ℝ) - elemZIndex N_h n) * w) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, elemCoord_zero, elemCoord_one, elemCoord_two, Real.norm_eq_abs, sq_abs]
  ring

/-- Euclidean distance $\|\mathbf{a}_m - \mathbf{a}_n\|$ between the $m$-th and $n$-th elements. -/
theorem norm_sub_elemCoord (N_h : ℕ) (l w l_0 : ℝ) (m n : ℕ) :
    ‖elemCoord N_h l w l_0 m - elemCoord N_h l w l_0 n‖ =
      Real.sqrt ((((elemYIndex N_h m : ℝ) - elemYIndex N_h n) * l) ^ 2 +
        (((elemZIndex N_h m : ℝ) - elemZIndex N_h n) * w) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_elemCoord_sq]

/-- Distance $\|\mathbf{a}_m - \mathbf{a}_n\|$ between 1-indexed elements vanishes iff $m = n$. -/
theorem norm_sub_elemCoord_eq_zero_iff {N_h m n : ℕ} {l w : ℝ} (l_0 : ℝ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hl : 0 < l) (hw : 0 < w) :
    ‖elemCoord N_h l w l_0 m - elemCoord N_h l w l_0 n‖ = 0 ↔ m = n := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hsq : ‖elemCoord N_h l w l_0 m - elemCoord N_h l w l_0 n‖ ^ 2 = 0 := by rw [h, sq, zero_mul]
  rw [norm_sub_elemCoord_sq] at hsq
  have hy2 : (((elemYIndex N_h m : ℝ) - elemYIndex N_h n) * l) ^ 2 = 0 := by
    nlinarith [sq_nonneg (((elemYIndex N_h m : ℝ) - elemYIndex N_h n) * l),
      sq_nonneg (((elemZIndex N_h m : ℝ) - elemZIndex N_h n) * w)]
  have hz2 : (((elemZIndex N_h m : ℝ) - elemZIndex N_h n) * w) ^ 2 = 0 := by
    nlinarith [sq_nonneg (((elemYIndex N_h m : ℝ) - elemYIndex N_h n) * l),
      sq_nonneg (((elemZIndex N_h m : ℝ) - elemZIndex N_h n) * w)]
  have hy : elemYIndex N_h m = elemYIndex N_h n :=
    Nat.cast_injective
      (sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp hy2)).resolve_right hl.ne'))
  have hz : elemZIndex N_h m = elemZIndex N_h n :=
    Nat.cast_injective
      (sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp hz2)).resolve_right hw.ne'))
  exact (elemYZIndex_eq_iff hm hn).mp ⟨hy, hz⟩

/-- Distinct 1-indexed IOS elements have strictly positive Euclidean distance when $l, w > 0$. -/
theorem norm_sub_elemCoord_pos_of_ne {N_h m n : ℕ} {l w : ℝ} (l_0 : ℝ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hl : 0 < l) (hw : 0 < w) (hmn : m ≠ n) :
    0 < ‖elemCoord N_h l w l_0 m - elemCoord N_h l w l_0 n‖ :=
  (norm_nonneg _).lt_of_ne' ((norm_sub_elemCoord_eq_zero_iff l_0 hm hn hl hw).not.mpr hmn)

/-- Transmitting coefficient diagonal matrix
$\mathbf{\Theta} = \alpha\,\mathrm{diag}(e^{j\theta_1}, \dots, e^{j\theta_N})$. -/
def transMatrix {ι : Type*} [DecidableEq ι] (α : ℝ) (θ : ι → ℝ) : Matrix ι ι ℂ :=
  (α : ℂ) • Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * (θ n : ℂ)))

/-- Reflecting coefficient diagonal matrix
$\mathbf{\Psi} = \beta\,\mathrm{diag}(e^{j\psi_1}, \dots, e^{j\psi_N})$. -/
def reflMatrix {ι : Type*} [DecidableEq ι] (β : ℝ) (psi : ι → ℝ) : Matrix ι ι ℂ :=
  (β : ℂ) • Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * (psi n : ℂ)))

/-- Unfolds `transMatrix`. -/
theorem transMatrix_def {ι : Type*} [DecidableEq ι] (α : ℝ) (θ : ι → ℝ) :
    transMatrix α θ =
      (α : ℂ) • Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * (θ n : ℂ))) := by rfl

/-- Unfolds `reflMatrix`. -/
theorem reflMatrix_def {ι : Type*} [DecidableEq ι] (β : ℝ) (psi : ι → ℝ) :
    reflMatrix β psi =
      (β : ℂ) • Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * (psi n : ℂ))) := by rfl

@[simp]
theorem transMatrix_apply_same {ι : Type*} [DecidableEq ι] (α : ℝ) (θ : ι → ℝ) (n : ι) :
    transMatrix α θ n n = (α : ℂ) * Complex.exp (Complex.I * (θ n : ℂ)) := by simp [transMatrix]

@[simp]
theorem transMatrix_apply_of_ne {ι : Type*} [DecidableEq ι] (α : ℝ) (θ : ι → ℝ) {m n : ι}
    (hmn : m ≠ n) : transMatrix α θ m n = 0 := by simp [transMatrix, hmn]

@[simp]
theorem reflMatrix_apply_same {ι : Type*} [DecidableEq ι] (β : ℝ) (psi : ι → ℝ) (n : ι) :
    reflMatrix β psi n n = (β : ℂ) * Complex.exp (Complex.I * (psi n : ℂ)) := by simp [reflMatrix]

@[simp]
theorem reflMatrix_apply_of_ne {ι : Type*} [DecidableEq ι] (β : ℝ) (psi : ι → ℝ) {m n : ι}
    (hmn : m ≠ n) : reflMatrix β psi m n = 0 := by simp [reflMatrix, hmn]

private theorem exp_I_mul_ofReal_mul_star (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) * star (Complex.exp (Complex.I * (x : ℂ))) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h : Complex.I * (x : ℂ) + (starRingEnd ℂ) (Complex.I * (x : ℂ)) = 0 := by simp
  rw [h, Complex.exp_zero]

/-- Product $\mathbf{\Theta}\mathbf{\Theta}^H = \alpha^2 \mathbf{I}_N$. -/
@[simp]
theorem transMatrix_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (θ : ι → ℝ) :
    transMatrix α θ * (transMatrix α θ)ᴴ = ((α ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  have hdiag : (Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (θ n : ℂ))) *
      (Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (θ n : ℂ)))ᴴ = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    ext m n
    by_cases hmn : m = n
    · subst hmn
      rw [diagonal_apply_eq, one_apply_eq, Pi.star_apply, exp_I_mul_ofReal_mul_star]
    · simp [hmn]
  rw [transMatrix_def, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hdiag, smul_smul]
  congr 1; simp [sq]

/-- Product $\mathbf{\Psi}\mathbf{\Psi}^H = \beta^2 \mathbf{I}_N$. -/
@[simp]
theorem reflMatrix_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ℝ) (psi : ι → ℝ) :
    reflMatrix β psi * (reflMatrix β psi)ᴴ = ((β ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) :=
  transMatrix_mul_conjTranspose β psi

/-- Passive lossless IOS energy conservation: $\alpha, \beta \ge 0$ and $\alpha^2 + \beta^2 = 1$. -/
def IsPassiveIOS (α β : ℝ) : Prop := 0 ≤ α ∧ 0 ≤ β ∧ α ^ 2 + β ^ 2 = 1

/-- Unfolds `IsPassiveIOS`. -/
@[simp, grind =]
theorem isPassiveIOS_def (α β : ℝ) :
    IsPassiveIOS α β ↔ 0 ≤ α ∧ 0 ≤ β ∧ α ^ 2 + β ^ 2 = 1 := by rfl

theorem IsPassiveIOS.alpha_nonneg {α β : ℝ} (h : IsPassiveIOS α β) : 0 ≤ α := h.1
theorem IsPassiveIOS.beta_nonneg {α β : ℝ} (h : IsPassiveIOS α β) : 0 ≤ β := h.2.1
theorem IsPassiveIOS.sq_add_sq {α β : ℝ} (h : IsPassiveIOS α β) : α ^ 2 + β ^ 2 = 1 := h.2.2

theorem IsPassiveIOS.alpha_le_one {α β : ℝ} (h : IsPassiveIOS α β) : α ≤ 1 := by
  nlinarith [h.1, h.2.2, sq_nonneg β]

theorem IsPassiveIOS.beta_le_one {α β : ℝ} (h : IsPassiveIOS α β) : β ≤ 1 := by
  nlinarith [h.2.1, h.2.2, sq_nonneg α]

/-- Energy conservation matrix identity $\mathbf{\Theta}\mathbf{\Theta}^H +
\mathbf{\Psi}\mathbf{\Psi}^H = \mathbf{I}_N$ for a passive lossless IOS. -/
theorem IsPassiveIOS.transMatrix_mul_conjTranspose_add_reflMatrix_mul_conjTranspose
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α β : ℝ} (h : IsPassiveIOS α β) (θ psi : ι → ℝ) :
    transMatrix α θ * (transMatrix α θ)ᴴ + reflMatrix β psi * (reflMatrix β psi)ᴴ = 1 := by
  rw [transMatrix_mul_conjTranspose, reflMatrix_mul_conjTranspose, ← add_smul]
  have h1 : ((α ^ 2 : ℝ) : ℂ) + ((β ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast h.sq_add_sq
  rw [h1, one_smul]

/-! ### Section II-B.1: Small Scale Fading (Eq. (5)–(10)) -/

/-- Far-field plane-wave wave vector
$\mathbf{v}(\varrho, \varphi) = \frac{2\pi}{\lambda}[\cos\varrho\cos\varphi,
\sin\varrho\cos\varphi, \sin\varphi] \in \mathbb{R}^3$. -/
def waveVector (lam varrho varphi : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ((2 * Real.pi / lam) : ℝ) •
    WithLp.toLp 2 ![Real.cos varrho * Real.cos varphi,
      Real.sin varrho * Real.cos varphi, Real.sin varphi]

/-- Unfolds `waveVector`. -/
theorem waveVector_def (lam varrho varphi : ℝ) :
    waveVector lam varrho varphi =
      ((2 * Real.pi / lam) : ℝ) •
        WithLp.toLp 2 ![Real.cos varrho * Real.cos varphi,
          Real.sin varrho * Real.cos varphi, Real.sin varphi] := by rfl

@[simp]
theorem waveVector_zero (lam varrho varphi : ℝ) :
    waveVector lam varrho varphi 0 = (2 * Real.pi / lam) * (Real.cos varrho * Real.cos varphi) :=
  by rfl

@[simp]
theorem waveVector_one (lam varrho varphi : ℝ) :
    waveVector lam varrho varphi 1 = (2 * Real.pi / lam) * (Real.sin varrho * Real.cos varphi) :=
  by rfl

@[simp]
theorem waveVector_two (lam varrho varphi : ℝ) :
    waveVector lam varrho varphi 2 = (2 * Real.pi / lam) * Real.sin varphi := by rfl

/-- The Euclidean norm of the wave vector $\mathbf{v}(\varrho, \varphi)$ is $2\pi / \lambda$. -/
theorem norm_waveVector {lam : ℝ} (hlam : 0 < lam) (varrho varphi : ℝ) :
    ‖waveVector lam varrho varphi‖ = 2 * Real.pi / lam := by
  have hpos : 0 < 2 * Real.pi / lam := div_pos Real.two_pi_pos hlam
  rw [waveVector_def, norm_smul, Real.norm_of_nonneg hpos.le]
  have hunit : ‖(WithLp.toLp 2 ![Real.cos varrho * Real.cos varphi,
      Real.sin varrho * Real.cos varphi, Real.sin varphi] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    have htrig : (Real.cos varrho * Real.cos varphi) ^ 2 +
        (Real.sin varrho * Real.cos varphi) ^ 2 + Real.sin varphi ^ 2 = 1 := by
      calc (Real.cos varrho * Real.cos varphi) ^ 2 +
            (Real.sin varrho * Real.cos varphi) ^ 2 + Real.sin varphi ^ 2
          = (Real.cos varrho ^ 2 + Real.sin varrho ^ 2) * Real.cos varphi ^ 2 +
              Real.sin varphi ^ 2 := by ring
        _ = 1 * Real.cos varphi ^ 2 + Real.sin varphi ^ 2 := by rw [Real.cos_sq_add_sin_sq]
        _ = 1 := by rw [one_mul, Real.cos_sq_add_sin_sq]
    rw [htrig, Real.sqrt_one]
  rw [hunit, mul_one]

/-- Far-field array response vector
$\hat{\mathbf{c}} = [\exp(j \langle \mathbf{v}, \mathbf{a}_1 \rangle), \dots,
\exp(j \langle \mathbf{v}, \mathbf{a}_N \rangle)]^T \in \mathbb{C}^N$. -/
def arrayResponseVec (N_h : ℕ) (l w l_0 lam varrho varphi : ℝ) (N : ℕ) : Fin N → ℂ :=
  fun n ↦ Complex.exp
    (Complex.I * (@inner ℝ _ _ (waveVector lam varrho varphi)
      (elemCoord N_h l w l_0 (n.val + 1)) : ℂ))

/-- Unfolds `arrayResponseVec`. -/
theorem arrayResponseVec_def (N_h : ℕ) (l w l_0 lam varrho varphi : ℝ) (N : ℕ) :
    arrayResponseVec N_h l w l_0 lam varrho varphi N =
      fun n ↦ Complex.exp
        (Complex.I * (@inner ℝ _ _ (waveVector lam varrho varphi)
          (elemCoord N_h l w l_0 (n.val + 1)) : ℂ)) := by rfl

theorem arrayResponseVec_apply (N_h : ℕ) (l w l_0 lam varrho varphi : ℝ) (N : ℕ) (n : Fin N) :
    arrayResponseVec N_h l w l_0 lam varrho varphi N n =
      Complex.exp
        (Complex.I * (@inner ℝ _ _ (waveVector lam varrho varphi)
          (elemCoord N_h l w l_0 (n.val + 1)) : ℂ)) := by rfl

/-- Every coordinate of the array response vector $\hat{\mathbf{c}}$ has unit modulus. -/
@[simp]
theorem norm_arrayResponseVec_apply (N_h : ℕ) (l w l_0 lam varrho varphi : ℝ) (N : ℕ)
    (n : Fin N) : ‖arrayResponseVec N_h l w l_0 lam varrho varphi N n‖ = 1 := by
  rw [arrayResponseVec_apply, mul_comm Complex.I]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Diagonal entry $\hat{c}_{k,n} \overline{\hat{c}_{k,n}} = 1$ of the array response outer
product. -/
theorem arrayResponseVec_mul_star_self (N_h : ℕ) (l w l_0 lam varrho varphi : ℝ) (N : ℕ)
    (n : Fin N) :
    arrayResponseVec N_h l w l_0 lam varrho varphi N n *
      star (arrayResponseVec N_h l w l_0 lam varrho varphi N n) = 1 :=
  exp_I_mul_ofReal_mul_star _

/-- Multi-path small-scale fading superposition
$\mathbf{h} = \sum_{k=1}^K \frac{l_k}{\sqrt{K}} \hat{\mathbf{c}}_k$ over $K$ paths. -/
def multipathFading {K N : ℕ} (l_coeff : Fin K → ℂ) (c_hat : Fin K → Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ ∑ k : Fin K, (l_coeff k / (Real.sqrt K : ℂ)) * c_hat k n

/-- Unfolds `multipathFading`. -/
theorem multipathFading_def {K N : ℕ} (l_coeff : Fin K → ℂ) (c_hat : Fin K → Fin N → ℂ) :
    multipathFading l_coeff c_hat =
      fun n ↦ ∑ k : Fin K, (l_coeff k / (Real.sqrt K : ℂ)) * c_hat k n := by rfl

@[simp]
theorem multipathFading_apply {K N : ℕ} (l_coeff : Fin K → ℂ) (c_hat : Fin K → Fin N → ℂ)
    (n : Fin N) :
    multipathFading l_coeff c_hat n =
      ∑ k : Fin K, (l_coeff k / (Real.sqrt K : ℂ)) * c_hat k n := by rfl

/-- Multi-path covariance identity: when the path complex gains $l_1, \dots, l_K$ are uncorrelated
with unit second moment $\mathbb{E}[l_k \overline{l_{k'}}] = \delta_{k,k'}$, the covariance
$\mathbb{E}[h_m \overline{h_n}]$ equals
$\frac{1}{K} \sum_{k=1}^K \hat{c}_{k,m} \overline{\hat{c}_{k,n}}$. -/
theorem integral_multipathFading_outer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K N : ℕ} (l_coeff : Ω → Fin K → ℂ) (c_hat : Fin K → Fin N → ℂ)
    (hint : ∀ k k' : Fin K, Integrable (fun ω ↦ l_coeff ω k * star (l_coeff ω k')) μ)
    (horth : ∀ k k' : Fin K,
      ∫ ω, l_coeff ω k * star (l_coeff ω k') ∂μ = if k = k' then 1 else 0)
    (m n : Fin N) :
    ∫ ω, multipathFading (l_coeff ω) c_hat m *
        star (multipathFading (l_coeff ω) c_hat n) ∂μ =
      (1 / (K : ℂ)) * ∑ k : Fin K, c_hat k m * star (c_hat k n) := by
  have hsqrt : (Real.sqrt K : ℂ) * (Real.sqrt K : ℂ) = (K : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg K)
  have hexp : (fun ω ↦ multipathFading (l_coeff ω) c_hat m *
      star (multipathFading (l_coeff ω) c_hat n)) =
      fun ω ↦ ∑ k : Fin K, ∑ k' : Fin K,
        ((c_hat k m * star (c_hat k' n)) / (K : ℂ)) * (l_coeff ω k * star (l_coeff ω k')) := by
    ext ω
    rw [multipathFading_apply, multipathFading_apply, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    simp only [Complex.star_def, map_mul, map_div₀, Complex.conj_ofReal]
    calc l_coeff ω k / (Real.sqrt K : ℂ) * c_hat k m *
          ((starRingEnd ℂ) (l_coeff ω k') / (Real.sqrt K : ℂ) * (starRingEnd ℂ) (c_hat k' n))
        = (c_hat k m * (starRingEnd ℂ) (c_hat k' n)) / ((Real.sqrt K : ℂ) * (Real.sqrt K : ℂ)) *
            (l_coeff ω k * (starRingEnd ℂ) (l_coeff ω k')) := by ring
      _ = (c_hat k m * (starRingEnd ℂ) (c_hat k' n)) / (K : ℂ) *
            (l_coeff ω k * (starRingEnd ℂ) (l_coeff ω k')) := by rw [hsqrt]
  rw [hexp, integral_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun k' _ ↦ (hint k k').const_mul _]
  have hinner (k : Fin K) :
      ∫ ω, ∑ k' : Fin K,
        ((c_hat k m * star (c_hat k' n)) / (K : ℂ)) * (l_coeff ω k * star (l_coeff ω k')) ∂μ =
        (c_hat k m * star (c_hat k n)) / (K : ℂ) := by
    rw [integral_finsetSum _ fun k' _ ↦ (hint k k').const_mul _]
    simp_rw [integral_const_mul, horth]
    rw [Finset.sum_eq_single k (by intro k' _ hk'; simp [Ne.symm hk'])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp
  simp_rw [hinner]
  rw [← Finset.sum_div, div_eq_inv_mul, one_div]

/-- Spatial correlation entry
$[\mathbf{R}]_{m,n} = \mathrm{sinc}(\frac{2\pi}{\lambda}\|\mathbf{a}_m - \mathbf{a}_n\|)$. -/
def spatialCorrEntry (N_h : ℕ) (l w l_0 lam : ℝ) (m n : ℕ) : ℝ :=
  Real.sinc ((2 * Real.pi / lam) * ‖elemCoord N_h l w l_0 m - elemCoord N_h l w l_0 n‖)

/-- Spatial correlation matrix $\mathbf{R} \in \mathbb{R}^{N \times N}$ of the IOS elements. -/
def spatialCorrMatrix (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (fun m n ↦ spatialCorrEntry N_h l w l_0 lam (m.val + 1) (n.val + 1))

/-- Complexified spatial correlation matrix $\mathbf{R}_{\mathbb{C}} \in \mathbb{C}^{N \times N}$
for the proper complex Gaussian fading law. -/
def spatialCorrMatrixComplex (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (spatialCorrMatrix N_h l w l_0 lam N).map Complex.ofReal

/-- Unfolds `spatialCorrEntry`. -/
theorem spatialCorrEntry_def (N_h : ℕ) (l w l_0 lam : ℝ) (m n : ℕ) :
    spatialCorrEntry N_h l w l_0 lam m n =
      Real.sinc ((2 * Real.pi / lam) * ‖elemCoord N_h l w l_0 m - elemCoord N_h l w l_0 n‖) :=
  by rfl

/-- Unfolds `spatialCorrMatrix`. -/
theorem spatialCorrMatrix_def (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ) :
    spatialCorrMatrix N_h l w l_0 lam N =
      Matrix.of (fun m n ↦ spatialCorrEntry N_h l w l_0 lam (m.val + 1) (n.val + 1)) := by rfl

/-- Unfolds `spatialCorrMatrixComplex`. -/
theorem spatialCorrMatrixComplex_def (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ) :
    spatialCorrMatrixComplex N_h l w l_0 lam N =
      (spatialCorrMatrix N_h l w l_0 lam N).map Complex.ofReal := by rfl

@[simp]
theorem spatialCorrMatrix_apply (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ) (m n : Fin N) :
    spatialCorrMatrix N_h l w l_0 lam N m n =
      spatialCorrEntry N_h l w l_0 lam (m.val + 1) (n.val + 1) := by rfl

@[simp]
theorem spatialCorrMatrixComplex_apply (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ) (m n : Fin N) :
    spatialCorrMatrixComplex N_h l w l_0 lam N m n =
      (spatialCorrMatrix N_h l w l_0 lam N m n : ℂ) := by rfl

/-- Unit diagonal $[\mathbf{R}]_{n,n} = 1$ of the spatial correlation function. -/
@[simp]
theorem spatialCorrEntry_self (N_h : ℕ) (l w l_0 lam : ℝ) (n : ℕ) :
    spatialCorrEntry N_h l w l_0 lam n n = 1 := by simp [spatialCorrEntry]

/-- Unit diagonal $[\mathbf{R}]_{n,n} = 1$ of the spatial correlation matrix. -/
theorem spatialCorrMatrix_self (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ) (n : Fin N) :
    spatialCorrMatrix N_h l w l_0 lam N n n = 1 := by simp [spatialCorrMatrix]

/-- Symmetry $[\mathbf{R}]_{m,n} = [\mathbf{R}]_{n,m}$ of the spatial correlation function. -/
theorem spatialCorrEntry_symm (N_h : ℕ) (l w l_0 lam : ℝ) (m n : ℕ) :
    spatialCorrEntry N_h l w l_0 lam m n = spatialCorrEntry N_h l w l_0 lam n m := by
  simp only [spatialCorrEntry_def, norm_sub_rev]

/-- Symmetry $[\mathbf{R}]_{m,n} = [\mathbf{R}]_{n,m}$ of the spatial correlation matrix. -/
theorem spatialCorrMatrix_symm (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ) (m n : Fin N) :
    spatialCorrMatrix N_h l w l_0 lam N m n = spatialCorrMatrix N_h l w l_0 lam N n m :=
  spatialCorrEntry_symm N_h l w l_0 lam (m.val + 1) (n.val + 1)

/-- The spatial correlation matrix $\mathbf{R}$ is symmetric ($\mathbf{R}^T = \mathbf{R}$). -/
theorem isSymm_spatialCorrMatrix (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ) :
    (spatialCorrMatrix N_h l w l_0 lam N).IsSymm := by
  ext m n; exact spatialCorrEntry_symm N_h l w l_0 lam (n.val + 1) (m.val + 1)

/-- The complexified spatial correlation matrix $\mathbf{R}_{\mathbb{C}}$ is Hermitian. -/
theorem isHermitian_spatialCorrMatrixComplex (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ) :
    (spatialCorrMatrixComplex N_h l w l_0 lam N).IsHermitian := by
  ext m n; simp [spatialCorrMatrixComplex, spatialCorrEntry_symm]

/-- Every entry of the spatial correlation function satisfies $|[\mathbf{R}]_{m,n}| \le 1$. -/
theorem abs_spatialCorrEntry_le_one (N_h : ℕ) (l w l_0 lam : ℝ) (m n : ℕ) :
    |spatialCorrEntry N_h l w l_0 lam m n| ≤ 1 := Real.abs_sinc_le_one _

/-- Every entry of the spatial correlation matrix satisfies $|[\mathbf{R}]_{m,n}| \le 1$. -/
theorem abs_spatialCorrMatrix_le_one (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ) (m n : Fin N) :
    |spatialCorrMatrix N_h l w l_0 lam N m n| ≤ 1 :=
  abs_spatialCorrEntry_le_one N_h l w l_0 lam (m.val + 1) (n.val + 1)

/-- For distinct 1-indexed elements $m \ne n$ with $l, w, \lambda > 0$, the spatial correlation
entry equals $\frac{\sin(\frac{2\pi}{\lambda}\|\mathbf{a}_m - \mathbf{a}_n\|)}
{\frac{2\pi}{\lambda}\|\mathbf{a}_m - \mathbf{a}_n\|}$. -/
theorem spatialCorrEntry_of_ne {N_h m n : ℕ} {l w lam : ℝ} (l_0 : ℝ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hmn : m ≠ n) :
    spatialCorrEntry N_h l w l_0 lam m n =
      Real.sin ((2 * Real.pi / lam) * ‖elemCoord N_h l w l_0 m - elemCoord N_h l w l_0 n‖) /
        ((2 * Real.pi / lam) * ‖elemCoord N_h l w l_0 m - elemCoord N_h l w l_0 n‖) := by
  rw [spatialCorrEntry_def, Real.sinc_of_ne_zero]
  exact (mul_pos (div_pos Real.two_pi_pos hlam)
    (norm_sub_elemCoord_pos_of_ne l_0 hm hn hl hw hmn)).ne'

/-- For distinct element indices $m \ne n$ in `Fin N` with $l, w, \lambda > 0$, the spatial
correlation matrix entry equals $\frac{\sin(\frac{2\pi}{\lambda}\|\mathbf{a}_m - \mathbf{a}_n\|)}
{\frac{2\pi}{\lambda}\|\mathbf{a}_m - \mathbf{a}_n\|}$. -/
theorem spatialCorrMatrix_of_ne {N_h N : ℕ} {l w lam : ℝ} (l_0 : ℝ)
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) {m n : Fin N} (hmn : m ≠ n) :
    spatialCorrMatrix N_h l w l_0 lam N m n =
      Real.sin ((2 * Real.pi / lam) *
        ‖elemCoord N_h l w l_0 (m.val + 1) - elemCoord N_h l w l_0 (n.val + 1)‖) /
      ((2 * Real.pi / lam) *
        ‖elemCoord N_h l w l_0 (m.val + 1) - elemCoord N_h l w l_0 (n.val + 1)‖) :=
  spatialCorrEntry_of_ne l_0 (Nat.le_add_left 1 m.val) (Nat.le_add_left 1 n.val) hl hw hlam
    (fun hval ↦ hmn (Fin.ext (Nat.add_right_cancel hval)))

/-- Envelope decay bound
$|[\mathbf{R}]_{m,n}| \le \frac{\lambda}{2\pi\|\mathbf{a}_m - \mathbf{a}_n\|}$
for distinct elements with positive distance and $\lambda > 0$. -/
theorem abs_spatialCorrEntry_le_div {N_h m n : ℕ} {l w l_0 lam : ℝ}
    (hlam : 0 < lam) (hd : 0 < ‖elemCoord N_h l w l_0 m - elemCoord N_h l w l_0 n‖) :
    |spatialCorrEntry N_h l w l_0 lam m n| ≤
      lam / (2 * Real.pi * ‖elemCoord N_h l w l_0 m - elemCoord N_h l w l_0 n‖) := by
  have hx : 0 < (2 * Real.pi / lam) * ‖elemCoord N_h l w l_0 m - elemCoord N_h l w l_0 n‖ :=
    mul_pos (div_pos Real.two_pi_pos hlam) hd
  rw [spatialCorrEntry_def, Real.sinc_of_ne_zero hx.ne', abs_div, abs_of_pos hx]
  calc |Real.sin ((2 * Real.pi / lam) * ‖elemCoord N_h l w l_0 m - elemCoord N_h l w l_0 n‖)| /
        ((2 * Real.pi / lam) * ‖elemCoord N_h l w l_0 m - elemCoord N_h l w l_0 n‖)
      ≤ 1 / ((2 * Real.pi / lam) * ‖elemCoord N_h l w l_0 m - elemCoord N_h l w l_0 n‖) :=
        div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hx.le
    _ = lam / (2 * Real.pi * ‖elemCoord N_h l w l_0 m - elemCoord N_h l w l_0 n‖) := by
        rw [div_mul_eq_mul_div, one_div_div]

/-- Footnote 5: on a linear IOS ($N_h = 1$) whose element spacing $w = k \lambda / 2$ is a
positive integer multiple of $\lambda / 2$, the spatial correlation matrix equals $\mathbf{I}_N$. -/
theorem spatialCorrMatrix_linear_mul_halfWavelength_eq_one {k : ℕ} (hk : k ≠ 0)
    (l l_0 : ℝ) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    spatialCorrMatrix 1 l ((k : ℝ) * (lam / 2)) l_0 lam N = 1 := by
  ext m n
  by_cases hmn : m = n
  · subst hmn; simp
  · rw [spatialCorrMatrix_apply, Matrix.one_apply_ne hmn, spatialCorrEntry_def,
      norm_sub_elemCoord]
    have hy (p : ℕ) : elemYIndex 1 (p + 1) = 0 := Nat.mod_one p
    have hz (p : ℕ) : elemZIndex 1 (p + 1) = p := by simp [elemZIndex_def]
    rw [hy, hy, hz, hz]
    set d : ℕ := Int.natAbs ((m.val : ℤ) - (n.val : ℤ))
    have hd_pos : 0 < d := Int.natAbs_pos.mpr
      (sub_ne_zero.mpr (Int.ofNat_inj.not.mpr (Fin.val_ne_of_ne hmn)))
    have habs : |(m.val : ℝ) - (n.val : ℝ)| = (d : ℝ) := by
      have hcast : ((m.val : ℝ) - (n.val : ℝ)) = (((m.val : ℤ) - (n.val : ℤ) : ℤ) : ℝ) := by
        push_cast; rfl
      rw [hcast, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact Int.cast_natCast d
    have hw_pos : 0 ≤ (k : ℝ) * (lam / 2) := by positivity
    have hsqrt : Real.sqrt (((((0 : ℕ) : ℝ) - (0 : ℕ)) * l) ^ 2 +
        (((m.val : ℝ) - n.val) * ((k : ℝ) * (lam / 2))) ^ 2) =
        (d : ℝ) * ((k : ℝ) * (lam / 2)) := by
      have h0 : ((((0 : ℕ) : ℝ) - (0 : ℕ)) * l) ^ 2 +
          (((m.val : ℝ) - n.val) * ((k : ℝ) * (lam / 2))) ^ 2 =
          (((m.val : ℝ) - n.val) * ((k : ℝ) * (lam / 2))) ^ 2 := by ring
      rw [h0, Real.sqrt_sq_eq_abs, abs_mul, habs, abs_of_nonneg hw_pos]
    rw [hsqrt]
    have harg : (2 * Real.pi / lam) * ((d : ℝ) * ((k : ℝ) * (lam / 2))) =
        ((d * k : ℕ) : ℝ) * Real.pi := by
      have hne : lam ≠ 0 := hlam.ne'
      push_cast; field_simp [hne]
    rw [harg]
    have hdk_pos : 0 < d * k := Nat.mul_pos hd_pos (Nat.pos_of_ne_zero hk)
    have hne0 : ((d * k : ℕ) : ℝ) * Real.pi ≠ 0 :=
      (mul_pos (Nat.cast_pos.mpr hdk_pos) Real.pi_pos).ne'
    rw [Real.sinc_of_ne_zero hne0, Real.sin_nat_mul_pi, zero_div]

/-- Footnote 5 ($k = 1$): on a half-wavelength linear IOS ($N_h = 1$, $w = \lambda / 2$), the
spatial correlation matrix equals the identity matrix $\mathbf{I}_N$. -/
theorem spatialCorrMatrix_linear_halfWavelength_eq_one
    (l l_0 : ℝ) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    spatialCorrMatrix 1 l (lam / 2) l_0 lam N = 1 := by
  simpa using spatialCorrMatrix_linear_mul_halfWavelength_eq_one one_ne_zero l l_0 hlam N

/-- Small-scale Rayleigh fading distribution $\mathcal{CN}(\mathbf{0}_N, \mathbf{R})$. -/
def fadingLaw (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ) : Measure (Fin N → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 (spatialCorrMatrixComplex N_h l w l_0 lam N)

/-- Unfolds `fadingLaw`. -/
theorem fadingLaw_def (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ) :
    fadingLaw N_h l w l_0 lam N =
      TauCeti.Probability.properComplexGaussianMeasure 0
        (spatialCorrMatrixComplex N_h l w l_0 lam N) := by rfl

scoped instance isProbabilityMeasure_fadingLaw (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ) :
    IsProbabilityMeasure (fadingLaw N_h l w l_0 lam N) := by
  rw [fadingLaw_def]; infer_instance

/-- The small-scale fading distribution $\mathcal{CN}(\mathbf{0}_N, \mathbf{R})$ has zero mean. -/
@[simp]
theorem integral_id_fadingLaw (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ) :
    ∫ z, z ∂fadingLaw N_h l w l_0 lam N = 0 := by simp [fadingLaw_def]

/-! ### Section II-B.2: Large Scale Fading (Eq. (11)) -/

/-- Large-scale pathloss $\eta_u = \Lambda_u / (d_b^\chi d_u^\chi)$ of the TX-IOS-user $u$ link. -/
def pathloss (Lambda d_b d_u chi : ℝ) : ℝ := Lambda / (d_b ^ chi * d_u ^ chi)

/-- Unfolds `pathloss`. -/
@[simp, grind =]
theorem pathloss_def (Lambda d_b d_u chi : ℝ) :
    pathloss Lambda d_b d_u chi = Lambda / (d_b ^ chi * d_u ^ chi) := by rfl

/-- The pathloss $\eta_u$ is strictly positive when $\Lambda_u, d_b, d_u > 0$. -/
theorem pathloss_pos {Lambda d_b d_u : ℝ} (chi : ℝ)
    (hL : 0 < Lambda) (hdb : 0 < d_b) (hdu : 0 < d_u) :
    0 < pathloss Lambda d_b d_u chi :=
  div_pos hL (mul_pos (Real.rpow_pos_of_pos hdb chi) (Real.rpow_pos_of_pos hdu chi))

/-- For common reference intercept $\Lambda > 0$, TX-IOS distance $d_b > 0$, and pathloss exponent
$\chi > 0$, a closer user ($0 < d_t < d_r$) has larger channel gain ($\eta_r < \eta_t$). -/
theorem pathloss_lt_pathloss_of_lt {Lambda d_b d_t d_r chi : ℝ}
    (hL : 0 < Lambda) (hdb : 0 < d_b) (hchi : 0 < chi) (hdt : 0 < d_t) (hdtr : d_t < d_r) :
    pathloss Lambda d_b d_r chi < pathloss Lambda d_b d_t chi := by
  rw [pathloss_def, pathloss_def]
  have hdb_pos : 0 < d_b ^ chi := Real.rpow_pos_of_pos hdb chi
  exact div_lt_div_of_pos_left hL (mul_pos hdb_pos (Real.rpow_pos_of_pos hdt chi))
    (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hdt.le hdtr hchi) hdb_pos)

/-! ### Section II-B.3: Signal Models (Eq. (12)–(16)) -/

/-- Valid NOMA power allocation condition $0 < q_t < q_r$ and $q_t^2 + q_r^2 = 1$. -/
def IsValidNOMAPower (q_t q_r : ℝ) : Prop := 0 < q_t ∧ q_t < q_r ∧ q_t ^ 2 + q_r ^ 2 = 1

/-- Unfolds `IsValidNOMAPower`. -/
@[simp, grind =]
theorem isValidNOMAPower_def (q_t q_r : ℝ) :
    IsValidNOMAPower q_t q_r ↔ 0 < q_t ∧ q_t < q_r ∧ q_t ^ 2 + q_r ^ 2 = 1 := by rfl

theorem IsValidNOMAPower.qt_pos {q_t q_r : ℝ} (h : IsValidNOMAPower q_t q_r) : 0 < q_t := h.1
theorem IsValidNOMAPower.qr_pos {q_t q_r : ℝ} (h : IsValidNOMAPower q_t q_r) : 0 < q_r :=
  h.1.trans h.2.1

theorem IsValidNOMAPower.qt_sq_lt_one_half {q_t q_r : ℝ} (h : IsValidNOMAPower q_t q_r) :
    q_t ^ 2 < 1 / 2 := by
  have hlt : q_t ^ 2 < q_r ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos h.1, abs_of_pos h.qr_pos]; exact h.2.1)
  linarith [h.2.2]

theorem IsValidNOMAPower.one_half_lt_qr_sq {q_t q_r : ℝ} (h : IsValidNOMAPower q_t q_r) :
    1 / 2 < q_r ^ 2 := by linarith [h.qt_sq_lt_one_half, h.2.2]

/-- Superimposed NOMA signal $s = \sqrt{P}(q_t s_t + q_r s_r)$ broadcast by TX. -/
def nomaTransmitSignal (P q_t q_r : ℝ) (s_t s_r : ℂ) : ℂ :=
  (Real.sqrt P : ℂ) * ((q_t : ℂ) * s_t + (q_r : ℂ) * s_r)

/-- Unfolds `nomaTransmitSignal`. -/
@[simp, grind =]
theorem nomaTransmitSignal_def (P q_t q_r : ℝ) (s_t s_r : ℂ) :
    nomaTransmitSignal P q_t q_r s_t s_r =
      (Real.sqrt P : ℂ) * ((q_t : ℂ) * s_t + (q_r : ℂ) * s_r) := by rfl

/-- Cascaded IOS bilinear channel response $\mathbf{u}^T \mathbf{M} \mathbf{h}$. -/
def cascadedChannel {ι : Type*} [Fintype ι] (u : ι → ℂ) (M : Matrix ι ι ℂ) (h : ι → ℂ) : ℂ :=
  u ⬝ᵥ M.mulVec h

/-- Unfolds `cascadedChannel`. -/
theorem cascadedChannel_def {ι : Type*} [Fintype ι] (u : ι → ℂ) (M : Matrix ι ι ℂ) (h : ι → ℂ) :
    cascadedChannel u M h = u ⬝ᵥ M.mulVec h := by rfl

/-- Explicit sum representation $\mathbf{u}^T \mathbf{\Theta} \mathbf{h} =
\alpha \sum_{n} u_n h_n e^{j\theta_n}$ for a diagonal IOS phase-shift matrix. -/
theorem cascadedChannel_transMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) (α : ℝ) (θ : ι → ℝ) (h : ι → ℂ) :
    cascadedChannel u (transMatrix α θ) h =
      (α : ℂ) * ∑ n : ι, u n * h n * Complex.exp (Complex.I * (θ n : ℂ)) := by
  rw [cascadedChannel_def, transMatrix_def, smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1; simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Explicit sum representation $\mathbf{u}^T \mathbf{\Psi} \mathbf{h} =
\beta \sum_{n} u_n h_n e^{j\psi_n}$ for the reflecting diagonal IOS phase-shift matrix. -/
theorem cascadedChannel_reflMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) (β : ℝ) (psi : ι → ℝ) (h : ι → ℂ) :
    cascadedChannel u (reflMatrix β psi) h =
      (β : ℂ) * ∑ n : ι, u n * h n * Complex.exp (Complex.I * (psi n : ℂ)) :=
  cascadedChannel_transMatrix u β psi h

/-- Received baseband signal $y_t = \sqrt{\eta_t} \mathbf{g}^T \mathbf{\Theta} \mathbf{h}
\sqrt{P}(q_t s_t + q_r s_r) + n_t$ at transmitting user $T$. -/
def receivedSignalT {ι : Type*} [Fintype ι] (eta_t P q_t q_r : ℝ)
    (g : ι → ℂ) (Theta : Matrix ι ι ℂ) (h : ι → ℂ) (s_t s_r n_t : ℂ) : ℂ :=
  (Real.sqrt eta_t : ℂ) * cascadedChannel g Theta h * nomaTransmitSignal P q_t q_r s_t s_r + n_t

/-- Received baseband signal $y_r = \sqrt{\eta_r} \mathbf{r}^T \mathbf{\Psi} \mathbf{h}
\sqrt{P}(q_t s_t + q_r s_r) + n_r$ at reflecting user $R$. -/
def receivedSignalR {ι : Type*} [Fintype ι] (eta_r P q_t q_r : ℝ)
    (r : ι → ℂ) (Psi : Matrix ι ι ℂ) (h : ι → ℂ) (s_t s_r n_r : ℂ) : ℂ :=
  (Real.sqrt eta_r : ℂ) * cascadedChannel r Psi h * nomaTransmitSignal P q_t q_r s_t s_r + n_r

/-- Unfolds `receivedSignalT`. -/
@[simp, grind =]
theorem receivedSignalT_def {ι : Type*} [Fintype ι] (eta_t P q_t q_r : ℝ)
    (g : ι → ℂ) (Theta : Matrix ι ι ℂ) (h : ι → ℂ) (s_t s_r n_t : ℂ) :
    receivedSignalT eta_t P q_t q_r g Theta h s_t s_r n_t =
      (Real.sqrt eta_t : ℂ) * cascadedChannel g Theta h *
        nomaTransmitSignal P q_t q_r s_t s_r + n_t := by rfl

/-- Unfolds `receivedSignalR`. -/
@[simp, grind =]
theorem receivedSignalR_def {ι : Type*} [Fintype ι] (eta_r P q_t q_r : ℝ)
    (r : ι → ℂ) (Psi : Matrix ι ι ℂ) (h : ι → ℂ) (s_t s_r n_r : ℂ) :
    receivedSignalR eta_r P q_t q_r r Psi h s_t s_r n_r =
      (Real.sqrt eta_r : ℂ) * cascadedChannel r Psi h *
        nomaTransmitSignal P q_t q_r s_t s_r + n_r := by rfl

/-- Transmit signal-to-noise ratio $\gamma_0 = P / \sigma_0^2$ at TX. -/
def transmitSNR (P sigma_0_sq : ℝ) : ℝ := P / sigma_0_sq

/-- Unfolds `transmitSNR`. -/
@[simp, grind =]
theorem transmitSNR_def (P sigma_0_sq : ℝ) : transmitSNR P sigma_0_sq = P / sigma_0_sq := by rfl

/-- Pre-adjustment SINR $\gamma_{t \to r}$ of user $T$ decoding user $R$'s signal during SIC. -/
def rawSINR_TtoR {ι : Type*} [Fintype ι] (P q_t q_r eta_t sigma_0_sq : ℝ)
    (g : ι → ℂ) (Theta : Matrix ι ι ℂ) (h : ι → ℂ) : ℝ :=
  (P * q_r ^ 2 * eta_t * ‖cascadedChannel g Theta h‖ ^ 2) /
    (P * q_t ^ 2 * eta_t * ‖cascadedChannel g Theta h‖ ^ 2 + sigma_0_sq)

/-- Pre-adjustment SNR $\gamma_t$ of user $T$ decoding its own signal after SIC. -/
def rawSNR_T {ι : Type*} [Fintype ι] (gamma_0 q_t eta_t : ℝ)
    (g : ι → ℂ) (Theta : Matrix ι ι ℂ) (h : ι → ℂ) : ℝ :=
  gamma_0 * q_t ^ 2 * eta_t * ‖cascadedChannel g Theta h‖ ^ 2

/-- Pre-adjustment SINR $\gamma_r$ of user $R$ decoding its own signal directly. -/
def rawSINR_R {ι : Type*} [Fintype ι] (P q_t q_r eta_r sigma_0_sq : ℝ)
    (r : ι → ℂ) (Psi : Matrix ι ι ℂ) (h : ι → ℂ) : ℝ :=
  (P * q_r ^ 2 * eta_r * ‖cascadedChannel r Psi h‖ ^ 2) /
    (P * q_t ^ 2 * eta_r * ‖cascadedChannel r Psi h‖ ^ 2 + sigma_0_sq)

/-- Unfolds `rawSINR_TtoR`. -/
@[simp, grind =]
theorem rawSINR_TtoR_def {ι : Type*} [Fintype ι] (P q_t q_r eta_t sigma_0_sq : ℝ)
    (g : ι → ℂ) (Theta : Matrix ι ι ℂ) (h : ι → ℂ) :
    rawSINR_TtoR P q_t q_r eta_t sigma_0_sq g Theta h =
      (P * q_r ^ 2 * eta_t * ‖cascadedChannel g Theta h‖ ^ 2) /
        (P * q_t ^ 2 * eta_t * ‖cascadedChannel g Theta h‖ ^ 2 + sigma_0_sq) := by rfl

/-- Unfolds `rawSNR_T`. -/
@[simp, grind =]
theorem rawSNR_T_def {ι : Type*} [Fintype ι] (gamma_0 q_t eta_t : ℝ)
    (g : ι → ℂ) (Theta : Matrix ι ι ℂ) (h : ι → ℂ) :
    rawSNR_T gamma_0 q_t eta_t g Theta h =
      gamma_0 * q_t ^ 2 * eta_t * ‖cascadedChannel g Theta h‖ ^ 2 := by rfl

/-- Unfolds `rawSINR_R`. -/
@[simp, grind =]
theorem rawSINR_R_def {ι : Type*} [Fintype ι] (P q_t q_r eta_r sigma_0_sq : ℝ)
    (r : ι → ℂ) (Psi : Matrix ι ι ℂ) (h : ι → ℂ) :
    rawSINR_R P q_t q_r eta_r sigma_0_sq r Psi h =
      (P * q_r ^ 2 * eta_r * ‖cascadedChannel r Psi h‖ ^ 2) /
        (P * q_t ^ 2 * eta_r * ‖cascadedChannel r Psi h‖ ^ 2 + sigma_0_sq) := by rfl

/-! ### Section II-B.4: Phase Adjustments, Co-phasing Optimality & Phase Error Models
(Eq. (17)–(19), (32)–(33)) -/

/-- Optimal co-phasing phase shift $\bar{\theta}_n = -\arg(h_n) - \arg(u_n)$. -/
def optimalPhase (u_n h_n : ℂ) : ℝ := -Complex.arg h_n - Complex.arg u_n

/-- Unfolds `optimalPhase`. -/
@[grind =]
theorem optimalPhase_def (u_n h_n : ℂ) :
    optimalPhase u_n h_n = -Complex.arg h_n - Complex.arg u_n := by rfl

/-- Co-phasing identity: $u_n h_n e^{j \bar{\theta}_n} = |u_n| |h_n|$. -/
@[simp]
theorem mul_exp_optimalPhase (u_n h_n : ℂ) :
    u_n * h_n * Complex.exp (Complex.I * (optimalPhase u_n h_n : ℂ)) =
      ((‖u_n‖ * ‖h_n‖ : ℝ) : ℂ) := by
  have hu := (Complex.norm_mul_exp_arg_mul_I u_n).symm
  have hh := (Complex.norm_mul_exp_arg_mul_I h_n).symm
  conv_lhs => enter [1, 1]; rw [hu]
  conv_lhs => enter [1, 2]; rw [hh]
  have hexp : Complex.exp (Complex.arg u_n * Complex.I) *
      Complex.exp (Complex.arg h_n * Complex.I) *
      Complex.exp (Complex.I * (optimalPhase u_n h_n : ℂ)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have h0 : (Complex.arg u_n : ℂ) * Complex.I + (Complex.arg h_n : ℂ) * Complex.I +
        Complex.I * (optimalPhase u_n h_n : ℂ) = 0 := by
      simp only [optimalPhase_def, Complex.ofReal_sub, Complex.ofReal_neg]; ring
    rw [h0, Complex.exp_zero]
  calc (‖u_n‖ : ℂ) * Complex.exp (Complex.arg u_n * Complex.I) *
        ((‖h_n‖ : ℂ) * Complex.exp (Complex.arg h_n * Complex.I)) *
        Complex.exp (Complex.I * (optimalPhase u_n h_n : ℂ))
      = ((‖u_n‖ * ‖h_n‖ : ℝ) : ℂ) *
          (Complex.exp (Complex.arg u_n * Complex.I) *
            Complex.exp (Complex.arg h_n * Complex.I) *
            Complex.exp (Complex.I * (optimalPhase u_n h_n : ℂ))) := by push_cast; ring
    _ = ((‖u_n‖ * ‖h_n‖ : ℝ) : ℂ) := by rw [hexp, mul_one]

/-- Co-phasing upper bound on the cascaded channel gain: for any phase vector $\theta$,
$|\mathbf{u}^T \mathbf{\Theta} \mathbf{h}|^2 \le \alpha^2 (\sum_n |u_n| |h_n|)^2$. -/
theorem norm_sq_cascadedChannel_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u h : ι → ℂ) (α : ℝ) (θ : ι → ℝ) :
    ‖cascadedChannel u (transMatrix α θ) h‖ ^ 2 ≤
      α ^ 2 * (∑ n : ι, ‖u n‖ * ‖h n‖) ^ 2 := by
  rw [cascadedChannel_transMatrix, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  gcongr
  refine le_trans (norm_sum_le Finset.univ _) (le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_))
  rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Co-phasing attains the maximum cascaded channel gain:
$|\mathbf{u}^T \mathbf{\Theta}_{\mathrm{opt}} \mathbf{h}|^2 = \alpha^2 (\sum_n |u_n| |h_n|)^2$. -/
theorem norm_sq_cascadedChannel_optimalPhase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u h : ι → ℂ) (α : ℝ) :
    ‖cascadedChannel u (transMatrix α (fun n ↦ optimalPhase (u n) (h n))) h‖ ^ 2 =
      α ^ 2 * (∑ n : ι, ‖u n‖ * ‖h n‖) ^ 2 := by
  rw [cascadedChannel_transMatrix]
  simp_rw [mul_exp_optimalPhase]
  rw [← Complex.ofReal_sum, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]

/-- Co-phasing maximizes User $T$'s post-SIC SNR $\gamma_t$ over all phase vectors $\theta$. -/
theorem rawSNR_T_le_optimalPhase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {gamma_0 q_t eta_t α : ℝ} (hg0 : 0 ≤ gamma_0) (heta : 0 ≤ eta_t)
    (g h : ι → ℂ) (θ : ι → ℝ) :
    rawSNR_T gamma_0 q_t eta_t g (transMatrix α θ) h ≤
      rawSNR_T gamma_0 q_t eta_t g
        (transMatrix α (fun n ↦ optimalPhase (g n) (h n))) h := by
  simp only [rawSNR_T_def, norm_sq_cascadedChannel_optimalPhase]
  exact mul_le_mul_of_nonneg_left (norm_sq_cascadedChannel_le g h α θ) (by positivity)

private lemma frac_mono_of_nonneg {a b σ x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 < σ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (a * x) / (b * x + σ) ≤ (a * y) / (b * y + σ) := by
  have hdx : 0 < b * x + σ := by positivity
  have hdy : 0 < b * y + σ := by linarith [mul_nonneg hb (hx.trans hxy)]
  rw [div_le_div_iff₀ hdx hdy]
  have hdiff : a * y * (b * x + σ) - a * x * (b * y + σ) = a * σ * (y - x) := by ring
  have hpos : 0 ≤ a * σ * (y - x) := mul_nonneg (mul_nonneg ha hσ.le) (sub_nonneg.mpr hxy)
  linarith

/-- Co-phasing maximizes User $T$'s SIC SINR $\gamma_{t \to r}$ over all phase vectors $\theta$. -/
theorem rawSINR_TtoR_le_optimalPhase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P q_t q_r eta_t sigma_0_sq α : ℝ} (hP : 0 ≤ P) (heta : 0 ≤ eta_t) (hσ : 0 < sigma_0_sq)
    (g h : ι → ℂ) (θ : ι → ℝ) :
    rawSINR_TtoR P q_t q_r eta_t sigma_0_sq g (transMatrix α θ) h ≤
      rawSINR_TtoR P q_t q_r eta_t sigma_0_sq g
        (transMatrix α (fun n ↦ optimalPhase (g n) (h n))) h := by
  simp only [rawSINR_TtoR_def]
  refine frac_mono_of_nonneg (by positivity) (by positivity) hσ (sq_nonneg _) ?_
  rw [norm_sq_cascadedChannel_optimalPhase]
  exact norm_sq_cascadedChannel_le g h α θ

/-- Co-phasing maximizes User $R$'s SINR $\gamma_r$ over all phase vectors $\psi$. -/
theorem rawSINR_R_le_optimalPhase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P q_t q_r eta_r sigma_0_sq β : ℝ} (hP : 0 ≤ P) (heta : 0 ≤ eta_r) (hσ : 0 < sigma_0_sq)
    (r h : ι → ℂ) (psi : ι → ℝ) :
    rawSINR_R P q_t q_r eta_r sigma_0_sq r (reflMatrix β psi) h ≤
      rawSINR_R P q_t q_r eta_r sigma_0_sq r
        (reflMatrix β (fun n ↦ optimalPhase (r n) (h n))) h :=
  rawSINR_TtoR_le_optimalPhase hP heta hσ r h psi

/-- Reflecting phase shift $\bar{\psi}_n = -\arg(r_n) - \arg(g_n)$ literally printed in Eq. (17b)
(`irs.tex`, line 261), where $\arg(g_n)$ appears instead of
$\arg(h_n)$. -/
def printedReflPhase (r_n g_n : ℂ) : ℝ := -Complex.arg r_n - Complex.arg g_n

/-- Counterexample for Eq. (17b): under valid passive IOS and NOMA power parameters ($N = 2$,
$\alpha = 4/5$, $\beta = 3/5$, $q_t = 3/5$, $q_r = 4/5$, $P = \eta_r = \sigma_0^2 = 1$) and
unit-modulus channel vectors $\mathbf{r} = \mathbf{g} = [1, 1]^T$, $\mathbf{h} = [1, j]^T$, the
printed Eq. (17b) phase $\bar{\psi}_n = -\arg(r_n) - \arg(g_n)$ yields strictly smaller User $R$
SINR $\gamma_r$ than true co-phasing `optimalPhase (r n) (h n) = -arg(h_n) - arg(r_n)`. -/
theorem errata_eq17b_printed_psi_suboptimal :
    let r : Fin 2 → ℂ := ![1, 1]
    let g : Fin 2 → ℂ := ![1, 1]
    let h : Fin 2 → ℂ := ![1, Complex.I]
    IsPassiveIOS (4 / 5) (3 / 5) ∧
    IsValidNOMAPower (3 / 5) (4 / 5) ∧
    rawSINR_R 1 (3 / 5) (4 / 5) 1 1 r
        (reflMatrix (3 / 5) (fun n ↦ printedReflPhase (r n) (g n))) h <
      rawSINR_R 1 (3 / 5) (4 / 5) 1 1 r
        (reflMatrix (3 / 5) (fun n ↦ optimalPhase (r n) (h n))) h := by
  refine ⟨by rw [isPassiveIOS_def]; norm_num, by rw [isValidNOMAPower_def]; norm_num, ?_⟩
  have hprint : ‖cascadedChannel (![1, 1] : Fin 2 → ℂ)
      (reflMatrix (3 / 5) (fun n ↦ printedReflPhase (![1, 1] n) (![1, 1] n)))
      ![1, Complex.I]‖ ^ 2 = 18 / 25 := by
    rw [cascadedChannel_reflMatrix, Fin.sum_univ_two]
    simp only [printedReflPhase, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.arg_one, neg_zero, sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one, one_mul]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; norm_num
  have hopt : ‖cascadedChannel (![1, 1] : Fin 2 → ℂ)
      (reflMatrix (3 / 5) (fun n ↦ optimalPhase (![1, 1] n) (![1, Complex.I] n)))
      ![1, Complex.I]‖ ^ 2 = 36 / 25 := by
    change ‖cascadedChannel (![1, 1] : Fin 2 → ℂ)
      (transMatrix (3 / 5) (fun n ↦ optimalPhase (![1, 1] n) (![1, Complex.I] n)))
      ![1, Complex.I]‖ ^ 2 = 36 / 25
    rw [norm_sq_cascadedChannel_optimalPhase, Fin.sum_univ_two]
    simp; norm_num
  rw [rawSINR_R_def, rawSINR_R_def, hprint, hopt]
  norm_num

/-- Realistic phase shift $\hat{\theta}_n = \bar{\theta}_n + \phi_n^u$ with error $\phi_n^u$. -/
def realisticPhase (u_n h_n : ℂ) (phi_n : ℝ) : ℝ := optimalPhase u_n h_n + phi_n

/-- Unfolds `realisticPhase`. -/
@[grind =]
theorem realisticPhase_def (u_n h_n : ℂ) (phi_n : ℝ) :
    realisticPhase u_n h_n phi_n = optimalPhase u_n h_n + phi_n := by rfl

/-- Under realistic phase shift $\hat{\theta}_n = \bar{\theta}_n + \phi_n$, each element contributes
$u_n h_n e^{j\hat{\theta}_n} = |u_n| |h_n| e^{j\phi_n}$. -/
@[simp]
theorem mul_exp_realisticPhase (u_n h_n : ℂ) (phi_n : ℝ) :
    u_n * h_n * Complex.exp (Complex.I * (realisticPhase u_n h_n phi_n : ℂ)) =
      ((‖u_n‖ * ‖h_n‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (phi_n : ℂ)) := by
  rw [realisticPhase_def, Complex.ofReal_add, mul_add, Complex.exp_add, ← mul_assoc,
    mul_exp_optimalPhase]

/-- Squared magnitude of the cascaded channel under realistic phase adjustments:
$|\mathbf{u}^T \mathbf{\Theta} \mathbf{h}|^2 = \alpha^2 |\sum_n |u_n| |h_n| e^{j\phi_n}|^2$. -/
theorem norm_sq_cascadedChannel_realisticPhase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u h : ι → ℂ) (α : ℝ) (phi : ι → ℝ) :
    ‖cascadedChannel u (transMatrix α (fun n ↦ realisticPhase (u n) (h n) (phi n))) h‖ ^ 2 =
      α ^ 2 * ‖∑ n : ι, ((‖u n‖ * ‖h n‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (phi n : ℂ))‖ ^ 2 := by
  rw [cascadedChannel_transMatrix]
  simp_rw [mul_exp_realisticPhase]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Von Mises phase-error probability density function
$f_{\phi_n^u}(\theta) = \frac{e^{\kappa_u \cos \theta}}{2\pi I_0(\kappa_u)}$ on $[-\pi, \pi]$. -/
def vonMisesPhaseErrorPDF (κ θ : ℝ) : ℝ :=
  Real.exp (κ * Real.cos θ) / (2 * Real.pi * Real.besselI 0 κ)

/-- Characteristic trigonometric moment factor $\epsilon_u = \frac{I_1(\kappa_u)}{I_0(\kappa_u)}$
for von Mises phase estimation errors. -/
def vonMisesPhaseFactor (κ : ℝ) : ℝ := Real.besselI 1 κ / Real.besselI 0 κ

/-- Unfolds `vonMisesPhaseErrorPDF`. -/
@[grind =]
theorem vonMisesPhaseErrorPDF_def (κ θ : ℝ) :
    vonMisesPhaseErrorPDF κ θ =
      Real.exp (κ * Real.cos θ) / (2 * Real.pi * Real.besselI 0 κ) := by rfl

/-- Unfolds `vonMisesPhaseFactor`. -/
@[grind =]
theorem vonMisesPhaseFactor_def (κ : ℝ) :
    vonMisesPhaseFactor κ = Real.besselI 1 κ / Real.besselI 0 κ := by rfl

/-- The von Mises phase-error PDF is symmetric around zero: $f(-\theta) = f(\theta)$. -/
@[simp]
theorem vonMisesPhaseErrorPDF_neg (κ θ : ℝ) :
    vonMisesPhaseErrorPDF κ (-θ) = vonMisesPhaseErrorPDF κ θ := by simp [vonMisesPhaseErrorPDF_def]

/-- The von Mises phase-error PDF is strictly positive everywhere. -/
theorem vonMisesPhaseErrorPDF_pos (κ θ : ℝ) : 0 < vonMisesPhaseErrorPDF κ θ :=
  div_pos (Real.exp_pos _) (mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos κ))

/-- Relationship between `vonMisesPhaseErrorPDF` on $[-\pi, \pi]$ and the Haar-normalized circular
density `TauCeti.Probability.vonMisesPDFReal 0 κ θ`. -/
theorem vonMisesPhaseErrorPDF_eq_vonMisesPDFReal_div_two_pi (κ θ : ℝ) :
    vonMisesPhaseErrorPDF κ θ =
      TauCeti.Probability.vonMisesPDFReal (0 : AddCircle (2 * Real.pi)) κ θ / (2 * Real.pi) := by
  rw [← AddCircle.coe_zero (2 * Real.pi), TauCeti.Probability.vonMisesPDFReal_coe_coe,
    sub_zero, vonMisesPhaseErrorPDF_def, div_div, mul_comm (Real.besselI 0 κ) (2 * Real.pi)]

/-- For $\kappa \ge 0$, `vonMisesPhaseFactor κ` agrees with `Real.besselIRatio 0 κ`. -/
theorem vonMisesPhaseFactor_eq_besselIRatio {κ : ℝ} (hκ : 0 ≤ κ) :
    vonMisesPhaseFactor κ = Real.besselIRatio 0 κ := by
  rcases hκ.eq_or_lt with rfl | hpos
  · simp [vonMisesPhaseFactor_def]
  · rw [Real.besselIRatio_eq_div 0 hpos, zero_add, vonMisesPhaseFactor_def]

/-- At zero concentration $\kappa = 0$ (uniform phase error), $\epsilon_u = 0$. -/
@[simp]
theorem vonMisesPhaseFactor_zero : vonMisesPhaseFactor 0 = 0 := by simp [vonMisesPhaseFactor_def]

/-- For $\kappa \ge 0$, the von Mises phase factor satisfies $0 \le \epsilon_u < 1$. -/
theorem vonMisesPhaseFactor_mem_Ico {κ : ℝ} (hκ : 0 ≤ κ) :
    vonMisesPhaseFactor κ ∈ Set.Ico (0 : ℝ) 1 := by
  rw [vonMisesPhaseFactor_eq_besselIRatio hκ]
  exact ⟨Real.besselIRatio_nonneg (by norm_num) hκ, Real.besselIRatio_lt_one (by norm_num) κ⟩

/-- The von Mises phase-error PDF integrates to $1$ over $[-\pi, \pi]$. -/
theorem integral_vonMisesPhaseErrorPDF (κ : ℝ) :
    ∫ θ in -Real.pi..Real.pi, vonMisesPhaseErrorPDF κ θ = 1 := by
  simp only [vonMisesPhaseErrorPDF_def, div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const]
  have hint := Real.integral_exp_mul_cos_mul_cos κ 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hint
  rw [hint]
  exact mul_inv_cancel₀ (mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos κ)).ne'

/-- First cosine trigonometric moment
$\mathbb{E}[\cos \phi_n^u] = \frac{I_1(\kappa_u)}{I_0(\kappa_u)}$
under the von Mises phase-error density on $[-\pi, \pi]$. -/
theorem integral_cos_mul_vonMisesPhaseErrorPDF (κ : ℝ) :
    ∫ θ in -Real.pi..Real.pi, Real.cos θ * vonMisesPhaseErrorPDF κ θ =
      vonMisesPhaseFactor κ := by
  have hcongr : (fun θ ↦ Real.cos θ * vonMisesPhaseErrorPDF κ θ) =
      fun θ ↦ (Real.exp (κ * Real.cos θ) * Real.cos ((1 : ℕ) * θ)) *
        (2 * Real.pi * Real.besselI 0 κ)⁻¹ := by
    ext θ; simp only [vonMisesPhaseErrorPDF_def, Nat.cast_one, one_mul, div_eq_mul_inv]; ring
  rw [hcongr, intervalIntegral.integral_mul_const, Real.integral_exp_mul_cos_mul_cos κ 1,
    Nat.cast_one, vonMisesPhaseFactor_def]
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have hI0 : Real.besselI 0 κ ≠ 0 := (Real.besselI_zero_left_pos κ).ne'
  field_simp [hpi, hI0]

/-- First sine trigonometric moment $\mathbb{E}[\sin \phi_n^u] = 0$ under the symmetric von Mises
phase-error density on $[-\pi, \pi]$. -/
theorem integral_sin_mul_vonMisesPhaseErrorPDF (κ : ℝ) :
    ∫ θ in -Real.pi..Real.pi, Real.sin θ * vonMisesPhaseErrorPDF κ θ = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (fun θ ↦ Real.sin θ * vonMisesPhaseErrorPDF κ θ)
  rw [neg_neg] at hcomp
  have hodd : (∫ θ in -Real.pi..Real.pi, Real.sin (-θ) * vonMisesPhaseErrorPDF κ (-θ)) =
      -(∫ θ in -Real.pi..Real.pi, Real.sin θ * vonMisesPhaseErrorPDF κ θ) := by
    simp only [Real.sin_neg, vonMisesPhaseErrorPDF_neg, neg_mul]
    exact intervalIntegral.integral_neg
  linarith

/-- Half-width $\Delta_b = \pi / 2^b$ of the $b$-bit uniform phase quantization error interval. -/
def quantizationHalfWidth (b : ℝ) : ℝ := Real.pi / (2 : ℝ) ^ b

/-- Uniform PDF of the $b$-bit phase quantization error on $[-\pi / 2^b, \pi / 2^b]$. -/
def quantizationPhaseErrorPDF (b θ : ℝ) : ℝ :=
  if θ ∈ Set.Icc (-quantizationHalfWidth b) (quantizationHalfWidth b) then
    (2 : ℝ) ^ b / (2 * Real.pi)
  else 0

/-- Characteristic trigonometric moment factor
$\epsilon_u = \frac{2^b \sin(\pi / 2^b)}{\pi}$ for $b$-bit uniform phase quantization errors. -/
def quantizationPhaseFactor (b : ℝ) : ℝ :=
  (2 : ℝ) ^ b * Real.sin (Real.pi / (2 : ℝ) ^ b) / Real.pi

/-- Unfolds `quantizationHalfWidth`. -/
@[simp, grind =]
theorem quantizationHalfWidth_def (b : ℝ) :
    quantizationHalfWidth b = Real.pi / (2 : ℝ) ^ b := by rfl

/-- Unfolds `quantizationPhaseErrorPDF`. -/
theorem quantizationPhaseErrorPDF_def (b θ : ℝ) :
    quantizationPhaseErrorPDF b θ =
      if θ ∈ Set.Icc (-quantizationHalfWidth b) (quantizationHalfWidth b) then
        (2 : ℝ) ^ b / (2 * Real.pi)
      else 0 := by rfl

/-- Unfolds `quantizationPhaseFactor`. -/
@[simp, grind =]
theorem quantizationPhaseFactor_def (b : ℝ) :
    quantizationPhaseFactor b =
      (2 : ℝ) ^ b * Real.sin (Real.pi / (2 : ℝ) ^ b) / Real.pi := by rfl

/-- The quantization half-width $\pi / 2^b$ is strictly positive. -/
theorem quantizationHalfWidth_pos (b : ℝ) : 0 < quantizationHalfWidth b :=
  div_pos Real.pi_pos (Real.rpow_pos_of_pos zero_lt_two b)

/-- Symmetry $f(-\theta) = f(\theta)$ of the $b$-bit phase quantization error density. -/
@[simp]
theorem quantizationPhaseErrorPDF_neg (b θ : ℝ) :
    quantizationPhaseErrorPDF b (-θ) = quantizationPhaseErrorPDF b θ := by
  simp only [quantizationPhaseErrorPDF_def, Set.mem_Icc]
  have hiff : (-quantizationHalfWidth b ≤ -θ ∧ -θ ≤ quantizationHalfWidth b) ↔
      (-quantizationHalfWidth b ≤ θ ∧ θ ≤ quantizationHalfWidth b) := by
    constructor <;> intro h <;> constructor <;> linarith
  rw [if_congr hiff rfl rfl]

/-- The $b$-bit quantization phase factor coincides with $\mathrm{sinc}(\pi / 2^b)$. -/
theorem quantizationPhaseFactor_eq_sinc (b : ℝ) :
    quantizationPhaseFactor b = Real.sinc (quantizationHalfWidth b) := by
  rw [Real.sinc_of_ne_zero (quantizationHalfWidth_pos b).ne', quantizationHalfWidth_def,
    quantizationPhaseFactor_def, div_div_eq_mul_div, mul_comm (Real.sin _)]

/-- Normalization of the uniform $b$-bit quantization phase-error density over
$[-\pi / 2^b, \pi / 2^b]$. -/
theorem integral_quantizationPhaseErrorPDF_support (b : ℝ) :
    ∫ _θ in -quantizationHalfWidth b..quantizationHalfWidth b,
      ((2 : ℝ) ^ b / (2 * Real.pi)) = 1 := by
  rw [intervalIntegral.integral_const, smul_eq_mul, quantizationHalfWidth_def]
  have h2b : (2 : ℝ) ^ b ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two b).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [h2b, hpi]; ring

/-- First cosine trigonometric moment
$\mathbb{E}[\cos \phi_n^u] = \frac{2^b \sin(\pi / 2^b)}{\pi}$ under the $b$-bit uniform phase
quantization error distribution on $[-\pi / 2^b, \pi / 2^b]$. -/
theorem integral_cos_mul_quantizationPhaseErrorPDF_support (b : ℝ) :
    ∫ θ in -quantizationHalfWidth b..quantizationHalfWidth b,
      Real.cos θ * ((2 : ℝ) ^ b / (2 * Real.pi)) = quantizationPhaseFactor b := by
  rw [intervalIntegral.integral_mul_const, integral_cos, Real.sin_neg, sub_neg_eq_add,
    quantizationHalfWidth_def, quantizationPhaseFactor_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

/-- First sine trigonometric moment $\mathbb{E}[\sin \phi_n^u] = 0$ under the $b$-bit uniform phase
quantization error distribution on $[-\pi / 2^b, \pi / 2^b]$. -/
theorem integral_sin_mul_quantizationPhaseErrorPDF_support (b : ℝ) :
    ∫ θ in -quantizationHalfWidth b..quantizationHalfWidth b,
      Real.sin θ * ((2 : ℝ) ^ b / (2 * Real.pi)) = 0 := by
  rw [intervalIntegral.integral_mul_const, integral_sin, Real.cos_neg, sub_self, zero_mul]

/-- First cosine trigonometric moment $\mathbb{E}[\cos \phi]$ under the uniform distribution on the
discrete two-point set $\{-\pi / 2^b, \pi / 2^b\}$ literally printed in Section II-B.4
(`irs.tex`, line 271). -/
def twoPointQuantizationPhaseFactor (b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.cos (-quantizationHalfWidth b) +
    (1 / 2 : ℝ) * Real.cos (quantizationHalfWidth b)

/-- The discrete two-point uniform law on $\{-\pi / 2^b, \pi / 2^b\}$ has cosine moment
$\cos(\pi / 2^b)$. -/
theorem twoPointQuantizationPhaseFactor_eq_cos (b : ℝ) :
    twoPointQuantizationPhaseFactor b = Real.cos (quantizationHalfWidth b) := by
  rw [twoPointQuantizationPhaseFactor, Real.cos_neg]; ring

/-- Counterexample for the discrete two-point support $\{-\pi / 2^b, \pi / 2^b\}$ printed in
Section II-B.4 (`irs.tex`, line 271): for every $b \ge 1$, its
cosine moment $\cos(\pi / 2^b)$ is strictly smaller than Proposition 2's Eq. (33) formula
$2^b \sin(\pi / 2^b) / \pi$ (which comes from the continuous interval $[-\pi / 2^b, \pi / 2^b]$). -/
theorem errata_quantization_twoPoint_lt_sinc {b : ℝ} (hb : 1 ≤ b) :
    twoPointQuantizationPhaseFactor b < quantizationPhaseFactor b := by
  rw [twoPointQuantizationPhaseFactor_eq_cos, quantizationPhaseFactor_eq_sinc]
  set x := quantizationHalfWidth b
  have hx_pos : 0 < x := quantizationHalfWidth_pos b
  have hx_le : x ≤ Real.pi / 2 := by
    rw [show x = Real.pi / (2 : ℝ) ^ b from rfl]
    have h2b : (2 : ℝ) ≤ (2 : ℝ) ^ b := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb
    exact div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two h2b
  rw [Real.sinc_of_ne_zero hx_pos.ne', lt_div_iff₀ hx_pos]
  let f : ℝ → ℝ := fun u ↦ Real.sin u - u * Real.cos u
  have hdf (t : ℝ) : HasDerivAt f (t * Real.sin t) t := by
    have h1 := Real.hasDerivAt_sin t
    have h2 := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    refine (h1.sub h2).congr_deriv ?_
    change Real.cos t - (1 * Real.cos t + t * -Real.sin t) = t * Real.sin t
    ring
  have hmono : StrictMonoOn f (Set.Icc 0 (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2)) ?_ fun t ht ↦ ?_
    · exact Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos) |>.continuousOn
    · rw [interior_Icc] at ht
      rw [(hdf t).deriv]
      exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos]))
  have hlt : f 0 < f x := hmono ⟨le_rfl, by positivity⟩ ⟨hx_pos.le, hx_le⟩ hx_pos
  simp only [f, Real.sin_zero, zero_mul, sub_zero] at hlt
  linarith

/-! ### Section II-B.5 & II-C: Composite Channel Gains, Achievable Rates & OMA
(Eq. (20)–(25), (27)) -/

/-- Post-adjustment composite channel gain
$H_u = \left|\sum_{n=1}^N |u_n| |h_n| e^{j\phi_n^u}\right|^2$ for user $u \in \{t, r\}$. -/
def compositeGain {ι : Type*} [Fintype ι] (u h : ι → ℂ) (phi : ι → ℝ) : ℝ :=
  ‖∑ n : ι, ((‖u n‖ * ‖h n‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (phi n : ℂ))‖ ^ 2

/-- Unfolds `compositeGain`. -/
theorem compositeGain_def {ι : Type*} [Fintype ι] (u h : ι → ℂ) (phi : ι → ℝ) :
    compositeGain u h phi =
      ‖∑ n : ι, ((‖u n‖ * ‖h n‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (phi n : ℂ))‖ ^ 2 := by rfl

/-- The composite channel gain $H_u$ is always nonnegative. -/
theorem compositeGain_nonneg {ι : Type*} [Fintype ι] (u h : ι → ℂ) (phi : ι → ℝ) :
    0 ≤ compositeGain u h phi := sq_nonneg _

/-- Connection between the realistic cascaded channel gain and `compositeGain`:
$|\mathbf{u}^T \mathbf{\Theta}_{\mathrm{real}} \mathbf{h}|^2 = \alpha^2 H_u$. -/
theorem norm_sq_cascadedChannel_eq_mul_compositeGain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u h : ι → ℂ) (α : ℝ) (phi : ι → ℝ) :
    ‖cascadedChannel u (transMatrix α (fun n ↦ realisticPhase (u n) (h n) (phi n))) h‖ ^ 2 =
      α ^ 2 * compositeGain u h phi :=
  norm_sq_cascadedChannel_realisticPhase u h α phi

/-- Under perfect phase adjustment ($\phi_n = 0$), $H_u = (\sum_n |u_n| |h_n|)^2$. -/
@[simp]
theorem compositeGain_zero {ι : Type*} [Fintype ι] (u h : ι → ℂ) :
    compositeGain u h (fun _ ↦ 0) = (∑ n : ι, ‖u n‖ * ‖h n‖) ^ 2 := by
  simp only [compositeGain_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Real-and-imaginary trigonometric decomposition of the composite channel gain:
$H_u = (\sum_n |u_n| |h_n| \cos \phi_n)^2 + (\sum_n |u_n| |h_n| \sin \phi_n)^2$. -/
theorem compositeGain_eq_add_sq {ι : Type*} [Fintype ι] (u h : ι → ℂ) (phi : ι → ℝ) :
    compositeGain u h phi =
      (∑ n : ι, ‖u n‖ * ‖h n‖ * Real.cos (phi n)) ^ 2 +
        (∑ n : ι, ‖u n‖ * ‖h n‖ * Real.sin (phi n)) ^ 2 := by
  rw [compositeGain_def, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  have hre : (∑ n : ι, ((‖u n‖ * ‖h n‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (phi n : ℂ))).re =
      ∑ n : ι, ‖u n‖ * ‖h n‖ * Real.cos (phi n) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have him : (∑ n : ι, ((‖u n‖ * ‖h n‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (phi n : ℂ))).im =
      ∑ n : ι, ‖u n‖ * ‖h n‖ * Real.sin (phi n) := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.im_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  rw [hre, him]

/-- Diagonal plus off-diagonal expansion of the composite channel gain $H_u$ (Eq. (27)):
$H_u = \sum_n |u_n|^2 |h_n|^2 + \sum_n \sum_{i \ne n} |u_n| |h_n| |u_i| |h_i|
(\cos \phi_n \cos \phi_i + \sin \phi_n \sin \phi_i)$. -/
theorem compositeGain_eq_diag_add_offDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u h : ι → ℂ) (phi : ι → ℝ) :
    compositeGain u h phi =
      (∑ n : ι, ‖u n‖ ^ 2 * ‖h n‖ ^ 2) +
        ∑ n : ι, ∑ i ∈ Finset.univ.erase n,
          ‖u n‖ * ‖h n‖ * ‖u i‖ * ‖h i‖ *
            (Real.cos (phi n) * Real.cos (phi i) + Real.sin (phi n) * Real.sin (phi i)) := by
  rw [compositeGain_eq_add_sq, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  have hpair :
      (∑ n : ι,
        ((∑ i : ι, ‖u n‖ * ‖h n‖ * Real.cos (phi n) * (‖u i‖ * ‖h i‖ * Real.cos (phi i))) +
         (∑ i : ι, ‖u n‖ * ‖h n‖ * Real.sin (phi n) * (‖u i‖ * ‖h i‖ * Real.sin (phi i))))) =
      ∑ n : ι, ∑ i : ι, ‖u n‖ * ‖h n‖ * ‖u i‖ * ‖h i‖ *
        (Real.cos (phi n) * Real.cos (phi i) + Real.sin (phi n) * Real.sin (phi i)) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hpair]
  have hsplit (n : ι) :
      (∑ i : ι, ‖u n‖ * ‖h n‖ * ‖u i‖ * ‖h i‖ *
        (Real.cos (phi n) * Real.cos (phi i) + Real.sin (phi n) * Real.sin (phi i))) =
      ‖u n‖ ^ 2 * ‖h n‖ ^ 2 +
        ∑ i ∈ Finset.univ.erase n, ‖u n‖ * ‖h n‖ * ‖u i‖ * ‖h i‖ *
          (Real.cos (phi n) * Real.cos (phi i) + Real.sin (phi n) * Real.sin (phi i)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
    congr 1
    calc ‖u n‖ * ‖h n‖ * ‖u n‖ * ‖h n‖ *
          (Real.cos (phi n) * Real.cos (phi n) + Real.sin (phi n) * Real.sin (phi n))
        = ‖u n‖ ^ 2 * ‖h n‖ ^ 2 * (Real.cos (phi n) ^ 2 + Real.sin (phi n) ^ 2) := by ring
      _ = ‖u n‖ ^ 2 * ‖h n‖ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  simp_rw [hsplit]
  exact Finset.sum_add_distrib

/-- Post-adjustment SNR $\gamma_t = \gamma_0 q_t^2 \eta_t \alpha^2 H_t$ of user $T$. -/
def postSNR_T (gamma_0 q_t eta_t α H_t : ℝ) : ℝ := gamma_0 * q_t ^ 2 * eta_t * α ^ 2 * H_t

/-- Post-adjustment SIC SINR $\gamma_{t \to r}$ of user $T$ decoding user $R$'s signal. -/
def postSINR_TtoR (P q_t q_r eta_t α sigma_0_sq H_t : ℝ) : ℝ :=
  (P * q_r ^ 2 * eta_t * α ^ 2 * H_t) / (P * q_t ^ 2 * eta_t * α ^ 2 * H_t + sigma_0_sq)

/-- Post-adjustment SINR $\gamma_r$ of user $R$ decoding its own signal. -/
def postSINR_R (P q_t q_r eta_r β sigma_0_sq H_r : ℝ) : ℝ :=
  (P * q_r ^ 2 * eta_r * β ^ 2 * H_r) / (P * q_t ^ 2 * eta_r * β ^ 2 * H_r + sigma_0_sq)

/-- Unfolds `postSNR_T`. -/
@[simp, grind =]
theorem postSNR_T_def (gamma_0 q_t eta_t α H_t : ℝ) :
    postSNR_T gamma_0 q_t eta_t α H_t = gamma_0 * q_t ^ 2 * eta_t * α ^ 2 * H_t := by rfl

/-- Unfolds `postSINR_TtoR`. -/
@[simp, grind =]
theorem postSINR_TtoR_def (P q_t q_r eta_t α sigma_0_sq H_t : ℝ) :
    postSINR_TtoR P q_t q_r eta_t α sigma_0_sq H_t =
      (P * q_r ^ 2 * eta_t * α ^ 2 * H_t) / (P * q_t ^ 2 * eta_t * α ^ 2 * H_t + sigma_0_sq) :=
  by rfl

/-- Unfolds `postSINR_R`. -/
@[simp, grind =]
theorem postSINR_R_def (P q_t q_r eta_r β sigma_0_sq H_r : ℝ) :
    postSINR_R P q_t q_r eta_r β sigma_0_sq H_r =
      (P * q_r ^ 2 * eta_r * β ^ 2 * H_r) / (P * q_t ^ 2 * eta_r * β ^ 2 * H_r + sigma_0_sq) :=
  by rfl

/-- Consistency of `rawSNR_T` and `postSNR_T` under realistic phase adjustment. -/
theorem rawSNR_T_realisticPhase_eq_postSNR_T {ι : Type*} [Fintype ι] [DecidableEq ι]
    (gamma_0 q_t eta_t α : ℝ) (g h : ι → ℂ) (phi_t : ι → ℝ) :
    rawSNR_T gamma_0 q_t eta_t g
        (transMatrix α (fun n ↦ realisticPhase (g n) (h n) (phi_t n))) h =
      postSNR_T gamma_0 q_t eta_t α (compositeGain g h phi_t) := by
  rw [rawSNR_T_def, norm_sq_cascadedChannel_eq_mul_compositeGain, postSNR_T_def]; ring

/-- Consistency of `rawSINR_TtoR` and `postSINR_TtoR` under realistic phase adjustment. -/
theorem rawSINR_TtoR_realisticPhase_eq_postSINR_TtoR {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P q_t q_r eta_t α sigma_0_sq : ℝ) (g h : ι → ℂ) (phi_t : ι → ℝ) :
    rawSINR_TtoR P q_t q_r eta_t sigma_0_sq g
        (transMatrix α (fun n ↦ realisticPhase (g n) (h n) (phi_t n))) h =
      postSINR_TtoR P q_t q_r eta_t α sigma_0_sq (compositeGain g h phi_t) := by
  rw [rawSINR_TtoR_def, norm_sq_cascadedChannel_eq_mul_compositeGain, postSINR_TtoR_def]; ring_nf

/-- Consistency of `rawSINR_R` and `postSINR_R` under realistic phase adjustment. -/
theorem rawSINR_R_realisticPhase_eq_postSINR_R {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P q_t q_r eta_r β sigma_0_sq : ℝ) (r h : ι → ℂ) (phi_r : ι → ℝ) :
    rawSINR_R P q_t q_r eta_r sigma_0_sq r
        (reflMatrix β (fun n ↦ realisticPhase (r n) (h n) (phi_r n))) h =
      postSINR_R P q_t q_r eta_r β sigma_0_sq (compositeGain r h phi_r) :=
  rawSINR_TtoR_realisticPhase_eq_postSINR_TtoR P q_t q_r eta_r β sigma_0_sq r h phi_r

/-- Instantaneous Shannon spectral efficiency $\log_2(1 + \gamma)$ in bits/s/Hz. -/
def rateLog2 (γ : ℝ) : ℝ := Real.logb 2 (1 + γ)

/-- Unfolds `rateLog2`. -/
@[grind =]
theorem rateLog2_def (γ : ℝ) : rateLog2 γ = Real.logb 2 (1 + γ) := by rfl

@[simp]
theorem rateLog2_zero : rateLog2 0 = 0 := by simp [rateLog2]

/-- Average achievable rate $R_t = \mathbb{E}[\log_2(1 + \gamma_t)]$ of transmitting user $T$. -/
def rateT {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (gamma_0 q_t eta_t α : ℝ) (H_t : Ω → ℝ) : ℝ :=
  ∫ ω, Real.logb 2 (1 + postSNR_T gamma_0 q_t eta_t α (H_t ω)) ∂μ

/-- Average achievable rate
$R_r = \mathbb{E}[\min\{\log_2(1 + \gamma_{t \to r}), \log_2(1 + \gamma_r)\}]$ of user $R$. -/
def rateR {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P q_t q_r eta_t eta_r α β sigma_0_sq : ℝ) (H_t H_r : Ω → ℝ) : ℝ :=
  ∫ ω, min (Real.logb 2 (1 + postSINR_TtoR P q_t q_r eta_t α sigma_0_sq (H_t ω)))
    (Real.logb 2 (1 + postSINR_R P q_t q_r eta_r β sigma_0_sq (H_r ω))) ∂μ

/-- Unfolds `rateT`. -/
theorem rateT_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (gamma_0 q_t eta_t α : ℝ) (H_t : Ω → ℝ) :
    rateT μ gamma_0 q_t eta_t α H_t =
      ∫ ω, Real.logb 2 (1 + postSNR_T gamma_0 q_t eta_t α (H_t ω)) ∂μ := by rfl

/-- Unfolds `rateR`. -/
theorem rateR_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P q_t q_r eta_t eta_r α β sigma_0_sq : ℝ) (H_t H_r : Ω → ℝ) :
    rateR μ P q_t q_r eta_t eta_r α β sigma_0_sq H_t H_r =
      ∫ ω, min (Real.logb 2 (1 + postSINR_TtoR P q_t q_r eta_t α sigma_0_sq (H_t ω)))
        (Real.logb 2 (1 + postSINR_R P q_t q_r eta_r β sigma_0_sq (H_r ω))) ∂μ := by rfl

/-- Post-adjustment SNR $\tilde{\gamma}_u = \gamma_0 \eta_u H_u$ in TDMA-based OMA. -/
def omaSNR (gamma_0 eta_u H_u : ℝ) : ℝ := gamma_0 * eta_u * H_u

/-- Average achievable rate $\tilde{R}_u = \frac{1}{2} \mathbb{E}[\log_2(1 + \tilde{\gamma}_u)]$
in the two-slot TDMA-based OMA scheme. -/
def omaRate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (gamma_0 eta_u : ℝ) (H_u : Ω → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω, Real.logb 2 (1 + omaSNR gamma_0 eta_u (H_u ω)) ∂μ

/-- Unfolds `omaSNR`. -/
@[simp, grind =]
theorem omaSNR_def (gamma_0 eta_u H_u : ℝ) :
    omaSNR gamma_0 eta_u H_u = gamma_0 * eta_u * H_u := by rfl

/-- Unfolds `omaRate`. -/
theorem omaRate_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (gamma_0 eta_u : ℝ) (H_u : Ω → ℝ) :
    omaRate μ gamma_0 eta_u H_u =
      (1 / 2 : ℝ) * ∫ ω, Real.logb 2 (1 + omaSNR gamma_0 eta_u (H_u ω)) ∂μ := by rfl

end Papers.arxiv_2112_11512
