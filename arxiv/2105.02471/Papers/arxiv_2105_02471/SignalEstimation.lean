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

public import Papers.arxiv_2105_02471.LevelSetGeometry

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Mode Index and Signal Strength Estimation via Spectrogram Level Sets (Theorems 4 and 5)

This module formalizes Section 4.3 (``, Definition 5
``, Theorem 4 ``, Theorem 5
``), Section 5 (Algorithm 1 `` and Remark 2),
and Sections 7.7–7.8 of Ghosh, Lin, and Sun (`arXiv:2105.02471v2`):

1. **Level-Set Estimators (`thetaHat`, `nearestInt`, `kHat`, `lambdaHat`, Definition 5)**:
   defines $\hat{\theta} = \max\{\theta \ge 0 : \psi_\theta = 1\}$,
   $\hat{k} = [[\pi \cdot (\min\{|z| : z \in \Lambda(\hat{\theta})\})^2]]$, and
   $\hat{\lambda} = \hat{\theta} / \prod_{t=1}^{\hat{k}} \sqrt{\hat{k}/(et)}$.
2. **Radial Decay Constants (`radialProfileRatio`, `betaBound`, `modeStrengthFactor`)**:
   proves $0 < \beta(k) < 1$ for $k \ge 1$, the radial decay bound $C(k, r) \le \beta(k)$ for
   $|r| \ge 1/(4k + 2)$, and the separation inequality for $C(k_0)$ (eq. `\eqref{eq:cknot}`).
3. **Mode and Strength Estimation Guarantees (`estimation_mode_index`, Theorem 4;
   `estimation_signal_strength`, Theorem 5)**:
   proves uniform high-probability recovery $\inf_{1 \le k \le k_0} \mathbb{P}_k[\hat{k} = k]
   \ge 1 - 4\exp(-(\tau^2/(2\pi))\log L)$ and relative error bound
   $\inf_{1 \le k \le k_0} \mathbb{P}_k[|\hat{\lambda}/|\lambda| - 1| \le \delta]$.
4. **Intrinsic Level-Set Learning Algorithm (`algMaxSpectrogram`, `algLevelSet`,
   `algModeEstimateOfRadii`, Algorithm 1, and Remark 2 grid/slice/chord-length/histogram
   constructions `remarkGridPoint`, `remarkLevelMatrix`, `remarkLineIndex`, `remarkSliceEntry`,
   `remarkSliceChordLengths`, `remarkAllChordLengths`, `remarkBinExceedsThreshold`)**.

## Formalization Notes

* **`levelset.tex:481–485` (`README.md#formalization-notes` §5)**: at $k = 0$, `betaBound 0 = 1`
  (`erratum_betaBound_zero_eq_one` in `SourceErrata.lean`), so `betaBound_lt_one` and
  `estimation_mode_index` / `estimation_signal_strength` require $1 \le k \le k_0$ per Section 4.1.
* **`levelset.tex:499, 1023`, Theorem 5 ``
  (`README.md#formalization-notes` §6)**:
  `\exp(14K/\delta)^2` denotes $\exp((14K/\delta)^2)$, matching $\tau(\delta) = \delta\sqrt{\log L}
  - 14K > 0$ at `levelset.tex:1023` (`erratum_exp_sq_parenthesization` in `SourceErrata.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Real ENNReal NNReal ComplexConjugate SchwartzMap

namespace Papers.arxiv_2105_02471

/-! ### 1. Spectrogram Level-Set Statistics ($\hat{\theta}$, $\hat{k}$, $\hat{\lambda}$) -/

/-- Nearest-integer rounding `[[x]]` (`round x : ℤ`). -/
def nearestInt (x : ℝ) : ℤ :=
  round x

/-- Unfolding lemma for `nearestInt`. -/
theorem nearestInt_def (x : ℝ) : nearestInt x = round x :=
  rfl

/-- If `|x - k| < 1 / 2` for `k : ℤ`, then `nearestInt x = k`. -/
theorem nearestInt_eq_of_abs_sub_lt_half {k : ℤ} {x : ℝ} (hx : |x - (k : ℝ)| < 1 / 2) :
    nearestInt x = k := by
  rcases abs_lt.mp hx with ⟨h1, h2⟩
  rw [nearestInt_def, round_eq, Int.floor_eq_iff]
  exact ⟨by linarith, by linarith⟩

/-- Maximum threshold $\hat{\theta} = \max\{\theta \ge 0 : \psi_\theta(y) = 1\}$. -/
def thetaHat (L : ℝ) (y : 𝓢'(ℝ, ℂ)) : ℝ :=
  sSup {theta : ℝ | 0 ≤ theta ∧ spectrogramDetectionTest L theta y = 1}

/-- Unfolding lemma for `thetaHat`. -/
theorem thetaHat_def (L : ℝ) (y : 𝓢'(ℝ, ℂ)) :
    thetaHat L y = sSup {theta : ℝ | 0 ≤ theta ∧ spectrogramDetectionTest L theta y = 1} :=
  rfl

/-- Estimated mode index $\hat{k} = [[\pi \cdot (\min\{|z| : z \in \Lambda(\hat{\theta})\})^2]]$. -/
def kHat (L : ℝ) (y : 𝓢'(ℝ, ℂ)) : ℕ :=
  Int.toNat
    (nearestInt
      (Real.pi *
        (sInf ((fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ''
          spectrogramLevelSet L (thetaHat L y) y)) ^ 2))

/-- Unfolding lemma for `kHat`. -/
theorem kHat_def (L : ℝ) (y : 𝓢'(ℝ, ℂ)) :
    kHat L y =
      Int.toNat
        (nearestInt
          (Real.pi *
            (sInf ((fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ''
              spectrogramLevelSet L (thetaHat L y) y)) ^ 2)) :=
  rfl

/-- Estimated signal strength $\hat{\lambda} = \hat{\theta} / \prod_{t=1}^{\hat{k}}
\sqrt{\hat{k}/(et)}$. -/
def lambdaHat (L : ℝ) (y : 𝓢'(ℝ, ℂ)) : ℝ :=
  thetaHat L y / hermitePeakValue (kHat L y)

/-- Unfolding lemma for `lambdaHat`. -/
theorem lambdaHat_def (L : ℝ) (y : 𝓢'(ℝ, ℂ)) :
    lambdaHat L y = thetaHat L y / hermitePeakValue (kHat L y) :=
  rfl

/-- Maximum spectrogram amplitude
$m_L := \max_{u + iv \in \mathbb{B}_L} \lVert V_g y(u, v)\rVert$. -/
def algMaxSpectrogram (L : ℝ) (y : 𝓢'(ℝ, ℂ)) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ ‖distStft gaussianWindowSchwartz y p.1 p.2‖) ''
    {p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ gaborBox L})

/-- Unfolding lemma for `algMaxSpectrogram`. -/
theorem algMaxSpectrogram_def (L : ℝ) (y : 𝓢'(ℝ, ℂ)) :
    algMaxSpectrogram L y =
      sSup ((fun p : ℝ × ℝ ↦ ‖distStft gaussianWindowSchwartz y p.1 p.2‖) ''
        {p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ gaborBox L}) :=
  rfl

/-! ### 2. Continuity of `distStft` and Exact Suprema on $\mathbb{B}_L$ -/

private lemma continuous_distStft_gaussianWindow (y : 𝓢'(ℝ, ℂ)) :
    Continuous (fun p : ℝ × ℝ ↦ distStft gaussianWindowSchwartz y p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ distStft gaussianWindowSchwartz y p.1 p.2) =
      fun p : ℝ × ℝ ↦
        ((Real.sqrt Real.pi)⁻¹ : ℂ) * whiteNoiseGabor y ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    ext p
    have h := whiteNoiseGabor_eq_sqrt_pi_mul_distStft y p.1 p.2
    have hne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [h, inv_mul_cancel_left₀ hne]
  rw [heq]
  exact continuous_const.mul ((continuous_whiteNoiseGabor y).comp (by fun_prop))

private def boxPairs (L : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ gaborBox L}

private lemma boxPairs_eq_Icc (L : ℝ) :
    boxPairs L = Icc (-L) L ×ˢ Icc (-L) L := by
  ext p
  simp only [boxPairs, mem_ofPred_eq, mem_gaborBox, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
    sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add, max_le_iff, abs_le,
    mem_prod, mem_Icc]

private lemma isCompact_boxPairs (L : ℝ) : IsCompact (boxPairs L) := by
  rw [boxPairs_eq_Icc]
  exact isCompact_Icc.prod isCompact_Icc

private lemma nonempty_boxPairs {L : ℝ} (hL : 0 ≤ L) : (boxPairs L).Nonempty := by
  refine ⟨(0, 0), ?_⟩
  rw [boxPairs_eq_Icc]
  simp [hL]

private lemma exists_max_on_boxPairs {L : ℝ} (hL : 0 ≤ L) (y : 𝓢'(ℝ, ℂ)) :
    ∃ p₀ ∈ boxPairs L,
      IsMaxOn (fun p : ℝ × ℝ ↦ ‖distStft gaussianWindowSchwartz y p.1 p.2‖) (boxPairs L) p₀ :=
  (isCompact_boxPairs L).exists_isMaxOn (nonempty_boxPairs hL)
    (continuous_distStft_gaussianWindow y).norm.continuousOn

private lemma isMaxOn_boxPairs_csSup_eq {L : ℝ} {y : 𝓢'(ℝ, ℂ)} {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ boxPairs L)
    (hmax : IsMaxOn (fun p : ℝ × ℝ ↦ ‖distStft gaussianWindowSchwartz y p.1 p.2‖)
      (boxPairs L) p₀) :
    algMaxSpectrogram L y = ‖distStft gaussianWindowSchwartz y p₀.1 p₀.2‖ := by
  refine le_antisymm ?_
    (le_csSup ⟨‖distStft gaussianWindowSchwartz y p₀.1 p₀.2‖, ?_⟩ (mem_image_of_mem _ hp₀))
  · refine csSup_le (Set.Nonempty.image _ ⟨p₀, hp₀⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hmax hp
  · rintro _ ⟨p, hp, rfl⟩
    exact hmax hp

private lemma norm_distStft_le_boxSupNorm {L : ℝ} (hL : 0 ≤ L) {y : 𝓢'(ℝ, ℂ)} {p : ℝ × ℝ}
    (hp : p ∈ boxPairs L) :
    ‖distStft gaussianWindowSchwartz y p.1 p.2‖ ≤ algMaxSpectrogram L y := by
  obtain ⟨p₀, hp₀, hmax⟩ := exists_max_on_boxPairs hL y
  rw [isMaxOn_boxPairs_csSup_eq hp₀ hmax]
  exact hmax hp

private lemma boxSupNorm_nonneg {L : ℝ} (hL : 0 ≤ L) (y : 𝓢'(ℝ, ℂ)) :
    0 ≤ algMaxSpectrogram L y :=
  (norm_nonneg _).trans (norm_distStft_le_boxSupNorm hL (nonempty_boxPairs hL).some_mem)

/-- Equivalence `algMaxSpectrogram L y = thetaHat L y` for `0 ≤ L`. -/
theorem algMaxSpectrogram_eq_thetaHat {L : ℝ} (hL : 0 ≤ L) (y : 𝓢'(ℝ, ℂ)) :
    algMaxSpectrogram L y = thetaHat L y := by
  have hset :
      {theta : ℝ | 0 ≤ theta ∧ spectrogramDetectionTest L theta y = 1} =
        Icc 0 (algMaxSpectrogram L y) := by
    ext theta
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨ht0, htest⟩
      have hne : (spectrogramLevelSet L theta y).Nonempty := by
        by_contra hne
        simp [spectrogramDetectionTest_def, hne] at htest
      rcases hne with ⟨p, hp_box, hp_ge⟩
      exact ⟨ht0, hp_ge.trans (norm_distStft_le_boxSupNorm hL hp_box)⟩
    · rintro ⟨ht0, htle⟩
      obtain ⟨p₀, hp₀, hmax⟩ := exists_max_on_boxPairs hL y
      have hsup := isMaxOn_boxPairs_csSup_eq hp₀ hmax
      have hne : (spectrogramLevelSet L theta y).Nonempty :=
        ⟨p₀, hp₀, htle.trans_eq hsup⟩
      refine ⟨ht0, ?_⟩
      simp [spectrogramDetectionTest_def, hne]
  rw [thetaHat_def, hset, csSup_Icc (boxSupNorm_nonneg hL y)]

private lemma thetaHat_eq_boxSupNorm {L : ℝ} (hL : 0 ≤ L) (y : 𝓢'(ℝ, ℂ)) :
    thetaHat L y = algMaxSpectrogram L y :=
  (algMaxSpectrogram_eq_thetaHat hL y).symm

private lemma nonempty_spectrogramLevelSet_thetaHat {L : ℝ} (hL : 0 ≤ L) (y : 𝓢'(ℝ, ℂ)) :
    (spectrogramLevelSet L (thetaHat L y) y).Nonempty := by
  obtain ⟨p₀, hp₀, hmax⟩ := exists_max_on_boxPairs hL y
  rw [thetaHat_eq_boxSupNorm hL y, isMaxOn_boxPairs_csSup_eq hp₀ hmax]
  exact ⟨p₀, hp₀, le_rfl⟩

private lemma isCompact_spectrogramLevelSet_thetaHat (L : ℝ) (y : 𝓢'(ℝ, ℂ)) :
    IsCompact (spectrogramLevelSet L (thetaHat L y) y) := by
  have heq : spectrogramLevelSet L (thetaHat L y) y =
      boxPairs L ∩
        {p : ℝ × ℝ | thetaHat L y ≤ ‖distStft gaussianWindowSchwartz y p.1 p.2‖} := by
    ext p
    rfl
  rw [heq]
  exact (isCompact_boxPairs L).inter_right
    (isClosed_Ici.preimage (continuous_distStft_gaussianWindow y).norm)

private lemma kHat_eq_of_forall_mem_thetaHat {L : ℝ} (hL : 0 ≤ L) {y : 𝓢'(ℝ, ℂ)} {k : ℕ}
    (hmem : ∀ p ∈ spectrogramLevelSet L (thetaHat L y) y,
      |Real.pi * (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ 2 - (k : ℝ)| < 1 / 2) :
    kHat L y = k := by
  let S : Set ℝ :=
    (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) '' spectrogramLevelSet L (thetaHat L y) y
  have hS_comp : IsCompact S :=
    (isCompact_spectrogramLevelSet_thetaHat L y).image (by fun_prop)
  have hS_ne : S.Nonempty :=
    (nonempty_spectrogramLevelSet_thetaHat hL y).image _
  obtain ⟨p, hp_mem, hp_eq⟩ := hS_comp.sInf_mem hS_ne
  rw [kHat_def]
  change Int.toNat (nearestInt (Real.pi * (sInf S) ^ 2)) = k
  rw [← hp_eq]
  have hround : nearestInt (Real.pi * (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ 2) = (k : ℤ) :=
    nearestInt_eq_of_abs_sub_lt_half (by exact_mod_cast hmem p hp_mem)
  rw [hround, Int.toNat_natCast]

/-! ### 3. Radial Profile Decay Bounds ($\beta(k)$ and $C(k_0)$) -/

/-- Normalized radial profile ratio $C(k, r) = (1 + r)^k / e^{k(r + r^2/2)}$. -/
def radialProfileRatio (k : ℕ) (r : ℝ) : ℝ :=
  (1 + r) ^ k / Real.exp ((k : ℝ) * (r + r ^ 2 / 2))

/-- Unfolding lemma for `radialProfileRatio`. -/
theorem radialProfileRatio_def (k : ℕ) (r : ℝ) :
    radialProfileRatio k r = (1 + r) ^ k / Real.exp ((k : ℝ) * (r + r ^ 2 / 2)) :=
  rfl

/-- Radial decay factor $\beta(k) = \max\{C(k, 1/(4k+2)), C(k, -1/(4k+2))\}$. -/
def betaBound (k : ℕ) : ℝ :=
  max (radialProfileRatio k (1 / (4 * (k : ℝ) + 2)))
    (radialProfileRatio k (-1 / (4 * (k : ℝ) + 2)))

/-- Unfolding lemma for `betaBound`. -/
theorem betaBound_def (k : ℕ) :
    betaBound k =
      max (radialProfileRatio k (1 / (4 * (k : ℝ) + 2)))
        (radialProfileRatio k (-1 / (4 * (k : ℝ) + 2))) :=
  rfl

/-- Mode separation constant
$C(k_0) = \frac{2}{5(1 - \max_{1 \le k \le \max(1, k_0)} \beta(k))} + 1$. -/
def modeStrengthFactor (k₀ : ℕ) : ℝ :=
  2 / (5 * (1 - (Finset.Icc 1 (max 1 k₀)).sup'
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 k₀⟩⟩ betaBound)) + 1

/-- Unfolding lemma for `modeStrengthFactor`. -/
theorem modeStrengthFactor_def (k₀ : ℕ) :
    modeStrengthFactor k₀ =
      2 / (5 * (1 - (Finset.Icc 1 (max 1 k₀)).sup'
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 k₀⟩⟩ betaBound)) + 1 :=
  rfl

/-- `0 < betaBound k` for every `1 ≤ k`. -/
theorem betaBound_pos {k : ℕ} (hk : 1 ≤ k) : 0 < betaBound k := by
  dsimp only [betaBound, radialProfileRatio]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : 0 < 1 + 1 / (4 * (k : ℝ) + 2) := by positivity
  exact lt_of_lt_of_le (div_pos (pow_pos h1 k) (Real.exp_pos _)) (le_max_left _ _)

/-- `betaBound k < 1` for every `1 ≤ k`. -/
theorem betaBound_lt_one {k : ℕ} (hk : 1 ≤ k) : betaBound k < 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsingle : ∀ r : ℝ, -1 < r → r ≠ 0 → radialProfileRatio k r < 1 := by
    intro r hr1 hr0
    dsimp only [radialProfileRatio]
    rw [div_lt_one (Real.exp_pos _)]
    have h1r_pos : 0 < 1 + r := by linarith
    have hlog : Real.log (1 + r) ≤ r := by
      linarith [Real.log_le_sub_one_of_pos h1r_pos]
    have hr_sq : 0 < r ^ 2 / 2 := by positivity
    have hlt_exp : (k : ℝ) * Real.log (1 + r) < (k : ℝ) * (r + r ^ 2 / 2) :=
      mul_lt_mul_of_pos_left (by linarith) hk_pos
    calc (1 + r) ^ k = (1 + r) ^ (k : ℝ) := (Real.rpow_natCast (1 + r) k).symm
      _ = Real.exp ((k : ℝ) * Real.log (1 + r)) := by
          rw [Real.rpow_def_of_pos h1r_pos, mul_comm]
      _ < Real.exp ((k : ℝ) * (r + r ^ 2 / 2)) := Real.exp_lt_exp.mpr hlt_exp
  dsimp only [betaBound]
  refine max_lt (hsingle _ ?_ ?_) (hsingle _ ?_ ?_)
  · have : 0 < 1 / (4 * (k : ℝ) + 2) := by positivity
    linarith
  · positivity
  · have hden : (6 : ℝ) ≤ 4 * (k : ℝ) + 2 := by
      have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
      linarith
    have hle : -(1 / (4 * (k : ℝ) + 2)) ≥ -(1 / 6) :=
      neg_le_neg (one_div_le_one_div_of_le (by norm_num) hden)
    have hneg_eq : -1 / (4 * (k : ℝ) + 2) = -(1 / (4 * (k : ℝ) + 2)) := by ring
    linarith
  · apply div_ne_zero (by norm_num)
    positivity

private lemma radialProfileRatio_eq_exp {k : ℕ} {r : ℝ} (hr : -1 < r) :
    radialProfileRatio k r =
      Real.exp ((k : ℝ) * (Real.log (1 + r) - (r + r ^ 2 / 2))) := by
  dsimp only [radialProfileRatio]
  have h1r : 0 < 1 + r := by linarith
  rw [div_eq_mul_inv, ← Real.exp_neg]
  have hpow : (1 + r) ^ k = Real.exp ((k : ℝ) * Real.log (1 + r)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1r, mul_comm]
  rw [hpow, ← Real.exp_add]
  congr 1
  ring

private lemma radial_log_aux_hasDerivAt {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + t) - (t + t ^ 2 / 2))
      (-(x * (2 + x)) / (1 + x)) x := by
  have h1x : 0 < 1 + x := by linarith
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
    simpa using ((hasDerivAt_id x).const_add 1).log h1x.ne'
  have hd2 : HasDerivAt (fun t : ℝ ↦ t + t ^ 2 / 2) (1 + x) x := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 : ℝ) * x ^ (2 - 1) / 2) x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    convert (hasDerivAt_id' x).add hpow using 1
    norm_num
  convert hd1.sub hd2 using 1
  field_simp [h1x.ne']
  ring

/-- Radial profile decay bound `radialProfileRatio k r ≤ betaBound k` whenever `1 ≤ k`, `-1 ≤ r`,
and `1 / (4k + 2) ≤ |r|`. -/
theorem radialProfileRatio_le_betaBound {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hr_ge : -1 ≤ r) (hr_abs : 1 / (4 * (k : ℝ) + 2) ≤ |r|) :
    radialProfileRatio k r ≤ betaBound k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rcases eq_or_lt_of_le hr_ge with rfl | hr_gt
  · dsimp only [radialProfileRatio]
    have hpow0 : (1 + (-1 : ℝ)) ^ k = 0 := by
      have hk0 : k ≠ 0 := Nat.ne_of_gt hk
      simp [hk0]
    rw [hpow0, zero_div]
    exact (betaBound_pos hk).le
  · let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t + t ^ 2 / 2)
    have hanti_pos : AntitoneOn g (Ioi 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
      · intro x hx
        have hx0 : (0 : ℝ) < x := mem_Ioi.mp hx
        exact (radial_log_aux_hasDerivAt (by linarith)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        have hx0 : (0 : ℝ) < x := mem_Ioi.mp hx
        exact (radial_log_aux_hasDerivAt (by linarith)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        have hx0 : (0 : ℝ) < x := mem_Ioi.mp hx
        rw [(radial_log_aux_hasDerivAt (by linarith)).deriv]
        have hnum : 0 ≤ x * (2 + x) := by positivity
        have hden : 0 < 1 + x := by linarith
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) hden.le
    have hmono_neg : MonotoneOn g (Ioo (-1) 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo (-1) 0) ?_ ?_ ?_
      · intro x hx
        exact (radial_log_aux_hasDerivAt (mem_Ioo.mp hx).1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioo] at hx
        exact (radial_log_aux_hasDerivAt (mem_Ioo.mp hx).1).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ioo] at hx
        rcases mem_Ioo.mp hx with ⟨hx1, hx0⟩
        rw [(radial_log_aux_hasDerivAt hx1).deriv]
        have h1x : 0 < 1 + x := by linarith
        have h2x : 0 < 2 + x := by linarith
        have hnum : 0 ≤ -(x * (2 + x)) := by nlinarith
        exact div_nonneg hnum h1x.le
    rcases le_or_gt 0 r with hr0 | hr0
    · have hr_pos : 1 / (4 * (k : ℝ) + 2) ≤ r := by
        rwa [abs_of_nonneg hr0] at hr_abs
      have hc_pos : 0 < 1 / (4 * (k : ℝ) + 2) := by positivity
      have hg_le : g r ≤ g (1 / (4 * (k : ℝ) + 2)) :=
        hanti_pos hc_pos (hc_pos.trans_le hr_pos) hr_pos
      have hrat_le : radialProfileRatio k r ≤ radialProfileRatio k (1 / (4 * (k : ℝ) + 2)) := by
        rw [radialProfileRatio_eq_exp hr_gt, radialProfileRatio_eq_exp (by linarith)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg_le hk_pos.le)
      exact hrat_le.trans (le_max_left _ _)
    · have hr_neg : r ≤ -(1 / (4 * (k : ℝ) + 2)) := by
        rw [abs_of_neg hr0] at hr_abs
        linarith
      have hden : (6 : ℝ) ≤ 4 * (k : ℝ) + 2 := by
        have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
        linarith
      have hc_gt : -1 < -(1 / (4 * (k : ℝ) + 2)) := by
        have hle : -(1 / (4 * (k : ℝ) + 2)) ≥ -(1 / 6) :=
          neg_le_neg (one_div_le_one_div_of_le (by norm_num) hden)
        linarith
      have hc_lt0 : -(1 / (4 * (k : ℝ) + 2)) < 0 :=
        neg_lt_zero.mpr (by positivity)
      have hg_le : g r ≤ g (-(1 / (4 * (k : ℝ) + 2))) :=
        hmono_neg ⟨hr_gt, hr0⟩ ⟨hc_gt, hc_lt0⟩ hr_neg
      have hrat_le : radialProfileRatio k r ≤ radialProfileRatio k (-(1 / (4 * (k : ℝ) + 2))) := by
        rw [radialProfileRatio_eq_exp hr_gt, radialProfileRatio_eq_exp hc_gt]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg_le hk_pos.le)
      have hneg_eq : -(1 / (4 * (k : ℝ) + 2)) = -1 / (4 * (k : ℝ) + 2) := by ring
      rw [hneg_eq] at hrat_le
      exact hrat_le.trans (le_max_right _ _)

/-- `1 < modeStrengthFactor k₀` for every `k₀ : ℕ`. -/
theorem one_lt_modeStrengthFactor (k₀ : ℕ) : 1 < modeStrengthFactor k₀ := by
  dsimp only [modeStrengthFactor]
  have hsup_lt :
      (Finset.Icc 1 (max 1 k₀)).sup'
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 k₀⟩⟩ betaBound < 1 := by
    obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 k₀⟩⟩ betaBound
    rw [hj_eq]
    exact betaBound_lt_one (Finset.mem_Icc.mp hj).1
  have hpos :
      0 < 2 / (5 * (1 - (Finset.Icc 1 (max 1 k₀)).sup'
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 k₀⟩⟩ betaBound)) := by
    apply div_pos (by norm_num)
    linarith
  linarith

/-- Separation inequality `β(k) (1 + 1 / (5 C(k₀) β(k))) < 1 - 1 / (5 C(k₀))` for `1 ≤ k ≤ k₀`. -/
theorem betaBound_separation_lt {k₀ k : ℕ} (hk1 : 1 ≤ k) (hkk0 : k ≤ k₀) :
    betaBound k * (1 + 1 / (5 * modeStrengthFactor k₀ * betaBound k)) <
      1 - 1 / (5 * modeStrengthFactor k₀) := by
  let bMax : ℝ :=
    (Finset.Icc 1 (max 1 k₀)).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 k₀⟩⟩ betaBound
  have hb_pos : 0 < betaBound k := betaBound_pos hk1
  have hb_le : betaBound k ≤ bMax :=
    Finset.le_sup' betaBound (Finset.mem_Icc.mpr ⟨hk1, hkk0.trans (le_max_right 1 k₀)⟩)
  have hbMax_lt : bMax < 1 := by
    obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 k₀⟩⟩ betaBound
    change (Finset.Icc 1 (max 1 k₀)).sup' _ betaBound < 1
    rw [hj_eq]
    exact betaBound_lt_one (Finset.mem_Icc.mp hj).1
  have h1b_pos : 0 < 1 - bMax := by linarith
  have hC_pos : 0 < modeStrengthFactor k₀ := zero_lt_one.trans (one_lt_modeStrengthFactor k₀)
  have hC_gt : 2 / (5 * (1 - bMax)) < modeStrengthFactor k₀ := by
    dsimp only [modeStrengthFactor, bMax]
    linarith
  have h5C_gt : 2 / (1 - bMax) < 5 * modeStrengthFactor k₀ := by
    have hmul := mul_lt_mul_of_pos_left hC_gt (by norm_num : (0 : ℝ) < 5)
    convert hmul using 1
    field_simp [h1b_pos.ne']
  have hfrac_lt : 2 / (5 * modeStrengthFactor k₀) < 1 - bMax := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ h1b_pos).mp h5C_gt
    linarith
  have hsimp :
      betaBound k * (1 + 1 / (5 * modeStrengthFactor k₀ * betaBound k)) =
        betaBound k + 1 / (5 * modeStrengthFactor k₀) := by
    field_simp [hb_pos.ne', hC_pos.ne']
  have h2_eq : 2 / (5 * modeStrengthFactor k₀) =
      1 / (5 * modeStrengthFactor k₀) + 1 / (5 * modeStrengthFactor k₀) := by ring
  rw [hsimp]
  linarith

/-! ### 4. Mode Index Estimation Theorem (Theorem 4) -/

private lemma kHat_eq_of_whiteNoiseGaborSup_le {k₀ k : ℕ} (hk1 : 1 ≤ k) (hkk0 : k ≤ k₀)
    {L lam tau : ℝ}
    (hL : max (Real.sqrt ((k₀ : ℝ) / Real.pi)) Real.pi ≤ L)
    (htau : 0 < tau)
    (hlam :
      5 * modeStrengthFactor k₀ * Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) *
        (minimaxPeakValue k₀)⁻¹ * Real.sqrt (Real.log L) ≤ |lam|)
    {ξ : 𝓢'(ℝ, ℂ)}
    (hnoise :
      whiteNoiseGaborSup L ξ ≤
        Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) * Real.sqrt (Real.log L)) :
    kHat L (noisyModeSignal lam k ξ) = k := by
  have hL_pi : Real.pi ≤ L := (le_max_right _ _).trans hL
  have hL_rad0 : Real.sqrt ((k₀ : ℝ) / Real.pi) ≤ L := (le_max_left _ _).trans hL
  have hL_nonneg : 0 ≤ L := Real.pi_pos.le.trans hL_pi
  have hL_gt1 : (1 : ℝ) < L := by linarith [Real.pi_gt_three]
  have hlog_pos : 0 < Real.log L := Real.log_pos hL_gt1
  have hK_pos : 0 < whiteNoiseBoundConst := whiteNoiseBoundConst_pos
  have hC_gt1 : 1 < modeStrengthFactor k₀ := one_lt_modeStrengthFactor k₀
  have hC_pos : 0 < modeStrengthFactor k₀ := zero_lt_one.trans hC_gt1
  have hM_pos : 0 < hermitePeakValue k := hermitePeakValue_pos k
  let B : ℝ := Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) * Real.sqrt (Real.log L)
  have hB_pos : 0 < B := by positivity
  have h5CB_le : 5 * modeStrengthFactor k₀ * B ≤ |lam| * hermitePeakValue k := by
    have hm_le := minimaxPeakValue_le_of_mem_Icc hk1 hkk0
    have hinv_le : (hermitePeakValue k)⁻¹ ≤ (minimaxPeakValue k₀)⁻¹ :=
      inv_anti₀ (minimaxPeakValue_pos k₀) hm_le
    have h1 :
        5 * modeStrengthFactor k₀ * Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) *
          (hermitePeakValue k)⁻¹ * Real.sqrt (Real.log L) ≤ |lam| := by
      calc 5 * modeStrengthFactor k₀ * Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) *
            (hermitePeakValue k)⁻¹ * Real.sqrt (Real.log L)
          = 5 * modeStrengthFactor k₀ * Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) *
              Real.sqrt (Real.log L) * (hermitePeakValue k)⁻¹ := by ring
        _ ≤ 5 * modeStrengthFactor k₀ * Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) *
              Real.sqrt (Real.log L) * (minimaxPeakValue k₀)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = 5 * modeStrengthFactor k₀ * Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) *
              (minimaxPeakValue k₀)⁻¹ * Real.sqrt (Real.log L) := by ring
        _ ≤ |lam| := hlam
    have h2 :
        5 * modeStrengthFactor k₀ * Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) *
          Real.sqrt (Real.log L) ≤ |lam| * hermitePeakValue k := by
      calc 5 * modeStrengthFactor k₀ * Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) *
            Real.sqrt (Real.log L)
          = (5 * modeStrengthFactor k₀ * Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) *
              (hermitePeakValue k)⁻¹ * Real.sqrt (Real.log L)) * hermitePeakValue k := by
            field_simp [hM_pos.ne']
        _ ≤ |lam| * hermitePeakValue k :=
            mul_le_mul_of_nonneg_right h1 hM_pos.le
    dsimp only [B]
    linarith
  have hlam_pos : 0 < |lam| := by
    have : 0 < |lam| * hermitePeakValue k := lt_of_lt_of_le (by positivity) h5CB_le
    exact pos_of_mul_pos_left this hM_pos.le
  let y : 𝓢'(ℝ, ℂ) := noisyModeSignal lam k ξ
  -- Lower bound at peak circle point `(√(k/π), 0)`
  let r₀ : ℝ := Real.sqrt ((k : ℝ) / Real.pi)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  have hr₀_le_L : r₀ ≤ L := by
    calc r₀ ≤ Real.sqrt ((k₀ : ℝ) / Real.pi) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hkk0) Real.pi_pos.le)
      _ ≤ L := hL_rad0
  have hp₀_box : (r₀, (0 : ℝ)) ∈ boxPairs L := by
    rw [boxPairs_eq_Icc, mem_prod, mem_Icc, mem_Icc]
    refine ⟨⟨?_, hr₀_le_L⟩, ⟨by linarith, hL_nonneg⟩⟩
    linarith [Real.sqrt_nonneg ((k : ℝ) / Real.pi)]
  have hpeak₀ :
      ‖distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) r₀ 0‖ =
        hermitePeakValue k := by
    rw [norm_distStft_gaussianWindow_paperHermite]
    refine norm_stft_gaussianWindow_paperHermite_eq_max_of_radius k ?_
    dsimp only [r₀]
    rw [Real.sq_sqrt (by positivity), zero_pow (by decide), add_zero]
  have hnoise₀ : ‖distStft gaussianWindowSchwartz ξ r₀ 0‖ ≤ B :=
    (norm_distStft_le_whiteNoiseGaborSup hp₀_box ξ).trans hnoise
  have hfy₀_ge :
      |lam| * hermitePeakValue k * (1 - 1 / (5 * modeStrengthFactor k₀)) ≤
        ‖distStft gaussianWindowSchwartz y r₀ 0‖ := by
    have htri :
        ‖((lam : ℂ) * distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) r₀ 0)‖ ≤
          ‖distStft gaussianWindowSchwartz y r₀ 0‖ +
            ‖distStft gaussianWindowSchwartz ξ r₀ 0‖ := by
      dsimp only [y]
      rw [distStft_noisyModeSignal]
      simpa [add_sub_cancel_right] using
        norm_sub_le
          ((lam : ℂ) * distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) r₀ 0 +
            distStft gaussianWindowSchwartz ξ r₀ 0)
          (distStft gaussianWindowSchwartz ξ r₀ 0)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hpeak₀] at htri
    have hB_le : B ≤ |lam| * hermitePeakValue k * (1 / (5 * modeStrengthFactor k₀)) := by
      calc B = (5 * modeStrengthFactor k₀ * B) * (1 / (5 * modeStrengthFactor k₀)) := by
            field_simp [hC_pos.ne']
        _ ≤ (|lam| * hermitePeakValue k) * (1 / (5 * modeStrengthFactor k₀)) :=
            mul_le_mul_of_nonneg_right h5CB_le (by positivity)
    linarith
  refine kHat_eq_of_forall_mem_thetaHat hL_nonneg ?_
  intro p ⟨hp_box, hp_ge⟩
  rw [thetaHat_eq_boxSupNorm hL_nonneg] at hp_ge
  have hp_max : ‖distStft gaussianWindowSchwartz y r₀ 0‖ ≤
      ‖distStft gaussianWindowSchwartz y p.1 p.2‖ :=
    (norm_distStft_le_boxSupNorm hL_nonneg hp₀_box).trans hp_ge
  by_contra hfar
  push Not at hfar
  let rho : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  let r : ℝ := rho / r₀ - 1
  have hrho_nonneg : 0 ≤ rho := Real.sqrt_nonneg _
  have hr_ge_neg1 : -1 ≤ r := by
    dsimp only [r]
    have : 0 ≤ rho / r₀ := div_nonneg hrho_nonneg hr₀_pos.le
    linarith
  have hrho_eq : rho = (1 + r) * r₀ := by
    dsimp only [r]
    field_simp [hr₀_pos.ne']
    ring
  have hr_abs : 1 / (4 * (k : ℝ) + 2) ≤ |r| := by
    by_contra hr_lt
    push Not at hr_lt
    have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
    have h2r_abs : |2 + r| ≤ 2 + 1 / (4 * (k : ℝ) + 2) := by
      calc |2 + r| ≤ |(2 : ℝ)| + |r| := abs_add_le 2 r
        _ = 2 + |r| := by norm_num
        _ ≤ 2 + 1 / (4 * (k : ℝ) + 2) := by linarith
    have hprod_lt : |r| * |2 + r| < 1 / (2 * (k : ℝ)) := by
      have h1 : |r| * |2 + r| ≤
          (1 / (4 * (k : ℝ) + 2)) * (2 + 1 / (4 * (k : ℝ) + 2)) :=
        mul_le_mul hr_lt.le h2r_abs (abs_nonneg _) (by positivity)
      have h2 : (1 / (4 * (k : ℝ) + 2)) * (2 + 1 / (4 * (k : ℝ) + 2)) < 1 / (2 * (k : ℝ)) := by
        have hrew : (1 / (4 * (k : ℝ) + 2)) * (2 + 1 / (4 * (k : ℝ) + 2)) =
            (8 * (k : ℝ) + 5) / (4 * (k : ℝ) + 2) ^ 2 := by
          field_simp [show (4 * (k : ℝ) + 2) ≠ 0 by positivity]
          ring
        rw [hrew, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact h1.trans_lt h2
    have hdiff_eq : Real.pi * rho ^ 2 - (k : ℝ) = (k : ℝ) * (r * (2 + r)) := by
      rw [hrho_eq, mul_pow]
      have hr₀_sq : r₀ ^ 2 = (k : ℝ) / Real.pi :=
        Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) / Real.pi)
      rw [hr₀_sq]
      field_simp [Real.pi_ne_zero]
      ring
    have hdiff_lt : |Real.pi * rho ^ 2 - (k : ℝ)| < 1 / 2 := by
      rw [hdiff_eq, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      calc (k : ℝ) * (|r| * |2 + r|) < (k : ℝ) * (1 / (2 * (k : ℝ))) :=
            mul_lt_mul_of_pos_left hprod_lt (Nat.cast_pos.mpr hk1)
        _ = 1 / 2 := by field_simp [show (k : ℝ) ≠ 0 by positivity]
    dsimp only [rho] at hdiff_lt
    linarith
  have hhk_ratio :
      ‖distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p.1 p.2‖ /
        hermitePeakValue k = radialProfileRatio k r := by
    rw [norm_distStft_gaussianWindow_paperHermite]
    have hsub_eq :
        Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - Real.sqrt ((k : ℝ) / Real.pi) =
          r * Real.sqrt ((k : ℝ) / Real.pi) := by
      change rho - r₀ = r * r₀
      rw [hrho_eq]
      ring
    exact norm_stft_gaussianWindow_paperHermite_div_max_eq k hsub_eq
  have hhk_le :
      ‖distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p.1 p.2‖ ≤
        betaBound k * hermitePeakValue k := by
    rw [← div_le_iff₀ hM_pos, hhk_ratio]
    exact radialProfileRatio_le_betaBound hk1 hr_ge_neg1 hr_abs
  have hnoise_p : ‖distStft gaussianWindowSchwartz ξ p.1 p.2‖ ≤ B :=
    (norm_distStft_le_whiteNoiseGaborSup hp_box ξ).trans hnoise
  have hB_le_beta :
      B ≤ |lam| * hermitePeakValue k * betaBound k *
        (1 / (5 * modeStrengthFactor k₀ * betaBound k)) := by
    have hb_pos : 0 < betaBound k := betaBound_pos hk1
    calc B = (5 * modeStrengthFactor k₀ * B) * betaBound k *
            (1 / (5 * modeStrengthFactor k₀ * betaBound k)) := by
          field_simp [hC_pos.ne', hb_pos.ne']
      _ ≤ (|lam| * hermitePeakValue k) * betaBound k *
            (1 / (5 * modeStrengthFactor k₀ * betaBound k)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right h5CB_le hb_pos.le
  have hfyp_le :
      ‖distStft gaussianWindowSchwartz y p.1 p.2‖ ≤
        |lam| * hermitePeakValue k *
          (betaBound k * (1 + 1 / (5 * modeStrengthFactor k₀ * betaBound k))) := by
    have htri : ‖distStft gaussianWindowSchwartz y p.1 p.2‖ ≤
        |lam| * ‖distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p.1 p.2‖ +
          ‖distStft gaussianWindowSchwartz ξ p.1 p.2‖ := by
      dsimp only [y]
      rw [distStft_noisyModeSignal]
      calc ‖(lam : ℂ) * distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p.1 p.2 +
              distStft gaussianWindowSchwartz ξ p.1 p.2‖
          ≤ ‖(lam : ℂ) * distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p.1 p.2‖ +
              ‖distStft gaussianWindowSchwartz ξ p.1 p.2‖ := norm_add_le _ _
        _ = |lam| * ‖distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p.1 p.2‖ +
              ‖distStft gaussianWindowSchwartz ξ p.1 p.2‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmul :
        |lam| * ‖distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p.1 p.2‖ ≤
          |lam| * (betaBound k * hermitePeakValue k) :=
      mul_le_mul_of_nonneg_left hhk_le (abs_nonneg _)
    linarith
  have hsep := betaBound_separation_lt hk1 hkk0
  have hstrict :
      |lam| * hermitePeakValue k *
          (betaBound k * (1 + 1 / (5 * modeStrengthFactor k₀ * betaBound k))) <
        |lam| * hermitePeakValue k * (1 - 1 / (5 * modeStrengthFactor k₀)) :=
    mul_lt_mul_of_pos_left hsep (by positivity)
  linarith

/-- **Mode Index Estimation via Spectrogram Level Sets**:
for `1 ≤ k₀`, `τ > 0`, `L ≥ max {√(k₀/π), π}`, and signal strength
`|λ| ≥ t_mode(τ) := 5 C(k₀) √2 (14 K + τ) 𝔐(k₀)⁻¹ √(log L)`,
the worst-case recovery probability `inf_{1 ≤ k ≤ k₀} ℙ_k[kHat = k]` is at least
`1 - 4 exp(-(τ² / (2π)) log L)`. -/
theorem estimation_mode_index {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {L lam tau : ℝ}
    (hL : max (Real.sqrt ((k₀ : ℝ) / Real.pi)) Real.pi ≤ L)
    (htau : 0 < tau)
    (hlam :
      5 * modeStrengthFactor k₀ * Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) *
        (minimaxPeakValue k₀)⁻¹ * Real.sqrt (Real.log L) ≤ |lam|) :
    1 - 4 * Real.exp (-tau ^ 2 / (2 * Real.pi) * Real.log L) ≤
      (Finset.Icc 1 k₀).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk₀⟩⟩ fun k ↦
        whiteNoiseMeasure.real
          {ξ : 𝓢'(ℝ, ℂ) | kHat L (noisyModeSignal lam k ξ) = k} := by
  obtain ⟨k, hk, hk_eq⟩ := Finset.exists_mem_eq_inf'
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk₀⟩⟩ fun k ↦
      whiteNoiseMeasure.real
        {ξ : 𝓢'(ℝ, ℂ) | kHat L (noisyModeSignal lam k ξ) = k}
  rw [hk_eq]
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkk0⟩
  have hL_pi : Real.pi ≤ L := (le_max_right _ _).trans hL
  refine (boundedness_whiteNoise hL_pi htau).trans (measureReal_mono ?_)
  intro ξ hξ
  exact kHat_eq_of_whiteNoiseGaborSup_le hk1 hkk0 hL htau hlam hξ

/-! ### 5. Signal Strength Estimation Theorem (Theorem 5) -/

/-- **Signal Strength Estimation via Spectrogram Level Sets**:
for `1 ≤ k₀`, `0 < δ ≤ 1`, `L > max {√(k₀/π), π, exp((14 K / δ)²)}`, and signal strength
`|λ| ≥ t_strength := 5 C(k₀) √2 𝔐(k₀)⁻¹ log L`,
the worst-case accuracy probability `inf_{1 ≤ k ≤ k₀} ℙ_k[|lambdaHat / |λ| - 1| ≤ δ]` is at least
`1 - 4 exp(-(δ² log² L / (2π)) (1 - 14 K / (δ √(log L)))²)`. -/
theorem estimation_signal_strength {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {L lam delta : ℝ}
    (hdelta_pos : 0 < delta)
    (hdelta_le : delta ≤ 1)
    (hL : max (Real.sqrt ((k₀ : ℝ) / Real.pi)) Real.pi < L)
    (hL_exp : Real.exp ((14 * whiteNoiseBoundConst / delta) ^ 2) < L)
    (hlam :
      5 * modeStrengthFactor k₀ * Real.sqrt 2 * (minimaxPeakValue k₀)⁻¹ * Real.log L ≤ |lam|) :
    1 - 4 * Real.exp
      (-(delta ^ 2 * (Real.log L) ^ 2 / (2 * Real.pi)) *
        (1 - 14 * whiteNoiseBoundConst / (delta * Real.sqrt (Real.log L))) ^ 2) ≤
      (Finset.Icc 1 k₀).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk₀⟩⟩ fun k ↦
        whiteNoiseMeasure.real
          {ξ : 𝓢'(ℝ, ℂ) | |lambdaHat L (noisyModeSignal lam k ξ) / |lam| - 1| ≤ delta} := by
  obtain ⟨k, hk, hk_eq⟩ := Finset.exists_mem_eq_inf'
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk₀⟩⟩ fun k ↦
      whiteNoiseMeasure.real
        {ξ : 𝓢'(ℝ, ℂ) | |lambdaHat L (noisyModeSignal lam k ξ) / |lam| - 1| ≤ delta}
  rw [hk_eq]
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkk0⟩
  have hL_pi : Real.pi ≤ L := ((le_max_right _ _).trans hL.le)
  have hL_rad0 : Real.sqrt ((k₀ : ℝ) / Real.pi) ≤ L := ((le_max_left _ _).trans hL.le)
  have hL_nonneg : 0 ≤ L := Real.pi_pos.le.trans hL_pi
  have hL_gt1 : (1 : ℝ) < L := by linarith [Real.pi_gt_three]
  have hlog_pos : 0 < Real.log L := Real.log_pos hL_gt1
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log L) := Real.sqrt_pos.mpr hlog_pos
  have hK_pos : 0 < whiteNoiseBoundConst := whiteNoiseBoundConst_pos
  have hC_gt1 : 1 < modeStrengthFactor k₀ := one_lt_modeStrengthFactor k₀
  have hC_pos : 0 < modeStrengthFactor k₀ := zero_lt_one.trans hC_gt1
  have hM_pos : 0 < hermitePeakValue k := hermitePeakValue_pos k
  let tau : ℝ := delta * Real.sqrt (Real.log L) - 14 * whiteNoiseBoundConst
  have htau_pos : 0 < tau := by
    have hlog_gt : (14 * whiteNoiseBoundConst / delta) ^ 2 < Real.log L :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr hL_exp
    have hsqrt_gt : 14 * whiteNoiseBoundConst / delta < Real.sqrt (Real.log L) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 14 * whiteNoiseBoundConst / delta)]
      exact Real.sqrt_lt_sqrt (by positivity) hlog_gt
    have hmul := (div_lt_iff₀ hdelta_pos).mp hsqrt_gt
    dsimp only [tau]
    linarith
  have h14K_tau : 14 * whiteNoiseBoundConst + tau = delta * Real.sqrt (Real.log L) := by
    dsimp only [tau]
    ring
  have hlam_mode :
      5 * modeStrengthFactor k₀ * Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) *
        (minimaxPeakValue k₀)⁻¹ * Real.sqrt (Real.log L) ≤ |lam| := by
    rw [h14K_tau]
    have hprod_le : delta * Real.sqrt (Real.log L) * Real.sqrt (Real.log L) ≤ Real.log L := by
      calc delta * Real.sqrt (Real.log L) * Real.sqrt (Real.log L)
          = delta * (Real.sqrt (Real.log L) ^ 2) := by ring
        _ = delta * Real.log L := by rw [Real.sq_sqrt hlog_pos.le]
        _ ≤ 1 * Real.log L := mul_le_mul_of_nonneg_right hdelta_le hlog_pos.le
        _ = Real.log L := one_mul _
    calc 5 * modeStrengthFactor k₀ * Real.sqrt 2 * (delta * Real.sqrt (Real.log L)) *
          (minimaxPeakValue k₀)⁻¹ * Real.sqrt (Real.log L)
        = 5 * modeStrengthFactor k₀ * Real.sqrt 2 * (minimaxPeakValue k₀)⁻¹ *
            (delta * Real.sqrt (Real.log L) * Real.sqrt (Real.log L)) := by ring
      _ ≤ 5 * modeStrengthFactor k₀ * Real.sqrt 2 * (minimaxPeakValue k₀)⁻¹ * Real.log L :=
          mul_le_mul_of_nonneg_left hprod_le
            (mul_nonneg (by positivity) (inv_nonneg.mpr (minimaxPeakValue_pos k₀).le))
      _ ≤ |lam| := hlam
  have hlam_k_bound :
      5 * modeStrengthFactor k₀ * Real.sqrt 2 * Real.log L ≤ |lam| * hermitePeakValue k := by
    have hm_le := minimaxPeakValue_le_of_mem_Icc hk1 hkk0
    have hinv_le : (hermitePeakValue k)⁻¹ ≤ (minimaxPeakValue k₀)⁻¹ :=
      inv_anti₀ (minimaxPeakValue_pos k₀) hm_le
    have h1 :
        5 * modeStrengthFactor k₀ * Real.sqrt 2 * (hermitePeakValue k)⁻¹ * Real.log L ≤ |lam| := by
      calc 5 * modeStrengthFactor k₀ * Real.sqrt 2 * (hermitePeakValue k)⁻¹ * Real.log L
          = 5 * modeStrengthFactor k₀ * Real.sqrt 2 * Real.log L * (hermitePeakValue k)⁻¹ := by ring
        _ ≤ 5 * modeStrengthFactor k₀ * Real.sqrt 2 * Real.log L * (minimaxPeakValue k₀)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = 5 * modeStrengthFactor k₀ * Real.sqrt 2 *
              (minimaxPeakValue k₀)⁻¹ * Real.log L := by ring
        _ ≤ |lam| := hlam
    calc 5 * modeStrengthFactor k₀ * Real.sqrt 2 * Real.log L
        = (5 * modeStrengthFactor k₀ * Real.sqrt 2 * (hermitePeakValue k)⁻¹ * Real.log L) *
            hermitePeakValue k := by
          field_simp [hM_pos.ne']
      _ ≤ |lam| * hermitePeakValue k :=
          mul_le_mul_of_nonneg_right h1 hM_pos.le
  have hlam_pos : 0 < |lam| := by
    have : 0 < |lam| * hermitePeakValue k := lt_of_lt_of_le (by positivity) hlam_k_bound
    exact pos_of_mul_pos_left this hM_pos.le
  have hexp_eq :
      -tau ^ 2 / (2 * Real.pi) * Real.log L =
        -(delta ^ 2 * (Real.log L) ^ 2 / (2 * Real.pi)) *
          (1 - 14 * whiteNoiseBoundConst / (delta * Real.sqrt (Real.log L))) ^ 2 := by
    dsimp only [tau]
    have hsq : Real.sqrt (Real.log L) ^ 2 = Real.log L := Real.sq_sqrt hlog_pos.le
    calc -(delta * Real.sqrt (Real.log L) - 14 * whiteNoiseBoundConst) ^ 2 /
            (2 * Real.pi) * Real.log L
        = -(delta * Real.sqrt (Real.log L) - 14 * whiteNoiseBoundConst) ^ 2 / (2 * Real.pi) *
            Real.sqrt (Real.log L) ^ 2 := by rw [hsq]
      _ = -(delta ^ 2 * (Real.sqrt (Real.log L) ^ 2) ^ 2 / (2 * Real.pi)) *
            (1 - 14 * whiteNoiseBoundConst / (delta * Real.sqrt (Real.log L))) ^ 2 := by
          field_simp [Real.pi_ne_zero, hdelta_pos.ne', hsqrt_log_pos.ne']
      _ = -(delta ^ 2 * (Real.log L) ^ 2 / (2 * Real.pi)) *
            (1 - 14 * whiteNoiseBoundConst / (delta * Real.sqrt (Real.log L))) ^ 2 := by
          rw [hsq]
  have hb := boundedness_whiteNoise hL_pi htau_pos
  rw [hexp_eq] at hb
  refine hb.trans (measureReal_mono ?_)
  intro ξ hξ
  simp only [mem_ofPred_eq] at hξ ⊢
  let B : ℝ := Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) * Real.sqrt (Real.log L)
  have hB_eq : B = Real.sqrt 2 * delta * Real.log L := by
    dsimp only [B]
    rw [h14K_tau]
    calc Real.sqrt 2 * (delta * Real.sqrt (Real.log L)) * Real.sqrt (Real.log L)
        = Real.sqrt 2 * delta * (Real.sqrt (Real.log L) ^ 2) := by ring
      _ = Real.sqrt 2 * delta * Real.log L := by rw [Real.sq_sqrt hlog_pos.le]
  let y : 𝓢'(ℝ, ℂ) := noisyModeSignal lam k ξ
  have hkHat_eq : kHat L y = k :=
    kHat_eq_of_whiteNoiseGaborSup_le hk1 hkk0 hL.le htau_pos hlam_mode hξ
  -- Two-sided bound `|algMaxSpectrogram L y - |λ| hermitePeakValue k| ≤ B`
  have hdiff_box :
      |algMaxSpectrogram L y - |lam| * hermitePeakValue k| ≤ B := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · -- Lower bound: evaluate at `(√(k/π), 0)`
      let r₀ : ℝ := Real.sqrt ((k : ℝ) / Real.pi)
      have hr₀_le_L : r₀ ≤ L := by
        calc r₀ ≤ Real.sqrt ((k₀ : ℝ) / Real.pi) :=
              Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hkk0) Real.pi_pos.le)
          _ ≤ L := hL_rad0
      have hp₀_box : (r₀, (0 : ℝ)) ∈ boxPairs L := by
        rw [boxPairs_eq_Icc, mem_prod, mem_Icc, mem_Icc]
        refine ⟨⟨?_, hr₀_le_L⟩, ⟨by linarith, hL_nonneg⟩⟩
        linarith [Real.sqrt_nonneg ((k : ℝ) / Real.pi)]
      have hpeak₀ :
          ‖distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) r₀ 0‖ =
            hermitePeakValue k := by
        rw [norm_distStft_gaussianWindow_paperHermite]
        refine norm_stft_gaussianWindow_paperHermite_eq_max_of_radius k ?_
        dsimp only [r₀]
        rw [Real.sq_sqrt (by positivity), zero_pow (by decide), add_zero]
      have hnoise₀ : ‖distStft gaussianWindowSchwartz ξ r₀ 0‖ ≤ B :=
        (norm_distStft_le_whiteNoiseGaborSup hp₀_box ξ).trans hξ
      have htri :
          ‖((lam : ℂ) * distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) r₀ 0)‖ ≤
            ‖distStft gaussianWindowSchwartz y r₀ 0‖ +
              ‖distStft gaussianWindowSchwartz ξ r₀ 0‖ := by
        dsimp only [y]
        rw [distStft_noisyModeSignal]
        simpa [add_sub_cancel_right] using
          norm_sub_le
            ((lam : ℂ) * distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) r₀ 0 +
              distStft gaussianWindowSchwartz ξ r₀ 0)
            (distStft gaussianWindowSchwartz ξ r₀ 0)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hpeak₀] at htri
      have hle_sup := norm_distStft_le_boxSupNorm (y := y) hL_nonneg hp₀_box
      linarith
    · -- Upper bound: evaluate at global maximizer `p₀ ∈ boxPairs L`
      obtain ⟨p₀, hp₀, hmax⟩ := exists_max_on_boxPairs hL_nonneg y
      rw [isMaxOn_boxPairs_csSup_eq hp₀ hmax]
      have hnoise₀ : ‖distStft gaussianWindowSchwartz ξ p₀.1 p₀.2‖ ≤ B :=
        (norm_distStft_le_whiteNoiseGaborSup hp₀ ξ).trans hξ
      have hhk_le :
          ‖distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p₀.1 p₀.2‖ ≤
            hermitePeakValue k := by
        rw [norm_distStft_gaussianWindow_paperHermite]
        exact norm_stft_gaussianWindow_paperHermite_le k p₀.1 p₀.2
      have htri : ‖distStft gaussianWindowSchwartz y p₀.1 p₀.2‖ ≤
          |lam| * ‖distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p₀.1 p₀.2‖ +
            ‖distStft gaussianWindowSchwartz ξ p₀.1 p₀.2‖ := by
        dsimp only [y]
        rw [distStft_noisyModeSignal]
        calc ‖(lam : ℂ) * distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p₀.1 p₀.2 +
                distStft gaussianWindowSchwartz ξ p₀.1 p₀.2‖
            ≤ ‖(lam : ℂ) *
                  distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p₀.1 p₀.2‖ +
                ‖distStft gaussianWindowSchwartz ξ p₀.1 p₀.2‖ := norm_add_le _ _
          _ = |lam| * ‖distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p₀.1 p₀.2‖ +
                ‖distStft gaussianWindowSchwartz ξ p₀.1 p₀.2‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hmul :
          |lam| * ‖distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p₀.1 p₀.2‖ ≤
            |lam| * hermitePeakValue k :=
        mul_le_mul_of_nonneg_left hhk_le (abs_nonneg _)
      linarith
  have hlamHat_eq :
      lambdaHat L y / |lam| - 1 =
        (algMaxSpectrogram L y - |lam| * hermitePeakValue k) / (|lam| * hermitePeakValue k) := by
    rw [lambdaHat_def, hkHat_eq, thetaHat_eq_boxSupNorm hL_nonneg]
    field_simp [hlam_pos.ne', hM_pos.ne']
  rw [hlamHat_eq, abs_div, abs_of_pos (by positivity : 0 < |lam| * hermitePeakValue k),
    div_le_iff₀ (by positivity : 0 < |lam| * hermitePeakValue k)]
  calc |algMaxSpectrogram L y - |lam| * hermitePeakValue k|
      ≤ B := hdiff_box
    _ = Real.sqrt 2 * delta * Real.log L := hB_eq
    _ ≤ (5 * modeStrengthFactor k₀ * Real.sqrt 2 * Real.log L) * delta := by
        have h5C_ge : 1 ≤ 5 * modeStrengthFactor k₀ := by linarith
        calc Real.sqrt 2 * delta * Real.log L
            = 1 * (Real.sqrt 2 * Real.log L * delta) := by ring
          _ ≤ (5 * modeStrengthFactor k₀) * (Real.sqrt 2 * Real.log L * delta) :=
              mul_le_mul_of_nonneg_right h5C_ge (by positivity)
          _ = (5 * modeStrengthFactor k₀ * Real.sqrt 2 * Real.log L) * delta := by ring
    _ ≤ (|lam| * hermitePeakValue k) * delta :=
        mul_le_mul_of_nonneg_right hlam_k_bound hdelta_pos.le
    _ = delta * (|lam| * hermitePeakValue k) := by ring

/-! ### 6. Intrinsic Level-Set Learning Constructions -/

/-- Intrinsic spectrogram level set $\Lambda(0.2 m_L)$. -/
def algLevelSet (L : ℝ) (y : 𝓢'(ℝ, ℂ)) : Set (ℝ × ℝ) :=
  spectrogramLevelSet L ((1 / 5 : ℝ) * algMaxSpectrogram L y) y

/-- Unfolding lemma for `algLevelSet`. -/
theorem algLevelSet_def (L : ℝ) (y : 𝓢'(ℝ, ℂ)) :
    algLevelSet L y = spectrogramLevelSet L ((1 / 5 : ℝ) * algMaxSpectrogram L y) y :=
  rfl

/-- Estimated mode index $\lfloor \pi \eta^2 \rfloor$ from outer and inner annulus radii
$\eta = (r_{\mathrm{outer}} + r_{\mathrm{inner}}) / 2$. -/
def algModeEstimateOfRadii (rOuter rInner : ℝ) : ℕ :=
  Int.toNat ⌊Real.pi * ((rOuter + rInner) / 2) ^ 2⌋

/-- Unfolding lemma for `algModeEstimateOfRadii`. -/
theorem algModeEstimateOfRadii_def (rOuter rInner : ℝ) :
    algModeEstimateOfRadii rOuter rInner =
      Int.toNat ⌊Real.pi * ((rOuter + rInner) / 2) ^ 2⌋ :=
  rfl

/-- Discretized grid point $(u_i, v_j)$ with $u_i = (i - 1 - N) L / N$ and
$v_j = (j - 1 - N) L / N$ for $1 \le i, j \le 2N + 1$. -/
def remarkGridPoint (L : ℝ) (N i j : ℕ) : ℝ × ℝ :=
  (((i : ℝ) - 1 - (N : ℝ)) * L / (N : ℝ), ((j : ℝ) - 1 - (N : ℝ)) * L / (N : ℝ))

/-- Unfolding lemma for `remarkGridPoint`. -/
theorem remarkGridPoint_def (L : ℝ) (N i j : ℕ) :
    remarkGridPoint L N i j =
      (((i : ℝ) - 1 - (N : ℝ)) * L / (N : ℝ), ((j : ℝ) - 1 - (N : ℝ)) * L / (N : ℝ)) :=
  rfl

/-- Binary spectrogram level-set grid indicator $S_{ij} \in \{0, 1\}$. -/
def remarkLevelMatrix (L : ℝ) (y : 𝓢'(ℝ, ℂ)) (N i j : ℕ) : ℕ := by
  classical
  exact if remarkGridPoint L N i j ∈ algLevelSet L y then 1 else 0

/-- Unfolding lemma for `remarkLevelMatrix`. -/
theorem remarkLevelMatrix_def (L : ℝ) (y : 𝓢'(ℝ, ℂ)) (N i j : ℕ) :
    remarkLevelMatrix L y N i j =
      @ite _ (remarkGridPoint L N i j ∈ algLevelSet L y) (Classical.propDecidable _) 1 0 :=
  rfl

/-- Signed grid intersection vertical index $j_i^m := [[\kappa_m u_i N / L]] + 1 + N$
along line $v = \kappa_m u$. -/
def remarkLineIndex (L : ℝ) (N : ℕ) (kappa : ℝ) (i : ℕ) : ℤ :=
  nearestInt (kappa * (remarkGridPoint L N i 1).1 * (N : ℝ) / L) + 1 + (N : ℤ)

/-- Unfolding lemma for `remarkLineIndex`. -/
theorem remarkLineIndex_def (L : ℝ) (N : ℕ) (kappa : ℝ) (i : ℕ) :
    remarkLineIndex L N kappa i =
      nearestInt (kappa * (remarkGridPoint L N i 1).1 * (N : ℝ) / L) + 1 + (N : ℤ) :=
  rfl

/-- Exact diagonal grid index `remarkLineIndex L N 1 i = i` when `L ≠ 0` and `N ≠ 0`. -/
theorem remarkLineIndex_one {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : N ≠ 0) (i : ℕ) :
    remarkLineIndex L N 1 i = (i : ℤ) := by
  have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [remarkLineIndex_def, remarkGridPoint_def]
  have harg : 1 * (((i : ℝ) - 1 - (N : ℝ)) * L / (N : ℝ)) * (N : ℝ) / L =
      ((i : ℤ) - 1 - (N : ℤ) : ℤ) := by
    push_cast
    field_simp [hL, hN_real]
  rw [harg, nearestInt_def, round_intCast]
  ring

/-- Binary slice vector entry $b_i^m = S_{i, j_i^m}$ along line $v = \kappa_m u$,
guarded to $1 \le j_i^m \le 2N + 1$. -/
def remarkSliceEntry (L : ℝ) (y : 𝓢'(ℝ, ℂ)) (N : ℕ) (kappa : ℝ) (i : ℕ) : ℕ :=
  let j := remarkLineIndex L N kappa i
  if 1 ≤ j ∧ j ≤ 2 * (N : ℤ) + 1 then remarkLevelMatrix L y N i j.toNat else 0

/-- Unfolding lemma for `remarkSliceEntry`. -/
theorem remarkSliceEntry_def (L : ℝ) (y : 𝓢'(ℝ, ℂ)) (N : ℕ) (kappa : ℝ) (i : ℕ) :
    remarkSliceEntry L y N kappa i =
      let j := remarkLineIndex L N kappa i
      if 1 ≤ j ∧ j ≤ 2 * (N : ℤ) + 1 then remarkLevelMatrix L y N i j.toNat else 0 :=
  rfl

/-- Set $D^m$ of Euclidean grid distances between endpoints of maximal contiguous runs of `1`s
in the slice vector $b^m$ along $v = \kappa_m u$. -/
def remarkSliceChordLengths (L : ℝ) (y : 𝓢'(ℝ, ℂ)) (N : ℕ) (kappa : ℝ) : Set ℝ :=
  {d : ℝ | ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ 2 * N + 1 ∧
    (a = 1 ∨ remarkSliceEntry L y N kappa (a - 1) = 0) ∧
    (∀ r : ℕ, a ≤ r → r ≤ b → remarkSliceEntry L y N kappa r = 1) ∧
    (b = 2 * N + 1 ∨ remarkSliceEntry L y N kappa (b + 1) = 0) ∧
    let pa := remarkGridPoint L N a (remarkLineIndex L N kappa a).toNat
    let pb := remarkGridPoint L N b (remarkLineIndex L N kappa b).toNat
    d = Real.sqrt ((pb.1 - pa.1) ^ 2 + (pb.2 - pa.2) ^ 2)}

/-- Unfolding lemma for `remarkSliceChordLengths`. -/
theorem remarkSliceChordLengths_def (L : ℝ) (y : 𝓢'(ℝ, ℂ)) (N : ℕ) (kappa : ℝ) :
    remarkSliceChordLengths L y N kappa =
      {d : ℝ | ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ 2 * N + 1 ∧
        (a = 1 ∨ remarkSliceEntry L y N kappa (a - 1) = 0) ∧
        (∀ r : ℕ, a ≤ r → r ≤ b → remarkSliceEntry L y N kappa r = 1) ∧
        (b = 2 * N + 1 ∨ remarkSliceEntry L y N kappa (b + 1) = 0) ∧
        let pa := remarkGridPoint L N a (remarkLineIndex L N kappa a).toNat
        let pb := remarkGridPoint L N b (remarkLineIndex L N kappa b).toNat
        d = Real.sqrt ((pb.1 - pa.1) ^ 2 + (pb.2 - pa.2) ^ 2)} :=
  rfl

/-- Union $D = \bigcup_{m=1}^M D^m$ of chord lengths across slopes $\kappa_1, \dots, \kappa_M$. -/
def remarkAllChordLengths (L : ℝ) (y : 𝓢'(ℝ, ℂ)) (N M : ℕ) (kappa : ℕ → ℝ) : Set ℝ :=
  ⋃ m ∈ Finset.Icc 1 M, remarkSliceChordLengths L y N (kappa m)

/-- Unfolding lemma for `remarkAllChordLengths`. -/
theorem remarkAllChordLengths_def (L : ℝ) (y : 𝓢'(ℝ, ℂ)) (N M : ℕ) (kappa : ℕ → ℝ) :
    remarkAllChordLengths L y N M kappa =
      ⋃ m ∈ Finset.Icc 1 M, remarkSliceChordLengths L y N (kappa m) :=
  rfl

/-- Membership criterion for `remarkAllChordLengths`. -/
@[simp, grind =]
theorem mem_remarkAllChordLengths {L : ℝ} {y : 𝓢'(ℝ, ℂ)} {N M : ℕ} {kappa : ℕ → ℝ} {d : ℝ} :
    d ∈ remarkAllChordLengths L y N M kappa ↔
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧ d ∈ remarkSliceChordLengths L y N (kappa m) := by
  simp [remarkAllChordLengths_def, and_assoc]

/-- Histogram bin-count mode detection criterion `count > 3 M / 2`. -/
def remarkBinExceedsThreshold (M count : ℕ) : Prop :=
  3 * (M : ℝ) / 2 < (count : ℝ)

/-- Unfolding lemma for `remarkBinExceedsThreshold`. -/
theorem remarkBinExceedsThreshold_def (M count : ℕ) :
    remarkBinExceedsThreshold M count ↔ 3 * (M : ℝ) / 2 < (count : ℝ) :=
  Iff.rfl

end Papers.arxiv_2105_02471
