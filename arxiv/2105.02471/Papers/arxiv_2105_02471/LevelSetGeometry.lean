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

public import Papers.arxiv_2105_02471.WhiteNoiseBound

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Stochastic Geometry of Spectrogram Level Sets and Signal Detection (Theorems 2 and 3)

This module formalizes Section 3.3 (``), Section 4.1
(``), Section 4.2 (``,
``), and Sections 7.5–7.6 of Ghosh, Lin, and Sun (`arXiv:2105.02471v2`):

1. **Spectrogram Level Sets and Noisy Mode Model (`spectrogramLevelSet`,
   `noisyModeSignal`)**:
   defines $\Lambda(\gamma) = \{(u, v) \in \mathbb{R}^2 : u + i v \in \mathbb{B}_L,\,
   |V_g y(u, v)| \ge \gamma\}$ (eq. `\eqref{eq: level_threshold}`) and the additive single-mode
   observation $y = \lambda h_k + \xi$ (eq. `\eqref{eq: one_mode}`).
2. **Stochastic Geometry of Noisy Mode Level Sets (`stochGeom_noisyMode`, Theorem 2)**:
   proves that for $L \ge \max\{\sqrt{k/\pi}, \pi\}$ and
   $|\lambda| \ge 5\sqrt{2}(14 K + \tau)\sqrt{\log L} / \prod_{t=1}^k \sqrt{k/(et)}$,
   with probability at least $1 - 4\exp(-(\tau^2 / (2\pi))\log L)$, the level set
   $\Lambda(3\sqrt{2}(14 K + \tau)\sqrt{\log L})$ is nonempty and contained in the superlevel set
   $\{|V_g h_k(u, v)| / \prod_{t=1}^k \sqrt{k/(et)} > \alpha\}$.
3. **Hypothesis Testing and Signal Detection (`spectrogramDetectionTest`,
   `minimaxPeakValue`, `signalDetection_spectrogramTest`, Theorem 3)**:
   defines $\psi_\theta = \mathbbm{1}\{\Lambda(\theta) \neq \emptyset\}$ (eq. `\eqref{eq:test}`)
   and $\mathfrak{M}(l) = \min_{1 \le k \le l} \prod_{t=1}^k \sqrt{k/(et)}$
   (eq. `\eqref{eq:minimax}`), and proves
   $\mathbb{P}^0[\psi_{\theta(\delta)} = 1] \vee \max_{1 \le k \le k_0}
   \mathbb{P}_k[\psi_{\theta(\delta)} = 0] \le \delta$ for every $\delta > 0$.

## Formalization Notes

* **`levelset.tex:395` (`README.md#formalization-notes` §4)**: Theorem 2 writes *"Then it can be
  seen that
  $y \in {\cal S}(\mathbb{R})$"*; since $\xi \sim \mu_1$ is a tempered distribution whose Hermite
  coordinates are almost surely non-square-summable (`erratum_whiteNoise_ae_not_in_range_L2` in
  `SourceErrata.lean`), `noisyModeSignal` models $y = \lambda h_k + \xi$ in
  $\mathcal{S}'(\mathbb{R}, \mathbb{C})$.
* **`levelset.tex:436` (`README.md#formalization-notes` §5)**: $H_1$ writes $k \in [0, k_0]$,
  whereas Section 4.1
  (`levelset.tex:424`), the error criterion (`levelset.tex:438`), and `\eqref{eq:minimax}`
  (`levelset.tex:448`) specify $1 \le k \le k_0$ (`erratum_betaBound_zero_eq_one` in
  `SourceErrata.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Real ENNReal NNReal ComplexConjugate SchwartzMap

namespace Papers.arxiv_2105_02471

/-! ### 1. Spectrogram Level Sets and Noisy Fundamental Mode Observations -/

/-- The spectrogram level set
$\Lambda(\gamma) = \{(u, v) \in \mathbb{R}^2 : u + i v \in \mathbb{B}_L,\
\lVert V_g y(u, v)\rVert \ge \gamma\}$. -/
def spectrogramLevelSet (L γ : ℝ) (y : 𝓢'(ℝ, ℂ)) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ gaborBox L ∧
    γ ≤ ‖distStft gaussianWindowSchwartz y p.1 p.2‖}

/-- Unfolding lemma for `spectrogramLevelSet`. -/
theorem spectrogramLevelSet_def (L γ : ℝ) (y : 𝓢'(ℝ, ℂ)) :
    spectrogramLevelSet L γ y =
      {p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ gaborBox L ∧
        γ ≤ ‖distStft gaussianWindowSchwartz y p.1 p.2‖} :=
  rfl

/-- Membership characterization for `spectrogramLevelSet`. -/
@[simp, grind =]
theorem mem_spectrogramLevelSet {L γ : ℝ} {y : 𝓢'(ℝ, ℂ)} {p : ℝ × ℝ} :
    p ∈ spectrogramLevelSet L γ y ↔
      (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ gaborBox L ∧
        γ ≤ ‖distStft gaussianWindowSchwartz y p.1 p.2‖ :=
  Iff.rfl

/-- Single fundamental Hermite mode corrupted by additive white noise, `y = λ h_k + ξ`. -/
def noisyModeSignal (lam : ℝ) (k : ℕ) (ξ : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ) :=
  ((lam : ℂ) • (paperHermiteLp k : 𝓢'(ℝ, ℂ))) + ξ

/-- Unfolding lemma for `noisyModeSignal`. -/
theorem noisyModeSignal_def (lam : ℝ) (k : ℕ) (ξ : 𝓢'(ℝ, ℂ)) :
    noisyModeSignal lam k ξ = ((lam : ℂ) • (paperHermiteLp k : 𝓢'(ℝ, ℂ))) + ξ :=
  rfl

/-- Linearity of `distStft` applied to `noisyModeSignal`. -/
theorem distStft_noisyModeSignal (lam : ℝ) (k : ℕ) (ξ : 𝓢'(ℝ, ℂ)) (u v : ℝ) :
    distStft gaussianWindowSchwartz (noisyModeSignal lam k ξ) u v =
      (lam : ℂ) * distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) u v +
        distStft gaussianWindowSchwartz ξ u v := by
  rw [noisyModeSignal_def, distStft_add_right, distStft_smul_right]

/-- Compatibility of `‖distStft gaussianWindowSchwartz (paperHermiteLp k) u v‖` with
`‖stft gaussianWindowLp (paperHermiteLp k) u v‖`. -/
theorem norm_distStft_gaussianWindow_paperHermite (k : ℕ) (u v : ℝ) :
    ‖distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) u v‖ =
      ‖stft gaussianWindowLp (paperHermiteLp k) u v‖ := by
  have h1 := distStft_gaussianWindow_paperHermite k u v
  have h2 := norm_stft_gaussianWindow_paperHermiteLp k u v
  dsimp only at h1 h2
  rw [h1, h2, norm_mul, norm_div, norm_mul, Complex.norm_exp,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_mul, Complex.mul_im,
    add_zero, zero_add, Complex.div_ofNat_re, Complex.div_ofNat_im, zero_div, sub_zero, zero_sub,
    Complex.natCast_re, norm_pow, Complex.norm_real, Real.norm_eq_abs, neg_mul]
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Pointwise bound `‖V_g ξ(u, v)‖ ≤ whiteNoiseGaborSup L ξ` for `u + i v ∈ 𝔹_L`. -/
theorem norm_distStft_le_whiteNoiseGaborSup {L u v : ℝ}
    (hz : (u : ℂ) + (v : ℂ) * Complex.I ∈ gaborBox L) (ξ : 𝓢'(ℝ, ℂ)) :
    ‖distStft gaussianWindowSchwartz ξ u v‖ ≤ whiteNoiseGaborSup L ξ := by
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt Real.pi :=
    Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  have hfield := whiteNoiseGabor_eq_sqrt_pi_mul_distStft ξ u v
  have hnorm_field : ‖whiteNoiseGabor ξ ((u : ℂ) + (v : ℂ) * Complex.I)‖ =
      Real.sqrt Real.pi * ‖distStft gaussianWindowSchwartz ξ u v‖ := by
    rw [hfield, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc ‖distStft gaussianWindowSchwartz ξ u v‖
      = 1 * ‖distStft gaussianWindowSchwartz ξ u v‖ := (one_mul _).symm
    _ ≤ Real.sqrt Real.pi * ‖distStft gaussianWindowSchwartz ξ u v‖ :=
        mul_le_mul_of_nonneg_right hsqrt_ge (norm_nonneg _)
    _ = ‖whiteNoiseGabor ξ ((u : ℂ) + (v : ℂ) * Complex.I)‖ := hnorm_field.symm
    _ ≤ whiteNoiseGaborSup L ξ := norm_whiteNoiseGabor_le_sup hz ξ

/-! ### 2. Stochastic Geometry of Noisy Mode Level Sets (Theorem 2) -/

/-- Deterministic level-set containment and nonemptiness for `y = λ h_k + ξ` whenever the
white-noise supremum on `𝔹_L` satisfies `whiteNoiseGaborSup L ξ ≤ B` (`B > 0`) and
`5 B ≤ |λ| M_k`. -/
theorem stochGeom_noisyMode_of_sup_le {k : ℕ} {L lam B : ℝ}
    (hL : max (Real.sqrt ((k : ℝ) / Real.pi)) Real.pi ≤ L)
    (hB : 0 < B)
    (hlam : 5 * B ≤ |lam| * hermitePeakValue k)
    {ξ : 𝓢'(ℝ, ℂ)} (hsup : whiteNoiseGaborSup L ξ ≤ B) :
    (spectrogramLevelSet L (3 * B) (noisyModeSignal lam k ξ)).Nonempty ∧
      spectrogramLevelSet L (3 * B) (noisyModeSignal lam k ξ) ⊆
        {p : ℝ × ℝ |
          B / (|lam| * hermitePeakValue k) <
            ‖distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p.1 p.2‖ /
              hermitePeakValue k} := by
  have hL_pi : Real.pi ≤ L := (le_max_right _ _).trans hL
  have hL_rad : Real.sqrt ((k : ℝ) / Real.pi) ≤ L := (le_max_left _ _).trans hL
  have hM_pos : 0 < hermitePeakValue k := hermitePeakValue_pos k
  refine ⟨?_, ?_⟩
  · -- Nonemptiness at `(√(k/π), 0)`
    let r₀ : ℝ := Real.sqrt ((k : ℝ) / Real.pi)
    have hz0 : (r₀ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I ∈ gaborBox L := by
      rw [mem_gaborBox]
      simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_re, Complex.ofReal_im,
        abs_zero, max_le_iff]
      exact ⟨(abs_of_nonneg (Real.sqrt_nonneg _)).trans_le hL_rad, Real.pi_pos.le.trans hL_pi⟩
    refine ⟨(r₀, 0), hz0, ?_⟩
    have hr0 : Real.sqrt (r₀ ^ 2 + (0 : ℝ) ^ 2) = Real.sqrt ((k : ℝ) / Real.pi) := by
      dsimp only [r₀]
      rw [Real.sq_sqrt (by positivity), zero_pow (by decide), add_zero]
    have hpeak : ‖distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) r₀ 0‖ =
        hermitePeakValue k := by
      rw [norm_distStft_gaussianWindow_paperHermite]
      exact norm_stft_gaussianWindow_paperHermite_eq_max_of_radius k hr0
    have hnoise0 : ‖distStft gaussianWindowSchwartz ξ r₀ 0‖ ≤ B :=
      (norm_distStft_le_whiteNoiseGaborSup hz0 ξ).trans hsup
    have htri :
        ‖((lam : ℂ) * distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) r₀ 0)‖ ≤
          ‖distStft gaussianWindowSchwartz (noisyModeSignal lam k ξ) r₀ 0‖ +
            ‖distStft gaussianWindowSchwartz ξ r₀ 0‖ := by
      rw [distStft_noisyModeSignal]
      simpa [add_sub_cancel_right] using
        norm_sub_le
          ((lam : ℂ) * distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) r₀ 0 +
            distStft gaussianWindowSchwartz ξ r₀ 0)
          (distStft gaussianWindowSchwartz ξ r₀ 0)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hpeak] at htri
    dsimp only
    linarith
  · -- Inclusion in `{p | B / (|λ| M_k) < ‖V_g h_k(p)‖ / M_k}`
    intro p ⟨hp_box, hp_ge⟩
    simp only [mem_ofPred_eq]
    by_contra hle
    push Not at hle
    have hhk_le :
        ‖distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p.1 p.2‖ ≤
          B / (|lam| * hermitePeakValue k) * hermitePeakValue k :=
      (div_le_iff₀ hM_pos).mp hle
    have hnoise_p : ‖distStft gaussianWindowSchwartz ξ p.1 p.2‖ ≤ B :=
      (norm_distStft_le_whiteNoiseGaborSup hp_box ξ).trans hsup
    have htri : ‖distStft gaussianWindowSchwartz (noisyModeSignal lam k ξ) p.1 p.2‖ ≤
        |lam| * ‖distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p.1 p.2‖ +
          ‖distStft gaussianWindowSchwartz ξ p.1 p.2‖ := by
      rw [distStft_noisyModeSignal]
      calc ‖(lam : ℂ) * distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p.1 p.2 +
              distStft gaussianWindowSchwartz ξ p.1 p.2‖
          ≤ ‖(lam : ℂ) * distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p.1 p.2‖ +
              ‖distStft gaussianWindowSchwartz ξ p.1 p.2‖ := norm_add_le _ _
        _ = |lam| * ‖distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p.1 p.2‖ +
              ‖distStft gaussianWindowSchwartz ξ p.1 p.2‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hlam_pos : 0 < |lam| := by
      by_contra h0
      push Not at h0
      have heq0 : |lam| = 0 := le_antisymm h0 (abs_nonneg _)
      rw [heq0, zero_mul] at hlam
      linarith
    have hprod_eq : |lam| * (B / (|lam| * hermitePeakValue k) * hermitePeakValue k) = B := by
      field_simp [hlam_pos.ne', hM_pos.ne']
    have hmul :
        |lam| * ‖distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p.1 p.2‖ ≤ B :=
      (mul_le_mul_of_nonneg_left hhk_le (abs_nonneg _)).trans_eq hprod_eq
    linarith

/-- Stochastic geometry inclusion for noisy single-mode spectrogram level sets:
for `L ≥ max {√(k/π), π}`, `τ > 0`, and
`|λ| ≥ 5√2 (14 K + τ) √(log L) / ∏_{t=1}^k √(k/(et))`,
with `whiteNoiseMeasure`-probability at least `1 - 4 exp(-(τ² / (2π)) log L)`,
the level set `Λ(3√2 (14 K + τ) √(log L))` of `y = λ h_k + ξ` is nonempty and contained in
`{(u, v) : ‖V_g h_k(u, v)‖ / ∏_{t=1}^k √(k/(et)) > α}`, where `α ∈ (0, 1/5]`. -/
theorem stochGeom_noisyMode {k : ℕ} {L lam tau : ℝ}
    (hL : max (Real.sqrt ((k : ℝ) / Real.pi)) Real.pi ≤ L)
    (htau : 0 < tau)
    (hlam :
      5 * Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) * Real.sqrt (Real.log L) /
        hermitePeakValue k ≤ |lam|) :
    let alpha : ℝ :=
      Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) * Real.sqrt (Real.log L) /
        (|lam| * hermitePeakValue k)
    let gamma : ℝ :=
      3 * Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) * Real.sqrt (Real.log L)
    (0 < alpha ∧ alpha ≤ 1 / 5) ∧
      1 - 4 * Real.exp (-tau ^ 2 / (2 * Real.pi) * Real.log L) ≤
        whiteNoiseMeasure.real
          {ξ : 𝓢'(ℝ, ℂ) |
            (spectrogramLevelSet L gamma (noisyModeSignal lam k ξ)).Nonempty ∧
              spectrogramLevelSet L gamma (noisyModeSignal lam k ξ) ⊆
                {p : ℝ × ℝ |
                  alpha <
                    ‖distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) p.1 p.2‖ /
                      hermitePeakValue k}} := by
  intro alpha gamma
  have hL_pi : Real.pi ≤ L := (le_max_right _ _).trans hL
  have hL_gt1 : (1 : ℝ) < L := by linarith [Real.pi_gt_three]
  have hlog_pos : 0 < Real.log L := Real.log_pos hL_gt1
  have hK_pos : 0 < whiteNoiseBoundConst := whiteNoiseBoundConst_pos
  have hM_pos : 0 < hermitePeakValue k := hermitePeakValue_pos k
  let B : ℝ := Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) * Real.sqrt (Real.log L)
  have hB_pos : 0 < B := by positivity
  have hlam_pos : 0 < |lam| := lt_of_lt_of_le (by positivity) hlam
  have hlam_B : 5 * B ≤ |lam| * hermitePeakValue k := by
    have h2 := (div_le_iff₀ hM_pos).mp hlam
    dsimp only [B]
    linarith
  have halpha_pos : 0 < alpha := by
    dsimp only [alpha]
    positivity
  have halpha_le : alpha ≤ 1 / 5 := by
    dsimp only [alpha]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    dsimp only [B] at hlam_B
    linarith
  refine ⟨⟨halpha_pos, halpha_le⟩, ?_⟩
  have hnoise := boundedness_whiteNoise hL_pi htau
  refine hnoise.trans (measureReal_mono ?_)
  intro ξ hξ
  simp only [mem_ofPred_eq] at hξ ⊢
  have hdet := stochGeom_noisyMode_of_sup_le hL hB_pos hlam_B hξ
  have hgamma_eq : gamma = 3 * B := by dsimp only [gamma, B]; ring
  have halpha_eq : alpha = B / (|lam| * hermitePeakValue k) := rfl
  rw [hgamma_eq, halpha_eq]
  exact hdet

/-! ### 3. Hypothesis Testing and Signal Detection -/

/-- Level-set signal detection test `ψ_θ(y) = 𝟙{Λ(θ) ≠ ∅}`. -/
def spectrogramDetectionTest (L theta : ℝ) (y : 𝓢'(ℝ, ℂ)) : ℕ := by
  classical
  exact if (spectrogramLevelSet L theta y).Nonempty then 1 else 0

/-- Unfolding lemma for `spectrogramDetectionTest`. -/
theorem spectrogramDetectionTest_def (L theta : ℝ) (y : 𝓢'(ℝ, ℂ)) :
    spectrogramDetectionTest L theta y =
      @ite _ (spectrogramLevelSet L theta y).Nonempty (Classical.propDecidable _) 1 0 :=
  rfl

/-- Minimax peak spectrogram amplitude `𝔐(l) = min_{1 ≤ k ≤ max 1 l} ∏_{t=1}^k √(k/(et))`,
agreeing with `min_{1 ≤ k ≤ l} ∏_{t=1}^k √(k/(et))` for `1 ≤ l`. -/
def minimaxPeakValue (l : ℕ) : ℝ :=
  (Finset.Icc 1 (max 1 l)).inf'
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 l⟩⟩ hermitePeakValue

/-- Unfolding lemma for `minimaxPeakValue`. -/
theorem minimaxPeakValue_def (l : ℕ) :
    minimaxPeakValue l =
      (Finset.Icc 1 (max 1 l)).inf'
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 l⟩⟩ hermitePeakValue :=
  rfl

/-- `0 < minimaxPeakValue l` for every `l : ℕ`. -/
theorem minimaxPeakValue_pos (l : ℕ) : 0 < minimaxPeakValue l := by
  obtain ⟨k, _, hk_eq⟩ := Finset.exists_mem_eq_inf'
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 l⟩⟩ hermitePeakValue
  change 0 < (Finset.Icc 1 (max 1 l)).inf' _ hermitePeakValue
  rw [hk_eq]
  exact hermitePeakValue_pos k

/-- Upper bound `minimaxPeakValue l ≤ hermitePeakValue k` whenever `1 ≤ k ≤ l`. -/
theorem minimaxPeakValue_le_of_mem_Icc {l k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ l) :
    minimaxPeakValue l ≤ hermitePeakValue k :=
  Finset.inf'_le hermitePeakValue
    (Finset.mem_Icc.mpr ⟨hk1, hkl.trans (le_max_right 1 l)⟩)

/-- Signal detection guarantee for the level-set test `ψ_{θ(δ)}`: for every `1 ≤ k₀`, `δ > 0`,
`L ≥ max {√(k₀/π), π}`, and signal strength
`|λ| ≥ 5√2 𝔐(k₀)⁻¹ (14 K √(log L) + √(2π log(4/δ)))`,
the test `ψ_{θ(δ)}` with `θ(δ) = 3√2 (14 K √(log L) + √(2π log(4/δ)))` achieves
`max(ℙ⁰[ψ_{θ(δ)} = 1], max_{1 ≤ k ≤ k₀} ℙ_k[ψ_{θ(δ)} = 0]) ≤ δ`. -/
theorem signalDetection_spectrogramTest {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {L lam delta : ℝ}
    (hL : max (Real.sqrt ((k₀ : ℝ) / Real.pi)) Real.pi ≤ L)
    (hdelta : 0 < delta)
    (hlam :
      5 * Real.sqrt 2 * (minimaxPeakValue k₀)⁻¹ *
        (14 * whiteNoiseBoundConst * Real.sqrt (Real.log L) +
          Real.sqrt (2 * Real.pi * Real.log (4 / delta))) ≤ |lam|) :
    let theta : ℝ :=
      3 * Real.sqrt 2 *
        (14 * whiteNoiseBoundConst * Real.sqrt (Real.log L) +
          Real.sqrt (2 * Real.pi * Real.log (4 / delta)))
    max (whiteNoiseMeasure.real {ξ : 𝓢'(ℝ, ℂ) | spectrogramDetectionTest L theta ξ = 1})
      ((Finset.Icc 1 k₀).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk₀⟩⟩ fun k ↦
        whiteNoiseMeasure.real
          {ξ : 𝓢'(ℝ, ℂ) | spectrogramDetectionTest L theta (noisyModeSignal lam k ξ) = 0}) ≤
      delta := by
  intro theta
  by_cases hdelta4 : 4 ≤ delta
  · have hle1 : ∀ s : Set 𝓢'(ℝ, ℂ), whiteNoiseMeasure.real s ≤ 1 := fun s ↦ by
      rw [← probReal_univ (μ := whiteNoiseMeasure)]
      exact measureReal_mono (subset_univ s)
    refine max_le ((hle1 _).trans (by linarith)) ?_
    obtain ⟨k, _, hk_eq⟩ := Finset.exists_mem_eq_sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk₀⟩⟩ fun k ↦
        whiteNoiseMeasure.real
          {ξ : 𝓢'(ℝ, ℂ) | spectrogramDetectionTest L theta (noisyModeSignal lam k ξ) = 0}
    rw [hk_eq]
    exact (hle1 _).trans (by linarith)
  · push Not at hdelta4
    have hL_pi : Real.pi ≤ L := (le_max_right _ _).trans hL
    have hL_rad0 : Real.sqrt ((k₀ : ℝ) / Real.pi) ≤ L := (le_max_left _ _).trans hL
    have hL_gt1 : (1 : ℝ) < L := by linarith [Real.pi_gt_three]
    have hlogL_pos : 0 < Real.log L := Real.log_pos hL_gt1
    have h4d_gt1 : (1 : ℝ) < 4 / delta := (one_lt_div hdelta).mpr hdelta4
    have hlog4d_pos : 0 < Real.log (4 / delta) := Real.log_pos h4d_gt1
    let tau : ℝ := Real.sqrt (2 * Real.pi * Real.log (4 / delta) / Real.log L)
    have htau_pos : 0 < tau := Real.sqrt_pos.mpr (by positivity)
    have htau_mul : tau * Real.sqrt (Real.log L) =
        Real.sqrt (2 * Real.pi * Real.log (4 / delta)) := by
      dsimp only [tau]
      rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hlogL_pos.ne']
    let B : ℝ := Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) * Real.sqrt (Real.log L)
    have htheta_eq : theta = 3 * B := by
      dsimp only [theta, B]
      calc 3 * Real.sqrt 2 *
            (14 * whiteNoiseBoundConst * Real.sqrt (Real.log L) +
              Real.sqrt (2 * Real.pi * Real.log (4 / delta)))
          = 3 * Real.sqrt 2 *
              (14 * whiteNoiseBoundConst * Real.sqrt (Real.log L) +
                tau * Real.sqrt (Real.log L)) := by rw [htau_mul]
        _ = 3 * (Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) * Real.sqrt (Real.log L)) := by
            ring
    have hexp_delta : 4 * Real.exp (-tau ^ 2 / (2 * Real.pi) * Real.log L) = delta := by
      have htau_sq : tau ^ 2 = 2 * Real.pi * Real.log (4 / delta) / Real.log L :=
        Real.sq_sqrt (by positivity)
      have harg : -tau ^ 2 / (2 * Real.pi) * Real.log L = -Real.log (4 / delta) := by
        rw [htau_sq]
        field_simp [Real.pi_ne_zero, hlogL_pos.ne']
      rw [harg, Real.exp_neg, Real.exp_log (by positivity), inv_div]
      field_simp
    have htail :
        whiteNoiseMeasure.real {ξ : 𝓢'(ℝ, ℂ) | B < whiteNoiseGaborSup L ξ} ≤ delta :=
      (measureReal_whiteNoiseGaborSup_gt_le hL_pi htau_pos).trans_eq hexp_delta
    refine max_le ?_ ?_
    · -- Type I error under H₀
      have hsub :
          {ξ : 𝓢'(ℝ, ℂ) | spectrogramDetectionTest L theta ξ = 1} ⊆
            {ξ : 𝓢'(ℝ, ℂ) | B < whiteNoiseGaborSup L ξ} := by
        intro ξ hξ
        simp only [mem_ofPred_eq] at hξ ⊢
        have hne : (spectrogramLevelSet L theta ξ).Nonempty := by
          by_contra hne
          simp [spectrogramDetectionTest, hne] at hξ
        rcases hne with ⟨p, hp_box, hp_ge⟩
        have hle1 := norm_distStft_le_whiteNoiseGaborSup hp_box ξ
        have hK_pos : 0 < whiteNoiseBoundConst := whiteNoiseBoundConst_pos
        have hB_pos : 0 < B := by dsimp only [B]; positivity
        rw [htheta_eq] at hp_ge
        linarith
      exact (measureReal_mono hsub).trans htail
    · -- Worst-case Type II error under H₁ for 1 ≤ k ≤ k₀
      obtain ⟨k, hk, hk_eq⟩ := Finset.exists_mem_eq_sup'
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk₀⟩⟩ fun k ↦
          whiteNoiseMeasure.real
            {ξ : 𝓢'(ℝ, ℂ) | spectrogramDetectionTest L theta (noisyModeSignal lam k ξ) = 0}
      rw [hk_eq]
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkk0⟩
      have hLk : max (Real.sqrt ((k : ℝ) / Real.pi)) Real.pi ≤ L := by
        refine max_le ?_ hL_pi
        calc Real.sqrt ((k : ℝ) / Real.pi)
            ≤ Real.sqrt ((k₀ : ℝ) / Real.pi) :=
              Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hkk0) Real.pi_pos.le)
          _ ≤ L := hL_rad0
      have hlam_B : 5 * B ≤ |lam| * hermitePeakValue k := by
        have hm_le := minimaxPeakValue_le_of_mem_Icc hk1 hkk0
        have hm_pos : 0 < minimaxPeakValue k₀ := minimaxPeakValue_pos k₀
        have hinv_le : (hermitePeakValue k)⁻¹ ≤ (minimaxPeakValue k₀)⁻¹ :=
          inv_anti₀ hm_pos hm_le
        have hK_pos : 0 < whiteNoiseBoundConst := whiteNoiseBoundConst_pos
        have hMk_nn : 0 ≤ hermitePeakValue k := (hermitePeakValue_pos k).le
        have hnum_eq :
            5 * B =
              5 * Real.sqrt 2 *
                (14 * whiteNoiseBoundConst * Real.sqrt (Real.log L) +
                  Real.sqrt (2 * Real.pi * Real.log (4 / delta))) := by
          dsimp only [B]
          calc 5 * (Real.sqrt 2 * (14 * whiteNoiseBoundConst + tau) * Real.sqrt (Real.log L))
              = 5 * Real.sqrt 2 *
                  (14 * whiteNoiseBoundConst * Real.sqrt (Real.log L) +
                    tau * Real.sqrt (Real.log L)) := by ring
            _ = 5 * Real.sqrt 2 *
                  (14 * whiteNoiseBoundConst * Real.sqrt (Real.log L) +
                    Real.sqrt (2 * Real.pi * Real.log (4 / delta))) := by rw [htau_mul]
        rw [hnum_eq]
        calc 5 * Real.sqrt 2 *
              (14 * whiteNoiseBoundConst * Real.sqrt (Real.log L) +
                Real.sqrt (2 * Real.pi * Real.log (4 / delta)))
            = (5 * Real.sqrt 2 *
                (14 * whiteNoiseBoundConst * Real.sqrt (Real.log L) +
                  Real.sqrt (2 * Real.pi * Real.log (4 / delta)))) *
                ((hermitePeakValue k) * (hermitePeakValue k)⁻¹) := by
              field_simp [(hermitePeakValue_pos k).ne']
          _ ≤ (5 * Real.sqrt 2 *
                (14 * whiteNoiseBoundConst * Real.sqrt (Real.log L) +
                  Real.sqrt (2 * Real.pi * Real.log (4 / delta)))) *
                ((hermitePeakValue k) * (minimaxPeakValue k₀)⁻¹) := by
              gcongr
          _ = (5 * Real.sqrt 2 * (minimaxPeakValue k₀)⁻¹ *
                (14 * whiteNoiseBoundConst * Real.sqrt (Real.log L) +
                  Real.sqrt (2 * Real.pi * Real.log (4 / delta)))) *
                hermitePeakValue k := by ring
          _ ≤ |lam| * hermitePeakValue k := by
              gcongr
      have hsub :
          {ξ : 𝓢'(ℝ, ℂ) |
              spectrogramDetectionTest L theta (noisyModeSignal lam k ξ) = 0} ⊆
            {ξ : 𝓢'(ℝ, ℂ) | B < whiteNoiseGaborSup L ξ} := by
        intro ξ hξ
        simp only [mem_ofPred_eq] at hξ ⊢
        by_contra hle
        push Not at hle
        have hne : (spectrogramLevelSet L theta (noisyModeSignal lam k ξ)).Nonempty := by
          rw [htheta_eq]
          have hK_pos : 0 < whiteNoiseBoundConst := whiteNoiseBoundConst_pos
          exact (stochGeom_noisyMode_of_sup_le hLk (by dsimp only [B]; positivity) hlam_B hle).1
        simp [spectrogramDetectionTest, hne] at hξ
      exact (measureReal_mono hsub).trans htail

end Papers.arxiv_2105_02471
