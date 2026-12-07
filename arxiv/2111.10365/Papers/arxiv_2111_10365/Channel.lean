module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Qua Nguyen, Taejoon Kim, "Joint Delay
   and Phase Precoding Under True-Time Delay Constraints for THz Massive MIMO", arXiv:2111.10365
   (v1), https://arxiv.org/abs/2111.10365. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Wideband THz Massive MIMO-OFDM Channel Model and Beam Squint

This module formalizes the wideband terahertz (THz) massive MIMO-OFDM channel model, uniform
linear array (ULA) steering vectors, constant-modulus matrix sets, array gain, and beam-squint
asymptotics from Sections II-A and II-B (together with the constant-modulus matrix notation
from the preliminaries) of Dang Qua Nguyen and Taejoon Kim, *Joint Delay and Phase Precoding
Under True-Time Delay Constraints for THz Massive MIMO* (`arXiv:2111.10365v4`), in Lean with
standard axioms.

## Main declarations

* `subcarrierFreq`, `subcarrierRatio`: $k$-th OFDM subcarrier frequency $f_k$ (0-indexed on
  `Fin K`) and normalized frequency ratio $\zeta_k = f_k / f_c$.
* `sum_subcarrierFreq`, `sum_subcarrierRatio`, `sum_subcarrierRatio_sq`: exact finite-sum
  identities for subcarrier frequencies, ratios, and squared ratios over `Fin K`.
* `ulaSteering`, `ulaSteering_norm`, `ulaSteering_norm_sq`: normalized $N$-element ULA steering
  vector $\mathbf{f}(N, \psi)$ and its unit $\ell^2$-norm property.
* `constModulusMatrices`, `mem_constModulusMatrices_iff`,
  `ulaSteering_col_mem_constModulusMatrices`: constant-modulus matrix set $\mathcal{F}_{m,n}$
  with entrywise modulus $1 / \sqrt{m}$.
* `spatialDirection`, `spatialDirection_halfWavelength`,
  `spatialDirection_halfWavelength_subcarrier`: spatial direction $\psi = 2d (f/\nu) \sin(\theta)$
  and its half-wavelength spacing simplification.
* `mimoOfdmChannel`: frequency-domain $N_t \times N_r$ MIMO-OFDM channel matrix $\mathbf{H}_k$.
* `arrayGain`, `arrayGain_ulaSteering_eq`, `exp_geom_sum_norm_eq`,
  `arrayGain_ulaSteering_eq_abs_sin_div`, `arrayGain_ulaSteering_of_sin_eq_zero`,
  `arrayGain_ulaSteering_self`: ULA array gain and exact Dirichlet-kernel norm formula.
* `tendsto_arrayGain_ulaSteering_zero`, `tendsto_arrayGain_subcarrier_zero`: repaired asymptotic
  vanishing of the array gain as $N_t \to \infty$ under non-broadside and non-aliasing hypotheses.
* `lemma1_broadside_counterexample`, `lemma1_aliasing_counterexample`: explicit counterexamples
  showing that the unqualified asymptotic vanishing fails at broadside ($\Psi = 0$) and under
  spatial aliasing ($\Delta \in \pi \mathbb{Z} \setminus \{0\}$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.10365v4`):
* Notation and Section II-A (`\label{secI}` context): `subcarrierFreq`,
  `subcarrierRatio`, `sum_subcarrierFreq`, `sum_subcarrierRatio`, `sum_subcarrierRatio_sq`,
  `ulaSteering`, `constModulusMatrices`, `spatialDirection`, `mimoOfdmChannel`.
* Section II-B: `arrayGain`, `arrayGain_ulaSteering_eq`,
  `exp_geom_sum_norm_eq`, `arrayGain_ulaSteering_eq_abs_sin_div`,
  `arrayGain_ulaSteering_of_sin_eq_zero`, `arrayGain_ulaSteering_self`.
* Section II-B: repaired statements `tendsto_arrayGain_ulaSteering_zero` and
  `tendsto_arrayGain_subcarrier_zero`, and counterexamples `lemma1_broadside_counterexample` and
  `lemma1_aliasing_counterexample`.

## Formalization Notes

* Lemma `\label{lm1}` in `arXiv:2111.10365v4` states that if $f_k \neq f_c$, then
  $\lim_{N_t \to \infty} g(\mathbf{f}_l, \psi_{k,l}) = 0$, and its proof asserts
  $\Delta_{k,l} = \frac{\pi}{2}(\psi_{k,l} - \psi_{c,l}) \neq 0$ from $f_k \neq f_c$ alone while
  invoking the distributional Dirac-delta limit. Under the paper's standing hypotheses
  ($\Psi_l \in [-\pi/2, \pi/2]$ and $f_k \neq f_c$):
  1. At broadside ($\Psi_l = 0$, so $\sin \Psi_l = 0$), $\psi_{k,l} = \psi_{c,l} = 0$ and
     $\Delta_{k,l} = 0$ for every subcarrier $k$, giving $g(\mathbf{f}_l, \psi_{k,l}) = 1$ for
     all $N_t \ge 1$ (`lemma1_broadside_counterexample`).
  2. When the bandwidth is large enough that $\Delta_{k,l} \in \pi \mathbb{Z} \setminus \{0\}$
     (spatial aliasing, e.g., $f_c = 1$, $B = 6$, $K = 3$, $k = 2$, $\Psi_l = \pi / 2$ giving
     $f_k = 3 \neq 1$ and $\Delta_{k,l} = \pi$), $\sin \Delta_{k,l} = 0$ and every array gain
     equals $1$ for all $N_t \ge 1$ (`lemma1_aliasing_counterexample`).
  Requiring $\sin \Psi_l \neq 0$ and $0 < f_k < 2 f_c$ (so $0 < |\Delta_{k,l}| < \pi / 2$,
  hence $\sin \Delta_{k,l} \neq 0$) makes the convergence to $0$ hold
  (`tendsto_arrayGain_subcarrier_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2111_10365

/-! ### OFDM Subcarrier Frequencies and Ratios -/

section Subcarriers

/-- Frequency of the `k`-th OFDM subcarrier (0-indexed on `Fin K`) with carrier frequency `fc`
and total bandwidth `B`: $f_k = f_c + \frac{B}{K}\left(k - \frac{K - 1}{2}\right)$. -/
noncomputable def subcarrierFreq (fc B : ℝ) (K : ℕ) (k : Fin K) : ℝ :=
  fc + (B / K) * ((k : ℝ) - ((K : ℝ) - 1) / 2)

/-- Definitional unfolding lemma for `subcarrierFreq`. -/
theorem subcarrierFreq_def (fc B : ℝ) (K : ℕ) (k : Fin K) :
    subcarrierFreq fc B K k = fc + (B / K) * ((k : ℝ) - ((K : ℝ) - 1) / 2) := by
  rfl

/-- Normalized frequency ratio $\zeta_k = f_k / f_c$ of the `k`-th OFDM subcarrier. -/
noncomputable def subcarrierRatio (fc B : ℝ) (K : ℕ) (k : Fin K) : ℝ :=
  subcarrierFreq fc B K k / fc

/-- Definitional unfolding lemma for `subcarrierRatio`. -/
theorem subcarrierRatio_def (fc B : ℝ) (K : ℕ) (k : Fin K) :
    subcarrierRatio fc B K k = subcarrierFreq fc B K k / fc := by
  rfl

private lemma sum_centered_index (K : ℕ) :
    ∑ k : Fin K, ((k : ℝ) - ((K : ℝ) - 1) / 2) = 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    have hsplit :
        ∑ k : Fin K, (((k.castSucc : Fin (K + 1)) : ℝ) - (((K + 1 : ℕ) : ℝ) - 1) / 2) =
          ∑ k : Fin K, (((k : ℝ) - ((K : ℝ) - 1) / 2) - (1 / 2 : ℝ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hsplit, Finset.sum_sub_distrib, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one, nsmul_eq_mul]
    ring

private lemma sum_centered_index_sq (K : ℕ) :
    ∑ k : Fin K, ((k : ℝ) - ((K : ℝ) - 1) / 2) ^ 2 = (K : ℝ) * ((K : ℝ) ^ 2 - 1) / 12 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    have hsplit :
        ∑ k : Fin K, (((k.castSucc : Fin (K + 1)) : ℝ) - (((K + 1 : ℕ) : ℝ) - 1) / 2) ^ 2 =
          ∑ k : Fin K, (((k : ℝ) - ((K : ℝ) - 1) / 2) ^ 2 -
            ((k : ℝ) - ((K : ℝ) - 1) / 2) + (1 / 4 : ℝ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ih, sum_centered_index,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one, nsmul_eq_mul]
    ring

/-- The sum of all `K` subcarrier frequencies equals `K * fc` whenever `K > 0`. -/
@[simp]
theorem sum_subcarrierFreq (fc B : ℝ) {K : ℕ} (hK : 0 < K) :
    ∑ k : Fin K, subcarrierFreq fc B K k = (K : ℝ) * fc := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hmean : (∑ k : Fin K, subcarrierFreq fc B K k) / (K : ℝ) = fc := by
    simp only [subcarrierFreq_def, Finset.sum_add_distrib, ← Finset.mul_sum, sum_centered_index,
      mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [div_eq_iff hK0] at hmean
  linarith [hmean]

/-- The sum of all `K` normalized subcarrier ratios equals `K` whenever `K > 0` and `fc ≠ 0`. -/
@[simp]
theorem sum_subcarrierRatio {fc : ℝ} (B : ℝ) {K : ℕ} (hK : 0 < K) (hfc : fc ≠ 0) :
    ∑ k : Fin K, subcarrierRatio fc B K k = (K : ℝ) := by
  simp only [subcarrierRatio_def, ← Finset.sum_div, sum_subcarrierFreq fc B hK]
  field_simp

/-- Closed-form sum of squared normalized subcarrier ratios over all `K` subcarriers. -/
theorem sum_subcarrierRatio_sq {fc : ℝ} (B : ℝ) {K : ℕ} (hK : 0 < K) (hfc : fc ≠ 0) :
    ∑ k : Fin K, (subcarrierRatio fc B K k) ^ 2 =
      (K : ℝ) * (1 + B ^ 2 * ((K : ℝ) ^ 2 - 1) / (12 * (K : ℝ) ^ 2 * fc ^ 2)) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hterm : ∀ k : Fin K, (subcarrierRatio fc B K k) ^ 2 =
      1 + (2 * B / ((K : ℝ) * fc)) * ((k : ℝ) - ((K : ℝ) - 1) / 2) +
        (B ^ 2 / ((K : ℝ) ^ 2 * fc ^ 2)) * ((k : ℝ) - ((K : ℝ) - 1) / 2) ^ 2 := by
    intro k
    rw [subcarrierRatio_def, subcarrierFreq_def]
    field_simp
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_centered_index,
    sum_centered_index_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end Subcarriers

/-! ### ULA Steering Vectors and Constant-Modulus Matrix Sets -/

section Steering

/-- Normalized `N`-element uniform linear array (ULA) steering vector at spatial direction `ψ`:
$f(N, \psi)_n = \frac{1}{\sqrt{N}} e^{-j \pi n \psi}$. -/
noncomputable def ulaSteering (N : ℕ) (ψ : ℝ) : Fin N → ℂ :=
  fun n : Fin N ↦ (1 / Real.sqrt N : ℂ) * Complex.exp (-Complex.I * Real.pi * (n : ℕ) * ψ)

/-- Function-level definitional unfolding lemma for `ulaSteering`. -/
theorem ulaSteering_def (N : ℕ) (ψ : ℝ) :
    ulaSteering N ψ =
      fun n : Fin N ↦ (1 / Real.sqrt N : ℂ) * Complex.exp (-Complex.I * Real.pi * (n : ℕ) * ψ) :=
  rfl

/-- Pointwise evaluation formula for `ulaSteering`. -/
theorem ulaSteering_apply (N : ℕ) (ψ : ℝ) (n : Fin N) :
    ulaSteering N ψ n =
      (1 / Real.sqrt N : ℂ) * Complex.exp (-Complex.I * Real.pi * (n : ℕ) * ψ) := by
  rfl

private lemma norm_exp_real_mul_I (x : ℝ) :
    ‖Complex.exp (Complex.I * x)‖ = 1 := by
  have hmul : Complex.I * (x : ℂ) = ((x : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [hmul, Complex.norm_exp_ofReal_mul_I]

/-- Every entry of `ulaSteering N ψ` has modulus `1 / Real.sqrt N`. -/
theorem ulaSteering_norm (N : ℕ) (ψ : ℝ) (n : Fin N) :
    ‖ulaSteering N ψ n‖ = 1 / Real.sqrt N := by
  rw [ulaSteering_apply, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg
    (Real.sqrt_nonneg N)]
  have hexp : -Complex.I * (Real.pi : ℂ) * ((n : ℕ) : ℂ) * (ψ : ℂ) =
      Complex.I * ((-(Real.pi * (n : ℕ) * ψ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp, norm_exp_real_mul_I, mul_one, one_div]

/-- Squared Euclidean norm of the ULA steering vector equals `1` when `N > 0`. -/
@[simp]
theorem ulaSteering_norm_sq {N : ℕ} (hN : 0 < N) (ψ : ℝ) :
    ∑ n : Fin N, ‖ulaSteering N ψ n‖ ^ 2 = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [ulaSteering_norm, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Set $\mathcal{F}_{m,n}$ of complex `m × n` matrices whose entries all have constant modulus
$1 / \sqrt{m}$. -/
noncomputable def constModulusMatrices (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℂ) :=
  {X | ∀ i j, ‖X i j‖ = 1 / Real.sqrt m}

/-- Definitional unfolding lemma for `constModulusMatrices`. -/
theorem constModulusMatrices_def (m n : ℕ) :
    constModulusMatrices m n = {X : Matrix (Fin m) (Fin n) ℂ | ∀ i j, ‖X i j‖ = 1 / Real.sqrt m} :=
  rfl

/-- Membership characterization for `constModulusMatrices`. -/
@[simp, grind =]
theorem mem_constModulusMatrices_iff {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℂ} :
    X ∈ constModulusMatrices m n ↔ ∀ i j, ‖X i j‖ = 1 / Real.sqrt m :=
  Iff.rfl

/-- Viewing `ulaSteering N ψ` as an `N × 1` column matrix places it in
`constModulusMatrices N 1`. -/
theorem ulaSteering_col_mem_constModulusMatrices (N : ℕ) (ψ : ℝ) :
    Matrix.of (fun n (_ : Fin 1) ↦ ulaSteering N ψ n) ∈ constModulusMatrices N 1 := by
  intro i _
  exact ulaSteering_norm N ψ i

end Steering

/-! ### Spatial Directions and Wideband MIMO-OFDM Channel -/

section ChannelModel

/-- Spatial direction $\psi = 2 d \frac{f}{\nu} \sin(\theta)$ for antenna spacing `d`, frequency
`f`, propagation speed `speed`, and angle `angle`. -/
noncomputable def spatialDirection (d f speed angle : ℝ) : ℝ :=
  2 * d * (f / speed) * Real.sin angle

/-- Definitional unfolding lemma for `spatialDirection`. -/
theorem spatialDirection_def (d f speed angle : ℝ) :
    spatialDirection d f speed angle = 2 * d * (f / speed) * Real.sin angle := by
  rfl

/-- Under half-wavelength spacing $d = \nu / (2 f_c)$ at carrier frequency `fc`, the spatial
direction simplifies to $(f / f_c) \sin(\theta)$. -/
theorem spatialDirection_halfWavelength {d fc speed : ℝ} (f angle : ℝ)
    (hfc : fc ≠ 0) (hs : speed ≠ 0) (hd : d = speed / (2 * fc)) :
    spatialDirection d f speed angle = (f / fc) * Real.sin angle := by
  rw [spatialDirection_def, hd]
  field_simp

/-- At the `k`-th subcarrier under half-wavelength spacing $d = \nu / (2 f_c)$, the spatial
direction factors as $\zeta_k \sin(\theta)$. -/
theorem spatialDirection_halfWavelength_subcarrier {d fc speed : ℝ} (B angle : ℝ) {K : ℕ}
    (k : Fin K) (hfc : fc ≠ 0) (hs : speed ≠ 0) (hd : d = speed / (2 * fc)) :
    spatialDirection d (subcarrierFreq fc B K k) speed angle =
      subcarrierRatio fc B K k * Real.sin angle := by
  rw [spatialDirection_halfWavelength (subcarrierFreq fc B K k) angle hfc hs hd,
    subcarrierRatio_def]

/-- Frequency-domain $N_t \times N_r$ wideband MIMO-OFDM channel matrix at frequency `f` across `L`
propagation paths with path gains `α`, delays `τ`, transmit spatial directions `ψ`, and receive
spatial directions `φ`. -/
noncomputable def mimoOfdmChannel (Nt Nr L : ℕ) (α : Fin L → ℂ) (τ ψ φ : Fin L → ℝ) (f : ℝ) :
    Matrix (Fin Nt) (Fin Nr) ℂ :=
  ((Real.sqrt ((Nt * Nr : ℕ) / (L : ℝ)) : ℝ) : ℂ) •
    ∑ l : Fin L, (α l * Complex.exp (-Complex.I * 2 * Real.pi * τ l * f)) •
      Matrix.vecMulVec (ulaSteering Nt (ψ l)) (star (ulaSteering Nr (φ l)))

/-- Definitional unfolding lemma for `mimoOfdmChannel`. -/
theorem mimoOfdmChannel_def (Nt Nr L : ℕ) (α : Fin L → ℂ) (τ ψ φ : Fin L → ℝ) (f : ℝ) :
    mimoOfdmChannel Nt Nr L α τ ψ φ f =
      ((Real.sqrt ((Nt * Nr : ℕ) / (L : ℝ)) : ℝ) : ℂ) •
        ∑ l : Fin L, (α l * Complex.exp (-Complex.I * 2 * Real.pi * τ l * f)) •
          Matrix.vecMulVec (ulaSteering Nt (ψ l)) (star (ulaSteering Nr (φ l))) := by
  rfl

/-- Entrywise expansion of `mimoOfdmChannel`. -/
@[simp]
theorem mimoOfdmChannel_apply (Nt Nr L : ℕ) (α : Fin L → ℂ) (τ ψ φ : Fin L → ℝ) (f : ℝ)
    (i : Fin Nt) (j : Fin Nr) :
    mimoOfdmChannel Nt Nr L α τ ψ φ f i j =
      ((Real.sqrt ((Nt * Nr : ℕ) / (L : ℝ)) : ℝ) : ℂ) *
        ∑ l : Fin L, (α l * Complex.exp (-Complex.I * 2 * Real.pi * τ l * f)) *
          (ulaSteering Nt (ψ l) i * star (ulaSteering Nr (φ l) j)) := by
  simp only [mimoOfdmChannel_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul]

end ChannelModel

/-! ### Array Gain and Beam Squint Asymptotics -/

section ArrayGain

/-- Array gain $|\mathbf{f}^H(N, \psi) \mathbf{v}|$ achieved by a beamforming vector `v` at
spatial direction `ψ`. -/
noncomputable def arrayGain {N : ℕ} (v : Fin N → ℂ) (ψ : ℝ) : ℝ :=
  ‖∑ n : Fin N, star (ulaSteering N ψ n) * v n‖

/-- Definitional unfolding lemma for `arrayGain`. -/
theorem arrayGain_def {N : ℕ} (v : Fin N → ℂ) (ψ : ℝ) :
    arrayGain v ψ = ‖∑ n : Fin N, star (ulaSteering N ψ n) * v n‖ := by
  rfl

/-- Array gain is always non-negative. -/
@[simp]
theorem arrayGain_nonneg {N : ℕ} (v : Fin N → ℂ) (ψ : ℝ) : 0 ≤ arrayGain v ψ :=
  norm_nonneg _

private lemma exp_two_mul_I_sub_one (x : ℝ) :
    Complex.exp (Complex.I * (2 * (x : ℂ))) - 1 =
      Complex.exp (Complex.I * (x : ℂ)) * (2 * Complex.I * (Real.sin x : ℂ)) := by
  have hsin : (2 * Complex.I * (Real.sin x : ℂ)) =
      Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ)) := by
    have hmul1 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
    have hmul2 : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmul1, hmul2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
  have ha : Complex.I * (x : ℂ) + Complex.I * (x : ℂ) = Complex.I * (2 * (x : ℂ)) := by ring
  have hb : Complex.I * (x : ℂ) + -Complex.I * (x : ℂ) = 0 := by ring
  rw [ha, hb, Complex.exp_zero]

/-- Exact exponential-sum expression for the array gain between two ULA steering vectors when
`N > 0`. -/
theorem arrayGain_ulaSteering_eq {N : ℕ} (hN : 0 < N) (ψ₀ ψ₁ : ℝ) :
    arrayGain (ulaSteering N ψ₀) ψ₁ =
      (1 / (N : ℝ)) * ‖∑ n : Fin N, Complex.exp (Complex.I * Real.pi * (n : ℕ) * (ψ₁ - ψ₀))‖ := by
  have hterm : ∀ n : Fin N, star (ulaSteering N ψ₁ n) * ulaSteering N ψ₀ n =
      (1 / (N : ℂ)) * Complex.exp (Complex.I * Real.pi * (n : ℕ) * (ψ₁ - ψ₀)) := by
    intro n
    rw [ulaSteering_apply, ulaSteering_apply]
    change starRingEnd ℂ
        ((1 / (Real.sqrt N : ℂ)) *
          Complex.exp (-Complex.I * (Real.pi : ℂ) * ((n : ℕ) : ℂ) * (ψ₁ : ℂ))) *
        ((1 / (Real.sqrt N : ℂ)) *
          Complex.exp (-Complex.I * (Real.pi : ℂ) * ((n : ℕ) : ℂ) * (ψ₀ : ℂ))) =
      (1 / (N : ℂ)) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * ((n : ℕ) : ℂ) * ((ψ₁ : ℂ) - (ψ₀ : ℂ)))
    rw [map_mul, map_div₀, map_one, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-Complex.I * (Real.pi : ℂ) * ((n : ℕ) : ℂ) * (ψ₁ : ℂ)) =
        Complex.I * (Real.pi : ℂ) * ((n : ℕ) : ℂ) * (ψ₁ : ℂ) := by
      simp [Complex.conj_I]
    rw [hconj]
    have hsqrt : (1 / (Real.sqrt N : ℂ)) * (1 / (Real.sqrt N : ℂ)) = 1 / (N : ℂ) := by
      have hsq : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
      rw [div_mul_div_comm, one_mul, hsq]
    calc
      (1 / (Real.sqrt N : ℂ)) * Complex.exp (Complex.I * (Real.pi : ℂ) * ((n : ℕ) : ℂ) * (ψ₁ : ℂ)) *
          ((1 / (Real.sqrt N : ℂ)) *
            Complex.exp (-Complex.I * (Real.pi : ℂ) * ((n : ℕ) : ℂ) * (ψ₀ : ℂ)))
        = ((1 / (Real.sqrt N : ℂ)) * (1 / (Real.sqrt N : ℂ))) *
            (Complex.exp (Complex.I * (Real.pi : ℂ) * ((n : ℕ) : ℂ) * (ψ₁ : ℂ)) *
              Complex.exp (-Complex.I * (Real.pi : ℂ) * ((n : ℕ) : ℂ) * (ψ₀ : ℂ))) := by ring
      _ = (1 / (N : ℂ)) *
            Complex.exp (Complex.I * (Real.pi : ℂ) * ((n : ℕ) : ℂ) * ((ψ₁ : ℂ) - (ψ₀ : ℂ))) := by
          rw [hsqrt, ← Complex.exp_add]
          congr 2
          ring
  have hNpos : (0 : ℝ) ≤ 1 / (N : ℝ) := one_div_nonneg.mpr (Nat.cast_pos.mpr hN).le
  rw [arrayGain_def]
  simp_rw [hterm, ← Finset.mul_sum, norm_mul]
  have hnorm_invN : ‖(1 / (N : ℂ))‖ = 1 / (N : ℝ) := by
    have hcast : (1 / (N : ℂ)) = ((1 / (N : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hNpos]
  rw [hnorm_invN]

/-- Norm of the geometric exponential sum $\sum_{n=0}^{N-1} e^{i \cdot 2n\Delta}$ equals
$|\sin(N \Delta) / \sin \Delta|$ whenever $\sin \Delta \neq 0$. -/
theorem exp_geom_sum_norm_eq (N : ℕ) {Δ : ℝ} (hsin : Real.sin Δ ≠ 0) :
    ‖∑ n : Fin N, Complex.exp (Complex.I * (2 * (n : ℕ) * Δ))‖ =
      |Real.sin ((N : ℝ) * Δ) / Real.sin Δ| := by
  let r : ℂ := Complex.exp (Complex.I * (2 * (Δ : ℂ)))
  have hsum_eq : ∑ n : Fin N, Complex.exp (Complex.I * (2 * ((n : ℕ) : ℂ) * (Δ : ℂ))) =
      ∑ n ∈ Finset.range N, r ^ n := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Complex.exp (Complex.I * (2 * (k : ℂ) * (Δ : ℂ))))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change Complex.exp (Complex.I * (2 * (n : ℂ) * (Δ : ℂ))) =
      (Complex.exp (Complex.I * (2 * (Δ : ℂ)))) ^ n
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsum_eq]
  have hgeom := geom_sum_mul r N
  have hrN : r ^ N = Complex.exp (Complex.I * (2 * (((N : ℝ) * Δ : ℝ) : ℂ))) := by
    change (Complex.exp (Complex.I * (2 * (Δ : ℂ)))) ^ N = _
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hnorm_sub : ‖r - 1‖ = 2 * |Real.sin Δ| := by
    change ‖Complex.exp (Complex.I * (2 * (Δ : ℂ))) - 1‖ = 2 * |Real.sin Δ|
    rw [exp_two_mul_I_sub_one Δ, norm_mul, norm_exp_real_mul_I, one_mul, norm_mul, norm_mul,
      h2, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_subN : ‖r ^ N - 1‖ = 2 * |Real.sin ((N : ℝ) * Δ)| := by
    rw [hrN, exp_two_mul_I_sub_one ((N : ℝ) * Δ), norm_mul, norm_exp_real_mul_I, one_mul,
      norm_mul, norm_mul, h2, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hprod := congrArg norm hgeom
  rw [norm_mul, hnorm_sub, hnorm_subN] at hprod
  have hden : 2 * |Real.sin Δ| ≠ 0 := mul_ne_zero two_ne_zero (abs_ne_zero.mpr hsin)
  have hdiv : ‖∑ n ∈ Finset.range N, r ^ n‖ =
      (2 * |Real.sin ((N : ℝ) * Δ)|) / (2 * |Real.sin Δ|) :=
    eq_div_of_mul_eq hden (by linarith [hprod])
  rw [hdiv, mul_div_mul_left _ _ two_ne_zero, abs_div]

/-- Dirichlet-kernel closed form for the array gain between two ULA steering vectors when
$\sin(\frac{\pi}{2}(\psi_1 - \psi_0)) \neq 0$. -/
theorem arrayGain_ulaSteering_eq_abs_sin_div {N : ℕ} (hN : 0 < N) {ψ₀ ψ₁ : ℝ}
    (hsin : Real.sin ((Real.pi / 2) * (ψ₁ - ψ₀)) ≠ 0) :
    arrayGain (ulaSteering N ψ₀) ψ₁ =
      |Real.sin ((N : ℝ) * ((Real.pi / 2) * (ψ₁ - ψ₀))) /
        ((N : ℝ) * Real.sin ((Real.pi / 2) * (ψ₁ - ψ₀)))| := by
  rw [arrayGain_ulaSteering_eq hN ψ₀ ψ₁]
  have hrew :
      ∑ n : Fin N,
          Complex.exp (Complex.I * (Real.pi : ℂ) * ((n : ℕ) : ℂ) * ((ψ₁ : ℂ) - (ψ₀ : ℂ))) =
        ∑ n : Fin N, Complex.exp
          (Complex.I * (2 * ((n : ℕ) : ℂ) * (((Real.pi / 2) * (ψ₁ - ψ₀) : ℝ) : ℂ))) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    push_cast
    ring
  rw [hrew, exp_geom_sum_norm_eq N hsin]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [← abs_of_pos (one_div_pos.mpr hNpos), ← abs_mul]
  congr 1
  ring

/-- When $\sin(\frac{\pi}{2}(\psi_1 - \psi_0)) = 0$ and `N > 0`, the array gain between the two
ULA steering vectors equals `1`. -/
theorem arrayGain_ulaSteering_of_sin_eq_zero {N : ℕ} (hN : 0 < N) {ψ₀ ψ₁ : ℝ}
    (hsin : Real.sin ((Real.pi / 2) * (ψ₁ - ψ₀)) = 0) :
    arrayGain (ulaSteering N ψ₀) ψ₁ = 1 := by
  rw [arrayGain_ulaSteering_eq hN ψ₀ ψ₁]
  let Δ : ℝ := (Real.pi / 2) * (ψ₁ - ψ₀)
  have hr : Complex.exp (Complex.I * (2 * (Δ : ℂ))) = 1 := by
    have hsub := exp_two_mul_I_sub_one Δ
    rw [hsin] at hsub
    simp only [Complex.ofReal_zero, mul_zero] at hsub
    exact sub_eq_zero.mp hsub
  have hsum :
      ∑ n : Fin N,
          Complex.exp (Complex.I * (Real.pi : ℂ) * ((n : ℕ) : ℂ) * ((ψ₁ : ℂ) - (ψ₀ : ℂ))) =
        (N : ℂ) := by
    have hterm : ∀ n : Fin N,
        Complex.exp (Complex.I * (Real.pi : ℂ) * ((n : ℕ) : ℂ) * ((ψ₁ : ℂ) - (ψ₀ : ℂ))) = 1 := by
      intro n
      have harg : Complex.I * (Real.pi : ℂ) * ((n : ℕ) : ℂ) * ((ψ₁ : ℂ) - (ψ₀ : ℂ)) =
          ((n : ℕ) : ℂ) * (Complex.I * (2 * (Δ : ℂ))) := by
        dsimp [Δ]
        push_cast
        ring
      rw [harg, Complex.exp_nat_mul, hr, one_pow]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum, Complex.norm_natCast]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

/-- At matched spatial direction ($\psi_1 = \psi_0$) with `N > 0`, the ULA array gain equals `1`. -/
@[simp]
theorem arrayGain_ulaSteering_self {N : ℕ} (hN : 0 < N) (ψ : ℝ) :
    arrayGain (ulaSteering N ψ) ψ = 1 := by
  apply arrayGain_ulaSteering_of_sin_eq_zero hN
  simp

private lemma sin_ne_zero_of_abs_lt_pi {x : ℝ} (hx0 : x ≠ 0) (hxlt : |x| < Real.pi) :
    Real.sin x ≠ 0 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hpos' : 0 < -x := neg_pos.mpr hneg
    have hlt' : -x < Real.pi := by
      rw [abs_of_neg hneg] at hxlt
      exact hxlt
    have hs := Real.sin_pos_of_pos_of_lt_pi hpos' hlt'
    rw [Real.sin_neg] at hs
    linarith
  · exact absurd rfl hx0
  · have hlt' : x < Real.pi := by
      rw [abs_of_pos hpos] at hxlt
      exact hxlt
    exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt').ne'

/-- Whenever $\sin(\frac{\pi}{2}(\psi_1 - \psi_0)) \neq 0$, the array gain between
`ulaSteering Nt ψ₀` and `ψ₁` converges to `0` as `Nt → ∞`. -/
theorem tendsto_arrayGain_ulaSteering_zero {ψ₀ ψ₁ : ℝ}
    (hsin : Real.sin ((Real.pi / 2) * (ψ₁ - ψ₀)) ≠ 0) :
    Filter.Tendsto (fun Nt : ℕ ↦ arrayGain (ulaSteering Nt ψ₀) ψ₁) Filter.atTop (nhds 0) := by
  let Δ : ℝ := (Real.pi / 2) * (ψ₁ - ψ₀)
  have hden : 0 < |Real.sin Δ| := abs_pos.mpr hsin
  have hupper : Filter.Tendsto (fun Nt : ℕ ↦ (1 / |Real.sin Δ|) * (Nt : ℝ)⁻¹)
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun Nt : ℕ ↦ (Nt : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using hinv.const_mul (1 / |Real.sin Δ|)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Filter.Eventually.of_forall fun Nt ↦ arrayGain_nonneg _ _
  · filter_upwards [Filter.eventually_ge_atTop 1] with Nt hNt
    have hNt_pos : 0 < Nt := hNt
    have hNt_rpos : (0 : ℝ) < (Nt : ℝ) := Nat.cast_pos.mpr hNt_pos
    rw [arrayGain_ulaSteering_eq_abs_sin_div hNt_pos hsin, abs_div, abs_mul, abs_of_pos hNt_rpos]
    have hsin_le : |Real.sin ((Nt : ℝ) * Δ)| ≤ 1 := Real.abs_sin_le_one _
    have hmul_pos : 0 < (Nt : ℝ) * |Real.sin Δ| := mul_pos hNt_rpos hden
    calc
      |Real.sin ((Nt : ℝ) * Δ)| / ((Nt : ℝ) * |Real.sin Δ|)
        ≤ 1 / ((Nt : ℝ) * |Real.sin Δ|) := div_le_div_of_nonneg_right hsin_le hmul_pos.le
      _ = (1 / |Real.sin Δ|) * (Nt : ℝ)⁻¹ := by ring

/-- Repaired asymptotic beam-squint array gain decay: for any non-central subcarrier frequency
$0 < f_k < 2 f_c$ ($f_k \neq f_c$) and any non-broadside angle of departure ($\sin \Psi \neq 0$),
the phase difference satisfies $0 < |\Delta| < \pi / 2$, so $\sin \Delta \neq 0$ and the array
gain converges to `0` as `Nt → ∞`. -/
theorem tendsto_arrayGain_subcarrier_zero {fc B : ℝ} {K : ℕ} (k : Fin K) (Ψ : ℝ)
    (hfc : 0 < fc) (hfk_ne : subcarrierFreq fc B K k ≠ fc) (hsinΨ : Real.sin Ψ ≠ 0)
    (hfk_pos : 0 < subcarrierFreq fc B K k) (hfk_lt : subcarrierFreq fc B K k < 2 * fc) :
    Filter.Tendsto
      (fun Nt : ℕ ↦ arrayGain (ulaSteering Nt (Real.sin Ψ))
        (subcarrierRatio fc B K k * Real.sin Ψ))
      Filter.atTop (nhds 0) := by
  let Δ : ℝ := (Real.pi / 2) * (subcarrierRatio fc B K k * Real.sin Ψ - Real.sin Ψ)
  have hratio_sub_ne : subcarrierRatio fc B K k - 1 ≠ 0 := by
    rw [subcarrierRatio_def]
    intro hzero
    apply hfk_ne
    have hdiv : subcarrierFreq fc B K k / fc = 1 := sub_eq_zero.mp hzero
    exact (div_eq_one_iff_eq hfc.ne').mp hdiv
  have hratio_abs_lt : |subcarrierRatio fc B K k - 1| < 1 := by
    rw [subcarrierRatio_def, abs_lt]
    constructor
    · have h1 : -fc < subcarrierFreq fc B K k - fc := by linarith
      have h2 := div_lt_div_of_pos_right h1 hfc
      rw [neg_div, div_self hfc.ne', sub_div, div_self hfc.ne'] at h2
      exact h2
    · have h1 : subcarrierFreq fc B K k - fc < fc := by linarith
      have h2 := div_lt_div_of_pos_right h1 hfc
      rw [div_self hfc.ne', sub_div, div_self hfc.ne'] at h2
      exact h2
  have hΔ_ne : Δ ≠ 0 := by
    dsimp [Δ]
    have hfac : subcarrierRatio fc B K k * Real.sin Ψ - Real.sin Ψ =
        (subcarrierRatio fc B K k - 1) * Real.sin Ψ := by ring
    rw [hfac]
    exact mul_ne_zero (div_ne_zero Real.pi_ne_zero two_ne_zero)
      (mul_ne_zero hratio_sub_ne hsinΨ)
  have hΔ_abs_lt : |Δ| < Real.pi / 2 := by
    dsimp [Δ]
    have hfac : subcarrierRatio fc B K k * Real.sin Ψ - Real.sin Ψ =
        (subcarrierRatio fc B K k - 1) * Real.sin Ψ := by ring
    rw [hfac, abs_mul, abs_mul, abs_of_pos (div_pos Real.pi_pos two_pos)]
    have hprod_lt : |subcarrierRatio fc B K k - 1| * |Real.sin Ψ| < 1 := by
      calc
        |subcarrierRatio fc B K k - 1| * |Real.sin Ψ|
          ≤ |subcarrierRatio fc B K k - 1| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one Ψ) (abs_nonneg _)
        _ = |subcarrierRatio fc B K k - 1| := mul_one _
        _ < 1 := hratio_abs_lt
    calc
      (Real.pi / 2) * (|subcarrierRatio fc B K k - 1| * |Real.sin Ψ|)
        < (Real.pi / 2) * 1 := mul_lt_mul_of_pos_left hprod_lt (div_pos Real.pi_pos two_pos)
      _ = Real.pi / 2 := mul_one _
  have hΔ_lt_pi : |Δ| < Real.pi := by linarith [Real.pi_pos]
  exact tendsto_arrayGain_ulaSteering_zero (sin_ne_zero_of_abs_lt_pi hΔ_ne hΔ_lt_pi)

end ArrayGain

/-! ### Counterexamples to the Unqualified Beam-Squint Asymptotics -/

section Counterexamples

private lemma not_tendsto_zero_of_eventually_one {f : ℕ → ℝ}
    (h1 : ∀ Nt : ℕ, 0 < Nt → f Nt = 1) :
    ¬ Filter.Tendsto f Filter.atTop (nhds 0) := by
  intro h0
  have hev : ∀ᶠ Nt : ℕ in Filter.atTop, f Nt = 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with Nt hNt
    exact h1 Nt hNt
  have ht1 : Filter.Tendsto f Filter.atTop (nhds 1) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact one_ne_zero (tendsto_nhds_unique ht1 h0)

/-- Broadside counterexample to the unqualified beam-squint vanishing claim: at carrier
frequency `fc = 300`, bandwidth `B = 30`, `K = 3` subcarriers, subcarrier `k = 0`, and
broadside AoD `Ψ = 0`, the subcarrier frequency is positive and distinct from `fc`, yet the
array gain equals `1` for every `Nt > 0` and does not converge to `0`. -/
theorem lemma1_broadside_counterexample :
    subcarrierFreq 300 30 3 ⟨0, by decide⟩ ≠ 300 ∧
      0 < subcarrierFreq 300 30 3 ⟨0, by decide⟩ ∧
      (∀ Nt : ℕ, 0 < Nt →
        arrayGain (ulaSteering Nt (Real.sin 0))
          (subcarrierRatio 300 30 3 ⟨0, by decide⟩ * Real.sin 0) = 1) ∧
      ¬ Filter.Tendsto
        (fun Nt : ℕ ↦ arrayGain (ulaSteering Nt (Real.sin 0))
          (subcarrierRatio 300 30 3 ⟨0, by decide⟩ * Real.sin 0))
        Filter.atTop (nhds 0) := by
  have hf : subcarrierFreq 300 30 3 ⟨0, by decide⟩ = 290 := by
    rw [subcarrierFreq_def]
    norm_num
  have hg : ∀ Nt : ℕ, 0 < Nt →
      arrayGain (ulaSteering Nt (Real.sin 0))
        (subcarrierRatio 300 30 3 ⟨0, by decide⟩ * Real.sin 0) = 1 := by
    intro Nt hNt
    simp only [Real.sin_zero, mul_zero]
    exact arrayGain_ulaSteering_self hNt 0
  refine ⟨?_, ?_, hg, not_tendsto_zero_of_eventually_one hg⟩
  · rw [hf]
    norm_num
  · rw [hf]
    norm_num

/-- Spatial-aliasing counterexample to the unqualified beam-squint vanishing claim: at `fc = 1`,
`B = 6`, `K = 3`, subcarrier `k = 2` (so `f_k = 3 ≠ 1` and `ζ_k = 3`), and AoD `Ψ = π / 2`
(`sin Ψ = 1`), the phase step is `Δ = π`, so `sin Δ = 0` and the array gain equals `1` for
every `Nt > 0` and does not converge to `0`. -/
theorem lemma1_aliasing_counterexample :
    subcarrierFreq 1 6 3 ⟨2, by decide⟩ ≠ 1 ∧
      0 < subcarrierFreq 1 6 3 ⟨2, by decide⟩ ∧
      (∀ Nt : ℕ, 0 < Nt →
        arrayGain (ulaSteering Nt 1) (subcarrierRatio 1 6 3 ⟨2, by decide⟩ * 1) = 1) ∧
      ¬ Filter.Tendsto
        (fun Nt : ℕ ↦ arrayGain (ulaSteering Nt 1)
          (subcarrierRatio 1 6 3 ⟨2, by decide⟩ * 1))
        Filter.atTop (nhds 0) := by
  have hf : subcarrierFreq 1 6 3 ⟨2, by decide⟩ = 3 := by
    rw [subcarrierFreq_def]
    norm_num
  have hr : subcarrierRatio 1 6 3 ⟨2, by decide⟩ = 3 := by
    rw [subcarrierRatio_def, hf]
    norm_num
  have hg : ∀ Nt : ℕ, 0 < Nt →
      arrayGain (ulaSteering Nt 1) (subcarrierRatio 1 6 3 ⟨2, by decide⟩ * 1) = 1 := by
    intro Nt hNt
    apply arrayGain_ulaSteering_of_sin_eq_zero hNt
    rw [hr]
    have harg : (Real.pi / 2) * (3 * 1 - 1) = Real.pi := by ring
    rw [harg, Real.sin_pi]
  refine ⟨?_, ?_, hg, not_tendsto_zero_of_eventually_one hg⟩
  · rw [hf]
    norm_num
  · rw [hf]
    norm_num

end Counterexamples

end Papers.arxiv_2111_10365
