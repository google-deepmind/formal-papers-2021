module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Linglong Dai, "Near-Field
   Wideband Beamforming for Extremely Large Antenna Arrays", arXiv:2109.10054 (v4),
   https://arxiv.org/abs/2109.10054. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Near-Field Wideband Channel and Piecewise-Far-Field Approximation

This module formalizes the centered array geometry, Dirichlet sinc kernel, spherical-wave
near-field wideband channel model, narrowband and far-field beamformers, near-field
beamforming gain, and piecewise-far-field sub-array channel approximation for extremely
large antenna arrays (ELAAs) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_10054.delta`: Centered antenna/sub-array index offset
  $\delta_N^{(n)} = n - \frac{N-1}{2}$, together with reflection symmetry `delta_reflect`,
  magnitude bound `abs_delta_le`, zero-sum identity `sum_delta`, and sub-array index
  decomposition `delta_subarray_decomp`.
* `Papers.arxiv_2109_10054.dirichletSinc`: Dirichlet sinc function
  $\Xi_N(x) = \frac{\sin(\frac{N}{2}\pi x)}{N \sin(\frac{1}{2}\pi x)}$ (with value $1$ when
  $\sin(\frac{1}{2}\pi x) = 0$), phased-array sum identities `sum_cos_delta_eq_dirichletSinc`
  and `sum_cexp_delta_eq_dirichletSinc`, and main-lobe positivity `dirichletSinc_pos_of_abs_lt`
  and non-negativity `dirichletSinc_nonneg_of_abs_le`.
* `Papers.arxiv_2109_10054.antennaSpacing`, `centerFreq`, `arrayAperture`, `approxAperture`,
  `subcarrierFreq`, `wavenumber`, `freqRatio`, `relFreqOffset`, `rayleighDistance`:
  Wideband OFDM and uniform linear array physical parameters.
* `Papers.arxiv_2109_10054.antennaDist`, `farFieldDist`, `nearFieldResponse`,
  `nearFieldChannel`, `narrowbandBeamformer`, `farFieldBeamformer`, `nearFieldGain`:
  Spherical-wave near-field channel, planar-wave far-field approximation, and normalized
  beamforming gain with maximum bound `nearFieldGain_le_one` and center-frequency focus
  `nearFieldGain_self`.
* `Papers.arxiv_2109_10054.subarrayDist`, `subarraySinTheta`, `subarrayAntennaDist`,
  `piecewiseLinearDist`, `piecewiseFarFieldSubchannel`, `piecewiseFarFieldChannel`:
  Piecewise-far-field channel model over $K$ sub-arrays of $P$ antennas each, exact
  sub-array distance identity `subarrayAntennaDist_eq_antennaDist`, normalized-frequency
  representation `piecewiseFarFieldSubchannel_eq_eta`, and exact near-field ($P = 1$) and
  far-field ($K = 1$) boundary specializations.

## Source correspondence

* `THz_NF_BF_maintext_single.tex`, Section I-C (lines 331–334):
  `dirichletSinc` ($\Xi_N(x)$).
* `THz_NF_BF_maintext_single.tex`, Section II (lines 360–550):
  `delta` ($\delta_N^{(n)}$), `antennaSpacing`, `centerFreq`, `arrayAperture`,
  `approxAperture`, `subcarrierFreq` ($f_m$), `wavenumber` ($k_m$), `antennaDist` ($r^{(n)}$,
  Eq. (2)), `nearFieldResponse` ($\mathbf{a}(r, \theta, f_m)$, Eq. (1)), `nearFieldChannel`
  ($\mathbf{h}(r, \theta, f_m)$, Eq. (1)), `narrowbandBeamformer` ($\mathbf{w}(r, \theta)$,
  Eq. (3)), `farFieldDist` (Eq. (4)), `farFieldBeamformer` ($\mathbf{w}^{\mathrm{far}}(\theta)$),
  `rayleighDistance` ($R$), `nearFieldGain` ($G(\hat{r}, \hat{\theta}, r, \theta, f_m)$,
  Eq. (5)), `nearFieldGain_eq`, `nearFieldGain_le_one`, `nearFieldGain_self`.
* `THz_NF_BF_maintext_single.tex`, Section III-A (lines 558–706):
  `delta_subarray_decomp`, `subarrayDist` ($r_k$), `subarraySinTheta` ($\sin\theta_k$),
  `subarrayAntennaDist` ($r_k^{(p)}$, Eq. (7)), `subarrayAntennaDist_eq_antennaDist`,
  `piecewiseLinearDist`, `piecewiseFarFieldSubchannel` ($\tilde{\mathbf{h}}_m^{(k)}$, Eq. (8)),
  `freqRatio` ($\eta_m$), `relFreqOffset` ($\epsilon_m$), `piecewiseFarFieldSubchannel_eq_eta`,
  `piecewiseFarFieldChannel` ($\tilde{\mathbf{h}}(f_m)$, Eq. (9)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_10054

open scoped BigOperators

/-! ### Section I-C & II: Centered Index Offset $\delta_N^{(n)}$ -/

/-- Centered index offset $\delta_N^{(n)} = n - \frac{N - 1}{2}$ for an $N$-element uniform
linear array or sub-array partition. -/
noncomputable def delta (N n : ℕ) : ℝ :=
  (n : ℝ) - ((N : ℝ) - 1) / 2

theorem delta_def (N n : ℕ) : delta N n = (n : ℝ) - ((N : ℝ) - 1) / 2 := by rfl

@[simp, grind =]
theorem delta_zero (N : ℕ) : delta N 0 = -(((N : ℝ) - 1) / 2) := by
  simp [delta]

@[grind =]
theorem delta_one_zero : delta 1 0 = 0 := by
  norm_num [delta]

@[simp, grind =]
theorem delta_last {N : ℕ} (hN : 0 < N) : delta N (N - 1) = ((N : ℝ) - 1) / 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  unfold delta
  rw [Nat.cast_sub hN, Nat.cast_one]
  ring

theorem delta_succ (N n : ℕ) : delta N (n + 1) = delta N n + 1 := by
  unfold delta
  push_cast
  ring

/-- Reflection symmetry of the centered index offset: $\delta_N^{(N - 1 - n)} = -\delta_N^{(n)}$
for $n < N$. -/
@[simp, grind =]
theorem delta_reflect {N n : ℕ} (hn : n < N) : delta N (N - 1 - n) = -delta N n := by
  have h1 : 1 ≤ N := Nat.one_le_of_lt hn
  have hn1 : n ≤ N - 1 := Nat.le_sub_one_of_lt hn
  unfold delta
  rw [Nat.cast_sub hn1, Nat.cast_sub h1, Nat.cast_one]
  ring

/-- Magnitude bound $|\delta_N^{(n)}| \le \frac{N - 1}{2}$ for $n < N$. -/
theorem abs_delta_le {N n : ℕ} (hn : n < N) : |delta N n| ≤ ((N : ℝ) - 1) / 2 := by
  have hn_le : (n : ℝ) ≤ (N : ℝ) - 1 := by
    have : n + 1 ≤ N := hn
    have : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast this
    linarith
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  unfold delta
  rw [abs_le]
  constructor <;> linarith

/-- Extreme value $|\delta_N^{(0)}| = \frac{N - 1}{2}$ when $0 < N$. -/
theorem abs_delta_zero {N : ℕ} (hN : 0 < N) : |delta N 0| = ((N : ℝ) - 1) / 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [delta_zero, abs_neg, abs_of_nonneg (by linarith)]

/-- Extreme value $|\delta_N^{(N - 1)}| = \frac{N - 1}{2}$ when $0 < N$. -/
theorem abs_delta_last {N : ℕ} (hN : 0 < N) : |delta N (N - 1)| = ((N : ℝ) - 1) / 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [delta_last hN, abs_of_nonneg (by linarith)]

private theorem sum_fin_eq_zero_of_reflect {N : ℕ} (f : ℕ → ℝ)
    (hf : ∀ n < N, f (N - 1 - n) = -f n) :
    ∑ n : Fin N, f n = 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  have h1 : ∑ n ∈ Finset.range N, f n = ∑ n ∈ Finset.range N, f (N - 1 - n) :=
    (Finset.sum_range_reflect f N).symm
  have h2 : ∑ n ∈ Finset.range N, f (N - 1 - n) = -(∑ n ∈ Finset.range N, f n) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n hn ↦ hf n (Finset.mem_range.mp hn)
  linarith

/-- The sum of the centered index offsets over all $N$ array elements vanishes:
$\sum_{n=0}^{N-1} \delta_N^{(n)} = 0$. -/
@[simp, grind =]
theorem sum_delta (N : ℕ) : ∑ n : Fin N, delta N n = 0 :=
  sum_fin_eq_zero_of_reflect (delta N) fun _ hn ↦ delta_reflect hn

/-! ### Section I-C & III-B: Dirichlet Sinc Function $\Xi_N(x)$ -/

/-- Dirichlet sinc function $\Xi_N(x) = \frac{\sin(\frac{N}{2}\pi x)}{N \sin(\frac{1}{2}\pi x)}$,
taking its continuous limit value $1$ whenever $\sin(\frac{1}{2}\pi x) = 0$. -/
noncomputable def dirichletSinc (N : ℕ) (x : ℝ) : ℝ :=
  if Real.sin (Real.pi * x / 2) = 0 then 1
  else Real.sin ((N : ℝ) * Real.pi * x / 2) / ((N : ℝ) * Real.sin (Real.pi * x / 2))

theorem dirichletSinc_def (N : ℕ) (x : ℝ) :
    dirichletSinc N x =
      if Real.sin (Real.pi * x / 2) = 0 then 1
      else Real.sin ((N : ℝ) * Real.pi * x / 2) / ((N : ℝ) * Real.sin (Real.pi * x / 2)) := by
  rfl

@[simp, grind =]
theorem dirichletSinc_zero (N : ℕ) : dirichletSinc N 0 = 1 := by
  simp [dirichletSinc]

@[simp, grind =]
theorem dirichletSinc_neg (N : ℕ) (x : ℝ) : dirichletSinc N (-x) = dirichletSinc N x := by
  unfold dirichletSinc
  have h1 : Real.pi * -x / 2 = -(Real.pi * x / 2) := by ring
  have h2 : (N : ℝ) * Real.pi * -x / 2 = -((N : ℝ) * Real.pi * x / 2) := by ring
  simp only [h1, h2, Real.sin_neg, neg_eq_zero]
  split_ifs with h
  · rfl
  · ring

@[simp, grind =]
theorem dirichletSinc_one {x : ℝ} : dirichletSinc 1 x = 1 := by
  unfold dirichletSinc
  split_ifs with h
  · rfl
  · simp [h]

theorem dirichletSinc_of_sin_ne_zero (N : ℕ) {x : ℝ} (h : Real.sin (Real.pi * x / 2) ≠ 0) :
    dirichletSinc N x =
      Real.sin ((N : ℝ) * Real.pi * x / 2) / ((N : ℝ) * Real.sin (Real.pi * x / 2)) := by
  unfold dirichletSinc
  exact ite_eq_right_iff.mpr fun h0 ↦ False.elim (h h0)

/-- Telescoping trigonometric identity for the centered cosine array sum:
$\sin(\theta / 2) \sum_{p=0}^{P-1} \cos(\delta_P^{(p)} \theta) = \sin(P \theta / 2)$. -/
theorem sin_half_mul_sum_cos_delta (P : ℕ) (θ : ℝ) :
    Real.sin (θ / 2) * ∑ p : Fin P, Real.cos (delta P p * θ) =
      Real.sin ((P : ℝ) * θ / 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun p ↦ Real.cos (delta P p * θ)) P]
  let g : ℕ → ℝ := fun p ↦ Real.sin (((p : ℝ) - (P : ℝ) / 2) * θ)
  have hterm : ∀ p : ℕ, 2 * Real.sin (θ / 2) * Real.cos (delta P p * θ) = g (p + 1) - g p := by
    intro p
    dsimp [g]
    have ha : (((p + 1 : ℕ) : ℝ) - (P : ℝ) / 2) * θ = delta P p * θ + θ / 2 := by
      unfold delta
      push_cast
      ring
    have hb : ((p : ℝ) - (P : ℝ) / 2) * θ = delta P p * θ - θ / 2 := by
      unfold delta
      ring
    rw [ha, hb, Real.sin_add, Real.sin_sub]
    ring
  have hsum :
      2 * (Real.sin (θ / 2) * ∑ p ∈ Finset.range P, Real.cos (delta P p * θ)) =
        ∑ p ∈ Finset.range P, (g (p + 1) - g p) := by
    rw [← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ hterm p
  rw [Finset.sum_range_sub g P] at hsum
  dsimp [g] at hsum
  have hP : ((P : ℝ) - (P : ℝ) / 2) * θ = (P : ℝ) * θ / 2 := by ring
  have h0 : (((0 : ℕ) : ℝ) - (P : ℝ) / 2) * θ = -((P : ℝ) * θ / 2) := by
    push_cast
    ring
  rw [hP, h0, Real.sin_neg] at hsum
  linarith

/-- The odd sine array sum over centered index offsets vanishes:
$\sum_{p=0}^{P-1} \sin(\delta_P^{(p)} \theta) = 0$. -/
@[simp]
theorem sum_sin_delta (P : ℕ) (θ : ℝ) :
    ∑ p : Fin P, Real.sin (delta P p * θ) = 0 := by
  refine sum_fin_eq_zero_of_reflect (fun p ↦ Real.sin (delta P p * θ)) fun p hp ↦ ?_
  rw [delta_reflect hp, neg_mul, Real.sin_neg]

private theorem sin_pi_mul_div_two_ne_zero {x : ℝ} (hx0 : x ≠ 0) (hx2 : |x| < 2) :
    Real.sin (Real.pi * x / 2) ≠ 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hneg : 0 < -x := neg_pos.mpr hlt
    have hlt2 : -x < 2 := by
      have := neg_lt_of_abs_lt hx2
      linarith
    have h1 : 0 < Real.pi * (-x) / 2 := by positivity
    have h2 : Real.pi * (-x) / 2 < Real.pi := by nlinarith
    have hsin : 0 < Real.sin (Real.pi * (-x) / 2) := Real.sin_pos_of_pos_of_lt_pi h1 h2
    have hrew : Real.pi * x / 2 = -(Real.pi * (-x) / 2) := by ring
    rw [hrew, Real.sin_neg]
    linarith
  · exact False.elim (hx0 rfl)
  · have hlt2 : x < 2 := lt_of_abs_lt hx2
    have h1 : 0 < Real.pi * x / 2 := by positivity
    have h2 : Real.pi * x / 2 < Real.pi := by nlinarith
    have hsin : 0 < Real.sin (Real.pi * x / 2) := Real.sin_pos_of_pos_of_lt_pi h1 h2
    linarith

/-- Real cosine phased-array sum identity: for $0 < P$ and $|x| < 2$,
$\frac{1}{P} \sum_{p=0}^{P-1} \cos(\delta_P^{(p)} \pi x) = \Xi_P(x)$. -/
theorem sum_cos_delta_eq_dirichletSinc {P : ℕ} (hP : 0 < P) {x : ℝ} (hx : |x| < 2) :
    (P : ℝ)⁻¹ * ∑ p : Fin P, Real.cos (delta P p * Real.pi * x) = dirichletSinc P x := by
  have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hP)
  by_cases hx0 : x = 0
  · subst hx0
    simp [hP_ne]
  · have hsin_ne : Real.sin (Real.pi * x / 2) ≠ 0 := sin_pi_mul_div_two_ne_zero hx0 hx
    rw [dirichletSinc_of_sin_ne_zero P hsin_ne]
    have htele :
        Real.sin (Real.pi * x / 2) * ∑ p : Fin P, Real.cos (delta P p * Real.pi * x) =
          Real.sin ((P : ℝ) * Real.pi * x / 2) := by
      have h := sin_half_mul_sum_cos_delta P (Real.pi * x)
      simp only [← mul_assoc] at h
      exact h
    rw [← htele, mul_comm (P : ℝ) (Real.sin (Real.pi * x / 2)),
      mul_div_mul_left _ _ hsin_ne, inv_mul_eq_div]

/-- Complex phased-array sum identity: for $0 < P$ and $|x| < 2$,
$\frac{1}{P} \sum_{p=0}^{P-1} e^{j \delta_P^{(p)} \pi x} = \Xi_P(x)$. -/
theorem sum_cexp_delta_eq_dirichletSinc {P : ℕ} (hP : 0 < P) {x : ℝ} (hx : |x| < 2) :
    (P : ℂ)⁻¹ * ∑ p : Fin P, Complex.exp (Complex.I * ((delta P p * Real.pi * x : ℝ) : ℂ)) =
      (dirichletSinc P x : ℂ) := by
  have hterm :
      ∀ p : Fin P,
        Complex.exp (Complex.I * ((delta P p * Real.pi * x : ℝ) : ℂ)) =
          (Real.cos (delta P p * Real.pi * x) : ℂ) +
            (Real.sin (delta P p * Real.pi * x) : ℂ) * Complex.I := by
    intro p
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsum :
      ∑ p : Fin P, Complex.exp (Complex.I * ((delta P p * Real.pi * x : ℝ) : ℂ)) =
        ((∑ p : Fin P, Real.cos (delta P p * Real.pi * x) : ℝ) : ℂ) := by
    rw [Finset.sum_congr rfl fun p _ ↦ hterm p, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hsin : ∑ p : Fin P, Real.sin (delta P p * (Real.pi * x)) = 0 :=
      sum_sin_delta P (Real.pi * x)
    have hsin' : ∑ p : Fin P, (Real.sin (delta P p * Real.pi * x) : ℂ) = 0 := by
      rw [← Complex.ofReal_sum]
      have hcongr :
          ∑ p : Fin P, Real.sin (delta P p * Real.pi * x) =
            ∑ p : Fin P, Real.sin (delta P p * (Real.pi * x)) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        congr 1
        ring
      rw [hcongr, hsin, Complex.ofReal_zero]
    rw [hsin', zero_mul, add_zero, Complex.ofReal_sum]
  rw [hsum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    sum_cos_delta_eq_dirichletSinc hP hx]

/-- Strict positivity of the Dirichlet sinc function inside its main lobe $|x| < \frac{2}{P}$. -/
theorem dirichletSinc_pos_of_abs_lt {P : ℕ} (hP : 0 < P) {x : ℝ} (hx : |x| < 2 / (P : ℝ)) :
    0 < dirichletSinc P x := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : ∀ y : ℝ, 0 < y → y < 2 / (P : ℝ) → 0 < dirichletSinc P y := by
    intro y hy0 hyP
    have hy_pi : (P : ℝ) * y < 2 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hP_pos).mp hyP
    have hy2 : y < 2 := by
      calc y ≤ (P : ℝ) * y := le_mul_of_one_le_left (le_of_lt hy0) hP_ge1
      _ < 2 := hy_pi
    have harg1_pos : 0 < Real.pi * y / 2 := by positivity
    have harg1_lt : Real.pi * y / 2 < Real.pi := by nlinarith
    have hsin1_pos : 0 < Real.sin (Real.pi * y / 2) :=
      Real.sin_pos_of_pos_of_lt_pi harg1_pos harg1_lt
    have hargP_pos : 0 < (P : ℝ) * Real.pi * y / 2 := by positivity
    have hargP_lt : (P : ℝ) * Real.pi * y / 2 < Real.pi := by nlinarith
    have hsinP_pos : 0 < Real.sin ((P : ℝ) * Real.pi * y / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hargP_pos hargP_lt
    rw [dirichletSinc_of_sin_ne_zero P (ne_of_gt hsin1_pos)]
    positivity
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [← dirichletSinc_neg]
    refine hpos (-x) (neg_pos.mpr hlt) ?_
    rwa [abs_of_neg hlt] at hx
  · rw [dirichletSinc_zero]
    exact zero_lt_one
  · refine hpos x hgt ?_
    rwa [abs_of_pos hgt] at hx

/-- Non-negativity of the Dirichlet sinc function on the closed main lobe $|x| \le \frac{2}{P}$. -/
theorem dirichletSinc_nonneg_of_abs_le {P : ℕ} (hP : 0 < P) {x : ℝ} (hx : |x| ≤ 2 / (P : ℝ)) :
    0 ≤ dirichletSinc P x := by
  rcases lt_or_eq_of_le hx with hlt | heq
  · exact le_of_lt (dirichletSinc_pos_of_abs_lt hP hlt)
  · rcases eq_or_lt_of_le (Nat.one_le_of_lt hP) with hP1 | hP2
    · subst hP1
      rw [dirichletSinc_one]
      exact zero_le_one
    · have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
      have hP_ge2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP2
      have habs_lt2 : |x| < 2 := by
        rw [heq]
        rw [div_lt_iff₀ hP_pos]
        linarith
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at heq
        have : (0 : ℝ) < 2 / (P : ℝ) := by positivity
        linarith
      have hsin_ne : Real.sin (Real.pi * x / 2) ≠ 0 := sin_pi_mul_div_two_ne_zero hx0 habs_lt2
      rw [dirichletSinc_of_sin_ne_zero P hsin_ne]
      have hPx : (P : ℝ) * |x| = 2 := by
        rw [heq, mul_div_cancel₀ 2 (ne_of_gt hP_pos)]
      have hnum : Real.sin ((P : ℝ) * Real.pi * x / 2) = 0 := by
        rcases le_or_gt 0 x with hx_nonneg | hx_neg
        · rw [abs_of_nonneg hx_nonneg] at hPx
          have : (P : ℝ) * Real.pi * x / 2 = Real.pi := by
            calc (P : ℝ) * Real.pi * x / 2 = ((P : ℝ) * x) * Real.pi / 2 := by ring
            _ = 2 * Real.pi / 2 := by rw [hPx]
            _ = Real.pi := by ring
          rw [this, Real.sin_pi]
        · rw [abs_of_neg hx_neg] at hPx
          have : (P : ℝ) * Real.pi * x / 2 = -Real.pi := by
            calc (P : ℝ) * Real.pi * x / 2 = -(((P : ℝ) * -x) * Real.pi / 2) := by ring
            _ = -(2 * Real.pi / 2) := by rw [hPx]
            _ = -Real.pi := by ring
          rw [this, Real.sin_neg, Real.sin_pi, neg_zero]
      rw [hnum, zero_div]

/-- Upper bound $\Xi_P(x) \le 1$ on the main lobe $|x| \le \frac{2}{P}$. -/
theorem dirichletSinc_le_one_of_abs_le {P : ℕ} (hP : 0 < P) {x : ℝ} (hx : |x| ≤ 2 / (P : ℝ)) :
    dirichletSinc P x ≤ 1 := by
  rcases eq_or_lt_of_le (Nat.one_le_of_lt hP) with hP1 | hP2
  · subst hP1
    rw [dirichletSinc_one]
  · have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
    have hP_ge2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP2
    have habs_lt2 : |x| < 2 := by
      calc |x| ≤ 2 / (P : ℝ) := hx
      _ < 2 := by
        rw [div_lt_iff₀ hP_pos]
        linarith
    rw [← sum_cos_delta_eq_dirichletSinc hP habs_lt2]
    have hsum_le : ∑ p : Fin P, Real.cos (delta P p * Real.pi * x) ≤ ∑ _p : Fin P, (1 : ℝ) :=
      Finset.sum_le_sum fun p _ ↦ Real.cos_le_one _
    have hsum_one : ∑ _p : Fin P, (1 : ℝ) = (P : ℝ) := by simp
    rw [hsum_one] at hsum_le
    calc (P : ℝ)⁻¹ * ∑ p : Fin P, Real.cos (delta P p * Real.pi * x)
        ≤ (P : ℝ)⁻¹ * (P : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hP_pos))
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hP_pos)

/-! ### Section II: Wideband ELAA System Parameters, Near-Field Spherical Model & Beam Split -/

/-- Half-wavelength antenna spacing $d = \frac{\lambda_c}{2}$. -/
noncomputable def antennaSpacing (lam_c : ℝ) : ℝ :=
  lam_c / 2

theorem antennaSpacing_def (lam_c : ℝ) : antennaSpacing lam_c = lam_c / 2 := by rfl

/-- Center carrier frequency $f_c = \frac{c}{\lambda_c}$. -/
noncomputable def centerFreq (c lam_c : ℝ) : ℝ :=
  c / lam_c

theorem centerFreq_def (c lam_c : ℝ) : centerFreq c lam_c = c / lam_c := by rfl

/-- Exact array aperture $D = (N - 1) d$ of an $N$-element uniform linear array. -/
noncomputable def arrayAperture (N : ℕ) (d : ℝ) : ℝ :=
  ((N : ℝ) - 1) * d

theorem arrayAperture_def (N : ℕ) (d : ℝ) : arrayAperture N d = ((N : ℝ) - 1) * d := by rfl

/-- Approximate array aperture $N d$ of an $N$-element uniform linear array. -/
noncomputable def approxAperture (N : ℕ) (d : ℝ) : ℝ :=
  (N : ℝ) * d

theorem approxAperture_def (N : ℕ) (d : ℝ) : approxAperture N d = (N : ℝ) * d := by rfl

/-- Frequency $f_m = f_c + \frac{B}{2} \left(\frac{2}{M - 1} m - 1\right)$ of the $m$-th OFDM
sub-carrier among $M$ sub-carriers. -/
noncomputable def subcarrierFreq (f_c B : ℝ) (M m : ℕ) : ℝ :=
  f_c + (B / 2) * (2 / ((M : ℝ) - 1) * (m : ℝ) - 1)

theorem subcarrierFreq_def (f_c B : ℝ) (M m : ℕ) :
    subcarrierFreq f_c B M m = f_c + (B / 2) * (2 / ((M : ℝ) - 1) * (m : ℝ) - 1) := by rfl

/-- Wavenumber $k_m = \frac{2\pi f}{c}$ at frequency $f$ and propagation speed $c$. -/
noncomputable def wavenumber (c f : ℝ) : ℝ :=
  2 * Real.pi * f / c

theorem wavenumber_def (c f : ℝ) : wavenumber c f = 2 * Real.pi * f / c := by rfl

/-- Normalized sub-carrier frequency ratio $\eta_m = \frac{f_m}{f_c}$. -/
noncomputable def freqRatio (f_c B : ℝ) (M m : ℕ) : ℝ :=
  subcarrierFreq f_c B M m / f_c

theorem freqRatio_def (f_c B : ℝ) (M m : ℕ) :
    freqRatio f_c B M m = subcarrierFreq f_c B M m / f_c := by rfl

/-- Relative sub-carrier frequency offset $\epsilon_m = \eta_m - 1 = \frac{f_m - f_c}{f_c}$. -/
noncomputable def relFreqOffset (f_c B : ℝ) (M m : ℕ) : ℝ :=
  freqRatio f_c B M m - 1

theorem relFreqOffset_def (f_c B : ℝ) (M m : ℕ) :
    relFreqOffset f_c B M m = freqRatio f_c B M m - 1 := by rfl

/-- Closed-form expression for the relative sub-carrier frequency offset:
$\epsilon_m = \frac{B}{2 f_c} \left(\frac{2}{M - 1} m - 1\right)$. -/
theorem relFreqOffset_eq {f_c B : ℝ} {M m : ℕ} (hf_c : f_c ≠ 0) :
    relFreqOffset f_c B M m = (B / (2 * f_c)) * (2 / ((M : ℝ) - 1) * (m : ℝ) - 1) := by
  unfold relFreqOffset freqRatio subcarrierFreq
  field_simp
  ring

/-- Value of the relative frequency offset at the lowest sub-carrier $m = 0$:
$\epsilon_0 = -\frac{B}{2 f_c}$. -/
@[simp, grind =]
theorem relFreqOffset_zero {f_c B : ℝ} {M : ℕ} (hf_c : f_c ≠ 0) :
    relFreqOffset f_c B M 0 = -(B / (2 * f_c)) := by
  rw [relFreqOffset_eq hf_c]
  simp

/-- Value of the relative frequency offset at the highest sub-carrier $m = M - 1$ for $1 < M$:
$\epsilon_{M-1} = \frac{B}{2 f_c}$. -/
@[simp, grind =]
theorem relFreqOffset_last {f_c B : ℝ} {M : ℕ} (hf_c : f_c ≠ 0) (hM : 1 < M) :
    relFreqOffset f_c B M (M - 1) = B / (2 * f_c) := by
  have hM1 : 1 ≤ M := Nat.le_of_lt hM
  have hM_sub : (M : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    linarith
  rw [relFreqOffset_eq hf_c, Nat.cast_sub hM1, Nat.cast_one, div_mul_cancel₀ 2 hM_sub]
  ring

/-- Magnitude bound $|\epsilon_m| \le \frac{B}{2 f_c}$ across all sub-carriers $m < M$ when
$1 < M$, $0 \le B$, and $0 < f_c$. -/
theorem abs_relFreqOffset_le {f_c B : ℝ} {M m : ℕ} (hM : 1 < M) (hm : m < M)
    (hB : 0 ≤ B) (hf_c : 0 < f_c) :
    |relFreqOffset f_c B M m| ≤ B / (2 * f_c) := by
  rw [relFreqOffset_eq (ne_of_gt hf_c), abs_mul, abs_of_nonneg (by positivity)]
  have hM_pos : 0 < (M : ℝ) - 1 := by
    have : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    linarith
  have hm_le : (m : ℝ) ≤ (M : ℝ) - 1 := by
    have : m + 1 ≤ M := hm
    have : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast this
    linarith
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hfactor : |2 / ((M : ℝ) - 1) * (m : ℝ) - 1| ≤ 1 := by
    rw [abs_le]
    have h1 : 0 ≤ 2 / ((M : ℝ) - 1) * (m : ℝ) := by positivity
    have h2 : 2 / ((M : ℝ) - 1) * (m : ℝ) ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
      linarith
    constructor <;> linarith
  calc (B / (2 * f_c)) * |2 / ((M : ℝ) - 1) * (m : ℝ) - 1|
      ≤ (B / (2 * f_c)) * 1 := mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = B / (2 * f_c) := mul_one _

/-- Euclidean distance
$r^{(n)} = \sqrt{r^2 + (\delta_N^{(n)} d)^2 - 2 \delta_N^{(n)} d r \sin\theta}$
from the $n$-th base-station antenna at $(0, \delta_N^{(n)} d)$ to the receiver at polar
coordinates $(r, \theta)$. -/
noncomputable def antennaDist (r θ d : ℝ) (N n : ℕ) : ℝ :=
  Real.sqrt (r ^ 2 + (delta N n * d) ^ 2 - 2 * delta N n * d * r * Real.sin θ)

theorem antennaDist_def (r θ d : ℝ) (N n : ℕ) :
    antennaDist r θ d N n =
      Real.sqrt (r ^ 2 + (delta N n * d) ^ 2 - 2 * delta N n * d * r * Real.sin θ) := by rfl

/-- Equivalence of the polar distance formula for $r^{(n)}$ with the Cartesian Euclidean distance
$\sqrt{x^2 + (y - \delta_N^{(n)} d)^2}$ where $x = r \cos\theta$ and $y = r \sin\theta$. -/
theorem antennaDist_eq_cartesian (r θ d : ℝ) (N n : ℕ) :
    antennaDist r θ d N n =
      Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ - delta N n * d) ^ 2) := by
  unfold antennaDist
  congr 1
  have h := Real.cos_sq_add_sin_sq θ
  calc r ^ 2 + (delta N n * d) ^ 2 - 2 * delta N n * d * r * Real.sin θ
      = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + (delta N n * d) ^ 2 -
          2 * delta N n * d * r * Real.sin θ := by rw [h, mul_one]
    _ = (r * Real.cos θ) ^ 2 + (r * Real.sin θ - delta N n * d) ^ 2 := by ring

theorem antennaDist_nonneg (r θ d : ℝ) (N n : ℕ) : 0 ≤ antennaDist r θ d N n :=
  Real.sqrt_nonneg _

theorem antennaDist_pos {r θ : ℝ} (d : ℝ) (N n : ℕ) (hx : 0 < r * Real.cos θ) :
    0 < antennaDist r θ d N n := by
  rw [antennaDist_eq_cartesian]
  apply Real.sqrt_pos_of_pos
  have : 0 < (r * Real.cos θ) ^ 2 := sq_pos_of_pos hx
  have : 0 ≤ (r * Real.sin θ - delta N n * d) ^ 2 := sq_nonneg _
  linarith

/-- First-order planar-wave far-field distance approximation
$r^{(n)} \approx r - \delta_N^{(n)} d \sin\theta$. -/
noncomputable def farFieldDist (r θ d : ℝ) (N n : ℕ) : ℝ :=
  r - delta N n * d * Real.sin θ

theorem farFieldDist_def (r θ d : ℝ) (N n : ℕ) :
    farFieldDist r θ d N n = r - delta N n * d * Real.sin θ := by rfl

/-- Near-field spherical-wave array response vector $\mathbf{a}(r, \theta, f_m) \in \mathbb{C}^N$
with $n$-th entry $\frac{1}{\sqrt{N}} e^{-j k_m r^{(n)}}$. -/
noncomputable def nearFieldResponse (N : ℕ) (r θ d k_m : ℝ) : Fin N → ℂ :=
  fun n ↦ ((1 / Real.sqrt N : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((k_m * antennaDist r θ d N n : ℝ) : ℂ))

@[simp, grind =]
theorem nearFieldResponse_apply (N : ℕ) (r θ d k_m : ℝ) (n : Fin N) :
    nearFieldResponse N r θ d k_m n =
      ((1 / Real.sqrt N : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((k_m * antennaDist r θ d N n : ℝ) : ℂ)) := by rfl

/-- Line-of-sight near-field wideband channel vector
$\mathbf{h}(r, \theta, f_m) = g_m \sqrt{N} \mathbf{a}(r, \theta, f_m) \in \mathbb{C}^N$. -/
noncomputable def nearFieldChannel (N : ℕ) (g_m : ℂ) (r θ d k_m : ℝ) : Fin N → ℂ :=
  fun n ↦ g_m * (Real.sqrt N : ℂ) * nearFieldResponse N r θ d k_m n

theorem nearFieldChannel_def (N : ℕ) (g_m : ℂ) (r θ d k_m : ℝ) (n : Fin N) :
    nearFieldChannel N g_m r θ d k_m n =
      g_m * (Real.sqrt N : ℂ) * nearFieldResponse N r θ d k_m n := by rfl

/-- Explicit entry formula $[\mathbf{h}(r, \theta, f_m)]_n = g_m e^{-j k_m r^{(n)}}$ for $0 < N$. -/
@[simp, grind =]
theorem nearFieldChannel_apply {N : ℕ} (hN : 0 < N) (g_m : ℂ) (r θ d k_m : ℝ) (n : Fin N) :
    nearFieldChannel N g_m r θ d k_m n =
      g_m * Complex.exp (-Complex.I * ((k_m * antennaDist r θ d N n : ℝ) : ℂ)) := by
  unfold nearFieldChannel nearFieldResponse
  have hsqrt : (Real.sqrt N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN)
  have hcancel : (Real.sqrt N : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_one_div_cancel hsqrt, Complex.ofReal_one]
  calc g_m * (Real.sqrt N : ℂ) *
        (((1 / Real.sqrt N : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((k_m * antennaDist r θ d N n : ℝ) : ℂ)))
      = g_m * ((Real.sqrt N : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((k_m * antennaDist r θ d N n : ℝ) : ℂ)) := by ring
    _ = g_m * Complex.exp (-Complex.I * ((k_m * antennaDist r θ d N n : ℝ) : ℂ)) := by
          rw [hcancel, mul_one]

/-- Narrowband phase-shifter near-field beamforming vector
$[\mathbf{w}(r, \theta)]_n = [\mathbf{a}(r, \theta, f_c)]_n^*$ matched to the center frequency. -/
noncomputable def narrowbandBeamformer (N : ℕ) (r θ d k_c : ℝ) : Fin N → ℂ :=
  fun n ↦ star (nearFieldResponse N r θ d k_c n)

theorem narrowbandBeamformer_def (N : ℕ) (r θ d k_c : ℝ) (n : Fin N) :
    narrowbandBeamformer N r θ d k_c n = star (nearFieldResponse N r θ d k_c n) := by rfl

/-- Explicit entry formula $[\mathbf{w}(r, \theta)]_n = \frac{1}{\sqrt{N}} e^{j k_c r^{(n)}}$. -/
@[simp, grind =]
theorem narrowbandBeamformer_apply (N : ℕ) (r θ d k_c : ℝ) (n : Fin N) :
    narrowbandBeamformer N r θ d k_c n =
      ((1 / Real.sqrt N : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((k_c * antennaDist r θ d N n : ℝ) : ℂ)) := by
  unfold narrowbandBeamformer nearFieldResponse
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  simp [map_mul, map_neg]

/-- Far-field beamforming vector
$[\mathbf{w}^{\mathrm{far}}(\theta)]_n = \frac{1}{\sqrt{N}} e^{-j k_c \delta_N^{(n)} d \sin\theta}$
under the planar-wave assumption. -/
noncomputable def farFieldBeamformer (N : ℕ) (θ d k_c : ℝ) : Fin N → ℂ :=
  fun n ↦ ((1 / Real.sqrt N : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((k_c * delta N n * d * Real.sin θ : ℝ) : ℂ))

@[simp, grind =]
theorem farFieldBeamformer_apply (N : ℕ) (θ d k_c : ℝ) (n : Fin N) :
    farFieldBeamformer N θ d k_c n =
      ((1 / Real.sqrt N : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((k_c * delta N n * d * Real.sin θ : ℝ) : ℂ)) := by rfl

/-- Rayleigh distance $R = \frac{2 D^2}{\lambda_c}$ separating the near-field and far-field
regions for an array of aperture $D$ at carrier wavelength $\lambda_c$. -/
noncomputable def rayleighDistance (D lam_c : ℝ) : ℝ :=
  2 * D ^ 2 / lam_c

theorem rayleighDistance_def (D lam_c : ℝ) : rayleighDistance D lam_c = 2 * D ^ 2 / lam_c := by rfl

/-- For an $N$-element half-wavelength uniform linear array with approximate aperture
$D = N d = \frac{N \lambda_c}{2}$, the Rayleigh distance equals $\frac{1}{2} N^2 \lambda_c$. -/
theorem rayleighDistance_approxAperture (N : ℕ) {lam_c : ℝ} (hlam : lam_c ≠ 0) :
    rayleighDistance (approxAperture N (antennaSpacing lam_c)) lam_c =
      (1 / 2 : ℝ) * (N : ℝ) ^ 2 * lam_c := by
  unfold rayleighDistance approxAperture antennaSpacing
  field_simp

/-- Normalized near-field beamforming gain
$G(\hat{r}, \hat{\theta}, r, \theta, f_m) =
|\mathbf{a}(\hat{r}, \hat{\theta}, f_m) \mathbf{w}(r, \theta)|$
at frequency $f_m$ and spatial location $(\hat{r}, \hat{\theta})$. -/
noncomputable def nearFieldGain (N : ℕ) (r_hat θ_hat r θ d k_m k_c : ℝ) : ℝ :=
  ‖∑ n : Fin N, nearFieldResponse N r_hat θ_hat d k_m n * narrowbandBeamformer N r θ d k_c n‖

theorem nearFieldGain_def (N : ℕ) (r_hat θ_hat r θ d k_m k_c : ℝ) :
    nearFieldGain N r_hat θ_hat r θ d k_m k_c =
      ‖∑ n : Fin N,
        nearFieldResponse N r_hat θ_hat d k_m n * narrowbandBeamformer N r θ d k_c n‖ := by rfl

/-- Phased-sum formula for the normalized near-field beamforming gain:
$G(\hat{r}, \hat{\theta}, r, \theta, f_m) =
\frac{1}{N} \left|\sum_{n=0}^{N-1} e^{-j(k_m \hat{r}^{(n)} - k_c r^{(n)})}\right|$. -/
theorem nearFieldGain_eq {N : ℕ} (hN : 0 < N) (r_hat θ_hat r θ d k_m k_c : ℝ) :
    nearFieldGain N r_hat θ_hat r θ d k_m k_c =
      (N : ℝ)⁻¹ *
        ‖∑ n : Fin N,
          Complex.exp (-Complex.I *
            ((k_m * antennaDist r_hat θ_hat d N n - k_c * antennaDist r θ d N n : ℝ) : ℂ))‖ := by
  unfold nearFieldGain
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrt_sq : (1 / Real.sqrt N : ℝ) * (1 / Real.sqrt N : ℝ) = (N : ℝ)⁻¹ := by
    rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hN_nonneg, one_div]
  have hterm :
      ∀ n : Fin N,
        nearFieldResponse N r_hat θ_hat d k_m n * narrowbandBeamformer N r θ d k_c n =
          (((N : ℝ)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-Complex.I *
              ((k_m * antennaDist r_hat θ_hat d N n - k_c * antennaDist r θ d N n : ℝ) : ℂ)) := by
    intro n
    rw [nearFieldResponse_apply, narrowbandBeamformer_apply]
    have hmul :
        (((1 / Real.sqrt N : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((k_m * antennaDist r_hat θ_hat d N n : ℝ) : ℂ))) *
          (((1 / Real.sqrt N : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((k_c * antennaDist r θ d N n : ℝ) : ℂ))) =
          (((1 / Real.sqrt N : ℝ) * (1 / Real.sqrt N : ℝ) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * ((k_m * antennaDist r_hat θ_hat d N n : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((k_c * antennaDist r θ d N n : ℝ) : ℂ))) := by
      push_cast
      ring
    rw [hmul, hsqrt_sq, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [Finset.sum_congr rfl fun n _ ↦ hterm n, ← Finset.mul_sum, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hN_pos))]

private theorem norm_cexp_neg_I_mul_real (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  have : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- The normalized near-field beamforming gain never exceeds $1$:
$G(\hat{r}, \hat{\theta}, r, \theta, f_m) \le 1$. -/
theorem nearFieldGain_le_one {N : ℕ} (hN : 0 < N) (r_hat θ_hat r θ d k_m k_c : ℝ) :
    nearFieldGain N r_hat θ_hat r θ d k_m k_c ≤ 1 := by
  rw [nearFieldGain_eq hN]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hnorm_sum :
      ‖∑ n : Fin N,
        Complex.exp (-Complex.I *
          ((k_m * antennaDist r_hat θ_hat d N n - k_c * antennaDist r θ d N n : ℝ) : ℂ))‖ ≤
        (N : ℝ) := by
    calc ‖∑ n : Fin N,
          Complex.exp (-Complex.I *
            ((k_m * antennaDist r_hat θ_hat d N n - k_c * antennaDist r θ d N n : ℝ) : ℂ))‖
        ≤ ∑ n : Fin N,
            ‖Complex.exp (-Complex.I *
              ((k_m * antennaDist r_hat θ_hat d N n - k_c * antennaDist r θ d N n : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ _n : Fin N, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          exact norm_cexp_neg_I_mul_real _
      _ = (N : ℝ) := by simp
  calc (N : ℝ)⁻¹ *
        ‖∑ n : Fin N,
          Complex.exp (-Complex.I *
            ((k_m * antennaDist r_hat θ_hat d N n - k_c * antennaDist r θ d N n : ℝ) : ℂ))‖
      ≤ (N : ℝ)⁻¹ * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr (le_of_lt hN_pos))
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hN_pos)

/-- At the center frequency $k_m = k_c$ and target location $(\hat{r}, \hat{\theta}) = (r, \theta)$,
the near-field beamforming gain achieves its maximum value $1$. -/
@[simp, grind =]
theorem nearFieldGain_self {N : ℕ} (hN : 0 < N) (r θ d k_c : ℝ) :
    nearFieldGain N r θ r θ d k_c k_c = 1 := by
  rw [nearFieldGain_eq hN]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum :
      ∑ n : Fin N,
        Complex.exp (-Complex.I *
          ((k_c * antennaDist r θ d N n - k_c * antennaDist r θ d N n : ℝ) : ℂ)) =
        (N : ℂ) := by
    simp
  rw [hsum, Complex.norm_natCast, inv_mul_cancel₀ (ne_of_gt hN_pos)]

/-! ### Section III-A: Piecewise-Far-Field Channel Model -/

/-- Sub-array index offset decomposition: when an array of $N = K P$ antennas is partitioned into
$K$ sub-arrays of $P$ antennas each, the global centered offset of the $p$-th antenna in the
$k$-th sub-array decomposes as $\delta_{KP}^{(kP + p)} = \delta_K^{(k)} P + \delta_P^{(p)}$. -/
theorem delta_subarray_decomp (K P k p : ℕ) :
    delta (K * P) (k * P + p) = delta K k * (P : ℝ) + delta P p := by
  unfold delta
  push_cast
  ring

/-- Distance $r_k = \sqrt{r^2 + (\delta_K^{(k)} P d)^2 - 2 \delta_K^{(k)} P d r \sin\theta}$
from the center of the $k$-th sub-array at $(0, \delta_K^{(k)} P d)$ to the user at
$(r, \theta)$. -/
noncomputable def subarrayDist (r θ d : ℝ) (K P k : ℕ) : ℝ :=
  Real.sqrt
    (r ^ 2 + (delta K k * (P : ℝ) * d) ^ 2 - 2 * delta K k * (P : ℝ) * d * r * Real.sin θ)

theorem subarrayDist_def (r θ d : ℝ) (K P k : ℕ) :
    subarrayDist r θ d K P k =
      Real.sqrt
        (r ^ 2 + (delta K k * (P : ℝ) * d) ^ 2 -
          2 * delta K k * (P : ℝ) * d * r * Real.sin θ) := by rfl

theorem subarrayDist_eq_antennaDist (r θ d : ℝ) (K P k : ℕ) :
    subarrayDist r θ d K P k = antennaDist r θ ((P : ℝ) * d) K k := by
  unfold subarrayDist antennaDist
  congr 1
  ring

/-- Equivalence of the polar formula for the sub-array center distance $r_k$ with the Cartesian
Euclidean distance $\sqrt{(r \cos\theta)^2 + (r \sin\theta - \delta_K^{(k)} P d)^2}$. -/
theorem subarrayDist_eq_cartesian (r θ d : ℝ) (K P k : ℕ) :
    subarrayDist r θ d K P k =
      Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ - delta K k * (P : ℝ) * d) ^ 2) := by
  rw [subarrayDist_eq_antennaDist, antennaDist_eq_cartesian]
  congr 1
  ring

theorem subarrayDist_nonneg (r θ d : ℝ) (K P k : ℕ) : 0 ≤ subarrayDist r θ d K P k :=
  Real.sqrt_nonneg _

theorem subarrayDist_pos {r θ : ℝ} (d : ℝ) (K P k : ℕ) (hx : 0 < r * Real.cos θ) :
    0 < subarrayDist r θ d K P k := by
  rw [subarrayDist_eq_antennaDist]
  exact antennaDist_pos ((P : ℝ) * d) K k hx

/-- Sine of the angle $\theta_k$ from the $k$-th sub-array center to the user:
$\sin\theta_k = \frac{r \sin\theta - \delta_K^{(k)} P d}{r_k}$. -/
noncomputable def subarraySinTheta (r θ d : ℝ) (K P k : ℕ) : ℝ :=
  (r * Real.sin θ - delta K k * (P : ℝ) * d) / subarrayDist r θ d K P k

theorem subarraySinTheta_def (r θ d : ℝ) (K P k : ℕ) :
    subarraySinTheta r θ d K P k =
      (r * Real.sin θ - delta K k * (P : ℝ) * d) / subarrayDist r θ d K P k := by rfl

/-- Geometric bound $|\sin\theta_k| \le 1$ on the sub-array direction sine. -/
theorem abs_subarraySinTheta_le_one (r θ d : ℝ) (K P k : ℕ) :
    |subarraySinTheta r θ d K P k| ≤ 1 := by
  unfold subarraySinTheta
  by_cases hr : subarrayDist r θ d K P k = 0
  · rw [hr, div_zero, abs_zero]
    exact zero_le_one
  · have hr_pos : 0 < subarrayDist r θ d K P k :=
      lt_of_le_of_ne (subarrayDist_nonneg r θ d K P k) (Ne.symm hr)
    rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos, one_mul, subarrayDist_eq_cartesian]
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have : 0 ≤ (r * Real.cos θ) ^ 2 := sq_nonneg _
    linarith

/-- Distance $r_k^{(p)} = \sqrt{r_k^2 + (\delta_P^{(p)} d)^2 - 2 \delta_P^{(p)} d r_k \sin\theta_k}$
from the $p$-th antenna of the $k$-th sub-array to the user, expressed relative to the $k$-th
sub-array center $(r_k, \theta_k)$. -/
noncomputable def subarrayAntennaDist (r θ d : ℝ) (K P k p : ℕ) : ℝ :=
  Real.sqrt
    (subarrayDist r θ d K P k ^ 2 + (delta P p * d) ^ 2 -
      2 * delta P p * d * subarrayDist r θ d K P k * subarraySinTheta r θ d K P k)

theorem subarrayAntennaDist_def (r θ d : ℝ) (K P k p : ℕ) :
    subarrayAntennaDist r θ d K P k p =
      Real.sqrt
        (subarrayDist r θ d K P k ^ 2 + (delta P p * d) ^ 2 -
          2 * delta P p * d * subarrayDist r θ d K P k * subarraySinTheta r θ d K P k) := by rfl

/-- Exact geometric identity $r_k^{(p)} = r^{(kP + p)}$ relating the sub-array spherical distance
representation to the global antenna distance in an array of $N = K P$ elements. -/
theorem subarrayAntennaDist_eq_antennaDist {r θ d : ℝ} {K P k : ℕ} (p : ℕ)
    (hr : 0 < subarrayDist r θ d K P k) :
    subarrayAntennaDist r θ d K P k p = antennaDist r θ d (K * P) (k * P + p) := by
  unfold subarrayAntennaDist subarraySinTheta
  have hr_ne : subarrayDist r θ d K P k ≠ 0 := ne_of_gt hr
  have hsq :
      subarrayDist r θ d K P k ^ 2 =
        (r * Real.cos θ) ^ 2 + (r * Real.sin θ - delta K k * (P : ℝ) * d) ^ 2 := by
    rw [subarrayDist_eq_cartesian, Real.sq_sqrt]
    positivity
  have hcancel :
      2 * delta P p * d * subarrayDist r θ d K P k *
          ((r * Real.sin θ - delta K k * (P : ℝ) * d) / subarrayDist r θ d K P k) =
        2 * delta P p * d * (r * Real.sin θ - delta K k * (P : ℝ) * d) := by
    field_simp
  rw [hcancel, hsq, antennaDist_eq_cartesian, delta_subarray_decomp]
  congr 1
  ring

/-- Piecewise-linear (local far-field) approximation
$r_k^{(p)} \approx r_k - \delta_P^{(p)} d \sin\theta_k$ within the $k$-th sub-array. -/
noncomputable def piecewiseLinearDist (r θ d : ℝ) (K P k p : ℕ) : ℝ :=
  subarrayDist r θ d K P k - delta P p * d * subarraySinTheta r θ d K P k

theorem piecewiseLinearDist_def (r θ d : ℝ) (K P k p : ℕ) :
    piecewiseLinearDist r θ d K P k p =
      subarrayDist r θ d K P k - delta P p * d * subarraySinTheta r θ d K P k := by rfl

/-- Piecewise-far-field sub-channel vector $\tilde{\mathbf{h}}_m^{(k)} \in \mathbb{C}^P$ of the
$k$-th sub-array, with $p$-th entry $e^{-j k_m r_k} e^{j k_m \delta_P^{(p)} d \sin\theta_k}$. -/
noncomputable def piecewiseFarFieldSubchannel (r θ d k_m : ℝ) (K P k : ℕ) : Fin P → ℂ :=
  fun p ↦
    Complex.exp (-Complex.I * ((k_m * subarrayDist r θ d K P k : ℝ) : ℂ)) *
      Complex.exp
        (Complex.I * ((k_m * delta P p * d * subarraySinTheta r θ d K P k : ℝ) : ℂ))

@[simp, grind =]
theorem piecewiseFarFieldSubchannel_apply (r θ d k_m : ℝ) (K P k : ℕ) (p : Fin P) :
    piecewiseFarFieldSubchannel r θ d k_m K P k p =
      Complex.exp (-Complex.I * ((k_m * subarrayDist r θ d K P k : ℝ) : ℂ)) *
        Complex.exp
          (Complex.I * ((k_m * delta P p * d * subarraySinTheta r θ d K P k : ℝ) : ℂ)) := by rfl

/-- The product of the inter-array and intra-array phase factors in
`piecewiseFarFieldSubchannel` equals $e^{-j k_m (r_k - \delta_P^{(p)} d \sin\theta_k)}$. -/
theorem piecewiseFarFieldSubchannel_eq_exp_piecewiseLinearDist
    (r θ d k_m : ℝ) (K P k : ℕ) (p : Fin P) :
    piecewiseFarFieldSubchannel r θ d k_m K P k p =
      Complex.exp (-Complex.I * ((k_m * piecewiseLinearDist r θ d K P k p : ℝ) : ℂ)) := by
  rw [piecewiseFarFieldSubchannel_apply, ← Complex.exp_add, piecewiseLinearDist_def]
  congr 1
  push_cast
  ring

/-- Normalized-frequency representation of the piecewise-far-field sub-channel:
for half-wavelength spacing $d = \frac{c}{2 f_c}$, wavenumber $k_m = \frac{2\pi f_m}{c}$, and
frequency ratio $\eta_m = \frac{f_m}{f_c}$,
$[\tilde{\mathbf{h}}_m^{(k)}]_p = e^{-j k_m r_k} e^{j \pi \eta_m \delta_P^{(p)} \sin\theta_k}$. -/
theorem piecewiseFarFieldSubchannel_eq_eta (r θ c f_c f_m : ℝ) (K P k : ℕ) (p : Fin P)
    (hc : c ≠ 0) (hf_c : f_c ≠ 0) :
    piecewiseFarFieldSubchannel r θ (c / (2 * f_c)) (wavenumber c f_m) K P k p =
      Complex.exp
          (-Complex.I *
            ((wavenumber c f_m * subarrayDist r θ (c / (2 * f_c)) K P k : ℝ) : ℂ)) *
        Complex.exp
          (Complex.I *
            ((Real.pi * (f_m / f_c) * delta P p *
              subarraySinTheta r θ (c / (2 * f_c)) K P k : ℝ) : ℂ)) := by
  rw [piecewiseFarFieldSubchannel_apply]
  congr 2
  unfold wavenumber
  have hphase :
      2 * Real.pi * f_m / c * delta P p * (c / (2 * f_c)) *
          subarraySinTheta r θ (c / (2 * f_c)) K P k =
        Real.pi * (f_m / f_c) * delta P p * subarraySinTheta r θ (c / (2 * f_c)) K P k := by
    field_simp
  rw [hphase]

/-- Full piecewise-far-field channel $\tilde{\mathbf{h}}(f_m)$ across all $K$ sub-arrays of
$P$ antennas each, indexed by `(k, p) : Fin K × Fin P`. -/
noncomputable def piecewiseFarFieldChannel (g_m : ℂ) (r θ d k_m : ℝ) (K P : ℕ) :
    Fin K × Fin P → ℂ :=
  fun kp ↦ g_m * piecewiseFarFieldSubchannel r θ d k_m K P kp.1 kp.2

@[simp, grind =]
theorem piecewiseFarFieldChannel_apply (g_m : ℂ) (r θ d k_m : ℝ) (K P : ℕ) (kp : Fin K × Fin P) :
    piecewiseFarFieldChannel g_m r θ d k_m K P kp =
      g_m * piecewiseFarFieldSubchannel r θ d k_m K P kp.1 kp.2 := by rfl

/-! ### Boundary Specializations of the Piecewise-Far-Field Model ($P = 1$ and $K = 1$) -/

/-- When $P = 1$ (each antenna forms its own 1-element sub-array, $K = N$), the sub-array center
distance $r_k$ coincides with the exact spherical antenna distance $r^{(k)}$. -/
@[simp, grind =]
theorem subarrayDist_one_right (r θ d : ℝ) (K k : ℕ) :
    subarrayDist r θ d K 1 k = antennaDist r θ d K k := by
  rw [subarrayDist_eq_antennaDist, Nat.cast_one, one_mul]

/-- When $P = 1$, the piecewise-linear distance approximation reduces to the exact spherical
antenna distance $r^{(k)}$. -/
@[simp, grind =]
theorem piecewiseLinearDist_one_right (r θ d : ℝ) (K k : ℕ) :
    piecewiseLinearDist r θ d K 1 k 0 = antennaDist r θ d K k := by
  simp [piecewiseLinearDist]

/-- When $P = 1$, the piecewise-far-field sub-channel entry coincides with the exact near-field
spherical phase factor $e^{-j k_m r^{(k)}}$. -/
@[grind =]
theorem piecewiseFarFieldSubchannel_one_right (r θ d k_m : ℝ) (K k : ℕ) :
    piecewiseFarFieldSubchannel r θ d k_m K 1 k 0 =
      Complex.exp (-Complex.I * ((k_m * antennaDist r θ d K k : ℝ) : ℂ)) := by
  simp [piecewiseFarFieldSubchannel]

/-- When $K = 1$ (a single sub-array covering all $P = N$ antennas) and $0 \le r$, the sub-array
center distance is $r_0 = r$. -/
@[simp, grind =]
theorem subarrayDist_one_left {r : ℝ} (θ d : ℝ) (P : ℕ) (hr : 0 ≤ r) :
    subarrayDist r θ d 1 P 0 = r := by
  simp [subarrayDist, Real.sqrt_sq hr]

/-- When $K = 1$ and $0 < r$, the sub-array direction sine is $\sin\theta_0 = \sin\theta$. -/
@[simp, grind =]
theorem subarraySinTheta_one_left {r : ℝ} (θ d : ℝ) (P : ℕ) (hr : 0 < r) :
    subarraySinTheta r θ d 1 P 0 = Real.sin θ := by
  unfold subarraySinTheta
  rw [subarrayDist_one_left θ d P (le_of_lt hr), delta_one_zero]
  simp [ne_of_gt hr]

/-- When $K = 1$ and $0 < r$, the piecewise-linear distance reduces to the global planar-wave
far-field distance $r - \delta_P^{(p)} d \sin\theta$. -/
@[simp, grind =]
theorem piecewiseLinearDist_one_left {r : ℝ} (θ d : ℝ) (P p : ℕ) (hr : 0 < r) :
    piecewiseLinearDist r θ d 1 P 0 p = farFieldDist r θ d P p := by
  unfold piecewiseLinearDist farFieldDist
  rw [subarrayDist_one_left θ d P (le_of_lt hr), subarraySinTheta_one_left θ d P hr]

end Papers.arxiv_2109_10054
