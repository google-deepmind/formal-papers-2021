module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Lal Bera, Sergi Julià-Farré, Maciej
   Lewenstein, Manabendra Nath Bera, "Quantum Heat Engines with Carnot Efficiency at Maximum
   Power", arXiv:2106.01193 (v3), https://arxiv.org/abs/2106.01193, DOI:
   https://doi.org/10.1103/PhysRevResearch.4.013157. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Cavity Intensity-Dependence Engineering and Three-Level Raman Reduction

This module formalizes the cavity quantum-electrodynamics realization of intensity-dependent
couplings and the three-level $\Lambda$-system reduction to an effective two-level Raman
interaction for `arXiv:2106.01193v3` under standard Lean axioms.

## Main declarations

- **Quadratures & RWA**: `oscillatorLength`, `quadratureX`, `quadratureP`,
  `harmonicOscillator_quadrature_eq`, `fockDiagonalPotential`, `harmonicFrameUnitary`,
  `cavityRotatingPicture`, and `tendsto_cesaro_cavityRotatingPicture`.
- **Parity, Jaynes–Cummings RWA & MC design cost**: `fockParity`, `odd_mode_diag_eq_zero`,
  `atomCavityCoupling`, `jcResonantRWA_atomCavityCoupling`, `designCost`, `greedyDesignSeq`,
  `greedyDesignCostSeq`, and `tendsto_greedyDesignCostSeq`.
- **Three-level $\Lambda$ reduction & adiabatic elimination**: `susskindTheta`,
  `lambdaInteractionHI`, `lambdaRefUnitary_conj_eq_lambdaInteractionHI`, `lambdaBlockMatrix`,
  `lambdaInteractionHI_lambdaBlockEmbed`, `adiabaticGamma`, `ramanUncompEffRepaired`,
  `ramanEffRepaired`, `ramanUncompEffRepaired_active_block_eq`, and literal counterparts.

## Source correspondence

`QuantSup_PowerEff_PRR_V22.tex` (`arXiv:2106.01193v3`):
- Appendix D: harmonic oscillator quadratures, rotating-wave projection, odd-mode parity selection
  rule, Jaynes–Cummings intensity-dependent interaction, and greedy Monte Carlo cost convergence.
- Appendix E & Section IV (line 278): rotating-frame interaction picture under $\omega_1 = \omega_2
  + E_2$, exact $(n, m)$-independent $3 \times 3$ Raman block reduction, adiabatic elimination,
  and state-selective Stark-shift compensation.

## Formalization Notes

In Section IV (lines 269–270, 276) and Appendix E (lines 433–453, 462–477), the dipole terms
factor $\theta_k(N_k)$ outside $(a_k \sigma_{3k} + \mathrm{h.c.})$ (breaking Hermiticity), the
bath-only Stark profile $f_k(N_k) = (g_k^2 / \Delta) \theta_k^2(N_k)$ fails to cancel
level-dependent shifts, and $\sigma_{12}, \sigma_{21}$ are transposed; repaired and literal
operators are contrasted here and disproved in `ErrataCounterexamples`.
-/

public section

open scoped Matrix Kronecker
open Filter Topology

namespace Papers.arxiv_2106_01193

/-! ### Harmonic Oscillator Quadratures and Rotating-Wave Cavity Projection -/

/-- Zero-point harmonic oscillator length scale $x_0 = \sqrt{\hbar / (m \omega)}$. -/
noncomputable def oscillatorLength (ħ m ω : ℝ) : ℝ := Real.sqrt (ħ / (m * ω))
/-- Definitional formula for `oscillatorLength`. -/
theorem oscillatorLength_def (ħ m ω : ℝ) :
    oscillatorLength ħ m ω = Real.sqrt (ħ / (m * ω)) := by rfl
/-- Strictly positive parameters yield a strictly positive `oscillatorLength`. -/
theorem oscillatorLength_pos {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    0 < oscillatorLength ħ m ω := by
  rw [oscillatorLength_def]; exact Real.sqrt_pos.mpr (div_pos hħ (mul_pos hm hω))
/-- Squared oscillator length equals $\hbar / (m \omega)$ for $\hbar \ge 0$ and $m, \omega > 0$. -/
theorem oscillatorLength_sq {ħ m ω : ℝ} (hħ : 0 ≤ ħ) (hm : 0 < m) (hω : 0 < ω) :
    oscillatorLength ħ m ω ^ 2 = ħ / (m * ω) := by
  rw [oscillatorLength_def]; exact Real.sq_sqrt (div_nonneg hħ (le_of_lt (mul_pos hm hω)))

section Quadratures
variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]

/-- Position quadrature $x = (x_0 / \sqrt{2})(a^\dagger + a)$. -/
noncomputable def quadratureX (ħ m ω : ℝ) (a : R) : R :=
  ((oscillatorLength ħ m ω / Real.sqrt 2 : ℝ) : ℂ) • (star a + a)
/-- Definitional expansion of `quadratureX`. -/
theorem quadratureX_def (ħ m ω : ℝ) (a : R) :
    quadratureX ħ m ω a =
      ((oscillatorLength ħ m ω / Real.sqrt 2 : ℝ) : ℂ) • (star a + a) := by rfl

/-- Momentum quadrature $p = i \sqrt{m \hbar \omega / 2}\,(a^\dagger - a)$. -/
noncomputable def quadratureP (ħ m ω : ℝ) (a : R) : R :=
  (Complex.I * (Real.sqrt (m * ħ * ω / 2) : ℂ)) • (star a - a)
/-- Definitional expansion of `quadratureP`. -/
theorem quadratureP_def (ħ m ω : ℝ) (a : R) :
    quadratureP ħ m ω a =
      (Complex.I * (Real.sqrt (m * ħ * ω / 2) : ℂ)) • (star a - a) := by rfl

/-- Dimensionless position quadrature identity $x / x_0 = (a^\dagger + a) / \sqrt{2}$. -/
theorem quadratureX_div_oscillatorLength {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    (a : R) :
    ((oscillatorLength ħ m ω : ℂ)⁻¹) • quadratureX ħ m ω a =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (star a + a) := by
  have hxC : (oscillatorLength ħ m ω : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (oscillatorLength_pos hħ hm hω))
  rw [quadratureX_def, smul_smul]; congr 1; push_cast; field_simp [hxC]

/-- Canonical position-momentum commutator $[x, p] = i \hbar$ from $[a, a^\dagger] = 1$. -/
theorem commutator_quadratureX_quadratureP {ħ m ω : ℝ} (hħ : 0 ≤ ħ) (hm : 0 < m) (hω : 0 < ω)
    {a : R} (hccr : a * star a - star a * a = 1) :
    quadratureX ħ m ω a * quadratureP ħ m ω a - quadratureP ħ m ω a * quadratureX ħ m ω a =
      (Complex.I * (ħ : ℂ)) • (1 : R) := by
  have hprod : (oscillatorLength ħ m ω / Real.sqrt 2) * Real.sqrt (m * ħ * ω / 2) = ħ / 2 := by
    rw [oscillatorLength_def, div_mul_eq_mul_div,
      ← Real.sqrt_mul (div_nonneg hħ (le_of_lt (mul_pos hm hω)))]
    have harg : ħ / (m * ω) * (m * ħ * ω / 2) = (ħ / Real.sqrt 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp [ne_of_gt hm, ne_of_gt hω]
    rw [harg, Real.sqrt_sq (div_nonneg hħ (Real.sqrt_nonneg 2)), div_div,
      Real.mul_self_sqrt (by norm_num)]
  have halg : (star a + a) * (star a - a) - (star a - a) * (star a + a) = (2 : ℂ) • (1 : R) := by
    have h1 : (star a + a) * (star a - a) - (star a - a) * (star a + a) =
        (2 : ℂ) • (a * star a - star a * a) := by rw [Algebra.smul_def, map_ofNat]; noncomm_ring
    rw [h1, hccr]
  rw [quadratureX_def, quadratureP_def, smul_mul_smul_comm, smul_mul_smul_comm,
    mul_comm (Complex.I * _), ← smul_sub, halg, smul_smul]
  congr 1
  have hc : ((oscillatorLength ħ m ω / Real.sqrt 2 : ℝ) : ℂ) *
      (Complex.I * (Real.sqrt (m * ħ * ω / 2) : ℂ)) * 2 =
      Complex.I * (((oscillatorLength ħ m ω / Real.sqrt 2) *
        Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ) * 2 := by push_cast; ring
  rw [hc, hprod]; push_cast; ring

/-- Normal-ordered harmonic Hamiltonian identity
$\frac{p^2}{2m} + \frac{m \omega^2 x^2}{2} = \hbar \omega a^\dagger a +
\frac{\hbar \omega}{2} 1$. -/
theorem harmonicOscillator_quadrature_eq {ħ m ω : ℝ} (hħ : 0 ≤ ħ) (hm : 0 < m) (hω : 0 < ω)
    {a : R} (hccr : a * star a - star a * a = 1) :
    (((2 * m : ℝ)⁻¹ : ℂ) • (quadratureP ħ m ω a ^ 2)) +
        (((m * ω ^ 2 / 2 : ℝ) : ℂ) • (quadratureX ħ m ω a ^ 2)) =
      ((ħ * ω : ℝ) : ℂ) • (star a * a) + ((ħ * ω / 2 : ℝ) : ℂ) • (1 : R) := by
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hω0 : ω ≠ 0 := ne_of_gt hω
  have hp_sq : ((2 * m : ℝ)⁻¹ : ℂ) * (Complex.I * (Real.sqrt (m * ħ * ω / 2) : ℂ)) ^ 2 =
      -((ħ * ω / 4 : ℝ) : ℂ) := by
    have hs : Real.sqrt (m * ħ * ω / 2) ^ 2 = m * ħ * ω / 2 :=
      Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hm) hħ) (le_of_lt hω))
        (by norm_num))
    have hc : ((2 * m : ℝ)⁻¹ : ℂ) * (Complex.I * (Real.sqrt (m * ħ * ω / 2) : ℂ)) ^ 2 =
        -(((2 * m)⁻¹ * (Real.sqrt (m * ħ * ω / 2) ^ 2) : ℝ) : ℂ) := by push_cast; simp [mul_pow]
    rw [hc, hs]; congr 2; field_simp [hm0]; ring
  have hx_sq : ((m * ω ^ 2 / 2 : ℝ) : ℂ) * ((oscillatorLength ħ m ω / Real.sqrt 2 : ℝ) : ℂ) ^ 2 =
      ((ħ * ω / 4 : ℝ) : ℂ) := by
    have hs : (oscillatorLength ħ m ω / Real.sqrt 2) ^ 2 = ħ / (2 * m * ω) := by
      rw [div_pow, oscillatorLength_sq hħ hm hω, Real.sq_sqrt (by norm_num)]; field_simp [hm0, hω0]
    have hc : ((m * ω ^ 2 / 2 : ℝ) : ℂ) * ((oscillatorLength ħ m ω / Real.sqrt 2 : ℝ) : ℂ) ^ 2 =
        (((m * ω ^ 2 / 2) * (oscillatorLength ħ m ω / Real.sqrt 2) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, hs]; congr 1; field_simp [hm0, hω0]; ring
  have hdiff : (star a + a) ^ 2 - (star a - a) ^ 2 = (2 : ℂ) • ((2 : ℂ) • (star a * a) + 1) := by
    have h1 : (star a + a) ^ 2 - (star a - a) ^ 2 = (2 : ℂ) • (star a * a + a * star a) := by
      rw [Algebra.smul_def, map_ofNat]; noncomm_ring
    have h2 : star a * a + (star a * a + 1) = (2 : ℂ) • (star a * a) + 1 := by
      rw [Algebra.smul_def, map_ofNat]; noncomm_ring
    rw [h1, sub_eq_iff_eq_add'.mp hccr, h2]
  rw [quadratureP_def, quadratureX_def, smul_pow, smul_pow, smul_smul, smul_smul, hp_sq, hx_sq,
    neg_smul, neg_add_eq_sub, ← smul_sub, hdiff, smul_smul, smul_add, smul_smul]
  congr 1 <;> (congr 1; push_cast; ring)

end Quadratures

/-- Fock-diagonal rotating-wave projection $f(N) = \mathrm{diag}(\langle n | V | n \rangle)$. -/
def fockDiagonalPotential {K : ℕ} (V : Matrix (Fin K) (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun n ↦ V n n
/-- Definitional expansion of `fockDiagonalPotential`. -/
theorem fockDiagonalPotential_def {K : ℕ} (V : Matrix (Fin K) (Fin K) ℂ) :
    fockDiagonalPotential V = Matrix.diagonal fun n ↦ V n n := by rfl
/-- Entrywise evaluation of `fockDiagonalPotential`. -/
@[simp] theorem fockDiagonalPotential_apply {K : ℕ} (V : Matrix (Fin K) (Fin K) ℂ) (n m : Fin K) :
    fockDiagonalPotential V n m = if n = m then V n n else 0 := by
  rw [fockDiagonalPotential_def, Matrix.diagonal_apply]
/-- `fockDiagonalPotential` preserves Hermiticity. -/
theorem fockDiagonalPotential_isHermitian {K : ℕ} {V : Matrix (Fin K) (Fin K) ℂ}
    (hV : V.IsHermitian) : (fockDiagonalPotential V).IsHermitian := by
  ext n m; by_cases h : n = m
  · subst h; simp [Matrix.conjTranspose_apply, hV.apply n n]
  · simp [Matrix.conjTranspose_apply, h, Ne.symm h]

/-- Bare harmonic rotating-frame unitary $U_0(t) = \exp(i \omega t N_K)$ on $K$ Fock levels. -/
noncomputable def harmonicFrameUnitary (K : ℕ) (ω t : ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  NormedSpace.exp ((Complex.I * (ω : ℂ) * (t : ℂ)) • QuantumInformation.bosonNumber K)
/-- Definitional expansion of `harmonicFrameUnitary`. -/
theorem harmonicFrameUnitary_def (K : ℕ) (ω t : ℝ) :
    harmonicFrameUnitary K ω t =
      NormedSpace.exp ((Complex.I * (ω : ℂ) * (t : ℂ)) • QuantumInformation.bosonNumber K) := by
  rfl
/-- Diagonal matrix representation of `harmonicFrameUnitary`. -/
theorem harmonicFrameUnitary_eq_diagonal (K : ℕ) (ω t : ℝ) :
    harmonicFrameUnitary K ω t = Matrix.diagonal fun n : Fin K ↦
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ) * ((n : ℕ) : ℂ)) := by
  let v : Fin K → ℂ := fun n ↦ Complex.I * (ω : ℂ) * (t : ℂ) * ((n : ℕ) : ℂ)
  have hsmul : (Complex.I * (ω : ℂ) * (t : ℂ)) • QuantumInformation.bosonNumber K =
      Matrix.diagonal v := by
    rw [QuantumInformation.bosonNumber_eq_diagonal, ← Matrix.diagonal_smul]; rfl
  have hU : (Matrix.diagonal v).IsUpperTriangular :=
    fun i j hij ↦ Matrix.diagonal_apply_ne _ (ne_of_gt hij)
  rw [harmonicFrameUnitary_def, hsmul]; ext n m; by_cases h : n = m
  · subst h; rw [hU.exp_apply_diag n, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
      ← Complex.exp_eq_exp_ℂ]
  · rw [Matrix.exp_diagonal, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h]
/-- Entrywise evaluation of `harmonicFrameUnitary`. -/
@[simp] theorem harmonicFrameUnitary_apply (K : ℕ) (ω t : ℝ) (n m : Fin K) :
    harmonicFrameUnitary K ω t n m =
      if n = m then Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ) * ((n : ℕ) : ℂ)) else 0 := by
  rw [harmonicFrameUnitary_eq_diagonal, Matrix.diagonal_apply]

/-- Rotating-frame interaction picture operator $U_0(t) V U_0(t)^\dagger$. -/
noncomputable def cavityRotatingPicture {K : ℕ} (ω t : ℝ) (V : Matrix (Fin K) (Fin K) ℂ) :
    Matrix (Fin K) (Fin K) ℂ :=
  harmonicFrameUnitary K ω t * V * (harmonicFrameUnitary K ω t)ᴴ
/-- Definitional expansion of `cavityRotatingPicture`. -/
theorem cavityRotatingPicture_def {K : ℕ} (ω t : ℝ) (V : Matrix (Fin K) (Fin K) ℂ) :
    cavityRotatingPicture ω t V =
      harmonicFrameUnitary K ω t * V * (harmonicFrameUnitary K ω t)ᴴ := by rfl
/-- Exact oscillatory Fock matrix elements $(U_0(t) V U_0(t)^\dagger)_{n,m} =
e^{i \omega t (n - m)} V_{n,m}$. -/
@[simp] theorem cavityRotatingPicture_apply {K : ℕ} (ω t : ℝ) (V : Matrix (Fin K) (Fin K) ℂ)
    (n m : Fin K) :
    cavityRotatingPicture ω t V n m =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ) * (((n : ℕ) : ℂ) - ((m : ℕ) : ℂ))) * V n m := by
  have hconj : (harmonicFrameUnitary K ω t)ᴴ = Matrix.diagonal fun k : Fin K ↦
      Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ) * ((k : ℕ) : ℂ))) := by
    ext i j; rw [Matrix.conjTranspose_apply, harmonicFrameUnitary_apply]
    by_cases hij : j = i
    · subst hij; simp [← Complex.exp_conj]
    · simp [hij, Ne.symm hij]
  rw [cavityRotatingPicture_def, hconj, harmonicFrameUnitary_eq_diagonal, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  calc Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ) * ((n : ℕ) : ℂ)) * V n m *
        Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ) * ((m : ℕ) : ℂ)))
      = (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ) * ((n : ℕ) : ℂ)) *
          Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ) * ((m : ℕ) : ℂ)))) * V n m := by ring
    _ = _ := by rw [← Complex.exp_add]; congr 2; ring

private theorem tendsto_cesaro_oscillatory {α : ℝ} (hα : α ≠ 0) (c : ℂ) :
    Tendsto (fun T : ℝ ↦ (T⁻¹ : ℝ) • ∫ t in (0 : ℝ)..T,
      Complex.exp (Complex.I * (α : ℂ) * (t : ℂ)) * c) atTop (𝓝 0) := by
  have hc0 : Complex.I * (α : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hα)
  let prim : ℝ → ℂ := fun t ↦
    (Complex.exp (Complex.I * (α : ℂ) * (t : ℂ)) / (Complex.I * (α : ℂ))) * c
  have hderiv : ∀ t : ℝ, HasDerivAt prim (Complex.exp (Complex.I * (α : ℂ) * (t : ℂ)) * c) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (α : ℂ) * (s : ℂ)) (Complex.I * (α : ℂ)) t := by
      simpa [mul_one] using ((hasDerivAt_id t).ofReal_comp).const_mul (Complex.I * (α : ℂ))
    simpa [prim, hc0] using (h1.cexp.div_const (Complex.I * (α : ℂ))).mul_const c
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (t : ℂ)) * c) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      continuous_const
  have hint : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (α : ℂ) * (t : ℂ)) * c =
      prim T - prim 0 := fun T ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont.intervalIntegrable 0 T)
  have hne : ∀ t : ℝ, ‖Complex.exp (Complex.I * (α : ℂ) * (t : ℂ))‖ = 1 := fun t ↦ by
    have heq : Complex.I * (α : ℂ) * (t : ℂ) = ((α * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq]; exact Complex.norm_exp_ofReal_mul_I (α * t)
  have hbnd : ∀ T : ℝ, ‖prim T - prim 0‖ ≤ (2 / |α|) * ‖c‖ := fun T ↦ by
    have hp : ∀ s : ℝ, ‖prim s‖ = ‖c‖ / |α| := fun s ↦ by
      simp [prim, hne s, Complex.norm_real]; ring
    calc ‖prim T - prim 0‖ ≤ ‖prim T‖ + ‖prim 0‖ := norm_sub_le _ _
      _ = ‖c‖ / |α| + ‖c‖ / |α| := by rw [hp T, hp 0]
      _ = (2 / |α|) * ‖c‖ := by ring
  refine squeeze_zero_norm' ?_ (by simpa using tendsto_inv_atTop_zero.mul_const ((2 / |α|) * ‖c‖))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [hint T, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hT))]
  exact mul_le_mul_of_nonneg_left (hbnd T) (inv_nonneg.mpr (le_of_lt hT))

/-- Entrywise long-time Cesàro average of `cavityRotatingPicture` converges to
`fockDiagonalPotential V` for $\omega \ne 0$. -/
theorem tendsto_cesaro_cavityRotatingPicture_apply {K : ℕ} {ω : ℝ} (hω : ω ≠ 0)
    (V : Matrix (Fin K) (Fin K) ℂ) (n m : Fin K) :
    Tendsto (fun T : ℝ ↦ (T⁻¹ : ℝ) • ∫ t in (0 : ℝ)..T, cavityRotatingPicture ω t V n m)
      atTop (𝓝 (fockDiagonalPotential V n m)) := by
  by_cases hnm : n = m
  · subst hnm
    simp only [cavityRotatingPicture_apply, sub_self, mul_zero, Complex.exp_zero, one_mul,
      fockDiagonalPotential_apply, ↓reduceIte, intervalIntegral.integral_const]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [sub_zero, smul_smul, inv_mul_cancel₀ (ne_of_gt hT), one_smul]
  · simp only [fockDiagonalPotential_apply, hnm, ↓reduceIte, cavityRotatingPicture_apply]
    have hdiff : ((n : ℕ) : ℝ) - ((m : ℕ) : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hnm))
    have heq : ∀ t : ℝ,
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ) * (((n : ℕ) : ℂ) - ((m : ℕ) : ℂ))) * V n m =
          Complex.exp (Complex.I * ((ω * (((n : ℕ) : ℝ) - ((m : ℕ) : ℝ)) : ℝ) : ℂ) * (t : ℂ)) *
            V n m := fun t ↦ by congr 2; push_cast; ring
    simp_rw [heq]; exact tendsto_cesaro_oscillatory (mul_ne_zero hω hdiff) (V n m)

/-- Matrix-level long-time rotating-wave Cesàro average:
$T^{-1} \int_0^T U_0(t) V U_0(t)^\dagger\,\mathrm{d}t \to f(N)$ as $T \to \infty$ for
$\omega \ne 0$. -/
theorem tendsto_cesaro_cavityRotatingPicture {K : ℕ} {ω : ℝ} (hω : ω ≠ 0)
    (V : Matrix (Fin K) (Fin K) ℂ) :
    open scoped Matrix.Norms.Elementwise in
      Tendsto (fun T : ℝ ↦ (T⁻¹ : ℝ) • ∫ t in (0 : ℝ)..T, cavityRotatingPicture ω t V)
        atTop (𝓝 (fockDiagonalPotential V)) := by
  open scoped Matrix.Norms.Elementwise in
  refine tendsto_pi_nhds.mpr fun n ↦ tendsto_pi_nhds.mpr fun m ↦ ?_
  have hcont : Continuous fun t : ℝ ↦ cavityRotatingPicture ω t V :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by simp only [cavityRotatingPicture_apply]; fun_prop
  let L : Matrix (Fin K) (Fin K) ℂ →L[ℝ] ℂ :=
    { toFun := fun M ↦ M n m, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply m).comp (continuous_apply n) }
  have heval : ∀ T : ℝ, ((T⁻¹ : ℝ) • ∫ t in (0 : ℝ)..T, cavityRotatingPicture ω t V) n m =
      (T⁻¹ : ℝ) • ∫ t in (0 : ℝ)..T, cavityRotatingPicture ω t V n m := fun T ↦
    congrArg ((T⁻¹ : ℝ) • ·) (L.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 T)).symm
  simp_rw [heval]; exact tendsto_cesaro_cavityRotatingPicture_apply hω V n m

/-! ### Odd-Mode Parity Selection Rule, Jaynes–Cummings RWA, and Design Cost -/

/-- Truncated Fock parity operator $\Pi_K = \mathrm{diag}((-1)^n)$ on $K$ levels. -/
def fockParity (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun n : Fin K ↦ (-1 : ℂ) ^ (n : ℕ)
/-- Definitional expansion of `fockParity`. -/
theorem fockParity_def (K : ℕ) :
    fockParity K = Matrix.diagonal fun n : Fin K ↦ (-1 : ℂ) ^ (n : ℕ) := by rfl
/-- Entrywise evaluation of `fockParity`. -/
@[simp] theorem fockParity_apply (K : ℕ) (n m : Fin K) :
    fockParity K n m = if n = m then (-1 : ℂ) ^ (n : ℕ) else 0 := by
  rw [fockParity_def, Matrix.diagonal_apply]
/-- `fockParity K` is an involution: $\Pi_K^2 = I_K$. -/
@[simp] theorem fockParity_mul_self (K : ℕ) : fockParity K * fockParity K = 1 := by
  rw [fockParity_def, Matrix.diagonal_mul_diagonal]; ext n m; by_cases h : n = m
  · subst h; simp [(mul_pow (-1 : ℂ) (-1 : ℂ) (n : ℕ)).symm]
  · simp [h]

/-- Any odd-parity mode operator ($\Pi_K b \Pi_K = -b$) has vanishing Fock diagonal entries. -/
theorem odd_mode_diag_eq_zero {K : ℕ} {b : Matrix (Fin K) (Fin K) ℂ}
    (hb : fockParity K * b * fockParity K = -b) (n : Fin K) : b n n = 0 := by
  have hentry := congrFun (congrFun hb n) n
  rw [fockParity_def, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply] at hentry
  have hsq : (-1 : ℂ) ^ (n : ℕ) * b n n * (-1 : ℂ) ^ (n : ℕ) = b n n := by
    calc (-1 : ℂ) ^ (n : ℕ) * b n n * (-1 : ℂ) ^ (n : ℕ)
        = ((-1 : ℂ) * (-1 : ℂ)) ^ (n : ℕ) * b n n := by rw [mul_pow]; ring
      _ = b n n := by simp
  rw [hsq] at hentry
  exact (mul_eq_zero.mp (by linear_combination hentry : (2 : ℂ) * b n n = 0)).resolve_left
    two_ne_zero

/-- Two-level atomic lowering matrix $\sigma = |0\rangle\langle 1|$. -/
def atomLower : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
/-- Definitional expansion of `atomLower`. -/
theorem atomLower_def :
    atomLower = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0 := by rfl
/-- Entrywise evaluation of `atomLower`. -/
@[simp] theorem atomLower_apply (i j : Fin 2) :
    atomLower i j = if i = 0 ∧ j = 1 then 1 else 0 := by rfl

/-- Two-level atomic raising matrix $\sigma^\dagger = |1\rangle\langle 0|$. -/
def atomRaise : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0
/-- Definitional expansion of `atomRaise`. -/
theorem atomRaise_def :
    atomRaise = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0 := by rfl
/-- Entrywise evaluation of `atomRaise`. -/
@[simp] theorem atomRaise_apply (i j : Fin 2) :
    atomRaise i j = if i = 1 ∧ j = 0 then 1 else 0 := by rfl
/-- Conjugate transpose exchanges `atomLower` and `atomRaise`. -/
@[simp] theorem conjTranspose_atomLower : atomLowerᴴ = atomRaise := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Conjugate transpose exchanges `atomRaise` and `atomLower`. -/
@[simp] theorem conjTranspose_atomRaise : atomRaiseᴴ = atomLower := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Full dipole atom-cavity coupling $H_c = \hbar g\,b \otimes (\sigma^\dagger + \sigma)$. -/
def atomCavityCoupling {K : ℕ} (ħ g : ℝ) (b : Matrix (Fin K) (Fin K) ℂ) :
    Matrix (Fin K × Fin 2) (Fin K × Fin 2) ℂ :=
  ((ħ * g : ℝ) : ℂ) • (b ⊗ₖ (atomRaise + atomLower))
/-- Definitional expansion of `atomCavityCoupling`. -/
theorem atomCavityCoupling_def {K : ℕ} (ħ g : ℝ) (b : Matrix (Fin K) (Fin K) ℂ) :
    atomCavityCoupling ħ g b = ((ħ * g : ℝ) : ℂ) • (b ⊗ₖ (atomRaise + atomLower)) := by rfl
/-- Entrywise evaluation of `atomCavityCoupling`. -/
@[simp] theorem atomCavityCoupling_apply {K : ℕ} (ħ g : ℝ) (b : Matrix (Fin K) (Fin K) ℂ)
    (ns ms : Fin K × Fin 2) :
    atomCavityCoupling ħ g b ns ms =
      ((ħ * g : ℝ) : ℂ) * (b ns.1 ms.1 * (atomRaise ns.2 ms.2 + atomLower ns.2 ms.2)) := by rfl

/-- Resonant Jaynes–Cummings rotating-wave projection onto stationary blocks $n + s = m + s'$. -/
def jcResonantRWA {K : ℕ} (M : Matrix (Fin K × Fin 2) (Fin K × Fin 2) ℂ) :
    Matrix (Fin K × Fin 2) (Fin K × Fin 2) ℂ :=
  Matrix.of fun ns ms ↦ if (ns.1 : ℕ) + (ns.2 : ℕ) = (ms.1 : ℕ) + (ms.2 : ℕ) then M ns ms else 0
/-- Definitional expansion of `jcResonantRWA`. -/
theorem jcResonantRWA_def {K : ℕ} (M : Matrix (Fin K × Fin 2) (Fin K × Fin 2) ℂ) :
    jcResonantRWA M = Matrix.of fun ns ms ↦
      if (ns.1 : ℕ) + (ns.2 : ℕ) = (ms.1 : ℕ) + (ms.2 : ℕ) then M ns ms else 0 := by rfl
/-- Entrywise evaluation of `jcResonantRWA`. -/
@[simp] theorem jcResonantRWA_apply {K : ℕ} (M : Matrix (Fin K × Fin 2) (Fin K × Fin 2) ℂ)
    (ns ms : Fin K × Fin 2) :
    jcResonantRWA M ns ms =
      if (ns.1 : ℕ) + (ns.2 : ℕ) = (ms.1 : ℕ) + (ms.2 : ℕ) then M ns ms else 0 := by rfl

/-- Resonant rotating-wave projection of `atomCavityCoupling` yields the Hermitian
intensity-dependent Jaynes–Cummings interaction $\hbar g (\theta(N) a \otimes \sigma^\dagger +
a^\dagger \theta(N) \otimes \sigma)$. -/
theorem jcResonantRWA_atomCavityCoupling {K : ℕ} (ħ g : ℝ) {b : Matrix (Fin K) (Fin K) ℂ}
    (hbH : b.IsHermitian) (θ : ℕ → ℝ)
    (hbθ : ∀ n : Fin K, (h : 1 ≤ (n : ℕ)) →
      b ⟨(n : ℕ) - 1, by omega⟩ n = (θ ((n : ℕ) - 1) : ℂ) * (Real.sqrt (n : ℕ) : ℂ)) :
    jcResonantRWA (atomCavityCoupling ħ g b) =
      ((ħ * g : ℝ) : ℂ) •
        (((Matrix.diagonal fun n : Fin K ↦ (θ (n : ℕ) : ℂ)) *
            QuantumInformation.bosonAnnihilate K) ⊗ₖ atomRaise +
          (QuantumInformation.bosonCreate K *
            (Matrix.diagonal fun n : Fin K ↦ (θ (n : ℕ) : ℂ))) ⊗ₖ atomLower) := by
  ext ⟨n, s⟩ ⟨m, s'⟩
  fin_cases s <;> fin_cases s'
  · simp
  · rcases n with ⟨_ | k, hn⟩
    · simp [Fin.zero_eta, Fin.mk_one]
    · by_cases hmk : m = ⟨k, by omega⟩
      · subst hmk
        have h1 : b ⟨k + 1, hn⟩ ⟨k, by omega⟩ = star (b ⟨k, by omega⟩ ⟨k + 1, hn⟩) := by
          simpa [Matrix.conjTranspose_apply] using
            (congrFun (congrFun hbH ⟨k + 1, hn⟩) ⟨k, by omega⟩).symm
        have hb1 := hbθ ⟨k + 1, hn⟩ (by simp)
        simp only [Nat.add_sub_cancel] at hb1
        simp [Fin.zero_eta, Fin.mk_one, Matrix.diagonal_mul, Matrix.mul_diagonal, h1, hb1,
          mul_comm]
      · have hne : (m : ℕ) ≠ k := fun h ↦ hmk (Fin.ext h)
        simp [Fin.zero_eta, Fin.mk_one, Matrix.diagonal_mul, Matrix.mul_diagonal, hne, Ne.symm hne]
  · rcases m with ⟨_ | k, hm⟩
    · simp [Fin.zero_eta, Fin.mk_one]
    · by_cases hnk : n = ⟨k, by omega⟩
      · subst hnk
        have hb1 := hbθ ⟨k + 1, hm⟩ (by simp)
        simp only [Nat.add_sub_cancel] at hb1
        simp [Fin.zero_eta, Fin.mk_one, Matrix.diagonal_mul, Matrix.mul_diagonal, hb1]
      · have hne : (n : ℕ) ≠ k := fun h ↦ hnk (Fin.ext h)
        simp [Fin.zero_eta, Fin.mk_one, Matrix.diagonal_mul, Matrix.mul_diagonal, hne]
  · simp

/-- Literal left-distributed truncated dipole matrix $\theta(N)(a \otimes \sigma^\dagger +
a^\dagger \otimes \sigma)$. -/
noncomputable def leftDistributedDipoleMat (K : ℕ) (θ : ℕ → ℝ) :
    Matrix (Fin K × Fin 2) (Fin K × Fin 2) ℂ :=
  ((Matrix.diagonal fun n : Fin K ↦ (θ (n : ℕ) : ℂ)) * QuantumInformation.bosonAnnihilate K) ⊗ₖ
      atomRaise +
    ((Matrix.diagonal fun n : Fin K ↦ (θ (n : ℕ) : ℂ)) * QuantumInformation.bosonCreate K) ⊗ₖ
      atomLower
/-- Definitional expansion of `leftDistributedDipoleMat`. -/
theorem leftDistributedDipoleMat_def (K : ℕ) (θ : ℕ → ℝ) :
    leftDistributedDipoleMat K θ =
      ((Matrix.diagonal fun n : Fin K ↦ (θ (n : ℕ) : ℂ)) *
          QuantumInformation.bosonAnnihilate K) ⊗ₖ atomRaise +
        ((Matrix.diagonal fun n : Fin K ↦ (θ (n : ℕ) : ℂ)) *
          QuantumInformation.bosonCreate K) ⊗ₖ atomLower := by rfl
/-- Entrywise evaluation of `leftDistributedDipoleMat`. -/
@[simp] theorem leftDistributedDipoleMat_apply (K : ℕ) (θ : ℕ → ℝ) (ns ms : Fin K × Fin 2) :
    leftDistributedDipoleMat K θ ns ms =
      (θ (ns.1 : ℕ) : ℂ) * QuantumInformation.bosonAnnihilate K ns.1 ms.1 * atomRaise ns.2 ms.2 +
        (θ (ns.1 : ℕ) : ℂ) * QuantumInformation.bosonCreate K ns.1 ms.1 * atomLower ns.2 ms.2 := by
  simp [leftDistributedDipoleMat_def, Matrix.diagonal_mul]

section DesignCost
variable {F Θ : Type*} [SeminormedAddCommGroup F] [SeminormedAddCommGroup Θ]

/-- Norm-sum design cost functional $C = \|f_{\mathrm{act}} - f_{\mathrm{tar}}\| +
\|\theta_{\mathrm{act}} - \theta_{\mathrm{tar}}\|$. -/
def designCost (fAct fTar : F) (θAct θTar : Θ) : ℝ := ‖fAct - fTar‖ + ‖θAct - θTar‖
/-- Definitional expansion of `designCost`. -/
theorem designCost_def (fAct fTar : F) (θAct θTar : Θ) :
    designCost fAct fTar θAct θTar = ‖fAct - fTar‖ + ‖θAct - θTar‖ := by rfl
/-- `designCost` vanishes at exact target match. -/
@[simp] theorem designCost_self (fTar : F) (θTar : Θ) : designCost fTar fTar θTar θTar = 0 := by
  simp [designCost_def]
/-- `designCost` is nonnegative everywhere. -/
theorem designCost_nonneg (fAct fTar : F) (θAct θTar : Θ) : 0 ≤ designCost fAct fTar θAct θTar := by
  rw [designCost_def]; exact add_nonneg (norm_nonneg _) (norm_nonneg _)
/-- Triangle inequality for `designCost`. -/
theorem designCost_triangle (f₁ f₂ f₃ : F) (θ₁ θ₂ θ₃ : Θ) :
    designCost f₁ f₃ θ₁ θ₃ ≤ designCost f₁ f₂ θ₁ θ₂ + designCost f₂ f₃ θ₂ θ₃ := by
  linarith [designCost_def f₁ f₃ θ₁ θ₃, designCost_def f₁ f₂ θ₁ θ₂, designCost_def f₂ f₃ θ₂ θ₃,
    norm_sub_le_norm_sub_add_norm_sub f₁ f₂ f₃, norm_sub_le_norm_sub_add_norm_sub θ₁ θ₂ θ₃]

/-- Single greedy Monte Carlo acceptance step: accept `cand` iff it strictly lowers `designCost`. -/
noncomputable def greedyDesignStep (fTar : F) (θTar : Θ) (curr cand : F × Θ) : F × Θ :=
  @ite _ (designCost cand.1 fTar cand.2 θTar < designCost curr.1 fTar curr.2 θTar)
    (Classical.propDecidable _) cand curr
/-- Definitional expansion of `greedyDesignStep`. -/
theorem greedyDesignStep_def (fTar : F) (θTar : Θ) (curr cand : F × Θ) :
    greedyDesignStep fTar θTar curr cand =
      @ite _ (designCost cand.1 fTar cand.2 θTar < designCost curr.1 fTar curr.2 θTar)
        (Classical.propDecidable _) cand curr := by rfl

/-- Iterated greedy Monte Carlo trajectory starting at `init` with proposal sequence `cand`. -/
noncomputable def greedyDesignSeq (fTar : F) (θTar : Θ) (init : F × Θ)
    (cand : ℕ → F × Θ) : ℕ → F × Θ
  | 0 => init
  | k + 1 => greedyDesignStep fTar θTar (greedyDesignSeq fTar θTar init cand k) (cand k)
/-- Initial state of `greedyDesignSeq`. -/
@[simp] theorem greedyDesignSeq_zero (fTar : F) (θTar : Θ) (init : F × Θ) (cand : ℕ → F × Θ) :
    greedyDesignSeq fTar θTar init cand 0 = init := by rfl
/-- Successor step of `greedyDesignSeq`. -/
@[simp] theorem greedyDesignSeq_succ (fTar : F) (θTar : Θ) (init : F × Θ) (cand : ℕ → F × Θ)
    (k : ℕ) : greedyDesignSeq fTar θTar init cand (k + 1) =
      greedyDesignStep fTar θTar (greedyDesignSeq fTar θTar init cand k) (cand k) := by rfl

/-- Design cost along the greedy Monte Carlo trajectory `greedyDesignSeq`. -/
noncomputable def greedyDesignCostSeq (fTar : F) (θTar : Θ) (init : F × Θ)
    (cand : ℕ → F × Θ) (k : ℕ) : ℝ :=
  designCost (greedyDesignSeq fTar θTar init cand k).1 fTar
    (greedyDesignSeq fTar θTar init cand k).2 θTar
/-- Definitional expansion of `greedyDesignCostSeq`. -/
theorem greedyDesignCostSeq_def (fTar : F) (θTar : Θ) (init : F × Θ) (cand : ℕ → F × Θ) (k : ℕ) :
    greedyDesignCostSeq fTar θTar init cand k =
      designCost (greedyDesignSeq fTar θTar init cand k).1 fTar
        (greedyDesignSeq fTar θTar init cand k).2 θTar := by rfl
/-- `greedyDesignCostSeq` is antitone. -/
theorem greedyDesignCostSeq_antitone (fTar : F) (θTar : Θ) (init : F × Θ) (cand : ℕ → F × Θ) :
    Antitone (greedyDesignCostSeq fTar θTar init cand) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  classical
  simp only [greedyDesignCostSeq_def, greedyDesignSeq_succ, greedyDesignStep_def]
  split_ifs with h
  · exact le_of_lt h
  · exact le_rfl
/-- `greedyDesignCostSeq` is bounded below by $0$. -/
theorem greedyDesignCostSeq_bddBelow (fTar : F) (θTar : Θ) (init : F × Θ) (cand : ℕ → F × Θ) :
    BddBelow (Set.range (greedyDesignCostSeq fTar θTar init cand)) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; rw [greedyDesignCostSeq_def]; exact designCost_nonneg _ _ _ _⟩
/-- Every greedy Monte Carlo trajectory produces a convergent cost sequence tending to
$\inf_k C_k \ge 0$. -/
theorem tendsto_greedyDesignCostSeq (fTar : F) (θTar : Θ) (init : F × Θ) (cand : ℕ → F × Θ) :
    Tendsto (greedyDesignCostSeq fTar θTar init cand) atTop
      (𝓝 (⨅ k, greedyDesignCostSeq fTar θTar init cand k)) :=
  tendsto_atTop_ciInf (greedyDesignCostSeq_antitone fTar θTar init cand)
    (greedyDesignCostSeq_bddBelow fTar θTar init cand)

end DesignCost

/-- In normed spaces, `designCost` vanishes if and only if both profiles match their targets. -/
@[simp] theorem designCost_eq_zero_iff {F Θ : Type*} [NormedAddCommGroup F] [NormedAddCommGroup Θ]
    {fAct fTar : F} {θAct θTar : Θ} :
    designCost fAct fTar θAct θTar = 0 ↔ fAct = fTar ∧ θAct = θTar := by
  rw [designCost_def, add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _), norm_eq_zero,
    norm_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ### Two-Mode Bosonic Algebra and Regularized Susskind–Glogower Operators -/

private def weightedPullMap {X : Type*} (w : X → ℂ) (idx : X → X) : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun ψ x := w x * ψ (idx x)
  map_add' _ _ := by ext x; exact mul_add (w x) _ _
  map_smul' c ψ := by ext x; exact mul_left_comm (w x) c (ψ (idx x))

/-- First-mode annihilation operator $a_1$ on $\mathbb{N}^2 \to \mathbb{C}$. -/
noncomputable def mode1Annihilate : (ℕ × ℕ → ℂ) →ₗ[ℂ] (ℕ × ℕ → ℂ) :=
  weightedPullMap (fun nm ↦ (Real.sqrt ((nm.1 + 1 : ℕ) : ℝ) : ℂ)) (fun nm ↦ (nm.1 + 1, nm.2))
/-- Pointwise evaluation of `mode1Annihilate`. -/
@[simp] theorem mode1Annihilate_apply (ψ : ℕ × ℕ → ℂ) (n m : ℕ) :
    mode1Annihilate ψ (n, m) = (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ψ (n + 1, m) := by rfl

/-- First-mode creation operator $a_1^\dagger$ on $\mathbb{N}^2 \to \mathbb{C}$. -/
noncomputable def mode1Create : (ℕ × ℕ → ℂ) →ₗ[ℂ] (ℕ × ℕ → ℂ) :=
  weightedPullMap (fun nm ↦ if nm.1 = 0 then 0 else (Real.sqrt (nm.1 : ℝ) : ℂ))
    (fun nm ↦ (nm.1 - 1, nm.2))
/-- Pointwise evaluation of `mode1Create`. -/
@[simp] theorem mode1Create_apply (ψ : ℕ × ℕ → ℂ) (n m : ℕ) :
    mode1Create ψ (n, m) = if n = 0 then 0 else (Real.sqrt (n : ℝ) : ℂ) * ψ (n - 1, m) := by
  dsimp [mode1Create, weightedPullMap]; split_ifs <;> simp

/-- First-mode number operator $N_1 = a_1^\dagger a_1$ on $\mathbb{N}^2 \to \mathbb{C}$. -/
def mode1Number : (ℕ × ℕ → ℂ) →ₗ[ℂ] (ℕ × ℕ → ℂ) := weightedPullMap (fun nm ↦ (nm.1 : ℂ)) id
/-- Pointwise evaluation of `mode1Number`. -/
@[simp] theorem mode1Number_apply (ψ : ℕ × ℕ → ℂ) (n m : ℕ) :
    mode1Number ψ (n, m) = (n : ℂ) * ψ (n, m) := by rfl

/-- Diagonal function $f(N_1)$ of the first-mode photon number. -/
def mode1Diag (f : ℕ → ℂ) : (ℕ × ℕ → ℂ) →ₗ[ℂ] (ℕ × ℕ → ℂ) :=
  weightedPullMap (fun nm ↦ f nm.1) id
/-- Pointwise evaluation of `mode1Diag`. -/
@[simp] theorem mode1Diag_apply (f : ℕ → ℂ) (ψ : ℕ × ℕ → ℂ) (n m : ℕ) :
    mode1Diag f ψ (n, m) = f n * ψ (n, m) := by rfl

/-- Second-mode annihilation operator $a_2$ on $\mathbb{N}^2 \to \mathbb{C}$. -/
noncomputable def mode2Annihilate : (ℕ × ℕ → ℂ) →ₗ[ℂ] (ℕ × ℕ → ℂ) :=
  weightedPullMap (fun nm ↦ (Real.sqrt ((nm.2 + 1 : ℕ) : ℝ) : ℂ)) (fun nm ↦ (nm.1, nm.2 + 1))
/-- Pointwise evaluation of `mode2Annihilate`. -/
@[simp] theorem mode2Annihilate_apply (ψ : ℕ × ℕ → ℂ) (n m : ℕ) :
    mode2Annihilate ψ (n, m) = (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) * ψ (n, m + 1) := by rfl

/-- Second-mode creation operator $a_2^\dagger$ on $\mathbb{N}^2 \to \mathbb{C}$. -/
noncomputable def mode2Create : (ℕ × ℕ → ℂ) →ₗ[ℂ] (ℕ × ℕ → ℂ) :=
  weightedPullMap (fun nm ↦ if nm.2 = 0 then 0 else (Real.sqrt (nm.2 : ℝ) : ℂ))
    (fun nm ↦ (nm.1, nm.2 - 1))
/-- Pointwise evaluation of `mode2Create`. -/
@[simp] theorem mode2Create_apply (ψ : ℕ × ℕ → ℂ) (n m : ℕ) :
    mode2Create ψ (n, m) = if m = 0 then 0 else (Real.sqrt (m : ℝ) : ℂ) * ψ (n, m - 1) := by
  dsimp [mode2Create, weightedPullMap]; split_ifs <;> simp

/-- Second-mode number operator $N_2 = a_2^\dagger a_2$ on $\mathbb{N}^2 \to \mathbb{C}$. -/
def mode2Number : (ℕ × ℕ → ℂ) →ₗ[ℂ] (ℕ × ℕ → ℂ) := weightedPullMap (fun nm ↦ (nm.2 : ℂ)) id
/-- Pointwise evaluation of `mode2Number`. -/
@[simp] theorem mode2Number_apply (ψ : ℕ × ℕ → ℂ) (n m : ℕ) :
    mode2Number ψ (n, m) = (m : ℂ) * ψ (n, m) := by rfl

/-- Diagonal function $f(N_2)$ of the second-mode photon number. -/
def mode2Diag (f : ℕ → ℂ) : (ℕ × ℕ → ℂ) →ₗ[ℂ] (ℕ × ℕ → ℂ) :=
  weightedPullMap (fun nm ↦ f nm.2) id
/-- Pointwise evaluation of `mode2Diag`. -/
@[simp] theorem mode2Diag_apply (f : ℕ → ℂ) (ψ : ℕ × ℕ → ℂ) (n m : ℕ) :
    mode2Diag f ψ (n, m) = f m * ψ (n, m) := by rfl

private theorem csqrt_nat_mul_self (n : ℕ) :
    (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) = (n : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]

/-- Exact factorization $a_1^\dagger a_1 = N_1$ and commutator $[a_1, a_1^\dagger] = 1$. -/
theorem mode1Create_mul_mode1Annihilate_and_ccr :
    mode1Create * mode1Annihilate = mode1Number ∧
      mode1Annihilate * mode1Create - mode1Create * mode1Annihilate = 1 := by
  constructor <;> ext ψ ⟨n, m⟩ <;> cases n
  · simp
  · simp only [mul_apply_eq_comp, mode1Create_apply, Nat.succ_ne_zero, ↓reduceIte,
      Nat.succ_sub_one, mode1Annihilate_apply, mode1Number_apply, ← mul_assoc, csqrt_nat_mul_self]
  · simp
  · simp only [LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self, mode1Annihilate_apply,
      mode1Create_apply, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Pi.sub_apply, ← mul_assoc,
      csqrt_nat_mul_self]
    push_cast; ring

/-- Intensity-weighted lowering operator $A_1(\theta_1) = \theta_1(N_1) a_1$. -/
noncomputable def weightedAnnihilate1 (θ₁ : ℕ → ℝ) : (ℕ × ℕ → ℂ) →ₗ[ℂ] (ℕ × ℕ → ℂ) :=
  mode1Diag (fun n ↦ (θ₁ n : ℂ)) * mode1Annihilate
/-- Definitional expansion of `weightedAnnihilate1`. -/
theorem weightedAnnihilate1_def (θ₁ : ℕ → ℝ) :
    weightedAnnihilate1 θ₁ = mode1Diag (fun n ↦ (θ₁ n : ℂ)) * mode1Annihilate := by rfl
/-- Pointwise evaluation of `weightedAnnihilate1`. -/
theorem weightedAnnihilate1_apply (θ₁ : ℕ → ℝ) (ψ : ℕ × ℕ → ℂ) (n m : ℕ) :
    weightedAnnihilate1 θ₁ ψ (n, m) =
      (θ₁ n : ℂ) * ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ψ (n + 1, m)) := by rfl

/-- Intensity-weighted raising operator $A_1^\dagger(\theta_1) = a_1^\dagger \theta_1(N_1)$. -/
noncomputable def weightedCreate1 (θ₁ : ℕ → ℝ) : (ℕ × ℕ → ℂ) →ₗ[ℂ] (ℕ × ℕ → ℂ) :=
  mode1Create * mode1Diag (fun n ↦ (θ₁ n : ℂ))
/-- Definitional expansion of `weightedCreate1`. -/
theorem weightedCreate1_def (θ₁ : ℕ → ℝ) :
    weightedCreate1 θ₁ = mode1Create * mode1Diag (fun n ↦ (θ₁ n : ℂ)) := by rfl
/-- Pointwise evaluation of `weightedCreate1`. -/
theorem weightedCreate1_apply (θ₁ : ℕ → ℝ) (ψ : ℕ × ℕ → ℂ) (n m : ℕ) :
    weightedCreate1 θ₁ ψ (n, m) =
      if n = 0 then 0 else (Real.sqrt (n : ℝ) : ℂ) * ((θ₁ (n - 1) : ℂ) * ψ (n - 1, m)) := by
  simp [weightedCreate1_def]

/-- Intensity-weighted lowering operator $A_2(\theta_2) = \theta_2(N_2) a_2$. -/
noncomputable def weightedAnnihilate2 (θ₂ : ℕ → ℝ) : (ℕ × ℕ → ℂ) →ₗ[ℂ] (ℕ × ℕ → ℂ) :=
  mode2Diag (fun m ↦ (θ₂ m : ℂ)) * mode2Annihilate
/-- Definitional expansion of `weightedAnnihilate2`. -/
theorem weightedAnnihilate2_def (θ₂ : ℕ → ℝ) :
    weightedAnnihilate2 θ₂ = mode2Diag (fun m ↦ (θ₂ m : ℂ)) * mode2Annihilate := by rfl
/-- Pointwise evaluation of `weightedAnnihilate2`. -/
theorem weightedAnnihilate2_apply (θ₂ : ℕ → ℝ) (ψ : ℕ × ℕ → ℂ) (n m : ℕ) :
    weightedAnnihilate2 θ₂ ψ (n, m) =
      (θ₂ m : ℂ) * ((Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) * ψ (n, m + 1)) := by rfl

/-- Intensity-weighted raising operator $A_2^\dagger(\theta_2) = a_2^\dagger \theta_2(N_2)$. -/
noncomputable def weightedCreate2 (θ₂ : ℕ → ℝ) : (ℕ × ℕ → ℂ) →ₗ[ℂ] (ℕ × ℕ → ℂ) :=
  mode2Create * mode2Diag (fun m ↦ (θ₂ m : ℂ))
/-- Definitional expansion of `weightedCreate2`. -/
theorem weightedCreate2_def (θ₂ : ℕ → ℝ) :
    weightedCreate2 θ₂ = mode2Create * mode2Diag (fun m ↦ (θ₂ m : ℂ)) := by rfl
/-- Pointwise evaluation of `weightedCreate2`. -/
theorem weightedCreate2_apply (θ₂ : ℕ → ℝ) (ψ : ℕ × ℕ → ℂ) (n m : ℕ) :
    weightedCreate2 θ₂ ψ (n, m) =
      if m = 0 then 0 else (Real.sqrt (m : ℝ) : ℂ) * ((θ₂ (m - 1) : ℂ) * ψ (n, m - 1)) := by
  simp [weightedCreate2_def]

/-- Cross-mode weighted ladder operators commute: $A_2^\dagger A_1 = A_1 A_2^\dagger$. -/
theorem weightedCreate2_mul_weightedAnnihilate1 (θ₁ θ₂ : ℕ → ℝ) :
    weightedCreate2 θ₂ * weightedAnnihilate1 θ₁ =
      weightedAnnihilate1 θ₁ * weightedCreate2 θ₂ := by
  ext ψ ⟨n, m⟩; cases m <;> simp [weightedCreate2_apply, weightedAnnihilate1_apply]; ring

/-- Regularized Susskind–Glogower coupling profile $\theta_{\mathrm{SG}}(n) = (n + 1)^{-1/2}$. -/
noncomputable def susskindTheta (n : ℕ) : ℝ := (Real.sqrt ((n : ℝ) + 1))⁻¹
/-- Definitional formula for `susskindTheta`. -/
theorem susskindTheta_def (n : ℕ) : susskindTheta n = (Real.sqrt ((n : ℝ) + 1))⁻¹ := by rfl
/-- `susskindTheta n` is strictly positive for all $n \in \mathbb{N}$. -/
theorem susskindTheta_pos (n : ℕ) : 0 < susskindTheta n := by
  rw [susskindTheta_def]; exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

/-- Under `susskindTheta`, `weightedAnnihilate1` shifts $(A_1 \psi)(n, m) = \psi(n + 1, m)$. -/
@[simp] theorem weightedAnnihilate1_susskindTheta_apply (ψ : ℕ × ℕ → ℂ) (n m : ℕ) :
    weightedAnnihilate1 susskindTheta ψ (n, m) = ψ (n + 1, m) := by
  have hs : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  rw [weightedAnnihilate1_apply, susskindTheta_def]; push_cast
  rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]

/-- Under `susskindTheta`, `weightedCreate1` is the shift $\mathbf{1}_{n \ge 1}\psi(n-1,m)$. -/
@[simp] theorem weightedCreate1_susskindTheta_apply (ψ : ℕ × ℕ → ℂ) (n m : ℕ) :
    weightedCreate1 susskindTheta ψ (n, m) = if n = 0 then 0 else ψ (n - 1, m) := by
  cases n with
  | zero => simp [weightedCreate1_apply]
  | succ k =>
    have hs : (Real.sqrt ((k : ℝ) + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    rw [weightedCreate1_apply, susskindTheta_def]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]; push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- Under `susskindTheta`, `weightedAnnihilate2` shifts $(A_2 \psi)(n, m) = \psi(n, m + 1)$. -/
@[simp] theorem weightedAnnihilate2_susskindTheta_apply (ψ : ℕ × ℕ → ℂ) (n m : ℕ) :
    weightedAnnihilate2 susskindTheta ψ (n, m) = ψ (n, m + 1) := by
  have hs : (Real.sqrt ((m : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  rw [weightedAnnihilate2_apply, susskindTheta_def]; push_cast
  rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]

/-- Under `susskindTheta`, `weightedCreate2` is the shift $\mathbf{1}_{m \ge 1}\psi(n,m-1)$. -/
@[simp] theorem weightedCreate2_susskindTheta_apply (ψ : ℕ × ℕ → ℂ) (n m : ℕ) :
    weightedCreate2 susskindTheta ψ (n, m) = if m = 0 then 0 else ψ (n, m - 1) := by
  cases m with
  | zero => simp [weightedCreate2_apply]
  | succ k =>
    have hs : (Real.sqrt ((k : ℝ) + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    rw [weightedCreate2_apply, susskindTheta_def]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]; push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- Diagonal projection identity $(A_k^\dagger A_k \psi) = \mathbf{1}_{n_k \ge 1}\,\psi$ for
`susskindTheta`. -/
theorem susskind_create_mul_annihilate_apply (ψ : ℕ × ℕ → ℂ) (n m : ℕ) :
    (weightedCreate1 susskindTheta * weightedAnnihilate1 susskindTheta) ψ (n, m) =
        (if n = 0 then 0 else ψ (n, m)) ∧
      (weightedCreate2 susskindTheta * weightedAnnihilate2 susskindTheta) ψ (n, m) =
        (if m = 0 then 0 else ψ (n, m)) := by
  constructor
  · cases n <;> simp
  · cases m <;> simp

/-! ### Three-Level $\Lambda$-System Interaction Picture and Exact 3D Block Reduction -/

/-- Assembly of a three-level $\Lambda$-system state from two-mode components
$(\tilde{\alpha}, \tilde{\beta}, \tilde{\gamma})$. -/
def lambdaStateOfComponents (α β γ : ℕ × ℕ → ℂ) : ℕ × ℕ × Fin 3 → ℂ :=
  fun ⟨n, m, j⟩ ↦ match j with | ⟨0, _⟩ => α (n, m) | ⟨1, _⟩ => β (n, m) | ⟨2, _⟩ => γ (n, m)
/-- Definitional expansion of `lambdaStateOfComponents`. -/
theorem lambdaStateOfComponents_def (α β γ : ℕ × ℕ → ℂ) (n m : ℕ) (j : Fin 3) :
    lambdaStateOfComponents α β γ (n, m, j) =
      match j with | ⟨0, _⟩ => α (n, m) | ⟨1, _⟩ => β (n, m) | ⟨2, _⟩ => γ (n, m) := by rfl

/-- Component projection of a three-level $\Lambda$-system state onto atomic level $j$. -/
def lambdaComp (j : Fin 3) : (ℕ × ℕ × Fin 3 → ℂ) →ₗ[ℂ] (ℕ × ℕ → ℂ) where
  toFun ψ nm := ψ (nm.1, nm.2, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Pointwise evaluation of `lambdaComp`. -/
@[simp] theorem lambdaComp_apply (j : Fin 3) (ψ : ℕ × ℕ × Fin 3 → ℂ) (n m : ℕ) :
    lambdaComp j ψ (n, m) = ψ (n, m, j) := by rfl
/-- Component extraction on `lambdaStateOfComponents`. -/
@[simp] theorem lambdaComp_stateOfComponents (α β γ : ℕ × ℕ → ℂ) :
    lambdaComp 0 (lambdaStateOfComponents α β γ) = α ∧
      lambdaComp 1 (lambdaStateOfComponents α β γ) = β ∧
      lambdaComp 2 (lambdaStateOfComponents α β γ) = γ := by exact ⟨rfl, rfl, rfl⟩

private def levelTrans {N : ℕ} (i j : Fin N) (T : (ℕ × ℕ → ℂ) →ₗ[ℂ] (ℕ × ℕ → ℂ)) :
    (ℕ × ℕ × Fin N → ℂ) →ₗ[ℂ] (ℕ × ℕ × Fin N → ℂ) where
  toFun ψ := fun ⟨n, m, k⟩ ↦ if k = i then T (fun pq ↦ ψ (pq.1, pq.2, j)) (n, m) else 0
  map_add' ψ φ := by
    ext ⟨n, m, k⟩; dsimp; split_ifs
    · exact congrFun (T.map_add (fun pq ↦ ψ (pq.1, pq.2, j)) (fun pq ↦ φ (pq.1, pq.2, j))) (n, m)
    · simp
  map_smul' c ψ := by
    ext ⟨n, m, k⟩; dsimp; split_ifs
    · exact congrFun (T.map_smul c (fun pq ↦ ψ (pq.1, pq.2, j))) (n, m)
    · simp

@[simp] private theorem levelTrans_apply {N : ℕ} (i j : Fin N)
    (T : (ℕ × ℕ → ℂ) →ₗ[ℂ] (ℕ × ℕ → ℂ)) (ψ : ℕ × ℕ × Fin N → ℂ) (n m : ℕ) (k : Fin N) :
    levelTrans i j T ψ (n, m, k) =
      if k = i then T (fun pq ↦ ψ (pq.1, pq.2, j)) (n, m) else 0 := rfl

/-- Bare $\Lambda$-system Hamiltonian $H_0 = \omega_1 N_1 + \omega_2 N_2 +
\sum_{j=1}^3 E_j |j\rangle\langle j|_S$. -/
def lambdaBareH0 (ω₁ ω₂ E₁ E₂ E₃ : ℝ) : (ℕ × ℕ × Fin 3 → ℂ) →ₗ[ℂ] (ℕ × ℕ × Fin 3 → ℂ) :=
  weightedPullMap (fun ⟨n, m, j⟩ ↦
    ((ω₁ * n + ω₂ * m + match j with | ⟨0, _⟩ => E₁ | ⟨1, _⟩ => E₂ | ⟨2, _⟩ => E₃ : ℝ) : ℂ)) id
/-- Pointwise evaluation of `lambdaBareH0`. -/
@[simp] theorem lambdaBareH0_apply (ω₁ ω₂ E₁ E₂ E₃ : ℝ) (ψ : ℕ × ℕ × Fin 3 → ℂ) (n m : ℕ)
    (j : Fin 3) : lambdaBareH0 ω₁ ω₂ E₁ E₂ E₃ ψ (n, m, j) =
      (((ω₁ * n + ω₂ * m + match j with | ⟨0, _⟩ => E₁ | ⟨1, _⟩ => E₂ | ⟨2, _⟩ => E₃ : ℝ) : ℂ)) *
        ψ (n, m, j) := by rfl

/-- Reference Hamiltonian $H_0' = \omega_1 N_1 + \omega_2 N_2 + E_2 |2\rangle\langle 2|_S +
\omega_1 |3\rangle\langle 3|_S$. -/
def lambdaRefH0Prime (ω₁ ω₂ E₂ : ℝ) : (ℕ × ℕ × Fin 3 → ℂ) →ₗ[ℂ] (ℕ × ℕ × Fin 3 → ℂ) :=
  lambdaBareH0 ω₁ ω₂ 0 E₂ ω₁
/-- Definitional expansion of `lambdaRefH0Prime`. -/
theorem lambdaRefH0Prime_def (ω₁ ω₂ E₂ : ℝ) :
    lambdaRefH0Prime ω₁ ω₂ E₂ = lambdaBareH0 ω₁ ω₂ 0 E₂ ω₁ := by rfl

/-- Rotating-frame unitary $U_{\mathrm{ref}}(t) = \exp(i t H_0')$. -/
noncomputable def lambdaRefUnitary (ω₁ ω₂ E₂ t : ℝ) :
    (ℕ × ℕ × Fin 3 → ℂ) →ₗ[ℂ] (ℕ × ℕ × Fin 3 → ℂ) :=
  weightedPullMap (fun ⟨n, m, j⟩ ↦ Complex.exp (Complex.I * (t : ℂ) *
    ((ω₁ * n + ω₂ * m + match j with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => E₂ | ⟨2, _⟩ => ω₁ : ℝ) : ℂ))) id
/-- Pointwise evaluation of `lambdaRefUnitary`. -/
@[simp] theorem lambdaRefUnitary_apply (ω₁ ω₂ E₂ t : ℝ) (ψ : ℕ × ℕ × Fin 3 → ℂ) (n m : ℕ)
    (j : Fin 3) : lambdaRefUnitary ω₁ ω₂ E₂ t ψ (n, m, j) =
      Complex.exp (Complex.I * (t : ℂ) *
        ((ω₁ * n + ω₂ * m + match j with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => E₂ | ⟨2, _⟩ => ω₁ : ℝ) : ℂ)) *
        ψ (n, m, j) := by rfl

/-- Hermitian intensity-dependent dipole Hamiltonian $H_1 = f_1(N_1) + f_2(N_2) +
\sum_{k=1}^2 g_k (\theta_k(N_k) a_k \sigma_{3k} + a_k^\dagger \theta_k(N_k) \sigma_{k3})$. -/
noncomputable def lambdaDipoleH1 (f₁ f₂ θ₁ θ₂ : ℕ → ℝ) (g₁ g₂ : ℝ) :
    (ℕ × ℕ × Fin 3 → ℂ) →ₗ[ℂ] (ℕ × ℕ × Fin 3 → ℂ) :=
  (∑ j : Fin 3, levelTrans j j (mode1Diag (fun n ↦ (f₁ n : ℂ)) + mode2Diag (fun m ↦ (f₂ m : ℂ)))) +
    (g₁ : ℂ) • (levelTrans 2 0 (weightedAnnihilate1 θ₁) + levelTrans 0 2 (weightedCreate1 θ₁)) +
    (g₂ : ℂ) • (levelTrans 2 1 (weightedAnnihilate2 θ₂) + levelTrans 1 2 (weightedCreate2 θ₂))
/-- Definitional action of `lambdaDipoleH1`. -/
theorem lambdaDipoleH1_def (f₁ f₂ θ₁ θ₂ : ℕ → ℝ) (g₁ g₂ : ℝ) (ψ : ℕ × ℕ × Fin 3 → ℂ) :
    lambdaDipoleH1 f₁ f₂ θ₁ θ₂ g₁ g₂ ψ = lambdaStateOfComponents
      (mode1Diag (fun n ↦ (f₁ n : ℂ)) (lambdaComp 0 ψ) +
        mode2Diag (fun m ↦ (f₂ m : ℂ)) (lambdaComp 0 ψ) +
        (g₁ : ℂ) • weightedCreate1 θ₁ (lambdaComp 2 ψ))
      (mode1Diag (fun n ↦ (f₁ n : ℂ)) (lambdaComp 1 ψ) +
        mode2Diag (fun m ↦ (f₂ m : ℂ)) (lambdaComp 1 ψ) +
        (g₂ : ℂ) • weightedCreate2 θ₂ (lambdaComp 2 ψ))
      (mode1Diag (fun n ↦ (f₁ n : ℂ)) (lambdaComp 2 ψ) +
        mode2Diag (fun m ↦ (f₂ m : ℂ)) (lambdaComp 2 ψ) +
        (g₁ : ℂ) • weightedAnnihilate1 θ₁ (lambdaComp 0 ψ) +
        (g₂ : ℂ) • weightedAnnihilate2 θ₂ (lambdaComp 1 ψ)) := by
  ext ⟨n, m, j⟩; fin_cases j <;> dsimp only [lambdaComp] <;>
    simp [lambdaDipoleH1, Fin.sum_univ_three, lambdaStateOfComponents_def]

/-- Time-independent resonant interaction-picture Hamiltonian $H_I = \Delta |3\rangle\langle 3|_S
+ H_1$. -/
noncomputable def lambdaInteractionHI (Δ : ℝ) (f₁ f₂ θ₁ θ₂ : ℕ → ℝ) (g₁ g₂ : ℝ) :
    (ℕ × ℕ × Fin 3 → ℂ) →ₗ[ℂ] (ℕ × ℕ × Fin 3 → ℂ) :=
  lambdaBareH0 0 0 0 0 Δ + lambdaDipoleH1 f₁ f₂ θ₁ θ₂ g₁ g₂
/-- Definitional expansion of `lambdaInteractionHI`. -/
theorem lambdaInteractionHI_def (Δ : ℝ) (f₁ f₂ θ₁ θ₂ : ℕ → ℝ) (g₁ g₂ : ℝ) :
    lambdaInteractionHI Δ f₁ f₂ θ₁ θ₂ g₁ g₂ =
      lambdaBareH0 0 0 0 0 Δ + lambdaDipoleH1 f₁ f₂ θ₁ θ₂ g₁ g₂ := by rfl
/-- Exact three-component action of `lambdaInteractionHI` on `lambdaStateOfComponents α β γ`. -/
@[simp] theorem lambdaInteractionHI_components (Δ : ℝ) (f₁ f₂ θ₁ θ₂ : ℕ → ℝ) (g₁ g₂ : ℝ)
    (α β γ : ℕ × ℕ → ℂ) :
    lambdaComp 0 (lambdaInteractionHI Δ f₁ f₂ θ₁ θ₂ g₁ g₂ (lambdaStateOfComponents α β γ)) =
        mode1Diag (fun n ↦ (f₁ n : ℂ)) α + mode2Diag (fun m ↦ (f₂ m : ℂ)) α +
          (g₁ : ℂ) • weightedCreate1 θ₁ γ ∧
      lambdaComp 1 (lambdaInteractionHI Δ f₁ f₂ θ₁ θ₂ g₁ g₂ (lambdaStateOfComponents α β γ)) =
        mode1Diag (fun n ↦ (f₁ n : ℂ)) β + mode2Diag (fun m ↦ (f₂ m : ℂ)) β +
          (g₂ : ℂ) • weightedCreate2 θ₂ γ ∧
      lambdaComp 2 (lambdaInteractionHI Δ f₁ f₂ θ₁ θ₂ g₁ g₂ (lambdaStateOfComponents α β γ)) =
        mode1Diag (fun n ↦ (f₁ n : ℂ)) γ + mode2Diag (fun m ↦ (f₂ m : ℂ)) γ +
          (Δ : ℂ) • γ + (g₁ : ℂ) • weightedAnnihilate1 θ₁ α +
          (g₂ : ℂ) • weightedAnnihilate2 θ₂ β := by
  refine ⟨?_, ?_, ?_⟩ <;> ext ⟨n, m⟩ <;>
    simp [lambdaInteractionHI_def, lambdaDipoleH1_def, lambdaStateOfComponents_def]
  ring

/-- Under $E_1 = 0$ and two-photon Raman resonance $\omega_1 = \omega_2 + E_2$, conjugating
$H_0 + H_1 - H_0'$ by $\exp(i t H_0')$ yields the strictly time-independent operator
`lambdaInteractionHI (E₃ - ω₁) f₁ f₂ θ₁ θ₂ g₁ g₂` for all $t \in \mathbb{R}$. -/
theorem lambdaRefUnitary_conj_eq_lambdaInteractionHI {ω₁ ω₂ E₁ E₂ E₃ : ℝ}
    (hE₁ : E₁ = 0) (hres : ω₁ = ω₂ + E₂) (f₁ f₂ θ₁ θ₂ : ℕ → ℝ) (g₁ g₂ t : ℝ) :
    lambdaRefUnitary ω₁ ω₂ E₂ t *
        (lambdaBareH0 ω₁ ω₂ E₁ E₂ E₃ + lambdaDipoleH1 f₁ f₂ θ₁ θ₂ g₁ g₂ -
          lambdaRefH0Prime ω₁ ω₂ E₂) *
        lambdaRefUnitary ω₁ ω₂ E₂ (-t) =
      lambdaInteractionHI (E₃ - ω₁) f₁ f₂ θ₁ θ₂ g₁ g₂ := by
  have hneg : ∀ x : ℝ, Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (x : ℂ)) =
      (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))⁻¹ := fun x ↦ by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  ext ψ ⟨n, m, j⟩
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.add_apply, lambdaRefUnitary_apply,
    lambdaRefH0Prime_def, lambdaBareH0_apply, lambdaDipoleH1_def, lambdaInteractionHI_def,
    Pi.add_apply, Pi.sub_apply]
  fin_cases j
  · cases n with
    | zero =>
      simp only [Fin.zero_eta, Fin.isValue, lambdaStateOfComponents_def, lambdaComp_apply,
        mode1Diag_apply, mode2Diag_apply, Pi.smul_apply, weightedCreate1_apply, ↓reduceIte,
        smul_zero, add_zero, hE₁, lambdaRefUnitary_apply, Pi.add_apply, hneg]
      field_simp [Complex.exp_ne_zero]; push_cast; ring
    | succ k =>
      have hp : ω₁ * ((k + 1 : ℕ) : ℝ) + ω₂ * (m : ℝ) + 0 = ω₁ * (k : ℝ) + ω₂ * (m : ℝ) + ω₁ := by
        push_cast; ring
      simp only [Fin.zero_eta, Fin.isValue, lambdaStateOfComponents_def, lambdaComp_apply,
        mode1Diag_apply, mode2Diag_apply, weightedCreate1_apply, Nat.succ_ne_zero, ↓reduceIte,
        Nat.succ_sub_one, hE₁, lambdaRefUnitary_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hneg, hp]
      field_simp [Complex.exp_ne_zero]; push_cast; ring
  · cases m with
    | zero =>
      simp only [Fin.mk_one, Fin.isValue, lambdaStateOfComponents_def, lambdaComp_apply,
        mode1Diag_apply, mode2Diag_apply, Pi.smul_apply, weightedCreate2_apply, ↓reduceIte,
        smul_zero, add_zero, lambdaRefUnitary_apply, Pi.add_apply, hneg]
      field_simp [Complex.exp_ne_zero]; push_cast; ring
    | succ k =>
      have hp : ω₁ * (n : ℝ) + ω₂ * ((k + 1 : ℕ) : ℝ) + E₂ =
          ω₁ * (n : ℝ) + ω₂ * (k : ℝ) + ω₁ := by rw [hres]; push_cast; ring
      simp only [Fin.mk_one, Fin.isValue, lambdaStateOfComponents_def, lambdaComp_apply,
        mode1Diag_apply, mode2Diag_apply, weightedCreate2_apply, Nat.succ_ne_zero, ↓reduceIte,
        Nat.succ_sub_one, lambdaRefUnitary_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hneg, hp]
      field_simp [Complex.exp_ne_zero]; push_cast; ring
  · have hp1 : ω₁ * ((n + 1 : ℕ) : ℝ) + ω₂ * (m : ℝ) + 0 = ω₁ * (n : ℝ) + ω₂ * (m : ℝ) + ω₁ := by
      push_cast; ring
    have hp2 : ω₁ * (n : ℝ) + ω₂ * ((m + 1 : ℕ) : ℝ) + E₂ = ω₁ * (n : ℝ) + ω₂ * (m : ℝ) + ω₁ := by
      rw [hres]; push_cast; ring
    simp only [Fin.reduceFinMk, Fin.isValue, lambdaStateOfComponents_def, lambdaComp_apply,
      mode1Diag_apply, mode2Diag_apply, weightedAnnihilate1_apply, weightedAnnihilate2_apply,
      lambdaRefUnitary_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hneg, hp1, hp2]
    field_simp [Complex.exp_ne_zero]; push_cast; ring

/-- Fock-atomic basis ket $|r, s, j\rangle$ on $\mathbb{N}^2 \times \mathrm{Fin}\,3$. -/
def lambdaBasisKet (r s : ℕ) (j : Fin 3) : ℕ × ℕ × Fin 3 → ℂ :=
  fun x ↦ if x = (r, s, j) then 1 else 0
/-- Pointwise evaluation of `lambdaBasisKet`. -/
@[simp] theorem lambdaBasisKet_apply (r s : ℕ) (j : Fin 3) (x : ℕ × ℕ × Fin 3) :
    lambdaBasisKet r s j x = if x = (r, s, j) then 1 else 0 := by rfl

/-- Embedding of $\mathbb{C}^3$ onto the closed three-state $\Lambda$-triplet
$\{|n, m, 1\rangle, |n - 1, m + 1, 2\rangle, |n - 1, m, 3\rangle\}$. -/
def lambdaBlockEmbed (n m : ℕ) : (Fin 3 → ℂ) →ₗ[ℂ] (ℕ × ℕ × Fin 3 → ℂ) where
  toFun c := c 0 • lambdaBasisKet n m 0 + c 1 • lambdaBasisKet (n - 1) (m + 1) 1 +
    c 2 • lambdaBasisKet (n - 1) m 2
  map_add' _ _ := by ext; simp [add_smul]; ring
  map_smul' _ _ := by ext; simp [mul_add]
/-- Definitional action of `lambdaBlockEmbed`. -/
theorem lambdaBlockEmbed_def (n m : ℕ) (c : Fin 3 → ℂ) :
    lambdaBlockEmbed n m c = c 0 • lambdaBasisKet n m 0 + c 1 • lambdaBasisKet (n - 1) (m + 1) 1 +
      c 2 • lambdaBasisKet (n - 1) m 2 := by rfl

/-- Photon-number-independent $3 \times 3$ Raman block matrix
$\begin{pmatrix} 0 & 0 & g_1 \\ 0 & 0 & g_2 \\ g_1 & g_2 & \Delta \end{pmatrix}$. -/
def lambdaBlockMatrix (g₁ g₂ Δ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![0, 0, (g₁ : ℂ)], ![0, 0, (g₂ : ℂ)], ![(g₁ : ℂ), (g₂ : ℂ), (Δ : ℂ)]]
/-- Definitional expansion of `lambdaBlockMatrix`. -/
theorem lambdaBlockMatrix_def (g₁ g₂ Δ : ℝ) :
    lambdaBlockMatrix g₁ g₂ Δ =
      ![![0, 0, (g₁ : ℂ)], ![0, 0, (g₂ : ℂ)], ![(g₁ : ℂ), (g₂ : ℂ), (Δ : ℂ)]] := by rfl

/-- Exact three-level $\Lambda$ block invariance and $(n, m)$-independence for arbitrary detuning
$\Delta$: under `susskindTheta` and $f_1 = f_2 = 0$, every active triplet $n \ge 1$ transforms via
`lambdaBlockMatrix g₁ g₂ Δ`. -/
theorem lambdaInteractionHI_lambdaBlockEmbed {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (Δ g₁ g₂ : ℝ)
    (c : Fin 3 → ℂ) :
    lambdaInteractionHI Δ 0 0 susskindTheta susskindTheta g₁ g₂ (lambdaBlockEmbed n m c) =
      lambdaBlockEmbed n m (lambdaBlockMatrix g₁ g₂ Δ *ᵥ c) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  rw [lambdaInteractionHI_def, LinearMap.add_apply, lambdaDipoleH1_def]
  ext ⟨r, s, j⟩
  rw [Pi.add_apply, lambdaBareH0_apply, lambdaBlockEmbed_def, lambdaBlockEmbed_def,
    lambdaBlockMatrix_def]
  fin_cases j
  · cases r with
    | zero =>
      simp [Fin.zero_eta, lambdaStateOfComponents_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
    | succ r' =>
      rcases eq_or_ne r' k with rfl | hr' <;> rcases eq_or_ne s m with rfl | hs <;>
        simp_all [Fin.zero_eta, lambdaStateOfComponents_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
  · cases s with
    | zero =>
      simp [Fin.mk_one, lambdaStateOfComponents_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    | succ s' =>
      rcases eq_or_ne r k with rfl | hr <;> rcases eq_or_ne s' m with rfl | hs' <;>
        simp_all [Fin.mk_one, lambdaStateOfComponents_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
  · rcases eq_or_ne r k with rfl | hr <;> rcases eq_or_ne s m with rfl | hs <;>
      simp_all [Fin.reduceFinMk, lambdaStateOfComponents_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
    ring

/-- Dark-state decoupling for arbitrary detuning $\Delta$: the superposition
$g_2 |n, m, 1\rangle - g_1 |n - 1, m + 1, 2\rangle$ lies in $\ker(\mathrm{lambdaBlockMatrix})$. -/
theorem lambdaBlockMatrix_mulVec_dark (g₁ g₂ Δ : ℝ) :
    lambdaBlockMatrix g₁ g₂ Δ *ᵥ ![(g₂ : ℂ), -(g₁ : ℂ), 0] = 0 := by
  ext i; fin_cases i <;> simp [lambdaBlockMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-! ### Adiabatic Elimination, Repaired Effective Raman Hamiltonian, and Literal Operators -/

/-- Large-detuning adiabatic-elimination relation
$\tilde{\gamma} = -\Delta^{-1}(g_1 A_1 \tilde{\alpha} + g_2 A_2 \tilde{\beta})$. -/
noncomputable def adiabaticGamma (Δ g₁ g₂ : ℝ) (θ₁ θ₂ : ℕ → ℝ) (α β : ℕ × ℕ → ℂ) : ℕ × ℕ → ℂ :=
  -((Δ⁻¹ : ℝ) : ℂ) • ((g₁ : ℂ) • weightedAnnihilate1 θ₁ α + (g₂ : ℂ) • weightedAnnihilate2 θ₂ β)
/-- Definitional expansion of `adiabaticGamma`. -/
theorem adiabaticGamma_def (Δ g₁ g₂ : ℝ) (θ₁ θ₂ : ℕ → ℝ) (α β : ℕ × ℕ → ℂ) :
    adiabaticGamma Δ g₁ g₂ θ₁ θ₂ α β =
      -((Δ⁻¹ : ℝ) : ℂ) •
        ((g₁ : ℂ) • weightedAnnihilate1 θ₁ α + (g₂ : ℂ) • weightedAnnihilate2 θ₂ β) := by rfl
/-- Pointwise evaluation of `adiabaticGamma`. -/
@[simp] theorem adiabaticGamma_apply (Δ g₁ g₂ : ℝ) (θ₁ θ₂ : ℕ → ℝ) (α β : ℕ × ℕ → ℂ) (n m : ℕ) :
    adiabaticGamma Δ g₁ g₂ θ₁ θ₂ α β (n, m) =
      -((Δ⁻¹ : ℝ) : ℂ) *
        ((g₁ : ℂ) * weightedAnnihilate1 θ₁ α (n, m) +
          (g₂ : ℂ) * weightedAnnihilate2 θ₂ β (n, m)) := by rfl

/-- Assembly of a two-level state from two-mode components $(\tilde{\alpha}, \tilde{\beta})$. -/
def twoLevelStateOfComponents (α β : ℕ × ℕ → ℂ) : ℕ × ℕ × Fin 2 → ℂ :=
  fun ⟨n, m, j⟩ ↦ if j = 0 then α (n, m) else β (n, m)
/-- Definitional expansion of `twoLevelStateOfComponents`. -/
theorem twoLevelStateOfComponents_def (α β : ℕ × ℕ → ℂ) (n m : ℕ) (j : Fin 2) :
    twoLevelStateOfComponents α β (n, m, j) = if j = 0 then α (n, m) else β (n, m) := by rfl

/-- Component projection of a two-level state onto atomic level $j \in \mathrm{Fin}\,2$. -/
def twoLevelComp (j : Fin 2) : (ℕ × ℕ × Fin 2 → ℂ) →ₗ[ℂ] (ℕ × ℕ → ℂ) where
  toFun ψ nm := ψ (nm.1, nm.2, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Pointwise evaluation of `twoLevelComp`. -/
@[simp] theorem twoLevelComp_apply (j : Fin 2) (ψ : ℕ × ℕ × Fin 2 → ℂ) (n m : ℕ) :
    twoLevelComp j ψ (n, m) = ψ (n, m, j) := by rfl

/-- Repaired pure two-level Raman Hamiltonian
$H_{\mathrm{eff,rep}} = -(g_1 g_2 / \Delta)(A_1^\dagger A_2 \sigma_{12} +
A_1 A_2^\dagger \sigma_{21})$. -/
noncomputable def ramanEffRepaired (Δ : ℝ) (θ₁ θ₂ : ℕ → ℝ) (g₁ g₂ : ℝ) :
    (ℕ × ℕ × Fin 2 → ℂ) →ₗ[ℂ] (ℕ × ℕ × Fin 2 → ℂ) :=
  -((g₁ * g₂ / Δ : ℝ) : ℂ) •
    (levelTrans 0 1 (weightedCreate1 θ₁ * weightedAnnihilate2 θ₂) +
      levelTrans 1 0 (weightedAnnihilate1 θ₁ * weightedCreate2 θ₂))
/-- Definitional action of `ramanEffRepaired`. -/
theorem ramanEffRepaired_def (Δ : ℝ) (θ₁ θ₂ : ℕ → ℝ) (g₁ g₂ : ℝ) (ψ : ℕ × ℕ × Fin 2 → ℂ) :
    ramanEffRepaired Δ θ₁ θ₂ g₁ g₂ ψ = twoLevelStateOfComponents
      (-(((g₁ * g₂ / Δ : ℝ) : ℂ) •
        (weightedCreate1 θ₁ * weightedAnnihilate2 θ₂) (twoLevelComp 1 ψ)))
      (-(((g₁ * g₂ / Δ : ℝ) : ℂ) •
        (weightedAnnihilate1 θ₁ * weightedCreate2 θ₂) (twoLevelComp 0 ψ))) := by
  ext ⟨n, m, j⟩; fin_cases j <;> dsimp only [twoLevelComp] <;>
    simp [ramanEffRepaired, twoLevelStateOfComponents_def]
/-- Pointwise evaluation of `ramanEffRepaired` on `twoLevelStateOfComponents α β`. -/
@[simp] theorem ramanEffRepaired_components (Δ : ℝ) (θ₁ θ₂ : ℕ → ℝ) (g₁ g₂ : ℝ)
    (α β : ℕ × ℕ → ℂ) :
    twoLevelComp 0 (ramanEffRepaired Δ θ₁ θ₂ g₁ g₂ (twoLevelStateOfComponents α β)) =
        -(((g₁ * g₂ / Δ : ℝ) : ℂ) • (weightedCreate1 θ₁ * weightedAnnihilate2 θ₂) β) ∧
      twoLevelComp 1 (ramanEffRepaired Δ θ₁ θ₂ g₁ g₂ (twoLevelStateOfComponents α β)) =
        -(((g₁ * g₂ / Δ : ℝ) : ℂ) • (weightedAnnihilate1 θ₁ * weightedCreate2 θ₂) α) := by
  have h0 : twoLevelComp 0 (twoLevelStateOfComponents α β) = α := rfl
  have h1 : twoLevelComp 1 (twoLevelStateOfComponents α β) = β := rfl
  rw [ramanEffRepaired_def, h0, h1]
  constructor <;> ext ⟨n, m⟩ <;> simp [twoLevelStateOfComponents_def]

/-- Repaired uncompensated two-level effective Hamiltonian obtained by substituting
`adiabaticGamma` into the exact three-component Schrödinger system. -/
noncomputable def ramanUncompEffRepaired (Δ : ℝ) (f₁ f₂ θ₁ θ₂ : ℕ → ℝ) (g₁ g₂ : ℝ) :
    (ℕ × ℕ × Fin 2 → ℂ) →ₗ[ℂ] (ℕ × ℕ × Fin 2 → ℂ) :=
  levelTrans 0 0 (mode1Diag (fun n ↦ (f₁ n : ℂ)) + mode2Diag (fun m ↦ (f₂ m : ℂ)) -
      ((g₁ ^ 2 / Δ : ℝ) : ℂ) • (weightedCreate1 θ₁ * weightedAnnihilate1 θ₁)) +
    levelTrans 1 1 (mode1Diag (fun n ↦ (f₁ n : ℂ)) + mode2Diag (fun m ↦ (f₂ m : ℂ)) -
      ((g₂ ^ 2 / Δ : ℝ) : ℂ) • (weightedCreate2 θ₂ * weightedAnnihilate2 θ₂)) +
    ramanEffRepaired Δ θ₁ θ₂ g₁ g₂
/-- Definitional action of `ramanUncompEffRepaired`. -/
theorem ramanUncompEffRepaired_def (Δ : ℝ) (f₁ f₂ θ₁ θ₂ : ℕ → ℝ) (g₁ g₂ : ℝ)
    (ψ : ℕ × ℕ × Fin 2 → ℂ) :
    ramanUncompEffRepaired Δ f₁ f₂ θ₁ θ₂ g₁ g₂ ψ = twoLevelStateOfComponents
      (mode1Diag (fun n ↦ (f₁ n : ℂ)) (twoLevelComp 0 ψ) +
        mode2Diag (fun m ↦ (f₂ m : ℂ)) (twoLevelComp 0 ψ) -
        ((g₁ ^ 2 / Δ : ℝ) : ℂ) •
          (weightedCreate1 θ₁ * weightedAnnihilate1 θ₁) (twoLevelComp 0 ψ) -
        ((g₁ * g₂ / Δ : ℝ) : ℂ) •
          (weightedCreate1 θ₁ * weightedAnnihilate2 θ₂) (twoLevelComp 1 ψ))
      (mode1Diag (fun n ↦ (f₁ n : ℂ)) (twoLevelComp 1 ψ) +
        mode2Diag (fun m ↦ (f₂ m : ℂ)) (twoLevelComp 1 ψ) -
        ((g₂ ^ 2 / Δ : ℝ) : ℂ) •
          (weightedCreate2 θ₂ * weightedAnnihilate2 θ₂) (twoLevelComp 1 ψ) -
        ((g₁ * g₂ / Δ : ℝ) : ℂ) •
          (weightedAnnihilate1 θ₁ * weightedCreate2 θ₂) (twoLevelComp 0 ψ)) := by
  ext ⟨n, m, j⟩; fin_cases j <;>
    simp [ramanUncompEffRepaired, ramanEffRepaired, twoLevelComp, twoLevelStateOfComponents_def] <;>
    ring

/-- Substituting `adiabaticGamma` into the exact three-level $(\tilde{\alpha}, \tilde{\beta})$
equations yields the exact `ramanUncompEffRepaired` components. -/
theorem adiabatic_elimination_eq_ramanUncompEffRepaired (Δ : ℝ) (f₁ f₂ θ₁ θ₂ : ℕ → ℝ)
    (g₁ g₂ : ℝ) (α β : ℕ × ℕ → ℂ) :
    let γ := adiabaticGamma Δ g₁ g₂ θ₁ θ₂ α β
    lambdaComp 0 (lambdaInteractionHI Δ f₁ f₂ θ₁ θ₂ g₁ g₂ (lambdaStateOfComponents α β γ)) =
        twoLevelComp 0 (ramanUncompEffRepaired Δ f₁ f₂ θ₁ θ₂ g₁ g₂
          (twoLevelStateOfComponents α β)) ∧
      lambdaComp 1 (lambdaInteractionHI Δ f₁ f₂ θ₁ θ₂ g₁ g₂ (lambdaStateOfComponents α β γ)) =
        twoLevelComp 1 (ramanUncompEffRepaired Δ f₁ f₂ θ₁ θ₂ g₁ g₂
          (twoLevelStateOfComponents α β)) := by
  intro γ
  have hcomm := weightedCreate2_mul_weightedAnnihilate1 θ₁ θ₂
  have hts0 : twoLevelComp 0 (twoLevelStateOfComponents α β) = α := rfl
  have hts1 : twoLevelComp 1 (twoLevelStateOfComponents α β) = β := rfl
  constructor
  · ext ⟨n, m⟩
    rw [ramanUncompEffRepaired_def, hts0, hts1, twoLevelComp_apply, twoLevelStateOfComponents_def,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp only [γ, adiabaticGamma_def, (lambdaInteractionHI_components Δ f₁ f₂ θ₁ θ₂ g₁ g₂ α β _).1,
      map_smul, map_add, mul_apply_eq_comp, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  · ext ⟨n, m⟩
    have h21 : weightedCreate2 θ₂ (weightedAnnihilate1 θ₁ α) (n, m) =
        weightedAnnihilate1 θ₁ (weightedCreate2 θ₂ α) (n, m) :=
      congrFun (LinearMap.congr_fun hcomm α) (n, m)
    rw [ramanUncompEffRepaired_def, hts0, hts1, twoLevelComp_apply, twoLevelStateOfComponents_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]
    simp only [γ, adiabaticGamma_def,
      (lambdaInteractionHI_components Δ f₁ f₂ θ₁ θ₂ g₁ g₂ α β _).2.1, map_smul, map_add,
      mul_apply_eq_comp, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [h21]; push_cast; ring

/-- State-selective Stark-shift compensation profile
$f_k(r) = \mathbf{1}_{r \ge 1}\,(g_k^2 / \Delta)\,r\,\theta_k(r - 1)^2$. -/
noncomputable def starkCompPotential (Δ g : ℝ) (θ : ℕ → ℝ) (r : ℕ) : ℝ :=
  if r = 0 then 0 else (g ^ 2 / Δ) * (r : ℝ) * θ (r - 1) ^ 2
/-- Definitional expansion of `starkCompPotential`. -/
theorem starkCompPotential_def (Δ g : ℝ) (θ : ℕ → ℝ) (r : ℕ) :
    starkCompPotential Δ g θ r =
      if r = 0 then 0 else (g ^ 2 / Δ) * (r : ℝ) * θ (r - 1) ^ 2 := by rfl
/-- Under `susskindTheta`, `starkCompPotential` equals $\mathbf{1}_{r \ge 1}\,g^2 / \Delta$. -/
@[simp] theorem starkCompPotential_susskindTheta (Δ g : ℝ) (r : ℕ) :
    starkCompPotential Δ g susskindTheta r = if r = 0 then 0 else g ^ 2 / Δ := by
  cases r with
  | zero => simp [starkCompPotential_def]
  | succ k =>
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp [starkCompPotential_def, susskindTheta_def, inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1), Nat.cast_add, Nat.cast_one, hk]

/-- Adding state-selective Stark compensation cancels the diagonal Stark shifts identically on the
entire two-mode space, reducing to `ramanEffRepaired`. -/
theorem ramanUncompEffRepaired_stateSelective_starkComp (Δ g₁ g₂ : ℝ) (θ₁ θ₂ : ℕ → ℝ)
    (ψ : ℕ × ℕ × Fin 2 → ℂ) :
    ramanUncompEffRepaired Δ 0 0 θ₁ θ₂ g₁ g₂ ψ +
        twoLevelStateOfComponents
          (mode1Diag (fun n ↦ (starkCompPotential Δ g₁ θ₁ n : ℂ)) (twoLevelComp 0 ψ))
          (mode2Diag (fun m ↦ (starkCompPotential Δ g₂ θ₂ m : ℂ)) (twoLevelComp 1 ψ)) =
      ramanEffRepaired Δ θ₁ θ₂ g₁ g₂ ψ := by
  ext ⟨n, m, j⟩; rw [Pi.add_apply, ramanUncompEffRepaired_def, ramanEffRepaired_def]
  fin_cases j
  · cases n with
    | zero => simp [twoLevelStateOfComponents_def, starkCompPotential_def, weightedCreate1_apply]
    | succ k =>
      simp only [Fin.zero_eta, Fin.isValue, twoLevelStateOfComponents_def, ↓reduceIte,
        Pi.sub_apply, Pi.add_apply, mode1Diag_apply, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
        mode2Diag_apply, add_zero, zero_sub, Pi.smul_apply, mul_apply_eq_comp,
        weightedCreate1_apply, Nat.succ_ne_zero, Nat.succ_sub_one, weightedAnnihilate1_apply,
        twoLevelComp_apply, smul_eq_mul, starkCompPotential_def, Pi.neg_apply]
      have hsq : (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) *
          ((θ₁ k : ℂ) * ((θ₁ k : ℂ) * ((Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * ψ (k + 1, m, 0)))) =
          (((k + 1 : ℕ) : ℝ) : ℂ) * (θ₁ k : ℂ) ^ 2 * ψ (k + 1, m, 0) := by
        calc _ = ((Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ)) *
              (θ₁ k : ℂ) ^ 2 * ψ (k + 1, m, 0) := by ring
          _ = _ := by rw [csqrt_nat_mul_self, Complex.ofReal_natCast]
      rw [hsq]; push_cast; ring
  · cases m with
    | zero => simp [twoLevelStateOfComponents_def, starkCompPotential_def, weightedCreate2_apply]
    | succ k =>
      simp only [Fin.mk_one, Fin.isValue, twoLevelStateOfComponents_def, one_ne_zero, ↓reduceIte,
        Pi.sub_apply, Pi.add_apply, mode1Diag_apply, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
        mode2Diag_apply, add_zero, zero_sub, Pi.smul_apply, mul_apply_eq_comp,
        weightedCreate2_apply, Nat.succ_ne_zero, Nat.succ_sub_one, weightedAnnihilate2_apply,
        twoLevelComp_apply, smul_eq_mul, starkCompPotential_def, Pi.neg_apply]
      have hsq : (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) *
          ((θ₂ k : ℂ) * ((θ₂ k : ℂ) * ((Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * ψ (n, k + 1, 1)))) =
          (((k + 1 : ℕ) : ℝ) : ℂ) * (θ₂ k : ℂ) ^ 2 * ψ (n, k + 1, 1) := by
        calc _ = ((Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ)) *
              (θ₂ k : ℂ) ^ 2 * ψ (n, k + 1, 1) := by ring
          _ = _ := by rw [csqrt_nat_mul_self, Complex.ofReal_natCast]
      rw [hsq]; push_cast; ring

/-- Embedding of $\mathbb{C}^2$ onto the active two-level Raman doublet
$\{|n, m, 1\rangle, |n - 1, m + 1, 2\rangle\}$. -/
def ramanTwoLevelBlockEmbed (n m : ℕ) : (Fin 2 → ℂ) →ₗ[ℂ] (ℕ × ℕ × Fin 2 → ℂ) where
  toFun c x := if x = (n, m, 0) then c 0 else if x = (n - 1, m + 1, 1) then c 1 else 0
  map_add' _ _ := by ext x; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext x; dsimp; split_ifs <;> simp
/-- Pointwise evaluation of `ramanTwoLevelBlockEmbed`. -/
@[simp] theorem ramanTwoLevelBlockEmbed_apply (n m : ℕ) (c : Fin 2 → ℂ) (x : ℕ × ℕ × Fin 2) :
    ramanTwoLevelBlockEmbed n m c x =
      if x = (n, m, 0) then c 0 else if x = (n - 1, m + 1, 1) then c 1 else 0 := by rfl

/-- On every active doublet $n \ge 1$, `ramanEffRepaired` acts by the $(n, m)$-independent matrix
$-(g_1 g_2 / \Delta)\,\sigma_x$, and when $g_1 = g_2 = g$ with $f_1 = f_2 = 0$,
`ramanUncompEffRepaired` differs from `ramanEffRepaired` only by the uniform scalar shift
$-(g^2 / \Delta)$. -/
theorem ramanUncompEffRepaired_active_block_eq {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (Δ g₁ g₂ : ℝ)
    (c : Fin 2 → ℂ) :
    ramanEffRepaired Δ susskindTheta susskindTheta g₁ g₂ (ramanTwoLevelBlockEmbed n m c) =
        ramanTwoLevelBlockEmbed n m
          (![![0, -((g₁ * g₂ / Δ : ℝ) : ℂ)], ![-((g₁ * g₂ / Δ : ℝ) : ℂ), 0]] *ᵥ c) ∧
      ramanUncompEffRepaired Δ 0 0 susskindTheta susskindTheta g₁ g₁
          (ramanTwoLevelBlockEmbed n m c) =
        ramanEffRepaired Δ susskindTheta susskindTheta g₁ g₁ (ramanTwoLevelBlockEmbed n m c) -
          ((g₁ ^ 2 / Δ : ℝ) : ℂ) • ramanTwoLevelBlockEmbed n m c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  constructor
  · ext ⟨r, s, j⟩
    rw [ramanEffRepaired_def, twoLevelStateOfComponents_def, ramanTwoLevelBlockEmbed_apply]
    fin_cases j
    · cases r with
      | zero => simp [Fin.zero_eta]
      | succ r' =>
        rcases eq_or_ne r' k with rfl | hr' <;> rcases eq_or_ne s m with rfl | hs <;>
          simp_all [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · cases s with
      | zero => simp [Fin.mk_one]
      | succ s' =>
        rcases eq_or_ne r k with rfl | hr <;> rcases eq_or_ne s' m with rfl | hs' <;>
          simp_all [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext ⟨r, s, j⟩
    rw [ramanUncompEffRepaired_def, ramanEffRepaired_def, Pi.sub_apply, Pi.smul_apply,
      twoLevelStateOfComponents_def, twoLevelStateOfComponents_def]
    fin_cases j
    · cases r with
      | zero => simp [Fin.zero_eta]
      | succ r' => simp [Fin.zero_eta]; ring
    · cases s with
      | zero => simp [Fin.mk_one]
      | succ s' => simp [Fin.mk_one]; ring

/-- Literal non-Hermitian left-distributed three-level dipole operator. -/
noncomputable def lambdaDipoleH1Literal (f₁ f₂ θ₁ θ₂ : ℕ → ℝ) (g₁ g₂ : ℝ) :
    (ℕ × ℕ × Fin 3 → ℂ) →ₗ[ℂ] (ℕ × ℕ × Fin 3 → ℂ) :=
  (∑ j : Fin 3, levelTrans j j (mode1Diag (fun n ↦ (f₁ n : ℂ)) + mode2Diag (fun m ↦ (f₂ m : ℂ)))) +
    (g₁ : ℂ) • (levelTrans 2 0 (weightedAnnihilate1 θ₁) +
      levelTrans 0 2 (mode1Diag (fun n ↦ (θ₁ n : ℂ)) * mode1Create)) +
    (g₂ : ℂ) • (levelTrans 2 1 (weightedAnnihilate2 θ₂) +
      levelTrans 1 2 (mode2Diag (fun m ↦ (θ₂ m : ℂ)) * mode2Create))
/-- Definitional action of `lambdaDipoleH1Literal`. -/
theorem lambdaDipoleH1Literal_def (f₁ f₂ θ₁ θ₂ : ℕ → ℝ) (g₁ g₂ : ℝ) (ψ : ℕ × ℕ × Fin 3 → ℂ) :
    lambdaDipoleH1Literal f₁ f₂ θ₁ θ₂ g₁ g₂ ψ = lambdaStateOfComponents
      (mode1Diag (fun n ↦ (f₁ n : ℂ)) (lambdaComp 0 ψ) +
        mode2Diag (fun m ↦ (f₂ m : ℂ)) (lambdaComp 0 ψ) +
        (g₁ : ℂ) • (mode1Diag (fun n ↦ (θ₁ n : ℂ)) * mode1Create) (lambdaComp 2 ψ))
      (mode1Diag (fun n ↦ (f₁ n : ℂ)) (lambdaComp 1 ψ) +
        mode2Diag (fun m ↦ (f₂ m : ℂ)) (lambdaComp 1 ψ) +
        (g₂ : ℂ) • (mode2Diag (fun m ↦ (θ₂ m : ℂ)) * mode2Create) (lambdaComp 2 ψ))
      (mode1Diag (fun n ↦ (f₁ n : ℂ)) (lambdaComp 2 ψ) +
        mode2Diag (fun m ↦ (f₂ m : ℂ)) (lambdaComp 2 ψ) +
        (g₁ : ℂ) • weightedAnnihilate1 θ₁ (lambdaComp 0 ψ) +
        (g₂ : ℂ) • weightedAnnihilate2 θ₂ (lambdaComp 1 ψ)) := by
  ext ⟨n, m, j⟩; fin_cases j <;> dsimp only [lambdaComp] <;>
    simp [lambdaDipoleH1Literal, Fin.sum_univ_three, lambdaStateOfComponents_def]

/-- Literal non-Hermitian interaction-picture operator $\Delta |3\rangle\langle 3|_S +
H_{1,\mathrm{lit}}$. -/
noncomputable def lambdaInteractionHILiteral (Δ : ℝ) (f₁ f₂ θ₁ θ₂ : ℕ → ℝ) (g₁ g₂ : ℝ) :
    (ℕ × ℕ × Fin 3 → ℂ) →ₗ[ℂ] (ℕ × ℕ × Fin 3 → ℂ) :=
  lambdaBareH0 0 0 0 0 Δ + lambdaDipoleH1Literal f₁ f₂ θ₁ θ₂ g₁ g₂
/-- Definitional expansion of `lambdaInteractionHILiteral`. -/
theorem lambdaInteractionHILiteral_def (Δ : ℝ) (f₁ f₂ θ₁ θ₂ : ℕ → ℝ) (g₁ g₂ : ℝ) :
    lambdaInteractionHILiteral Δ f₁ f₂ θ₁ θ₂ g₁ g₂ =
      lambdaBareH0 0 0 0 0 Δ + lambdaDipoleH1Literal f₁ f₂ θ₁ θ₂ g₁ g₂ := by rfl

/-- Literal swapped-transition effective Hamiltonian $H'_{\mathrm{eff,lit}}$. -/
noncomputable def ramanUncompEffLiteral (Δ : ℝ) (f₁ f₂ θ₁ θ₂ : ℕ → ℝ) (g₁ g₂ : ℝ) :
    (ℕ × ℕ × Fin 2 → ℂ) →ₗ[ℂ] (ℕ × ℕ × Fin 2 → ℂ) :=
  let diagSum := mode1Diag (fun n ↦ ((f₁ n - (g₁ ^ 2 / Δ) * θ₁ n ^ 2 : ℝ) : ℂ)) +
    mode2Diag (fun m ↦ ((f₂ m - (g₂ ^ 2 / Δ) * θ₂ m ^ 2 : ℝ) : ℂ))
  (∑ j : Fin 2, levelTrans j j diagSum) -
    ((g₁ * g₂ / Δ : ℝ) : ℂ) •
      (levelTrans 0 1 (mode2Diag (fun m ↦ (θ₂ m : ℂ)) * mode2Create * mode1Annihilate *
          mode1Diag (fun n ↦ (θ₁ n : ℂ))) +
        levelTrans 1 0 (mode1Diag (fun n ↦ (θ₁ n : ℂ)) * mode1Create * mode2Annihilate *
          mode2Diag (fun m ↦ (θ₂ m : ℂ))))
/-- Definitional action of `ramanUncompEffLiteral`. -/
theorem ramanUncompEffLiteral_def (Δ : ℝ) (f₁ f₂ θ₁ θ₂ : ℕ → ℝ) (g₁ g₂ : ℝ)
    (ψ : ℕ × ℕ × Fin 2 → ℂ) :
    ramanUncompEffLiteral Δ f₁ f₂ θ₁ θ₂ g₁ g₂ ψ =
      twoLevelStateOfComponents
        ((mode1Diag (fun n ↦ ((f₁ n - (g₁ ^ 2 / Δ) * θ₁ n ^ 2 : ℝ) : ℂ)) +
            mode2Diag (fun m ↦ ((f₂ m - (g₂ ^ 2 / Δ) * θ₂ m ^ 2 : ℝ) : ℂ)))
            (twoLevelComp 0 ψ) -
          ((g₁ * g₂ / Δ : ℝ) : ℂ) •
            (mode2Diag (fun m ↦ (θ₂ m : ℂ)) * mode2Create * mode1Annihilate *
              mode1Diag (fun n ↦ (θ₁ n : ℂ))) (twoLevelComp 1 ψ))
        ((mode1Diag (fun n ↦ ((f₁ n - (g₁ ^ 2 / Δ) * θ₁ n ^ 2 : ℝ) : ℂ)) +
            mode2Diag (fun m ↦ ((f₂ m - (g₂ ^ 2 / Δ) * θ₂ m ^ 2 : ℝ) : ℂ)))
            (twoLevelComp 1 ψ) -
          ((g₁ * g₂ / Δ : ℝ) : ℂ) •
            (mode1Diag (fun n ↦ (θ₁ n : ℂ)) * mode1Create * mode2Annihilate *
              mode2Diag (fun m ↦ (θ₂ m : ℂ))) (twoLevelComp 0 ψ)) := by
  ext ⟨n, m, j⟩; fin_cases j <;> simp [ramanUncompEffLiteral, Fin.sum_univ_two,
    twoLevelStateOfComponents_def]

/-- Literal compensated effective Hamiltonian $H_{\mathrm{eff,lit}}$ with swapped transitions. -/
noncomputable def ramanEffLiteral (Δ : ℝ) (θ₁ θ₂ : ℕ → ℝ) (g₁ g₂ : ℝ) :
    (ℕ × ℕ × Fin 2 → ℂ) →ₗ[ℂ] (ℕ × ℕ × Fin 2 → ℂ) :=
  ramanUncompEffLiteral Δ (fun n ↦ (g₁ ^ 2 / Δ) * θ₁ n ^ 2)
    (fun m ↦ (g₂ ^ 2 / Δ) * θ₂ m ^ 2) θ₁ θ₂ g₁ g₂
/-- Definitional expansion of `ramanEffLiteral`. -/
theorem ramanEffLiteral_def (Δ : ℝ) (θ₁ θ₂ : ℕ → ℝ) (g₁ g₂ : ℝ) :
    ramanEffLiteral Δ θ₁ θ₂ g₁ g₂ =
      ramanUncompEffLiteral Δ (fun n ↦ (g₁ ^ 2 / Δ) * θ₁ n ^ 2)
        (fun m ↦ (g₂ ^ 2 / Δ) * θ₂ m ^ 2) θ₁ θ₂ g₁ g₂ := by rfl

/-- Literal swapped Susskind–Glogower Raman operator
$g (A_1 A_2^\dagger \sigma_{12} + A_1^\dagger A_2 \sigma_{21})$. -/
noncomputable def ramanSusskindEffLiteral (g : ℝ) :
    (ℕ × ℕ × Fin 2 → ℂ) →ₗ[ℂ] (ℕ × ℕ × Fin 2 → ℂ) :=
  (g : ℂ) •
    (levelTrans 0 1 (weightedAnnihilate1 susskindTheta * weightedCreate2 susskindTheta) +
      levelTrans 1 0 (weightedCreate1 susskindTheta * weightedAnnihilate2 susskindTheta))
/-- Definitional action of `ramanSusskindEffLiteral`. -/
theorem ramanSusskindEffLiteral_def (g : ℝ) (ψ : ℕ × ℕ × Fin 2 → ℂ) :
    ramanSusskindEffLiteral g ψ = twoLevelStateOfComponents
      ((g : ℂ) • (weightedAnnihilate1 susskindTheta * weightedCreate2 susskindTheta)
        (twoLevelComp 1 ψ))
      ((g : ℂ) • (weightedCreate1 susskindTheta * weightedAnnihilate2 susskindTheta)
        (twoLevelComp 0 ψ)) := by
  ext ⟨n, m, j⟩; fin_cases j <;> simp [ramanSusskindEffLiteral, twoLevelStateOfComponents_def]
/-- Pointwise evaluation of `ramanSusskindEffLiteral` on `twoLevelStateOfComponents α β`. -/
@[simp] theorem ramanSusskindEffLiteral_components (g : ℝ) (α β : ℕ × ℕ → ℂ) :
    twoLevelComp 0 (ramanSusskindEffLiteral g (twoLevelStateOfComponents α β)) =
        (g : ℂ) • (weightedAnnihilate1 susskindTheta * weightedCreate2 susskindTheta) β ∧
      twoLevelComp 1 (ramanSusskindEffLiteral g (twoLevelStateOfComponents α β)) =
        (g : ℂ) • (weightedCreate1 susskindTheta * weightedAnnihilate2 susskindTheta) α := by
  rw [ramanSusskindEffLiteral_def]
  constructor <;> ext ⟨n, m⟩ <;> simp [twoLevelStateOfComponents_def]

end Papers.arxiv_2106_01193
