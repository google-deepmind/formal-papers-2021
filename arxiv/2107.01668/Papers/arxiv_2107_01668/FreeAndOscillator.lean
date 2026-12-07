module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rahul Ghosh,
"Position-dependent mass Dirac equation and local Fermi velocity",
arXiv:2107.01668 (v2), https://arxiv.org/abs/2107.01668,
DOI: https://doi.org/10.1088/1751-8121/ac3ce0.
Original paper copyright (c) 2021 Rahul Ghosh, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Papers.arxiv_2107_01668.PositionDependentMass

/-!
# Free-Particle Square-Well Transformation and Shifted Half-Harmonic Oscillator

This module formalizes Sections 5.1 and 5.2 of Rahul Ghosh, *Position-dependent mass Dirac
equation and local Fermi velocity* (`arXiv:2107.01668v2`, `main.tex`,
lines 212–267), together with the physicists' Hermite polynomial API reused in Section 6:

1. **Section 5.1 (Free Particle / Infinite Square Well, lines 214–248)**:
   - Constant superpotential $W(x) = \omega_0$ and quadratic Fermi velocity $v_f(x) = a^2 x^2 + 1$,
     yielding constant partner potentials $V_\pm(x) = \omega_0^2$ (Eq. (5.1)).
   - Bijective point canonical transformation $y(x) = \frac{1}{a} \arctan(a x)$ from $\mathbb{R}$
     onto $(-\frac{\pi}{2a}, \frac{\pi}{2a})$.
   - Compiled discrepancy theorem and repaired Helmholtz equation for Eq. (5.2) ($-k^2 \Phi_\pm$
     versus printed $+k^2 \Phi_\pm$).
   - Exact Dirichlet boundary conditions, $L^2(-\frac{\pi}{2a}, \frac{\pi}{2a})$ normalization,
     discrete spectrum $E_n^2 = a^2 n^2 + m_0^2 v_0^4 + \omega_0^2$ (Eqs. (5.3)–(5.4)), and
     physical $x$-space PDM Dirac eigenfunctions $\psi_n(x, a)$ (Eq. (5.5)).
2. **Physicists' Hermite Polynomials**:
   - Algebraic polynomial family `hermitePhysPoly : ℕ → ℤ[X]`, rescaling identity with Mathlib's
     probabilists' `Polynomial.hermite`, Appell derivative rule, three-term recurrence, Hermite
     differential equation, odd-index vanishing at $0$, and scaled Hermite-Gaussian oscillator ODE.
3. **Section 5.2 (Shifted Harmonic Oscillator / Morse Potential, lines 249–267)**:
   - Exponential superpotential $W(x) = a e^{\alpha x} + b$ and damped Fermi velocity
     $v_f(x) = v_0 e^{-\alpha x}$, yielding the Morse partner potentials $V_\pm(x)$ and, under
     the half-line map $y(x) = \frac{1}{v_0 \alpha} e^{\alpha x} \in (0, \infty)$, the shifted
     half-harmonic oscillator (Eqs. (5.6)–(5.7)).
   - Compiled discrepancy theorem for the printed oscillator scale $y_0 = \sqrt{2/\omega}$ and
     shift $\pm \frac{1}{2}\omega^2$ in Eq. (5.8)/line 265, together with the exact repaired
     scale $y_0 = \sqrt{\sqrt{2}/\omega} = 1/\sqrt{v_0 a \alpha}$, odd-$n$ half-line boundary
     condition $\Phi_n(0) = 0$, exact eigenvalues $E_{n,\pm}^2 = \sqrt{2}\,\omega(n + \frac{1}{2})
     \pm \frac{1}{\sqrt{2}}\omega + m_0^2 v_0^4$, and full-line PDM Dirac eigenstates.
-/

public section

namespace Papers.arxiv_2107_01668

noncomputable section

open MeasureTheory Polynomial Set

/-! ### Section 5.1: Free Particle and Infinite Square Well (Eqs. (5.1)–(5.5)) -/

/-- Quadratic Fermi velocity profile $v_f(x) = a^2 x^2 + 1$ (`main.tex`, line 215). -/
def freeParticleVelocity (a x : ℝ) : ℝ :=
  a ^ 2 * x ^ 2 + 1

/-- Constant pseudoscalar superpotential $W(x) = \omega_0$ (`main.tex`, line 215). -/
def freeParticleSuperpotential (ω₀ _ : ℝ) : ℝ :=
  ω₀

@[simp]
theorem freeParticleVelocity_apply (a x : ℝ) :
    freeParticleVelocity a x = a ^ 2 * x ^ 2 + 1 := by rfl

@[simp]
theorem freeParticleSuperpotential_apply (ω₀ x : ℝ) :
    freeParticleSuperpotential ω₀ x = ω₀ := by rfl

/-- Constant partner SUSY potentials $V_\pm(x) = \omega_0^2$ (`main.tex`, Eq. (5.1), line 217). -/
theorem freeParticle_susyPartnerPotentials (a ω₀ x : ℝ) :
    extendedSusyPartnerPlus (freeParticleVelocity a) (freeParticleSuperpotential ω₀) x =
        ω₀ ^ 2 ∧
      extendedSusyPartnerMinus (freeParticleVelocity a) (freeParticleSuperpotential ω₀) x =
        ω₀ ^ 2 := by
  have hd : deriv (freeParticleSuperpotential ω₀) x = 0 := deriv_const x ω₀
  constructor
  · rw [extendedSusyPartnerPlus_apply, freeParticleSuperpotential_apply, hd]; ring
  · rw [extendedSusyPartnerMinus_apply, freeParticleSuperpotential_apply, hd]; ring

/-- Point canonical coordinate $y(x) = \frac{1}{a} \arctan(a x)$ (`main.tex`, line 220). -/
def freeParticleCoord (a x : ℝ) : ℝ :=
  1 / a * Real.arctan (a * x)

@[simp]
theorem freeParticleCoord_apply (a x : ℝ) :
    freeParticleCoord a x = 1 / a * Real.arctan (a * x) := by rfl

/-- Exact point-canonical derivative $y'(x) = \frac{1}{a^2 x^2 + 1} = \frac{1}{v_f(x)}$
when $a \neq 0$. -/
theorem hasDerivAt_freeParticleCoord {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (freeParticleCoord a) (1 / freeParticleVelocity a x) x := by
  have lin : HasDerivAt (fun z => a * z) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have harc : HasDerivAt (fun z => Real.arctan (a * z)) (1 / (1 + (a * x) ^ 2) * a) x :=
    (Real.hasDerivAt_arctan (a * x)).comp x lin
  have hmul : HasDerivAt (freeParticleCoord a)
      (1 / a * (1 / (1 + (a * x) ^ 2) * a)) x := harc.const_mul (1 / a)
  convert hmul using 1
  rw [freeParticleVelocity_apply]
  have hpos : 1 + (a * x) ^ 2 ≠ 0 := by positivity
  field_simp [ha, hpos]
  ring

/-- The coordinate map $y(x) = \frac{1}{a} \arctan(a x)$ maps $\mathbb{R}$ bijectively onto the
square-well interval $(-\frac{\pi}{2a}, \frac{\pi}{2a})$ for $a > 0$ (`main.tex`, line 220). -/
theorem freeParticleCoord_bijOn {a : ℝ} (ha : 0 < a) :
    Set.BijOn (freeParticleCoord a) Set.univ
      (Set.Ioo (-(Real.pi / (2 * a))) (Real.pi / (2 * a))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    have hlt1 : -(Real.pi / 2) < Real.arctan (a * x) := Real.neg_pi_div_two_lt_arctan (a * x)
    have hlt2 : Real.arctan (a * x) < Real.pi / 2 := Real.arctan_lt_pi_div_two (a * x)
    have ha_inv : 0 < 1 / a := one_div_pos.mpr ha
    constructor
    · have hm := mul_lt_mul_of_pos_left hlt1 ha_inv
      rw [freeParticleCoord_apply]
      convert hm using 1
      field_simp [ha.ne']
    · have hm := mul_lt_mul_of_pos_left hlt2 ha_inv
      rw [freeParticleCoord_apply]
      convert hm using 1
      field_simp [ha.ne']
  · intro x₁ _ x₂ _ heq
    simp only [freeParticleCoord_apply] at heq
    have h1 : Real.arctan (a * x₁) = Real.arctan (a * x₂) :=
      mul_left_cancel₀ (one_div_ne_zero ha.ne') heq
    have h2 : a * x₁ = a * x₂ := Real.arctan_injective h1
    exact mul_left_cancel₀ ha.ne' h2
  · intro y hy
    refine ⟨1 / a * Real.tan (a * y), trivial, ?_⟩
    have hay : a * y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rcases hy with ⟨hl, hr⟩
      constructor
      · have hm := mul_lt_mul_of_pos_left hl ha
        convert hm using 1
        field_simp [ha.ne']
      · have hm := mul_lt_mul_of_pos_left hr ha
        convert hm using 1
        field_simp [ha.ne']
    simp only [freeParticleCoord_apply]
    have hmul : a * (1 / a * Real.tan (a * y)) = Real.tan (a * y) := by
      field_simp [ha.ne']
    rw [hmul, Real.arctan_tan hay.1 hay.2]
    field_simp [ha.ne']

/-- Normalized infinite-square-well eigenfunctions $\Phi_n(y)$ (`main.tex`, Eq. (5.3),
lines 226–230). -/
def freeParticleWellMode (a : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  if Even n then
    Real.sqrt (2 * a / Real.pi) * Real.sin (a * (n : ℝ) * y)
  else
    Real.sqrt (2 * a / Real.pi) * Real.cos (a * (n : ℝ) * y)

/-- Squared energy eigenvalues $E_n^2 = a^2 n^2 + m_0^2 v_0^4 + \omega_0^2$
(`main.tex`, Eq. (5.4), line 235). -/
def freeParticleEnergySq (a : ℝ) (n : ℕ) (m₀ v₀ ω₀ : ℝ) : ℝ :=
  a ^ 2 * (n : ℝ) ^ 2 + m₀ ^ 2 * v₀ ^ 4 + ω₀ ^ 2

@[simp]
theorem freeParticleEnergySq_apply (a : ℝ) (n : ℕ) (m₀ v₀ ω₀ : ℝ) :
    freeParticleEnergySq a n m₀ v₀ ω₀ = a ^ 2 * (n : ℝ) ^ 2 + m₀ ^ 2 * v₀ ^ 4 + ω₀ ^ 2 := by
  rfl

private lemma deriv_deriv_freeParticleWellMode (a : ℝ) (n : ℕ) :
    ContDiff ℝ 2 (freeParticleWellMode a n) ∧
      ∀ y, deriv (deriv (freeParticleWellMode a n)) y =
        -(a * (n : ℝ)) ^ 2 * freeParticleWellMode a n y := by
  let k : ℝ := a * (n : ℝ)
  let c : ℝ := Real.sqrt (2 * a / Real.pi)
  by_cases hn : Even n
  · have hfun : freeParticleWellMode a n = fun y => c * Real.sin (k * y) := by
      ext y; simp [freeParticleWellMode, hn, c, k]
    rw [hfun]
    refine ⟨contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)), ?_⟩
    intro y
    have hd1_eq : deriv (fun z => c * Real.sin (k * z)) = fun z => c * k * Real.cos (k * z) := by
      ext z
      have hlin : HasDerivAt (fun t => k * t) k z := by simpa using (hasDerivAt_id z).const_mul k
      have hs : HasDerivAt (fun t => c * Real.sin (k * t)) (c * (Real.cos (k * z) * k)) z :=
        ((Real.hasDerivAt_sin (k * z)).comp z hlin).const_mul c
      rw [hs.deriv]; ring
    have hlin : HasDerivAt (fun t => k * t) k y := by simpa using (hasDerivAt_id y).const_mul k
    have hc2 : HasDerivAt (fun t => (c * k) * Real.cos (k * t))
        ((c * k) * (-Real.sin (k * y) * k)) y :=
      ((Real.hasDerivAt_cos (k * y)).comp y hlin).const_mul (c * k)
    rw [hd1_eq, hc2.deriv]
    ring
  · have hfun : freeParticleWellMode a n = fun y => c * Real.cos (k * y) := by
      ext y; simp [freeParticleWellMode, hn, c, k]
    rw [hfun]
    refine ⟨contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)), ?_⟩
    intro y
    have hd1_eq : deriv (fun z => c * Real.cos (k * z)) =
        fun z => -(c * k) * Real.sin (k * z) := by
      ext z
      have hlin : HasDerivAt (fun t => k * t) k z := by simpa using (hasDerivAt_id z).const_mul k
      have hs : HasDerivAt (fun t => c * Real.cos (k * t)) (c * (-Real.sin (k * z) * k)) z :=
        ((Real.hasDerivAt_cos (k * z)).comp z hlin).const_mul c
      rw [hs.deriv]; ring
    have hlin : HasDerivAt (fun t => k * t) k y := by simpa using (hasDerivAt_id y).const_mul k
    have hc2 : HasDerivAt (fun t => -(c * k) * Real.sin (k * t))
        (-(c * k) * (Real.cos (k * y) * k)) y :=
      ((Real.hasDerivAt_sin (k * y)).comp y hlin).const_mul (-(c * k))
    rw [hd1_eq, hc2.deriv]
    ring

/-- Compiled discrepancy witness for Eq. (5.2) (`main.tex`, line 222): the printed equation
$-\Phi''(y) + k^2 \Phi(y) = 0$ fails on the ground mode $\Phi_1(y) = \sqrt{2a/\pi}\cos(a y)$
at $y = 0$ for every $a > 0$, evaluating to $2 a^2 \sqrt{2a/\pi} > 0 \neq 0$. -/
theorem freeParticle_printed_helmholtz_discrepancy {a : ℝ} (ha : 0 < a) :
    -deriv (deriv (freeParticleWellMode a 1)) 0 +
      (a * (1 : ℝ)) ^ 2 * freeParticleWellMode a 1 0 ≠ 0 := by
  rw [(deriv_deriv_freeParticleWellMode a 1).2 0]
  have h0 : freeParticleWellMode a 1 0 = Real.sqrt (2 * a / Real.pi) := by
    have hodd : ¬Even (1 : ℕ) := by decide
    simp [freeParticleWellMode, hodd]
  rw [h0]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < 2 * a ^ 2 * Real.sqrt (2 * a / Real.pi) := by positivity
  intro heq
  linarith

/-- Repaired Helmholtz and extended SUSY Schrödinger equations for Eq. (5.2): every mode
$\Phi_n(y)$ satisfies $-\Phi_n''(y) - k_n^2 \Phi_n(y) = 0$ ($k_n = a n$) and hence Eq. (3.12)
$-\Phi_n''(y) + \omega_0^2 \Phi_n(y) = (E_n^2 - m_0^2 v_0^4) \Phi_n(y)$. -/
theorem freeParticleWellMode_schrodinger_eq (a : ℝ) (n : ℕ) (m₀ v₀ ω₀ y : ℝ) :
    -deriv (deriv (freeParticleWellMode a n)) y -
        (a * (n : ℝ)) ^ 2 * freeParticleWellMode a n y = 0 ∧
      -deriv (deriv (freeParticleWellMode a n)) y + ω₀ ^ 2 * freeParticleWellMode a n y =
        (freeParticleEnergySq a n m₀ v₀ ω₀ - m₀ ^ 2 * v₀ ^ 4) * freeParticleWellMode a n y := by
  rw [(deriv_deriv_freeParticleWellMode a n).2 y, freeParticleEnergySq_apply]
  exact ⟨by ring, by ring⟩

/-- Dirichlet boundary conditions $\Phi_n(\pm \frac{\pi}{2a}) = 0$ at both walls of the infinite
square well for all $n \in \mathbb{N}$ and $a \neq 0$. -/
theorem freeParticleWellMode_boundary_zero {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    freeParticleWellMode a n (Real.pi / (2 * a)) = 0 ∧
      freeParticleWellMode a n (-(Real.pi / (2 * a))) = 0 := by
  by_cases hn : Even n
  · obtain ⟨k, rfl⟩ := hn
    have harg1 : a * (((k + k : ℕ) : ℝ)) * (Real.pi / (2 * a)) = (k : ℤ) * Real.pi := by
      push_cast; field_simp [ha]; ring
    have harg2 : a * (((k + k : ℕ) : ℝ)) * (-(Real.pi / (2 * a))) = -((k : ℤ) * Real.pi) := by
      push_cast; field_simp [ha]; ring
    have hev : Even (k + k) := ⟨k, rfl⟩
    constructor
    · simp only [freeParticleWellMode, hev, ↓reduceIte, harg1, Real.sin_int_mul_pi, mul_zero]
    · simp only [freeParticleWellMode, hev, ↓reduceIte, harg2, Real.sin_neg,
        Real.sin_int_mul_pi, neg_zero, mul_zero]
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hn
    have hnot : ¬Even (2 * k + 1) := hn
    have hcos_pos : Real.cos (a * (((2 * k + 1 : ℕ) : ℝ)) * (Real.pi / (2 * a))) = 0 := by
      have harg : a * (((2 * k + 1 : ℕ) : ℝ)) * (Real.pi / (2 * a)) =
          (k : ℤ) * Real.pi + Real.pi / 2 := by
        push_cast; field_simp [ha]
      rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
        Real.sin_int_mul_pi (k : ℤ)]
      ring
    have hcos_neg : Real.cos (a * (((2 * k + 1 : ℕ) : ℝ)) * (-(Real.pi / (2 * a)))) = 0 := by
      have hneg : a * (((2 * k + 1 : ℕ) : ℝ)) * (-(Real.pi / (2 * a))) =
          -(a * (((2 * k + 1 : ℕ) : ℝ)) * (Real.pi / (2 * a))) := by ring
      rw [hneg, Real.cos_neg, hcos_pos]
    constructor
    · simp only [freeParticleWellMode, hnot, ↓reduceIte, hcos_pos, mul_zero]
    · simp only [freeParticleWellMode, hnot, ↓reduceIte, hcos_neg, mul_zero]

/-- Exact $L^2(-\frac{\pi}{2a}, \frac{\pi}{2a})$ normalization $\int_{-\pi/(2a)}^{\pi/(2a)}
\Phi_n(y)^2\,dy = 1$ for every $a > 0$ and quantum number $n \ge 1$ (`main.tex`, line 224). -/
theorem freeParticleWellMode_norm_sq_eq_one {a : ℝ} (ha : 0 < a) {n : ℕ} (hn_pos : 1 ≤ n) :
    ∫ y in (-(Real.pi / (2 * a)))..(Real.pi / (2 * a)),
      freeParticleWellMode a n y ^ 2 = 1 := by
  let k : ℝ := a * (n : ℝ)
  have hk_pos : 0 < k := by
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn_pos)
    exact mul_pos ha hn_r
  have hk_ne : k ≠ 0 := hk_pos.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have ha_ne : a ≠ 0 := ha.ne'
  have hsin_end : Real.sin (2 * k * (Real.pi / (2 * a))) = 0 ∧
      Real.sin (2 * k * (-(Real.pi / (2 * a)))) = 0 := by
    have h1 : 2 * k * (Real.pi / (2 * a)) = (n : ℤ) * Real.pi := by
      dsimp only [k]; push_cast; field_simp [ha_ne]
    have h2 : 2 * k * (-(Real.pi / (2 * a))) = -((n : ℤ) * Real.pi) := by
      dsimp only [k]; push_cast; field_simp [ha_ne]
    rw [h1, h2]
    refine ⟨Real.sin_int_mul_pi n, ?_⟩
    rw [Real.sin_neg, Real.sin_int_mul_pi n, neg_zero]
  have hsq_c : Real.sqrt (2 * a / Real.pi) ^ 2 = 2 * a / Real.pi :=
    Real.sq_sqrt (by positivity)
  by_cases hev : Even n
  · have hfun : (fun y => freeParticleWellMode a n y ^ 2) =
        fun y => (2 * a / Real.pi) * Real.sin (k * y) ^ 2 := by
      ext y
      simp only [freeParticleWellMode, hev, ↓reduceIte, mul_pow, hsq_c, k]
    let F : ℝ → ℝ := fun y => (2 * a / Real.pi) * (y / 2 - Real.sin (2 * k * y) / (4 * k))
    have hF_deriv : ∀ y, HasDerivAt F ((2 * a / Real.pi) * Real.sin (k * y) ^ 2) y := by
      intro y
      have hlin : HasDerivAt (fun t => 2 * k * t) (2 * k) y := by
        simpa using (hasDerivAt_id y).const_mul (2 * k)
      have hs : HasDerivAt (fun t => Real.sin (2 * k * t) / (4 * k))
          ((Real.cos (2 * k * y) * (2 * k)) / (4 * k)) y :=
        ((Real.hasDerivAt_sin (2 * k * y)).comp y hlin).div_const (4 * k)
      have hsub : HasDerivAt (fun t => t / 2 - Real.sin (2 * k * t) / (4 * k))
          (1 / 2 - (Real.cos (2 * k * y) * (2 * k)) / (4 * k)) y :=
        ((hasDerivAt_id y).div_const 2).sub hs
      have hm := hsub.const_mul (2 * a / Real.pi)
      convert hm using 1
      have hdouble : Real.cos (2 * k * y) = 1 - 2 * Real.sin (k * y) ^ 2 := by
        rw [show 2 * k * y = 2 * (k * y) by ring, Real.cos_two_mul']
        have hpyth := Real.sin_sq_add_cos_sq (k * y)
        linarith
      rw [hdouble]
      field_simp [hk_ne, hpi_ne]
      ring
    have hcont : Continuous (fun y => (2 * a / Real.pi) * Real.sin (k * y) ^ 2) :=
      continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hF_deriv y) (hcont.intervalIntegrable _ _)]
    dsimp only [F]
    rw [hsin_end.1, hsin_end.2]
    field_simp [ha_ne, hpi_ne]
    ring
  · have hfun : (fun y => freeParticleWellMode a n y ^ 2) =
        fun y => (2 * a / Real.pi) * Real.cos (k * y) ^ 2 := by
      ext y
      simp only [freeParticleWellMode, hev, ↓reduceIte, mul_pow, hsq_c, k]
    let F : ℝ → ℝ := fun y => (2 * a / Real.pi) * (y / 2 + Real.sin (2 * k * y) / (4 * k))
    have hF_deriv : ∀ y, HasDerivAt F ((2 * a / Real.pi) * Real.cos (k * y) ^ 2) y := by
      intro y
      have hlin : HasDerivAt (fun t => 2 * k * t) (2 * k) y := by
        simpa using (hasDerivAt_id y).const_mul (2 * k)
      have hs : HasDerivAt (fun t => Real.sin (2 * k * t) / (4 * k))
          ((Real.cos (2 * k * y) * (2 * k)) / (4 * k)) y :=
        ((Real.hasDerivAt_sin (2 * k * y)).comp y hlin).div_const (4 * k)
      have hadd : HasDerivAt (fun t => t / 2 + Real.sin (2 * k * t) / (4 * k))
          (1 / 2 + (Real.cos (2 * k * y) * (2 * k)) / (4 * k)) y :=
        ((hasDerivAt_id y).div_const 2).add hs
      have hm := hadd.const_mul (2 * a / Real.pi)
      convert hm using 1
      have hdouble : Real.cos (2 * k * y) = 2 * Real.cos (k * y) ^ 2 - 1 := by
        rw [show 2 * k * y = 2 * (k * y) by ring, Real.cos_two_mul]
      rw [hdouble]
      field_simp [hk_ne, hpi_ne]
      ring
    have hcont : Continuous (fun y => (2 * a / Real.pi) * Real.cos (k * y) ^ 2) :=
      continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hF_deriv y) (hcont.intervalIntegrable _ _)]
    dsimp only [F]
    rw [hsin_end.1, hsin_end.2]
    field_simp [ha_ne, hpi_ne]
    ring

/-- Physical $x$-space free-particle wavefunctions $\psi_n(x, a)$ (`main.tex`, Eq. (5.5),
lines 241–245). -/
def freeParticleWavefunction (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if Even n then
    Real.sqrt (2 * a / Real.pi) * Real.sin ((n : ℝ) * Real.arctan (a * x)) /
      Real.sqrt (1 + a ^ 2 * x ^ 2)
  else
    Real.sqrt (2 * a / Real.pi) * Real.cos ((n : ℝ) * Real.arctan (a * x)) /
      Real.sqrt (1 + a ^ 2 * x ^ 2)

/-- Exact identity $\psi_n(x, a) = v_f(x)^{-1/2} \Phi_n(y(x))$ linking Eq. (5.5) to Eq. (3.10). -/
theorem freeParticleWavefunction_eq_pctWavefunction {a : ℝ} (ha : a ≠ 0) (n : ℕ) (x : ℝ) :
    freeParticleWavefunction a n x =
      pctWavefunction (freeParticleVelocity a) (freeParticleCoord a)
        (freeParticleWellMode a n) x := by
  have harg : a * (n : ℝ) * (1 / a * Real.arctan (a * x)) = (n : ℝ) * Real.arctan (a * x) := by
    field_simp [ha]
  have hcomm : 1 + a ^ 2 * x ^ 2 = a ^ 2 * x ^ 2 + 1 := add_comm _ _
  by_cases hev : Even n
  · simp only [freeParticleWavefunction, pctWavefunction_apply, freeParticleWellMode,
      freeParticleVelocity_apply, freeParticleCoord_apply, hev, ↓reduceIte, harg, hcomm]
    ring
  · simp only [freeParticleWavefunction, pctWavefunction_apply, freeParticleWellMode,
      freeParticleVelocity_apply, freeParticleCoord_apply, hev, ↓reduceIte, harg, hcomm]
    ring

/-- Every physical wavefunction $\psi_n(x, a)$ in Eq. (5.5) satisfies both upper and lower
uncoupled PDM Dirac equations (Eqs. (3.8)–(3.9)) across all $x \in \mathbb{R}$ with eigenvalue
$E_n^2 - m_0^2 v_0^4$ (`main.tex`, Eqs. (5.4)–(5.5)). -/
theorem freeParticleWavefunction_pdmDirac_eq {a : ℝ} (ha : 0 < a) (n : ℕ)
    (m₀ v₀ ω₀ x : ℝ) :
    pdmDiracUpperRealOp (freeParticleVelocity a) (freeParticleSuperpotential ω₀)
        (freeParticleWavefunction a n) x =
      (freeParticleEnergySq a n m₀ v₀ ω₀ - m₀ ^ 2 * v₀ ^ 4) *
        freeParticleWavefunction a n x ∧
      pdmDiracLowerRealOp (freeParticleVelocity a) (freeParticleSuperpotential ω₀)
        (freeParticleWavefunction a n) x =
      (freeParticleEnergySq a n m₀ v₀ ω₀ - m₀ ^ 2 * v₀ ^ 4) *
        freeParticleWavefunction a n x := by
  have hfun : freeParticleWavefunction a n =
      pctWavefunction (freeParticleVelocity a) (freeParticleCoord a)
        (freeParticleWellMode a n) := by
    ext z; exact freeParticleWavefunction_eq_pctWavefunction ha.ne' n z
  have hvf_pos : ∀ z, 0 < freeParticleVelocity a z := fun z => by
    rw [freeParticleVelocity_apply]; positivity
  have hvf2 : ContDiff ℝ 2 (freeParticleVelocity a) :=
    (contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const
  have hΦ2 : ContDiff ℝ 2 (freeParticleWellMode a n) :=
    (deriv_deriv_freeParticleWellMode a n).1
  have hΦ1 : Differentiable ℝ (freeParticleWellMode a n) := hΦ2.differentiable two_ne_zero
  have hΦ' : Differentiable ℝ (deriv (freeParticleWellMode a n)) := hΦ2.differentiable_deriv_two
  rcases freeParticle_susyPartnerPotentials a ω₀ x with ⟨hp_pot, hm_pot⟩
  have hsch := (freeParticleWellMode_schrodinger_eq a n m₀ v₀ ω₀ (freeParticleCoord a x)).2
  rw [hfun]
  constructor
  · rw [pdmDiracUpperRealOp_pctWavefunction (freeParticleVelocity a)
      (freeParticleSuperpotential ω₀) (freeParticleCoord a) (freeParticleWellMode a n) x
      hvf_pos hvf2 (hasDerivAt_freeParticleCoord ha.ne') hΦ1 (hΦ' _), hp_pot, hsch,
      pctWavefunction_apply]
    ring
  · rw [pdmDiracLowerRealOp_pctWavefunction (freeParticleVelocity a)
      (freeParticleSuperpotential ω₀) (freeParticleCoord a) (freeParticleWellMode a n) x
      hvf_pos hvf2 (hasDerivAt_freeParticleCoord ha.ne') hΦ1 (hΦ' _), hm_pot, hsch,
      pctWavefunction_apply]
    ring

/-! ### Physicists' Hermite Polynomials (Sections 5.2 and 6) -/

/-- Physicists' Hermite polynomials $H_n \in \mathbb{Z}[X]$ defined by $H_0 = 1$ and
$H_{n+1} = 2 X H_n - H_n'$. -/
def hermitePhysPoly : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => 2 * Polynomial.X * hermitePhysPoly n - Polynomial.derivative (hermitePhysPoly n)

@[simp]
theorem hermitePhysPoly_zero : hermitePhysPoly 0 = 1 := by rfl

@[simp]
theorem hermitePhysPoly_succ (n : ℕ) :
    hermitePhysPoly (n + 1) =
      2 * Polynomial.X * hermitePhysPoly n - Polynomial.derivative (hermitePhysPoly n) := by
  rfl

theorem hermitePhysPoly_one : hermitePhysPoly 1 = 2 * Polynomial.X := by
  simp [hermitePhysPoly_succ]

/-- Real evaluation $H_n(x)$ of the $n$-th physicists' Hermite polynomial. -/
def hermitePhys (n : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (hermitePhysPoly n)

@[simp]
theorem hermitePhys_apply (n : ℕ) (x : ℝ) :
    hermitePhys n x = Polynomial.aeval x (hermitePhysPoly n) := by rfl

theorem hermitePhys_zero (x : ℝ) : hermitePhys 0 x = 1 := by
  simp [hermitePhys]

theorem hermitePhys_one (x : ℝ) : hermitePhys 1 x = 2 * x := by
  rw [hermitePhys_apply, hermitePhysPoly_one]
  simp [map_ofNat]

/-- Smoothness of `hermitePhys n`. -/
theorem contDiff_hermitePhys (n : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (hermitePhys n) := by
  have hpoly : ∀ p : Polynomial ℤ, ContDiff ℝ k (fun x : ℝ => Polynomial.aeval x p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [map_add] using hp.add hq
    | monomial m c =>
      have hmon : (fun x : ℝ => Polynomial.aeval x (Polynomial.monomial m c)) =
          fun x => (c : ℝ) * x ^ m := by
        ext x; simp [Polynomial.aeval_monomial]
      rw [hmon]
      exact contDiff_const.mul (contDiff_id.pow m)
  exact hpoly (hermitePhysPoly n)

/-- Rescaling identity relating `hermitePhys` to Mathlib's probabilists' `Polynomial.hermite`:
$H_n(x) = (\sqrt{2})^n \mathrm{He}_n(\sqrt{2}\, x)$. -/
theorem hermitePhys_eq_mathlib_hermite (n : ℕ) (x : ℝ) :
    hermitePhys n x =
      (Real.sqrt 2) ^ n * Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hderiv_lhs : deriv (hermitePhys n) x =
        Polynomial.aeval x (Polynomial.derivative (hermitePhysPoly n)) :=
      (hermitePhysPoly n).deriv_aeval
    have hderiv_rhs : deriv (fun z =>
          (Real.sqrt 2) ^ n * Polynomial.aeval (Real.sqrt 2 * z) (Polynomial.hermite n)) x =
        (Real.sqrt 2) ^ n *
          (Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.derivative (Polynomial.hermite n)) *
            Real.sqrt 2) := by
      have hlin : HasDerivAt (fun z => Real.sqrt 2 * z) (Real.sqrt 2) x := by
        simpa using (hasDerivAt_id x).const_mul (Real.sqrt 2)
      have hp := ((Polynomial.hermite n).hasDerivAt_aeval (Real.sqrt 2 * x)).comp x hlin
      exact (hp.const_mul ((Real.sqrt 2) ^ n)).deriv
    have hd_eq : Polynomial.aeval x (Polynomial.derivative (hermitePhysPoly n)) =
        (Real.sqrt 2) ^ (n + 1) *
          Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.derivative (Polynomial.hermite n)) := by
      rw [← hderiv_lhs, show hermitePhys n = _ from funext ih, hderiv_rhs, pow_succ]
      ring
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hermitePhys_apply, hermitePhysPoly_succ, map_sub, map_mul, map_mul, map_ofNat,
      Polynomial.aeval_X, hd_eq, Polynomial.hermite_succ, map_sub, map_mul, Polynomial.aeval_X]
    calc
      (2 : ℝ) * x * Polynomial.aeval x (hermitePhysPoly n) -
          Real.sqrt 2 ^ (n + 1) *
            (Polynomial.aeval (Real.sqrt 2 * x))
              (Polynomial.derivative (Polynomial.hermite n))
        = Real.sqrt 2 ^ 2 * x *
            (Real.sqrt 2 ^ n * (Polynomial.aeval (Real.sqrt 2 * x)) (Polynomial.hermite n)) -
          Real.sqrt 2 ^ (n + 1) *
            (Polynomial.aeval (Real.sqrt 2 * x))
              (Polynomial.derivative (Polynomial.hermite n)) := by
            rw [← hermitePhys_apply, ih x, hs2]
      _ = Real.sqrt 2 ^ (n + 1) *
            (Real.sqrt 2 * x * (Polynomial.aeval (Real.sqrt 2 * x)) (Polynomial.hermite n) -
              (Polynomial.aeval (Real.sqrt 2 * x))
                (Polynomial.derivative (Polynomial.hermite n))) := by
            rw [pow_succ]; ring

/-- Appell derivative rule $H_{n+1}' = 2(n + 1) H_n$ in $\mathbb{Z}[X]$. -/
theorem derivative_hermitePhysPoly_succ (n : ℕ) :
    Polynomial.derivative (hermitePhysPoly (n + 1)) =
      Polynomial.C (2 * ((n : ℤ) + 1)) * hermitePhysPoly n := by
  induction n with
  | zero =>
    rw [hermitePhysPoly_one]
    ext k
    simp [Polynomial.derivative_mul]
  | succ n ih =>
    have hrec : hermitePhysPoly (n + 2) =
        2 * Polynomial.X * hermitePhysPoly (n + 1) -
          Polynomial.C (2 * ((n : ℤ) + 1)) * hermitePhysPoly n := by
      rw [show n + 2 = (n + 1) + 1 by rfl, hermitePhysPoly_succ, ih]
    have hd2 : Polynomial.derivative (2 : Polynomial ℤ) = 0 := by
      ext k; simp
    rw [hrec, map_sub, Polynomial.derivative_mul, Polynomial.derivative_C_mul,
      Polynomial.derivative_mul, Polynomial.derivative_X, hd2, ih]
    have hdef : 2 * Polynomial.X * hermitePhysPoly n - Polynomial.derivative (hermitePhysPoly n) =
        hermitePhysPoly (n + 1) := (hermitePhysPoly_succ n).symm
    calc
      (0 * Polynomial.X + 2 * 1) * hermitePhysPoly (n + 1) +
          2 * Polynomial.X * (Polynomial.C (2 * ((n : ℤ) + 1)) * hermitePhysPoly n) -
          Polynomial.C (2 * ((n : ℤ) + 1)) * Polynomial.derivative (hermitePhysPoly n)
        = 2 * hermitePhysPoly (n + 1) +
            Polynomial.C (2 * ((n : ℤ) + 1)) *
              (2 * Polynomial.X * hermitePhysPoly n -
                Polynomial.derivative (hermitePhysPoly n)) := by ring
      _ = Polynomial.C (2 * (((n + 1 : ℕ) : ℤ) + 1)) * hermitePhysPoly (n + 1) := by
            rw [hdef]
            push_cast
            simp only [map_add, map_mul, map_one, map_ofNat, Polynomial.C_eq_natCast]
            ring

/-- Three-term recurrence $H_{n+2} = 2 X H_{n+1} - 2(n + 1) H_n$ in $\mathbb{Z}[X]$. -/
theorem hermitePhysPoly_add_two (n : ℕ) :
    hermitePhysPoly (n + 2) =
      2 * Polynomial.X * hermitePhysPoly (n + 1) -
        Polynomial.C (2 * ((n : ℤ) + 1)) * hermitePhysPoly n := by
  rw [show n + 2 = (n + 1) + 1 by rfl, hermitePhysPoly_succ, derivative_hermitePhysPoly_succ]

/-- Physicists' Hermite differential equation $H_n'' - 2 X H_n' + 2 n H_n = 0$
in $\mathbb{Z}[X]$. -/
theorem hermitePhysPoly_ode (n : ℕ) :
    Polynomial.derivative (Polynomial.derivative (hermitePhysPoly n)) -
        2 * Polynomial.X * Polynomial.derivative (hermitePhysPoly n) +
        Polynomial.C (2 * (n : ℤ)) * hermitePhysPoly n = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_hermitePhysPoly_succ, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add]
    have hsub : Polynomial.derivative (hermitePhysPoly n) =
        2 * Polynomial.X * hermitePhysPoly n - hermitePhysPoly (n + 1) := by
      rw [hermitePhysPoly_succ]; ring
    rw [hsub]
    push_cast
    ring

/-- Real derivative and second-derivative identities for `hermitePhys n`. -/
theorem hermitePhys_deriv_and_ode (n : ℕ) (x : ℝ) :
    deriv (hermitePhys (n + 1)) x = 2 * ((n : ℝ) + 1) * hermitePhys n x ∧
      deriv (deriv (hermitePhys n)) x - 2 * x * deriv (hermitePhys n) x +
        2 * (n : ℝ) * hermitePhys n x = 0 := by
  have hd1 : ∀ m z, deriv (hermitePhys m) z =
      Polynomial.aeval z (Polynomial.derivative (hermitePhysPoly m)) :=
    fun m z => (hermitePhysPoly m).deriv_aeval
  constructor
  · rw [hd1 (n + 1) x, derivative_hermitePhysPoly_succ]
    simp only [map_mul, map_add, map_one, map_ofNat, map_natCast, hermitePhys_apply]
  · have hd1_fun : deriv (hermitePhys n) =
        fun z => Polynomial.aeval z (Polynomial.derivative (hermitePhysPoly n)) :=
      funext (hd1 n)
    have hd2 : deriv (deriv (hermitePhys n)) x =
        Polynomial.aeval x (Polynomial.derivative (Polynomial.derivative (hermitePhysPoly n))) := by
      rw [hd1_fun]
      exact (Polynomial.derivative (hermitePhysPoly n)).deriv_aeval
    have hpoly := congr_arg (Polynomial.aeval x) (hermitePhysPoly_ode n)
    simp only [map_add, map_sub, map_mul, map_ofNat, map_zero, map_natCast,
      Polynomial.aeval_X] at hpoly
    rw [hd2, hd1 n x, hermitePhys_apply]
    exact hpoly

/-- Odd-index physicists' Hermite polynomials vanish at the origin: $H_{2k+1}(0) = 0$. -/
theorem hermitePhys_zero_of_odd {n : ℕ} (hn : Odd n) : hermitePhys n 0 = 0 := by
  obtain ⟨k, rfl⟩ := hn
  induction k with
  | zero => rw [Nat.mul_zero, zero_add, hermitePhys_one]; ring
  | succ k ih =>
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
    rw [h2, hermitePhys_apply, hermitePhysPoly_add_two]
    simp only [map_sub, map_mul, Polynomial.aeval_X, mul_zero, zero_mul, zero_sub]
    have hprev : Polynomial.aeval (0 : ℝ) (hermitePhysPoly (2 * k + 1)) = 0 := ih
    rw [hprev, mul_zero, neg_zero]

/-- Unnormalized scaled Hermite-Gaussian function
$\chi_n(y) = e^{-y^2 / (2 y_0^2)} H_n(y / y_0)$. -/
def hermiteGaussianMode (y₀ : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  Real.exp (-(y ^ 2 / (2 * y₀ ^ 2))) * hermitePhys n (y / y₀)

/-- Exact harmonic-oscillator differential equation
$-\chi_n''(y) + \frac{1}{y_0^4} y^2 \chi_n(y) = \frac{2n + 1}{y_0^2} \chi_n(y)$ for $y_0 \neq 0$
and $n \in \mathbb{N}$. -/
theorem hermiteGaussianMode_ode {y₀ : ℝ} (hy₀ : y₀ ≠ 0) (n : ℕ) (y : ℝ) :
    -deriv (deriv (hermiteGaussianMode y₀ n)) y +
        (1 / y₀ ^ 4) * y ^ 2 * hermiteGaussianMode y₀ n y =
      ((2 * (n : ℝ) + 1) / y₀ ^ 2) * hermiteGaussianMode y₀ n y := by
  have hexp_d : ∀ z, HasDerivAt (fun t => Real.exp (-(t ^ 2 / (2 * y₀ ^ 2))))
      ((-z / y₀ ^ 2) * Real.exp (-(z ^ 2 / (2 * y₀ ^ 2)))) z := by
    intro z
    have hsq : HasDerivAt (fun t => t ^ 2) (2 * z) z := by
      have hm := (hasDerivAt_id z).mul (hasDerivAt_id z)
      convert hm using 1
      · ext t; simp [sq]
      · simp; ring
    have harg : HasDerivAt (fun t => -(t ^ 2 / (2 * y₀ ^ 2))) (-z / y₀ ^ 2) z := by
      have hd := (hsq.div_const (2 * y₀ ^ 2)).neg
      convert hd using 1
      field_simp [hy₀]
    have he := harg.exp
    convert he using 1
    ring
  have hH_d : ∀ z, HasDerivAt (fun t => hermitePhys n (t / y₀))
      (deriv (hermitePhys n) (z / y₀) * (1 / y₀)) z := by
    intro z
    have hlin : HasDerivAt (fun t => t / y₀) (1 / y₀) z := by
      simpa [one_div] using (hasDerivAt_id z).div_const y₀
    exact ((contDiff_hermitePhys n (k := 2)).differentiable two_ne_zero (z / y₀)).hasDerivAt.comp
      z hlin
  have hH'_d : HasDerivAt (fun t => deriv (hermitePhys n) (t / y₀))
      (deriv (deriv (hermitePhys n)) (y / y₀) * (1 / y₀)) y := by
    have hlin : HasDerivAt (fun t => t / y₀) (1 / y₀) y := by
      simpa [one_div] using (hasDerivAt_id y).div_const y₀
    exact ((contDiff_hermitePhys n (k := 2)).differentiable_deriv_two (y / y₀)).hasDerivAt.comp
      y hlin
  have hd1_eq : deriv (hermiteGaussianMode y₀ n) = fun z =>
      Real.exp (-(z ^ 2 / (2 * y₀ ^ 2))) *
        ((-z / y₀ ^ 2) * hermitePhys n (z / y₀) +
          (1 / y₀) * deriv (hermitePhys n) (z / y₀)) := by
    ext z
    have hm : HasDerivAt (hermiteGaussianMode y₀ n)
        (((-z / y₀ ^ 2) * Real.exp (-(z ^ 2 / (2 * y₀ ^ 2)))) * hermitePhys n (z / y₀) +
          Real.exp (-(z ^ 2 / (2 * y₀ ^ 2))) *
            (deriv (hermitePhys n) (z / y₀) * (1 / y₀))) z :=
      (hexp_d z).mul (hH_d z)
    rw [hm.deriv]; ring
  have hinner_d : HasDerivAt
      (fun z => (-z / y₀ ^ 2) * hermitePhys n (z / y₀) +
        (1 / y₀) * deriv (hermitePhys n) (z / y₀))
      ((-1 / y₀ ^ 2) * hermitePhys n (y / y₀) +
        (-y / y₀ ^ 2) * (deriv (hermitePhys n) (y / y₀) * (1 / y₀)) +
        (1 / y₀) * (deriv (deriv (hermitePhys n)) (y / y₀) * (1 / y₀))) y := by
    have hlin_z : HasDerivAt (fun z => -z / y₀ ^ 2) (-1 / y₀ ^ 2) y := by
      simpa [neg_div] using ((hasDerivAt_id y).neg).div_const (y₀ ^ 2)
    exact (hlin_z.mul (hH_d y)).add (hH'_d.const_mul (1 / y₀))
  have hd2 : deriv (deriv (hermiteGaussianMode y₀ n)) y =
      ((-y / y₀ ^ 2) * Real.exp (-(y ^ 2 / (2 * y₀ ^ 2)))) *
        ((-y / y₀ ^ 2) * hermitePhys n (y / y₀) +
          (1 / y₀) * deriv (hermitePhys n) (y / y₀)) +
      Real.exp (-(y ^ 2 / (2 * y₀ ^ 2))) *
        ((-1 / y₀ ^ 2) * hermitePhys n (y / y₀) +
          (-y / y₀ ^ 2) * (deriv (hermitePhys n) (y / y₀) * (1 / y₀)) +
          (1 / y₀) * (deriv (deriv (hermitePhys n)) (y / y₀) * (1 / y₀))) := by
    rw [hd1_eq]
    exact ((hexp_d y).mul hinner_d).deriv
  have hode := (hermitePhys_deriv_and_ode n (y / y₀)).2
  have hddH : deriv (deriv (hermitePhys n)) (y / y₀) =
      2 * (y / y₀) * deriv (hermitePhys n) (y / y₀) -
        2 * (n : ℝ) * hermitePhys n (y / y₀) := by linarith
  rw [hd2, hddH, hermiteGaussianMode]
  field_simp [hy₀]
  ring

/-! ### Section 5.2: Shifted Harmonic Oscillator and Morse Partner Potentials (Eqs. (5.6)–(5.8)) -/

/-- Damped exponential Fermi velocity $v_f(x) = v_0 e^{-\alpha x}$ (`main.tex`, lines 250, 271). -/
def dampedFermiVelocity (v₀ α x : ℝ) : ℝ :=
  v₀ * Real.exp (-α * x)

/-- Exponential pseudoscalar superpotential $W(x) = a e^{\alpha x} + b$ (`main.tex`, line 250). -/
def oscillatorSuperpotential (a α b x : ℝ) : ℝ :=
  a * Real.exp (α * x) + b

@[simp]
theorem dampedFermiVelocity_apply (v₀ α x : ℝ) :
    dampedFermiVelocity v₀ α x = v₀ * Real.exp (-α * x) := by rfl

@[simp]
theorem oscillatorSuperpotential_apply (a α b x : ℝ) :
    oscillatorSuperpotential a α b x = a * Real.exp (α * x) + b := by rfl

/-- Morse-type partner potentials $V_\pm(x) = a^2 e^{2\alpha x} + 2ab e^{\alpha x} +
(b^2 \pm v_0 a \alpha)$ in Section 5.2 (`main.tex`, line 254). -/
theorem oscillator_morsePartnerPotentials (v₀ a α b x : ℝ) :
    extendedSusyPartnerPlus (dampedFermiVelocity v₀ α) (oscillatorSuperpotential a α b) x =
        a ^ 2 * Real.exp (2 * α * x) + 2 * a * b * Real.exp (α * x) +
          (b ^ 2 + v₀ * a * α) ∧
      extendedSusyPartnerMinus (dampedFermiVelocity v₀ α) (oscillatorSuperpotential a α b) x =
        a ^ 2 * Real.exp (2 * α * x) + 2 * a * b * Real.exp (α * x) +
          (b ^ 2 - v₀ * a * α) := by
  have hdW : deriv (oscillatorSuperpotential a α b) x = a * α * Real.exp (α * x) := by
    have hlin : HasDerivAt (fun z => α * z) α x := by simpa using (hasDerivAt_id x).const_mul α
    have he := ((hlin.exp).const_mul a).add_const b
    have hfun : (fun z => a * Real.exp (α * z) + b) = oscillatorSuperpotential a α b := rfl
    rw [← hfun, he.deriv]
    ring
  have hexp_cancel : Real.exp (-α * x) * Real.exp (α * x) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp_sq : Real.exp (α * x) ^ 2 = Real.exp (2 * α * x) := by
    rw [sq, ← Real.exp_add]; ring_nf
  constructor
  · rw [extendedSusyPartnerPlus_apply, dampedFermiVelocity_apply,
      oscillatorSuperpotential_apply, hdW]
    calc
      (a * Real.exp (α * x) + b) ^ 2 + v₀ * Real.exp (-α * x) * (a * α * Real.exp (α * x))
        = a ^ 2 * Real.exp (α * x) ^ 2 + 2 * a * b * Real.exp (α * x) + b ^ 2 +
            v₀ * a * α * (Real.exp (-α * x) * Real.exp (α * x)) := by ring
      _ = a ^ 2 * Real.exp (2 * α * x) + 2 * a * b * Real.exp (α * x) +
            (b ^ 2 + v₀ * a * α) := by rw [hexp_sq, hexp_cancel]; ring
  · rw [extendedSusyPartnerMinus_apply, dampedFermiVelocity_apply,
      oscillatorSuperpotential_apply, hdW]
    calc
      (a * Real.exp (α * x) + b) ^ 2 - v₀ * Real.exp (-α * x) * (a * α * Real.exp (α * x))
        = a ^ 2 * Real.exp (α * x) ^ 2 + 2 * a * b * Real.exp (α * x) + b ^ 2 -
            v₀ * a * α * (Real.exp (-α * x) * Real.exp (α * x)) := by ring
      _ = a ^ 2 * Real.exp (2 * α * x) + 2 * a * b * Real.exp (α * x) +
            (b ^ 2 - v₀ * a * α) := by rw [hexp_sq, hexp_cancel]; ring

/-- Half-line point canonical coordinate $y(x) = \frac{1}{v_0 \alpha} e^{\alpha x}$ used in
Sections 5.2 and 5.3 (`main.tex`, lines 254, 280). -/
def halfLineExpCoord (v₀ α x : ℝ) : ℝ :=
  1 / (v₀ * α) * Real.exp (α * x)

@[simp]
theorem halfLineExpCoord_apply (v₀ α x : ℝ) :
    halfLineExpCoord v₀ α x = 1 / (v₀ * α) * Real.exp (α * x) := by rfl

/-- Exact point-canonical derivative $y'(x) = 1 / (v_0 e^{-\alpha x}) = 1 / v_f(x)$ when
$v_0 \neq 0$ and $\alpha \neq 0$. -/
theorem hasDerivAt_halfLineExpCoord {v₀ α : ℝ} (hv₀ : v₀ ≠ 0) (hα : α ≠ 0) (x : ℝ) :
    HasDerivAt (halfLineExpCoord v₀ α) (1 / dampedFermiVelocity v₀ α x) x := by
  have hlin : HasDerivAt (fun z => α * z) α x := by simpa using (hasDerivAt_id x).const_mul α
  have hd : HasDerivAt (halfLineExpCoord v₀ α)
      (1 / (v₀ * α) * (Real.exp (α * x) * α)) x := (hlin.exp).const_mul (1 / (v₀ * α))
  convert hd using 1
  rw [dampedFermiVelocity_apply, show -α * x = -(α * x) by ring, Real.exp_neg]
  have hexp_ne : Real.exp (α * x) ≠ 0 := Real.exp_ne_zero (α * x)
  field_simp [hv₀, hα, hexp_ne]

/-- Bijection of `halfLineExpCoord v₀ α` from the full real line $\mathbb{R}$ onto the positive
half-line $(0, \infty)$ for $v_0 > 0$ and $\alpha > 0$ (`main.tex`, lines 254, 280). -/
theorem halfLineExpCoord_bijOn_Ioi {v₀ α : ℝ} (hv₀ : 0 < v₀) (hα : 0 < α) :
    Set.BijOn (halfLineExpCoord v₀ α) Set.univ (Set.Ioi 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    rw [Set.mem_Ioi, halfLineExpCoord_apply]
    have hexp_pos : 0 < Real.exp (α * x) := Real.exp_pos _
    positivity
  · intro x₁ _ x₂ _ heq
    simp only [halfLineExpCoord_apply] at heq
    have hprod_ne : 1 / (v₀ * α) ≠ 0 := one_div_ne_zero (mul_ne_zero hv₀.ne' hα.ne')
    have h1 : Real.exp (α * x₁) = Real.exp (α * x₂) := mul_left_cancel₀ hprod_ne heq
    exact mul_left_cancel₀ hα.ne' (Real.exp_injective h1)
  · intro y hy
    rw [Set.mem_Ioi] at hy
    refine ⟨Real.log (v₀ * α * y) / α, trivial, ?_⟩
    simp only [halfLineExpCoord_apply]
    have hmul : α * (Real.log (v₀ * α * y) / α) = Real.log (v₀ * α * y) := by
      field_simp [hα.ne']
    rw [hmul, Real.exp_log (by positivity)]
    field_simp [hv₀.ne', hα.ne']

/-- Shifted half-harmonic oscillator partner potentials
$V_\pm(y) = a^2 v_0^2 \alpha^2 y^2 + 2ab v_0 \alpha y + (b^2 \pm v_0 a \alpha)$
(`main.tex`, line 254). -/
def shiftedHalfOscillatorPlus (v₀ a α b y : ℝ) : ℝ :=
  a ^ 2 * v₀ ^ 2 * α ^ 2 * y ^ 2 + 2 * a * b * v₀ * α * y + (b ^ 2 + v₀ * a * α)

/-- Lower shifted half-harmonic oscillator partner potential $V_-(y)$. -/
def shiftedHalfOscillatorMinus (v₀ a α b y : ℝ) : ℝ :=
  a ^ 2 * v₀ ^ 2 * α ^ 2 * y ^ 2 + 2 * a * b * v₀ * α * y + (b ^ 2 - v₀ * a * α)

/-- Exact potential matching $V_\pm(y(x)) = V_\pm(x)$ and $b = 0$ reduction to
$\frac{1}{2}\omega^2 y^2 \pm \frac{1}{\sqrt{2}}\omega$ with $\omega = \sqrt{2}\, v_0 a \alpha$
(`main.tex`, Eq. (5.7), line 256). -/
theorem shiftedHalfOscillator_potentials_eq {v₀ α : ℝ} (hv₀ : v₀ ≠ 0) (hα : α ≠ 0)
    (a b x y : ℝ) :
    shiftedHalfOscillatorPlus v₀ a α b (halfLineExpCoord v₀ α x) =
        extendedSusyPartnerPlus (dampedFermiVelocity v₀ α) (oscillatorSuperpotential a α b) x ∧
      shiftedHalfOscillatorMinus v₀ a α b (halfLineExpCoord v₀ α x) =
        extendedSusyPartnerMinus (dampedFermiVelocity v₀ α) (oscillatorSuperpotential a α b) x ∧
      (shiftedHalfOscillatorPlus v₀ a α 0 y =
          1 / 2 * (Real.sqrt 2 * v₀ * a * α) ^ 2 * y ^ 2 +
            1 / Real.sqrt 2 * (Real.sqrt 2 * v₀ * a * α) ∧
        shiftedHalfOscillatorMinus v₀ a α 0 y =
          1 / 2 * (Real.sqrt 2 * v₀ * a * α) ^ 2 * y ^ 2 -
            1 / Real.sqrt 2 * (Real.sqrt 2 * v₀ * a * α)) := by
  rcases oscillator_morsePartnerPotentials v₀ a α b x with ⟨hp, hm⟩
  have hexp_sq : Real.exp (α * x) ^ 2 = Real.exp (α * x * 2) := by
    rw [sq, ← Real.exp_add]; ring_nf
  refine ⟨?_, ?_, ?_⟩
  · rw [hp, shiftedHalfOscillatorPlus, halfLineExpCoord_apply]
    field_simp [hv₀, hα]
    ring_nf
    rw [hexp_sq]
  · rw [hm, shiftedHalfOscillatorMinus, halfLineExpCoord_apply]
    field_simp [hv₀, hα]
    ring_nf
    rw [hexp_sq]
  · have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h1 : (Real.sqrt 2 * v₀ * a * α) ^ 2 = 2 * v₀ ^ 2 * a ^ 2 * α ^ 2 := by
      linear_combination v₀ ^ 2 * a ^ 2 * α ^ 2 * hs2
    have h2 : 1 / Real.sqrt 2 * (Real.sqrt 2 * v₀ * a * α) = v₀ * a * α := by
      field_simp [hs_ne]
    constructor
    · simp only [shiftedHalfOscillatorPlus, h1, h2]
      ring
    · simp only [shiftedHalfOscillatorMinus, h1, h2]
      ring

/-- Compiled discrepancy witness for Eq. (5.8) and line 265 (`main.tex`, lines 261–265): with the
printed scale $y_0 = \sqrt{2/\omega}$ at $\omega = 2$ (so $y_0 = 1$), the ground odd mode
$\Phi_1(y)$ fails to satisfy Eq. (5.7) with either printed shift $\frac{1}{2}\omega^2$ or
$\frac{1}{\sqrt{2}}\omega$ at $y = 1$. -/
theorem shiftedOscillator_printed_scale_discrepancy :
    -deriv (deriv (hermiteGaussianMode (Real.sqrt (2 / 2)) 1)) 1 +
        (1 / 2 * (2 : ℝ) ^ 2 * 1 ^ 2 + 1 / Real.sqrt 2 * 2) *
          hermiteGaussianMode (Real.sqrt (2 / 2)) 1 1 ≠
      ((2 : ℝ) * (1 + 1 / 2) + 1 / 2 * (2 : ℝ) ^ 2) *
        hermiteGaussianMode (Real.sqrt (2 / 2)) 1 1 ∧
      -deriv (deriv (hermiteGaussianMode (Real.sqrt (2 / 2)) 1)) 1 +
          (1 / 2 * (2 : ℝ) ^ 2 * 1 ^ 2 + 1 / Real.sqrt 2 * 2) *
            hermiteGaussianMode (Real.sqrt (2 / 2)) 1 1 ≠
        ((2 : ℝ) * (1 + 1 / 2) + 1 / Real.sqrt 2 * 2) *
          hermiteGaussianMode (Real.sqrt (2 / 2)) 1 1 := by
  have hy₀ : Real.sqrt (2 / (2 : ℝ)) = 1 := by norm_num
  rw [hy₀]
  have hode := hermiteGaussianMode_ode one_ne_zero 1 1
  have hdd : -deriv (deriv (hermiteGaussianMode 1 1)) 1 =
      2 * hermiteGaussianMode 1 1 1 := by
    push_cast at hode
    linarith
  have hΦ_ne : hermiteGaussianMode 1 1 1 ≠ 0 := by
    rw [hermiteGaussianMode, div_one, hermitePhys_one]
    have hexp_pos : 0 < Real.exp (-(1 ^ 2 / (2 * 1 ^ 2 : ℝ))) := Real.exp_pos _
    positivity
  rw [hdd]
  constructor
  · intro heq
    rw [← add_mul] at heq
    have hc : 2 + (1 / 2 * (2 : ℝ) ^ 2 * 1 ^ 2 + 1 / Real.sqrt 2 * 2) =
        2 * (1 + 1 / 2) + 1 / 2 * (2 : ℝ) ^ 2 := mul_right_cancel₀ hΦ_ne heq
    have hs : 1 / Real.sqrt 2 * 2 = (1 : ℝ) := by linarith
    have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h2 : Real.sqrt 2 = 2 := by
      field_simp [hs_pos.ne'] at hs
      linarith
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [h2] at hsq
    norm_num at hsq
  · intro heq
    rw [← add_mul] at heq
    have hc : 2 + (1 / 2 * (2 : ℝ) ^ 2 * 1 ^ 2 + 1 / Real.sqrt 2 * 2) =
        2 * (1 + 1 / 2) + 1 / Real.sqrt 2 * 2 := mul_right_cancel₀ hΦ_ne heq
    linarith

/-- Repaired normalized half-line harmonic-oscillator eigenmodes on $(0, \infty)$ with exact
length scale $y_0 = \sqrt{\sqrt{2} / \omega}$ and half-line $L^2(0, \infty)$ prefactor
$\sqrt{2 / (\sqrt{\pi}\, 2^n n! y_0)}$ (`main.tex`, Eq. (5.8), line 261). -/
def shiftedOscillatorEigenmode (ω : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  let y₀ := Real.sqrt (Real.sqrt 2 / ω)
  Real.sqrt (2 / (Real.sqrt Real.pi * (2 : ℝ) ^ n * (n.factorial : ℝ) * y₀)) *
    hermiteGaussianMode y₀ n y

/-- Repaired squared energy eigenvalues
$E_{n,\pm}^2 = \sqrt{2}\,\omega(n + \frac{1}{2}) \pm \frac{1}{\sqrt{2}}\omega + m_0^2 v_0^4$
for Eq. (5.7) (`main.tex`, line 265). -/
def shiftedOscillatorEnergySqPlus (ω : ℝ) (n : ℕ) (m₀ v₀ : ℝ) : ℝ :=
  Real.sqrt 2 * ω * ((n : ℝ) + 1 / 2) + 1 / Real.sqrt 2 * ω + m₀ ^ 2 * v₀ ^ 4

/-- Lower-component repaired squared energy eigenvalues $E_{n,-}^2$. -/
def shiftedOscillatorEnergySqMinus (ω : ℝ) (n : ℕ) (m₀ v₀ : ℝ) : ℝ :=
  Real.sqrt 2 * ω * ((n : ℝ) + 1 / 2) - 1 / Real.sqrt 2 * ω + m₀ ^ 2 * v₀ ^ 4

/-- Exact half-line Dirichlet boundary condition $\Phi_n(0) = 0$ (for odd $n = 1, 3, 5, \dots$)
and exact repaired Eq. (5.7) eigenvalue equations for `shiftedOscillatorEigenmode`. -/
theorem shiftedOscillatorEigenmode_schrodinger_eq {ω : ℝ} (hω : 0 < ω) (n : ℕ)
    (m₀ v₀ y : ℝ) :
    (Odd n → shiftedOscillatorEigenmode ω n 0 = 0) ∧
      -deriv (deriv (shiftedOscillatorEigenmode ω n)) y +
          (1 / 2 * ω ^ 2 * y ^ 2 + 1 / Real.sqrt 2 * ω) * shiftedOscillatorEigenmode ω n y =
        (shiftedOscillatorEnergySqPlus ω n m₀ v₀ - m₀ ^ 2 * v₀ ^ 4) *
          shiftedOscillatorEigenmode ω n y ∧
      -deriv (deriv (shiftedOscillatorEigenmode ω n)) y +
          (1 / 2 * ω ^ 2 * y ^ 2 - 1 / Real.sqrt 2 * ω) * shiftedOscillatorEigenmode ω n y =
        (shiftedOscillatorEnergySqMinus ω n m₀ v₀ - m₀ ^ 2 * v₀ ^ 4) *
          shiftedOscillatorEigenmode ω n y := by
  let y₀ : ℝ := Real.sqrt (Real.sqrt 2 / ω)
  let N : ℝ := Real.sqrt (2 / (Real.sqrt Real.pi * (2 : ℝ) ^ n * (n.factorial : ℝ) * y₀))
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hy₀_pos : 0 < y₀ := Real.sqrt_pos.mpr (div_pos hs2_pos hω)
  have hy₀_sq : y₀ ^ 2 = Real.sqrt 2 / ω := Real.sq_sqrt (div_pos hs2_pos hω).le
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hy₀_inv2 : 1 / y₀ ^ 2 = ω / Real.sqrt 2 := by
    rw [hy₀_sq]; field_simp [hs2_pos.ne', hω.ne']
  have hy₀_inv4 : 1 / y₀ ^ 4 = 1 / 2 * ω ^ 2 := by
    have h4 : y₀ ^ 4 = (y₀ ^ 2) ^ 2 := by ring
    rw [h4, hy₀_sq, div_pow, hs2_sq]
    field_simp [hω.ne']
  have hdd_scale : deriv (deriv (shiftedOscillatorEigenmode ω n)) y =
      N * deriv (deriv (hermiteGaussianMode y₀ n)) y := by
    have hfun : shiftedOscillatorEigenmode ω n = fun z => N * hermiteGaussianMode y₀ n z := rfl
    rw [hfun]
    have hd1 : deriv (fun z => N * hermiteGaussianMode y₀ n z) =
        fun z => N * deriv (hermiteGaussianMode y₀ n) z := by
      ext z; exact deriv_const_mul_field N
    rw [hd1]
    exact deriv_const_mul_field N
  have hode := hermiteGaussianMode_ode hy₀_pos.ne' n y
  have hdd_val : -deriv (deriv (hermiteGaussianMode y₀ n)) y =
      -((1 / 2 * ω ^ 2) * y ^ 2 * hermiteGaussianMode y₀ n y) +
        (Real.sqrt 2 * ω * ((n : ℝ) + 1 / 2)) * hermiteGaussianMode y₀ n y := by
    rw [hy₀_inv4, div_eq_mul_one_div (2 * (n : ℝ) + 1) (y₀ ^ 2), hy₀_inv2] at hode
    have hcoef : (2 * (n : ℝ) + 1) * (ω / Real.sqrt 2) =
        Real.sqrt 2 * ω * ((n : ℝ) + 1 / 2) := by
      field_simp [hs2_pos.ne']
      ring_nf
      simp only [hs2_sq]
    rw [hcoef] at hode
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hodd
    rw [shiftedOscillatorEigenmode, hermiteGaussianMode, zero_div, hermitePhys_zero_of_odd hodd]
    ring
  · rw [hdd_scale, show shiftedOscillatorEigenmode ω n y = N * hermiteGaussianMode y₀ n y from rfl,
      shiftedOscillatorEnergySqPlus]
    calc
      -(N * deriv (deriv (hermiteGaussianMode y₀ n)) y) +
          (1 / 2 * ω ^ 2 * y ^ 2 + 1 / Real.sqrt 2 * ω) * (N * hermiteGaussianMode y₀ n y)
        = N * (-deriv (deriv (hermiteGaussianMode y₀ n)) y +
            (1 / 2 * ω ^ 2 * y ^ 2 + 1 / Real.sqrt 2 * ω) * hermiteGaussianMode y₀ n y) := by ring
      _ = (Real.sqrt 2 * ω * ((n : ℝ) + 1 / 2) + 1 / Real.sqrt 2 * ω + m₀ ^ 2 * v₀ ^ 4 -
            m₀ ^ 2 * v₀ ^ 4) * (N * hermiteGaussianMode y₀ n y) := by
            rw [hdd_val]; ring
  · rw [hdd_scale, show shiftedOscillatorEigenmode ω n y = N * hermiteGaussianMode y₀ n y from rfl,
      shiftedOscillatorEnergySqMinus]
    calc
      -(N * deriv (deriv (hermiteGaussianMode y₀ n)) y) +
          (1 / 2 * ω ^ 2 * y ^ 2 - 1 / Real.sqrt 2 * ω) * (N * hermiteGaussianMode y₀ n y)
        = N * (-deriv (deriv (hermiteGaussianMode y₀ n)) y +
            (1 / 2 * ω ^ 2 * y ^ 2 - 1 / Real.sqrt 2 * ω) * hermiteGaussianMode y₀ n y) := by ring
      _ = (Real.sqrt 2 * ω * ((n : ℝ) + 1 / 2) - 1 / Real.sqrt 2 * ω + m₀ ^ 2 * v₀ ^ 4 -
            m₀ ^ 2 * v₀ ^ 4) * (N * hermiteGaussianMode y₀ n y) := by
            rw [hdd_val]; ring

/-- Full-line $x$-space PDM Dirac eigenstate synthesis for the Section 5.2 shifted harmonic
oscillator ($b = 0$, $\omega = \sqrt{2}\, v_0 a \alpha > 0$). -/
theorem shiftedOscillator_pdmDirac_eq {v₀ a α : ℝ} (hv₀ : 0 < v₀) (ha : 0 < a) (hα : 0 < α)
    (n : ℕ) (m₀ x : ℝ) :
    pdmDiracUpperRealOp (dampedFermiVelocity v₀ α) (oscillatorSuperpotential a α 0)
        (pctWavefunction (dampedFermiVelocity v₀ α) (halfLineExpCoord v₀ α)
          (shiftedOscillatorEigenmode (Real.sqrt 2 * v₀ * a * α) n)) x =
      (shiftedOscillatorEnergySqPlus (Real.sqrt 2 * v₀ * a * α) n m₀ v₀ - m₀ ^ 2 * v₀ ^ 4) *
        pctWavefunction (dampedFermiVelocity v₀ α) (halfLineExpCoord v₀ α)
          (shiftedOscillatorEigenmode (Real.sqrt 2 * v₀ * a * α) n) x ∧
      pdmDiracLowerRealOp (dampedFermiVelocity v₀ α) (oscillatorSuperpotential a α 0)
          (pctWavefunction (dampedFermiVelocity v₀ α) (halfLineExpCoord v₀ α)
            (shiftedOscillatorEigenmode (Real.sqrt 2 * v₀ * a * α) n)) x =
        (shiftedOscillatorEnergySqMinus (Real.sqrt 2 * v₀ * a * α) n m₀ v₀ - m₀ ^ 2 * v₀ ^ 4) *
          pctWavefunction (dampedFermiVelocity v₀ α) (halfLineExpCoord v₀ α)
            (shiftedOscillatorEigenmode (Real.sqrt 2 * v₀ * a * α) n) x := by
  let ω := Real.sqrt 2 * v₀ * a * α
  have hω : 0 < ω := by
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hvf_pos : ∀ z, 0 < dampedFermiVelocity v₀ α z := fun z => by
    rw [dampedFermiVelocity_apply]
    have he : 0 < Real.exp (-α * z) := Real.exp_pos _
    positivity
  have hvf2 : ContDiff ℝ 2 (dampedFermiVelocity v₀ α) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  let y₀ := Real.sqrt (Real.sqrt 2 / ω)
  have hΦ2 : ContDiff ℝ 2 (shiftedOscillatorEigenmode ω n) := by
    have hgauss : ContDiff ℝ 2 (hermiteGaussianMode y₀ n) :=
      (Real.contDiff_exp.comp (((contDiff_id.pow 2).div_const _).neg)).mul
        ((contDiff_hermitePhys n).comp (contDiff_id.div_const y₀))
    exact contDiff_const.mul hgauss
  have hΦ1 : Differentiable ℝ (shiftedOscillatorEigenmode ω n) := hΦ2.differentiable two_ne_zero
  have hΦ' : Differentiable ℝ (deriv (shiftedOscillatorEigenmode ω n)) :=
    hΦ2.differentiable_deriv_two
  rcases shiftedHalfOscillator_potentials_eq hv₀.ne' hα.ne' a 0 x
    (halfLineExpCoord v₀ α x) with ⟨hp_match, hm_match, hp_ω, hm_ω⟩
  rcases (shiftedOscillatorEigenmode_schrodinger_eq hω n m₀ v₀ (halfLineExpCoord v₀ α x)).2 with
    ⟨hsch_p, hsch_m⟩
  constructor
  · rw [pdmDiracUpperRealOp_pctWavefunction (dampedFermiVelocity v₀ α)
      (oscillatorSuperpotential a α 0) (halfLineExpCoord v₀ α)
      (shiftedOscillatorEigenmode ω n) x hvf_pos hvf2
      (hasDerivAt_halfLineExpCoord hv₀.ne' hα.ne') hΦ1 (hΦ' _),
      ← hp_match, hp_ω, hsch_p, pctWavefunction_apply]
    ring
  · rw [pdmDiracLowerRealOp_pctWavefunction (dampedFermiVelocity v₀ α)
      (oscillatorSuperpotential a α 0) (halfLineExpCoord v₀ α)
      (shiftedOscillatorEigenmode ω n) x hvf_pos hvf2
      (hasDerivAt_halfLineExpCoord hv₀.ne' hα.ne') hΦ1 (hΦ' _),
      ← hm_match, hm_ω, hsch_m, pctWavefunction_apply]
    ring

end

end Papers.arxiv_2107_01668

end
