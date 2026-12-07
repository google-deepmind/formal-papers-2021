module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Yampolsky, N. L. Harshman, Vanja
   Dunjko, Zaijong Hwang, Maxim Olshanii, "Quantum Chirikov criterion: Two particles in a box as
   a toy model for a quantum gas", arXiv:2104.12193 (v4), https://arxiv.org/abs/2104.12193, DOI:
   https://doi.org/10.21468/SciPostPhys.12.1.035. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12193.Model

/-!
# Perturbation Matrix Elements and Asymptotic Regimes

This module formalizes the perturbation matrix elements of the unequal-mass hard-core box model
of Yampolsky, Harshman, Dunjko, Hwang, and Olshanii (`arXiv:2104.12193v4`), Section 3 and
Appendix B, under standard Lean axioms.

## Main declarations

- `TwoParticleSystem.perturbationMatrixElement`: exact 2D configuration-simplex $L^2(\Delta_L)$
  inner product $\langle (n_1, n_2) | \hat{V} | (m_1, m_2) \rangle$ using `iteratedDeriv 2`.
- `TwoParticleSystem.energyScaledMatrixElement`: dimensionless energy-scaled matrix element
  $v_{(n_1,n_2),(m_1,m_2)} = \langle (n_1, n_2) | \hat{V} | (m_1, m_2) \rangle / T_0$.
- `exactMatrixElementFormula`: closed-form 8-factor expression matching the unnumbered
  matrix-element display following Eq. (5) (`exact_v_n1n2n1Pn2P`) when $n_1 + n_2 + m_1 + m_2$
  is odd and $0$ when it is even.
- `TwoParticleSystem.energyScaledMatrixElement_eq_zero_of_even`: parity selection rule.
- `TwoParticleSystem.energyScaledMatrixElement_eq_exact` and
  `TwoParticleSystem.energyScaledMatrixElement_symm`: exact closed form and exchange symmetry.
- `semiclassicalMatrixApprox`, `semiclassicalMatrixApprox_asymptotic`, and
  `semiclassicalMatrixApprox_ray_asymptotic`: semiclassical asymptotic regime
  $\Delta n_{1,2} \ll N_{1,2}$.
- `TwoParticleSystem.energyScaledMatrixElement_one_zero_asymptotic` and
  `TwoParticleSystem.perturbationMatrixElement_one_zero_asymptotic`: $1\!:\!0$ resonance
  asymptotic $m, m' \ll \bar{n}$ of Appendix B.

## Source correspondence

- Section 3 (`\eqref{V_n1_n2_n1P_n2P}`, `\eqref{exact_v_n1n2n1Pn2P}`,
  `\eqref{approximate_v_n1n2n1Pn2P}`): `TwoParticleSystem.perturbationMatrixElement`,
  `TwoParticleSystem.energyScaledMatrixElement`, `exactMatrixElementFormula`,
  `TwoParticleSystem.energyScaledMatrixElement_eq_zero_of_even`,
  `TwoParticleSystem.energyScaledMatrixElement_eq_exact`, `semiclassicalMatrixApprox`,
  `semiclassicalMatrixApprox_asymptotic`.
- Appendix B (`\eqref{VmmP_res1to0}`):
  `TwoParticleSystem.energyScaledMatrixElement_one_zero_even`,
  `TwoParticleSystem.energyScaledMatrixElement_one_zero_asymptotic`,
  `TwoParticleSystem.perturbationMatrixElement_one_zero_asymptotic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_12193

open Real MeasureTheory intervalIntegral Filter Topology

/-! ### Antisymmetric Cosine Simplex Kernel -/

private noncomputable def cosineKernelIntegrand (L : ℝ) (p q : ℤ) (x₁ x₂ : ℝ) : ℝ :=
  Real.cos (π * (p : ℝ) * x₁ / L) * Real.cos (π * (q : ℝ) * x₂ / L) -
    Real.cos (π * (q : ℝ) * x₁ / L) * Real.cos (π * (p : ℝ) * x₂ / L)

private lemma cosineKernelIntegrand_swap (L : ℝ) (p q : ℤ) (x₁ x₂ : ℝ) :
    cosineKernelIntegrand L p q x₁ x₂ = -cosineKernelIntegrand L q p x₁ x₂ := by
  rw [cosineKernelIntegrand, cosineKernelIntegrand]
  ring

private lemma cosineKernelIntegrand_neg_left (L : ℝ) (p q : ℤ) (x₁ x₂ : ℝ) :
    cosineKernelIntegrand L (-p) q x₁ x₂ = cosineKernelIntegrand L p q x₁ x₂ := by
  rw [cosineKernelIntegrand, cosineKernelIntegrand]
  have h1 : π * ((-p : ℤ) : ℝ) * x₁ / L = -(π * (p : ℝ) * x₁ / L) := by
    push_cast
    ring
  have h2 : π * ((-p : ℤ) : ℝ) * x₂ / L = -(π * (p : ℝ) * x₂ / L) := by
    push_cast
    ring
  rw [h1, h2, Real.cos_neg, Real.cos_neg]

private lemma cos_int_mul_pi_eq (k : ℤ) :
    Real.cos ((k : ℝ) * π) = if Even k then 1 else -1 := by
  split_ifs with hk
  · obtain ⟨m, rfl⟩ := hk
    push_cast
    rw [show ((m : ℝ) + m) * π = (m : ℝ) * (2 * π) by ring, Real.cos_int_mul_two_pi]
  · rw [Int.not_even_iff_odd] at hk
    obtain ⟨m, rfl⟩ := hk
    push_cast
    rw [show (2 * (m : ℝ) + 1) * π = (m : ℝ) * (2 * π) + π by ring,
      Real.cos_add_pi, Real.cos_int_mul_two_pi]

private lemma integral_cos_mul_zero_right {a : ℝ} (ha : a ≠ 0) (x₂ : ℝ) :
    ∫ x₁ in (0 : ℝ)..x₂, Real.cos (a * x₁) = Real.sin (a * x₂) / a := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) x₂,
      HasDerivAt (fun t ↦ Real.sin (a * t) / a) (Real.cos (a * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t ↦ a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have h2 : HasDerivAt (fun t ↦ Real.sin (a * t)) (Real.cos (a * x) * a) x :=
      (Real.hasDerivAt_sin (a * x)).comp x h1
    convert h2.div_const a using 1
    field_simp
  have hcont : Continuous (fun t ↦ Real.cos (a * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x₂)]
  simp

private lemma continuous_cosineKernel_inner (L : ℝ) (p q : ℤ) :
    Continuous (fun x₂ ↦ ∫ x₁ in (0 : ℝ)..x₂, cosineKernelIntegrand L p q x₁ x₂) := by
  have hcont1 : Continuous (fun x ↦ Real.cos (π * (p : ℝ) * x / L)) := by fun_prop
  have hcont2 : Continuous (fun x ↦ Real.cos (π * (q : ℝ) * x / L)) := by fun_prop
  have hprim1 : Continuous (fun x₂ ↦ ∫ x₁ in (0 : ℝ)..x₂, Real.cos (π * (p : ℝ) * x₁ / L)) := by
    rw [continuous_iff_continuousAt]
    intro x₂
    exact (intervalIntegral.integral_hasDerivAt_right
      (hcont1.intervalIntegrable 0 x₂) (hcont1.stronglyMeasurableAtFilter _ _)
      hcont1.continuousAt).continuousAt
  have hprim2 : Continuous (fun x₂ ↦ ∫ x₁ in (0 : ℝ)..x₂, Real.cos (π * (q : ℝ) * x₁ / L)) := by
    rw [continuous_iff_continuousAt]
    intro x₂
    exact (intervalIntegral.integral_hasDerivAt_right
      (hcont2.intervalIntegrable 0 x₂) (hcont2.stronglyMeasurableAtFilter _ _)
      hcont2.continuousAt).continuousAt
  have hcont : Continuous (fun x₂ ↦
      (∫ x₁ in (0 : ℝ)..x₂, Real.cos (π * (p : ℝ) * x₁ / L)) *
        Real.cos (π * (q : ℝ) * x₂ / L) -
      (∫ x₁ in (0 : ℝ)..x₂, Real.cos (π * (q : ℝ) * x₁ / L)) *
        Real.cos (π * (p : ℝ) * x₂ / L)) :=
    (hprim1.mul hcont2).sub (hprim2.mul hcont1)
  refine hcont.congr fun x₂ ↦ ?_
  have hi1 : IntervalIntegrable
      (fun x₁ ↦ Real.cos (π * (p : ℝ) * x₁ / L) * Real.cos (π * (q : ℝ) * x₂ / L))
      volume 0 x₂ := (hcont1.mul continuous_const).intervalIntegrable 0 x₂
  have hi2 : IntervalIntegrable
      (fun x₁ ↦ Real.cos (π * (q : ℝ) * x₁ / L) * Real.cos (π * (p : ℝ) * x₂ / L))
      volume 0 x₂ := (hcont2.mul continuous_const).intervalIntegrable 0 x₂
  change _ = ∫ x₁ in (0 : ℝ)..x₂,
    (Real.cos (π * (p : ℝ) * x₁ / L) * Real.cos (π * (q : ℝ) * x₂ / L) -
      Real.cos (π * (q : ℝ) * x₁ / L) * Real.cos (π * (p : ℝ) * x₂ / L))
  rw [intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]

private lemma integral_simplex_cosineKernel_zero_left {L : ℝ} (hL : 0 < L)
    {q : ℤ} (hq : q ≠ 0) :
    ∫ x₂ in (0 : ℝ)..L, ∫ x₁ in (0 : ℝ)..x₂, cosineKernelIntegrand L 0 q x₁ x₂ =
      if Even q then 0 else -4 * L ^ 2 / (π ^ 2 * (q : ℝ) ^ 2) := by
  set b : ℝ := π * (q : ℝ) / L
  have hb : b ≠ 0 := by
    have hq_r : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hL_ne : L ≠ 0 := hL.ne'
    positivity
  have hinner : ∀ x₂ : ℝ,
      ∫ x₁ in (0 : ℝ)..x₂, cosineKernelIntegrand L 0 q x₁ x₂ =
        x₂ * Real.cos (b * x₂) - Real.sin (b * x₂) / b := fun x₂ ↦ by
    have hrew : (fun x₁ ↦ cosineKernelIntegrand L 0 q x₁ x₂) =
        fun x₁ ↦ Real.cos (b * x₂) - Real.cos (b * x₁) := by
      ext x₁
      rw [cosineKernelIntegrand]
      have harg1 : π * ((0 : ℤ) : ℝ) * x₁ / L = 0 := by simp
      have harg2 : π * ((0 : ℤ) : ℝ) * x₂ / L = 0 := by simp
      have harg3 : π * (q : ℝ) * x₁ / L = b * x₁ := by simp [b]; ring
      have harg4 : π * (q : ℝ) * x₂ / L = b * x₂ := by simp [b]; ring
      rw [harg1, harg2, harg3, harg4, Real.cos_zero]
      ring
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ Real.cos (b * x₂)) volume 0 x₂ :=
      intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun x₁ ↦ Real.cos (b * x₁)) volume 0 x₂ :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x₂
    rw [hrew, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_cos_mul_zero_right hb]
  simp_rw [hinner]
  let F : ℝ → ℝ := fun x ↦ x * Real.sin (b * x) / b + 2 * Real.cos (b * x) / b ^ 2
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt F (x * Real.cos (b * x) - Real.sin (b * x) / b) x := fun x _ ↦ by
    have hbx : HasDerivAt (fun t ↦ b * t) b x := by
      simpa using (hasDerivAt_id x).const_mul b
    have hsin : HasDerivAt (fun t ↦ Real.sin (b * t)) (Real.cos (b * x) * b) x :=
      (Real.hasDerivAt_sin (b * x)).comp x hbx
    have hcos : HasDerivAt (fun t ↦ Real.cos (b * t)) (-Real.sin (b * x) * b) x :=
      (Real.hasDerivAt_cos (b * x)).comp x hbx
    have h1 : HasDerivAt (fun t ↦ t * Real.sin (b * t) / b)
        ((1 * Real.sin (b * x) + x * (Real.cos (b * x) * b)) / b) x :=
      ((hasDerivAt_id x).mul hsin).div_const b
    have h2 : HasDerivAt (fun t ↦ 2 * Real.cos (b * t) / b ^ 2)
        (2 * (-Real.sin (b * x) * b) / b ^ 2) x :=
      (hcos.const_mul 2).div_const (b ^ 2)
    convert h1.add h2 using 1
    field_simp
    ring
  have hcont : Continuous (fun x ↦ x * Real.cos (b * x) - Real.sin (b * x) / b) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 L)]
  have hbL : b * L = (q : ℝ) * π := by
    simp only [b]
    field_simp [hL.ne']
  have hsinL : Real.sin (b * L) = 0 := by
    rw [hbL]
    exact Real.sin_int_mul_pi q
  have hcosL : Real.cos (b * L) = if Even q then 1 else -1 := by
    rw [hbL]
    exact cos_int_mul_pi_eq q
  dsimp only [F]
  rw [hsinL, hcosL]
  simp only [mul_zero, Real.cos_zero, zero_div, zero_add]
  split_ifs with hqe
  · ring
  · have hb_eq : b = π * (q : ℝ) / L := rfl
    rw [hb_eq]
    have hq_r : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hL_ne : L ≠ 0 := hL.ne'
    field_simp
    ring

private lemma integral_simplex_cosineKernel_nonzero {L : ℝ} (hL : 0 < L)
    {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q) (hpnq : p ≠ -q) :
    ∫ x₂ in (0 : ℝ)..L, ∫ x₁ in (0 : ℝ)..x₂, cosineKernelIntegrand L p q x₁ x₂ =
      if Even (p + q) then 0 else 4 * L ^ 2 / (π ^ 2 * ((p : ℝ) ^ 2 - (q : ℝ) ^ 2)) := by
  set a : ℝ := π * (p : ℝ) / L
  set b : ℝ := π * (q : ℝ) / L
  have hp_r : (p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp
  have hq_r : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hpq_r : (p : ℝ) - (q : ℝ) ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hpq)
  have hadd_r : (p : ℝ) + (q : ℝ) ≠ 0 := by
    intro h
    apply hpnq
    have h' : (p : ℝ) = ((-q : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.cast_injective h'
  have ha : a ≠ 0 := by
    have hpi := Real.pi_ne_zero
    have hL_ne := hL.ne'
    positivity [hp_r]
  have hb : b ≠ 0 := by
    have hpi := Real.pi_ne_zero
    have hL_ne := hL.ne'
    positivity [hq_r]
  have hab_add : a + b ≠ 0 := by
    have heq : a + b = π * ((p : ℝ) + (q : ℝ)) / L := by simp only [a, b]; ring
    rw [heq]
    have hpi := Real.pi_ne_zero
    have hL_ne := hL.ne'
    exact div_ne_zero (mul_ne_zero hpi hadd_r) hL_ne
  have hab_sub : a - b ≠ 0 := by
    have heq : a - b = π * ((p : ℝ) - (q : ℝ)) / L := by simp only [a, b]; ring
    rw [heq]
    have hpi := Real.pi_ne_zero
    have hL_ne := hL.ne'
    exact div_ne_zero (mul_ne_zero hpi hpq_r) hL_ne
  have hinner : ∀ x₂ : ℝ,
      ∫ x₁ in (0 : ℝ)..x₂, cosineKernelIntegrand L p q x₁ x₂ =
        Real.sin (a * x₂) / a * Real.cos (b * x₂) -
          Real.sin (b * x₂) / b * Real.cos (a * x₂) := fun x₂ ↦ by
    have hrew : (fun x₁ ↦ cosineKernelIntegrand L p q x₁ x₂) =
        fun x₁ ↦ Real.cos (a * x₁) * Real.cos (b * x₂) -
          Real.cos (b * x₁) * Real.cos (a * x₂) := by
      ext x₁
      rw [cosineKernelIntegrand]
      have ha1 : π * (p : ℝ) * x₁ / L = a * x₁ := by simp only [a]; ring
      have ha2 : π * (p : ℝ) * x₂ / L = a * x₂ := by simp only [a]; ring
      have hb1 : π * (q : ℝ) * x₁ / L = b * x₁ := by simp only [b]; ring
      have hb2 : π * (q : ℝ) * x₂ / L = b * x₂ := by simp only [b]; ring
      rw [ha1, ha2, hb1, hb2]
    have hc1 : Continuous (fun x₁ ↦ Real.cos (a * x₁) * Real.cos (b * x₂)) := by fun_prop
    have hc2 : Continuous (fun x₁ ↦ Real.cos (b * x₁) * Real.cos (a * x₂)) := by fun_prop
    rw [hrew, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 x₂)
        (hc2.intervalIntegrable 0 x₂),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      integral_cos_mul_zero_right ha, integral_cos_mul_zero_right hb]
  simp_rw [hinner]
  let c₁ : ℝ := -((b - a) / (2 * a * b * (a + b)))
  let c₂ : ℝ := -((a + b) / (2 * a * b * (a - b)))
  let G : ℝ → ℝ := fun x ↦ c₁ * Real.cos ((a + b) * x) + c₂ * Real.cos ((a - b) * x)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt G (Real.sin (a * x) / a * Real.cos (b * x) -
        Real.sin (b * x) / b * Real.cos (a * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t ↦ (a + b) * t) (a + b) x := by
      simpa using (hasDerivAt_id x).const_mul (a + b)
    have h2 : HasDerivAt (fun t ↦ (a - b) * t) (a - b) x := by
      simpa using (hasDerivAt_id x).const_mul (a - b)
    have hc1' : HasDerivAt (fun t ↦ c₁ * Real.cos ((a + b) * t))
        (c₁ * (-Real.sin ((a + b) * x) * (a + b))) x :=
      ((Real.hasDerivAt_cos ((a + b) * x)).comp x h1).const_mul c₁
    have hc2' : HasDerivAt (fun t ↦ c₂ * Real.cos ((a - b) * t))
        (c₂ * (-Real.sin ((a - b) * x) * (a - b))) x :=
      ((Real.hasDerivAt_cos ((a - b) * x)).comp x h2).const_mul c₂
    convert hc1'.add hc2' using 1
    have harg1 : (a + b) * x = a * x + b * x := by ring
    have harg2 : (a - b) * x = a * x - b * x := by ring
    rw [harg1, harg2, Real.sin_add, Real.sin_sub]
    dsimp only [c₁, c₂]
    field_simp
    ring
  have hcont : Continuous (fun x ↦
      Real.sin (a * x) / a * Real.cos (b * x) -
        Real.sin (b * x) / b * Real.cos (a * x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 L)]
  have haddL : (a + b) * L = ((p + q : ℤ) : ℝ) * π := by
    simp only [a, b]
    push_cast
    field_simp [hL.ne']
  have hsubL : (a - b) * L = ((p - q : ℤ) : ℝ) * π := by
    simp only [a, b]
    push_cast
    field_simp [hL.ne']
  have heven_iff : Even (p - q) ↔ Even (p + q) := by
    simp only [Int.even_iff]
    omega
  dsimp only [G]
  rw [haddL, hsubL, cos_int_mul_pi_eq (p + q), cos_int_mul_pi_eq (p - q)]
  simp only [mul_zero, Real.cos_zero, heven_iff]
  split_ifs with hpqe
  · ring
  · dsimp only [c₁, c₂]
    have ha_eq : a = π * (p : ℝ) / L := rfl
    have hb_eq : b = π * (q : ℝ) / L := rfl
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hL_ne : L ≠ 0 := hL.ne'
    have hp2q2 : (p : ℝ) ^ 2 - (q : ℝ) ^ 2 ≠ 0 := by
      have hfac : (p : ℝ) ^ 2 - (q : ℝ) ^ 2 = ((p : ℝ) + q) * ((p : ℝ) - q) := by ring
      rw [hfac]
      exact mul_ne_zero hadd_r hpq_r
    rw [ha_eq, hb_eq] at hab_add hab_sub ⊢
    field_simp
    ring

private lemma integral_simplex_cosineKernel {L : ℝ} (hL : 0 < L) (p q : ℤ) :
    ∫ x₂ in (0 : ℝ)..L, ∫ x₁ in (0 : ℝ)..x₂, cosineKernelIntegrand L p q x₁ x₂ =
      if Even (p + q) then 0 else 4 * L ^ 2 / (π ^ 2 * ((p : ℝ) ^ 2 - (q : ℝ) ^ 2)) := by
  by_cases hpq : p = q
  · subst hpq
    have hev : Even (p + p) := ⟨p, by ring⟩
    simp only [cosineKernelIntegrand, sub_self, intervalIntegral.integral_zero]
    split_ifs
    rfl
  · by_cases hpnq : p = -q
    · subst hpnq
      have hev : Even (-q + q) := ⟨0, by ring⟩
      have hzero : ∀ x₁ x₂ : ℝ, cosineKernelIntegrand L (-q) q x₁ x₂ = 0 := fun x₁ x₂ ↦ by
        rw [cosineKernelIntegrand_neg_left, cosineKernelIntegrand, sub_self]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
      simp [hzero]
    · by_cases hp0 : p = 0
      · subst hp0
        have hq0 : q ≠ 0 := fun h ↦ hpq h.symm
        rw [integral_simplex_cosineKernel_zero_left hL hq0, zero_add]
        split_ifs <;> ring
      · by_cases hq0 : q = 0
        · subst hq0
          have hswap : (fun x₂ ↦ ∫ x₁ in (0 : ℝ)..x₂, cosineKernelIntegrand L p 0 x₁ x₂) =
              fun x₂ ↦ -(∫ x₁ in (0 : ℝ)..x₂, cosineKernelIntegrand L 0 p x₁ x₂) := by
            ext x₂
            simp_rw [cosineKernelIntegrand_swap L p 0, intervalIntegral.integral_neg]
          rw [hswap, intervalIntegral.integral_neg,
            integral_simplex_cosineKernel_zero_left hL hp0, add_zero]
          split_ifs <;> ring
        · exact integral_simplex_cosineKernel_nonzero hL hp0 hq0 hpq hpnq

/-! ### Perturbation Matrix Elements and Exact Closed Form -/

namespace TwoParticleSystem

variable (sys : TwoParticleSystem)

/-- Perturbation matrix element
$\langle (n_1, n_2) | \hat{V} | (m_1, m_2) \rangle =
\int_0^L \int_0^{x_2} \Psi^{(0)}_{(n_1,n_2)}(x_1, x_2) \,
(\hat{V} \Psi^{(0)}_{(m_1,m_2)})(x_1, x_2) \, dx_1 \, dx_2$
on the configuration simplex $0 \le x_1 \le x_2 \le L$, where
$\hat{V} = \frac{\hbar^2}{2M_0}(\partial_{x_2}^2 - \partial_{x_1}^2)$. -/
noncomputable def perturbationMatrixElement (n₁ n₂ m₁ m₂ : ℕ) : ℝ :=
  ∫ x₂ in (0 : ℝ)..sys.boxLength, ∫ x₁ in (0 : ℝ)..x₂,
    sys.unperturbedEigenstate n₁ n₂ x₁ x₂ *
      ((sys.hbar ^ 2 / (2 * sys.reducedMass)) *
        (iteratedDeriv 2 (fun t ↦ sys.unperturbedEigenstate m₁ m₂ x₁ t) x₂ -
          iteratedDeriv 2 (fun t ↦ sys.unperturbedEigenstate m₁ m₂ t x₂) x₁))

/-- Definitional formula for `TwoParticleSystem.perturbationMatrixElement`. -/
lemma perturbationMatrixElement_def (n₁ n₂ m₁ m₂ : ℕ) :
    sys.perturbationMatrixElement n₁ n₂ m₁ m₂ =
      ∫ x₂ in (0 : ℝ)..sys.boxLength, ∫ x₁ in (0 : ℝ)..x₂,
        sys.unperturbedEigenstate n₁ n₂ x₁ x₂ *
          ((sys.hbar ^ 2 / (2 * sys.reducedMass)) *
            (iteratedDeriv 2 (fun t ↦ sys.unperturbedEigenstate m₁ m₂ x₁ t) x₂ -
              iteratedDeriv 2 (fun t ↦ sys.unperturbedEigenstate m₁ m₂ t x₂) x₁)) := by
  rfl

/-- Energy-scaled perturbation matrix element
$v_{(n_1,n_2),(m_1,m_2)} = \frac{1}{T_0} \langle (n_1, n_2) | \hat{V} | (m_1, m_2) \rangle$. -/
noncomputable def energyScaledMatrixElement (n₁ n₂ m₁ m₂ : ℕ) : ℝ :=
  sys.perturbationMatrixElement n₁ n₂ m₁ m₂ / sys.energyScale

/-- Definitional formula for `TwoParticleSystem.energyScaledMatrixElement`. -/
lemma energyScaledMatrixElement_def (n₁ n₂ m₁ m₂ : ℕ) :
    sys.energyScaledMatrixElement n₁ n₂ m₁ m₂ =
      sys.perturbationMatrixElement n₁ n₂ m₁ m₂ / sys.energyScale := by
  rfl

end TwoParticleSystem

/-- Closed-form 8-factor expression for the energy-scaled perturbation matrix element
$v_{(n_1,n_2),(m_1,m_2)}$: zero when $n_1 + n_2 + m_1 + m_2$ is even, and the exact rational
multiple of $1/\pi^2$ when $n_1 + n_2 + m_1 + m_2$ is odd. -/
noncomputable def exactMatrixElementFormula (n₁ n₂ m₁ m₂ : ℕ) : ℝ :=
  if Even (n₁ + n₂ + m₁ + m₂) then 0
  else
    let a₁ : ℝ := n₁
    let a₂ : ℝ := n₂
    let b₁ : ℝ := m₁
    let b₂ : ℝ := m₂
    (256 / π ^ 2) *
      (a₁ * b₁ * a₂ * b₂ * (a₁ ^ 2 - a₂ ^ 2) * (b₁ ^ 2 - b₂ ^ 2)) /
      ((a₁ + b₁ + a₂ + b₂) * (a₁ + b₁ - a₂ - b₂) *
       (a₁ - b₁ + a₂ - b₂) * (a₁ - b₁ - a₂ + b₂) *
       (a₁ + b₁ + a₂ - b₂) * (a₁ + b₁ - a₂ + b₂) *
       (a₁ - b₁ + a₂ + b₂) * (-a₁ + b₁ + a₂ + b₂))

/-- Definitional formula for `exactMatrixElementFormula`. -/
lemma exactMatrixElementFormula_def (n₁ n₂ m₁ m₂ : ℕ) :
    exactMatrixElementFormula n₁ n₂ m₁ m₂ =
      if Even (n₁ + n₂ + m₁ + m₂) then 0
      else
        let a₁ : ℝ := n₁
        let a₂ : ℝ := n₂
        let b₁ : ℝ := m₁
        let b₂ : ℝ := m₂
        (256 / π ^ 2) *
          (a₁ * b₁ * a₂ * b₂ * (a₁ ^ 2 - a₂ ^ 2) * (b₁ ^ 2 - b₂ ^ 2)) /
          ((a₁ + b₁ + a₂ + b₂) * (a₁ + b₁ - a₂ - b₂) *
           (a₁ - b₁ + a₂ - b₂) * (a₁ - b₁ - a₂ + b₂) *
           (a₁ + b₁ + a₂ - b₂) * (a₁ + b₁ - a₂ + b₂) *
           (a₁ - b₁ + a₂ + b₂) * (-a₁ + b₁ + a₂ + b₂)) := by
  rfl

/-- Evaluation of `exactMatrixElementFormula` in the even-parity sector. -/
lemma exactMatrixElementFormula_even {n₁ n₂ m₁ m₂ : ℕ}
    (h : Even (n₁ + n₂ + m₁ + m₂)) :
    exactMatrixElementFormula n₁ n₂ m₁ m₂ = 0 := by
  rw [exactMatrixElementFormula_def, ite_eq_left_iff.mpr fun hne ↦ absurd h hne]

/-- Evaluation of `exactMatrixElementFormula` in the odd-parity sector. -/
lemma exactMatrixElementFormula_odd {n₁ n₂ m₁ m₂ : ℕ}
    (h : Odd (n₁ + n₂ + m₁ + m₂)) :
    exactMatrixElementFormula n₁ n₂ m₁ m₂ =
      (256 / π ^ 2) *
        ((n₁ : ℝ) * m₁ * n₂ * m₂ * ((n₁ : ℝ) ^ 2 - n₂ ^ 2) * ((m₁ : ℝ) ^ 2 - m₂ ^ 2)) /
        (((n₁ : ℝ) + m₁ + n₂ + m₂) * ((n₁ : ℝ) + m₁ - n₂ - m₂) *
         ((n₁ : ℝ) - m₁ + n₂ - m₂) * ((n₁ : ℝ) - m₁ - n₂ + m₂) *
         ((n₁ : ℝ) + m₁ + n₂ - m₂) * ((n₁ : ℝ) + m₁ - n₂ + m₂) *
         ((n₁ : ℝ) - m₁ + n₂ + m₂) * (-(n₁ : ℝ) + m₁ + n₂ + m₂)) := by
  rw [exactMatrixElementFormula_def, ite_eq_right_iff.mpr fun hne ↦
    absurd hne (Nat.not_even_iff_odd.mpr h)]

private lemma eigenmode_prod_eq_cosineKernel (sys : TwoParticleSystem)
    (n₁ n₂ m₁ m₂ : ℕ) (x₁ x₂ : ℝ) :
    sys.unperturbedEigenstate n₁ n₂ x₁ x₂ *
        (sys.singleMode m₁ x₁ * sys.singleMode m₂ x₂ +
          sys.singleMode m₂ x₁ * sys.singleMode m₁ x₂) =
      (1 / sys.boxLength ^ 2) *
        (cosineKernelIntegrand sys.boxLength (n₁ - m₁) (n₂ - m₂) x₁ x₂ -
         cosineKernelIntegrand sys.boxLength (n₁ - m₁) (n₂ + m₂) x₁ x₂ -
         cosineKernelIntegrand sys.boxLength (n₁ + m₁) (n₂ - m₂) x₁ x₂ +
         cosineKernelIntegrand sys.boxLength (n₁ + m₁) (n₂ + m₂) x₁ x₂ +
         cosineKernelIntegrand sys.boxLength (n₁ - m₂) (n₂ - m₁) x₁ x₂ -
         cosineKernelIntegrand sys.boxLength (n₁ - m₂) (n₂ + m₁) x₁ x₂ -
         cosineKernelIntegrand sys.boxLength (n₁ + m₂) (n₂ - m₁) x₁ x₂ +
         cosineKernelIntegrand sys.boxLength (n₁ + m₂) (n₂ + m₁) x₁ x₂) := by
  have hL : 0 ≤ 2 / sys.boxLength := by
    have := sys.boxLength_pos
    positivity
  have hsq : Real.sqrt (2 / sys.boxLength) ^ 4 = 4 / sys.boxLength ^ 2 := by
    calc Real.sqrt (2 / sys.boxLength) ^ 4
        = (Real.sqrt (2 / sys.boxLength) ^ 2) ^ 2 := by ring
      _ = (2 / sys.boxLength) ^ 2 := by rw [Real.sq_sqrt hL]
      _ = 4 / sys.boxLength ^ 2 := by ring
  rw [sys.unperturbedEigenstate_def,
    sys.singleMode_def n₁ x₁, sys.singleMode_def n₂ x₂,
    sys.singleMode_def n₂ x₁, sys.singleMode_def n₁ x₂,
    sys.singleMode_def m₁ x₁, sys.singleMode_def m₂ x₂,
    sys.singleMode_def m₂ x₁, sys.singleMode_def m₁ x₂,
    sys.wavenumber_def, sys.wavenumber_def, sys.wavenumber_def, sys.wavenumber_def]
  have hsin_prod : ∀ a b : ℕ, ∀ x : ℝ,
      Real.sin (π * (a : ℝ) / sys.boxLength * x) *
          Real.sin (π * (b : ℝ) / sys.boxLength * x) =
        (1 / 2 : ℝ) * (Real.cos (π * ((a : ℤ) - b : ℤ) * x / sys.boxLength) -
          Real.cos (π * ((a : ℤ) + b : ℤ) * x / sys.boxLength)) := fun a b x ↦ by
    have h1 : π * ((a : ℤ) - b : ℤ) * x / sys.boxLength =
        π * (a : ℝ) / sys.boxLength * x - π * (b : ℝ) / sys.boxLength * x := by
      push_cast; ring
    have h2 : π * ((a : ℤ) + b : ℤ) * x / sys.boxLength =
        π * (a : ℝ) / sys.boxLength * x + π * (b : ℝ) / sys.boxLength * x := by
      push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  have hexp :
      (Real.sqrt (2 / sys.boxLength) * Real.sin (π * (n₁ : ℝ) / sys.boxLength * x₁) *
          (Real.sqrt (2 / sys.boxLength) * Real.sin (π * (n₂ : ℝ) / sys.boxLength * x₂)) -
        Real.sqrt (2 / sys.boxLength) * Real.sin (π * (n₂ : ℝ) / sys.boxLength * x₁) *
          (Real.sqrt (2 / sys.boxLength) * Real.sin (π * (n₁ : ℝ) / sys.boxLength * x₂))) *
        (Real.sqrt (2 / sys.boxLength) * Real.sin (π * (m₁ : ℝ) / sys.boxLength * x₁) *
          (Real.sqrt (2 / sys.boxLength) * Real.sin (π * (m₂ : ℝ) / sys.boxLength * x₂)) +
        Real.sqrt (2 / sys.boxLength) * Real.sin (π * (m₂ : ℝ) / sys.boxLength * x₁) *
          (Real.sqrt (2 / sys.boxLength) * Real.sin (π * (m₁ : ℝ) / sys.boxLength * x₂))) =
      Real.sqrt (2 / sys.boxLength) ^ 4 *
        ((Real.sin (π * (n₁ : ℝ) / sys.boxLength * x₁) *
            Real.sin (π * (m₁ : ℝ) / sys.boxLength * x₁)) *
          (Real.sin (π * (n₂ : ℝ) / sys.boxLength * x₂) *
            Real.sin (π * (m₂ : ℝ) / sys.boxLength * x₂)) -
         (Real.sin (π * (n₂ : ℝ) / sys.boxLength * x₁) *
            Real.sin (π * (m₂ : ℝ) / sys.boxLength * x₁)) *
          (Real.sin (π * (n₁ : ℝ) / sys.boxLength * x₂) *
            Real.sin (π * (m₁ : ℝ) / sys.boxLength * x₂)) +
         (Real.sin (π * (n₁ : ℝ) / sys.boxLength * x₁) *
            Real.sin (π * (m₂ : ℝ) / sys.boxLength * x₁)) *
          (Real.sin (π * (n₂ : ℝ) / sys.boxLength * x₂) *
            Real.sin (π * (m₁ : ℝ) / sys.boxLength * x₂)) -
         (Real.sin (π * (n₂ : ℝ) / sys.boxLength * x₁) *
            Real.sin (π * (m₁ : ℝ) / sys.boxLength * x₁)) *
          (Real.sin (π * (n₁ : ℝ) / sys.boxLength * x₂) *
            Real.sin (π * (m₂ : ℝ) / sys.boxLength * x₂))) := by
    ring
  rw [hexp, hsq, hsin_prod n₁ m₁ x₁, hsin_prod n₂ m₂ x₂, hsin_prod n₂ m₂ x₁,
    hsin_prod n₁ m₁ x₂, hsin_prod n₁ m₂ x₁, hsin_prod n₂ m₁ x₂, hsin_prod n₂ m₁ x₁,
    hsin_prod n₁ m₂ x₂]
  simp only [cosineKernelIntegrand]
  ring

private noncomputable def kernelSimplex (L : ℝ) (p q : ℤ) : ℝ :=
  ∫ x₂ in (0 : ℝ)..L, ∫ x₁ in (0 : ℝ)..x₂, cosineKernelIntegrand L p q x₁ x₂

private lemma energyScaledMatrixElement_eq_kernel_sum (sys : TwoParticleSystem)
    (n₁ n₂ m₁ m₂ : ℕ) :
    sys.energyScaledMatrixElement n₁ n₂ m₁ m₂ =
      ((m₁ : ℝ) ^ 2 - (m₂ : ℝ) ^ 2) * (1 / sys.boxLength ^ 2) *
        (kernelSimplex sys.boxLength (n₁ - m₁) (n₂ - m₂) -
         kernelSimplex sys.boxLength (n₁ - m₁) (n₂ + m₂) -
         kernelSimplex sys.boxLength (n₁ + m₁) (n₂ - m₂) +
         kernelSimplex sys.boxLength (n₁ + m₁) (n₂ + m₂) +
         kernelSimplex sys.boxLength (n₁ - m₂) (n₂ - m₁) -
         kernelSimplex sys.boxLength (n₁ - m₂) (n₂ + m₁) -
         kernelSimplex sys.boxLength (n₁ + m₂) (n₂ - m₁) +
         kernelSimplex sys.boxLength (n₁ + m₂) (n₂ + m₁)) := by
  have hT0 : sys.energyScale ≠ 0 := sys.energyScale_pos.ne'
  rw [sys.energyScaledMatrixElement_def, sys.perturbationMatrixElement_def]
  have hop : ∀ x₁ x₂ : ℝ,
      sys.unperturbedEigenstate n₁ n₂ x₁ x₂ *
        ((sys.hbar ^ 2 / (2 * sys.reducedMass)) *
          (iteratedDeriv 2 (fun t ↦ sys.unperturbedEigenstate m₁ m₂ x₁ t) x₂ -
            iteratedDeriv 2 (fun t ↦ sys.unperturbedEigenstate m₁ m₂ t x₂) x₁)) =
      sys.energyScale * (((m₁ : ℝ) ^ 2 - (m₂ : ℝ) ^ 2) * (1 / sys.boxLength ^ 2) *
        (cosineKernelIntegrand sys.boxLength (n₁ - m₁) (n₂ - m₂) x₁ x₂ -
         cosineKernelIntegrand sys.boxLength (n₁ - m₁) (n₂ + m₂) x₁ x₂ -
         cosineKernelIntegrand sys.boxLength (n₁ + m₁) (n₂ - m₂) x₁ x₂ +
         cosineKernelIntegrand sys.boxLength (n₁ + m₁) (n₂ + m₂) x₁ x₂ +
         cosineKernelIntegrand sys.boxLength (n₁ - m₂) (n₂ - m₁) x₁ x₂ -
         cosineKernelIntegrand sys.boxLength (n₁ - m₂) (n₂ + m₁) x₁ x₂ -
         cosineKernelIntegrand sys.boxLength (n₁ + m₂) (n₂ - m₁) x₁ x₂ +
         cosineKernelIntegrand sys.boxLength (n₁ + m₂) (n₂ + m₁) x₁ x₂)) := fun x₁ x₂ ↦ by
    rw [sys.perturbationOperator_iteratedDeriv_eq m₁ m₂ x₁ x₂]
    have hp := eigenmode_prod_eq_cosineKernel sys n₁ n₂ m₁ m₂ x₁ x₂
    calc sys.unperturbedEigenstate n₁ n₂ x₁ x₂ *
          (sys.energyScale * ((m₁ : ℝ) ^ 2 - (m₂ : ℝ) ^ 2) *
            (sys.singleMode m₁ x₁ * sys.singleMode m₂ x₂ +
              sys.singleMode m₂ x₁ * sys.singleMode m₁ x₂))
        = sys.energyScale * ((m₁ : ℝ) ^ 2 - (m₂ : ℝ) ^ 2) *
            (sys.unperturbedEigenstate n₁ n₂ x₁ x₂ *
              (sys.singleMode m₁ x₁ * sys.singleMode m₂ x₂ +
                sys.singleMode m₂ x₁ * sys.singleMode m₁ x₂)) := by ring
      _ = _ := by rw [hp]; ring
  simp_rw [hop, intervalIntegral.integral_const_mul]
  rw [mul_div_cancel_left₀ _ hT0]
  have hci : ∀ p q : ℤ, ∀ x₂ : ℝ,
      IntervalIntegrable (fun x₁ ↦ cosineKernelIntegrand sys.boxLength p q x₁ x₂)
        volume 0 x₂ := fun p q x₂ ↦ by
    have hc : Continuous (fun x₁ ↦ cosineKernelIntegrand sys.boxLength p q x₁ x₂) := by
      simp only [cosineKernelIntegrand]
      fun_prop
    exact hc.intervalIntegrable 0 x₂
  have hco : ∀ p q : ℤ,
      IntervalIntegrable
        (fun x₂ ↦ ∫ x₁ in (0 : ℝ)..x₂, cosineKernelIntegrand sys.boxLength p q x₁ x₂)
        volume 0 sys.boxLength := fun p q ↦
    (continuous_cosineKernel_inner sys.boxLength p q).intervalIntegrable 0 sys.boxLength
  have hinner : ∀ x₂ : ℝ,
      (∫ x₁ in (0 : ℝ)..x₂,
        (cosineKernelIntegrand sys.boxLength (n₁ - m₁) (n₂ - m₂) x₁ x₂ -
         cosineKernelIntegrand sys.boxLength (n₁ - m₁) (n₂ + m₂) x₁ x₂ -
         cosineKernelIntegrand sys.boxLength (n₁ + m₁) (n₂ - m₂) x₁ x₂ +
         cosineKernelIntegrand sys.boxLength (n₁ + m₁) (n₂ + m₂) x₁ x₂ +
         cosineKernelIntegrand sys.boxLength (n₁ - m₂) (n₂ - m₁) x₁ x₂ -
         cosineKernelIntegrand sys.boxLength (n₁ - m₂) (n₂ + m₁) x₁ x₂ -
         cosineKernelIntegrand sys.boxLength (n₁ + m₂) (n₂ - m₁) x₁ x₂ +
         cosineKernelIntegrand sys.boxLength (n₁ + m₂) (n₂ + m₁) x₁ x₂)) =
      (∫ x₁ in (0 : ℝ)..x₂, cosineKernelIntegrand sys.boxLength (n₁ - m₁) (n₂ - m₂) x₁ x₂) -
      (∫ x₁ in (0 : ℝ)..x₂, cosineKernelIntegrand sys.boxLength (n₁ - m₁) (n₂ + m₂) x₁ x₂) -
      (∫ x₁ in (0 : ℝ)..x₂, cosineKernelIntegrand sys.boxLength (n₁ + m₁) (n₂ - m₂) x₁ x₂) +
      (∫ x₁ in (0 : ℝ)..x₂, cosineKernelIntegrand sys.boxLength (n₁ + m₁) (n₂ + m₂) x₁ x₂) +
      (∫ x₁ in (0 : ℝ)..x₂, cosineKernelIntegrand sys.boxLength (n₁ - m₂) (n₂ - m₁) x₁ x₂) -
      (∫ x₁ in (0 : ℝ)..x₂, cosineKernelIntegrand sys.boxLength (n₁ - m₂) (n₂ + m₁) x₁ x₂) -
      (∫ x₁ in (0 : ℝ)..x₂, cosineKernelIntegrand sys.boxLength (n₁ + m₂) (n₂ - m₁) x₁ x₂) +
      (∫ x₁ in (0 : ℝ)..x₂, cosineKernelIntegrand sys.boxLength (n₁ + m₂) (n₂ + m₁) x₁ x₂) := by
    intro x₂
    have h1 := hci (n₁ - m₁) (n₂ - m₂) x₂
    have h2 := hci (n₁ - m₁) (n₂ + m₂) x₂
    have h3 := hci (n₁ + m₁) (n₂ - m₂) x₂
    have h4 := hci (n₁ + m₁) (n₂ + m₂) x₂
    have h5 := hci (n₁ - m₂) (n₂ - m₁) x₂
    have h6 := hci (n₁ - m₂) (n₂ + m₁) x₂
    have h7 := hci (n₁ + m₂) (n₂ - m₁) x₂
    have h8 := hci (n₁ + m₂) (n₂ + m₁) x₂
    rw [intervalIntegral.integral_add
        (by exact (((((h1.sub h2).sub h3).add h4).add h5).sub h6).sub h7) h8,
      intervalIntegral.integral_sub (by exact ((((h1.sub h2).sub h3).add h4).add h5).sub h6) h7,
      intervalIntegral.integral_sub (by exact (((h1.sub h2).sub h3).add h4).add h5) h6,
      intervalIntegral.integral_add (by exact ((h1.sub h2).sub h3).add h4) h5,
      intervalIntegral.integral_add (by exact (h1.sub h2).sub h3) h4,
      intervalIntegral.integral_sub (by exact h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2]
  simp_rw [hinner]
  have k1 := hco (n₁ - m₁) (n₂ - m₂)
  have k2 := hco (n₁ - m₁) (n₂ + m₂)
  have k3 := hco (n₁ + m₁) (n₂ - m₂)
  have k4 := hco (n₁ + m₁) (n₂ + m₂)
  have k5 := hco (n₁ - m₂) (n₂ - m₁)
  have k6 := hco (n₁ - m₂) (n₂ + m₁)
  have k7 := hco (n₁ + m₂) (n₂ - m₁)
  have k8 := hco (n₁ + m₂) (n₂ + m₁)
  rw [intervalIntegral.integral_add
      (by exact (((((k1.sub k2).sub k3).add k4).add k5).sub k6).sub k7) k8,
    intervalIntegral.integral_sub (by exact ((((k1.sub k2).sub k3).add k4).add k5).sub k6) k7,
    intervalIntegral.integral_sub (by exact (((k1.sub k2).sub k3).add k4).add k5) k6,
    intervalIntegral.integral_add (by exact ((k1.sub k2).sub k3).add k4) k5,
    intervalIntegral.integral_add (by exact (k1.sub k2).sub k3) k4,
    intervalIntegral.integral_sub (by exact k1.sub k2) k3,
    intervalIntegral.integral_sub k1 k2]
  rfl

private lemma odd_int_cast_ne_zero {z : ℤ} (hz : Odd z) : (z : ℝ) ≠ 0 := by
  intro h
  have hz0 : z = 0 := Int.cast_injective (show (z : ℝ) = ((0 : ℤ) : ℝ) by simpa using h)
  rw [hz0] at hz
  simp [Int.odd_iff] at hz

namespace TwoParticleSystem

variable (sys : TwoParticleSystem)

/-- Parity selection rule: the energy-scaled perturbation matrix
element $v_{(n_1,n_2),(m_1,m_2)}$ vanishes whenever $n_1 + n_2 + m_1 + m_2$ is even. -/
theorem energyScaledMatrixElement_eq_zero_of_even {n₁ n₂ m₁ m₂ : ℕ}
    (heven : Even (n₁ + n₂ + m₁ + m₂)) :
    sys.energyScaledMatrixElement n₁ n₂ m₁ m₂ = 0 := by
  rw [energyScaledMatrixElement_eq_kernel_sum]
  have hker : ∀ p q : ℤ, Even (p + q) → kernelSimplex sys.boxLength p q = 0 :=
    fun p q hpq ↦ by
      rw [kernelSimplex, integral_simplex_cosineKernel sys.boxLength_pos p q,
        ite_eq_left_iff.mpr fun hne ↦ absurd hpq hne]
  have hsum : Even ((n₁ : ℤ) + n₂ + m₁ + m₂) := by
    obtain ⟨r, hr⟩ := heven
    exact ⟨r, by omega⟩
  have hmod : ((n₁ : ℤ) + n₂ + m₁ + m₂) % 2 = 0 := Int.even_iff.mp hsum
  have e1 : Even (((n₁ : ℤ) - m₁) + ((n₂ : ℤ) - m₂)) := by rw [Int.even_iff]; omega
  have e2 : Even (((n₁ : ℤ) - m₁) + ((n₂ : ℤ) + m₂)) := by rw [Int.even_iff]; omega
  have e3 : Even (((n₁ : ℤ) + m₁) + ((n₂ : ℤ) - m₂)) := by rw [Int.even_iff]; omega
  have e4 : Even (((n₁ : ℤ) + m₁) + ((n₂ : ℤ) + m₂)) := by rw [Int.even_iff]; omega
  have e5 : Even (((n₁ : ℤ) - m₂) + ((n₂ : ℤ) - m₁)) := by rw [Int.even_iff]; omega
  have e6 : Even (((n₁ : ℤ) - m₂) + ((n₂ : ℤ) + m₁)) := by rw [Int.even_iff]; omega
  have e7 : Even (((n₁ : ℤ) + m₂) + ((n₂ : ℤ) - m₁)) := by rw [Int.even_iff]; omega
  have e8 : Even (((n₁ : ℤ) + m₂) + ((n₂ : ℤ) + m₁)) := by rw [Int.even_iff]; omega
  rw [hker _ _ e1, hker _ _ e2, hker _ _ e3, hker _ _ e4,
    hker _ _ e5, hker _ _ e6, hker _ _ e7, hker _ _ e8]
  ring

/-- Exact closed-form evaluation of the energy-scaled perturbation matrix element
when $n_1 + n_2 + m_1 + m_2$ is odd. -/
theorem energyScaledMatrixElement_eq_exact {n₁ n₂ m₁ m₂ : ℕ}
    (hodd : Odd (n₁ + n₂ + m₁ + m₂)) :
    sys.energyScaledMatrixElement n₁ n₂ m₁ m₂ =
      (256 / π ^ 2) *
        ((n₁ : ℝ) * m₁ * n₂ * m₂ * ((n₁ : ℝ) ^ 2 - n₂ ^ 2) * ((m₁ : ℝ) ^ 2 - m₂ ^ 2)) /
        (((n₁ : ℝ) + m₁ + n₂ + m₂) * ((n₁ : ℝ) + m₁ - n₂ - m₂) *
         ((n₁ : ℝ) - m₁ + n₂ - m₂) * ((n₁ : ℝ) - m₁ - n₂ + m₂) *
         ((n₁ : ℝ) + m₁ + n₂ - m₂) * ((n₁ : ℝ) + m₁ - n₂ + m₂) *
         ((n₁ : ℝ) - m₁ + n₂ + m₂) * (-(n₁ : ℝ) + m₁ + n₂ + m₂)) := by
  rw [energyScaledMatrixElement_eq_kernel_sum]
  have hsum : Odd ((n₁ : ℤ) + n₂ + m₁ + m₂) := by
    obtain ⟨r, hr⟩ := hodd
    exact ⟨r, by omega⟩
  have hmod : ((n₁ : ℤ) + n₂ + m₁ + m₂) % 2 = 1 := Int.odd_iff.mp hsum
  have hker : ∀ p q : ℤ, Odd (p + q) →
      kernelSimplex sys.boxLength p q =
        4 * sys.boxLength ^ 2 / (π ^ 2 * ((p : ℝ) ^ 2 - (q : ℝ) ^ 2)) :=
    fun p q hpq ↦ by
      rw [kernelSimplex, integral_simplex_cosineKernel sys.boxLength_pos p q,
        ite_eq_right_iff.mpr fun hev ↦ absurd hev (Int.not_even_iff_odd.mpr hpq)]
  have o1 : Odd (((n₁ : ℤ) - m₁) + ((n₂ : ℤ) - m₂)) := by rw [Int.odd_iff]; omega
  have o2 : Odd (((n₁ : ℤ) - m₁) + ((n₂ : ℤ) + m₂)) := by rw [Int.odd_iff]; omega
  have o3 : Odd (((n₁ : ℤ) + m₁) + ((n₂ : ℤ) - m₂)) := by rw [Int.odd_iff]; omega
  have o4 : Odd (((n₁ : ℤ) + m₁) + ((n₂ : ℤ) + m₂)) := by rw [Int.odd_iff]; omega
  have o5 : Odd (((n₁ : ℤ) - m₂) + ((n₂ : ℤ) - m₁)) := by rw [Int.odd_iff]; omega
  have o6 : Odd (((n₁ : ℤ) - m₂) + ((n₂ : ℤ) + m₁)) := by rw [Int.odd_iff]; omega
  have o7 : Odd (((n₁ : ℤ) + m₂) + ((n₂ : ℤ) - m₁)) := by rw [Int.odd_iff]; omega
  have o8 : Odd (((n₁ : ℤ) + m₂) + ((n₂ : ℤ) + m₁)) := by rw [Int.odd_iff]; omega
  rw [hker _ _ o1, hker _ _ o2, hker _ _ o3, hker _ _ o4,
    hker _ _ o5, hker _ _ o6, hker _ _ o7, hker _ _ o8]
  have f1 : ((n₁ : ℝ) + m₁ + n₂ + m₂) ≠ 0 := by
    exact_mod_cast odd_int_cast_ne_zero
      (show Odd ((n₁ : ℤ) + m₁ + n₂ + m₂) by rw [Int.odd_iff]; omega)
  have f2 : ((n₁ : ℝ) + m₁ - n₂ - m₂) ≠ 0 := by
    exact_mod_cast odd_int_cast_ne_zero
      (show Odd ((n₁ : ℤ) + m₁ - n₂ - m₂) by rw [Int.odd_iff]; omega)
  have f3 : ((n₁ : ℝ) - m₁ + n₂ - m₂) ≠ 0 := by
    exact_mod_cast odd_int_cast_ne_zero
      (show Odd ((n₁ : ℤ) - m₁ + n₂ - m₂) by rw [Int.odd_iff]; omega)
  have f4 : ((n₁ : ℝ) - m₁ - n₂ + m₂) ≠ 0 := by
    exact_mod_cast odd_int_cast_ne_zero
      (show Odd ((n₁ : ℤ) - m₁ - n₂ + m₂) by rw [Int.odd_iff]; omega)
  have f5 : ((n₁ : ℝ) + m₁ + n₂ - m₂) ≠ 0 := by
    exact_mod_cast odd_int_cast_ne_zero
      (show Odd ((n₁ : ℤ) + m₁ + n₂ - m₂) by rw [Int.odd_iff]; omega)
  have f6 : ((n₁ : ℝ) + m₁ - n₂ + m₂) ≠ 0 := by
    exact_mod_cast odd_int_cast_ne_zero
      (show Odd ((n₁ : ℤ) + m₁ - n₂ + m₂) by rw [Int.odd_iff]; omega)
  have f7 : ((n₁ : ℝ) - m₁ + n₂ + m₂) ≠ 0 := by
    exact_mod_cast odd_int_cast_ne_zero
      (show Odd ((n₁ : ℤ) - m₁ + n₂ + m₂) by rw [Int.odd_iff]; omega)
  have f8 : (-(n₁ : ℝ) + m₁ + n₂ + m₂) ≠ 0 := by
    exact_mod_cast odd_int_cast_ne_zero
      (show Odd (-(n₁ : ℤ) + m₁ + n₂ + m₂) by rw [Int.odd_iff]; omega)
  have d1 : (((n₁ : ℤ) - m₁ : ℤ) : ℝ) ^ 2 - (((n₂ : ℤ) - m₂ : ℤ) : ℝ) ^ 2 ≠ 0 := by
    push_cast
    rw [show ((n₁ : ℝ) - m₁) ^ 2 - ((n₂ : ℝ) - m₂) ^ 2 =
      ((n₁ : ℝ) - m₁ + n₂ - m₂) * ((n₁ : ℝ) - m₁ - n₂ + m₂) by ring]
    exact mul_ne_zero f3 f4
  have d2 : (((n₁ : ℤ) - m₁ : ℤ) : ℝ) ^ 2 - (((n₂ : ℤ) + m₂ : ℤ) : ℝ) ^ 2 ≠ 0 := by
    push_cast
    rw [show ((n₁ : ℝ) - m₁) ^ 2 - ((n₂ : ℝ) + m₂) ^ 2 =
      -((n₁ : ℝ) - m₁ + n₂ + m₂) * (-(n₁ : ℝ) + m₁ + n₂ + m₂) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr f7) f8
  have d3 : (((n₁ : ℤ) + m₁ : ℤ) : ℝ) ^ 2 - (((n₂ : ℤ) - m₂ : ℤ) : ℝ) ^ 2 ≠ 0 := by
    push_cast
    rw [show ((n₁ : ℝ) + m₁) ^ 2 - ((n₂ : ℝ) - m₂) ^ 2 =
      ((n₁ : ℝ) + m₁ + n₂ - m₂) * ((n₁ : ℝ) + m₁ - n₂ + m₂) by ring]
    exact mul_ne_zero f5 f6
  have d4 : (((n₁ : ℤ) + m₁ : ℤ) : ℝ) ^ 2 - (((n₂ : ℤ) + m₂ : ℤ) : ℝ) ^ 2 ≠ 0 := by
    push_cast
    rw [show ((n₁ : ℝ) + m₁) ^ 2 - ((n₂ : ℝ) + m₂) ^ 2 =
      ((n₁ : ℝ) + m₁ + n₂ + m₂) * ((n₁ : ℝ) + m₁ - n₂ - m₂) by ring]
    exact mul_ne_zero f1 f2
  have d5 : (((n₁ : ℤ) - m₂ : ℤ) : ℝ) ^ 2 - (((n₂ : ℤ) - m₁ : ℤ) : ℝ) ^ 2 ≠ 0 := by
    push_cast
    rw [show ((n₁ : ℝ) - m₂) ^ 2 - ((n₂ : ℝ) - m₁) ^ 2 =
      ((n₁ : ℝ) - m₁ + n₂ - m₂) * ((n₁ : ℝ) + m₁ - n₂ - m₂) by ring]
    exact mul_ne_zero f3 f2
  have d6 : (((n₁ : ℤ) - m₂ : ℤ) : ℝ) ^ 2 - (((n₂ : ℤ) + m₁ : ℤ) : ℝ) ^ 2 ≠ 0 := by
    push_cast
    rw [show ((n₁ : ℝ) - m₂) ^ 2 - ((n₂ : ℝ) + m₁) ^ 2 =
      -((n₁ : ℝ) + m₁ + n₂ - m₂) * (-(n₁ : ℝ) + m₁ + n₂ + m₂) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr f5) f8
  have d7 : (((n₁ : ℤ) + m₂ : ℤ) : ℝ) ^ 2 - (((n₂ : ℤ) - m₁ : ℤ) : ℝ) ^ 2 ≠ 0 := by
    push_cast
    rw [show ((n₁ : ℝ) + m₂) ^ 2 - ((n₂ : ℝ) - m₁) ^ 2 =
      ((n₁ : ℝ) - m₁ + n₂ + m₂) * ((n₁ : ℝ) + m₁ - n₂ + m₂) by ring]
    exact mul_ne_zero f7 f6
  have d8 : (((n₁ : ℤ) + m₂ : ℤ) : ℝ) ^ 2 - (((n₂ : ℤ) + m₁ : ℤ) : ℝ) ^ 2 ≠ 0 := by
    push_cast
    rw [show ((n₁ : ℝ) + m₂) ^ 2 - ((n₂ : ℝ) + m₁) ^ 2 =
      ((n₁ : ℝ) + m₁ + n₂ + m₂) * ((n₁ : ℝ) - m₁ - n₂ + m₂) by ring]
    exact mul_ne_zero f1 f4
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hL : sys.boxLength ≠ 0 := sys.boxLength_pos.ne'
  push_cast at d1 d2 d3 d4 d5 d6 d7 d8 ⊢
  field_simp
  ring

/-- Universal identification of `energyScaledMatrixElement` with `exactMatrixElementFormula`
for all quantum numbers $n_1, n_2, m_1, m_2 \in \mathbb{N}$ (showing independence of
$(M_1, M_2, L, \hbar)$). -/
theorem energyScaledMatrixElement_eq_formula (n₁ n₂ m₁ m₂ : ℕ) :
    sys.energyScaledMatrixElement n₁ n₂ m₁ m₂ = exactMatrixElementFormula n₁ n₂ m₁ m₂ := by
  by_cases h : Even (n₁ + n₂ + m₁ + m₂)
  · rw [sys.energyScaledMatrixElement_eq_zero_of_even h, exactMatrixElementFormula_even h]
  · have hodd : Odd (n₁ + n₂ + m₁ + m₂) := Nat.not_even_iff_odd.mp h
    rw [sys.energyScaledMatrixElement_eq_exact hodd, exactMatrixElementFormula_odd hodd]

/-- Exchange symmetry $v_{(n_1,n_2),(m_1,m_2)} = v_{(m_1,m_2),(n_1,n_2)}$ reflecting
self-adjointness of the perturbation operator $\hat{V}$ on the Dirichlet eigenbasis. -/
theorem energyScaledMatrixElement_symm (n₁ n₂ m₁ m₂ : ℕ) :
    sys.energyScaledMatrixElement n₁ n₂ m₁ m₂ = sys.energyScaledMatrixElement m₁ m₂ n₁ n₂ := by
  rw [sys.energyScaledMatrixElement_eq_formula, sys.energyScaledMatrixElement_eq_formula]
  by_cases h : Even (n₁ + n₂ + m₁ + m₂)
  · have h' : Even (m₁ + m₂ + n₁ + n₂) := by
      rw [show m₁ + m₂ + n₁ + n₂ = n₁ + n₂ + m₁ + m₂ by omega]
      exact h
    rw [exactMatrixElementFormula_even h, exactMatrixElementFormula_even h']
  · have hodd : Odd (n₁ + n₂ + m₁ + m₂) := Nat.not_even_iff_odd.mp h
    have hodd' : Odd (m₁ + m₂ + n₁ + n₂) := by
      rw [show m₁ + m₂ + n₁ + n₂ = n₁ + n₂ + m₁ + m₂ by omega]
      exact hodd
    rw [exactMatrixElementFormula_odd hodd, exactMatrixElementFormula_odd hodd']
    ring

/-- Exchange symmetry of the unscaled perturbation matrix element
$\langle (n_1, n_2) | \hat{V} | (m_1, m_2) \rangle =
\langle (m_1, m_2) | \hat{V} | (n_1, n_2) \rangle$. -/
theorem perturbationMatrixElement_symm (n₁ n₂ m₁ m₂ : ℕ) :
    sys.perturbationMatrixElement n₁ n₂ m₁ m₂ = sys.perturbationMatrixElement m₁ m₂ n₁ n₂ := by
  have h := congrArg (· * sys.energyScale) (sys.energyScaledMatrixElement_symm n₁ n₂ m₁ m₂)
  rwa [sys.energyScaledMatrixElement_def, sys.energyScaledMatrixElement_def,
    div_mul_cancel₀ _ sys.energyScale_pos.ne',
    div_mul_cancel₀ _ sys.energyScale_pos.ne'] at h

/-- Concrete exact check $v_{(1,2),(1,3)} = \frac{4096}{175\pi^2}$. -/
theorem exactMatrixElementFormula_example_1_2_1_3 :
    exactMatrixElementFormula 1 2 1 3 = 4096 / (175 * π ^ 2) := by
  have hodd : Odd (1 + 2 + 1 + 3) := ⟨3, by norm_num⟩
  rw [exactMatrixElementFormula_odd hodd]
  norm_num
  ring

/-- Concrete matrix-element check $\frac{1}{T_0}\langle 1,2 | \hat{V} | 1,3 \rangle =
\frac{4096}{175\pi^2}$. -/
theorem energyScaledMatrixElement_example_1_2_1_3 :
    sys.energyScaledMatrixElement 1 2 1 3 = 4096 / (175 * π ^ 2) := by
  rw [sys.energyScaledMatrixElement_eq_formula, exactMatrixElementFormula_example_1_2_1_3]

end TwoParticleSystem

/-! ### Semiclassical and $1\!:\!0$ Resonance Asymptotic Regimes -/

/-- Semiclassical asymptotic approximation
$\frac{4}{\pi^2}\frac{N_1^2 - N_2^2}{\Delta n_1^2 - \Delta n_2^2}$ with
$N_i = (n_i + m_i)/2$ and $\Delta n_i = n_i - m_i$. -/
noncomputable def semiclassicalMatrixApprox (n₁ n₂ m₁ m₂ : ℕ) : ℝ :=
  (4 / π ^ 2) *
    (((((n₁ : ℝ) + (m₁ : ℝ)) / 2) ^ 2 - (((n₂ : ℝ) + (m₂ : ℝ)) / 2) ^ 2) /
      (((n₁ : ℝ) - (m₁ : ℝ)) ^ 2 - ((n₂ : ℝ) - (m₂ : ℝ)) ^ 2))

/-- Definitional formula for `semiclassicalMatrixApprox`. -/
lemma semiclassicalMatrixApprox_def (n₁ n₂ m₁ m₂ : ℕ) :
    semiclassicalMatrixApprox n₁ n₂ m₁ m₂ =
      (4 / π ^ 2) *
        (((((n₁ : ℝ) + (m₁ : ℝ)) / 2) ^ 2 - (((n₂ : ℝ) + (m₂ : ℝ)) / 2) ^ 2) /
          (((n₁ : ℝ) - (m₁ : ℝ)) ^ 2 - ((n₂ : ℝ) - (m₂ : ℝ)) ^ 2)) := by
  rfl

private lemma exactMatrixElementFormula_div_semiclassical {n₁ n₂ m₁ m₂ : ℕ}
    (hodd : Odd (n₁ + n₂ + m₁ + m₂)) :
    let N₁ : ℝ := ((n₁ : ℝ) + m₁) / 2
    let N₂ : ℝ := ((n₂ : ℝ) + m₂) / 2
    let d₁ : ℝ := (n₁ : ℝ) - m₁
    let d₂ : ℝ := (n₂ : ℝ) - m₂
    exactMatrixElementFormula n₁ n₂ m₁ m₂ / semiclassicalMatrixApprox n₁ n₂ m₁ m₂ =
      ((4 * N₁ ^ 2 - d₁ ^ 2) * (4 * N₂ ^ 2 - d₂ ^ 2) /
          ((4 * N₁ ^ 2 - d₂ ^ 2) * (4 * N₂ ^ 2 - d₁ ^ 2))) *
        (((n₁ : ℝ) ^ 2 - (n₂ : ℝ) ^ 2) * ((m₁ : ℝ) ^ 2 - (m₂ : ℝ) ^ 2) /
          (N₁ ^ 2 - N₂ ^ 2) ^ 2) := by
  have hsum : Odd ((n₁ : ℤ) + n₂ + m₁ + m₂) := by
    obtain ⟨r, hr⟩ := hodd
    exact ⟨r, by omega⟩
  have hmod : ((n₁ : ℤ) + n₂ + m₁ + m₂) % 2 = 1 := Int.odd_iff.mp hsum
  have f1 : ((n₁ : ℝ) + m₁ + n₂ + m₂) ≠ 0 := by
    exact_mod_cast odd_int_cast_ne_zero
      (show Odd ((n₁ : ℤ) + m₁ + n₂ + m₂) by rw [Int.odd_iff]; omega)
  have f2 : ((n₁ : ℝ) + m₁ - n₂ - m₂) ≠ 0 := by
    exact_mod_cast odd_int_cast_ne_zero
      (show Odd ((n₁ : ℤ) + m₁ - n₂ - m₂) by rw [Int.odd_iff]; omega)
  have f3 : ((n₁ : ℝ) - m₁ + n₂ - m₂) ≠ 0 := by
    exact_mod_cast odd_int_cast_ne_zero
      (show Odd ((n₁ : ℤ) - m₁ + n₂ - m₂) by rw [Int.odd_iff]; omega)
  have f4 : ((n₁ : ℝ) - m₁ - n₂ + m₂) ≠ 0 := by
    exact_mod_cast odd_int_cast_ne_zero
      (show Odd ((n₁ : ℤ) - m₁ - n₂ + m₂) by rw [Int.odd_iff]; omega)
  have f5 : ((n₁ : ℝ) + m₁ + n₂ - m₂) ≠ 0 := by
    exact_mod_cast odd_int_cast_ne_zero
      (show Odd ((n₁ : ℤ) + m₁ + n₂ - m₂) by rw [Int.odd_iff]; omega)
  have f6 : ((n₁ : ℝ) + m₁ - n₂ + m₂) ≠ 0 := by
    exact_mod_cast odd_int_cast_ne_zero
      (show Odd ((n₁ : ℤ) + m₁ - n₂ + m₂) by rw [Int.odd_iff]; omega)
  have f7 : ((n₁ : ℝ) - m₁ + n₂ + m₂) ≠ 0 := by
    exact_mod_cast odd_int_cast_ne_zero
      (show Odd ((n₁ : ℤ) - m₁ + n₂ + m₂) by rw [Int.odd_iff]; omega)
  have f8 : (-(n₁ : ℝ) + m₁ + n₂ + m₂) ≠ 0 := by
    exact_mod_cast odd_int_cast_ne_zero
      (show Odd (-(n₁ : ℤ) + m₁ + n₂ + m₂) by rw [Int.odd_iff]; omega)
  have hN_rew : (((n₁ : ℝ) + m₁) / 2) ^ 2 - (((n₂ : ℝ) + m₂) / 2) ^ 2 =
      ((n₁ : ℝ) + m₁ + n₂ + m₂) * ((n₁ : ℝ) + m₁ - n₂ - m₂) / 4 := by ring
  have hd1_rew : 4 * (((n₁ : ℝ) + m₁) / 2) ^ 2 - ((n₂ : ℝ) - m₂) ^ 2 =
      ((n₁ : ℝ) + m₁ + n₂ - m₂) * ((n₁ : ℝ) + m₁ - n₂ + m₂) := by ring
  have hd2_rew : 4 * (((n₂ : ℝ) + m₂) / 2) ^ 2 - ((n₁ : ℝ) - m₁) ^ 2 =
      ((n₁ : ℝ) - m₁ + n₂ + m₂) * (-(n₁ : ℝ) + m₁ + n₂ + m₂) := by ring
  have hdd_rew : ((n₁ : ℝ) - m₁) ^ 2 - ((n₂ : ℝ) - m₂) ^ 2 =
      ((n₁ : ℝ) - m₁ + n₂ - m₂) * ((n₁ : ℝ) - m₁ - n₂ + m₂) := by ring
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [exactMatrixElementFormula_odd hodd, semiclassicalMatrixApprox_def]
  dsimp only
  rw [hd1_rew, hd2_rew, hdd_rew, hN_rew]
  field_simp
  ring

private lemma odd_diff_sq_abs_ge_one {n₁ n₂ m₁ m₂ : ℕ}
    (hodd : Odd (n₁ + n₂ + m₁ + m₂)) :
    (1 : ℝ) ≤ |((n₁ : ℝ) - m₁) ^ 2 - ((n₂ : ℝ) - m₂) ^ 2| := by
  have hsum : Odd ((n₁ : ℤ) + n₂ + m₁ + m₂) := by
    obtain ⟨r, hr⟩ := hodd
    exact ⟨r, by omega⟩
  have hmod : ((n₁ : ℤ) + n₂ + m₁ + m₂) % 2 = 1 := Int.odd_iff.mp hsum
  have h1 : ((n₁ : ℤ) - m₁ + n₂ - m₂) ≠ 0 := by
    intro h
    have : ((n₁ : ℤ) - m₁ + n₂ - m₂) % 2 = 1 := by omega
    omega
  have h2 : ((n₁ : ℤ) - m₁ - n₂ + m₂) ≠ 0 := by
    intro h
    have : ((n₁ : ℤ) - m₁ - n₂ + m₂) % 2 = 1 := by omega
    omega
  have hne : ((n₁ : ℤ) - m₁) ^ 2 - ((n₂ : ℤ) - m₂) ^ 2 ≠ 0 := by
    rw [show ((n₁ : ℤ) - m₁) ^ 2 - ((n₂ : ℤ) - m₂) ^ 2 =
      ((n₁ : ℤ) - m₁ + n₂ - m₂) * ((n₁ : ℤ) - m₁ - n₂ + m₂) by ring]
    exact mul_ne_zero h1 h2
  have hge : (1 : ℤ) ≤ |((n₁ : ℤ) - m₁) ^ 2 - ((n₂ : ℤ) - m₂) ^ 2| :=
    Int.one_le_abs hne
  have hge_r : (1 : ℝ) ≤ (|((n₁ : ℤ) - m₁) ^ 2 - ((n₂ : ℤ) - m₂) ^ 2| : ℝ) := by
    exact_mod_cast hge
  simpa only [Int.cast_abs, Int.cast_sub, Int.cast_pow, Int.cast_natCast] using hge_r

/-- Semiclassical asymptotic theorem: along any sequence of
quantum states $(n_1(K), n_2(K))$ and $(m_1(K), m_2(K))$ with $n_1(K)/K \to \alpha$,
$n_2(K)/K \to \beta$ ($0 < \alpha < \beta$), $(n_i(K) - m_i(K))/K \to 0$, and eventually odd
parity $n_1 + n_2 + m_1 + m_2$, both the ratio
$v_{(n_1,n_2),(m_1,m_2)} / v^{\mathrm{app}}_{(n_1,n_2),(m_1,m_2)} \to 1$ and the $K^2$-normalized
error $(v - v^{\mathrm{app}})/K^2 \to 0$ hold. -/
theorem semiclassicalMatrixApprox_asymptotic (sys : TwoParticleSystem)
    {n₁ n₂ m₁ m₂ : ℕ → ℕ} {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hn₁ : Tendsto (fun K ↦ (n₁ K : ℝ) / K) atTop (nhds α))
    (hn₂ : Tendsto (fun K ↦ (n₂ K : ℝ) / K) atTop (nhds β))
    (hd₁ : Tendsto (fun K ↦ ((n₁ K : ℝ) - m₁ K) / K) atTop (nhds 0))
    (hd₂ : Tendsto (fun K ↦ ((n₂ K : ℝ) - m₂ K) / K) atTop (nhds 0))
    (hodd : ∀ᶠ K in atTop, Odd (n₁ K + n₂ K + m₁ K + m₂ K)) :
    Tendsto
      (fun K ↦ sys.energyScaledMatrixElement (n₁ K) (n₂ K) (m₁ K) (m₂ K) /
        semiclassicalMatrixApprox (n₁ K) (n₂ K) (m₁ K) (m₂ K))
      atTop (nhds 1) ∧
    Tendsto
      (fun K ↦ (sys.energyScaledMatrixElement (n₁ K) (n₂ K) (m₁ K) (m₂ K) -
        semiclassicalMatrixApprox (n₁ K) (n₂ K) (m₁ K) (m₂ K)) / (K : ℝ) ^ 2)
      atTop (nhds 0) := by
  let x₁ : ℕ → ℝ := fun K ↦ (n₁ K : ℝ) / K
  let x₂ : ℕ → ℝ := fun K ↦ (n₂ K : ℝ) / K
  let y₁ : ℕ → ℝ := fun K ↦ (m₁ K : ℝ) / K
  let y₂ : ℕ → ℝ := fun K ↦ (m₂ K : ℝ) / K
  let r₁ : ℕ → ℝ := fun K ↦ (x₁ K + y₁ K) / 2
  let r₂ : ℕ → ℝ := fun K ↦ (x₂ K + y₂ K) / 2
  let δ₁ : ℕ → ℝ := fun K ↦ ((n₁ K : ℝ) - m₁ K) / K
  let δ₂ : ℕ → ℝ := fun K ↦ ((n₂ K : ℝ) - m₂ K) / K
  have hm₁ : Tendsto y₁ atTop (nhds α) := by
    have hrew : y₁ = fun K ↦ x₁ K - δ₁ K := by ext K; simp only [x₁, y₁, δ₁]; ring
    rw [hrew]
    simpa using hn₁.sub hd₁
  have hm₂ : Tendsto y₂ atTop (nhds β) := by
    have hrew : y₂ = fun K ↦ x₂ K - δ₂ K := by ext K; simp only [x₂, y₂, δ₂]; ring
    rw [hrew]
    simpa using hn₂.sub hd₂
  have hr₁ : Tendsto r₁ atTop (nhds α) := by
    simpa using (hn₁.add hm₁).div_const 2
  have hr₂ : Tendsto r₂ atTop (nhds β) := by
    simpa using (hn₂.add hm₂).div_const 2
  have hβ : 0 < β := hα.trans hαβ
  have hαβ_sq : α ^ 2 - β ^ 2 ≠ 0 := by nlinarith
  have h4α : 4 * α ^ 2 ≠ 0 := by positivity
  have h4β : 4 * β ^ 2 ≠ 0 := by positivity
  have hratio_lim : Tendsto (fun K ↦
      ((4 * r₁ K ^ 2 - δ₁ K ^ 2) * (4 * r₂ K ^ 2 - δ₂ K ^ 2) /
        ((4 * r₁ K ^ 2 - δ₂ K ^ 2) * (4 * r₂ K ^ 2 - δ₁ K ^ 2))) *
      ((x₁ K ^ 2 - x₂ K ^ 2) * (y₁ K ^ 2 - y₂ K ^ 2) /
        (r₁ K ^ 2 - r₂ K ^ 2) ^ 2)) atTop (nhds 1) := by
    have t1 : Tendsto (fun K ↦ 4 * r₁ K ^ 2 - δ₁ K ^ 2) atTop (nhds (4 * α ^ 2)) := by
      simpa using ((hr₁.pow 2).const_mul 4).sub (hd₁.pow 2)
    have t2 : Tendsto (fun K ↦ 4 * r₂ K ^ 2 - δ₂ K ^ 2) atTop (nhds (4 * β ^ 2)) := by
      simpa using ((hr₂.pow 2).const_mul 4).sub (hd₂.pow 2)
    have t3 : Tendsto (fun K ↦ 4 * r₁ K ^ 2 - δ₂ K ^ 2) atTop (nhds (4 * α ^ 2)) := by
      simpa using ((hr₁.pow 2).const_mul 4).sub (hd₂.pow 2)
    have t4 : Tendsto (fun K ↦ 4 * r₂ K ^ 2 - δ₁ K ^ 2) atTop (nhds (4 * β ^ 2)) := by
      simpa using ((hr₂.pow 2).const_mul 4).sub (hd₁.pow 2)
    have t5 : Tendsto (fun K ↦ x₁ K ^ 2 - x₂ K ^ 2) atTop (nhds (α ^ 2 - β ^ 2)) :=
      (hn₁.pow 2).sub (hn₂.pow 2)
    have t6 : Tendsto (fun K ↦ y₁ K ^ 2 - y₂ K ^ 2) atTop (nhds (α ^ 2 - β ^ 2)) :=
      (hm₁.pow 2).sub (hm₂.pow 2)
    have t7 : Tendsto (fun K ↦ (r₁ K ^ 2 - r₂ K ^ 2) ^ 2) atTop
        (nhds ((α ^ 2 - β ^ 2) ^ 2)) :=
      ((hr₁.pow 2).sub (hr₂.pow 2)).pow 2
    have hnum1 := (t1.mul t2).div (t3.mul t4) (mul_ne_zero h4α h4β)
    have hnum2 := (t5.mul t6).div t7 (pow_ne_zero 2 hαβ_sq)
    have hprod := hnum1.mul hnum2
    have hval : ((4 * α ^ 2 * (4 * β ^ 2)) / (4 * α ^ 2 * (4 * β ^ 2))) *
        ((α ^ 2 - β ^ 2) * (α ^ 2 - β ^ 2) / (α ^ 2 - β ^ 2) ^ 2) = 1 := by
      field_simp
    rwa [hval] at hprod
  have hK_pos : ∀ᶠ K : ℕ in atTop, (0 : ℝ) < K :=
    (Filter.eventually_ge_atTop 1).mono fun K hK ↦ Nat.cast_pos.mpr hK
  have hN_ne : ∀ᶠ K in atTop, r₁ K ^ 2 - r₂ K ^ 2 < 0 :=
    ((hr₁.pow 2).sub (hr₂.pow 2)).eventually (gt_mem_nhds (by nlinarith))
  have h_eq :
      (fun K ↦
        ((4 * r₁ K ^ 2 - δ₁ K ^ 2) * (4 * r₂ K ^ 2 - δ₂ K ^ 2) /
          ((4 * r₁ K ^ 2 - δ₂ K ^ 2) * (4 * r₂ K ^ 2 - δ₁ K ^ 2))) *
        ((x₁ K ^ 2 - x₂ K ^ 2) * (y₁ K ^ 2 - y₂ K ^ 2) /
          (r₁ K ^ 2 - r₂ K ^ 2) ^ 2)) =ᶠ[atTop]
      (fun K ↦ sys.energyScaledMatrixElement (n₁ K) (n₂ K) (m₁ K) (m₂ K) /
        semiclassicalMatrixApprox (n₁ K) (n₂ K) (m₁ K) (m₂ K)) := by
    filter_upwards [hodd, hK_pos] with K hKo hKp
    have hK_ne : (K : ℝ) ≠ 0 := hKp.ne'
    rw [sys.energyScaledMatrixElement_eq_formula,
      exactMatrixElementFormula_div_semiclassical hKo]
    have e_r1 : ((n₁ K : ℝ) + m₁ K) / 2 = K * r₁ K := by
      simp only [r₁, x₁, y₁]; field_simp
    have e_r2 : ((n₂ K : ℝ) + m₂ K) / 2 = K * r₂ K := by
      simp only [r₂, x₂, y₂]; field_simp
    have e_d1 : (n₁ K : ℝ) - m₁ K = K * δ₁ K := by
      simp only [δ₁]; field_simp
    have e_d2 : (n₂ K : ℝ) - m₂ K = K * δ₂ K := by
      simp only [δ₂]; field_simp
    have e_n1 : (n₁ K : ℝ) = K * x₁ K := by
      simp only [x₁]; field_simp
    have e_n2 : (n₂ K : ℝ) = K * x₂ K := by
      simp only [x₂]; field_simp
    have e_m1 : (m₁ K : ℝ) = K * y₁ K := by
      simp only [y₁]; field_simp
    have e_m2 : (m₂ K : ℝ) = K * y₂ K := by
      simp only [y₂]; field_simp
    rw [e_r1, e_r2, e_d1, e_d2, e_n1, e_n2, e_m1, e_m2]
    have hdn : (4 * r₁ K ^ 2 - δ₂ K ^ 2) * (4 * r₂ K ^ 2 - δ₁ K ^ 2) ≠ 0 →
        (4 * (K * r₁ K) ^ 2 - (K * δ₂ K) ^ 2) * (4 * (K * r₂ K) ^ 2 - (K * δ₁ K) ^ 2) ≠ 0 := by
      intro hne
      have hfac : (4 * (K * r₁ K) ^ 2 - (K * δ₂ K) ^ 2) *
          (4 * (K * r₂ K) ^ 2 - (K * δ₁ K) ^ 2) =
          (K : ℝ) ^ 4 * ((4 * r₁ K ^ 2 - δ₂ K ^ 2) * (4 * r₂ K ^ 2 - δ₁ K ^ 2)) := by ring
      rw [hfac]
      exact mul_ne_zero (pow_ne_zero 4 hK_ne) hne
    by_cases hden : (4 * r₁ K ^ 2 - δ₂ K ^ 2) * (4 * r₂ K ^ 2 - δ₁ K ^ 2) = 0
    · have hden' : (4 * (K * r₁ K) ^ 2 - (K * δ₂ K) ^ 2) *
          (4 * (K * r₂ K) ^ 2 - (K * δ₁ K) ^ 2) = 0 := by
        have hfac : (4 * (K * r₁ K) ^ 2 - (K * δ₂ K) ^ 2) *
            (4 * (K * r₂ K) ^ 2 - (K * δ₁ K) ^ 2) =
            (K : ℝ) ^ 4 * ((4 * r₁ K ^ 2 - δ₂ K ^ 2) * (4 * r₂ K ^ 2 - δ₁ K ^ 2)) := by ring
        rw [hfac, hden, mul_zero]
      simp [hden, hden']
    · have hden' := hdn hden
      field_simp
  have hratio : Tendsto
      (fun K ↦ sys.energyScaledMatrixElement (n₁ K) (n₂ K) (m₁ K) (m₂ K) /
        semiclassicalMatrixApprox (n₁ K) (n₂ K) (m₁ K) (m₂ K))
      atTop (nhds 1) := hratio_lim.congr' h_eq
  refine ⟨hratio, ?_⟩
  have happ_bd : ∀ᶠ K in atTop,
      ‖semiclassicalMatrixApprox (n₁ K) (n₂ K) (m₁ K) (m₂ K) / (K : ℝ) ^ 2‖ ≤
        (4 / π ^ 2) * (|α ^ 2 - β ^ 2| + 1) := by
    have hdiff_lim : Tendsto (fun K ↦ |r₁ K ^ 2 - r₂ K ^ 2|) atTop (nhds |α ^ 2 - β ^ 2|) :=
      ((hr₁.pow 2).sub (hr₂.pow 2)).abs
    have hdiff_bd : ∀ᶠ K in atTop, |r₁ K ^ 2 - r₂ K ^ 2| < |α ^ 2 - β ^ 2| + 1 :=
      hdiff_lim.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [hodd, hK_pos, hdiff_bd] with K hKo hKp hbd
    have hK_ne : (K : ℝ) ≠ 0 := hKp.ne'
    have hge1 : (1 : ℝ) ≤ |((n₁ K : ℝ) - m₁ K) ^ 2 - ((n₂ K : ℝ) - m₂ K) ^ 2| :=
      odd_diff_sq_abs_ge_one hKo
    have hrew : semiclassicalMatrixApprox (n₁ K) (n₂ K) (m₁ K) (m₂ K) / (K : ℝ) ^ 2 =
        (4 / π ^ 2) * (r₁ K ^ 2 - r₂ K ^ 2) /
          (((n₁ K : ℝ) - m₁ K) ^ 2 - ((n₂ K : ℝ) - m₂ K) ^ 2) := by
      rw [semiclassicalMatrixApprox_def]
      simp only [r₁, x₁, y₁, r₂, x₂, y₂]
      field_simp
    rw [hrew, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 4 / π ^ 2)]
    calc (4 / π ^ 2) * |r₁ K ^ 2 - r₂ K ^ 2| /
          |((n₁ K : ℝ) - m₁ K) ^ 2 - ((n₂ K : ℝ) - m₂ K) ^ 2|
        ≤ (4 / π ^ 2) * |r₁ K ^ 2 - r₂ K ^ 2| / 1 := by
          gcongr
      _ = (4 / π ^ 2) * |r₁ K ^ 2 - r₂ K ^ 2| := div_one _
      _ ≤ (4 / π ^ 2) * (|α ^ 2 - β ^ 2| + 1) := by
          gcongr
  have hzero_ratio : Tendsto
      (fun K ↦ sys.energyScaledMatrixElement (n₁ K) (n₂ K) (m₁ K) (m₂ K) /
        semiclassicalMatrixApprox (n₁ K) (n₂ K) (m₁ K) (m₂ K) - 1) atTop (nhds 0) := by
    simpa using hratio.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have happrox_ne : ∀ᶠ K in atTop,
      semiclassicalMatrixApprox (n₁ K) (n₂ K) (m₁ K) (m₂ K) ≠ 0 := by
    filter_upwards [hodd, hK_pos, hN_ne] with K hKo hKp hNr
    have hK_ne : (K : ℝ) ≠ 0 := hKp.ne'
    have hN_orig : (((n₁ K : ℝ) + m₁ K) / 2) ^ 2 - (((n₂ K : ℝ) + m₂ K) / 2) ^ 2 ≠ 0 := by
      have heq : (((n₁ K : ℝ) + m₁ K) / 2) ^ 2 - (((n₂ K : ℝ) + m₂ K) / 2) ^ 2 =
          (K : ℝ) ^ 2 * (r₁ K ^ 2 - r₂ K ^ 2) := by
        simp only [r₁, x₁, y₁, r₂, x₂, y₂]; field_simp
      rw [heq]
      exact mul_ne_zero (pow_ne_zero 2 hK_ne) hNr.ne
    have hdd : ((n₁ K : ℝ) - m₁ K) ^ 2 - ((n₂ K : ℝ) - m₂ K) ^ 2 ≠ 0 := by
      have hge1 := odd_diff_sq_abs_ge_one hKo
      intro h0
      rw [h0, abs_zero] at hge1
      linarith
    rw [semiclassicalMatrixApprox_def]
    exact mul_ne_zero (by positivity) (div_ne_zero hN_orig hdd)
  have hbound_lim : Tendsto
      (fun K ↦ (4 / π ^ 2) * (|α ^ 2 - β ^ 2| + 1) *
        ‖sys.energyScaledMatrixElement (n₁ K) (n₂ K) (m₁ K) (m₂ K) /
          semiclassicalMatrixApprox (n₁ K) (n₂ K) (m₁ K) (m₂ K) - 1‖)
      atTop (nhds 0) := by
    simpa using hzero_ratio.norm.const_mul ((4 / π ^ 2) * (|α ^ 2 - β ^ 2| + 1))
  have hprod_zero : Tendsto
      (fun K ↦ (semiclassicalMatrixApprox (n₁ K) (n₂ K) (m₁ K) (m₂ K) / (K : ℝ) ^ 2) *
        (sys.energyScaledMatrixElement (n₁ K) (n₂ K) (m₁ K) (m₂ K) /
          semiclassicalMatrixApprox (n₁ K) (n₂ K) (m₁ K) (m₂ K) - 1))
      atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hbound_lim
    filter_upwards [happ_bd] with K hbd
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  refine hprod_zero.congr' ?_
  filter_upwards [happrox_ne] with K happ
  field_simp

/-- Semiclassical ray asymptotic specialization along a fixed rational direction
$(q K + d_1, p K + d_2)$ and $(q K + d_1', p K + d_2')$ with $0 < q < p$ and odd shift sum
$d_1 + d_2 + d_1' + d_2'$. -/
theorem semiclassicalMatrixApprox_ray_asymptotic (sys : TwoParticleSystem)
    {q p d₁ d₂ d₁' d₂' : ℕ} (hq : 0 < q) (hqp : q < p)
    (hodd : Odd (d₁ + d₂ + d₁' + d₂')) :
    let n₁ : ℕ → ℕ := fun K ↦ q * K + d₁
    let n₂ : ℕ → ℕ := fun K ↦ p * K + d₂
    let m₁ : ℕ → ℕ := fun K ↦ q * K + d₁'
    let m₂ : ℕ → ℕ := fun K ↦ p * K + d₂'
    Tendsto
      (fun K ↦ sys.energyScaledMatrixElement (n₁ K) (n₂ K) (m₁ K) (m₂ K) /
        semiclassicalMatrixApprox (n₁ K) (n₂ K) (m₁ K) (m₂ K))
      atTop (nhds 1) ∧
    Tendsto
      (fun K ↦ (sys.energyScaledMatrixElement (n₁ K) (n₂ K) (m₁ K) (m₂ K) -
        semiclassicalMatrixApprox (n₁ K) (n₂ K) (m₁ K) (m₂ K)) / (K : ℝ) ^ 2)
      atTop (nhds 0) := by
  have hinv : Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hray : ∀ c d : ℕ, Tendsto (fun K : ℕ ↦ ((c * K + d : ℕ) : ℝ) / K) atTop (nhds (c : ℝ)) :=
    fun c d ↦ by
      have h1 : Tendsto (fun K : ℕ ↦ (c : ℝ) + (d : ℝ) * (K : ℝ)⁻¹) atTop
          (nhds ((c : ℝ) + (d : ℝ) * 0)) :=
        tendsto_const_nhds.add (hinv.const_mul (d : ℝ))
      simp only [mul_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with K hK
      have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
      push_cast
      field_simp
  have hdiff : ∀ c e₁ e₂ : ℕ,
      Tendsto (fun K : ℕ ↦ (((c * K + e₁ : ℕ) : ℝ) - ((c * K + e₂ : ℕ) : ℝ)) / K)
        atTop (nhds 0) := fun c e₁ e₂ ↦ by
    have h1 : Tendsto (fun K : ℕ ↦ ((e₁ : ℝ) - e₂) * (K : ℝ)⁻¹) atTop
        (nhds (((e₁ : ℝ) - e₂) * 0)) := hinv.const_mul ((e₁ : ℝ) - e₂)
    simp only [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
    push_cast
    field_simp
    ring
  have hodd_all : ∀ᶠ K : ℕ in atTop,
      Odd ((q * K + d₁) + (p * K + d₂) + (q * K + d₁') + (p * K + d₂')) :=
    Filter.Eventually.of_forall fun K ↦ by
      obtain ⟨r, hr⟩ := hodd
      refine ⟨(q + p) * K + r, ?_⟩
      calc (q * K + d₁) + (p * K + d₂) + (q * K + d₁') + (p * K + d₂')
          = 2 * ((q + p) * K) + (d₁ + d₂ + d₁' + d₂') := by ring
        _ = 2 * ((q + p) * K + r) + 1 := by rw [hr]; ring
  exact semiclassicalMatrixApprox_asymptotic sys
    (Nat.cast_pos.mpr hq) (Nat.cast_lt.mpr hqp)
    (hray q d₁) (hray p d₂) (hdiff q d₁ d₁') (hdiff p d₂ d₂') hodd_all

namespace TwoParticleSystem

variable (sys : TwoParticleSystem)

/-- Even-parity vanishing in the $1\!:\!0$ resonance regime:
$v_{(m,\bar{n}),(m',\bar{n})} = 0$ whenever $m + m'$ is even. -/
theorem energyScaledMatrixElement_one_zero_even {m m' : ℕ}
    (heven : Even (m + m')) (Nbar : ℕ) :
    sys.energyScaledMatrixElement m Nbar m' Nbar = 0 := by
  apply sys.energyScaledMatrixElement_eq_zero_of_even
  obtain ⟨r, hr⟩ := heven
  exact ⟨r + Nbar, by omega⟩

/-- $1\!:\!0$ resonance asymptotic: for fixed positive
$m, m' \ge 1$ with $m + m'$ odd, as $\bar{n} \to \infty$,
$v_{(m,\bar{n}),(m',\bar{n})} /
\left(-\frac{4}{\pi^2}\bar{n}^2\left(\frac{1}{(m-m')^2} - \frac{1}{(m+m')^2}\right)\right)
\to 1$. -/
theorem energyScaledMatrixElement_one_zero_asymptotic {m m' : ℕ}
    (hm : 0 < m) (hm' : 0 < m') (hodd : Odd (m + m')) :
    Tendsto
      (fun Nbar : ℕ ↦
        sys.energyScaledMatrixElement m Nbar m' Nbar /
          (-(4 / π ^ 2) * (Nbar : ℝ) ^ 2 *
            (1 / ((m : ℝ) - m') ^ 2 - 1 / ((m : ℝ) + m') ^ 2)))
      atTop (nhds 1) := by
  have hm_ne : m ≠ m' := by
    intro h
    subst h
    obtain ⟨r, hr⟩ := hodd
    omega
  have hdiff_ne : (m : ℝ) - m' ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hm_ne)
  have hsum_ne : (m : ℝ) + m' ≠ 0 := by positivity
  have hm_r : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hm'_r : (m' : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm').ne'
  have hinv : Tendsto (fun Nbar : ℕ ↦ (Nbar : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun Nbar : ℕ ↦ 1 - ((m : ℝ) * (Nbar : ℝ)⁻¹) ^ 2) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub ((hinv.const_mul (m : ℝ)).pow 2)
  have h2 : Tendsto (fun Nbar : ℕ ↦ 1 - ((m' : ℝ) * (Nbar : ℝ)⁻¹) ^ 2) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub ((hinv.const_mul (m' : ℝ)).pow 2)
  have h3 : Tendsto (fun Nbar : ℕ ↦ 1 - (((m : ℝ) + m') / 2 * (Nbar : ℝ)⁻¹) ^ 2)
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub ((hinv.const_mul (((m : ℝ) + m') / 2)).pow 2)
  have h4 : Tendsto (fun Nbar : ℕ ↦ 1 - (((m : ℝ) - m') / 2 * (Nbar : ℝ)⁻¹) ^ 2)
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub ((hinv.const_mul (((m : ℝ) - m') / 2)).pow 2)
  have hlim : Tendsto (fun Nbar : ℕ ↦
      (1 - ((m : ℝ) * (Nbar : ℝ)⁻¹) ^ 2) * (1 - ((m' : ℝ) * (Nbar : ℝ)⁻¹) ^ 2) /
        ((1 - (((m : ℝ) + m') / 2 * (Nbar : ℝ)⁻¹) ^ 2) *
          (1 - (((m : ℝ) - m') / 2 * (Nbar : ℝ)⁻¹) ^ 2))) atTop (nhds 1) := by
    have hlim' := (h1.mul h2).div (h3.mul h4) (mul_ne_zero one_ne_zero one_ne_zero)
    rw [mul_one, div_one] at hlim'
    exact hlim'
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (m + m' + 1)] with Nbar hNbar
  have hN_pos : (0 : ℝ) < Nbar := Nat.cast_pos.mpr (by omega)
  have hN_ne : (Nbar : ℝ) ≠ 0 := hN_pos.ne'
  have hodd_N : Odd (m + Nbar + m' + Nbar) := by
    obtain ⟨r, hr⟩ := hodd
    exact ⟨r + Nbar, by omega⟩
  rw [sys.energyScaledMatrixElement_eq_exact hodd_N]
  have f1 : (m : ℝ) + m' + Nbar + Nbar ≠ 0 := by positivity
  have f2 : (m : ℝ) + m' - Nbar - Nbar ≠ 0 := by
    have : (m + m' : ℝ) < 2 * Nbar := by
      have : m + m' < 2 * Nbar := by omega
      exact_mod_cast this
    linarith
  have f3 : (m : ℝ) - m' + Nbar - Nbar ≠ 0 := by simpa using hdiff_ne
  have f4 : (m : ℝ) - m' - Nbar + Nbar ≠ 0 := by simpa using hdiff_ne
  have f5 : (m : ℝ) + m' + Nbar - Nbar ≠ 0 := by simpa using hsum_ne
  have f6 : (m : ℝ) + m' - Nbar + Nbar ≠ 0 := by simpa using hsum_ne
  have f7 : (m : ℝ) - m' + Nbar + Nbar ≠ 0 := by
    have : (m' : ℝ) < (m : ℝ) + 2 * Nbar := by
      have : m' < m + 2 * Nbar := by omega
      exact_mod_cast this
    linarith
  have f8 : -(m : ℝ) + m' + Nbar + Nbar ≠ 0 := by
    have : (m : ℝ) < (m' : ℝ) + 2 * Nbar := by
      have : m < m' + 2 * Nbar := by omega
      exact_mod_cast this
    linarith
  have h3_eq : 1 - (((m : ℝ) + m') / 2 * (Nbar : ℝ)⁻¹) ^ 2 =
      -(((m : ℝ) + m' + Nbar + Nbar) * ((m : ℝ) + m' - Nbar - Nbar)) /
        (4 * (Nbar : ℝ) ^ 2) := by
    field_simp
    ring
  have h4_eq : 1 - (((m : ℝ) - m') / 2 * (Nbar : ℝ)⁻¹) ^ 2 =
      (((m : ℝ) - m' + Nbar + Nbar) * (-(m : ℝ) + m' + Nbar + Nbar)) /
        (4 * (Nbar : ℝ) ^ 2) := by
    field_simp
    ring
  have hd_eq : 1 / ((m : ℝ) - m') ^ 2 - 1 / ((m : ℝ) + m') ^ 2 =
      4 * m * m' / (((m : ℝ) - m') ^ 2 * ((m : ℝ) + m') ^ 2) := by
    field_simp
    ring
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [h3_eq, h4_eq, hd_eq]
  field_simp
  ring

/-- Unscaled $1\!:\!0$ resonance asymptotic: for fixed
positive $m, m' \ge 1$ with $m + m'$ odd, as $\bar{n} \to \infty$,
$\langle m,\bar{n} | \hat{V} | m',\bar{n} \rangle /
\left(-\frac{4}{\pi^2} T_0 \bar{n}^2\left(\frac{1}{(m-m')^2} - \frac{1}{(m+m')^2}\right)\right)
\to 1$. -/
theorem perturbationMatrixElement_one_zero_asymptotic {m m' : ℕ}
    (hm : 0 < m) (hm' : 0 < m') (hodd : Odd (m + m')) :
    Tendsto
      (fun Nbar : ℕ ↦
        sys.perturbationMatrixElement m Nbar m' Nbar /
          (-(4 / π ^ 2) * sys.energyScale * (Nbar : ℝ) ^ 2 *
            (1 / ((m : ℝ) - m') ^ 2 - 1 / ((m : ℝ) + m') ^ 2)))
      atTop (nhds 1) := by
  have hT0 : sys.energyScale ≠ 0 := sys.energyScale_pos.ne'
  refine (sys.energyScaledMatrixElement_one_zero_asymptotic hm hm' hodd).congr' ?_
  filter_upwards with Nbar
  rw [sys.energyScaledMatrixElement_def]
  field_simp

end TwoParticleSystem

end Papers.arxiv_2104_12193
