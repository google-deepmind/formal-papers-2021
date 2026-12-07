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

public import Papers.arxiv_2104_12193.MatrixElements
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# Quantum Nonlinear Resonances, Ring Representation, and Resonance Width

Formalization of Section 2 cyclic-angle conservation, Section 3 resonance-line decomposition and
quantum resonance widths, and Appendix B $1\!:\!0$ resonance analysis of Yampolsky, Harshman,
Dunjko, Hwang, and Olshanii (`arXiv:2104.12193v4`) under standard Lean axioms.

## Main declarations

- `quantumHamiltonian_iteratedDeriv_eq`, `resonantHamiltonian_cyclic_angle_indep`,
  `resonantLine_euclidean_dist`: exact `iteratedDeriv 2` Hamiltonian split, cyclic-angle
  independence, and tangential Euclidean distance scaling.
- `resonanceLineIndex`, `rayIntersection`, `rayRadius`, `rayEnergy`,
  `rayIntersection_frequency_resonance`: resonance line coordinates and classical frequency
  resonance condition.
- `closestResonancePoint`, `quantumOffset`, `abs_quantumOffset_lt_half_of_odd`,
  `resonanceLinePoint`, `resonanceLineEquiv`, `closestResonancePoint_unique_min`,
  `resonanceLinePoint_eq_ray`, `resonanceLinePoint_energy`, `resonanceLinePoint_box_admissible`,
  `one_zero_resonanceLine_eq`: Bézout lattice bijection, unique quantum offset, quadratic
  dispersion, and $1\!:\!0$ specialization.
- `TwoParticleSystem.energyScaledMatrixElement_sameParity_line_eq_zero`,
  `TwoParticleSystem.energyScaledMatrixElement_resonanceLine_even_step_eq_zero`,
  `TwoParticleSystem.perturbationMatrixElement_resonanceLine_asymptotic`: selection rules and
  resonance-line asymptotic.
- `ringMode`, `ringMode_orthonormal`, `ringMode_shiftedKinetic_eigen`, `sawPotential`,
  `ring_sawPotential_matrixElement`, `sawPotential_hasSum_cos`, `oddSineMode`,
  `oddSineMode_orthonormal`, `oddSineMode_eigen`, `oddSine_sawPotential_matrixElement`: ring and
  odd-sine Fourier bases and sawtooth matrix elements.
- `sawPotentialSpan`, `quantumResonanceWidth`, `quantumResonanceWidth_energy_balance`,
  `quantumResonanceWidth_validity_iff`, `quantumResonanceWidth_lt_of_two_le`,
  `quantumResonanceWidth_one_zero_lt_iff`: resonance half-width $m_{\max}$ and validity bounds.
- `one_zero_kinetic_discrepancy`: Appendix B kinetic factor-of-2 discrepancy.

## Source correspondence

- Section 2 (`\eqref{resonance}`, `\eqref{calH}`): `resonantHamiltonian_cyclic_angle_indep`,
  `resonantLine_euclidean_dist` (Fig. 1), `ringMode_shiftedKinetic_eigen`.
- Section 3 (`\eqref{H}`–`\eqref{V}`, `\eqref{resonance_line}`–`\eqref{m_max}`):
  `quantumHamiltonian_iteratedDeriv_eq`, `resonanceLineEquiv`, `resonanceLinePoint_eq_ray`,
  `resonanceLinePoint_energy`, `perturbationMatrixElement_resonanceLine_asymptotic`,
  `ring_sawPotential_matrixElement`, `sawPotential_hasSum_cos`, `quantumResonanceWidth`,
  `quantumResonanceWidth_energy_balance`, `quantumResonanceWidth_validity_iff`.
- Appendix B (`\eqref{calH_n1Eq0}`–`\eqref{VmmP_res1to0}`): `one_zero_resonanceLine_eq`,
  `oddSineMode_orthonormal`, `oddSineMode_eigen`, `oddSine_sawPotential_matrixElement`,
  `one_zero_kinetic_discrepancy`.

## Formalization Notes

- `qc_arXiv_v011.tex:1141` (`\eqref{calH_n1Eq0}`): $\hat{\mathcal{I}}^2/\mathcal{J}$ omits a
  factor of $2$ vs. $1/(2\mathcal{J}) = T_0(p^2+q^2)$ at line 1147, shifting the $1\!:\!0$
  width $\sqrt{2\epsilon}\bar{n}$ to $\sqrt{\epsilon}\bar{n}$ (`one_zero_kinetic_discrepancy`).
-/

public section

namespace Papers.arxiv_2104_12193

open Real MeasureTheory intervalIntegral Filter Topology

/-! ### 1. Quantum Hamiltonian Decomposition and Section 2 Symplectic Extras -/

/-- Exact `iteratedDeriv 2` decomposition of $\hat{H} = \hat{H}_0 + \epsilon \hat{V}$. -/
theorem quantumHamiltonian_iteratedDeriv_eq (sys : TwoParticleSystem)
    (ψ : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) :
    -(sys.hbar ^ 2 / (2 * sys.mass1)) * iteratedDeriv 2 (fun t ↦ ψ t x₂) x₁ -
        (sys.hbar ^ 2 / (2 * sys.mass2)) * iteratedDeriv 2 (fun t ↦ ψ x₁ t) x₂ =
      -(sys.hbar ^ 2 / (2 * sys.reducedMass)) *
          (iteratedDeriv 2 (fun t ↦ ψ t x₂) x₁ + iteratedDeriv 2 (fun t ↦ ψ x₁ t) x₂) +
        sys.massDefect * ((sys.hbar ^ 2 / (2 * sys.reducedMass)) *
          (iteratedDeriv 2 (fun t ↦ ψ x₁ t) x₂ - iteratedDeriv 2 (fun t ↦ ψ t x₂) x₁)) := by
  rw [sys.reducedMass_def, sys.massDefect_def]; field_simp
    [sys.mass1_pos.ne', sys.mass2_pos.ne', (add_pos sys.mass1_pos sys.mass2_pos).ne']; ring

/-- Exact $\tilde{\theta}$-independence of $H_{\mathrm{res}}$, conserving $\tilde{I}$. -/
theorem resonantHamiltonian_cyclic_angle_indep
    {H_res : ℝ → ℝ → ℝ → ℝ → ℝ} {H₀ : ℝ → ℝ → ℝ} {Vpq : ℝ → ℝ → ℝ → ℝ}
    {ε Ibar₁ Ibar₂ : ℝ} {p q : ℤ} (hpq : p ^ 2 + q ^ 2 ≠ 0)
    (hform : ∀ θ θtilde calI Itilde, H_res θ θtilde calI Itilde =
      H₀ (Ibar₁ + (p : ℝ) * calI + (q : ℝ) * Itilde) (Ibar₂ - (q : ℝ) * calI + (p : ℝ) * Itilde) +
        ε * Vpq (resonantAngle p q
          (((p : ℝ) * θ + (q : ℝ) * θtilde) / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
          ((-(q : ℝ) * θ + (p : ℝ) * θtilde) / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)))
          (Ibar₁ + (p : ℝ) * calI + (q : ℝ) * Itilde)
          (Ibar₂ - (q : ℝ) * calI + (p : ℝ) * Itilde))
    (θ θtilde calI Itilde : ℝ) : HasDerivAt (fun t ↦ H_res θ t calI Itilde) 0 θtilde := by
  have hden : (p : ℝ) ^ 2 + q ^ 2 ≠ 0 := by exact_mod_cast hpq
  simpa only [funext fun t ↦ show H_res θ t calI Itilde = H_res θ 0 calI Itilde by
    simp only [hform, resonantAngle_def]; congr 3; field_simp; ring] using
    hasDerivAt_const θtilde (H_res θ 0 calI Itilde)

/-- Tangential Euclidean distance scaling along the $p\!:\!q$ resonance line. -/
theorem resonantLine_euclidean_dist (p q : ℤ) (calI : ℝ) :
    ((p : ℝ) * calI) ^ 2 + (-(q : ℝ) * calI) ^ 2 = ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * calI ^ 2 ∧
      Real.sqrt (((p : ℝ) * calI) ^ 2 + (-(q : ℝ) * calI) ^ 2) =
        |calI| * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
  have hsq : ((p : ℝ) * calI) ^ 2 + (-(q : ℝ) * calI) ^ 2 = ((p : ℝ) ^ 2 + q ^ 2) * calI ^ 2 :=
    by ring
  exact ⟨hsq, by rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, mul_comm]⟩

/-! ### 2. Resonance Line Decomposition, Bézout Lattice, and Quantum Offset -/

private lemma gcd_bezout {p q : ℤ} (hcop : Int.gcd p q = 1) :
    q * Int.gcdA q p + p * Int.gcdB q p = 1 := by
  have h := Int.gcd_eq_gcd_ab q p; rw [Int.gcd_comm, hcop] at h; exact_mod_cast h.symm

private lemma sq_add_sq_ne_zero_of_gcd {p q : ℤ} (hcop : Int.gcd p q = 1) : p ^ 2 + q ^ 2 ≠ 0 :=
  fun _ ↦ by simp [show p = 0 by nlinarith, show q = 0 by nlinarith] at hcop

/-- Resonance line index $k = q n_1 + p n_2$. -/
def resonanceLineIndex (p q n₁ n₂ : ℤ) : ℤ := q * n₁ + p * n₂

/-- Definitional formula for `resonanceLineIndex`. -/
lemma resonanceLineIndex_def (p q n₁ n₂ : ℤ) :
    resonanceLineIndex p q n₁ n₂ = q * n₁ + p * n₂ := by rfl

/-- Intersection $(\bar{n}_1, \bar{n}_2)$ of resonance line $k$ with the $p\!:\!q$ ray. -/
noncomputable def rayIntersection (p q k : ℤ) : ℝ × ℝ :=
  ((q : ℝ) * k / ((p : ℝ) ^ 2 + q ^ 2), (p : ℝ) * k / ((p : ℝ) ^ 2 + q ^ 2))

/-- Definitional formula for `rayIntersection`. -/
lemma rayIntersection_def (p q k : ℤ) : rayIntersection p q k =
    ((q : ℝ) * k / ((p : ℝ) ^ 2 + q ^ 2), (p : ℝ) * k / ((p : ℝ) ^ 2 + q ^ 2)) := by rfl

/-- Euclidean ray radius $\bar{n} = \sqrt{\bar{n}_1^2 + \bar{n}_2^2}$. -/
noncomputable def rayRadius (p q k : ℤ) : ℝ :=
  Real.sqrt ((rayIntersection p q k).1 ^ 2 + (rayIntersection p q k).2 ^ 2)

/-- Definitional formula for `rayRadius`. -/
lemma rayRadius_def (p q k : ℤ) : rayRadius p q k =
    Real.sqrt ((rayIntersection p q k).1 ^ 2 + (rayIntersection p q k).2 ^ 2) := by rfl

/-- Squared ray radius $\bar{n}^2 = k^2 / (p^2 + q^2)$. -/
lemma rayRadius_sq_eq (p q k : ℤ) :
    rayRadius p q k ^ 2 = (k : ℝ) ^ 2 / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
  rw [rayRadius_def, rayIntersection_def, Real.sq_sqrt (by positivity)]
  by_cases hpq : (p : ℝ) ^ 2 + q ^ 2 = 0 <;> [simp [hpq]; (field_simp; ring)]

/-- Validity bound identity: $\bar{n} / \sqrt{p^2 + q^2} = |k| / (p^2 + q^2)$. -/
theorem rayRadius_div_sqrt_eq (p q k : ℤ) :
    rayRadius p q k / Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) =
      |(k : ℝ)| / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
  rw [← Real.sqrt_sq (by rw [rayRadius_def]; positivity : 0 ≤ rayRadius p q k),
    ← Real.sqrt_div (by positivity), rayRadius_sq_eq, div_div, ← pow_two,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)]

/-- Unperturbed energy $\bar{E} = T_0 k^2 / (p^2 + q^2)$ at the ray intersection. -/
noncomputable def rayEnergy (sys : TwoParticleSystem) (p q k : ℤ) : ℝ :=
  sys.energyScale * (k : ℝ) ^ 2 / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)

/-- Definitional formula for `rayEnergy`. -/
lemma rayEnergy_def (sys : TwoParticleSystem) (p q k : ℤ) :
    rayEnergy sys p q k = sys.energyScale * (k : ℝ) ^ 2 / ((p : ℝ) ^ 2 + q ^ 2) := by rfl

/-- Exact energy-radius identity $\bar{E} = T_0 \bar{n}^2$. -/
theorem rayEnergy_eq_energyScale_mul_rayRadius_sq (sys : TwoParticleSystem) (p q k : ℤ) :
    rayEnergy sys p q k = sys.energyScale * rayRadius p q k ^ 2 := by
  rw [rayEnergy_def, rayRadius_sq_eq, mul_div_assoc]

/-- Classical frequency resonance at $(\bar{n}_1, \bar{n}_2)$: $\omega_2/\omega_1 = p/q$. -/
theorem rayIntersection_frequency_resonance (sys : TwoParticleSystem)
    {p q k : ℤ} (hpq : p ^ 2 + q ^ 2 ≠ 0) :
    let nbar := rayIntersection p q k
    let ω₁ := 2 * sys.energyScale * nbar.1 / sys.hbar
    let ω₂ := 2 * sys.energyScale * nbar.2 / sys.hbar
    HasFDerivAt
      (fun I : ℝ × ℝ ↦ sys.energyScale * ((I.1 / sys.hbar) ^ 2 + (I.2 / sys.hbar) ^ 2))
      (ω₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + ω₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (sys.hbar * nbar.1, sys.hbar * nbar.2) ∧
      (q : ℝ) * ω₂ = (p : ℝ) * ω₁ ∧ (q ≠ 0 → k ≠ 0 → ω₂ / ω₁ = (p : ℝ) / (q : ℝ)) := by
  dsimp only; have hh := sys.hbar_pos.ne'; have hT := sys.energyScale_pos.ne'
  have hden : (p : ℝ) ^ 2 + q ^ 2 ≠ 0 := by exact_mod_cast hpq
  let pt := (sys.hbar * (rayIntersection p q k).1, sys.hbar * (rayIntersection p q k).2)
  have hsq (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (t / sys.hbar) ^ 2) (2 * x / sys.hbar ^ 2) x :=
    (((hasDerivAt_id x).div_const sys.hbar).fun_pow 2).congr_deriv (by simp; field_simp)
  refine ⟨((((hsq pt.1).comp_hasFDerivAt pt hasFDerivAt_fst).add
      ((hsq pt.2).comp_hasFDerivAt pt hasFDerivAt_snd)).const_mul sys.energyScale).congr_fderiv
      (by ext <;> simp [pt] <;> field_simp), by simp [rayIntersection_def]; field_simp,
    fun hq hk ↦ by simp [rayIntersection_def]; field_simp
      [Int.cast_ne_zero.mpr hq, Int.cast_ne_zero.mpr hk]⟩

/-- Constructive Bézout closest integer point $(n_1^*, n_2^*)$ on $q n_1 + p n_2 = k$. -/
def closestResonancePoint (p q k : ℤ) : ℤ × ℤ :=
  let u₀ := k * Int.gcdA q p; let v₀ := k * Int.gcdB q p; let d := p ^ 2 + q ^ 2
  let s := (p * u₀ - q * v₀ + (d - 1) / 2) / d; (u₀ - p * s, v₀ + q * s)

/-- Definitional formula for `closestResonancePoint`. -/
lemma closestResonancePoint_def (p q k : ℤ) : closestResonancePoint p q k =
    let u₀ := k * Int.gcdA q p; let v₀ := k * Int.gcdB q p; let d := p ^ 2 + q ^ 2
    let s := (p * u₀ - q * v₀ + (d - 1) / 2) / d; (u₀ - p * s, v₀ + q * s) := by rfl

/-- The closest Bézout lattice point satisfies $q n_1^* + p n_2^* = k$. -/
theorem closestResonancePoint_line {p q : ℤ} (hcop : Int.gcd p q = 1) (k : ℤ) :
    resonanceLineIndex p q (closestResonancePoint p q k).1 (closestResonancePoint p q k).2 =
      k := by
  rw [closestResonancePoint_def, resonanceLineIndex_def]; dsimp only
  linear_combination k * gcd_bezout hcop

/-- Quantum offset $\delta = (p n_1^* - q n_2^*) / (p^2 + q^2)$. -/
noncomputable def quantumOffset (p q k : ℤ) : ℝ :=
  let c := closestResonancePoint p q k
  ((p : ℝ) * c.1 - (q : ℝ) * c.2) / ((p : ℝ) ^ 2 + q ^ 2)

/-- Definitional formula for `quantumOffset`. -/
lemma quantumOffset_def (p q k : ℤ) : quantumOffset p q k = ((p : ℝ) *
    (closestResonancePoint p q k).1 - (q : ℝ) * (closestResonancePoint p q k).2) /
    ((p : ℝ) ^ 2 + q ^ 2) := by rfl

private lemma two_mul_abs_closest_le {p q : ℤ} (hd : 0 < p ^ 2 + q ^ 2) (k : ℤ) :
    2 * |p * (closestResonancePoint p q k).1 - q * (closestResonancePoint p q k).2| ≤
      p ^ 2 + q ^ 2 := by
  rw [closestResonancePoint_def]; dsimp only; set d := p ^ 2 + q ^ 2
  set m := p * (k * Int.gcdA q p) - q * (k * Int.gcdB q p) + (d - 1) / 2
  have hmod := Int.mul_ediv_add_emod m d
  have h1 := Int.emod_nonneg m hd.ne'; have h2 := Int.emod_lt_of_pos m hd
  rw [show p * (k * Int.gcdA q p - p * (m / d)) - q * (k * Int.gcdB q p + q * (m / d)) =
      m % d - (d - 1) / 2 by dsimp [m, d] at hmod ⊢; linear_combination -hmod]
  rcases abs_cases (m % d - (d - 1) / 2) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma odd_sq_add_sq {p q : ℤ} (hodd : Odd (p + q)) :
    Odd (p ^ 2 + q ^ 2) ∧ 0 < p ^ 2 + q ^ 2 := by
  obtain ⟨t, ht⟩ := hodd; have hm : p ^ 2 + q ^ 2 = 2 * (2 * t ^ 2 + 2 * t - p * q) + 1 := by
    rw [show p ^ 2 + q ^ 2 = (p + q) ^ 2 - 2 * p * q by ring, ht]; ring
  exact ⟨⟨2 * t ^ 2 + 2 * t - p * q, by omega⟩, lt_of_le_of_ne (by positivity) fun _ ↦ by omega⟩

/-- General bound $|\delta| \le 1/2$ for $p^2 + q^2 \ne 0$. -/
lemma abs_quantumOffset_le_half {p q : ℤ} (hpq : p ^ 2 + q ^ 2 ≠ 0) (k : ℤ) :
    |quantumOffset p q k| ≤ 1 / 2 := by
  have hd : 0 < p ^ 2 + q ^ 2 := lt_of_le_of_ne (by positivity) hpq.symm
  have hd_pos : (0 : ℝ) < (p : ℝ) ^ 2 + q ^ 2 := by exact_mod_cast hd
  rw [quantumOffset_def, abs_div, abs_of_pos hd_pos, div_le_div_iff₀ hd_pos two_pos]
  exact_mod_cast show _ ≤ 1 * (p ^ 2 + q ^ 2) by have := two_mul_abs_closest_le hd k; omega

/-- Strict bound $|\delta| < 1/2$ when $p + q$ is odd. -/
theorem abs_quantumOffset_lt_half_of_odd {p q : ℤ} (hodd : Odd (p + q)) (k : ℤ) :
    |quantumOffset p q k| < 1 / 2 := by
  obtain ⟨⟨s, hs⟩, hd⟩ := odd_sq_add_sq hodd
  have hd_pos : (0 : ℝ) < (p : ℝ) ^ 2 + q ^ 2 := by exact_mod_cast hd
  rw [quantumOffset_def, abs_div, abs_of_pos hd_pos, div_lt_div_iff₀ hd_pos two_pos]
  exact_mod_cast show _ < 1 * (p ^ 2 + q ^ 2) by have := two_mul_abs_closest_le hd k; omega

/-- Integer point $(n_1, n_2)_{(k, m)} = (n_1^* + m p, n_2^* - m q)$ along resonance line $k$. -/
def resonanceLinePoint (p q k m : ℤ) : ℤ × ℤ :=
  let c := closestResonancePoint p q k; (c.1 + m * p, c.2 - m * q)

/-- Definitional formula for `resonanceLinePoint`. -/
lemma resonanceLinePoint_def (p q k m : ℤ) : resonanceLinePoint p q k m =
    ((closestResonancePoint p q k).1 + m * p, (closestResonancePoint p q k).2 - m * q) := by rfl

/-- Constructive Bézout bijection $(k, m) \leftrightarrow (n_1, n_2)$ on $\mathbb{Z}^2$. -/
def resonanceLineEquiv {p q : ℤ} (hcop : Int.gcd p q = 1) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun km := resonanceLinePoint p q km.1 km.2
  invFun n :=
    let k := resonanceLineIndex p q n.1 n.2; let c := closestResonancePoint p q k
    (k, Int.gcdA q p * (c.2 - n.2) + Int.gcdB q p * (n.1 - c.1))
  left_inv := fun ⟨k, m⟩ ↦ by
    have hbez := gcd_bezout hcop; have hc := closestResonancePoint_line hcop k
    simp only [resonanceLinePoint_def, resonanceLineIndex_def] at hc ⊢
    rw [show q * ((closestResonancePoint p q k).1 + m * p) +
        p * ((closestResonancePoint p q k).2 - m * q) = k by linarith]
    exact Prod.ext rfl (by dsimp only; linear_combination m * hbez)
  right_inv := fun ⟨n₁, n₂⟩ ↦ by
    set k := resonanceLineIndex p q n₁ n₂; set c := closestResonancePoint p q k
    have hc : q * c.1 + p * c.2 = k := closestResonancePoint_line hcop k
    have hdiff : q * (n₁ - c.1) = p * (c.2 - n₂) := by have : q * n₁ + p * n₂ = k := rfl; linarith
    have hbez := gcd_bezout hcop; dsimp only; rw [resonanceLinePoint_def]
    exact Prod.ext (by dsimp only; linear_combination -Int.gcdA q p * hdiff + (n₁ - c.1) * hbez)
      (by dsimp only; linear_combination -Int.gcdB q p * hdiff - (c.2 - n₂) * hbez)

/-- Strict uniqueness of the closest point when $p + q$ is odd. -/
theorem closestResonancePoint_unique_min {p q : ℤ} (hcop : Int.gcd p q = 1)
    (hodd : Odd (p + q)) {k n₁ n₂ : ℤ} (hline : resonanceLineIndex p q n₁ n₂ = k)
    (hne : (n₁, n₂) ≠ closestResonancePoint p q k) :
    |p * (closestResonancePoint p q k).1 - q * (closestResonancePoint p q k).2| <
      |p * n₁ - q * n₂| := by
  set c := closestResonancePoint p q k; set m := ((resonanceLineEquiv hcop).symm (n₁, n₂)).2
  have hr : resonanceLinePoint p q k m = (n₁, n₂) :=
    hline ▸ show resonanceLinePoint p q (resonanceLineIndex p q n₁ n₂) m = (n₁, n₂) from
      (resonanceLineEquiv hcop).right_inv (n₁, n₂)
  rw [resonanceLinePoint_def] at hr
  have hm_ne : m ≠ 0 := fun hm0 ↦ hne (by rw [← hr, hm0]; simp [c])
  obtain ⟨⟨s, hs⟩, hd_pos⟩ := odd_sq_add_sq hodd
  have h2 := two_mul_abs_closest_le hd_pos k; change 2 * |p * c.1 - q * c.2| ≤ _ at h2
  have hmd : p ^ 2 + q ^ 2 ≤ |m * (p ^ 2 + q ^ 2)| := by
    rw [abs_mul, abs_of_pos hd_pos]; nlinarith [Int.one_le_abs hm_ne]
  have htri := abs_add_le (p * n₁ - q * n₂) (-(p * c.1 - q * c.2))
  rw [show p * n₁ - q * n₂ + -(p * c.1 - q * c.2) = m * (p ^ 2 + q ^ 2) by
    rw [← (by simpa [c] using congrArg Prod.fst hr : c.1 + m * p = n₁),
      ← (by simpa [c] using congrArg Prod.snd hr : c.2 - m * q = n₂)]; ring, abs_neg] at htri
  omega

/-- Exact resonance line decomposition
$(n_1, n_2)_{(k, m)} = (\bar{n}_1 + (m + \delta)p, \bar{n}_2 - (m + \delta)q)$. -/
theorem resonanceLinePoint_eq_ray {p q : ℤ} (hcop : Int.gcd p q = 1) (k m : ℤ) :
    let pt := resonanceLinePoint p q k m; let nbar := rayIntersection p q k
    let δ := quantumOffset p q k
    ((pt.1 : ℝ), (pt.2 : ℝ)) =
      (nbar.1 + ((m : ℝ) + δ) * (p : ℝ), nbar.2 - ((m : ℝ) + δ) * (q : ℝ)) := by
  have hden : (p : ℝ) ^ 2 + q ^ 2 ≠ 0 := by exact_mod_cast sq_add_sq_ne_zero_of_gcd hcop
  have hline := congrArg (Int.cast (R := ℝ)) (closestResonancePoint_line hcop k)
  rw [resonanceLineIndex_def] at hline; push_cast at hline
  rw [resonanceLinePoint_def, rayIntersection_def, quantumOffset_def]
  exact Prod.ext (by dsimp only; push_cast; field_simp; linear_combination q * hline)
    (by dsimp only; push_cast; field_simp; linear_combination p * hline)

/-- Exact quadratic dispersion $T_0(n_1^2+n_2^2)=\bar{E}+T_0(p^2+q^2)(m+\delta)^2$. -/
theorem resonanceLinePoint_energy (sys : TwoParticleSystem) {p q : ℤ} (hcop : Int.gcd p q = 1)
    (k m : ℤ) :
    let pt := resonanceLinePoint p q k m
    sys.energyScale * ((pt.1 : ℝ) ^ 2 + (pt.2 : ℝ) ^ 2) =
      rayEnergy sys p q k +
        sys.energyScale * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * ((m : ℝ) + quantumOffset p q k) ^ 2 := by
  dsimp only; have hray := resonanceLinePoint_eq_ray hcop k m
  have hp1 := congrArg Prod.fst hray; have hp2 := congrArg Prod.snd hray; dsimp only at hp1 hp2
  have hden : (p : ℝ) ^ 2 + q ^ 2 ≠ 0 := by exact_mod_cast sq_add_sq_ne_zero_of_gcd hcop
  rw [hp1, hp2, rayIntersection_def, rayEnergy_def]; dsimp only; field_simp; ring

/-- Box admissibility along a $p\!:\!q$ resonance line ($0 < q < p$ coprime). -/
theorem resonanceLinePoint_box_admissible {p q : ℤ} (hq : 0 < q) (hqp : q < p)
    (hcop : Int.gcd p q = 1) {k m : ℤ}
    (hk1 : (|m| + 1) * p * (p ^ 2 + q ^ 2) ≤ q * k)
    (hk2 : (|m| + 1) * (p + q) * (p ^ 2 + q ^ 2) ≤ (p - q) * k) :
    let pt := resonanceLinePoint p q k m
    1 ≤ pt.1 ∧ pt.1 < pt.2 ∧ 1 ≤ pt.1.toNat ∧ pt.1.toNat < pt.2.toNat ∧
      (pt.1.toNat : ℤ) = pt.1 ∧ (pt.2.toNat : ℤ) = pt.2 := by
  dsimp only; set pt := resonanceLinePoint p q k m
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hq.trans hqp
  have hd_pos : (0 : ℝ) < (p : ℝ) ^ 2 + q ^ 2 := by positivity
  have hδ := abs_le.mp (abs_quantumOffset_le_half (by positivity : p ^ 2 + q ^ 2 ≠ 0) k)
  have hray := resonanceLinePoint_eq_ray hcop k m; rw [rayIntersection_def] at hray; dsimp at hray
  have hp1 := congrArg Prod.fst hray; have hp2 := congrArg Prod.snd hray; dsimp only at hp1 hp2
  have hpt_diff : (pt.2 : ℝ) - pt.1 = ((p : ℝ) - q) * k / ((p : ℝ) ^ 2 + q ^ 2) -
    ((m : ℝ) + quantumOffset p q k) * ((p : ℝ) + q) := by rw [hp1, hp2]; ring
  have hk1_r : (|(m : ℝ)| + 1) * p ≤ (q : ℝ) * k / ((p : ℝ) ^ 2 + q ^ 2) :=
    (le_div_iff₀ hd_pos).mpr (by exact_mod_cast hk1)
  have hk2_r : (|(m : ℝ)| + 1) * ((p : ℝ) + q) ≤ ((p : ℝ) - q) * k / ((p : ℝ) ^ 2 + q ^ 2) :=
    (le_div_iff₀ hd_pos).mpr (by exact_mod_cast hk2)
  have hm_bd := abs_le.mp (le_refl |(m : ℝ)|)
  have h1 : 0 < pt.1 := Int.cast_pos.mp (show (0 : ℝ) < pt.1 by nlinarith)
  have h12 : pt.1 < pt.2 := Int.cast_lt.mp (show (pt.1 : ℝ) < pt.2 by nlinarith)
  refine ⟨h1, h12, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Specialization to the $1\!:\!0$ resonance ($p = 1$, $q = 0$): `rayIntersection 1 0 k = (0, k)`,
`closestResonancePoint 1 0 k = (0, k)`, `quantumOffset 1 0 k = 0`, and
`resonanceLinePoint 1 0 k m = (m, k)`. -/
theorem one_zero_resonanceLine_eq (k m : ℤ) :
    rayIntersection 1 0 k = (0, (k : ℝ)) ∧
      closestResonancePoint 1 0 k = (0, k) ∧
      quantumOffset 1 0 k = 0 ∧
      resonanceLinePoint 1 0 k m = (m, k) := by
  have hline : (closestResonancePoint 1 0 k).2 = k := by
    have h := closestResonancePoint_line (by decide : Int.gcd 1 0 = 1) k
    simpa [resonanceLineIndex_def] using h
  have hfst : (closestResonancePoint 1 0 k).1 = 0 := by
    rw [closestResonancePoint_def]
    dsimp only
    omega
  have hc : closestResonancePoint 1 0 k = (0, k) := Prod.ext hfst hline
  refine ⟨by simp [rayIntersection_def], hc, by simp [quantumOffset_def, hc], ?_⟩
  simp [resonanceLinePoint_def, hc]

/-! ### 3. Selection Rules and Asymptotics Along Resonance Lines -/

namespace TwoParticleSystem

variable (sys : TwoParticleSystem)

/-- Same-parity vanishing on any resonance line (`Int.gcd p q = 1`, `Even (p + q)`). -/
theorem energyScaledMatrixElement_sameParity_line_eq_zero {p q : ℤ} (hcop : Int.gcd p q = 1)
    (heven : Even (p + q)) {n₁ n₂ n₁' n₂' : ℕ}
    (hline : resonanceLineIndex p q n₁ n₂ = resonanceLineIndex p q n₁' n₂') :
    sys.energyScaledMatrixElement n₁ n₂ n₁' n₂' = 0 := by
  obtain ⟨t, ht⟩ := heven
  obtain ⟨a, ha⟩ : Odd p := Int.not_even_iff_odd.mp fun ⟨a, ha⟩ ↦ by
    have hd : (2 : ℤ) ∣ Int.gcd p q := Int.dvd_coe_gcd ⟨a, by omega⟩ ⟨t - a, by omega⟩
    rw [hcop] at hd; omega
  have ⟨b, hb⟩ : Odd q := ⟨t - a - 1, by omega⟩; simp only [resonanceLineIndex_def] at hline
  obtain ⟨r, hr⟩ : Even ((n₁ : ℤ) + n₂ + n₁' + n₂') :=
    ⟨b * ((n₁' : ℤ) - n₁) + a * ((n₂' : ℤ) - n₂) + n₁' + n₂',
      by linear_combination hline + ((n₁' : ℤ) - n₁) * hb + ((n₂' : ℤ) - n₂) * ha⟩
  exact sys.energyScaledMatrixElement_eq_zero_of_even ⟨r.toNat, by omega⟩

private lemma even_toNat_sum {a b c d : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (r : ℤ) (hr : a + b + c + d = r + r) : Even (a.toNat + b.toNat + c.toNat + d.toNat) :=
  ⟨r.toNat, by zify [ha, hb, hc, hd]; omega⟩

/-- Same-parity vanishing along `resonanceLinePoint` when `Even (p + q)`. -/
theorem energyScaledMatrixElement_sameParity_resonanceLine_eq_zero {p q : ℤ}
    (heven : Even (p + q)) (k m m' : ℤ)
    (h1 : 0 ≤ (resonanceLinePoint p q k m).1) (h2 : 0 ≤ (resonanceLinePoint p q k m).2)
    (h1' : 0 ≤ (resonanceLinePoint p q k m').1) (h2' : 0 ≤ (resonanceLinePoint p q k m').2) :
    sys.energyScaledMatrixElement
      (resonanceLinePoint p q k m).1.toNat (resonanceLinePoint p q k m).2.toNat
      (resonanceLinePoint p q k m').1.toNat (resonanceLinePoint p q k m').2.toNat = 0 := by
  obtain ⟨t, ht⟩ := heven; set c := closestResonancePoint p q k
  simp only [resonanceLinePoint_def] at h1 h2 h1' h2' ⊢
  exact sys.energyScaledMatrixElement_eq_zero_of_even (even_toNat_sum h1 h2 h1' h2'
    (c.1 + c.2 + (m + m') * (t - q)) (by linear_combination (m + m') * ht))

/-- Even-step selection rule on resonance line $k$: vanishing when `Even (m - m')`. -/
theorem energyScaledMatrixElement_resonanceLine_even_step_eq_zero (p q k m m' : ℤ)
    (heven : Even (m - m'))
    (h1 : 0 ≤ (resonanceLinePoint p q k m).1) (h2 : 0 ≤ (resonanceLinePoint p q k m).2)
    (h1' : 0 ≤ (resonanceLinePoint p q k m').1) (h2' : 0 ≤ (resonanceLinePoint p q k m').2) :
    sys.energyScaledMatrixElement
      (resonanceLinePoint p q k m).1.toNat (resonanceLinePoint p q k m).2.toNat
      (resonanceLinePoint p q k m').1.toNat (resonanceLinePoint p q k m').2.toNat = 0 := by
  obtain ⟨t, ht⟩ := heven; set c := closestResonancePoint p q k
  simp only [resonanceLinePoint_def] at h1 h2 h1' h2' ⊢
  exact sys.energyScaledMatrixElement_eq_zero_of_even (even_toNat_sum h1 h2 h1' h2'
    (c.1 + c.2 + (t + m') * (p - q)) (by linear_combination (p - q) * ht))

private lemma box_admissible_eventually {p q : ℤ} (hq : 0 < q) (hqp : q < p)
    (hcop : Int.gcd p q = 1) (j : ℤ) : ∀ᶠ k : ℕ in atTop,
    ((resonanceLinePoint p q k j).1.toNat : ℤ) = (resonanceLinePoint p q k j).1 ∧
    ((resonanceLinePoint p q k j).2.toNat : ℤ) = (resonanceLinePoint p q k j).2 ∧
    (resonanceLinePoint p q k j).1.toNat < (resonanceLinePoint p q k j).2.toNat :=
  (eventually_ge_atTop ((|j| + 1) * (p + q) * (p ^ 2 + q ^ 2) + 1).toNat).mono fun k hk ↦ by
    have : (|j| + 1) * (p + q) * (p ^ 2 + q ^ 2) ≤ (k : ℤ) := by omega
    have : 0 ≤ (|j| + 1) * (p ^ 2 + q ^ 2) := by positivity
    have hb := resonanceLinePoint_box_admissible hq hqp hcop (k := (k : ℤ))
      (by nlinarith) (by nlinarith)
    exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2, hb.2.2.2.1⟩

private lemma ray_toNat_coord_tendsto {p q : ℤ} (hq : 0 < q) (hqp : q < p)
    (hcop : Int.gcd p q = 1) (j : ℤ) :
    Tendsto (fun k : ℕ ↦ ((resonanceLinePoint p q k j).1.toNat : ℝ) / k) atTop
      (nhds ((q : ℝ) / ((p : ℝ) ^ 2 + q ^ 2))) ∧
    Tendsto (fun k : ℕ ↦ ((resonanceLinePoint p q k j).2.toNat : ℝ) / k) atTop
      (nhds ((p : ℝ) / ((p : ℝ) ^ 2 + q ^ 2))) := by
  have hev := (box_admissible_eventually hq hqp hcop j).and (eventually_ge_atTop 1)
  have hpq_ne : p ^ 2 + q ^ 2 ≠ 0 := by positivity
  have h_aux (a b : ℝ) (f : ℕ → ℝ) (hf : ∀ᶠ k : ℕ in atTop,
      f k = a / ((p : ℝ) ^ 2 + q ^ 2) + b * ((j : ℝ) + quantumOffset p q k) / k) :
      Tendsto f atTop (nhds (a / ((p : ℝ) ^ 2 + q ^ 2))) := by
    have ht : Tendsto (fun k : ℕ ↦ |b| * (|(j : ℝ)| + 1) * (k : ℝ)⁻¹) atTop (nhds 0) :=
      mul_zero (|b| * (|(j : ℝ)| + 1)) ▸
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul _
    refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm'
      ((hf.and (eventually_ge_atTop 1)).mono fun k ⟨hfk, hk⟩ ↦ ?_) ht)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [Real.norm_eq_abs, hfk, add_sub_cancel_left, div_eq_mul_inv, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hk_pos)]
    gcongr; exact (abs_add_le _ _).trans (by linarith [abs_quantumOffset_le_half hpq_ne k])
  refine ⟨h_aux q p _ (hev.mono fun k ⟨h, hk⟩ ↦ ?_),
    h_aux p (-q) _ (hev.mono fun k ⟨h, hk⟩ ↦ ?_)⟩ <;>
    (have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
     have hc := resonanceLinePoint_eq_ray hcop k j; rw [rayIntersection_def] at hc; dsimp at hc
     have hc1 := congrArg Prod.fst hc; have hc2 := congrArg Prod.snd hc; dsimp only at hc1 hc2)
  · rw [show ((resonanceLinePoint p q k j).1.toNat : ℝ) = (resonanceLinePoint p q k j).1 by
      exact_mod_cast h.1, hc1]; push_cast; field_simp
  · rw [show ((resonanceLinePoint p q k j).2.toNat : ℝ) = (resonanceLinePoint p q k j).2 by
      exact_mod_cast h.2.1, hc2]; push_cast; field_simp; ring

/-- Resonance-line asymptotic for coprime $0 < q < p$ with `Odd (p + q)` and `Odd (m - m')`
against $-\frac{4T_0\bar{n}^2}{\pi^2(p^2+q^2)(m-m')^2}$. -/
theorem perturbationMatrixElement_resonanceLine_asymptotic {p q : ℤ}
    (hq : 0 < q) (hqp : q < p) (hcop : Int.gcd p q = 1) (hodd_pq : Odd (p + q))
    {m m' : ℤ} (hodd_mm : Odd (m - m')) :
    let n₁ : ℕ → ℕ := fun k ↦ (resonanceLinePoint p q k m).1.toNat
    let n₂ : ℕ → ℕ := fun k ↦ (resonanceLinePoint p q k m).2.toNat
    let m₁ : ℕ → ℕ := fun k ↦ (resonanceLinePoint p q k m').1.toNat
    let m₂ : ℕ → ℕ := fun k ↦ (resonanceLinePoint p q k m').2.toNat
    Tendsto (fun k : ℕ ↦ sys.perturbationMatrixElement (n₁ k) (n₂ k) (m₁ k) (m₂ k) /
        (-(4 / π ^ 2) * sys.energyScale * (rayRadius p q k) ^ 2 /
          ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) / ((m : ℝ) - m') ^ 2)) atTop (nhds 1) := by
  intro n₁ n₂ m₁ m₂
  obtain ⟨r, hr⟩ := hodd_pq; obtain ⟨s, hs⟩ := hodd_mm
  have hd_pos : (0 : ℝ) < (p : ℝ) ^ 2 + q ^ 2 := by positivity
  have hm_ne : (m : ℝ) - m' ≠ 0 := by exact_mod_cast (by omega : m - m' ≠ 0)
  have hev := (box_admissible_eventually hq hqp hcop m).and
    ((box_admissible_eventually hq hqp hcop m').and (eventually_ge_atTop 1))
  obtain ⟨hn₁, hn₂⟩ := ray_toNat_coord_tendsto hq hqp hcop m
  obtain ⟨hm₁, hm₂⟩ := ray_toNat_coord_tendsto hq hqp hcop m'
  have hd_eq : ∀ᶠ k : ℕ in atTop, (n₁ k : ℝ) - m₁ k = ((m : ℝ) - m') * p ∧
      (n₂ k : ℝ) - m₂ k = -((m : ℝ) - m') * q := hev.mono fun k ⟨hm, hm', _⟩ ↦ by
    have h (a : ℤ) (ha : (a.toNat : ℤ) = a) : (a.toNat : ℝ) = a := by exact_mod_cast ha
    simp only [n₁, n₂, m₁, m₂, h _ hm.1, h _ hm.2.1, h _ hm'.1, h _ hm'.2.1]
    simp only [resonanceLinePoint_def]; push_cast; constructor <;> ring
  have hodd_ev : ∀ᶠ k : ℕ in atTop, Odd (n₁ k + n₂ k + m₁ k + m₂ k) :=
    hev.mono fun k ⟨hm, hm', _⟩ ↦ by
      set c := closestResonancePoint p q k
      have hsum : (n₁ k + n₂ k + m₁ k + m₂ k : ℤ) =
          2 * (c.1 + c.2 + (s + m') * (p - q) + r - q) + 1 := by
        rw [hm.1, hm.2.1, hm'.1, hm'.2.1, resonanceLinePoint_def, resonanceLinePoint_def]
        dsimp; linear_combination (p - q) * hs + hr
      exact ⟨(c.1 + c.2 + (s + m') * (p - q) + r - q).toNat, by omega⟩
  have hasymp := (semiclassicalMatrixApprox_asymptotic sys (div_pos (Int.cast_pos.mpr hq)
    hd_pos) (div_lt_div_of_pos_right (Int.cast_lt.mpr hqp) hd_pos) hn₁ hn₂
    (by simpa [sub_div] using hn₁.sub hm₁) (by simpa [sub_div] using hn₂.sub hm₂) hodd_ev).1
  have hpq_pos : 0 < (p : ℝ) ^ 2 - q ^ 2 := by exact_mod_cast show 0 < p ^ 2 - q ^ 2 by nlinarith
  have h1 : -((((q : ℝ) / ((p : ℝ) ^ 2 + q ^ 2) + q / ((p : ℝ) ^ 2 + q ^ 2)) / 2) ^ 2 -
      (((p : ℝ) / ((p : ℝ) ^ 2 + q ^ 2) + p / ((p : ℝ) ^ 2 + q ^ 2)) / 2) ^ 2) *
      (((p : ℝ) ^ 2 + q ^ 2) ^ 2 / ((p : ℝ) ^ 2 - q ^ 2)) = 1 := by field_simp [hpq_pos.ne']; ring
  have hratio2 : Tendsto (fun k : ℕ ↦ semiclassicalMatrixApprox (n₁ k) (n₂ k) (m₁ k) (m₂ k) /
      (-(4 / π ^ 2) * (rayRadius p q k) ^ 2 / ((p : ℝ) ^ 2 + q ^ 2) / ((m : ℝ) - m') ^ 2))
      atTop (nhds 1) := (h1 ▸ ((((hn₁.add hm₁).div_const 2).pow 2).sub
    (((hn₂.add hm₂).div_const 2).pow 2)).neg.mul_const _).congr'
    ((hev.and hd_eq).mono fun k ⟨⟨_, _, hk⟩, hd⟩ ↦ by
      dsimp only; have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
      rw [semiclassicalMatrixApprox_def, hd.1, hd.2, rayRadius_sq_eq]; push_cast
      field_simp [Real.pi_ne_zero, hd_pos.ne', hpq_pos.ne']; ring)
  refine (mul_one (1 : ℝ) ▸ hasymp.mul hratio2).congr'
    ((hev.and hd_eq).mono fun k ⟨⟨hm, hm', _⟩, hd⟩ ↦ ?_)
  have happ_ne : semiclassicalMatrixApprox (n₁ k) (n₂ k) (m₁ k) (m₂ k) ≠ 0 := by
    rw [semiclassicalMatrixApprox_def]; exact mul_ne_zero (by positivity) (div_ne_zero
      (by nlinarith [show (n₁ k : ℝ) < n₂ k by exact_mod_cast hm.2.2,
        show (m₁ k : ℝ) < m₂ k by exact_mod_cast hm'.2.2, Nat.cast_nonneg (α := ℝ) (n₁ k),
        Nat.cast_nonneg (α := ℝ) (m₁ k)])
      (by rw [hd.1, hd.2]; nlinarith [sq_pos_of_ne_zero hm_ne, hpq_pos]))
  rw [sys.energyScaledMatrixElement_def]; dsimp only [n₁, n₂, m₁, m₂] at happ_ne ⊢
  field_simp [sys.energyScale_pos.ne']

end TwoParticleSystem

/-! ### 4. Ring and 1:0 Sawtooth Fourier Representation -/

/-- Ring Fourier plane-wave mode $\Phi_m(\theta) = \frac{1}{\sqrt{2\pi}} e^{i m \theta}$. -/
noncomputable def ringMode (m : ℤ) (θ : ℝ) : ℂ :=
  ((1 / Real.sqrt (2 * π) : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))

/-- Definitional formula for `ringMode`. -/
lemma ringMode_def (m : ℤ) (θ : ℝ) : ringMode m θ =
    ((1 / Real.sqrt (2 * π) : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by rfl

private lemma ringMode_conj_mul (m m' : ℤ) (θ : ℝ) : star (ringMode m θ) * ringMode m' θ =
    ((1 / (2 * π) : ℝ) : ℂ) * Complex.exp (Complex.I * ((m' - m : ℤ) : ℂ) * (θ : ℂ)) := by
  rw [ringMode_def, ringMode_def, Complex.star_def, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, mul_mul_mul_comm, ← Complex.ofReal_mul, one_div_mul_one_div,
    Real.mul_self_sqrt (by positivity), ← Complex.exp_add]
  congr 2; simp [Complex.conj_ofReal]; ring

/-- Orthonormality of ring plane-wave modes on $[-\pi, \pi]$. -/
theorem ringMode_orthonormal (m m' : ℤ) :
    ∫ θ in (-π)..π, star (ringMode m θ) * ringMode m' θ = if m = m' then 1 else 0 := by
  rw [show (fun θ ↦ star (ringMode m θ) * ringMode m' θ) = _ from funext (ringMode_conj_mul m m'),
    intervalIntegral.integral_const_mul]
  by_cases hmm : m = m'
  · subst hmm; simp [Complex.real_smul]; field_simp [Real.pi_ne_zero]; ring
  · simp only [hmm, ↓reduceIte]; set z : ℂ := Complex.I * ((m' - m : ℤ) : ℂ)
    rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero
        (by exact_mod_cast sub_ne_zero.mpr (Ne.symm hmm))),
      show z * (π : ℂ) = z * ((-π : ℝ) : ℂ) + ((m' - m : ℤ) : ℂ) * (2 * π * Complex.I) by
        simp only [z]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div, mul_zero]

/-- Exact derivative of `ringMode m`. -/
lemma hasDerivAt_ringMode (m : ℤ) (θ : ℝ) :
    HasDerivAt (ringMode m) (Complex.I * (m : ℂ) * ringMode m θ) θ := by
  rw [show ringMode m = fun t : ℝ ↦ ((1 / Real.sqrt (2 * π) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) from funext (ringMode_def m)]
  exact ((((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul
    (Complex.I * (m : ℂ))).cexp).const_mul _).congr_deriv (by simp; ring)

/-- Shifted ring kinetic operator eigenvalue equation for the resonant Hamiltonian. -/
theorem ringMode_shiftedKinetic_eigen (sys : TwoParticleSystem) (p q m : ℤ) (δ θ : ℝ) :
    let invTwoJ : ℂ := ((sys.energyScale * ((p : ℝ) ^ 2 + q ^ 2) / sys.hbar ^ 2 : ℝ) : ℂ)
    let hbarC : ℂ := (sys.hbar : ℂ); let δC : ℂ := (δ : ℂ)
    invTwoJ * (-hbarC ^ 2 * iteratedDeriv 2 (ringMode m) θ +
        2 * hbarC ^ 2 * δC * (-Complex.I) * deriv (ringMode m) θ +
        hbarC ^ 2 * δC ^ 2 * ringMode m θ) =
      ((sys.energyScale * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * ((m : ℝ) + δ) ^ 2 : ℝ) : ℂ) *
        ringMode m θ := by
  dsimp only; have hh : (sys.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sys.hbar_pos.ne'
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (ringMode m) = _ from funext fun t ↦ (hasDerivAt_ringMode m t).deriv,
    ((hasDerivAt_ringMode m θ).const_mul _).deriv]
  push_cast; field_simp
  linear_combination (-(sys.energyScale : ℂ) * ((p : ℂ) ^ 2 + q ^ 2) *
    ((m : ℂ) ^ 2 + 2 * (δ : ℂ) * (m : ℂ)) * ringMode m θ) * Complex.I_sq

/-- Sawtooth effective potential $\mathcal{V}(\theta) = -V_0 (1 - 2|\theta|/\pi)$
on $[-\pi, \pi]$. -/
noncomputable def sawPotential (V₀ θ : ℝ) : ℝ := -V₀ * (1 - 2 * |θ| / π)

/-- Definitional formula for `sawPotential`. -/
lemma sawPotential_def (V₀ θ : ℝ) : sawPotential V₀ θ = -V₀ * (1 - 2 * |θ| / π) := by rfl

/-- Even symmetry $\mathcal{V}(-\theta) = \mathcal{V}(\theta)$. -/
lemma sawPotential_neg (V₀ θ : ℝ) : sawPotential V₀ (-θ) = sawPotential V₀ θ := by
  simp only [sawPotential_def, abs_neg]

private lemma integral_neg_pi_pi_symm {f : ℝ → ℝ} (hc : Continuous f) :
    ∫ θ in (-π)..π, f θ = (∫ θ in (0 : ℝ)..π, f θ) + ∫ θ in (0 : ℝ)..π, f (-θ) := by
  have h2 := integral_comp_neg f (a := 0) (b := π); rw [neg_zero] at h2
  linarith [integral_add_adjacent_intervals
    (hc.intervalIntegrable (-π) 0 (μ := volume)) (hc.intervalIntegrable 0 π (μ := volume))]

private lemma integral_sawPotential_mul_cos (V₀ : ℝ) (k : ℤ) :
    ∫ θ in (-π)..π, (1 / (2 * π)) * sawPotential V₀ θ * Real.cos ((k : ℝ) * θ) =
      if Even k then 0 else -(4 / π ^ 2) * V₀ / (k : ℝ) ^ 2 := by
  rw [show (fun θ ↦ (1 / (2 * π)) * sawPotential V₀ θ * Real.cos ((k : ℝ) * θ)) =
      fun θ ↦ ((1 / (2 * π)) * (-V₀)) * ((1 - 2 * |θ| / π) * Real.cos ((k : ℝ) * θ)) by
      ext θ; rw [sawPotential_def]; ring, intervalIntegral.integral_const_mul,
    integral_neg_pi_pi_symm (by fun_prop), show (fun θ ↦ (1 - 2 * |-θ| / π) *
      Real.cos ((k : ℝ) * (-θ))) = fun θ ↦ (1 - 2 * |θ| / π) * Real.cos ((k : ℝ) * θ) by
      ext θ; simp, ← two_mul, integral_congr (fun θ hθ ↦ by
      dsimp only; rw [abs_of_nonneg (Set.uIcc_of_le Real.pi_pos.le ▸ hθ).1] :
      Set.EqOn _ (fun θ ↦ (1 - 2 * θ / π) * Real.cos ((k : ℝ) * θ)) (Set.uIcc 0 π))]
  by_cases hk0 : k = 0
  · subst hk0; simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one, Even.zero, ↓reduceIte]
    rw [integral_eq_sub_of_hasDerivAt (fun x _ ↦ ((hasDerivAt_id x).fun_sub
      (((hasDerivAt_id x).fun_pow 2).div_const π)).congr_deriv (by simp))
      (Continuous.intervalIntegrable (by fun_prop) 0 π)]; dsimp
    field_simp [Real.pi_ne_zero]; ring
  · have hk_r : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    let hkd (x : ℝ) := (hasDerivAt_id x).const_mul (k : ℝ)
    rw [integral_eq_sub_of_hasDerivAt (f := fun θ ↦ (1 - 2 * θ / π) * Real.sin ((k : ℝ) * θ) / k -
        2 / (π * (k : ℝ) ^ 2) * Real.cos ((k : ℝ) * θ))
      (fun x _ ↦ (((((hasDerivAt_const x 1).fun_sub (((hasDerivAt_id x).const_mul 2).div_const
        π)).fun_mul ((Real.hasDerivAt_sin _).comp x (hkd x))).div_const _).fun_sub
        (((Real.hasDerivAt_cos _).comp x (hkd x)).const_mul _)).congr_deriv
        (by simp; field_simp [Real.pi_ne_zero]; ring)) (Continuous.intervalIntegrable
        (by fun_prop) 0 π), Real.sin_int_mul_pi, Real.cos_int_mul_pi]
    simp only [mul_zero, zero_div, zero_sub, Real.sin_zero, Real.cos_zero]
    by_cases hke : Even k
    · simp [hke, hke.neg_one_zpow]
    · simp [hke, (Int.not_even_iff_odd.mp hke).neg_one_zpow]; field_simp [Real.pi_ne_zero]; ring

/-- Ring-basis matrix elements of the sawtooth potential. -/
theorem ring_sawPotential_matrixElement (V₀ : ℝ) (m m' : ℤ) :
    ∫ θ in (-π)..π, star (ringMode m θ) * (sawPotential V₀ θ : ℂ) * ringMode m' θ =
      if Even (m - m') then 0 else (-(4 / π ^ 2) * V₀ / ((m : ℝ) - m') ^ 2 : ℂ) := by
  set k : ℤ := m' - m
  have him : ∫ θ in (-π)..π, (1 / (2 * π)) * sawPotential V₀ θ * Real.sin ((k : ℝ) * θ) = 0 := by
    rw [integral_neg_pi_pi_symm (by simp only [sawPotential_def]; fun_prop), show (fun θ ↦
        (1 / (2 * π)) * sawPotential V₀ (-θ) * Real.sin ((k : ℝ) * (-θ))) = fun θ ↦
        -((1 / (2 * π)) * sawPotential V₀ θ * Real.sin ((k : ℝ) * θ)) by
        ext θ; simp [sawPotential_neg], intervalIntegral.integral_neg, add_neg_cancel]
  rw [show (fun θ : ℝ ↦ star (ringMode m θ) * (sawPotential V₀ θ : ℂ) * ringMode m' θ) =
      fun θ ↦ (((1 / (2 * π)) * sawPotential V₀ θ * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) +
        Complex.I * (((1 / (2 * π)) * sawPotential V₀ θ * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ) by
      ext θ; rw [mul_right_comm, ringMode_conj_mul, show Complex.I * ((m' - m : ℤ) : ℂ) * θ =
        (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by simp only [k]; push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring,
    integral_add (Continuous.intervalIntegrable (by simp only [sawPotential_def]; fun_prop) _ _)
      (Continuous.intervalIntegrable (by simp only [sawPotential_def]; fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_ofReal, integral_ofReal, him,
    Complex.ofReal_zero, mul_zero, add_zero, integral_sawPotential_mul_cos]
  have hev : Even k ↔ Even (m - m') := by simp only [k, Int.even_iff]; omega
  by_cases hm : Even (m - m') <;> [simp only [hm, hev.mpr hm, ↓reduceIte, Complex.ofReal_zero];
    (simp only [hm, mt hev.mp hm, ↓reduceIte, k]; push_cast; ring)]

/-- Pointwise Fourier cosine expansion of `sawPotential` on $[-\pi, \pi]$. -/
theorem sawPotential_hasSum_cos (V₀ : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (-π) π) :
    HasSum
      (fun j : ℕ ↦ -(8 * V₀ / π ^ 2) * Real.cos ((2 * j + 1 : ℝ) * θ) / (2 * j + 1 : ℝ) ^ 2)
      (sawPotential V₀ θ) := by
  have habs := abs_le.mpr hθ; have hpi := Real.pi_pos; set y : ℝ := |θ| / (2 * π)
  have hy : y ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (abs_nonneg _) (by positivity),
    (div_le_one (by positivity)).mpr (by linarith)⟩
  have h2y : 2 * y ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg two_pos.le hy.1, by
    rw [show 2 * y = |θ| / π by simp only [y]; field_simp]; exact (div_le_one hpi).mpr habs⟩
  have hzeta (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) : HasSum
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 * Real.cos (2 * π * n * z)) (π ^ 2 * (z ^ 2 - z + 6⁻¹)) := by
    have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hz
    rw [show (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval z =
        z ^ 2 - z + 6⁻¹ by simpa [bernoulliFun] using bernoulliFun_two z] at h
    convert h using 1; refine congrArg (· * _) ?_; norm_num [Nat.factorial]; ring
  have hs1 := hzeta y hy; have hs_even : HasSum (fun m : ℕ ↦ 1 / ((2 * m : ℕ) : ℝ) ^ 2 *
      Real.cos (2 * π * ((2 * m : ℕ) : ℝ) * y)) (π ^ 2 * ((2 * y) ^ 2 - 2 * y + 6⁻¹) / 4) := by
    convert (hzeta (2 * y) h2y).div_const 4 using 1
    ext m; rcases m with _ | m <;> [simp; (push_cast; field_simp; ring)]
  have hodd_sum := (hs1.summable.comp_injective
    (fun a b h ↦ by dsimp at h; omega : Function.Injective (fun j : ℕ ↦ 2 * j + 1))).hasSum
  have htot := hs1.unique (hs_even.even_add_odd hodd_sum)
  convert hodd_sum.mul_left (-(8 * V₀ / π ^ 2)) using 1
  · ext j; simp only [Function.comp, y]
    rw [show 2 * π * ((2 * j + 1 : ℕ) : ℝ) * (|θ| / (2 * π)) = |(2 * (j : ℝ) + 1) * θ| by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * j + 1)]; push_cast; field_simp,
      Real.cos_abs]; push_cast; ring
  · rw [eq_sub_of_add_eq' htot.symm, sawPotential_def]; simp only [y]; field_simp; ring

/-- Odd-sine basis mode $\Phi_m(\theta) = \frac{1}{\sqrt{\pi}} \sin(m\theta)$ on $[-\pi, \pi]$. -/
noncomputable def oddSineMode (m : ℕ) (θ : ℝ) : ℝ := (1 / Real.sqrt π) * Real.sin ((m : ℝ) * θ)

/-- Definitional formula for `oddSineMode`. -/
lemma oddSineMode_def (m : ℕ) (θ : ℝ) :
    oddSineMode m θ = (1 / Real.sqrt π) * Real.sin ((m : ℝ) * θ) := by rfl

private lemma oddSineMode_mul_eq (m m' : ℕ) (θ : ℝ) :
    oddSineMode m θ * oddSineMode m' θ = (1 / (2 * π)) *
      (Real.cos (((m : ℤ) - m' : ℤ) * θ) - Real.cos (((m : ℤ) + m' : ℤ) * θ)) := by
  rw [oddSineMode_def, oddSineMode_def, mul_mul_mul_comm, one_div_mul_one_div,
    Real.mul_self_sqrt Real.pi_pos.le]; push_cast
  rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring

/-- Orthonormality of the odd-sine basis on $[-\pi, \pi]$ for $m, m' \ge 1$. -/
theorem oddSineMode_orthonormal {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m') :
    ∫ θ in (-π)..π, oddSineMode m θ * oddSineMode m' θ = if m = m' then 1 else 0 := by
  have hcos_int (k : ℤ) (hk : k ≠ 0) : ∫ θ in (-π)..π, Real.cos ((k : ℝ) * θ) = 0 := by
    rw [integral_comp_mul_left Real.cos (Int.cast_ne_zero.mpr hk), integral_cos,
      show (k : ℝ) * (-π) = -((k : ℝ) * π) by ring, Real.sin_neg, Real.sin_int_mul_pi]; simp
  rw [show (fun θ ↦ oddSineMode m θ * oddSineMode m' θ) = _ from funext (oddSineMode_mul_eq m m'),
    intervalIntegral.integral_const_mul,
    integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), hcos_int ((m : ℤ) + m') (by omega)]
  by_cases hmm : m = m'
  · subst hmm; simp; field_simp [Real.pi_ne_zero]; ring
  · simp only [hmm, ↓reduceIte]; rw [hcos_int ((m : ℤ) - m') (by omega)]; ring

/-- Second-derivative eigenvalue equation $\Phi_m''(\theta) = -m^2 \Phi_m(\theta)$. -/
theorem oddSineMode_eigen (m : ℕ) (θ : ℝ) :
    iteratedDeriv 2 (oddSineMode m) θ = -(m : ℝ) ^ 2 * oddSineMode m θ := by
  rw [show oddSineMode m = fun s ↦ (1 / Real.sqrt π) * Real.sin ((m : ℝ) * s) from
    funext (oddSineMode_def m), iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 (t : ℝ) : HasDerivAt (fun s ↦ (1 / Real.sqrt π) * Real.sin ((m : ℝ) * s))
      ((1 / Real.sqrt π) * (m : ℝ) * Real.cos ((m : ℝ) * t)) t :=
    (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_id t).const_mul (m : ℝ))).const_mul
      _).congr_deriv (by simp; ring)
  rw [show deriv _ = _ from funext fun t ↦ (hd1 t).deriv]
  exact ((((Real.hasDerivAt_cos _).comp θ ((hasDerivAt_id θ).const_mul (m : ℝ))).const_mul
    _).congr_deriv (by simp; ring)).deriv

/-- Matrix elements of `sawPotential` in the odd-sine basis on $[-\pi, \pi]$. -/
theorem oddSine_sawPotential_matrixElement (V₀ : ℝ) (m m' : ℕ) :
    ∫ θ in (-π)..π, oddSineMode m θ * sawPotential V₀ θ * oddSineMode m' θ =
      if Even ((m : ℤ) - m') then 0
      else -(4 / π ^ 2) * V₀ * (1 / ((m : ℝ) - m') ^ 2 - 1 / ((m : ℝ) + m') ^ 2) := by
  rw [show (fun θ : ℝ ↦ oddSineMode m θ * sawPotential V₀ θ * oddSineMode m' θ) =
      fun θ ↦ (1 / (2 * π)) * sawPotential V₀ θ * Real.cos (((m : ℤ) - m' : ℤ) * θ) -
        (1 / (2 * π)) * sawPotential V₀ θ * Real.cos (((m : ℤ) + m' : ℤ) * θ) by
      ext θ; rw [mul_right_comm, oddSineMode_mul_eq]; ring,
    integral_sub (Continuous.intervalIntegrable (by simp only [sawPotential_def]; fun_prop) _ _)
      (Continuous.intervalIntegrable (by simp only [sawPotential_def]; fun_prop) _ _),
    integral_sawPotential_mul_cos, integral_sawPotential_mul_cos]
  have hev : Even ((m : ℤ) + m') ↔ Even ((m : ℤ) - m') := by simp only [Int.even_iff]; omega
  by_cases hme : Even ((m : ℤ) - m') <;> [simp only [hme, hev.mpr hme, ↓reduceIte, sub_self];
    (simp only [hme, mt hev.mp hme, ↓reduceIte]; push_cast; ring)]

/-- Factor-of-$2$ discrepancy between $\hat{\mathcal{I}}^2/\mathcal{J}$ and
$\hat{\mathcal{I}}^2/(2\mathcal{J})$ (with $1/(2\mathcal{J}) = T_0$ for $p=1, q=0$), which
shifts the $1\!:\!0$ resonance width between $\sqrt{\epsilon}\bar{n}$ and
$\sqrt{2\epsilon}\bar{n}$. -/
theorem one_zero_kinetic_discrepancy (sys : TwoParticleSystem) (m nbar : ℕ)
    (hm : 0 < m) (hn : 0 < nbar) (θ : ℝ) :
    let invJ : ℝ := 2 * sys.energyScale / sys.hbar ^ 2
    let invTwoJ : ℝ := sys.energyScale / sys.hbar ^ 2
    invJ * (-sys.hbar ^ 2 * iteratedDeriv 2 (oddSineMode m) θ) =
      (2 * sys.energyScale * (m : ℝ) ^ 2) * oddSineMode m θ ∧
    invTwoJ * (-sys.hbar ^ 2 * iteratedDeriv 2 (oddSineMode m) θ) =
      (sys.energyScale * (m : ℝ) ^ 2) * oddSineMode m θ ∧
    sys.unperturbedEnergy m nbar - rayEnergy sys 1 0 nbar = sys.energyScale * (m : ℝ) ^ 2 ∧
    2 * sys.energyScale * (m : ℝ) ^ 2 ≠ sys.energyScale * (m : ℝ) ^ 2 ∧
    (∀ w : ℝ, 0 ≤ w →
      (2 * sys.energyScale * w ^ 2 = sys.massDefect * (2 * sys.energyScale * (nbar : ℝ) ^ 2) ↔
        w = Real.sqrt sys.massDefect * (nbar : ℝ))) ∧
    Real.sqrt sys.massDefect * (nbar : ℝ) ≠
      Real.sqrt sys.massDefect * Real.sqrt 2 * (nbar : ℝ) := by
  dsimp only; have hh := sys.hbar_pos.ne'; have hT := sys.energyScale_pos
  have hn_pos : (0 : ℝ) < nbar := Nat.cast_pos.mpr hn; have heps := sys.massDefect_mem_Ioo.1
  have h12 : (1 : ℝ) < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
  refine ⟨by rw [oddSineMode_eigen]; field_simp, by rw [oddSineMode_eigen]; field_simp,
    by rw [sys.unperturbedEnergy_def, rayEnergy_def]; norm_num; ring,
    by nlinarith [sq_pos_of_pos (Nat.cast_pos.mpr hm : (0 : ℝ) < m)], fun w hw ↦ ?_,
    fun h ↦ by nlinarith [mul_pos (Real.sqrt_pos.mpr heps) hn_pos]⟩
  have hsq_eq := sq_eq_sq₀ hw (mul_nonneg (Real.sqrt_nonneg sys.massDefect) hn_pos.le)
  rw [mul_pow, Real.sq_sqrt heps.le] at hsq_eq; exact ⟨fun h ↦ hsq_eq.mp (mul_left_cancel₀
    (by positivity : 2 * sys.energyScale ≠ 0) (by linarith)), fun h ↦ by rw [hsq_eq.mpr h]; ring⟩

/-! ### 5. Quantum Resonance Width `m_max` -/

/-- Total oscillation span $|\mathcal{V}(\pm\pi) - \mathcal{V}(0)| = 2|V_0|$. -/
noncomputable def sawPotentialSpan (V₀ : ℝ) : ℝ := 2 * |V₀|

/-- Definitional formula for `sawPotentialSpan`. -/
lemma sawPotentialSpan_def (V₀ : ℝ) : sawPotentialSpan V₀ = 2 * |V₀| := by rfl

/-- Evaluation of the sawtooth potential span at $\theta = \pm\pi$ and $\theta = 0$. -/
theorem sawPotentialSpan_eq (V₀ : ℝ) :
    |sawPotential V₀ π - sawPotential V₀ 0| = sawPotentialSpan V₀ ∧
      |sawPotential V₀ (-π) - sawPotential V₀ 0| = sawPotentialSpan V₀ := by
  simp [sawPotential_def, sawPotentialSpan_def, abs_of_pos Real.pi_pos,
    mul_div_cancel_right₀ _ Real.pi_ne_zero, show -(V₀ * (1 - 2)) + V₀ = 2 * V₀ by ring, abs_mul]

/-- Quantum resonance half-width $m_{\max} = \sqrt{2\epsilon}\bar{n}/(p^2+q^2)$. -/
noncomputable def quantumResonanceWidth (sys : TwoParticleSystem) (p q : ℤ) (nbar : ℝ) : ℝ :=
  Real.sqrt sys.massDefect * Real.sqrt 2 / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * nbar

/-- Definitional formula for `quantumResonanceWidth`. -/
lemma quantumResonanceWidth_def (sys : TwoParticleSystem) (p q : ℤ) (nbar : ℝ) :
    quantumResonanceWidth sys p q nbar =
      Real.sqrt sys.massDefect * Real.sqrt 2 / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * nbar := by rfl

/-- Exact energy-balance equation defining $m_{\max}$:
$T_0 (p^2+q^2) m_{\max}^2 = \epsilon \cdot 2 T_0 \bar{n}^2 / (p^2+q^2)$. -/
theorem quantumResonanceWidth_energy_balance (sys : TwoParticleSystem) {p q : ℤ}
    (hpq : p ^ 2 + q ^ 2 ≠ 0) (nbar : ℝ) :
    sys.energyScale * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * (quantumResonanceWidth sys p q nbar) ^ 2 =
      sys.massDefect * (2 * sys.energyScale * nbar ^ 2 / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) := by
  have hden : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hpq
  rw [quantumResonanceWidth_def, mul_pow, div_pow, mul_pow,
    Real.sq_sqrt sys.massDefect_mem_Ioo.1.le, Real.sq_sqrt zero_le_two]; field_simp

/-- Validity threshold: $m_{\max} < \bar{n} / \sqrt{p^2+q^2} \iff 2\epsilon < p^2+q^2$. -/
theorem quantumResonanceWidth_validity_iff (sys : TwoParticleSystem) {p q : ℤ}
    (hpq : p ^ 2 + q ^ 2 ≠ 0) {nbar : ℝ} (hnbar : 0 < nbar) :
    quantumResonanceWidth sys p q nbar < nbar / Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) ↔
      2 * sys.massDefect < (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by
  have hd_pos : (0 : ℝ) < (p : ℝ) ^ 2 + q ^ 2 :=
    by exact_mod_cast lt_of_le_of_ne (by positivity) hpq.symm
  have hs_pos : 0 < Real.sqrt ((p : ℝ) ^ 2 + q ^ 2) := Real.sqrt_pos.mpr hd_pos
  have hsq : Real.sqrt ((p : ℝ) ^ 2 + q ^ 2) ^ 2 = (p : ℝ) ^ 2 + q ^ 2 := Real.sq_sqrt hd_pos.le
  rw [quantumResonanceWidth_def, ← Real.sqrt_mul sys.massDefect_mem_Ioo.1.le,
    mul_comm sys.massDefect 2, div_mul_eq_mul_div, div_lt_div_iff₀ hd_pos hs_pos,
    ← Real.sqrt_lt_sqrt_iff (mul_nonneg two_pos.le sys.massDefect_mem_Ioo.1.le)]
  constructor <;> intro h <;>
    nlinarith [mul_pos hnbar hs_pos, Real.sqrt_nonneg (2 * sys.massDefect)]

/-- Unconditional validity $m_{\max} < \bar{n}/\sqrt{p^2+q^2}$ when $p^2 + q^2 \ge 2$. -/
theorem quantumResonanceWidth_lt_of_two_le (sys : TwoParticleSystem) {p q : ℤ}
    (hpq : 2 ≤ p ^ 2 + q ^ 2) {nbar : ℝ} (hnbar : 0 < nbar) :
    quantumResonanceWidth sys p q nbar < nbar / Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
  rw [quantumResonanceWidth_validity_iff sys (by omega) hnbar]
  linarith [sys.massDefect_mem_Ioo.2, show (2 : ℝ) ≤ (p : ℝ) ^ 2 + q ^ 2 by exact_mod_cast hpq]

/-- For the $1\!:\!0$ resonance, $m_{\max} < \bar{n}$ holds if and only if $M_2 < 3 M_1$. -/
theorem quantumResonanceWidth_one_zero_lt_iff (sys : TwoParticleSystem)
    {nbar : ℝ} (hnbar : 0 < nbar) :
    quantumResonanceWidth sys 1 0 nbar < nbar ↔ sys.mass2 < 3 * sys.mass1 := by
  have hv := quantumResonanceWidth_validity_iff sys (by norm_num : (1 : ℤ) ^ 2 + 0 ^ 2 ≠ 0) hnbar
  norm_num at hv; rw [hv, sys.massDefect_def, ← mul_div_assoc,
    div_lt_one (add_pos sys.mass1_pos sys.mass2_pos)]; constructor <;> intro h <;> linarith

end Papers.arxiv_2104_12193
