module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Akrout, Volodymyr Shyianov, Faouzi
   Bellili, Amine Mezghani, Robert W. Heath, "Achievable Rate of Near-Field Communications Based
   on Physically Consistent Models", arXiv:2111.08928 (v2), https://arxiv.org/abs/2111.08928.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08928.ChuAntennaCircuit
public import Papers.arxiv_2111_08928.ChuHertzEquivalence

/-!
# Near-Field and Far-Field Mutual Impedances of Chu and Hertz Antennas

This module formalizes Section IV.A–B (Result 2) and Appendices B and C of
*Achievable Rate of Near-Field Communications Based on Physically Consistent Models*
(`arXiv:2111.08928v2`) under standard Lean axioms.

We formalize the induced electromotive force (EMF) derivation of the near-field mutual impedance
between arbitrarily oriented coplanar Hertz dipoles, the Chu--Hertz current--resistance
invariance (Result 2) and Chu near-field mutual impedance, and the far-field Chu mutual
impedance derived from Friis' transmission equation via parallel RL current division.

## Main declarations

- `Papers.arxiv_2111_08928.nearFieldAngularFactor`,
  `Papers.arxiv_2111_08928.inducedOpenCircuitVoltage`,
  `Papers.arxiv_2111_08928.hertzInducedOpenCircuitVoltage`,
  `Papers.arxiv_2111_08928.inducedOpenCircuitVoltage_hertz_uniform`,
  `Papers.arxiv_2111_08928.hertzMutualImpedanceFromLength`,
  `Papers.arxiv_2111_08928.hertzMutualImpedanceFromLengthRepaired`,
  `Papers.arxiv_2111_08928.hertzNearFieldMutualImpedance`,
  `Papers.arxiv_2111_08928.chuNearFieldMutualImpedance`,
  `Papers.arxiv_2111_08928.chuNearFieldImpedanceMatrix`: near-field angular coupling factor,
  induced-EMF open-circuit voltage integral and uniform Hertz dipole evaluation, near-field
  mutual impedances of Hertz and Chu antennas, and the reciprocal two-port Chu near-field SISO
  impedance matrix (`isSymm_chuNearFieldImpedanceMatrix`,
  `chuNearFieldImpedanceMatrix_diag_eq_iff`).
- `Papers.arxiv_2111_08928.norm_sq_chuModeCurrent_mul_re_chuImpedance`,
  `Papers.arxiv_2111_08928.chu_hertz_current_resistance_invariance`,
  `Papers.arxiv_2111_08928.result2_from_reaction_and_current_resistance_invariance`,
  `Papers.arxiv_2111_08928.result2_chu_hertz_reaction_mutual_impedance_equiv`,
  `Papers.arxiv_2111_08928.eq_chuNearFieldMutualImpedance_iff_normalized_eq`,
  `Papers.arxiv_2111_08928.chuNearFieldMutualImpedance_from_reaction`,
  `Papers.arxiv_2111_08928.result2_chu_hertz_mutual_impedance_equiv`: equality of the
  radiation-resistance-normalized mutual impedances of Hertz dipoles and Chu antennas, its
  derivation from `chuModeCurrent`, `re_chuImpedance`, and the induced-EMF reaction integral, and
  the resulting deduction of `chuNearFieldMutualImpedance`.
- `Papers.arxiv_2111_08928.chuNearFieldMutualImpedanceLiteralTimes`,
  `Papers.arxiv_2111_08928.chuNearFieldMutualImpedanceLiteralTimes_colinear_eq_zero`,
  `Papers.arxiv_2111_08928.chuNearFieldMutualImpedanceLiteralTimes_parallel_eq_zero`:
  counterexample analysis of the literal `\times` expression in Eq. (17).
- `Papers.arxiv_2111_08928.chuCurrentDividerFactor`,
  `Papers.arxiv_2111_08928.chuParallelLRImpedance_div_R_eq_chuResistorCurrent`,
  `Papers.arxiv_2111_08928.chuReceiveParallelImpedance`,
  `Papers.arxiv_2111_08928.chuParallelLRImpedance_eq_chuReceiveParallelImpedance`,
  `Papers.arxiv_2111_08928.friisCurrentRatio`,
  `Papers.arxiv_2111_08928.chuFarFieldMutualImpedance`,
  `Papers.arxiv_2111_08928.chuFarFieldOpenCircuitVoltage_div_current`,
  `Papers.arxiv_2111_08928.chuFarFieldImpedanceMatrix`: far-field Chu mutual impedance
  components derived from `chuInductorImpedance` and `chuParallelLRImpedance`, Friis
  current-transfer open-circuit voltage derivation, far-field distance attenuation
  (`tendsto_norm_chuFarFieldMutualImpedance_atTop`), and unilateral two-port Chu far-field SISO
  impedance matrix (`not_isSymm_and_not_isDiag_chuFarFieldImpedanceMatrix`).

## Source correspondence

- Section III.B (``, Figs. 4–5, lines 442–463), Section IV.A.1–2,
  Eq. (13) (``), Result 2 (``),
  Eqs. (15a)–(17), Fig. 6 (``), and Appendix B
  (``, Eqs. (40a)–(54), lines 478–549, 1025–1174):
  `nearFieldAngularFactor`, `nearFieldAngularFactor_comm`, `inducedOpenCircuitVoltage`,
  `hertzInducedOpenCircuitVoltage`, `inducedOpenCircuitVoltage_hertz_uniform`,
  `hertzMutualImpedanceFromLength`, `hertzMutualImpedanceFromLengthRepaired`,
  `hertzInducedOpenCircuitVoltage_eq`, `hertzInducedOpenCircuitVoltage_div_current_eq_repaired`,
  `hertzNearFieldMutualImpedance`,
  `hertzMutualImpedanceFromLength_eq_hertzNearFieldMutualImpedance`,
  `hertzNearFieldMutualImpedance_reciprocity`, `chuNormalizedCurrent`,
  `norm_sq_chuNormalizedCurrent`, `norm_sq_chuModeCurrent_mul_re_chuImpedance`,
  `chu_hertz_current_resistance_invariance`,
  `result2_from_reaction_and_current_resistance_invariance`,
  `result2_chu_hertz_reaction_mutual_impedance_equiv`, `chuNearFieldMutualImpedance`,
  `chuNearFieldMutualImpedance_reciprocity`,
  `eq_chuNearFieldMutualImpedance_iff_normalized_eq`,
  `chuNearFieldMutualImpedance_from_reaction`, `result2_chu_hertz_mutual_impedance_equiv`,
  `chuNearFieldImpedanceMatrix`, `isSymm_chuNearFieldImpedanceMatrix`,
  `chuNearFieldImpedanceMatrix_diag_eq_iff`.
- Section III.B (lines 454–463), Section IV.B, Eqs. (18)–(20), Section VI.C (line 896), and
  Appendix C (``, Eqs. (55)–(58), lines 550–565, 1175–1200):
  `chuCurrentDividerFactor`, `chuResistorCurrent`, `chuCurrentDivider_from_parallelRL`,
  `chuParallelLRImpedance_div_R_eq_chuResistorCurrent`, `chuReceiveParallelImpedance`,
  `chuReceiveParallelImpedance_from_parallelRL`,
  `chuParallelLRImpedance_eq_chuReceiveParallelImpedance`, `friisCurrentRatio`,
  `friis_current_magnitude_sq`, `chuFarFieldMutualImpedance`,
  `chuFarFieldOpenCircuitVoltage_div_current`, `chuFarFieldMutualImpedance_ne_zero`,
  `tendsto_norm_chuFarFieldMutualImpedance_atTop`, `chuFarFieldImpedanceMatrix`,
  `not_isSymm_and_not_isDiag_chuFarFieldImpedanceMatrix`.

## Formalization Notes

- In Section IV.A.2, Eq. (17) (``, lines 541–546),
  the line break inside the angular bracket displays `\times \cos(\gamma)\cos(\beta)(...)` instead
  of `+ \cos(\gamma)\cos(\beta)(...)` as in Eq. (16)
  (``) and Appendix B Eqs. (41)–(43). Under the
  literal product (`chuNearFieldMutualImpedanceLiteralTimes`), the near-field mutual impedance
  vanishes identically in both the colinear configuration $(\beta, \gamma) = (0, \pi)$
  (`chuNearFieldMutualImpedanceLiteralTimes_colinear_eq_zero`) and the parallel configuration
  $(\beta, \gamma) = (\pi/2, 3\pi/2)$
  (`chuNearFieldMutualImpedanceLiteralTimes_parallel_eq_zero`), whereas the sum form
  (`chuNearFieldMutualImpedance`) is strictly nonzero in both configurations
  (`chuNearFieldMutualImpedance_colinear_ne_zero`, `chuNearFieldMutualImpedance_parallel_ne_zero`).
- In Appendix B.1, Eqs. (41)–(43) (lines 1045–1068) and Eqs. (16)–(17), expanding the induced
  open-circuit voltage $V_{\mathrm{TR,oc}}$ using $\frac{1}{j k_0 d} = -\frac{j}{k_0 d}$ produces
  the opposite overall sign from the printed $Z_{\mathrm{RT}}$ formula
  (`hertzInducedOpenCircuitVoltage_div_current_ne_literal`,
  `hertzInducedOpenCircuitVoltage_div_current_eq_repaired`); in Appendix B.2, Eq. (44)
  (``, line 1109) omits the factor $1/\sqrt{R}$ from Eq. (3b)
  (`norm_sq_chuNormalizedCurrent_mul_re_chuImpedance_ne`,
  `norm_sq_chuModeCurrent_mul_re_chuImpedance`).
-/

public section

namespace Papers.arxiv_2111_08928

open Real

/-! ### Appendix B & Result 2: Induced EMF and Near-Field Mutual Impedances -/

/-- Near-field angular and radial dipole coupling factor
$\left[\frac{1}{2}\sin\beta\sin\gamma\left(\frac{1}{j k_0 d} + \frac{1}{(j k_0 d)^2} +
\frac{1}{(j k_0 d)^3}\right) + \cos\gamma\cos\beta\left(\frac{1}{(j k_0 d)^2} +
\frac{1}{(j k_0 d)^3}\right)\right] e^{-j k_0 d}$. -/
noncomputable def nearFieldAngularFactor (k₀ d β γ : ℝ) : ℂ :=
  ((1 / 2 : ℂ) * (Real.sin β : ℂ) * (Real.sin γ : ℂ) *
      (1 / (Complex.I * (k₀ * d)) + 1 / (Complex.I * (k₀ * d)) ^ 2 +
        1 / (Complex.I * (k₀ * d)) ^ 3) +
    (Real.cos γ : ℂ) * (Real.cos β : ℂ) *
      (1 / (Complex.I * (k₀ * d)) ^ 2 + 1 / (Complex.I * (k₀ * d)) ^ 3)) *
    Complex.exp (-Complex.I * (k₀ * d))

/-- Unfolding lemma for `nearFieldAngularFactor`. -/
theorem nearFieldAngularFactor_def (k₀ d β γ : ℝ) :
    nearFieldAngularFactor k₀ d β γ =
      ((1 / 2 : ℂ) * (Real.sin β : ℂ) * (Real.sin γ : ℂ) *
          (1 / (Complex.I * (k₀ * d)) + 1 / (Complex.I * (k₀ * d)) ^ 2 +
            1 / (Complex.I * (k₀ * d)) ^ 3) +
        (Real.cos γ : ℂ) * (Real.cos β : ℂ) *
          (1 / (Complex.I * (k₀ * d)) ^ 2 + 1 / (Complex.I * (k₀ * d)) ^ 3)) *
        Complex.exp (-Complex.I * (k₀ * d)) := by rfl

/-- Lorentz reciprocity symmetry of `nearFieldAngularFactor` with respect to $(\beta, \gamma)$. -/
theorem nearFieldAngularFactor_comm (k₀ d β γ : ℝ) :
    nearFieldAngularFactor k₀ d β γ = nearFieldAngularFactor k₀ d γ β := by
  unfold nearFieldAngularFactor; ring

/-- Induced open-circuit voltage $V_{\mathrm{oc}} = -\frac{1}{I_0} \int_a^b E_{\mathrm{in}}(\ell)
I(\ell) \, \mathrm{d}\ell$ at the terminals of a linear receive antenna over $[a, b]$ under
incident electric field $E_{\mathrm{in}}$ and transmit current distribution $I$ with input port
current $I_0$. -/
noncomputable def inducedOpenCircuitVoltage
    (I₀ : ℂ) (a b : ℝ) (E_in I_dist : ℝ → ℂ) : ℂ :=
  -(1 / I₀) * ∫ l in a..b, E_in l * I_dist l

/-- Unfolding lemma for `inducedOpenCircuitVoltage`. -/
theorem inducedOpenCircuitVoltage_def
    (I₀ : ℂ) (a b : ℝ) (E_in I_dist : ℝ → ℂ) :
    inducedOpenCircuitVoltage I₀ a b E_in I_dist =
      -(1 / I₀) * ∫ l in a..b, E_in l * I_dist l := by rfl

/-- Open-circuit voltage $V_{\mathrm{TR,oc}} = -dl_{\mathrm{R}}\,[E_r(d,\beta)\cos\gamma +
E_\theta(d,\beta)\sin\gamma]$ induced on an open-circuited receive Hertz dipole of length
$dl_{\mathrm{R}}$ by a transmit Hertz dipole of length $dl_{\mathrm{T}}$ carrying current
$I_{0,\mathrm{T}}$. -/
noncomputable def hertzInducedOpenCircuitVoltage (η₀ k₀ dl_T dl_R d β γ : ℝ) (I₀_T : ℂ) : ℂ :=
  -(dl_R : ℂ) *
    (hertzElectricRadial η₀ k₀ dl_T d β I₀_T * (Real.cos γ : ℂ) +
      hertzElectricTheta η₀ k₀ dl_T d β I₀_T * (Real.sin γ : ℂ))

/-- Unfolding lemma for `hertzInducedOpenCircuitVoltage`. -/
theorem hertzInducedOpenCircuitVoltage_def (η₀ k₀ dl_T dl_R d β γ : ℝ) (I₀_T : ℂ) :
    hertzInducedOpenCircuitVoltage η₀ k₀ dl_T dl_R d β γ I₀_T =
      -(dl_R : ℂ) *
        (hertzElectricRadial η₀ k₀ dl_T d β I₀_T * (Real.cos γ : ℂ) +
          hertzElectricTheta η₀ k₀ dl_T d β I₀_T * (Real.sin γ : ℂ)) := by rfl

/-- For a uniform current distribution $I(\ell) = I_{0,\mathrm{R}} \neq 0$ and spatially constant
tangential electric field $E_r(d,\beta)\cos\gamma + E_\theta(d,\beta)\sin\gamma$ over the receive
Hertz dipole segment $[0, dl_{\mathrm{R}}]$, the induced-EMF integral `inducedOpenCircuitVoltage`
evaluates to `hertzInducedOpenCircuitVoltage`. -/
theorem inducedOpenCircuitVoltage_hertz_uniform {I₀_R : ℂ} (hI₀ : I₀_R ≠ 0)
    (η₀ k₀ dl_T dl_R d β γ : ℝ) (I₀_T : ℂ) :
    inducedOpenCircuitVoltage I₀_R 0 dl_R
        (fun _ ↦ hertzElectricRadial η₀ k₀ dl_T d β I₀_T * (Real.cos γ : ℂ) +
          hertzElectricTheta η₀ k₀ dl_T d β I₀_T * (Real.sin γ : ℂ))
        (fun _ ↦ I₀_R) =
      hertzInducedOpenCircuitVoltage η₀ k₀ dl_T dl_R d β γ I₀_T := by
  rw [inducedOpenCircuitVoltage_def, hertzInducedOpenCircuitVoltage_def,
    intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  field_simp [hI₀]

/-- Near-field mutual impedance between two Hertz dipoles of lengths $dl_{\mathrm{T}}$ and
$dl_{\mathrm{R}}$ separated by distance $d$ at orientation angles $(\beta, \gamma)$. -/
noncomputable def hertzMutualImpedanceFromLength (η₀ k₀ dl_T dl_R d β γ : ℝ) : ℂ :=
  -((η₀ * dl_T * dl_R * k₀ ^ 2 / (2 * Real.pi) : ℝ) : ℂ) *
    nearFieldAngularFactor k₀ d β γ

/-- Unfolding lemma for `hertzMutualImpedanceFromLength`. -/
theorem hertzMutualImpedanceFromLength_def (η₀ k₀ dl_T dl_R d β γ : ℝ) :
    hertzMutualImpedanceFromLength η₀ k₀ dl_T dl_R d β γ =
      -((η₀ * dl_T * dl_R * k₀ ^ 2 / (2 * Real.pi) : ℝ) : ℂ) *
        nearFieldAngularFactor k₀ d β γ := by rfl

/-- Expansion of the induced open-circuit voltage on the receive Hertz dipole into the near-field
mutual impedance formula (accounting for the identity
$\frac{1}{k_0 d}\left(\frac{1}{k_0 d} + \frac{1}{j(k_0 d)^2}\right) =
-\left(\frac{1}{(j k_0 d)^2} + \frac{1}{(j k_0 d)^3}\right)$). -/
theorem hertzInducedOpenCircuitVoltage_eq {k₀ d : ℝ} (hk₀ : k₀ ≠ 0) (hd : d ≠ 0)
    (η₀ dl_T dl_R β γ : ℝ) (I₀_T : ℂ) :
    hertzInducedOpenCircuitVoltage η₀ k₀ dl_T dl_R d β γ I₀_T =
      -I₀_T * hertzMutualImpedanceFromLength η₀ k₀ dl_T dl_R d β γ := by
  rw [hertzInducedOpenCircuitVoltage_def, hertzMutualImpedanceFromLength_def,
    hertzElectricRadial_def, hertzElectricTheta_def, nearFieldAngularFactor_def]
  have hk_mul_d : (k₀ : ℂ) * (d : ℂ) = ((k₀ * d : ℝ) : ℂ) := by push_cast; rfl
  rw [hk_mul_d]
  set x : ℝ := k₀ * d
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hk₀ hd)
  have hk₀c : (k₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk₀
  have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    rw [show (Complex.I : ℂ) ^ 3 = (Complex.I : ℂ) ^ 2 * Complex.I by ring, Complex.I_sq]; ring
  have hrad :
      (1 / (x : ℂ) + 1 / (Complex.I * (x : ℂ) ^ 2)) / (x : ℂ) =
        -(1 / (Complex.I * (x : ℂ)) ^ 2 + 1 / (Complex.I * (x : ℂ)) ^ 3) := by
    simp only [mul_pow, hI2, hI3]; field_simp [hxc, hI]; ring
  have htheta :
      Complex.I * (1 + 1 / (Complex.I * (x : ℂ)) - 1 / (x : ℂ) ^ 2) / (x : ℂ) =
        -(1 / (Complex.I * (x : ℂ)) + 1 / (Complex.I * (x : ℂ)) ^ 2 +
          1 / (Complex.I * (x : ℂ)) ^ 3) := by
    simp only [mul_pow, hI2, hI3]; field_simp [hxc, hI]; ring_nf; simp only [Complex.I_sq]; ring
  have hxd : (x : ℂ) = (k₀ : ℂ) * (d : ℂ) := hk_mul_d.symm
  have hrad_term :
      (k₀ : ℂ) * (η₀ : ℂ) * (I₀_T * (dl_T : ℂ) / (2 * (Real.pi : ℂ))) *
          (Real.cos β : ℂ) * (Complex.exp (-Complex.I * (x : ℂ)) / (d : ℂ)) *
          (1 / (x : ℂ) + 1 / (Complex.I * (x : ℂ) ^ 2)) =
        -((k₀ : ℂ) ^ 2 * (η₀ : ℂ) * (I₀_T * (dl_T : ℂ) / (2 * (Real.pi : ℂ))) *
          (Real.cos β : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) *
          (1 / (Complex.I * (x : ℂ)) ^ 2 + 1 / (Complex.I * (x : ℂ)) ^ 3)) := by
    calc
      (k₀ : ℂ) * (η₀ : ℂ) * (I₀_T * (dl_T : ℂ) / (2 * (Real.pi : ℂ))) *
          (Real.cos β : ℂ) * (Complex.exp (-Complex.I * (x : ℂ)) / (d : ℂ)) *
          (1 / (x : ℂ) + 1 / (Complex.I * (x : ℂ) ^ 2))
        = (k₀ : ℂ) ^ 2 * (η₀ : ℂ) * (I₀_T * (dl_T : ℂ) / (2 * (Real.pi : ℂ))) *
            (Real.cos β : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) *
            ((1 / (x : ℂ) + 1 / (Complex.I * (x : ℂ) ^ 2)) / (x : ℂ)) := by
            rw [hxd]; field_simp [hk₀c, hdc, hpi]
      _ = -((k₀ : ℂ) ^ 2 * (η₀ : ℂ) * (I₀_T * (dl_T : ℂ) / (2 * (Real.pi : ℂ))) *
            (Real.cos β : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) *
            (1 / (Complex.I * (x : ℂ)) ^ 2 + 1 / (Complex.I * (x : ℂ)) ^ 3)) := by
            rw [hrad]; ring
  have htheta_term :
      Complex.I * (k₀ : ℂ) * (η₀ : ℂ) * (I₀_T * (dl_T : ℂ) / (4 * (Real.pi : ℂ))) *
          (Real.sin β : ℂ) * (Complex.exp (-Complex.I * (x : ℂ)) / (d : ℂ)) *
          (1 + 1 / (Complex.I * (x : ℂ)) - 1 / (x : ℂ) ^ 2) =
        -((k₀ : ℂ) ^ 2 * (η₀ : ℂ) * (I₀_T * (dl_T : ℂ) / (2 * (Real.pi : ℂ))) *
          ((1 / 2 : ℂ) * (Real.sin β : ℂ)) * Complex.exp (-Complex.I * (x : ℂ)) *
          (1 / (Complex.I * (x : ℂ)) + 1 / (Complex.I * (x : ℂ)) ^ 2 +
            1 / (Complex.I * (x : ℂ)) ^ 3)) := by
    calc
      Complex.I * (k₀ : ℂ) * (η₀ : ℂ) * (I₀_T * (dl_T : ℂ) / (4 * (Real.pi : ℂ))) *
          (Real.sin β : ℂ) * (Complex.exp (-Complex.I * (x : ℂ)) / (d : ℂ)) *
          (1 + 1 / (Complex.I * (x : ℂ)) - 1 / (x : ℂ) ^ 2)
        = (k₀ : ℂ) ^ 2 * (η₀ : ℂ) * (I₀_T * (dl_T : ℂ) / (2 * (Real.pi : ℂ))) *
            ((1 / 2 : ℂ) * (Real.sin β : ℂ)) * Complex.exp (-Complex.I * (x : ℂ)) *
            (Complex.I * (1 + 1 / (Complex.I * (x : ℂ)) - 1 / (x : ℂ) ^ 2) / (x : ℂ)) := by
            rw [hxd]; field_simp [hk₀c, hdc, hpi]; ring
      _ = -((k₀ : ℂ) ^ 2 * (η₀ : ℂ) * (I₀_T * (dl_T : ℂ) / (2 * (Real.pi : ℂ))) *
            ((1 / 2 : ℂ) * (Real.sin β : ℂ)) * Complex.exp (-Complex.I * (x : ℂ)) *
            (1 / (Complex.I * (x : ℂ)) + 1 / (Complex.I * (x : ℂ)) ^ 2 +
              1 / (Complex.I * (x : ℂ)) ^ 3)) := by
            rw [htheta]; ring
  rw [hrad_term, htheta_term]
  have hcast :
      ((η₀ * dl_T * dl_R * k₀ ^ 2 / (2 * Real.pi) : ℝ) : ℂ) =
        (η₀ : ℂ) * (dl_T : ℂ) * (dl_R : ℂ) * (k₀ : ℂ) ^ 2 / (2 * (Real.pi : ℂ)) := by
    push_cast; rfl
  rw [hcast]; ring

/-- Sign-repaired near-field mutual impedance
$Z_{\mathrm{RT}}^{\mathrm{Hertz,rep}} = -Z_{\mathrm{RT}}^{\mathrm{Hertz}}$ between two Hertz
dipoles of lengths $dl_{\mathrm{T}}$ and $dl_{\mathrm{R}}$ matching the open-circuit voltage
ratio $V_{\mathrm{TR,oc}} / I_{0,\mathrm{T}}$. -/
noncomputable def hertzMutualImpedanceFromLengthRepaired (η₀ k₀ dl_T dl_R d β γ : ℝ) : ℂ :=
  -hertzMutualImpedanceFromLength η₀ k₀ dl_T dl_R d β γ

/-- Unfolding lemma for `hertzMutualImpedanceFromLengthRepaired`. -/
theorem hertzMutualImpedanceFromLengthRepaired_def (η₀ k₀ dl_T dl_R d β γ : ℝ) :
    hertzMutualImpedanceFromLengthRepaired η₀ k₀ dl_T dl_R d β γ =
      -hertzMutualImpedanceFromLength η₀ k₀ dl_T dl_R d β γ := by rfl

/-- Dividing the induced open-circuit voltage `hertzInducedOpenCircuitVoltage` by a nonzero
transmit current $I_{0,\mathrm{T}}$ yields `hertzMutualImpedanceFromLengthRepaired`. -/
theorem hertzInducedOpenCircuitVoltage_div_current_eq_repaired
    {k₀ d : ℝ} (hk₀ : k₀ ≠ 0) (hd : d ≠ 0) (η₀ dl_T dl_R β γ : ℝ) {I₀_T : ℂ}
    (hI₀ : I₀_T ≠ 0) :
    hertzInducedOpenCircuitVoltage η₀ k₀ dl_T dl_R d β γ I₀_T / I₀_T =
      hertzMutualImpedanceFromLengthRepaired η₀ k₀ dl_T dl_R d β γ := by
  rw [hertzInducedOpenCircuitVoltage_eq hk₀ hd, hertzMutualImpedanceFromLengthRepaired_def]
  calc
    -I₀_T * hertzMutualImpedanceFromLength η₀ k₀ dl_T dl_R d β γ / I₀_T
      = -hertzMutualImpedanceFromLength η₀ k₀ dl_T dl_R d β γ * I₀_T / I₀_T := by ring
    _ = -hertzMutualImpedanceFromLength η₀ k₀ dl_T dl_R d β γ := mul_div_cancel_right₀ _ hI₀

/-- Near-field mutual impedance $Z_{\mathrm{RT}}^{\mathrm{Hertz}} =
Z_{\mathrm{TR}}^{\mathrm{Hertz}}$ between two Hertz dipoles expressed in terms of their radiation
resistances $R_{\mathrm{Hertz,T}}$ and $R_{\mathrm{Hertz,R}}$. -/
noncomputable def hertzNearFieldMutualImpedance
    (k₀ c f R_HertzT R_HertzR d β γ : ℝ) : ℂ :=
  -((3 * k₀ ^ 2 * c ^ 2 / (4 * Real.pi ^ 2 * f ^ 2) *
      Real.sqrt (R_HertzT * R_HertzR) : ℝ) : ℂ) *
    nearFieldAngularFactor k₀ d β γ

/-- Unfolding lemma for `hertzNearFieldMutualImpedance`. -/
theorem hertzNearFieldMutualImpedance_def (k₀ c f R_HertzT R_HertzR d β γ : ℝ) :
    hertzNearFieldMutualImpedance k₀ c f R_HertzT R_HertzR d β γ =
      -((3 * k₀ ^ 2 * c ^ 2 / (4 * Real.pi ^ 2 * f ^ 2) *
          Real.sqrt (R_HertzT * R_HertzR) : ℝ) : ℂ) *
        nearFieldAngularFactor k₀ d β γ := by rfl

/-- Substituting the Hertz dipole radiation resistances
$R_{\mathrm{Hertz,T}} = \frac{2\pi}{3}\eta_0 \frac{dl_{\mathrm{T}}^2}{(c/f)^2}$ and
$R_{\mathrm{Hertz,R}} = \frac{2\pi}{3}\eta_0 \frac{dl_{\mathrm{R}}^2}{(c/f)^2}$ into
`hertzNearFieldMutualImpedance` recovers `hertzMutualImpedanceFromLength`. -/
theorem hertzMutualImpedanceFromLength_eq_hertzNearFieldMutualImpedance
    {η₀ dl_T dl_R c f : ℝ} (hη₀ : 0 < η₀) (hdl_T : 0 ≤ dl_T) (hdl_R : 0 ≤ dl_R)
    (hc : 0 < c) (hf : 0 < f) (k₀ d β γ : ℝ) :
    hertzMutualImpedanceFromLength η₀ k₀ dl_T dl_R d β γ =
      hertzNearFieldMutualImpedance k₀ c f
        (hertzRadiationResistance η₀ dl_T (c / f))
        (hertzRadiationResistance η₀ dl_R (c / f)) d β γ := by
  rw [hertzMutualImpedanceFromLength_def, hertzNearFieldMutualImpedance_def,
    hertzRadiationResistance_def, hertzRadiationResistance_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnonneg : 0 ≤ 2 * Real.pi / 3 * η₀ * dl_T * dl_R * f ^ 2 / c ^ 2 := by positivity
  have hprod :
      (2 * Real.pi / 3 * η₀ * (dl_T ^ 2 / (c / f) ^ 2)) *
        (2 * Real.pi / 3 * η₀ * (dl_R ^ 2 / (c / f) ^ 2)) =
      (2 * Real.pi / 3 * η₀ * dl_T * dl_R * f ^ 2 / c ^ 2) ^ 2 := by
    field_simp [hc.ne', hf.ne']
  rw [hprod, Real.sqrt_sq hnonneg]
  congr 2; push_cast; field_simp [hpi.ne', hc.ne', hf.ne']; ring

/-- Lorentz reciprocity for the near-field mutual impedance of two Hertz dipoles:
swapping the transmit and receive radiation resistances and angles $(\beta, \gamma)$ leaves
`hertzNearFieldMutualImpedance` invariant. -/
theorem hertzNearFieldMutualImpedance_reciprocity
    (k₀ c f R_HertzT R_HertzR d β γ : ℝ) :
    hertzNearFieldMutualImpedance k₀ c f R_HertzT R_HertzR d β γ =
      hertzNearFieldMutualImpedance k₀ c f R_HertzR R_HertzT d γ β := by
  unfold hertzNearFieldMutualImpedance
  rw [mul_comm R_HertzT R_HertzR, nearFieldAngularFactor_comm]

/-- Normalized Chu electric antenna current
$I_{\mathrm{T}}^{\mathrm{Chu}} = -\sqrt{\frac{8\pi\eta}{3}} \frac{A_1}{k} \frac{k a - j}{k a}
e^{-j k a}$ from Chu's equivalent circuit of the $\mathrm{TM}_1$ mode. -/
noncomputable def chuNormalizedCurrent (η k a : ℝ) (A₁ : ℂ) : ℂ :=
  -(Real.sqrt (8 * Real.pi * η / 3) : ℂ) * (A₁ / (k : ℂ)) *
    ((((k * a : ℝ) : ℂ) - Complex.I) / ((k * a : ℝ) : ℂ)) *
    Complex.exp (-Complex.I * (k * a))

/-- Unfolding lemma for `chuNormalizedCurrent`. -/
theorem chuNormalizedCurrent_def (η k a : ℝ) (A₁ : ℂ) :
    chuNormalizedCurrent η k a A₁ =
      -(Real.sqrt (8 * Real.pi * η / 3) : ℂ) * (A₁ / (k : ℂ)) *
        ((((k * a : ℝ) : ℂ) - Complex.I) / ((k * a : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (k * a)) := by rfl

/-- Squared magnitude of the normalized Chu current when $A_1$ is given by the Chu--Hertz
equivalence mode coefficient `chuHertzModeCoeffFromLength k dl_T I_Hertz`:
$\|I_{\mathrm{T}}^{\mathrm{Chu}}\|^2 = \frac{\eta k^2 dl_{\mathrm{T}}^2}{6\pi}
\|I_{\mathrm{Hertz}}\|^2 \frac{(k a)^2 + 1}{(k a)^2}$. -/
theorem norm_sq_chuNormalizedCurrent {η k a : ℝ} (hη : 0 < η) (hk : k ≠ 0) (ha : a ≠ 0)
    (dl_T : ℝ) (I_Hertz : ℂ) :
    ‖chuNormalizedCurrent η k a (chuHertzModeCoeffFromLength k dl_T I_Hertz)‖ ^ 2 =
      (η * k ^ 2 * dl_T ^ 2 / (6 * Real.pi)) * ‖I_Hertz‖ ^ 2 *
        ((k * a) ^ 2 + 1) / (k * a) ^ 2 := by
  rw [chuNormalizedCurrent_def, chuHertzModeCoeffFromLength_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hka : k * a ≠ 0 := mul_ne_zero hk ha
  have hnorm_exp : ‖Complex.exp (-Complex.I * ((k : ℂ) * (a : ℂ)))‖ = 1 := by
    rw [show (-Complex.I * ((k : ℂ) * (a : ℂ))) = ((-(k * a) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-(k * a))
  have hnorm_ka_sub_I : ‖(((k * a : ℝ) : ℂ) - Complex.I)‖ ^ 2 = (k * a) ^ 2 + 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hrad_nonneg : 0 ≤ 8 * Real.pi * η / 3 := by positivity
  simp only [norm_mul, norm_neg, norm_div, Complex.norm_I, one_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, hnorm_exp, mul_one]
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hpi, show ‖(4 : ℂ)‖ = 4 by norm_num]
  calc
    (Real.sqrt (8 * Real.pi * η / 3) * (|k| ^ 2 * (‖I_Hertz‖ * |dl_T| / (4 * Real.pi)) / |k|) *
        (‖((k * a : ℝ) : ℂ) - Complex.I‖ / (|k| * |a|))) ^ 2
      = Real.sqrt (8 * Real.pi * η / 3) ^ 2 *
          ((|k| ^ 2) ^ 2 * (‖I_Hertz‖ ^ 2 * |dl_T| ^ 2 / (4 * Real.pi) ^ 2) / |k| ^ 2) *
          (‖((k * a : ℝ) : ℂ) - Complex.I‖ ^ 2 / (|k| ^ 2 * |a| ^ 2)) := by ring
    _ = (η * k ^ 2 * dl_T ^ 2 / (6 * Real.pi)) * ‖I_Hertz‖ ^ 2 *
          ((k * a) ^ 2 + 1) / (k * a) ^ 2 := by
          rw [Real.sq_sqrt hrad_nonneg, hnorm_ka_sub_I, sq_abs k, sq_abs dl_T, sq_abs a]
          field_simp [hk, ha, hka, hpi.ne']; ring

/-- For any positive circuit resistance $R > 0$, the squared magnitude of the $\mathrm{TM}_1$ mode
port current `chuModeCurrent` multiplied by the Chu radiation resistance `(chuImpedance a c R f).re`
equals the squared Hertz dipole current multiplied by `hertzRadiationResistance`. -/
theorem norm_sq_chuModeCurrent_mul_re_chuImpedance
    {η R a c f : ℝ} (hη : 0 < η) (hR : 0 < R) (ha : a ≠ 0) (hc : 0 < c) (hf : 0 < f)
    (dl : ℝ) (I_Hertz : ℂ) :
    ‖chuModeCurrent η R a c f (chuHertzModeCoeffFromLength (wavenumber c f) dl I_Hertz)‖ ^ 2 *
        (chuImpedance a c R f).re =
      ‖I_Hertz‖ ^ 2 * hertzRadiationResistance η dl (wavelength c f) := by
  have hk : wavenumber c f ≠ 0 := (wavenumber_pos hc hf).ne'
  have hka : ((wavenumber c f * a : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero hk ha)
  have hcur :
      chuModeCurrent η R a c f (chuHertzModeCoeffFromLength (wavenumber c f) dl I_Hertz) =
        chuNormalizedCurrent η (wavenumber c f) a
          (chuHertzModeCoeffFromLength (wavenumber c f) dl I_Hertz) / (Real.sqrt R : ℂ) := by
    rw [chuModeCurrent_def, chuNormalizedCurrent_def]
    have hfac :
        (1 : ℂ) + 1 / (Complex.I * ((wavenumber c f : ℂ) * (a : ℂ))) =
          (((wavenumber c f * a : ℝ) : ℂ) - Complex.I) / ((wavenumber c f * a : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul (wavenumber c f) a, eq_div_iff hka]
      field_simp [hka, Complex.I_ne_zero]; rw [mul_sub, Complex.I_mul_I]; ring
    rw [hfac]; push_cast; ring
  rw [hcur, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg R),
    div_pow, Real.sq_sqrt hR.le, norm_sq_chuNormalizedCurrent hη hk ha dl I_Hertz,
    re_chuImpedance ha hc.ne' hR.ne' hf.ne']
  rw [hertzRadiationResistance_def, wavenumber_def, wavelength_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hka_real : wavenumber c f * a ≠ 0 := mul_ne_zero hk ha
  have h1ka : 1 + (wavenumber c f * a) ^ 2 ≠ 0 := by positivity
  rw [wavenumber_def] at hka_real h1ka
  field_simp [hR.ne', hc.ne', hf.ne', hpi, hka_real, h1ka]; ring

/-- Concrete counterexample on positive physical parameters ($\eta = 1$, $R = 2$, $a = 1$,
$c = 2\pi$, $f = 1$, $dl = 1$, $I_{\mathrm{Hertz}} = 1$): omitting the $1/\sqrt{R}$ factor as in
`chuNormalizedCurrent` produces $R$ times the Hertz radiated power rather than equality when
$R \neq 1$. -/
theorem norm_sq_chuNormalizedCurrent_mul_re_chuImpedance_ne :
    ‖chuNormalizedCurrent 1 (wavenumber (2 * Real.pi) 1) 1
        (chuHertzModeCoeffFromLength (wavenumber (2 * Real.pi) 1) 1 1)‖ ^ 2 *
      (chuImpedance 1 (2 * Real.pi) 2 1).re =
      2 * (‖(1 : ℂ)‖ ^ 2 * hertzRadiationResistance 1 1 (wavelength (2 * Real.pi) 1)) ∧
    ‖chuNormalizedCurrent 1 (wavenumber (2 * Real.pi) 1) 1
        (chuHertzModeCoeffFromLength (wavenumber (2 * Real.pi) 1) 1 1)‖ ^ 2 *
      (chuImpedance 1 (2 * Real.pi) 2 1).re ≠
      ‖(1 : ℂ)‖ ^ 2 * hertzRadiationResistance 1 1 (wavelength (2 * Real.pi) 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hk : wavenumber (2 * Real.pi) 1 = 1 := by rw [wavenumber_def]; field_simp [hpi.ne']
  have hlam : wavelength (2 * Real.pi) 1 = 2 * Real.pi := by rw [wavelength_def]; ring
  rw [norm_sq_chuNormalizedCurrent zero_lt_one (by rw [hk]; exact one_ne_zero) one_ne_zero 1 1,
    re_chuImpedance one_ne_zero h2pi.ne' two_ne_zero one_ne_zero, hk, hlam, norm_one]
  rw [hertzRadiationResistance_def]
  refine ⟨by field_simp [hpi.ne']; ring, fun h => ?_⟩
  have hpos : 0 < 2 * Real.pi / 3 * 1 * (1 ^ 2 / (2 * Real.pi) ^ 2) := by positivity
  have hlhs :
      1 * 1 ^ 2 * 1 ^ 2 / (6 * Real.pi) * 1 ^ 2 * ((1 * 1) ^ 2 + 1) / (1 * 1) ^ 2 *
        (2 * (1 * 1) ^ 2 / (1 + (1 * 1) ^ 2)) =
      2 * (2 * Real.pi / 3 * 1 * (1 ^ 2 / (2 * Real.pi) ^ 2)) := by field_simp [hpi.ne']; ring
  linarith

/-- Combined current--radiation-resistance invariance across the two Chu--Hertz hybrid scenarios:
when $I_{\mathrm{T,Chu}}^2 R_{\mathrm{T,Chu}} = I_{\mathrm{T,Hertz}}^2 R_{\mathrm{T,Hertz}}$ and
$I_{\mathrm{R,Chu}}^2 R_{\mathrm{R,Chu}} = I_{\mathrm{R,Hertz}}^2 R_{\mathrm{R,Hertz}}$ for
nonnegative currents, the product
$I_{\mathrm{T}} I_{\mathrm{R}} \sqrt{R_{\mathrm{T}} R_{\mathrm{R}}}$ is identical for Chu and
Hertz antennas. -/
theorem chu_hertz_current_resistance_invariance
    {I_T_Chu I_R_Chu I_T_Hertz I_R_Hertz R_T_Chu R_R_Chu R_T_Hertz R_R_Hertz : ℝ}
    (hITC : 0 ≤ I_T_Chu) (hIRC : 0 ≤ I_R_Chu) (hITH : 0 ≤ I_T_Hertz) (hIRH : 0 ≤ I_R_Hertz)
    (hT : I_T_Chu ^ 2 * R_T_Chu = I_T_Hertz ^ 2 * R_T_Hertz)
    (hR : I_R_Chu ^ 2 * R_R_Chu = I_R_Hertz ^ 2 * R_R_Hertz) :
    I_T_Chu * I_R_Chu * Real.sqrt (R_T_Chu * R_R_Chu) =
      I_T_Hertz * I_R_Hertz * Real.sqrt (R_T_Hertz * R_R_Hertz) := by
  have h1 : I_T_Chu * I_R_Chu * Real.sqrt (R_T_Chu * R_R_Chu) =
      Real.sqrt ((I_T_Chu ^ 2 * R_T_Chu) * (I_R_Chu ^ 2 * R_R_Chu)) := by
    rw [← Real.sqrt_sq (mul_nonneg hITC hIRC), ← Real.sqrt_mul (sq_nonneg (I_T_Chu * I_R_Chu))]
    congr 1; ring
  have h2 : I_T_Hertz * I_R_Hertz * Real.sqrt (R_T_Hertz * R_R_Hertz) =
      Real.sqrt ((I_T_Hertz ^ 2 * R_T_Hertz) * (I_R_Hertz ^ 2 * R_R_Hertz)) := by
    rw [← Real.sqrt_sq (mul_nonneg hITH hIRH), ← Real.sqrt_mul (sq_nonneg (I_T_Hertz * I_R_Hertz))]
    congr 1; ring
  rw [h1, h2, hT, hR]

/-- General derivation of radiation-resistance-normalized mutual impedance equality from the
induced-EMF reaction integral $V_{\mathrm{rx}}$ and the current--resistance invariance relations
$I_{\mathrm{T,Chu}}^2 R_{\mathrm{T,Chu}} = I_{\mathrm{T,Hertz}}^2 R_{\mathrm{T,Hertz}}$ and
$I_{\mathrm{R,Chu}}^2 R_{\mathrm{R,Chu}} = I_{\mathrm{R,Hertz}}^2 R_{\mathrm{R,Hertz}}$ for
strictly positive port currents and radiation resistances. -/
theorem result2_from_reaction_and_current_resistance_invariance
    {I_T_Chu I_R_Chu I_T_Hertz I_R_Hertz R_T_Chu R_R_Chu R_T_Hertz R_R_Hertz : ℝ}
    (hITC : 0 < I_T_Chu) (hIRC : 0 < I_R_Chu) (hITH : 0 < I_T_Hertz) (hIRH : 0 < I_R_Hertz)
    (hRTC : 0 < R_T_Chu) (hRRC : 0 < R_R_Chu) (hRTH : 0 < R_T_Hertz) (hRRH : 0 < R_R_Hertz)
    (hT : I_T_Chu ^ 2 * R_T_Chu = I_T_Hertz ^ 2 * R_T_Hertz)
    (hR : I_R_Chu ^ 2 * R_R_Chu = I_R_Hertz ^ 2 * R_R_Hertz)
    (V_rx : ℂ) :
    (-V_rx / ((I_T_Hertz : ℂ) * (I_R_Hertz : ℂ))) /
        (Real.sqrt (R_T_Hertz * R_R_Hertz) : ℂ) =
      (-V_rx / ((I_T_Chu : ℂ) * (I_R_Chu : ℂ))) /
        (Real.sqrt (R_T_Chu * R_R_Chu) : ℂ) := by
  have hinv :=
    chu_hertz_current_resistance_invariance hITC.le hIRC.le hITH.le hIRH.le hT hR
  have hdH :
      (I_T_Hertz : ℂ) * (I_R_Hertz : ℂ) * (Real.sqrt (R_T_Hertz * R_R_Hertz) : ℂ) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hITH.ne') (Complex.ofReal_ne_zero.mpr hIRH.ne'))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hRTH hRRH)).ne')
  have hdC :
      (I_T_Chu : ℂ) * (I_R_Chu : ℂ) * (Real.sqrt (R_T_Chu * R_R_Chu) : ℂ) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hITC.ne') (Complex.ofReal_ne_zero.mpr hIRC.ne'))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hRTC hRRC)).ne')
  rw [div_div, div_div, div_eq_div_iff hdH hdC]
  have hcast :
      (I_T_Hertz : ℂ) * (I_R_Hertz : ℂ) * (Real.sqrt (R_T_Hertz * R_R_Hertz) : ℂ) =
        (I_T_Chu : ℂ) * (I_R_Chu : ℂ) * (Real.sqrt (R_T_Chu * R_R_Chu) : ℂ) := by
    exact_mod_cast hinv.symm
  rw [hcast]

/-- Result 2 proved directly on Chu $\mathrm{TM}_1$ mode currents `chuModeCurrent` and radiation
resistances `(chuImpedance a c R f).re` matched to Hertz dipoles via surface equivalence
`chuHertzModeCoeffFromLength`: for any reaction integral $V_{\mathrm{rx}}$, normalizing the
reaction-defined mutual impedance $-V_{\mathrm{rx}} / (I_{\mathrm{T}} I_{\mathrm{R}})$ by
$\sqrt{\Re[Z_{\mathrm{T}}] \Re[Z_{\mathrm{R}}]}$ gives the same value for Chu and Hertz antennas.
-/
theorem result2_chu_hertz_reaction_mutual_impedance_equiv
    {η c f a_T a_R R₁ R₂ dl_T dl_R : ℝ} {I_T_Hertz I_R_Hertz : ℂ}
    (hη : 0 < η) (hc : 0 < c) (hf : 0 < f)
    (ha_T : 0 < a_T) (ha_R : 0 < a_R) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hdl_T : 0 < dl_T) (hdl_R : 0 < dl_R)
    (hITH : I_T_Hertz ≠ 0) (hIRH : I_R_Hertz ≠ 0) (V_rx : ℂ) :
    let k := wavenumber c f
    let lam := wavelength c f
    let I_T_Chu :=
      ‖chuModeCurrent η R₁ a_T c f (chuHertzModeCoeffFromLength k dl_T I_T_Hertz)‖
    let I_R_Chu :=
      ‖chuModeCurrent η R₂ a_R c f (chuHertzModeCoeffFromLength k dl_R I_R_Hertz)‖
    let R_T_Hertz := hertzRadiationResistance η dl_T lam
    let R_R_Hertz := hertzRadiationResistance η dl_R lam
    let R_T_Chu := (chuImpedance a_T c R₁ f).re
    let R_R_Chu := (chuImpedance a_R c R₂ f).re
    (-V_rx / ((‖I_T_Hertz‖ : ℂ) * (‖I_R_Hertz‖ : ℂ))) /
        (Real.sqrt (R_T_Hertz * R_R_Hertz) : ℂ) =
      (-V_rx / ((I_T_Chu : ℂ) * (I_R_Chu : ℂ))) /
        (Real.sqrt (R_T_Chu * R_R_Chu) : ℂ) := by
  dsimp only
  set k := wavenumber c f
  set lam := wavelength c f
  set I_T_Chu := ‖chuModeCurrent η R₁ a_T c f (chuHertzModeCoeffFromLength k dl_T I_T_Hertz)‖
  set I_R_Chu := ‖chuModeCurrent η R₂ a_R c f (chuHertzModeCoeffFromLength k dl_R I_R_Hertz)‖
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlam : 0 < lam := wavelength_pos hc hf
  have hRTC : 0 < (chuImpedance a_T c R₁ f).re := (re_chuImpedance_pos ha_T hc hR₁ hf).1
  have hRRC : 0 < (chuImpedance a_R c R₂ f).re := (re_chuImpedance_pos ha_R hc hR₂ hf).1
  have hRTH : 0 < hertzRadiationResistance η dl_T lam := by
    rw [hertzRadiationResistance_def]; positivity
  have hRRH : 0 < hertzRadiationResistance η dl_R lam := by
    rw [hertzRadiationResistance_def]; positivity
  have hITH_pos : 0 < ‖I_T_Hertz‖ := norm_pos_iff.mpr hITH
  have hIRH_pos : 0 < ‖I_R_Hertz‖ := norm_pos_iff.mpr hIRH
  have hT :=
    norm_sq_chuModeCurrent_mul_re_chuImpedance hη hR₁ ha_T.ne' hc hf dl_T I_T_Hertz
  have hR :=
    norm_sq_chuModeCurrent_mul_re_chuImpedance hη hR₂ ha_R.ne' hc hf dl_R I_R_Hertz
  have hITC_sq : 0 < I_T_Chu ^ 2 := by
    have hpos : 0 < ‖I_T_Hertz‖ ^ 2 * hertzRadiationResistance η dl_T lam := by positivity
    nlinarith [hT]
  have hIRC_sq : 0 < I_R_Chu ^ 2 := by
    have hpos : 0 < ‖I_R_Hertz‖ ^ 2 * hertzRadiationResistance η dl_R lam := by positivity
    nlinarith [hR]
  have hITC : 0 < I_T_Chu :=
    lt_of_le_of_ne (norm_nonneg _) fun h ↦ by rw [← h] at hITC_sq; norm_num at hITC_sq
  have hIRC : 0 < I_R_Chu :=
    lt_of_le_of_ne (norm_nonneg _) fun h ↦ by rw [← h] at hIRC_sq; norm_num at hIRC_sq
  exact result2_from_reaction_and_current_resistance_invariance
    hITC hIRC hITH_pos hIRH_pos hRTC hRRC hRTH hRRH hT hR V_rx

/-- Near-field mutual impedance $Z_{\mathrm{RT}}^{\mathrm{Chu}} = Z_{\mathrm{TR}}^{\mathrm{Chu}}$
between two Chu electric antennas with radiation resistances $R_{\mathrm{Chu,T}}$ and
$R_{\mathrm{Chu,R}}$, separated by distance $d$ at orientation angles $(\beta, \gamma)$. -/
noncomputable def chuNearFieldMutualImpedance
    (k₀ c f R_ChuT R_ChuR d β γ : ℝ) : ℂ :=
  -((3 * k₀ ^ 2 * c ^ 2 / (4 * Real.pi ^ 2 * f ^ 2) *
      Real.sqrt (R_ChuT * R_ChuR) : ℝ) : ℂ) *
    nearFieldAngularFactor k₀ d β γ

/-- Unfolding lemma for `chuNearFieldMutualImpedance`. -/
theorem chuNearFieldMutualImpedance_def (k₀ c f R_ChuT R_ChuR d β γ : ℝ) :
    chuNearFieldMutualImpedance k₀ c f R_ChuT R_ChuR d β γ =
      -((3 * k₀ ^ 2 * c ^ 2 / (4 * Real.pi ^ 2 * f ^ 2) *
          Real.sqrt (R_ChuT * R_ChuR) : ℝ) : ℂ) *
        nearFieldAngularFactor k₀ d β γ := by rfl

/-- Lorentz reciprocity for the near-field mutual impedance of two Chu antennas. -/
theorem chuNearFieldMutualImpedance_reciprocity
    (k₀ c f R_ChuT R_ChuR d β γ : ℝ) :
    chuNearFieldMutualImpedance k₀ c f R_ChuT R_ChuR d β γ =
      chuNearFieldMutualImpedance k₀ c f R_ChuR R_ChuT d γ β := by
  unfold chuNearFieldMutualImpedance
  rw [mul_comm R_ChuT R_ChuR, nearFieldAngularFactor_comm]

/-- Unique characterization of `chuNearFieldMutualImpedance` from Result 2 and the Hertz dipole
near-field mutual impedance `hertzNearFieldMutualImpedance`: for positive radiation resistances, a
candidate mutual impedance `Z_Chu` satisfies the normalized equality
$\frac{Z_{\mathrm{RT}}^{\mathrm{Hertz}}}{\sqrt{R_{\mathrm{Hertz,T}} R_{\mathrm{Hertz,R}}}} =
\frac{Z_{\mathrm{Chu}}}{\sqrt{R_{\mathrm{Chu,T}} R_{\mathrm{Chu,R}}}}$ if and only if
`Z_Chu = chuNearFieldMutualImpedance k₀ c f R_ChuT R_ChuR d β γ`. -/
theorem eq_chuNearFieldMutualImpedance_iff_normalized_eq
    {R_HertzT R_HertzR R_ChuT R_ChuR : ℝ}
    (hHT : 0 < R_HertzT) (hHR : 0 < R_HertzR) (hCT : 0 < R_ChuT) (hCR : 0 < R_ChuR)
    (k₀ c f d β γ : ℝ) (Z_Chu : ℂ) :
    hertzNearFieldMutualImpedance k₀ c f R_HertzT R_HertzR d β γ /
        (Real.sqrt (R_HertzT * R_HertzR) : ℂ) =
      Z_Chu / (Real.sqrt (R_ChuT * R_ChuR) : ℂ) ↔
      Z_Chu = chuNearFieldMutualImpedance k₀ c f R_ChuT R_ChuR d β γ := by
  have hsqrtH : (Real.sqrt (R_HertzT * R_HertzR) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hHT hHR)).ne'
  have hsqrtC : (Real.sqrt (R_ChuT * R_ChuR) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hCT hCR)).ne'
  rw [eq_comm, div_eq_iff hsqrtC]
  have hrhs :
      hertzNearFieldMutualImpedance k₀ c f R_HertzT R_HertzR d β γ /
          (Real.sqrt (R_HertzT * R_HertzR) : ℂ) *
          (Real.sqrt (R_ChuT * R_ChuR) : ℂ) =
        chuNearFieldMutualImpedance k₀ c f R_ChuT R_ChuR d β γ := by
    unfold hertzNearFieldMutualImpedance chuNearFieldMutualImpedance
    push_cast; field_simp [hsqrtH]
  rw [hrhs]

/-- End-to-end deduction of `chuNearFieldMutualImpedance` from the induced-EMF reaction integral
and `result2_chu_hertz_reaction_mutual_impedance_equiv`: when the Hertz reaction ratio equals
`hertzNearFieldMutualImpedance`, the corresponding Chu reaction ratio equals
`chuNearFieldMutualImpedance`. -/
theorem chuNearFieldMutualImpedance_from_reaction
    {η c f a_T a_R R₁ R₂ dl_T dl_R : ℝ} {I_T_Hertz I_R_Hertz V_rx Z_Chu : ℂ}
    (hη : 0 < η) (hc : 0 < c) (hf : 0 < f)
    (ha_T : 0 < a_T) (ha_R : 0 < a_R) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hdl_T : 0 < dl_T) (hdl_R : 0 < dl_R)
    (hITH : I_T_Hertz ≠ 0) (hIRH : I_R_Hertz ≠ 0) (d β γ : ℝ)
    (hHertz :
      -V_rx / ((‖I_T_Hertz‖ : ℂ) * (‖I_R_Hertz‖ : ℂ)) =
        hertzNearFieldMutualImpedance (wavenumber c f) c f
          (hertzRadiationResistance η dl_T (wavelength c f))
          (hertzRadiationResistance η dl_R (wavelength c f)) d β γ)
    (hChu :
      Z_Chu =
        -V_rx /
          ((‖chuModeCurrent η R₁ a_T c f
              (chuHertzModeCoeffFromLength (wavenumber c f) dl_T I_T_Hertz)‖ : ℂ) *
            (‖chuModeCurrent η R₂ a_R c f
              (chuHertzModeCoeffFromLength (wavenumber c f) dl_R I_R_Hertz)‖ : ℂ))) :
    Z_Chu =
      chuNearFieldMutualImpedance (wavenumber c f) c f
        (chuImpedance a_T c R₁ f).re (chuImpedance a_R c R₂ f).re d β γ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlam : 0 < wavelength c f := wavelength_pos hc hf
  have hRTH : 0 < hertzRadiationResistance η dl_T (wavelength c f) := by
    rw [hertzRadiationResistance_def]; positivity
  have hRRH : 0 < hertzRadiationResistance η dl_R (wavelength c f) := by
    rw [hertzRadiationResistance_def]; positivity
  have hRTC : 0 < (chuImpedance a_T c R₁ f).re := (re_chuImpedance_pos ha_T hc hR₁ hf).1
  have hRRC : 0 < (chuImpedance a_R c R₂ f).re := (re_chuImpedance_pos ha_R hc hR₂ hf).1
  have hres2 :=
    result2_chu_hertz_reaction_mutual_impedance_equiv
      hη hc hf ha_T ha_R hR₁ hR₂ hdl_T hdl_R hITH hIRH V_rx
  dsimp only at hres2
  rw [hHertz, ← hChu] at hres2
  exact (eq_chuNearFieldMutualImpedance_iff_normalized_eq
    hRTH hRRH hRTC hRRC (wavenumber c f) c f d β γ Z_Chu).mp hres2

/-- Equality of the radiation-resistance-normalized near-field mutual impedances of two Hertz
dipoles and two Chu antennas:
$\frac{Z_{\mathrm{RT}}^{\mathrm{Hertz}}}{\sqrt{R_{\mathrm{Hertz,T}} R_{\mathrm{Hertz,R}}}} =
\frac{Z_{\mathrm{RT}}^{\mathrm{Chu}}}{\sqrt{R_{\mathrm{Chu,T}} R_{\mathrm{Chu,R}}}}$. -/
theorem result2_chu_hertz_mutual_impedance_equiv
    {R_HertzT R_HertzR R_ChuT R_ChuR : ℝ}
    (hHT : 0 < R_HertzT) (hHR : 0 < R_HertzR) (hCT : 0 < R_ChuT) (hCR : 0 < R_ChuR)
    (k₀ c f d β γ : ℝ) :
    hertzNearFieldMutualImpedance k₀ c f R_HertzT R_HertzR d β γ /
        (Real.sqrt (R_HertzT * R_HertzR) : ℂ) =
      chuNearFieldMutualImpedance k₀ c f R_ChuT R_ChuR d β γ /
        (Real.sqrt (R_ChuT * R_ChuR) : ℂ) :=
  (eq_chuNearFieldMutualImpedance_iff_normalized_eq hHT hHR hCT hCR k₀ c f d β γ _).mpr rfl

/-- Two-port SISO near-field impedance matrix $\mathbf{Z}_{\mathrm{SISO}}^{\mathrm{NF}}$ of two
Chu $\mathrm{TM}_1$ electric antennas with sphere radii $a_{\mathrm{T}}, a_{\mathrm{R}}$,
resistances $R_1, R_2$, separation distance $d$, and orientation angles $(\beta, \gamma)$. -/
noncomputable def chuNearFieldImpedanceMatrix
    (a_T a_R c R₁ R₂ d β γ f : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  twoPortImpedanceMatrix
    (chuImpedance a_T c R₁ f)
    (chuNearFieldMutualImpedance (wavenumber c f) c f
      (chuImpedance a_T c R₁ f).re (chuImpedance a_R c R₂ f).re d β γ)
    (chuNearFieldMutualImpedance (wavenumber c f) c f
      (chuImpedance a_T c R₁ f).re (chuImpedance a_R c R₂ f).re d β γ)
    (chuImpedance a_R c R₂ f)

/-- Unfolding lemma for `chuNearFieldImpedanceMatrix`. -/
theorem chuNearFieldImpedanceMatrix_def
    (a_T a_R c R₁ R₂ d β γ f : ℝ) :
    chuNearFieldImpedanceMatrix a_T a_R c R₁ R₂ d β γ f =
      twoPortImpedanceMatrix
        (chuImpedance a_T c R₁ f)
        (chuNearFieldMutualImpedance (wavenumber c f) c f
          (chuImpedance a_T c R₁ f).re (chuImpedance a_R c R₂ f).re d β γ)
        (chuNearFieldMutualImpedance (wavenumber c f) c f
          (chuImpedance a_T c R₁ f).re (chuImpedance a_R c R₂ f).re d β γ)
        (chuImpedance a_R c R₂ f) := by rfl

/-- Symmetry (Lorentz reciprocity) of the Chu near-field SISO impedance matrix
`chuNearFieldImpedanceMatrix`. -/
theorem isSymm_chuNearFieldImpedanceMatrix
    (a_T a_R c R₁ R₂ d β γ f : ℝ) :
    (chuNearFieldImpedanceMatrix a_T a_R c R₁ R₂ d β γ f).IsSymm := by
  rw [chuNearFieldImpedanceMatrix_def, isSymm_twoPortImpedanceMatrix_iff]

/-- For equal positive port resistances $R_1 = R_2 = R > 0$, propagation speed $c > 0$, and
frequency $f > 0$, the diagonal self-impedance entries of `chuNearFieldImpedanceMatrix` at
positive sphere radii $a_{\mathrm{T}}, a_{\mathrm{R}} > 0$ are equal if and only if
$a_{\mathrm{T}} = a_{\mathrm{R}}$. -/
theorem chuNearFieldImpedanceMatrix_diag_eq_iff {a_T a_R c R f : ℝ}
    (ha_T : 0 < a_T) (ha_R : 0 < a_R) (hc : 0 < c) (hR : 0 < R) (hf : 0 < f)
    (d β γ : ℝ) :
    chuNearFieldImpedanceMatrix a_T a_R c R R d β γ f 0 0 =
        chuNearFieldImpedanceMatrix a_T a_R c R R d β γ f 1 1 ↔
      a_T = a_R := by
  rw [chuNearFieldImpedanceMatrix_def, twoPortImpedanceMatrix_zero_zero,
    twoPortImpedanceMatrix_one_one]
  exact chuImpedance_eq_iff_eq ha_T ha_R hc hR hf

/-! ### Source Erratum Verification: Eq. (17) Literal `\times` versus `+` -/

/-- Literal product variant of the near-field Chu mutual impedance with `\times` in place of `+`
between the transverse $\sin\beta\sin\gamma$ and radial $\cos\gamma\cos\beta$ angular terms. -/
noncomputable def chuNearFieldMutualImpedanceLiteralTimes
    (k₀ c f R_ChuT R_ChuR d β γ : ℝ) : ℂ :=
  -((3 * k₀ ^ 2 * c ^ 2 / (4 * Real.pi ^ 2 * f ^ 2) *
      Real.sqrt (R_ChuT * R_ChuR) : ℝ) : ℂ) *
    (((1 / 2 : ℂ) * (Real.sin β : ℂ) * (Real.sin γ : ℂ) *
        (1 / (Complex.I * (k₀ * d)) + 1 / (Complex.I * (k₀ * d)) ^ 2 +
          1 / (Complex.I * (k₀ * d)) ^ 3)) *
      ((Real.cos γ : ℂ) * (Real.cos β : ℂ) *
        (1 / (Complex.I * (k₀ * d)) ^ 2 + 1 / (Complex.I * (k₀ * d)) ^ 3))) *
    Complex.exp (-Complex.I * (k₀ * d))

/-- Unfolding lemma for `chuNearFieldMutualImpedanceLiteralTimes`. -/
theorem chuNearFieldMutualImpedanceLiteralTimes_def
    (k₀ c f R_ChuT R_ChuR d β γ : ℝ) :
    chuNearFieldMutualImpedanceLiteralTimes k₀ c f R_ChuT R_ChuR d β γ =
      -((3 * k₀ ^ 2 * c ^ 2 / (4 * Real.pi ^ 2 * f ^ 2) *
          Real.sqrt (R_ChuT * R_ChuR) : ℝ) : ℂ) *
        (((1 / 2 : ℂ) * (Real.sin β : ℂ) * (Real.sin γ : ℂ) *
            (1 / (Complex.I * (k₀ * d)) + 1 / (Complex.I * (k₀ * d)) ^ 2 +
              1 / (Complex.I * (k₀ * d)) ^ 3)) *
          ((Real.cos γ : ℂ) * (Real.cos β : ℂ) *
            (1 / (Complex.I * (k₀ * d)) ^ 2 + 1 / (Complex.I * (k₀ * d)) ^ 3))) *
        Complex.exp (-Complex.I * (k₀ * d)) := by rfl

/-- In the colinear configuration $(\beta, \gamma) = (0, \pi)$, the literal product variant
`chuNearFieldMutualImpedanceLiteralTimes` vanishes identically because $\sin 0 = 0$. -/
theorem chuNearFieldMutualImpedanceLiteralTimes_colinear_eq_zero
    (k₀ c f R_ChuT R_ChuR d : ℝ) :
    chuNearFieldMutualImpedanceLiteralTimes k₀ c f R_ChuT R_ChuR d 0 Real.pi = 0 := by
  unfold chuNearFieldMutualImpedanceLiteralTimes; simp [Real.sin_zero]

/-- In contrast, the sum form `chuNearFieldMutualImpedance` is strictly nonzero in the colinear
configuration $(\beta, \gamma) = (0, \pi)$ for all positive physical parameters. -/
theorem chuNearFieldMutualImpedance_colinear_ne_zero
    {k₀ c f R_ChuT R_ChuR d : ℝ}
    (hk₀ : 0 < k₀) (hc : 0 < c) (hf : 0 < f) (hCT : 0 < R_ChuT) (hCR : 0 < R_ChuR)
    (hd : 0 < d) :
    chuNearFieldMutualImpedance k₀ c f R_ChuT R_ChuR d 0 Real.pi ≠ 0 := by
  unfold chuNearFieldMutualImpedance nearFieldAngularFactor
  have hk_mul_d : (k₀ : ℂ) * (d : ℂ) = ((k₀ * d : ℝ) : ℂ) := by push_cast; rfl
  rw [hk_mul_d]
  set x : ℝ := k₀ * d
  have hx : 0 < x := mul_pos hk₀ hd
  simp only [Real.sin_zero, Real.cos_zero, Real.cos_pi, Complex.ofReal_zero, Complex.ofReal_one,
    Complex.ofReal_neg, mul_zero, zero_mul, zero_add]
  have hpre_pos :
      0 < 3 * k₀ ^ 2 * c ^ 2 / (4 * Real.pi ^ 2 * f ^ 2) * Real.sqrt (R_ChuT * R_ChuR) := by
    have : 0 < Real.pi := Real.pi_pos; positivity
  have hpre_ne :
      -((3 * k₀ ^ 2 * c ^ 2 / (4 * Real.pi ^ 2 * f ^ 2) *
          Real.sqrt (R_ChuT * R_ChuR) : ℝ) : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hpre_pos.ne')
  have hrad_ne :
      (-1 * (1 : ℂ) *
        (1 / (Complex.I * (x : ℂ)) ^ 2 + 1 / (Complex.I * (x : ℂ)) ^ 3)) ≠ 0 := by
    intro h0
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
      rw [show (Complex.I : ℂ) ^ 3 = (Complex.I : ℂ) ^ 2 * Complex.I by ring, Complex.I_sq]; ring
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have h1 : (x : ℂ) - Complex.I = 0 := by
      calc
        (x : ℂ) - Complex.I
          = (-1 * (1 : ℂ) *
              (1 / (Complex.I * (x : ℂ)) ^ 2 + 1 / (Complex.I * (x : ℂ)) ^ 3)) *
              (x : ℂ) ^ 3 := by
              simp only [mul_pow, hI2, hI3]; field_simp [hxc, Complex.I_ne_zero]
              ring_nf; simp only [Complex.I_sq]; ring
        _ = 0 := by rw [h0, zero_mul]
    have hre := congrArg Complex.re h1
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero,
      Complex.zero_re] at hre
    linarith
  exact mul_ne_zero hpre_ne (mul_ne_zero hrad_ne (Complex.exp_ne_zero _))

/-- Concrete counterexample on positive physical parameters ($\eta_0 = 1$, $k_0 = 1$,
$dl_{\mathrm{T}} = dl_{\mathrm{R}} = 1$, $d = 1$, $\beta = 0$, $\gamma = \pi$,
$I_{0,\mathrm{T}} = 1$): the open-circuit voltage ratio $V_{\mathrm{TR,oc}} / I_{0,\mathrm{T}}$
has the opposite sign from `hertzMutualImpedanceFromLength`. -/
theorem hertzInducedOpenCircuitVoltage_div_current_ne_literal :
    hertzInducedOpenCircuitVoltage 1 1 1 1 1 0 Real.pi 1 / (1 : ℂ) ≠
      hertzMutualImpedanceFromLength 1 1 1 1 1 0 Real.pi := by
  rw [hertzInducedOpenCircuitVoltage_div_current_eq_repaired one_ne_zero one_ne_zero 1 1 1 0
    Real.pi one_ne_zero, hertzMutualImpedanceFromLengthRepaired_def]
  intro h
  have hz : hertzMutualImpedanceFromLength 1 1 1 1 1 0 Real.pi = 0 := by
    linear_combination -h / 2
  rw [hertzMutualImpedanceFromLength_eq_hertzNearFieldMutualImpedance zero_lt_one zero_le_one
    zero_le_one zero_lt_one zero_lt_one] at hz
  have hR : 0 < hertzRadiationResistance 1 1 (1 / 1) := by
    rw [hertzRadiationResistance_def]; have := Real.pi_pos; positivity
  rw [hertzNearFieldMutualImpedance_def, ← chuNearFieldMutualImpedance_def] at hz
  exact chuNearFieldMutualImpedance_colinear_ne_zero zero_lt_one zero_lt_one zero_lt_one hR hR
    zero_lt_one hz

/-- In the parallel configuration $(\beta, \gamma) = (\pi/2, 3\pi/2)$, the literal product variant
`chuNearFieldMutualImpedanceLiteralTimes` also vanishes identically because
$\cos(\pi/2) = 0$. -/
theorem chuNearFieldMutualImpedanceLiteralTimes_parallel_eq_zero
    (k₀ c f R_ChuT R_ChuR d : ℝ) :
    chuNearFieldMutualImpedanceLiteralTimes k₀ c f R_ChuT R_ChuR d
      (Real.pi / 2) (3 * Real.pi / 2) = 0 := by
  unfold chuNearFieldMutualImpedanceLiteralTimes; simp [Real.cos_pi_div_two]

/-- In contrast, the sum form `chuNearFieldMutualImpedance` is strictly nonzero in the parallel
configuration $(\beta, \gamma) = (\pi/2, 3\pi/2)$ for all positive physical parameters. -/
theorem chuNearFieldMutualImpedance_parallel_ne_zero
    {k₀ c f R_ChuT R_ChuR d : ℝ}
    (hk₀ : 0 < k₀) (hc : 0 < c) (hf : 0 < f) (hCT : 0 < R_ChuT) (hCR : 0 < R_ChuR)
    (hd : 0 < d) :
    chuNearFieldMutualImpedance k₀ c f R_ChuT R_ChuR d
      (Real.pi / 2) (3 * Real.pi / 2) ≠ 0 := by
  unfold chuNearFieldMutualImpedance nearFieldAngularFactor
  have hk_mul_d : (k₀ : ℂ) * (d : ℂ) = ((k₀ * d : ℝ) : ℂ) := by push_cast; rfl
  rw [hk_mul_d]
  set x : ℝ := k₀ * d
  have hx : 0 < x := mul_pos hk₀ hd
  have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  simp only [Real.sin_pi_div_two, hsin3, Real.cos_pi_div_two, Complex.ofReal_zero,
    Complex.ofReal_one, Complex.ofReal_neg, mul_zero, zero_mul, add_zero]
  have hpre_pos :
      0 < 3 * k₀ ^ 2 * c ^ 2 / (4 * Real.pi ^ 2 * f ^ 2) * Real.sqrt (R_ChuT * R_ChuR) := by
    have : 0 < Real.pi := Real.pi_pos; positivity
  have hpre_ne :
      -((3 * k₀ ^ 2 * c ^ 2 / (4 * Real.pi ^ 2 * f ^ 2) *
          Real.sqrt (R_ChuT * R_ChuR) : ℝ) : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hpre_pos.ne')
  have htrans_ne :
      ((1 / 2 : ℂ) * 1 * -1 *
        (1 / (Complex.I * (x : ℂ)) + 1 / (Complex.I * (x : ℂ)) ^ 2 +
          1 / (Complex.I * (x : ℂ)) ^ 3)) ≠ 0 := by
    intro h0
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
      rw [show (Complex.I : ℂ) ^ 3 = (Complex.I : ℂ) ^ 2 * Complex.I by ring, Complex.I_sq]; ring
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have h1 : (x : ℂ) + Complex.I * ((x ^ 2 - 1 : ℝ) : ℂ) = 0 := by
      calc
        (x : ℂ) + Complex.I * ((x ^ 2 - 1 : ℝ) : ℂ)
          = ((1 / 2 : ℂ) * 1 * -1 *
              (1 / (Complex.I * (x : ℂ)) + 1 / (Complex.I * (x : ℂ)) ^ 2 +
                1 / (Complex.I * (x : ℂ)) ^ 3)) * (2 * (x : ℂ) ^ 3) := by
              push_cast; simp only [mul_pow, hI2, hI3]; field_simp [hxc, Complex.I_ne_zero]
              ring_nf; simp only [Complex.I_sq]; ring
        _ = 0 := by rw [h0, zero_mul]
    have hre := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero, Complex.zero_re] at hre
    linarith
  exact mul_ne_zero hpre_ne (mul_ne_zero htrans_ne (Complex.exp_ne_zero _))

/-! ### Appendix C & Section IV.B: Far-Field Mutual Impedance via Friis' Equation -/

/-- Current divider transfer factor $\frac{j 2\pi f a_{\mathrm{T}}}{c + j 2\pi f a_{\mathrm{T}}}$
relating the radiating resistor current $I_{R_1}(f)$ to the transmit port current $I_1(f)$ in the
$\mathrm{TM}_1$ Chu equivalent circuit. -/
noncomputable def chuCurrentDividerFactor (a_T c f : ℝ) : ℂ :=
  Complex.I * (2 * Real.pi * f * a_T) / ((c : ℂ) + Complex.I * (2 * Real.pi * f * a_T))

/-- Unfolding lemma for `chuCurrentDividerFactor`. -/
theorem chuCurrentDividerFactor_def (a_T c f : ℝ) :
    chuCurrentDividerFactor a_T c f =
      Complex.I * (2 * Real.pi * f * a_T) / ((c : ℂ) + Complex.I * (2 * Real.pi * f * a_T)) := by
        rfl

/-- Radiating branch resistor current $I_{R_1}(f) = I_1(f)\,\frac{j 2\pi f a_{\mathrm{T}}}{c +
j 2\pi f a_{\mathrm{T}}}$. -/
noncomputable def chuResistorCurrent (a_T c f : ℝ) (I₁ : ℂ) : ℂ :=
  I₁ * chuCurrentDividerFactor a_T c f

/-- Unfolding lemma for `chuResistorCurrent`. -/
theorem chuResistorCurrent_def (a_T c f : ℝ) (I₁ : ℂ) :
    chuResistorCurrent a_T c f I₁ = I₁ * chuCurrentDividerFactor a_T c f := by rfl

/-- Derivation of the current divider formula from the parallel connection of resistor $R_1$ and
inductor $L_1 = \frac{a_{\mathrm{T}} R_1}{c}$ with impedance $Z_{L_1}(f) = j 2\pi f L_1$. -/
theorem chuCurrentDivider_from_parallelRL {R₁ c : ℝ} (hR₁ : R₁ ≠ 0) (hc : c ≠ 0)
    (a_T f : ℝ) (I₁ : ℂ) :
    I₁ * (Complex.I * (2 * Real.pi * f * (a_T * R₁ / c))) /
        ((R₁ : ℂ) + Complex.I * (2 * Real.pi * f * (a_T * R₁ / c))) =
      chuResistorCurrent a_T c f I₁ := by
  unfold chuResistorCurrent chuCurrentDividerFactor
  have hR₁c : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  field_simp [hR₁c, hcc]

/-- Current division on the parallel $L_1 \parallel R_1$ branch of Chu's $\mathrm{TM}_1$ transmit
circuit expressed in terms of `chuInductorImpedance` and `chuParallelLRImpedance`: for nonzero
$a_{\mathrm{T}}, c, R_1, f$, both $I_1 Z_{L_1} / (R_1 + Z_{L_1})$ and
$I_1 (Z_{L_1} \parallel R_1) / R_1$ equal `chuResistorCurrent a_T c f I₁`. -/
theorem chuParallelLRImpedance_div_R_eq_chuResistorCurrent
    {a_T c R₁ f : ℝ} (ha_T : a_T ≠ 0) (hc : c ≠ 0) (hR₁ : R₁ ≠ 0) (hf : f ≠ 0)
    (I₁ : ℂ) :
    I₁ * chuInductorImpedance a_T c R₁ f /
        ((R₁ : ℂ) + chuInductorImpedance a_T c R₁ f) =
      chuResistorCurrent a_T c f I₁ ∧
    I₁ * chuParallelLRImpedance a_T c R₁ f / (R₁ : ℂ) =
      chuResistorCurrent a_T c f I₁ := by
  have hZL_eq :
      chuInductorImpedance a_T c R₁ f =
        Complex.I * (2 * Real.pi * f * (a_T * R₁ / c)) := by
    rw [chuInductorImpedance_def, chuInductance_def]; push_cast; ring
  have hfirst :
      I₁ * chuInductorImpedance a_T c R₁ f /
          ((R₁ : ℂ) + chuInductorImpedance a_T c R₁ f) =
        chuResistorCurrent a_T c f I₁ := by
    rw [hZL_eq]; exact chuCurrentDivider_from_parallelRL hR₁ hc a_T f I₁
  refine ⟨hfirst, ?_⟩
  have hZL_ne : chuInductorImpedance a_T c R₁ f ≠ 0 := by
    rw [chuInductorImpedance_def, chuInductance_def]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hfc : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
    have hL : ((a_T * R₁ / c : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero ha_T hR₁) hc)
    exact mul_ne_zero
      (mul_ne_zero Complex.I_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hfc)) hL
  have hR₁c : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁
  have hsum_ne : (R₁ : ℂ) + chuInductorImpedance a_T c R₁ f ≠ 0 := by
    intro h0
    have hre : ((R₁ : ℂ) + chuInductorImpedance a_T c R₁ f).re = R₁ := by
      rw [chuInductorImpedance_def,
        show (2 : ℂ) * (Real.pi : ℂ) * (f : ℂ) = ((2 * Real.pi * f : ℝ) : ℂ) by push_cast; ring]
      simp
    rw [h0, Complex.zero_re] at hre
    exact hR₁ hre.symm
  have hpar :
      I₁ * chuParallelLRImpedance a_T c R₁ f / (R₁ : ℂ) =
        I₁ * chuInductorImpedance a_T c R₁ f /
          ((R₁ : ℂ) + chuInductorImpedance a_T c R₁ f) := by
    rw [chuParallelLRImpedance_def]
    field_simp [hZL_ne, hR₁c, hsum_ne]
  rw [hpar, hfirst]

/-- Equivalent parallel impedance $Z_{R_2 \parallel L_2}(f) = \frac{j 2\pi f R_2}{j 2\pi f +
c / a_{\mathrm{R}}}$ of the open-circuited receive Chu antenna port. -/
noncomputable def chuReceiveParallelImpedance (a_R c R₂ f : ℝ) : ℂ :=
  Complex.I * (2 * Real.pi * f * R₂) / (Complex.I * (2 * Real.pi * f) + ((c / a_R : ℝ) : ℂ))

/-- Unfolding lemma for `chuReceiveParallelImpedance`. -/
theorem chuReceiveParallelImpedance_def (a_R c R₂ f : ℝ) :
    chuReceiveParallelImpedance a_R c R₂ f =
      Complex.I * (2 * Real.pi * f * R₂) /
        (Complex.I * (2 * Real.pi * f) + ((c / a_R : ℝ) : ℂ)) := by rfl

/-- Derivation of `chuReceiveParallelImpedance` from the parallel impedance formula
$\frac{R_2 \cdot Z_{L_2}}{R_2 + Z_{L_2}}$ with $L_2 = \frac{a_{\mathrm{R}} R_2}{c}$ and
$Z_{L_2} = j 2\pi f L_2$. -/
theorem chuReceiveParallelImpedance_from_parallelRL {a_R c R₂ : ℝ}
    (ha_R : a_R ≠ 0) (hc : c ≠ 0) (hR₂ : R₂ ≠ 0) (f : ℝ) :
    ((R₂ : ℂ) * (Complex.I * (2 * Real.pi * f * (a_R * R₂ / c)))) /
        ((R₂ : ℂ) + Complex.I * (2 * Real.pi * f * (a_R * R₂ / c))) =
      chuReceiveParallelImpedance a_R c R₂ f := by
  unfold chuReceiveParallelImpedance
  have ha_Rc : (a_R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_R
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hR₂c : (R₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₂
  push_cast; field_simp [ha_Rc, hcc, hR₂c]; ring

/-- Equivalence between the Chu equivalent-circuit parallel impedance
`chuParallelLRImpedance a_R c R₂ f` and the open-circuit receive parallel impedance
`chuReceiveParallelImpedance a_R c R₂ f` for nonzero $a_{\mathrm{R}}, c, R_2, f$. -/
theorem chuParallelLRImpedance_eq_chuReceiveParallelImpedance
    {a_R c R₂ f : ℝ} (ha_R : a_R ≠ 0) (hc : c ≠ 0) (hR₂ : R₂ ≠ 0) (hf : f ≠ 0) :
    chuParallelLRImpedance a_R c R₂ f = chuReceiveParallelImpedance a_R c R₂ f := by
  have hZL_ne : chuInductorImpedance a_R c R₂ f ≠ 0 := by
    rw [chuInductorImpedance_def, chuInductance_def]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hfc : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
    have hL : ((a_R * R₂ / c : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero ha_R hR₂) hc)
    exact mul_ne_zero
      (mul_ne_zero Complex.I_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hfc)) hL
  have hR₂c : (R₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₂
  have hsum_ne : (R₂ : ℂ) + chuInductorImpedance a_R c R₂ f ≠ 0 := by
    intro h0
    have hre : ((R₂ : ℂ) + chuInductorImpedance a_R c R₂ f).re = R₂ := by
      rw [chuInductorImpedance_def,
        show (2 : ℂ) * (Real.pi : ℂ) * (f : ℂ) = ((2 * Real.pi * f : ℝ) : ℂ) by push_cast; ring]
      simp
    rw [h0, Complex.zero_re] at hre
    exact hR₂ hre.symm
  have hpar :
      chuParallelLRImpedance a_R c R₂ f =
        ((R₂ : ℂ) * chuInductorImpedance a_R c R₂ f) /
          ((R₂ : ℂ) + chuInductorImpedance a_R c R₂ f) := by
    rw [chuParallelLRImpedance_def]
    field_simp [hZL_ne, hR₂c, hsum_ne]
  rw [hpar]
  have hZL_eq :
      chuInductorImpedance a_R c R₂ f =
        Complex.I * (2 * Real.pi * f * (a_R * R₂ / c)) := by
    rw [chuInductorImpedance_def, chuInductance_def]; push_cast; ring
  rw [hZL_eq]
  exact chuReceiveParallelImpedance_from_parallelRL ha_R hc hR₂ f

/-- Friis current transfer ratio $\frac{c}{2\pi f d}\sqrt{\frac{G_{\mathrm{T}} G_{\mathrm{R}}
R_1}{R_2}}$ relating the receive current source magnitude $|I_s(f)|$ to $|I_{R_1}(f)|$. -/
noncomputable def friisCurrentRatio (c f d G_T G_R R₁ R₂ : ℝ) : ℝ :=
  c / (2 * Real.pi * f * d) * Real.sqrt (G_T * G_R * R₁ / R₂)

/-- Unfolding lemma for `friisCurrentRatio`. -/
theorem friisCurrentRatio_def (c f d G_T G_R R₁ R₂ : ℝ) :
    friisCurrentRatio c f d G_T G_R R₁ R₂ =
      c / (2 * Real.pi * f * d) * Real.sqrt (G_T * G_R * R₁ / R₂) := by rfl

/-- Friis' squared current magnitude equation:
$|I_s(f)|^2 = 4 |I_{R_1}(f)|^2 \left(\frac{c}{4\pi f d}\right)^2 G_{\mathrm{T}} G_{\mathrm{R}}
\frac{R_1}{R_2}$. -/
theorem friis_current_magnitude_sq {G_T G_R R₁ R₂ : ℝ}
    (hGT : 0 ≤ G_T) (hGR : 0 ≤ G_R) (hR₁ : 0 ≤ R₁) (hR₂ : 0 < R₂)
    (c f d : ℝ) (I_R1 : ℂ) :
    ‖(friisCurrentRatio c f d G_T G_R R₁ R₂ : ℂ) * I_R1‖ ^ 2 =
      4 * ‖I_R1‖ ^ 2 * (c / (4 * Real.pi * f * d)) ^ 2 * G_T * G_R * (R₁ / R₂) := by
  unfold friisCurrentRatio
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrad_nonneg : 0 ≤ G_T * G_R * R₁ / R₂ := by positivity
  rw [mul_pow, Real.sq_sqrt hrad_nonneg]; ring

/-- Far-field Chu mutual impedance
$Z_{\mathrm{RT}}^{\mathrm{Chu}}(f) = \left(\frac{j 2\pi f a_{\mathrm{T}}}{c + j 2\pi f
a_{\mathrm{T}}}\right) \frac{c}{2\pi f d}\sqrt{\frac{G_{\mathrm{T}} G_{\mathrm{R}} R_1}{R_2}}
\frac{j 2\pi f R_2}{j 2\pi f + c / a_{\mathrm{R}}}$. -/
noncomputable def chuFarFieldMutualImpedance
    (a_T a_R c d G_T G_R R₁ R₂ f : ℝ) : ℂ :=
  chuCurrentDividerFactor a_T c f *
    (friisCurrentRatio c f d G_T G_R R₁ R₂ : ℂ) *
    chuReceiveParallelImpedance a_R c R₂ f

/-- Unfolding lemma for `chuFarFieldMutualImpedance`. -/
theorem chuFarFieldMutualImpedance_def (a_T a_R c d G_T G_R R₁ R₂ f : ℝ) :
    chuFarFieldMutualImpedance a_T a_R c d G_T G_R R₁ R₂ f =
      chuCurrentDividerFactor a_T c f *
        (friisCurrentRatio c f d G_T G_R R₁ R₂ : ℂ) *
        chuReceiveParallelImpedance a_R c R₂ f := by rfl

/-- Circuit-theoretic derivation of the far-field Chu mutual impedance
$Z_{\mathrm{RT}}^{\mathrm{Chu}}(f) = V_2(f) / I_1(f)\big|_{I_2 = 0}$ from the parallel-$L R$ branch
laws of Chu's $\mathrm{TM}_1$ equivalent circuits and Friis current transfer: when the transmit
resistor current $I_{R_1}$ is governed by parallel $L_1 \parallel R_1$ current division
`I₁ * chuParallelLRImpedance a_T c R₁ f / R₁`, the receive Friis current source satisfies
`I_s = friisCurrentRatio c f d G_T G_R R₁ R₂ * I_R1`, and the open-circuit ($I_2 = 0$) receive
port voltage satisfies Ohm's law `V₂ = chuParallelLRImpedance a_R c R₂ f * I_s`, the ratio
$V_2 / I_1$ equals `chuFarFieldMutualImpedance`. -/
theorem chuFarFieldOpenCircuitVoltage_div_current
    {a_T a_R c R₁ R₂ f : ℝ}
    (ha_T : a_T ≠ 0) (ha_R : a_R ≠ 0) (hc : c ≠ 0) (hR₁ : R₁ ≠ 0) (hR₂ : R₂ ≠ 0) (hf : f ≠ 0)
    (d G_T G_R : ℝ) {I₁ I_R1 I_s V₂ : ℂ} (hI₁ : I₁ ≠ 0)
    (hI_R1 : I_R1 = I₁ * chuParallelLRImpedance a_T c R₁ f / (R₁ : ℂ))
    (hI_s : I_s = (friisCurrentRatio c f d G_T G_R R₁ R₂ : ℂ) * I_R1)
    (hV₂ : V₂ = chuParallelLRImpedance a_R c R₂ f * I_s) :
    V₂ / I₁ = chuFarFieldMutualImpedance a_T a_R c d G_T G_R R₁ R₂ f := by
  rw [hV₂, hI_s, hI_R1,
    (chuParallelLRImpedance_div_R_eq_chuResistorCurrent ha_T hc hR₁ hf I₁).2,
    chuParallelLRImpedance_eq_chuReceiveParallelImpedance ha_R hc hR₂ hf,
    chuResistorCurrent_def, chuFarFieldMutualImpedance_def]
  calc
    chuReceiveParallelImpedance a_R c R₂ f *
        ((friisCurrentRatio c f d G_T G_R R₁ R₂ : ℂ) *
          (I₁ * chuCurrentDividerFactor a_T c f)) / I₁
      = (chuCurrentDividerFactor a_T c f *
          (friisCurrentRatio c f d G_T G_R R₁ R₂ : ℂ) *
          chuReceiveParallelImpedance a_R c R₂ f) * I₁ / I₁ := by ring
    _ = chuCurrentDividerFactor a_T c f *
          (friisCurrentRatio c f d G_T G_R R₁ R₂ : ℂ) *
          chuReceiveParallelImpedance a_R c R₂ f := mul_div_cancel_right₀ _ hI₁

/-- The far-field Chu mutual impedance is strictly nonzero for all positive physical parameters. -/
theorem chuFarFieldMutualImpedance_ne_zero
    {a_T a_R c d G_T G_R R₁ R₂ f : ℝ}
    (ha_T : 0 < a_T) (ha_R : 0 < a_R) (hc : 0 < c) (hd : 0 < d)
    (hGT : 0 < G_T) (hGR : 0 < G_R) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hf : 0 < f) :
    chuFarFieldMutualImpedance a_T a_R c d G_T G_R R₁ R₂ f ≠ 0 := by
  unfold chuFarFieldMutualImpedance chuCurrentDividerFactor friisCurrentRatio
    chuReceiveParallelImpedance
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv_num : Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ) * (a_T : ℂ)) ≠ 0 := by
    have : (2 * Real.pi * f * a_T : ℝ) ≠ 0 := by positivity
    exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast this)
  have hdiv_den : (c : ℂ) + Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ) * (a_T : ℂ)) ≠ 0 := by
    intro h0
    have hre : ((c : ℂ) + Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ) * (a_T : ℂ))).re = c := by
      rw [show (2 * (Real.pi : ℂ) * (f : ℂ) * (a_T : ℂ)) =
        ((2 * Real.pi * f * a_T : ℝ) : ℂ) by push_cast; ring]; simp
    rw [h0, Complex.zero_re] at hre; linarith
  have hfriis_pos : 0 < c / (2 * Real.pi * f * d) * Real.sqrt (G_T * G_R * R₁ / R₂) := by
    positivity
  have hpar_num : Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ) * (R₂ : ℂ)) ≠ 0 := by
    have : (2 * Real.pi * f * R₂ : ℝ) ≠ 0 := by positivity
    exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast this)
  have hpar_den : Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ)) + ((c / a_R : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have hre :
        (Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ)) + ((c / a_R : ℝ) : ℂ)).re = c / a_R := by
      rw [show (2 * (Real.pi : ℂ) * (f : ℂ)) = ((2 * Real.pi * f : ℝ) : ℂ) by push_cast; ring]
      simp
    rw [h0, Complex.zero_re] at hre
    linarith [div_pos hc ha_R]
  exact mul_ne_zero
    (mul_ne_zero (div_ne_zero hdiv_num hdiv_den) (Complex.ofReal_ne_zero.mpr hfriis_pos.ne'))
    (div_ne_zero hpar_num hpar_den)

/-- Far-field distance attenuation: as the separation distance $d \to \infty$, the magnitude of
`chuFarFieldMutualImpedance` converges to $0$. -/
theorem tendsto_norm_chuFarFieldMutualImpedance_atTop
    (a_T a_R c G_T G_R R₁ R₂ f : ℝ) :
    Filter.Tendsto
      (fun d : ℝ ↦ ‖chuFarFieldMutualImpedance a_T a_R c d G_T G_R R₁ R₂ f‖)
      Filter.atTop (nhds 0) := by
  set K : ℝ :=
    ‖chuCurrentDividerFactor a_T c f‖ *
      |c / (2 * Real.pi * f) * Real.sqrt (G_T * G_R * R₁ / R₂)| *
      ‖chuReceiveParallelImpedance a_R c R₂ f‖
  have htend : Filter.Tendsto (fun d : ℝ ↦ K * d⁻¹) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with d hd
  rw [chuFarFieldMutualImpedance_def, friisCurrentRatio_def, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have hsplit :
      c / (2 * Real.pi * f * d) * Real.sqrt (G_T * G_R * R₁ / R₂) =
        (c / (2 * Real.pi * f) * Real.sqrt (G_T * G_R * R₁ / R₂)) * d⁻¹ := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hsplit, abs_mul, abs_inv, abs_of_nonneg hd]
  dsimp [K]
  ring

/-- Two-port SISO far-field impedance matrix $\mathbf{Z}_{\mathrm{SISO}}^{\mathrm{FF}}$ of two
Chu $\mathrm{TM}_1$ electric antennas under the unilateral approximation $Z_{\mathrm{TR}} = 0$. -/
noncomputable def chuFarFieldImpedanceMatrix
    (a_T a_R c d G_T G_R R₁ R₂ f : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  twoPortImpedanceMatrix
    (chuImpedance a_T c R₁ f)
    0
    (chuFarFieldMutualImpedance a_T a_R c d G_T G_R R₁ R₂ f)
    (chuImpedance a_R c R₂ f)

/-- Unfolding lemma for `chuFarFieldImpedanceMatrix`. -/
theorem chuFarFieldImpedanceMatrix_def
    (a_T a_R c d G_T G_R R₁ R₂ f : ℝ) :
    chuFarFieldImpedanceMatrix a_T a_R c d G_T G_R R₁ R₂ f =
      twoPortImpedanceMatrix
        (chuImpedance a_T c R₁ f)
        0
        (chuFarFieldMutualImpedance a_T a_R c d G_T G_R R₁ R₂ f)
        (chuImpedance a_R c R₂ f) := by rfl

/-- Under positive physical parameters, the unilateral far-field SISO impedance matrix
`chuFarFieldImpedanceMatrix` is neither symmetric nor diagonal. -/
theorem not_isSymm_and_not_isDiag_chuFarFieldImpedanceMatrix
    {a_T a_R c d G_T G_R R₁ R₂ f : ℝ}
    (ha_T : 0 < a_T) (ha_R : 0 < a_R) (hc : 0 < c) (hd : 0 < d)
    (hGT : 0 < G_T) (hGR : 0 < G_R) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hf : 0 < f) :
    ¬ (chuFarFieldImpedanceMatrix a_T a_R c d G_T G_R R₁ R₂ f).IsSymm ∧
      ¬ (chuFarFieldImpedanceMatrix a_T a_R c d G_T G_R R₁ R₂ f).IsDiag := by
  have hne := chuFarFieldMutualImpedance_ne_zero ha_T ha_R hc hd hGT hGR hR₁ hR₂ hf
  rw [chuFarFieldImpedanceMatrix_def, isSymm_twoPortImpedanceMatrix_iff,
    isDiag_twoPortImpedanceMatrix_iff]
  exact ⟨fun h ↦ hne h.symm, fun h ↦ hne h.2⟩

end Papers.arxiv_2111_08928
