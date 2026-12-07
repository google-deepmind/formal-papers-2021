module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Khuri, Gilbert Weinstein, Sumio
   Yamada, "Balancing Static Vacuum Black Holes with Signed Masses in 4 and 5 Dimensions",
   arXiv:2105.13260 (v2), https://arxiv.org/abs/2105.13260, DOI:
   https://doi.org/10.1103/PhysRevD.104.044063. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13260.BalancingSaturn5D

/-!
# Balancing Two Spherical Horizons Surrounding a Spherical NMS in 5D (Section 7.3)

Constructs the genuine 5D static bi-axisymmetric vacuum spacetime consisting of two spherical
horizons (`m₁, m₃ > 0`) surrounding a spherical negative-mass singularity (`m₂ < 0`), proves exact
logarithmic angle defects on all four axis rods (including `b₂` and `b₃`), resolves Erratum #3,
and constructs an explicit balanced solution with strictly positive ADM/Komar mass.

## Main declarations

- **Section 7.3 (Two spherical horizons + spherical NMS)**: `threeSphere5DU`, `threeSphere5DV`,
  `threeSphere5DAlpha`, `threeSphere5DU_def`, `threeSphere5DV_def`, `threeSphere5DAlpha_def`,
  `threeSphere5DU_eq`, `threeSphere5DV_eq`, `threeSphere5DLapsePot_eq`,
  `isWp5VacuumOn_threeSphere5D`, `hasWp5LogAngleDefect10At_threeSphere5D_north`,
  `hasWp5LogAngleDefect01At_threeSphere5D_south`, `hasWp5LogAngleDefect01At_threeSphere5D_gamma2`,
  `hasWp5LogAngleDefect10At_threeSphere5D_gamma3`, `threeSphere5D_gamma2_symm_repaired`,
  `threeSphere5D_gamma2_symm_printed_counterexample`, `threeSphere5D_balanced`,
  `tendsto_wp5KomarSphereIntegral_threeSphere5D`, `threeSphere5D_balanced_pos_mass`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 7.3 (lines 1445–1503), ``, ``, ``:
  balancing two spherical horizons surrounding a spherical NMS with positive ADM mass.

## Formalization Notes

- In Section 7.3 (line 1500), the dimensionless denominator of $b_1 - b_2$ prints $(1 + \mu_1)$
  instead of $(1 + \mu_2)$ (obtained by substituting $\ell_2 = \ell_3 = \ell$, $m_1 = m_3 =
  \mu_1 \ell$, $|m_2| = \mu_2 \ell$ into `\eqref{4623891}`: $\ell + \ell + 2|m_2| =
  2\ell(1 + \mu_2)$ cancels against half of the factor $8$). The two expressions agree when
  $\mu_1 = \mu_2$ (which is where balancing is found), so the existence conclusion is
  unaffected. `threeSphere5D_gamma2_symm_repaired` proves the exact symmetric formula with
  $(1 + \mu_2)$ and `threeSphere5D_gamma2_symm_printed_counterexample` proves the printed
  expression disagrees at $\mu_1 = 1$, $\mu_2 = 2$.
-/

public section

open scoped BigOperators ContDiff Topology
open Filter Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. Two Spherical Horizons Surrounding a Spherical NMS (Section 7.3) -/

section ThreeSphere5D

private theorem pw3_3s_sum : ∑ i : Fin 3, (![-1, 1, -1] : Fin 3 → ℝ) i = -1 := by
  simp [Fin.sum_univ_three]

private theorem qw3_3s_sum : ∑ j : Fin 3, (![1, -1, 1] : Fin 3 → ℝ) j = 1 := by
  simp [Fin.sum_univ_three]

/-- North poles `(n₃, n₂, n₁)` of the three-sphere configuration with `m₁, m₃ > 0`, `am₂ =
|m₂| > 0`, and interior rod lengths `ℓ₂, ℓ₃ > 0`. -/
noncomputable def threeSphere5DA (m₁ am₂ m₃ ℓ₂ ℓ₃ : ℝ) : Fin 3 → ℝ :=
  ![m₃, ℓ₃ + 2 * am₂ + m₃, ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃]

/-- South poles `(s₃, s₂, s₁)` of the three-sphere configuration with `m₁, m₃ > 0`, `am₂ =
|m₂| > 0`, and interior rod lengths `ℓ₂, ℓ₃ > 0`. -/
noncomputable def threeSphere5DC (am₂ m₃ ℓ₂ ℓ₃ : ℝ) : Fin 3 → ℝ :=
  ![-m₃, ℓ₃ + m₃, ℓ₂ + ℓ₃ + 2 * am₂ + m₃]

theorem threeSphere5DA_def (m₁ am₂ m₃ ℓ₂ ℓ₃ : ℝ) :
    threeSphere5DA m₁ am₂ m₃ ℓ₂ ℓ₃ =
      ![m₃, ℓ₃ + 2 * am₂ + m₃, ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃] := by rfl

theorem threeSphere5DC_def (am₂ m₃ ℓ₂ ℓ₃ : ℝ) :
    threeSphere5DC am₂ m₃ ℓ₂ ℓ₃ = ![-m₃, ℓ₃ + m₃, ℓ₂ + ℓ₃ + 2 * am₂ + m₃] := by rfl

/-- Potential $u(\rho, z) = G_{\Gamma_1} + G_{\Gamma_3 \cup \Gamma_s^2}$ of the two-horizon
plus spherical-NMS configuration. -/
noncomputable def threeSphere5DU (m₁ am₂ m₃ ℓ₂ ℓ₃ : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboU Finset.univ ![-1, 1, -1] (threeSphere5DA m₁ am₂ m₃ ℓ₂ ℓ₃)

/-- Potential $v(\rho, z) = G_{\Gamma_2 \cup \Gamma_s^2} + G_{\Gamma_4}$ of the two-horizon
plus spherical-NMS configuration. -/
noncomputable def threeSphere5DV (am₂ m₃ ℓ₂ ℓ₃ : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboV Finset.univ ![1, -1, 1] (threeSphere5DC am₂ m₃ ℓ₂ ℓ₃)

/-- Exact conformal factor $\alpha(\rho, z)$ of the two-horizon plus spherical-NMS
configuration. -/
noncomputable def threeSphere5DAlpha (m₁ am₂ m₃ ℓ₂ ℓ₃ : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboAlpha Finset.univ Finset.univ
    ![-1, 1, -1] (threeSphere5DA m₁ am₂ m₃ ℓ₂ ℓ₃)
    ![1, -1, 1] (threeSphere5DC am₂ m₃ ℓ₂ ℓ₃)

theorem threeSphere5DU_def (m₁ am₂ m₃ ℓ₂ ℓ₃ : ℝ) (p : ℝ × ℝ) :
    threeSphere5DU m₁ am₂ m₃ ℓ₂ ℓ₃ p =
      wp5RayComboU Finset.univ ![-1, 1, -1] (threeSphere5DA m₁ am₂ m₃ ℓ₂ ℓ₃) p := by rfl

theorem threeSphere5DV_def (am₂ m₃ ℓ₂ ℓ₃ : ℝ) (p : ℝ × ℝ) :
    threeSphere5DV am₂ m₃ ℓ₂ ℓ₃ p =
      wp5RayComboV Finset.univ ![1, -1, 1] (threeSphere5DC am₂ m₃ ℓ₂ ℓ₃) p := by rfl

theorem threeSphere5DAlpha_def (m₁ am₂ m₃ ℓ₂ ℓ₃ : ℝ) (p : ℝ × ℝ) :
    threeSphere5DAlpha m₁ am₂ m₃ ℓ₂ ℓ₃ p =
      wp5RayComboAlpha Finset.univ Finset.univ
        ![-1, 1, -1] (threeSphere5DA m₁ am₂ m₃ ℓ₂ ℓ₃)
        ![1, -1, 1] (threeSphere5DC am₂ m₃ ℓ₂ ℓ₃) p := by rfl

/-- Explicit Green's-function expansion of $u$ for $\rho > 0$:
$u = G_{\{z > n_1\}} + G_{\{n_3 < z < n_2\}}$. -/
theorem threeSphere5DU_eq {m₁ am₂ m₃ ℓ₂ ℓ₃ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    threeSphere5DU m₁ am₂ m₃ ℓ₂ ℓ₃ p =
      upperRayGreen (ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃) p +
        intervalGreen m₃ (ℓ₃ + 2 * am₂ + m₃) p := by
  have hpart := lowerRayGreen_add_upperRayGreen (a := ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃) hp
  rw [threeSphere5DU_def, wp5RayComboU_def, lowerRayCombo_def, threeSphere5DA_def,
    Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [intervalGreen_def]; linarith

/-- Explicit Green's-function expansion of $v$:
$v = G_{\{s_2 < z < s_1\}} + G_{\{z < s_3\}}$. -/
theorem threeSphere5DV_eq (am₂ m₃ ℓ₂ ℓ₃ : ℝ) (p : ℝ × ℝ) :
    threeSphere5DV am₂ m₃ ℓ₂ ℓ₃ p =
      intervalGreen (ℓ₃ + m₃) (ℓ₂ + ℓ₃ + 2 * am₂ + m₃) p + lowerRayGreen (-m₃) p := by
  rw [threeSphere5DV_def, wp5RayComboV_def, lowerRayCombo_def, threeSphere5DC_def,
    Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [intervalGreen_def]; ring

/-- Exact lapse potential identity $U = u + v - 2 \log \rho$ showing `threeSphere5D` equals
`wp5SuperpositionLapsePot` with two horizon rods $(s_3, n_3)$, $(s_1, n_1)$ and one spherical NMS
rod $(s_2, n_2)$. -/
theorem threeSphere5DLapsePot_eq {m₁ am₂ m₃ ℓ₂ ℓ₃ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    threeSphere5DU m₁ am₂ m₃ ℓ₂ ℓ₃ p + threeSphere5DV am₂ m₃ ℓ₂ ℓ₃ p - 2 * Real.log p.1 =
      wp5SuperpositionLapsePot (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 1))
        ![-m₃, ℓ₂ + ℓ₃ + 2 * am₂ + m₃] ![m₃, ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃]
        (fun _ ↦ ℓ₃ + m₃) (fun _ ↦ ℓ₃ + 2 * am₂ + m₃) p := by
  rw [threeSphere5DU_eq hp, threeSphere5DV_eq, wp5SuperpositionLapsePot_def, Fin.sum_univ_two]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hpart := lowerRayGreen_add_upperRayGreen (a := ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃) hp
  rw [zAxisGreen_def] at hpart
  rw [intervalGreen_def, intervalGreen_def, intervalGreen_def, intervalGreen_def,
    intervalGreen_def]
  linarith

/-- Vacuum verification of `(threeSphere5DU, threeSphere5DV, threeSphere5DAlpha)` on
`meridionalHalfPlane`. -/
theorem isWp5VacuumOn_threeSphere5D (m₁ am₂ m₃ ℓ₂ ℓ₃ : ℝ) :
    IsWp5VacuumOn meridionalHalfPlane (threeSphere5DU m₁ am₂ m₃ ℓ₂ ℓ₃)
      (threeSphere5DV am₂ m₃ ℓ₂ ℓ₃) (threeSphere5DAlpha m₁ am₂ m₃ ℓ₂ ℓ₃) :=
  isWp5VacuumOn_wp5RayCombo Finset.univ Finset.univ
    ![-1, 1, -1] (threeSphere5DA m₁ am₂ m₃ ℓ₂ ℓ₃)
    ![1, -1, 1] (threeSphere5DC am₂ m₃ ℓ₂ ℓ₃) pw3_3s_sum qw3_3s_sum

/-- Vanishing $(1, 0)$ logarithmic angle defect $b_1 = 0$ on the semi-infinite north axis rod
$\Gamma_1 = (n_1, \infty)$ of the three-sphere configuration. -/
theorem hasWp5LogAngleDefect10At_threeSphere5D_north {m₁ am₂ m₃ ℓ₂ ℓ₃ z : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < am₂) (hm₃ : 0 < m₃) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃)
    (hz : ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃ < z) :
    HasWp5LogAngleDefect10At (threeSphere5DU m₁ am₂ m₃ ℓ₂ ℓ₃)
      (threeSphere5DAlpha m₁ am₂ m₃ ℓ₂ ℓ₃) z 0 :=
  hasWp5LogAngleDefect10At_wp5RayCombo_north Finset.univ Finset.univ
    ![-1, 1, -1] (threeSphere5DA m₁ am₂ m₃ ℓ₂ ℓ₃)
    ![1, -1, 1] (threeSphere5DC am₂ m₃ ℓ₂ ℓ₃) pw3_3s_sum qw3_3s_sum
    (fun i _ ↦ by fin_cases i <;> dsimp [threeSphere5DA] <;> linarith)
    (fun j _ ↦ by fin_cases j <;> dsimp [threeSphere5DC] <;> linarith)

/-- Vanishing $(0, 1)$ logarithmic angle defect $b_4 = 0$ on the semi-infinite south axis rod
$\Gamma_4 = (-\infty, s_3)$ of the three-sphere configuration. -/
theorem hasWp5LogAngleDefect01At_threeSphere5D_south {m₁ am₂ m₃ ℓ₂ ℓ₃ z : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < am₂) (hm₃ : 0 < m₃) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃) (hz : z < -m₃) :
    HasWp5LogAngleDefect01At (threeSphere5DV am₂ m₃ ℓ₂ ℓ₃)
      (threeSphere5DAlpha m₁ am₂ m₃ ℓ₂ ℓ₃) z 0 :=
  hasWp5LogAngleDefect01At_wp5RayCombo_south Finset.univ Finset.univ
    ![-1, 1, -1] (threeSphere5DA m₁ am₂ m₃ ℓ₂ ℓ₃)
    ![1, -1, 1] (threeSphere5DC am₂ m₃ ℓ₂ ℓ₃) pw3_3s_sum qw3_3s_sum
    (fun i _ ↦ by fin_cases i <;> dsimp [threeSphere5DA] <;> linarith)
    (fun j _ ↦ by fin_cases j <;> dsimp [threeSphere5DC] <;> linarith)

/-- Exact $(0, 1)$ logarithmic angle defect $b_2$ along $\Gamma_2 = (n_2, s_1)$, matching
$b_1 - b_2 = -b_2$ in the three-sphere propagation formula. -/
theorem hasWp5LogAngleDefect01At_threeSphere5D_gamma2 {m₁ am₂ m₃ ℓ₂ ℓ₃ z : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < am₂) (hm₃ : 0 < m₃) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃)
    (hz₁ : ℓ₃ + 2 * am₂ + m₃ < z) (hz₂ : z < ℓ₂ + ℓ₃ + 2 * am₂ + m₃) :
    HasWp5LogAngleDefect01At (threeSphere5DV am₂ m₃ ℓ₂ ℓ₃)
      (threeSphere5DAlpha m₁ am₂ m₃ ℓ₂ ℓ₃) z
      (-(1 / 2) * Real.log ((ℓ₂ * (ℓ₂ + 2 * m₁ + 2 * am₂) *
          (ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂) ^ 2 * (ℓ₂ + ℓ₃ + 2 * am₂ + 2 * m₃) ^ 2) /
        ((ℓ₂ + 2 * m₁) ^ 2 * (ℓ₂ + 2 * am₂) ^ 2 * (ℓ₂ + ℓ₃ + 2 * am₂) *
          (ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + 2 * m₃)))) := by
  have h := hasWp5LogAngleDefect01At_fin3_21
    (a := threeSphere5DA m₁ am₂ m₃ ℓ₂ ℓ₃) (c := threeSphere5DC am₂ m₃ ℓ₂ ℓ₃) (z := z)
    (by dsimp [threeSphere5DA]; linarith) (by dsimp [threeSphere5DA]; exact hz₁)
    (by dsimp [threeSphere5DA]; linarith) (by dsimp [threeSphere5DC]; linarith)
    (by dsimp [threeSphere5DC]; linarith) (by dsimp [threeSphere5DC]; exact hz₂)
  dsimp only [threeSphere5DA, threeSphere5DC, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h
  have hsimp : (((ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃ - m₃) ^ 2 *
        (ℓ₂ + ℓ₃ + 2 * am₂ + m₃ - -m₃) ^ 2 *
        (ℓ₂ + ℓ₃ + 2 * am₂ + m₃ - (ℓ₃ + 2 * am₂ + m₃)) *
        (ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃ - (ℓ₃ + m₃))) /
        ((ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃ - (ℓ₃ + 2 * am₂ + m₃)) ^ 2 *
          (ℓ₂ + ℓ₃ + 2 * am₂ + m₃ - (ℓ₃ + m₃)) ^ 2 *
          (ℓ₂ + ℓ₃ + 2 * am₂ + m₃ - m₃) *
          (ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃ - -m₃))) =
      (ℓ₂ * (ℓ₂ + 2 * m₁ + 2 * am₂) * (ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂) ^ 2 *
          (ℓ₂ + ℓ₃ + 2 * am₂ + 2 * m₃) ^ 2) /
        ((ℓ₂ + 2 * m₁) ^ 2 * (ℓ₂ + 2 * am₂) ^ 2 * (ℓ₂ + ℓ₃ + 2 * am₂) *
          (ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + 2 * m₃)) := by
    have hd : (ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃ - (ℓ₃ + 2 * am₂ + m₃)) ^ 2 *
        (ℓ₂ + ℓ₃ + 2 * am₂ + m₃ - (ℓ₃ + m₃)) ^ 2 *
        (ℓ₂ + ℓ₃ + 2 * am₂ + m₃ - m₃) *
        (ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃ - -m₃) ≠ 0 := by
      have ha : ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃ - (ℓ₃ + 2 * am₂ + m₃) = ℓ₂ + 2 * m₁ := by ring
      have hb : ℓ₂ + ℓ₃ + 2 * am₂ + m₃ - (ℓ₃ + m₃) = ℓ₂ + 2 * am₂ := by ring
      have hc : ℓ₂ + ℓ₃ + 2 * am₂ + m₃ - m₃ = ℓ₂ + ℓ₃ + 2 * am₂ := by ring
      have he : ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃ - -m₃ =
          ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + 2 * m₃ := by ring
      rw [ha, hb, hc, he]; positivity
    rw [div_eq_div_iff hd (by positivity)]; ring
  rwa [hsimp] at h

/-- Exact $(1, 0)$ logarithmic angle defect $b_3$ along $\Gamma_3 = (n_3, s_2)$ of the
three-sphere configuration. -/
theorem hasWp5LogAngleDefect10At_threeSphere5D_gamma3 {m₁ am₂ m₃ ℓ₂ ℓ₃ z : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < am₂) (hm₃ : 0 < m₃) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃)
    (hz₁ : m₃ < z) (hz₂ : z < ℓ₃ + m₃) :
    HasWp5LogAngleDefect10At (threeSphere5DU m₁ am₂ m₃ ℓ₂ ℓ₃)
      (threeSphere5DAlpha m₁ am₂ m₃ ℓ₂ ℓ₃) z
      ((1 / 2) * Real.log (((ℓ₃ + 2 * am₂) ^ 2 * (ℓ₃ + 2 * m₃) ^ 2 *
          (ℓ₂ + ℓ₃ + 2 * am₂) * (ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + 2 * m₃)) /
        ((ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂) ^ 2 * (ℓ₂ + ℓ₃ + 2 * am₂ + 2 * m₃) ^ 2 *
          ℓ₃ * (ℓ₃ + 2 * m₃ + 2 * am₂)))) := by
  have h := hasWp5LogAngleDefect10At_fin3_12
    (a := threeSphere5DA m₁ am₂ m₃ ℓ₂ ℓ₃) (c := threeSphere5DC am₂ m₃ ℓ₂ ℓ₃) (z := z)
    (by dsimp [threeSphere5DA]; exact hz₁) (by dsimp [threeSphere5DA]; linarith)
    (by dsimp [threeSphere5DA]; linarith) (by dsimp [threeSphere5DC]; linarith)
    (by dsimp [threeSphere5DC]; exact hz₂) (by dsimp [threeSphere5DC]; linarith)
  dsimp only [threeSphere5DA, threeSphere5DC, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h
  have hsimp : (((ℓ₃ + 2 * am₂ + m₃ - m₃) ^ 2 * (ℓ₃ + m₃ - -m₃) ^ 2 *
        (ℓ₂ + ℓ₃ + 2 * am₂ + m₃ - m₃) * (ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃ - -m₃)) /
        ((ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃ - m₃) ^ 2 *
          (ℓ₂ + ℓ₃ + 2 * am₂ + m₃ - -m₃) ^ 2 *
          (ℓ₃ + m₃ - m₃) * (ℓ₃ + 2 * am₂ + m₃ - -m₃))) =
      ((ℓ₃ + 2 * am₂) ^ 2 * (ℓ₃ + 2 * m₃) ^ 2 *
          (ℓ₂ + ℓ₃ + 2 * am₂) * (ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + 2 * m₃)) /
        ((ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂) ^ 2 * (ℓ₂ + ℓ₃ + 2 * am₂ + 2 * m₃) ^ 2 *
          ℓ₃ * (ℓ₃ + 2 * m₃ + 2 * am₂)) := by
    have hd : (ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃ - m₃) ^ 2 *
        (ℓ₂ + ℓ₃ + 2 * am₂ + m₃ - -m₃) ^ 2 *
        (ℓ₃ + m₃ - m₃) * (ℓ₃ + 2 * am₂ + m₃ - -m₃) ≠ 0 := by
      have ha : ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃ - m₃ = ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ := by ring
      have hb : ℓ₂ + ℓ₃ + 2 * am₂ + m₃ - -m₃ = ℓ₂ + ℓ₃ + 2 * am₂ + 2 * m₃ := by ring
      have hc : ℓ₃ + m₃ - m₃ = ℓ₃ := by ring
      have he : ℓ₃ + 2 * am₂ + m₃ - -m₃ = ℓ₃ + 2 * m₃ + 2 * am₂ := by ring
      rw [ha, hb, hc, he]; positivity
    rw [div_eq_div_iff hd (by positivity)]; ring
  rwa [hsimp] at h

/-- Erratum #3 repaired formula: under symmetry $\ell_2 = \ell_3 = \ell$, $m_1 = m_3 = \mu_1 \ell$,
$|m_2| = \mu_2 \ell$, the logarithmic angle defect quotient in $b_1 - b_2$ equals
$\frac{4 (1 + \mu_1 + \mu_2)^4 (1 + 2\mu_1 + 2\mu_2)}{(1 + 2\mu_1)^2 (1 + 2\mu_2)^2 (1 + \mu_2)
(1 + 2\mu_1 + \mu_2)}$ with $(1 + \mu_2)$ rather than $(1 + \mu_1)$ in the denominator. -/
theorem threeSphere5D_gamma2_symm_repaired {ℓ μ₁ μ₂ : ℝ} (hℓ : 0 < ℓ) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) :
    let m₁ := μ₁ * ℓ
    let am₂ := μ₂ * ℓ
    (ℓ * (ℓ + 2 * m₁ + 2 * am₂) * (ℓ + ℓ + 2 * m₁ + 2 * am₂) ^ 2 *
        (ℓ + ℓ + 2 * am₂ + 2 * m₁) ^ 2) /
      ((ℓ + 2 * m₁) ^ 2 * (ℓ + 2 * am₂) ^ 2 * (ℓ + ℓ + 2 * am₂) *
        (ℓ + ℓ + 2 * m₁ + 2 * am₂ + 2 * m₁)) =
      (4 * (1 + μ₁ + μ₂) ^ 4 * (1 + 2 * μ₁ + 2 * μ₂)) /
        ((1 + 2 * μ₁) ^ 2 * (1 + 2 * μ₂) ^ 2 * (1 + μ₂) * (1 + 2 * μ₁ + μ₂)) := by
  intro m₁ am₂
  have hd₁ : (ℓ + 2 * m₁) ^ 2 * (ℓ + 2 * am₂) ^ 2 * (ℓ + ℓ + 2 * am₂) *
      (ℓ + ℓ + 2 * m₁ + 2 * am₂ + 2 * m₁) ≠ 0 := by positivity
  have hd₂ : (1 + 2 * μ₁) ^ 2 * (1 + 2 * μ₂) ^ 2 * (1 + μ₂) * (1 + 2 * μ₁ + μ₂) ≠ 0 := by
    positivity
  rw [div_eq_div_iff hd₁ hd₂]
  dsimp only [m₁, am₂]; ring

/-- Erratum #3 counterexample: at $\mu_1 = 1$, $\mu_2 = 2$, the printed denominator factor
$(1 + \mu_1)$ disagrees with the exact $(1 + \mu_2)$ factor (whereas they agree when
$\mu_1 = \mu_2$). -/
theorem threeSphere5D_gamma2_symm_printed_counterexample :
    ((4 * (1 + (1 : ℝ) + 2) ^ 4 * (1 + 2 * 1 + 2 * 2)) /
      ((1 + 2 * 1) ^ 2 * (1 + 2 * 2) ^ 2 * (1 + 2) * (1 + 2 * 1 + 2))) ≠
    ((4 * (1 + (1 : ℝ) + 2) ^ 4 * (1 + 2 * 1 + 2 * 2)) /
      ((1 + 2 * 1) ^ 2 * (1 + 2 * 2) ^ 2 * (1 + 1) * (1 + 2 * 1 + 2))) := by
  norm_num

/-- Complete symmetric three-sphere balancing theorem: for $\ell > 0$ and $m_1 = m_3 = |m_2| =
(2 + \sqrt{5}) \ell$, all four axis rods $\Gamma_1, \Gamma_2, \Gamma_3, \Gamma_4$ of
`(threeSphere5DU, threeSphere5DV, threeSphere5DAlpha)` are free of conical singularities
($b_1 = b_2 = b_3 = b_4 = 0$). -/
theorem threeSphere5D_balanced {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let m := (2 + Real.sqrt 5) * ℓ
    IsWp5VacuumOn meridionalHalfPlane (threeSphere5DU m m m ℓ ℓ) (threeSphere5DV m m ℓ ℓ)
        (threeSphere5DAlpha m m m ℓ ℓ) ∧
      (∀ z > 2 * ℓ + 5 * m,
        HasWp5LogAngleDefect10At (threeSphere5DU m m m ℓ ℓ)
          (threeSphere5DAlpha m m m ℓ ℓ) z 0) ∧
      (∀ z ∈ Ioo (ℓ + 3 * m) (2 * ℓ + 3 * m),
        HasWp5LogAngleDefect01At (threeSphere5DV m m ℓ ℓ)
          (threeSphere5DAlpha m m m ℓ ℓ) z 0) ∧
      (∀ z ∈ Ioo m (ℓ + m),
        HasWp5LogAngleDefect10At (threeSphere5DU m m m ℓ ℓ)
          (threeSphere5DAlpha m m m ℓ ℓ) z 0) ∧
      (∀ z < -m,
        HasWp5LogAngleDefect01At (threeSphere5DV m m ℓ ℓ)
          (threeSphere5DAlpha m m m ℓ ℓ) z 0) := by
  intro m
  have hm : 0 < m := mul_pos (by positivity) hℓ
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hmu : 4 * (1 + (2 + Real.sqrt 5) + (2 + Real.sqrt 5)) ^ 4 *
      (1 + 2 * (2 + Real.sqrt 5) + 2 * (2 + Real.sqrt 5)) =
      (1 + 2 * (2 + Real.sqrt 5)) ^ 2 * (1 + 2 * (2 + Real.sqrt 5)) ^ 2 *
        (1 + (2 + Real.sqrt 5)) * (1 + 2 * (2 + Real.sqrt 5) + (2 + Real.sqrt 5)) := by
    set μ : ℝ := 2 + Real.sqrt 5
    have hq : 4 * (1 + 4 * μ) = (1 + μ) * (1 + 3 * μ) := by
      have hsub : μ ^ 2 - 4 * μ - 1 = 0 := by dsimp [μ]; linear_combination hsq5
      linear_combination -3 * hsub
    have heq1 : 4 * (1 + μ + μ) ^ 4 * (1 + 2 * μ + 2 * μ) =
        (1 + 2 * μ) ^ 4 * (4 * (1 + 4 * μ)) := by ring
    have heq2 : (1 + 2 * μ) ^ 2 * (1 + 2 * μ) ^ 2 * (1 + μ) * (1 + 2 * μ + μ) =
        (1 + 2 * μ) ^ 4 * ((1 + μ) * (1 + 3 * μ)) := by ring
    rw [heq1, heq2, hq]
  have hsymm := threeSphere5D_gamma2_symm_repaired hℓ (by positivity : 0 < 2 + Real.sqrt 5)
    (by positivity : 0 < 2 + Real.sqrt 5)
  have hsymm_one : (4 * (1 + (2 + Real.sqrt 5) + (2 + Real.sqrt 5)) ^ 4 *
      (1 + 2 * (2 + Real.sqrt 5) + 2 * (2 + Real.sqrt 5))) /
      ((1 + 2 * (2 + Real.sqrt 5)) ^ 2 * (1 + 2 * (2 + Real.sqrt 5)) ^ 2 *
        (1 + (2 + Real.sqrt 5)) * (1 + 2 * (2 + Real.sqrt 5) + (2 + Real.sqrt 5))) = 1 := by
    rw [div_eq_one_iff_eq (by positivity)]
    exact hmu
  have hfrac2 : (ℓ * (ℓ + 2 * m + 2 * m) * (ℓ + ℓ + 2 * m + 2 * m) ^ 2 *
      (ℓ + ℓ + 2 * m + 2 * m) ^ 2) /
      ((ℓ + 2 * m) ^ 2 * (ℓ + 2 * m) ^ 2 * (ℓ + ℓ + 2 * m) *
        (ℓ + ℓ + 2 * m + 2 * m + 2 * m)) = 1 := by
    simpa [m] using hsymm.trans hsymm_one
  have hfrac3 : ((ℓ + 2 * m) ^ 2 * (ℓ + 2 * m) ^ 2 * (ℓ + ℓ + 2 * m) *
      (ℓ + ℓ + 2 * m + 2 * m + 2 * m)) /
      ((ℓ + ℓ + 2 * m + 2 * m) ^ 2 * (ℓ + ℓ + 2 * m + 2 * m) ^ 2 * ℓ *
        (ℓ + 2 * m + 2 * m)) = 1 := by
    have hd : (ℓ + ℓ + 2 * m + 2 * m) ^ 2 * (ℓ + ℓ + 2 * m + 2 * m) ^ 2 * ℓ *
        (ℓ + 2 * m + 2 * m) ≠ 0 := by positivity
    rw [div_eq_one_iff_eq hd]
    rw [div_eq_one_iff_eq (by positivity)] at hfrac2
    linarith
  refine ⟨isWp5VacuumOn_threeSphere5D m m m ℓ ℓ, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hasWp5LogAngleDefect10At_threeSphere5D_north hm hm hm hℓ hℓ (by linarith)
  · intro z hz
    have h := hasWp5LogAngleDefect01At_threeSphere5D_gamma2 hm hm hm hℓ hℓ
      (z := z) (by linarith [hz.1]) (by linarith [hz.2])
    rw [hfrac2, Real.log_one, mul_zero] at h
    exact h
  · intro z hz
    have h := hasWp5LogAngleDefect10At_threeSphere5D_gamma3 hm hm hm hℓ hℓ
      (z := z) hz.1 hz.2
    rw [hfrac3, Real.log_one, mul_zero] at h
    exact h
  · intro z hz
    exact hasWp5LogAngleDefect01At_threeSphere5D_south hm hm hm hℓ hℓ hz

/-- 5D Hopf Komar sphere integral limit for `threeSphere5D`, proving $m_{\mathrm{ADM}} =
\frac{3\pi}{2}(m_1 - |m_2| + m_3)$. -/
theorem tendsto_wp5KomarSphereIntegral_threeSphere5D (m₁ am₂ m₃ ℓ₂ ℓ₃ : ℝ) :
    Tendsto (wp5KomarSphereIntegral
        (fun p ↦ threeSphere5DU m₁ am₂ m₃ ℓ₂ ℓ₃ p + threeSphere5DV am₂ m₃ ℓ₂ ℓ₃ p -
          2 * Real.log p.1))
      atTop (𝓝 ((3 * Real.pi / 2) * (m₁ - am₂ + m₃))) :=
  tendsto_wp5KomarSphereIntegral_of_lapsePot_eq
    (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 1))
    ![-m₃, ℓ₂ + ℓ₃ + 2 * am₂ + m₃] ![m₃, ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ + m₃]
    (fun _ ↦ ℓ₃ + m₃) (fun _ ↦ ℓ₃ + 2 * am₂ + m₃)
    _ _ (fun _ hp ↦ threeSphere5DLapsePot_eq hp)
    (by
      rw [Fin.sum_univ_two]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring)

/-- Strictly positive ADM/Komar mass $\frac{3\pi}{2} (2 + \sqrt{5}) \ell > 0$ of the balanced
symmetric three-sphere configuration. -/
theorem threeSphere5D_balanced_pos_mass {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let m := (2 + Real.sqrt 5) * ℓ
    0 < (3 * Real.pi / 2) * (m - m + m) ∧
      Tendsto (wp5KomarSphereIntegral
          (fun p ↦ threeSphere5DU m m m ℓ ℓ p + threeSphere5DV m m ℓ ℓ p - 2 * Real.log p.1))
        atTop (𝓝 ((3 * Real.pi / 2) * (m - m + m))) := by
  intro m
  have hm : 0 < m := mul_pos (by positivity) hℓ
  exact ⟨mul_pos (by positivity) (by linarith),
    tendsto_wp5KomarSphereIntegral_threeSphere5D m m m ℓ ℓ⟩

end ThreeSphere5D

end Papers.arxiv_2105_13260
