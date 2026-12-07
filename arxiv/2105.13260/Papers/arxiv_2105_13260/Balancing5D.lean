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

public import Papers.arxiv_2105_13260.BalancingThreeBody5D

import Mathlib.Topology.Order.IntermediateValue

/-!
# Balancing Ring Horizon with Spherical and Ring NMSs & Theorem 2 in 5D (Section 7.4)

Constructs the genuine 5D static bi-axisymmetric vacuum spacetime consisting of a spherical
negative-mass singularity (`m₁ < 0`), a ring horizon (`m₂ > 0`), and a ring NMS (`m₃ < 0`),
verifies the exact logarithmic angle defects on all four axis rods (`\eqref{462389100}`,
`\eqref{4623891001}`, `\eqref{3by3}`), resolves Erratum #4 (`\eqref{mu3}`), establishes existence
of a strictly negative ADM/Komar mass balanced solution via `intermediate_value_Icc`, and proves
Headline Theorem 2 (``).

## Main declarations

- **Section 7.4 (Ring horizon + spherical and ring NMS)**: `ringThree5DA`, `ringThree5DC`,
  `ringThree5DU`, `ringThree5DV`, `ringThree5DAlpha`, `ringThree5DU_eq`, `ringThree5DV_eq`,
  `ringThree5DLapsePot_eq`, `isWp5VacuumOn_ringThree5D`,
  `hasWp5LogAngleDefect10At_ringThree5D_north`, `hasWp5LogAngleDefect01At_ringThree5D_south`,
  `hasWp5LogAngleDefect01At_ringThree5D_gamma2`, `hasWp5LogAngleDefect01At_ringThree5D_gamma3`,
  `ringThree5D_I`, `ringThree5D_II`, `ringThree5D_III`, `ringThree5D_balanced_of_eq`,
  `ringThree5D_mu3_repaired_iff`, `ringThree5D_mu3_printed_counterexample_all`,
  `ringThree5D_mu3_printed_counterexample`, `ringThree5D_balanced_exists_neg_mass`,
  `tendsto_wp5KomarSphereIntegral_ringThree5D`.
- **Headline Theorem 2 (``)**: `thm_fiveDim_signedMass_balancing`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 7.4 (lines 1558–1680), ``, ``, ``,
  ``: balancing a ring horizon surrounded by a spherical and ring NMS with negative
  ADM mass (strictly omitting lines 1504–1555 inside `\begin{comment}...\end{comment}`).
- Theorem 2 (``, lines 180–187): complete 5D superposition vacuum spacetime
  existence and two-body / three-body balanced signed-mass black hole theorems.

## Formalization Notes

- In Section 7.4, `\eqref{mu3}` (line 1656) prints $\mu_3 = \frac{(1 + 2\mu_1)^2 - 4(1 +
  2\mu_1) - 4\mu_2}{4(1 + 2\mu_1) + 4\mu_2}$, which arises from mis-expanding $(1 + 2\mu_1 +
  2\mu_2)^2(1 + 2\mu_3) - (1 + 2\mu_1)^2(1 + 2\mu_2 + 2\mu_3) = 0$ as having $-4$ instead of $-2$
  before $(1 + 2\mu_1) + \mu_2$ in the numerator. Whenever $\mu_1, \mu_2 > 0$ and the printed
  $\mu_3 > 0$, we have $I \neq III$ universally (`ringThree5D_mu3_printed_counterexample_all`,
  witnessed at $\mu_1 = 2$, $\mu_2 = 1$ in `ringThree5D_mu3_printed_counterexample`). The exact
  repaired equivalence is proved in `ringThree5D_mu3_repaired_iff`, and fixing $\mu_1 = 3/2$ with
  $\mu_2 \in [1/2, 1]$ gives a balanced negative-mass solution via `intermediate_value_Icc`.
- Minor notation typos in Section 7.4: line 1602 prints $\tilde{v}_n(N_1) - \tilde{u}_s(S_1)$
  while lines 1582–1586 define $\hat{v}_n, \hat{u}_s$; line 1612 prints $\hat{n}_n$ for
  $\hat{u}_n$, and line 1628 prints $\tilde{u}_n(N_3) - \tilde{u}_s(S_3)$ while lines 1612–1616
  write $\hat{u}_s$.
-/

public section

open scoped BigOperators ContDiff Topology
open Filter Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. Ring Horizon Surrounded by Spherical and Ring NMS (Section 7.4) -/

section RingThree5D

private theorem pw3_r3_sum : ∑ i : Fin 3, (![-1, 1, -1] : Fin 3 → ℝ) i = -1 := by
  simp [Fin.sum_univ_three]

private theorem qw3_r3_sum : ∑ j : Fin 3, (![1, -1, 1] : Fin 3 → ℝ) j = 1 := by
  simp [Fin.sum_univ_three]

/-- Pole parameters `(s₃, n₃, s₁)` entering $u$ for the 3-body ring-horizon plus two-NMS
configuration with `am₁ = |m₁| > 0`, `m₂ > 0`, `am₃ = |m₃| > 0`, and rod lengths `ℓ₂, ℓ₃ > 0`. -/
noncomputable def ringThree5DA (m₂ am₃ ℓ₂ ℓ₃ : ℝ) : Fin 3 → ℝ :=
  ![-am₃, am₃, ℓ₂ + ℓ₃ + 2 * m₂ + am₃]

/-- Pole parameters `(s₂, n₂, n₁)` entering $v$ for the 3-body ring-horizon plus two-NMS
configuration with `am₁ = |m₁| > 0`, `m₂ > 0`, `am₃ = |m₃| > 0`, and rod lengths `ℓ₂, ℓ₃ > 0`. -/
noncomputable def ringThree5DC (am₁ m₂ am₃ ℓ₂ ℓ₃ : ℝ) : Fin 3 → ℝ :=
  ![ℓ₃ + am₃, ℓ₃ + 2 * m₂ + am₃, ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃]

theorem ringThree5DA_def (m₂ am₃ ℓ₂ ℓ₃ : ℝ) :
    ringThree5DA m₂ am₃ ℓ₂ ℓ₃ = ![-am₃, am₃, ℓ₂ + ℓ₃ + 2 * m₂ + am₃] := by rfl

theorem ringThree5DC_def (am₁ m₂ am₃ ℓ₂ ℓ₃ : ℝ) :
    ringThree5DC am₁ m₂ am₃ ℓ₂ ℓ₃ =
      ![ℓ₃ + am₃, ℓ₃ + 2 * m₂ + am₃, ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃] := by rfl

/-- Potential $u(\rho, z) = G_{\Gamma_1 \cup \Gamma_s^1} + G_{\Gamma_s^3}$ of the ring-horizon
plus spherical-and-ring-NMS configuration. -/
noncomputable def ringThree5DU (m₂ am₃ ℓ₂ ℓ₃ : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboU Finset.univ ![-1, 1, -1] (ringThree5DA m₂ am₃ ℓ₂ ℓ₃)

/-- Potential $v(\rho, z) = G_{\Gamma_2 \cup \Gamma_s^1} + G_{\Gamma_3 \cup \Gamma_s^3 \cup
\Gamma_4}$ of the ring-horizon plus spherical-and-ring-NMS configuration. -/
noncomputable def ringThree5DV (am₁ m₂ am₃ ℓ₂ ℓ₃ : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboV Finset.univ ![1, -1, 1] (ringThree5DC am₁ m₂ am₃ ℓ₂ ℓ₃)

/-- Exact conformal factor $\alpha(\rho, z)$ of the ring-horizon plus spherical-and-ring-NMS
configuration. -/
noncomputable def ringThree5DAlpha (am₁ m₂ am₃ ℓ₂ ℓ₃ : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboAlpha Finset.univ Finset.univ
    ![-1, 1, -1] (ringThree5DA m₂ am₃ ℓ₂ ℓ₃)
    ![1, -1, 1] (ringThree5DC am₁ m₂ am₃ ℓ₂ ℓ₃)

theorem ringThree5DU_def (m₂ am₃ ℓ₂ ℓ₃ : ℝ) (p : ℝ × ℝ) :
    ringThree5DU m₂ am₃ ℓ₂ ℓ₃ p =
      wp5RayComboU Finset.univ ![-1, 1, -1] (ringThree5DA m₂ am₃ ℓ₂ ℓ₃) p := by rfl

theorem ringThree5DV_def (am₁ m₂ am₃ ℓ₂ ℓ₃ : ℝ) (p : ℝ × ℝ) :
    ringThree5DV am₁ m₂ am₃ ℓ₂ ℓ₃ p =
      wp5RayComboV Finset.univ ![1, -1, 1] (ringThree5DC am₁ m₂ am₃ ℓ₂ ℓ₃) p := by rfl

theorem ringThree5DAlpha_def (am₁ m₂ am₃ ℓ₂ ℓ₃ : ℝ) (p : ℝ × ℝ) :
    ringThree5DAlpha am₁ m₂ am₃ ℓ₂ ℓ₃ p =
      wp5RayComboAlpha Finset.univ Finset.univ
        ![-1, 1, -1] (ringThree5DA m₂ am₃ ℓ₂ ℓ₃)
        ![1, -1, 1] (ringThree5DC am₁ m₂ am₃ ℓ₂ ℓ₃) p := by rfl

/-- Explicit Green's-function expansion of $u$ for $\rho > 0$:
$u = G_{\{z > s_1\}} + G_{\{s_3 < z < n_3\}}$. -/
theorem ringThree5DU_eq {m₂ am₃ ℓ₂ ℓ₃ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    ringThree5DU m₂ am₃ ℓ₂ ℓ₃ p =
      upperRayGreen (ℓ₂ + ℓ₃ + 2 * m₂ + am₃) p + intervalGreen (-am₃) am₃ p := by
  have hpart := lowerRayGreen_add_upperRayGreen (a := ℓ₂ + ℓ₃ + 2 * m₂ + am₃) hp
  rw [ringThree5DU_def, wp5RayComboU_def, lowerRayCombo_def, ringThree5DA_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [intervalGreen_def]; linarith

/-- Explicit Green's-function expansion of $v$:
$v = G_{\{n_2 < z < n_1\}} + G_{\{z < s_2\}}$. -/
theorem ringThree5DV_eq (am₁ m₂ am₃ ℓ₂ ℓ₃ : ℝ) (p : ℝ × ℝ) :
    ringThree5DV am₁ m₂ am₃ ℓ₂ ℓ₃ p =
      intervalGreen (ℓ₃ + 2 * m₂ + am₃) (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃) p +
        lowerRayGreen (ℓ₃ + am₃) p := by
  rw [ringThree5DV_def, wp5RayComboV_def, lowerRayCombo_def, ringThree5DC_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [intervalGreen_def]; ring

/-- Exact lapse potential identity $U = u + v - 2 \log \rho$ showing `ringThree5D` equals
`wp5SuperpositionLapsePot` with one ring horizon $(s_2, n_2)$ and two NMS rods $(s_3, n_3)$,
$(s_1, n_1)$. -/
theorem ringThree5DLapsePot_eq {am₁ m₂ am₃ ℓ₂ ℓ₃ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    ringThree5DU m₂ am₃ ℓ₂ ℓ₃ p + ringThree5DV am₁ m₂ am₃ ℓ₂ ℓ₃ p - 2 * Real.log p.1 =
      wp5SuperpositionLapsePot (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 2))
        (fun _ ↦ ℓ₃ + am₃) (fun _ ↦ ℓ₃ + 2 * m₂ + am₃)
        ![-am₃, ℓ₂ + ℓ₃ + 2 * m₂ + am₃] ![am₃, ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃] p := by
  rw [ringThree5DU_eq hp, ringThree5DV_eq, wp5SuperpositionLapsePot_def, Fin.sum_univ_two]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hpart := lowerRayGreen_add_upperRayGreen (a := ℓ₂ + ℓ₃ + 2 * m₂ + am₃) hp
  rw [zAxisGreen_def] at hpart
  rw [intervalGreen_def, intervalGreen_def, intervalGreen_def, intervalGreen_def]
  linarith

/-- Vacuum verification of `(ringThree5DU, ringThree5DV, ringThree5DAlpha)` on
`meridionalHalfPlane`. -/
theorem isWp5VacuumOn_ringThree5D (am₁ m₂ am₃ ℓ₂ ℓ₃ : ℝ) :
    IsWp5VacuumOn meridionalHalfPlane (ringThree5DU m₂ am₃ ℓ₂ ℓ₃)
      (ringThree5DV am₁ m₂ am₃ ℓ₂ ℓ₃) (ringThree5DAlpha am₁ m₂ am₃ ℓ₂ ℓ₃) :=
  isWp5VacuumOn_wp5RayCombo Finset.univ Finset.univ
    ![-1, 1, -1] (ringThree5DA m₂ am₃ ℓ₂ ℓ₃)
    ![1, -1, 1] (ringThree5DC am₁ m₂ am₃ ℓ₂ ℓ₃) pw3_r3_sum qw3_r3_sum

/-- Vanishing $(1, 0)$ logarithmic angle defect $b_1 = 0$ on the semi-infinite north axis rod
$\Gamma_1 = (n_1, \infty)$ of `ringThree5D`. -/
theorem hasWp5LogAngleDefect10At_ringThree5D_north {am₁ m₂ am₃ ℓ₂ ℓ₃ z : ℝ} (hm₁ : 0 < am₁)
    (hm₂ : 0 < m₂) (hm₃ : 0 < am₃) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃)
    (hz : ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃ < z) :
    HasWp5LogAngleDefect10At (ringThree5DU m₂ am₃ ℓ₂ ℓ₃)
      (ringThree5DAlpha am₁ m₂ am₃ ℓ₂ ℓ₃) z 0 :=
  hasWp5LogAngleDefect10At_wp5RayCombo_north Finset.univ Finset.univ
    ![-1, 1, -1] (ringThree5DA m₂ am₃ ℓ₂ ℓ₃)
    ![1, -1, 1] (ringThree5DC am₁ m₂ am₃ ℓ₂ ℓ₃) pw3_r3_sum qw3_r3_sum
    (fun i _ ↦ by fin_cases i <;> dsimp [ringThree5DA] <;> linarith)
    (fun j _ ↦ by fin_cases j <;> dsimp [ringThree5DC] <;> linarith)

/-- Vanishing $(0, 1)$ logarithmic angle defect $b_4 = 0$ on the semi-infinite south axis rod
$\Gamma_4 = (-\infty, s_3)$ of `ringThree5D`. -/
theorem hasWp5LogAngleDefect01At_ringThree5D_south {am₁ m₂ am₃ ℓ₂ ℓ₃ z : ℝ} (hm₁ : 0 < am₁)
    (hm₂ : 0 < m₂) (hm₃ : 0 < am₃) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃) (hz : z < -am₃) :
    HasWp5LogAngleDefect01At (ringThree5DV am₁ m₂ am₃ ℓ₂ ℓ₃)
      (ringThree5DAlpha am₁ m₂ am₃ ℓ₂ ℓ₃) z 0 :=
  hasWp5LogAngleDefect01At_wp5RayCombo_south Finset.univ Finset.univ
    ![-1, 1, -1] (ringThree5DA m₂ am₃ ℓ₂ ℓ₃)
    ![1, -1, 1] (ringThree5DC am₁ m₂ am₃ ℓ₂ ℓ₃) pw3_r3_sum qw3_r3_sum
    (fun i _ ↦ by fin_cases i <;> dsimp [ringThree5DA] <;> linarith)
    (fun j _ ↦ by fin_cases j <;> dsimp [ringThree5DC] <;> linarith)

/-- Exact $(0, 1)$ logarithmic angle defect $b_2$ along $\Gamma_2 = (n_2, s_1)$ of
`ringThree5D`, matching $b_1 - b_2 = -b_2$. -/
theorem hasWp5LogAngleDefect01At_ringThree5D_gamma2 {am₁ m₂ am₃ ℓ₂ ℓ₃ z : ℝ} (hm₁ : 0 < am₁)
    (hm₂ : 0 < m₂) (hm₃ : 0 < am₃) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃)
    (hz₁ : ℓ₃ + 2 * m₂ + am₃ < z) (hz₂ : z < ℓ₂ + ℓ₃ + 2 * m₂ + am₃) :
    HasWp5LogAngleDefect01At (ringThree5DV am₁ m₂ am₃ ℓ₂ ℓ₃)
      (ringThree5DAlpha am₁ m₂ am₃ ℓ₂ ℓ₃) z
      (-(1 / 2) * Real.log ((ℓ₂ * (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂) *
          (ℓ₂ + 2 * am₁ + 2 * m₂) ^ 2 * (ℓ₂ + ℓ₃ + 2 * m₂ + 2 * am₃) ^ 2) /
        ((ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + 2 * am₃) * (ℓ₂ + 2 * m₂) *
          (ℓ₂ + 2 * am₁) ^ 2 * (ℓ₂ + ℓ₃ + 2 * m₂) ^ 2))) := by
  have h := hasWp5LogAngleDefect01At_fin3_21
    (a := ringThree5DA m₂ am₃ ℓ₂ ℓ₃) (c := ringThree5DC am₁ m₂ am₃ ℓ₂ ℓ₃) (z := z)
    (by dsimp [ringThree5DA]; linarith) (by dsimp [ringThree5DA]; linarith)
    (by dsimp [ringThree5DA]; exact hz₂) (by dsimp [ringThree5DC]; linarith)
    (by dsimp [ringThree5DC]; exact hz₁) (by dsimp [ringThree5DC]; linarith)
  dsimp only [ringThree5DA, ringThree5DC, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h
  have hdiv : (((ℓ₂ + ℓ₃ + 2 * m₂ + am₃ - -am₃) ^ 2 *
        (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃ - (ℓ₃ + am₃)) ^ 2 *
        (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃ - am₃) *
        (ℓ₂ + ℓ₃ + 2 * m₂ + am₃ - (ℓ₃ + 2 * m₂ + am₃))) /
        ((ℓ₂ + ℓ₃ + 2 * m₂ + am₃ - am₃) ^ 2 *
          (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃ - (ℓ₃ + 2 * m₂ + am₃)) ^ 2 *
          (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃ - -am₃) *
          (ℓ₂ + ℓ₃ + 2 * m₂ + am₃ - (ℓ₃ + am₃)))) =
      (ℓ₂ * (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂) * (ℓ₂ + 2 * am₁ + 2 * m₂) ^ 2 *
          (ℓ₂ + ℓ₃ + 2 * m₂ + 2 * am₃) ^ 2) /
        ((ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + 2 * am₃) * (ℓ₂ + 2 * m₂) *
          (ℓ₂ + 2 * am₁) ^ 2 * (ℓ₂ + ℓ₃ + 2 * m₂) ^ 2) := by
    have hd : (ℓ₂ + ℓ₃ + 2 * m₂ + am₃ - am₃) ^ 2 *
        (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃ - (ℓ₃ + 2 * m₂ + am₃)) ^ 2 *
        (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃ - -am₃) *
        (ℓ₂ + ℓ₃ + 2 * m₂ + am₃ - (ℓ₃ + am₃)) ≠ 0 := by
      have h₁ : ℓ₂ + ℓ₃ + 2 * m₂ + am₃ - am₃ = ℓ₂ + ℓ₃ + 2 * m₂ := by ring
      have h₂ : ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃ - (ℓ₃ + 2 * m₂ + am₃) = ℓ₂ + 2 * am₁ := by ring
      have h₃ : ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃ - -am₃ =
          ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + 2 * am₃ := by ring
      have h₄ : ℓ₂ + ℓ₃ + 2 * m₂ + am₃ - (ℓ₃ + am₃) = ℓ₂ + 2 * m₂ := by ring
      rw [h₁, h₂, h₃, h₄]; positivity
    rw [div_eq_div_iff hd (by positivity)]; ring
  rwa [hdiv] at h

/-- Exact $(0, 1)$ logarithmic angle defect $b_3$ along $\Gamma_3 = (n_3, s_2)$ of
`ringThree5D`, matching $b_3 - b_4 = b_3$. -/
theorem hasWp5LogAngleDefect01At_ringThree5D_gamma3 {am₁ m₂ am₃ ℓ₂ ℓ₃ z : ℝ} (hm₁ : 0 < am₁)
    (hm₂ : 0 < m₂) (hm₃ : 0 < am₃) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃)
    (hz₁ : am₃ < z) (hz₂ : z < ℓ₃ + am₃) :
    HasWp5LogAngleDefect01At (ringThree5DV am₁ m₂ am₃ ℓ₂ ℓ₃)
      (ringThree5DAlpha am₁ m₂ am₃ ℓ₂ ℓ₃) z
      ((1 / 2) * Real.log (((ℓ₃ + 2 * m₂) * (ℓ₃ + 2 * am₃) *
          (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + 2 * am₃) * (ℓ₂ + ℓ₃ + 2 * m₂) ^ 2) /
        (ℓ₃ * (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂) * (ℓ₃ + 2 * m₂ + 2 * am₃) *
          (ℓ₂ + ℓ₃ + 2 * m₂ + 2 * am₃) ^ 2))) := by
  have h := hasWp5LogAngleDefect01At_fin3_20
    (a := ringThree5DA m₂ am₃ ℓ₂ ℓ₃) (c := ringThree5DC am₁ m₂ am₃ ℓ₂ ℓ₃) (z := z)
    (by dsimp [ringThree5DA]; linarith) (by dsimp [ringThree5DA]; exact hz₁)
    (by dsimp [ringThree5DA]; linarith) (by dsimp [ringThree5DC]; exact hz₂)
    (by dsimp [ringThree5DC]; linarith) (by dsimp [ringThree5DC]; linarith)
  dsimp only [ringThree5DA, ringThree5DC, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h
  have hdiv : (((ℓ₂ + ℓ₃ + 2 * m₂ + am₃ - am₃) ^ 2 * (ℓ₃ + am₃ - -am₃) *
        (ℓ₃ + 2 * m₂ + am₃ - am₃) * (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃ - -am₃)) /
        ((ℓ₂ + ℓ₃ + 2 * m₂ + am₃ - -am₃) ^ 2 * (ℓ₃ + 2 * m₂ + am₃ - -am₃) *
          (ℓ₃ + am₃ - am₃) * (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃ - am₃))) =
      ((ℓ₃ + 2 * m₂) * (ℓ₃ + 2 * am₃) * (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + 2 * am₃) *
          (ℓ₂ + ℓ₃ + 2 * m₂) ^ 2) /
        (ℓ₃ * (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂) * (ℓ₃ + 2 * m₂ + 2 * am₃) *
          (ℓ₂ + ℓ₃ + 2 * m₂ + 2 * am₃) ^ 2) := by
    have hd : (ℓ₂ + ℓ₃ + 2 * m₂ + am₃ - -am₃) ^ 2 * (ℓ₃ + 2 * m₂ + am₃ - -am₃) *
        (ℓ₃ + am₃ - am₃) * (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃ - am₃) ≠ 0 := by
      have h₁ : ℓ₂ + ℓ₃ + 2 * m₂ + am₃ - -am₃ = ℓ₂ + ℓ₃ + 2 * m₂ + 2 * am₃ := by ring
      have h₂ : ℓ₃ + 2 * m₂ + am₃ - -am₃ = ℓ₃ + 2 * m₂ + 2 * am₃ := by ring
      have h₃ : ℓ₃ + am₃ - am₃ = ℓ₃ := by ring
      have h₄ : ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃ - am₃ =
          ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ := by ring
      rw [h₁, h₂, h₃, h₄]; positivity
    rw [div_eq_div_iff hd (by positivity)]; ring
  rwa [hdiv] at h

/-- First rational invariant $I(\mu_1, \mu_2) =
\frac{(1 + 2\mu_1 + 2\mu_2)^2}{(1 + 2\mu_2)(1 + 2\mu_1)^2}$ for the equal-rod reduction
$\ell_2 = \ell_3 = \ell$. -/
noncomputable def ringThree5D_I (μ₁ μ₂ : ℝ) : ℝ :=
  (1 + 2 * μ₁ + 2 * μ₂) ^ 2 / ((1 + 2 * μ₂) * (1 + 2 * μ₁) ^ 2)

/-- Second rational invariant $II(\mu_1, \mu_2, \mu_3) =
\frac{(1 + \mu_1 + \mu_2 + \mu_3)(1 + \mu_2)^2}{(1 + \mu_1 + \mu_2)(1 + \mu_2 + \mu_3)^2}$ for
the equal-rod reduction $\ell_2 = \ell_3 = \ell$. -/
noncomputable def ringThree5D_II (μ₁ μ₂ μ₃ : ℝ) : ℝ :=
  ((1 + μ₁ + μ₂ + μ₃) * (1 + μ₂) ^ 2) / ((1 + μ₁ + μ₂) * (1 + μ₂ + μ₃) ^ 2)

/-- Third rational invariant $III(\mu_2, \mu_3) =
\frac{1 + 2\mu_2 + 2\mu_3}{(1 + 2\mu_2)(1 + 2\mu_3)}$ for the equal-rod reduction
$\ell_2 = \ell_3 = \ell$. -/
noncomputable def ringThree5D_III (μ₂ μ₃ : ℝ) : ℝ :=
  (1 + 2 * μ₂ + 2 * μ₃) / ((1 + 2 * μ₂) * (1 + 2 * μ₃))

theorem ringThree5D_I_def (μ₁ μ₂ : ℝ) :
    ringThree5D_I μ₁ μ₂ = (1 + 2 * μ₁ + 2 * μ₂) ^ 2 / ((1 + 2 * μ₂) * (1 + 2 * μ₁) ^ 2) := by rfl

theorem ringThree5D_II_def (μ₁ μ₂ μ₃ : ℝ) :
    ringThree5D_II μ₁ μ₂ μ₃ =
      ((1 + μ₁ + μ₂ + μ₃) * (1 + μ₂) ^ 2) / ((1 + μ₁ + μ₂) * (1 + μ₂ + μ₃) ^ 2) := by rfl

theorem ringThree5D_III_def (μ₂ μ₃ : ℝ) :
    ringThree5D_III μ₂ μ₃ = (1 + 2 * μ₂ + 2 * μ₃) / ((1 + 2 * μ₂) * (1 + 2 * μ₃)) := by rfl

/-- Exact factorization of the $\Gamma_2$ and $\Gamma_3$ logarithmic defect arguments along
$\ell_2 = \ell_3 = \ell$, $am_1 = \mu_1 \ell$, $m_2 = \mu_2 \ell$, $am_3 = \mu_3 \ell$ as
$I / II$ and $II / III$. -/
theorem ringThree5D_ratios_eq {ℓ μ₁ μ₂ μ₃ : ℝ} (hℓ : 0 < ℓ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hμ₃ : 0 < μ₃) :
    let am₁ := μ₁ * ℓ
    let m₂ := μ₂ * ℓ
    let am₃ := μ₃ * ℓ
    (ℓ * (ℓ + ℓ + 2 * am₁ + 2 * m₂) * (ℓ + 2 * am₁ + 2 * m₂) ^ 2 *
        (ℓ + ℓ + 2 * m₂ + 2 * am₃) ^ 2) /
      ((ℓ + ℓ + 2 * am₁ + 2 * m₂ + 2 * am₃) * (ℓ + 2 * m₂) *
        (ℓ + 2 * am₁) ^ 2 * (ℓ + ℓ + 2 * m₂) ^ 2) =
      ringThree5D_I μ₁ μ₂ / ringThree5D_II μ₁ μ₂ μ₃ ∧
    ((ℓ + 2 * m₂) * (ℓ + 2 * am₃) * (ℓ + ℓ + 2 * am₁ + 2 * m₂ + 2 * am₃) *
        (ℓ + ℓ + 2 * m₂) ^ 2) /
      (ℓ * (ℓ + ℓ + 2 * am₁ + 2 * m₂) * (ℓ + 2 * m₂ + 2 * am₃) *
        (ℓ + ℓ + 2 * m₂ + 2 * am₃) ^ 2) =
      ringThree5D_II μ₁ μ₂ μ₃ / ringThree5D_III μ₂ μ₃ := by
  intro am₁ m₂ am₃
  have hI : 0 < ringThree5D_I μ₁ μ₂ := by rw [ringThree5D_I_def]; positivity
  have hII : 0 < ringThree5D_II μ₁ μ₂ μ₃ := by rw [ringThree5D_II_def]; positivity
  have hIII : 0 < ringThree5D_III μ₂ μ₃ := by rw [ringThree5D_III_def]; positivity
  rw [ringThree5D_I_def, ringThree5D_II_def, ringThree5D_III_def]
  refine ⟨?_, ?_⟩
  · have hd1 : (ℓ + ℓ + 2 * am₁ + 2 * m₂ + 2 * am₃) * (ℓ + 2 * m₂) *
        (ℓ + 2 * am₁) ^ 2 * (ℓ + ℓ + 2 * m₂) ^ 2 ≠ 0 := by positivity
    have hd2 : (1 + 2 * μ₂) * (1 + 2 * μ₁) ^ 2 *
        ((1 + μ₁ + μ₂ + μ₃) * (1 + μ₂) ^ 2) ≠ 0 := by positivity
    rw [div_div_div_eq, div_eq_div_iff hd1 hd2]
    dsimp only [am₁, m₂, am₃]; ring
  · have hd1 : ℓ * (ℓ + ℓ + 2 * am₁ + 2 * m₂) * (ℓ + 2 * m₂ + 2 * am₃) *
        (ℓ + ℓ + 2 * m₂ + 2 * am₃) ^ 2 ≠ 0 := by positivity
    have hd2 : (1 + μ₁ + μ₂) * (1 + μ₂ + μ₃) ^ 2 * (1 + 2 * μ₂ + 2 * μ₃) ≠ 0 := by positivity
    rw [div_div_div_eq, div_eq_div_iff hd1 hd2]
    dsimp only [am₁, m₂, am₃]; ring

/-- Equivalent algebraic balancing criterion $b_2 = b_3 = 0 \iff I = II \wedge II = III$. -/
theorem ringThree5D_III_eq_II_and_I_iff {μ₁ μ₂ μ₃ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hμ₃ : 0 < μ₃) :
    (ringThree5D_I μ₁ μ₂ / ringThree5D_II μ₁ μ₂ μ₃ = 1 ∧
        ringThree5D_II μ₁ μ₂ μ₃ / ringThree5D_III μ₂ μ₃ = 1) ↔
      (ringThree5D_I μ₁ μ₂ = ringThree5D_II μ₁ μ₂ μ₃ ∧
        ringThree5D_II μ₁ μ₂ μ₃ = ringThree5D_III μ₂ μ₃) := by
  have hII : ringThree5D_II μ₁ μ₂ μ₃ ≠ 0 := by rw [ringThree5D_II_def]; positivity
  have hIII : ringThree5D_III μ₂ μ₃ ≠ 0 := by rw [ringThree5D_III_def]; positivity
  rw [div_eq_one_iff_eq hII, div_eq_one_iff_eq hIII]

/-- Balancing predicate asserting that the three-body ring-horizon configuration
`(ringThree5DU, ringThree5DV, ringThree5DAlpha)` is static vacuum on `meridionalHalfPlane` and
has vanishing logarithmic angle defects on all four axis rods $\Gamma_1, \Gamma_2, \Gamma_3,
\Gamma_4$. -/
def IsBalancedRingThree5D (am₁ m₂ am₃ ℓ₂ ℓ₃ : ℝ) : Prop :=
  IsWp5VacuumOn meridionalHalfPlane (ringThree5DU m₂ am₃ ℓ₂ ℓ₃)
      (ringThree5DV am₁ m₂ am₃ ℓ₂ ℓ₃) (ringThree5DAlpha am₁ m₂ am₃ ℓ₂ ℓ₃) ∧
    (∀ z > ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃,
      HasWp5LogAngleDefect10At (ringThree5DU m₂ am₃ ℓ₂ ℓ₃)
        (ringThree5DAlpha am₁ m₂ am₃ ℓ₂ ℓ₃) z 0) ∧
    (∀ z ∈ Ioo (ℓ₃ + 2 * m₂ + am₃) (ℓ₂ + ℓ₃ + 2 * m₂ + am₃),
      HasWp5LogAngleDefect01At (ringThree5DV am₁ m₂ am₃ ℓ₂ ℓ₃)
        (ringThree5DAlpha am₁ m₂ am₃ ℓ₂ ℓ₃) z 0) ∧
    (∀ z ∈ Ioo am₃ (ℓ₃ + am₃),
      HasWp5LogAngleDefect01At (ringThree5DV am₁ m₂ am₃ ℓ₂ ℓ₃)
        (ringThree5DAlpha am₁ m₂ am₃ ℓ₂ ℓ₃) z 0) ∧
    (∀ z < -am₃,
      HasWp5LogAngleDefect01At (ringThree5DV am₁ m₂ am₃ ℓ₂ ℓ₃)
        (ringThree5DAlpha am₁ m₂ am₃ ℓ₂ ℓ₃) z 0)

theorem isBalancedRingThree5D_iff (am₁ m₂ am₃ ℓ₂ ℓ₃ : ℝ) :
    IsBalancedRingThree5D am₁ m₂ am₃ ℓ₂ ℓ₃ ↔
      IsWp5VacuumOn meridionalHalfPlane (ringThree5DU m₂ am₃ ℓ₂ ℓ₃)
          (ringThree5DV am₁ m₂ am₃ ℓ₂ ℓ₃) (ringThree5DAlpha am₁ m₂ am₃ ℓ₂ ℓ₃) ∧
        (∀ z > ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃,
          HasWp5LogAngleDefect10At (ringThree5DU m₂ am₃ ℓ₂ ℓ₃)
            (ringThree5DAlpha am₁ m₂ am₃ ℓ₂ ℓ₃) z 0) ∧
        (∀ z ∈ Ioo (ℓ₃ + 2 * m₂ + am₃) (ℓ₂ + ℓ₃ + 2 * m₂ + am₃),
          HasWp5LogAngleDefect01At (ringThree5DV am₁ m₂ am₃ ℓ₂ ℓ₃)
            (ringThree5DAlpha am₁ m₂ am₃ ℓ₂ ℓ₃) z 0) ∧
        (∀ z ∈ Ioo am₃ (ℓ₃ + am₃),
          HasWp5LogAngleDefect01At (ringThree5DV am₁ m₂ am₃ ℓ₂ ℓ₃)
            (ringThree5DAlpha am₁ m₂ am₃ ℓ₂ ℓ₃) z 0) ∧
        (∀ z < -am₃,
          HasWp5LogAngleDefect01At (ringThree5DV am₁ m₂ am₃ ℓ₂ ℓ₃)
            (ringThree5DAlpha am₁ m₂ am₃ ℓ₂ ℓ₃) z 0) := by rfl

/-- If $I(\mu_1, \mu_2) = II(\mu_1, \mu_2, \mu_3) = III(\mu_2, \mu_3)$ for $\mu_1, \mu_2, \mu_3 >
0$ and $\ell > 0$, then `(ringThree5DU, ringThree5DV, ringThree5DAlpha)` is balanced on all four
axis rods. -/
theorem ringThree5D_balanced_of_eq {ℓ μ₁ μ₂ μ₃ : ℝ} (hℓ : 0 < ℓ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hμ₃ : 0 < μ₃) (h12 : ringThree5D_I μ₁ μ₂ = ringThree5D_II μ₁ μ₂ μ₃)
    (h23 : ringThree5D_II μ₁ μ₂ μ₃ = ringThree5D_III μ₂ μ₃) :
    IsBalancedRingThree5D (μ₁ * ℓ) (μ₂ * ℓ) (μ₃ * ℓ) ℓ ℓ := by
  have hm₁ : 0 < μ₁ * ℓ := mul_pos hμ₁ hℓ
  have hm₂ : 0 < μ₂ * ℓ := mul_pos hμ₂ hℓ
  have hm₃ : 0 < μ₃ * ℓ := mul_pos hμ₃ hℓ
  have hratios := ringThree5D_ratios_eq hℓ hμ₁ hμ₂ hμ₃
  have hdiv := (ringThree5D_III_eq_II_and_I_iff hμ₁ hμ₂ hμ₃).mpr ⟨h12, h23⟩
  have hlog2 : (ℓ * (ℓ + ℓ + 2 * (μ₁ * ℓ) + 2 * (μ₂ * ℓ)) *
        (ℓ + 2 * (μ₁ * ℓ) + 2 * (μ₂ * ℓ)) ^ 2 *
        (ℓ + ℓ + 2 * (μ₂ * ℓ) + 2 * (μ₃ * ℓ)) ^ 2) /
      ((ℓ + ℓ + 2 * (μ₁ * ℓ) + 2 * (μ₂ * ℓ) + 2 * (μ₃ * ℓ)) * (ℓ + 2 * (μ₂ * ℓ)) *
        (ℓ + 2 * (μ₁ * ℓ)) ^ 2 * (ℓ + ℓ + 2 * (μ₂ * ℓ)) ^ 2) = 1 := by
    exact hratios.1.trans hdiv.1
  have hlog3 : ((ℓ + 2 * (μ₂ * ℓ)) * (ℓ + 2 * (μ₃ * ℓ)) *
        (ℓ + ℓ + 2 * (μ₁ * ℓ) + 2 * (μ₂ * ℓ) + 2 * (μ₃ * ℓ)) *
        (ℓ + ℓ + 2 * (μ₂ * ℓ)) ^ 2) /
      (ℓ * (ℓ + ℓ + 2 * (μ₁ * ℓ) + 2 * (μ₂ * ℓ)) * (ℓ + 2 * (μ₂ * ℓ) + 2 * (μ₃ * ℓ)) *
        (ℓ + ℓ + 2 * (μ₂ * ℓ) + 2 * (μ₃ * ℓ)) ^ 2) = 1 := by
    exact hratios.2.trans hdiv.2
  refine ⟨isWp5VacuumOn_ringThree5D (μ₁ * ℓ) (μ₂ * ℓ) (μ₃ * ℓ) ℓ ℓ, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hasWp5LogAngleDefect10At_ringThree5D_north hm₁ hm₂ hm₃ hℓ hℓ hz
  · intro z hz
    have h := hasWp5LogAngleDefect01At_ringThree5D_gamma2 hm₁ hm₂ hm₃ hℓ hℓ hz.1 hz.2
    rw [hlog2, Real.log_one, mul_zero] at h
    exact h
  · intro z hz
    have h := hasWp5LogAngleDefect01At_ringThree5D_gamma3 hm₁ hm₂ hm₃ hℓ hℓ hz.1 hz.2
    rw [hlog3, Real.log_one, mul_zero] at h
    exact h
  · intro z hz
    exact hasWp5LogAngleDefect01At_ringThree5D_south hm₁ hm₂ hm₃ hℓ hℓ hz

/-- Erratum #4 repaired characterization: for $\mu_1, \mu_2, \mu_3 > 0$, $I(\mu_1, \mu_2) =
III(\mu_2, \mu_3)$ holds if and only if
$\mu_3 = \frac{(1 + 2\mu_1)^2 - 2(1 + 2\mu_1) - 2\mu_2}{4(1 + 2\mu_1) + 4\mu_2}$ (with $-2$
rather than $-4$ in the numerator). -/
theorem ringThree5D_mu3_repaired_iff {μ₁ μ₂ μ₃ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hμ₃ : 0 < μ₃) :
    ringThree5D_I μ₁ μ₂ = ringThree5D_III μ₂ μ₃ ↔
      μ₃ = ((1 + 2 * μ₁) ^ 2 - 2 * (1 + 2 * μ₁) - 2 * μ₂) / (4 * (1 + 2 * μ₁) + 4 * μ₂) := by
  rw [ringThree5D_I_def, ringThree5D_III_def]
  have hd1 : (1 + 2 * μ₂) * (1 + 2 * μ₁) ^ 2 ≠ 0 := by positivity
  have hd2 : (1 + 2 * μ₂) * (1 + 2 * μ₃) ≠ 0 := by positivity
  have hd3 : 4 * (1 + 2 * μ₁) + 4 * μ₂ ≠ 0 := by positivity
  rw [div_eq_div_iff hd1 hd2, eq_div_iff hd3]
  have h12 : (1 + 2 * μ₂) * (2 * μ₂) ≠ 0 := by positivity
  constructor
  · intro h
    have hdiff : ((1 + 2 * μ₂) * (2 * μ₂)) *
        (μ₃ * (4 * (1 + 2 * μ₁) + 4 * μ₂) - ((1 + 2 * μ₁) ^ 2 - 2 * (1 + 2 * μ₁) - 2 * μ₂)) =
        0 := by
      linear_combination h
    have h0 := (mul_eq_zero.mp hdiff).resolve_left h12
    linarith
  · intro h
    linear_combination ((1 + 2 * μ₂) * (2 * μ₂)) * h

/-- Erratum #4 universal counterexample: for ANY $\mu_1, \mu_2 > 0$, if the printed formula
$\mu_3^{\mathrm{printed}} = \frac{(1 + 2\mu_1)^2 - 4(1 + 2\mu_1) - 4\mu_2}{4(1 + 2\mu_1) +
4\mu_2}$ is positive, then $I(\mu_1, \mu_2) \neq III(\mu_2, \mu_3^{\mathrm{printed}})$. -/
theorem ringThree5D_mu3_printed_counterexample_all {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hpos : 0 < ((1 + 2 * μ₁) ^ 2 - 4 * (1 + 2 * μ₁) - 4 * μ₂) /
      (4 * (1 + 2 * μ₁) + 4 * μ₂)) :
    let μ₃p := ((1 + 2 * μ₁) ^ 2 - 4 * (1 + 2 * μ₁) - 4 * μ₂) / (4 * (1 + 2 * μ₁) + 4 * μ₂)
    ringThree5D_I μ₁ μ₂ ≠ ringThree5D_III μ₂ μ₃p := by
  intro μ₃p hEq
  rw [ringThree5D_mu3_repaired_iff hμ₁ hμ₂ hpos] at hEq
  have hd : (4 * (1 + 2 * μ₁) + 4 * μ₂) ≠ 0 := by positivity
  have hnum : (1 + 2 * μ₁) ^ 2 - 4 * (1 + 2 * μ₁) - 4 * μ₂ =
      (1 + 2 * μ₁) ^ 2 - 2 * (1 + 2 * μ₁) - 2 * μ₂ := by
    calc (1 + 2 * μ₁) ^ 2 - 4 * (1 + 2 * μ₁) - 4 * μ₂
        = μ₃p * (4 * (1 + 2 * μ₁) + 4 * μ₂) := (eq_div_iff hd).mp rfl |>.symm
      _ = (1 + 2 * μ₁) ^ 2 - 2 * (1 + 2 * μ₁) - 2 * μ₂ := (eq_div_iff hd).mp hEq
  linarith

/-- Erratum #4 explicit numerical witness at $\mu_1 = 2$, $\mu_2 = 1$: the printed formula gives
$\mu_3^{\mathrm{printed}} = 1/24 > 0$, yet $I(2, 1) \neq III(1, 1/24)$. -/
theorem ringThree5D_mu3_printed_counterexample :
    let μ₁ : ℝ := 2
    let μ₂ : ℝ := 1
    let μ₃p := ((1 + 2 * μ₁) ^ 2 - 4 * (1 + 2 * μ₁) - 4 * μ₂) / (4 * (1 + 2 * μ₁) + 4 * μ₂)
    0 < μ₃p ∧ ringThree5D_I μ₁ μ₂ ≠ ringThree5D_III μ₂ μ₃p := by
  refine ⟨by norm_num, ?_⟩
  simpa using ringThree5D_mu3_printed_counterexample_all (μ₁ := 2) (μ₂ := 1) (by norm_num)
    (by norm_num) (by norm_num)

/-- Balanced existence with strictly negative ADM mass in Section 7.4 via `intermediate_value_Icc`:
fixing $\mu_1 = 3 / 2$ and $\mu_3(\mu_2) = (4 - \mu_2) / (8 + 2\mu_2)$, continuity on
$[1 / 2, 1]$ yields $\mu_2 \in [1 / 2, 1]$ with $I = II = III$, balancing all four axis rods with
strictly negative ADM mass $-\frac{3\pi}{2} (\mu_1 - \mu_2 + \mu_3) \ell < 0$. -/
theorem ringThree5D_balanced_exists_neg_mass {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ am₁ m₂ am₃ : ℝ, 0 < am₁ ∧ 0 < m₂ ∧ 0 < am₃ ∧
      IsBalancedRingThree5D am₁ m₂ am₃ ℓ ℓ ∧
      (3 * Real.pi / 2) * (-am₁ + m₂ - am₃) < 0 ∧
      Tendsto (wp5KomarSphereIntegral
          (fun p ↦ ringThree5DU m₂ am₃ ℓ ℓ p + ringThree5DV am₁ m₂ am₃ ℓ ℓ p -
            2 * Real.log p.1))
        atTop (𝓝 ((3 * Real.pi / 2) * (-am₁ + m₂ - am₃))) := by
  let μ₁ : ℝ := 3 / 2
  let μ₃fn : ℝ → ℝ := fun μ₂ ↦ (4 - μ₂) / (8 + 2 * μ₂)
  let f : ℝ → ℝ := fun μ₂ ↦ ringThree5D_II μ₁ μ₂ (μ₃fn μ₂) - ringThree5D_I μ₁ μ₂
  have hf_cont : ContinuousOn f (Icc (1 / 2 : ℝ) 1) := by
    have hμ₃_cont : ContinuousOn μ₃fn (Icc (1 / 2 : ℝ) 1) :=
      ContinuousOn.div (continuous_const.sub continuous_id).continuousOn
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        (fun x hx ↦ by linarith [hx.1])
    have hI_cont : ContinuousOn (fun x ↦ ringThree5D_I μ₁ x) (Icc (1 / 2 : ℝ) 1) := by
      simp only [ringThree5D_I_def, μ₁]
      exact ContinuousOn.div
        ((continuous_const.add (continuous_const.mul continuous_id)).pow 2).continuousOn
        ((continuous_const.add (continuous_const.mul continuous_id)).mul
          continuous_const).continuousOn
        (fun x hx ↦ by
          have hxpos : 0 < 1 + 2 * x := by linarith [hx.1]
          positivity)
    have hII_cont : ContinuousOn (fun x ↦ ringThree5D_II μ₁ x (μ₃fn x)) (Icc (1 / 2 : ℝ) 1) := by
      simp only [ringThree5D_II_def, μ₁]
      refine ContinuousOn.div ?_ ?_ (fun x hx ↦ ?_)
      · exact ((((continuous_const.add continuous_id).continuousOn.add hμ₃_cont).mul
          ((continuous_const.add continuous_id).pow 2).continuousOn))
      · exact (continuous_const.add continuous_id).continuousOn.mul
          (((continuous_const.add continuous_id).continuousOn.add hμ₃_cont).pow 2)
      · have hpos3 : 0 < μ₃fn x := by
          dsimp [μ₃fn]; exact div_pos (by linarith [hx.2]) (by linarith [hx.1])
        have hx1 : 0 < 1 + (3 / 2 : ℝ) + x := by linarith [hx.1]
        have hx2 : 0 < 1 + x + μ₃fn x := by linarith [hx.1]
        positivity
    exact hII_cont.sub hI_cont
  have hf_lo : f (1 / 2) ≤ 0 := by
    dsimp [f, μ₃fn, ringThree5D_I, ringThree5D_II, μ₁]
    norm_num
  have hf_hi : 0 ≤ f 1 := by
    dsimp [f, μ₃fn, ringThree5D_I, ringThree5D_II, μ₁]
    norm_num
  obtain ⟨μ₂, hμ₂_mem, hμ₂_zero⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hf_cont ⟨hf_lo, hf_hi⟩
  have hμ₁_pos : 0 < μ₁ := by norm_num [μ₁]
  have hμ₂_pos : 0 < μ₂ := by linarith [hμ₂_mem.1]
  have hμ₃_pos : 0 < μ₃fn μ₂ := by
    dsimp [μ₃fn]; exact div_pos (by linarith [hμ₂_mem.2]) (by linarith [hμ₂_mem.1])
  have h12 : ringThree5D_I μ₁ μ₂ = ringThree5D_II μ₁ μ₂ (μ₃fn μ₂) :=
    (sub_eq_zero.mp hμ₂_zero).symm
  have h13 : ringThree5D_I μ₁ μ₂ = ringThree5D_III μ₂ (μ₃fn μ₂) := by
    rw [ringThree5D_mu3_repaired_iff hμ₁_pos hμ₂_pos hμ₃_pos]
    dsimp [μ₁, μ₃fn]
    have hne : 8 + 2 * μ₂ ≠ 0 := by positivity
    have hne2 : 4 * (1 + 2 * (3 / 2 : ℝ)) + 4 * μ₂ ≠ 0 := by positivity
    rw [div_eq_div_iff hne hne2]; ring
  have h23 : ringThree5D_II μ₁ μ₂ (μ₃fn μ₂) = ringThree5D_III μ₂ (μ₃fn μ₂) := h12.symm.trans h13
  have hbal := ringThree5D_balanced_of_eq hℓ hμ₁_pos hμ₂_pos hμ₃_pos h12 h23
  have hmass_neg : (3 * Real.pi / 2) * (-(μ₁ * ℓ) + μ₂ * ℓ - μ₃fn μ₂ * ℓ) < 0 := by
    have hlt : -(μ₁ * ℓ) + μ₂ * ℓ - μ₃fn μ₂ * ℓ < 0 := by
      have hsub : -μ₁ + μ₂ - μ₃fn μ₂ < 0 := by
        dsimp [μ₁]; linarith [hμ₂_mem.2]
      calc -(μ₁ * ℓ) + μ₂ * ℓ - μ₃fn μ₂ * ℓ = (-μ₁ + μ₂ - μ₃fn μ₂) * ℓ := by ring
        _ < 0 := mul_neg_of_neg_of_pos hsub hℓ
    exact mul_neg_of_pos_of_neg (by positivity) hlt
  have hlim : Tendsto (wp5KomarSphereIntegral
      (fun p ↦ ringThree5DU (μ₂ * ℓ) (μ₃fn μ₂ * ℓ) ℓ ℓ p +
        ringThree5DV (μ₁ * ℓ) (μ₂ * ℓ) (μ₃fn μ₂ * ℓ) ℓ ℓ p - 2 * Real.log p.1))
      atTop (𝓝 ((3 * Real.pi / 2) * (-(μ₁ * ℓ) + μ₂ * ℓ - μ₃fn μ₂ * ℓ))) :=
    tendsto_wp5KomarSphereIntegral_of_lapsePot_eq
      (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 2))
      (fun _ ↦ ℓ + μ₃fn μ₂ * ℓ) (fun _ ↦ ℓ + 2 * (μ₂ * ℓ) + μ₃fn μ₂ * ℓ)
      ![-(μ₃fn μ₂ * ℓ), ℓ + ℓ + 2 * (μ₂ * ℓ) + μ₃fn μ₂ * ℓ]
      ![μ₃fn μ₂ * ℓ, ℓ + ℓ + 2 * (μ₁ * ℓ) + 2 * (μ₂ * ℓ) + μ₃fn μ₂ * ℓ]
      _ _ (fun _ hp ↦ ringThree5DLapsePot_eq hp)
      (by
        rw [Fin.sum_univ_two]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring)
  exact ⟨μ₁ * ℓ, μ₂ * ℓ, μ₃fn μ₂ * ℓ, mul_pos hμ₁_pos hℓ, mul_pos hμ₂_pos hℓ,
    mul_pos hμ₃_pos hℓ, hbal, hmass_neg, hlim⟩

/-- 5D Hopf Komar sphere integral limit for `ringThree5D`, proving $m_{\mathrm{ADM}} =
\frac{3\pi}{2}(-|m_1| + m_2 - |m_3|)$. -/
theorem tendsto_wp5KomarSphereIntegral_ringThree5D (am₁ m₂ am₃ ℓ₂ ℓ₃ : ℝ) :
    Tendsto (wp5KomarSphereIntegral
        (fun p ↦ ringThree5DU m₂ am₃ ℓ₂ ℓ₃ p + ringThree5DV am₁ m₂ am₃ ℓ₂ ℓ₃ p -
          2 * Real.log p.1))
      atTop (𝓝 ((3 * Real.pi / 2) * (-am₁ + m₂ - am₃))) :=
  tendsto_wp5KomarSphereIntegral_of_lapsePot_eq
    (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 2))
    (fun _ ↦ ℓ₃ + am₃) (fun _ ↦ ℓ₃ + 2 * m₂ + am₃)
    ![-am₃, ℓ₂ + ℓ₃ + 2 * m₂ + am₃] ![am₃, ℓ₂ + ℓ₃ + 2 * am₁ + 2 * m₂ + am₃]
    _ _ (fun _ hp ↦ ringThree5DLapsePot_eq hp)
    (by
      rw [Fin.sum_univ_two]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring)

end RingThree5D

/-! ### 2. Headline Theorem 2: 5D Signed-Mass Balancing (``) -/

section TheoremTwo5D

/-- Headline Theorem 2: any finite collection of 5D signed-mass Schwarzschild–Tangherlini and
signed-mass static black ring solutions superposes to a bi-axisymmetric static vacuum spacetime
(`IsWp5VacuumOn meridionalHalfPlane` and vanishing `wp5Ricci` on `wp5Domain`) with vanishing
north and south semi-infinite axis defects and Hopf Komar ADM mass formula
`wp5SuperpositionMassFormula`; moreover,
- (i) (Two Bodies) there exist balanced asymptotically flat configurations of a spherical horizon
  and spherical NMS (with zero ADM mass), as well as a spherical horizon and ring NMS (signed-mass
  black Saturn, achieving positive, zero, and negative ADM mass);
- (ii) (Three Bodies) there exist balanced asymptotically flat configurations of one spherical NMS
  and two spherical horizons (with strictly positive ADM mass), as well as one ring horizon
  surrounded by one spherical NMS and one ring NMS (with strictly negative ADM mass). -/
theorem thm_fiveDim_signedMass_balancing :
    (∀ {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂) (pw a : ι₁ → ℝ) (qw c : ι₂ → ℝ),
        ∑ i ∈ I, pw i = -1 → ∑ j ∈ J, qw j = 1 →
      IsWp5VacuumOn meridionalHalfPlane (wp5RayComboU I pw a) (wp5RayComboV J qw c)
          (wp5RayComboAlpha I J pw a qw c) ∧
        (∀ x ∈ wp5Domain, ∀ j k : Fin 5,
          wp5Ricci (wp5RayComboU I pw a) (wp5RayComboV J qw c)
            (wp5RayComboAlpha I J pw a qw c) x j k = 0) ∧
        (∀ z : ℝ, (∀ i ∈ I, a i < z) → (∀ j ∈ J, c j < z) →
          HasWp5LogAngleDefect10At (wp5RayComboU I pw a) (wp5RayComboAlpha I J pw a qw c) z 0) ∧
        (∀ z : ℝ, (∀ i ∈ I, z < a i) → (∀ j ∈ J, z < c j) →
          HasWp5LogAngleDefect01At (wp5RayComboV J qw c) (wp5RayComboAlpha I J pw a qw c) z 0)) ∧
    (∀ {ι₁ ι₂ : Type*} (I_h : Finset ι₁) (I_s : Finset ι₂) (s_h n_h : ι₁ → ℝ) (s_s n_s : ι₂ → ℝ),
      Tendsto (wp5KomarSphereIntegral (wp5SuperpositionLapsePot I_h I_s s_h n_h s_s n_s)) atTop
        (𝓝 ((3 * Real.pi / 4) *
          ((∑ i ∈ I_h, (n_h i - s_h i)) - (∑ j ∈ I_s, (n_s j - s_s j)))))) ∧
    (∃ m ℓ : ℝ, 0 < m ∧ 0 < ℓ ∧
      IsWp5VacuumOn meridionalHalfPlane (twoSphere5DU m m ℓ ℓ) (twoSphere5DV m ℓ ℓ)
          (twoSphere5DAlpha m m ℓ ℓ) ∧
        (∀ z > 2 * ℓ + 3 * m,
          HasWp5LogAngleDefect10At (twoSphere5DU m m ℓ ℓ) (twoSphere5DAlpha m m ℓ ℓ) z 0) ∧
        (∀ z ∈ Ioo (ℓ + m) (2 * ℓ + m),
          HasWp5LogAngleDefect01At (twoSphere5DV m ℓ ℓ) (twoSphere5DAlpha m m ℓ ℓ) z 0) ∧
        (∀ z ∈ Ioo m (ℓ + m),
          HasWp5LogAngleDefect10At (twoSphere5DU m m ℓ ℓ) (twoSphere5DAlpha m m ℓ ℓ) z 0) ∧
        (∀ z < -m,
          HasWp5LogAngleDefect01At (twoSphere5DV m ℓ ℓ) (twoSphere5DAlpha m m ℓ ℓ) z 0) ∧
        Tendsto (wp5KomarSphereIntegral
            (fun p ↦ twoSphere5DU m m ℓ ℓ p + twoSphere5DV m ℓ ℓ p - 2 * Real.log p.1))
          atTop (𝓝 0)) ∧
    (∃ am₁ m₂ ℓ : ℝ, 0 < am₁ ∧ 0 < m₂ ∧ 0 < ℓ ∧ IsBalancedNegBlackSaturn5D am₁ m₂ ℓ ∧
      0 < (3 * Real.pi / 2) * (m₂ - am₁) ∧
      Tendsto (wp5KomarSphereIntegral
          (fun p ↦ negBlackSaturn5DU m₂ p + negBlackSaturn5DV am₁ m₂ ℓ p - 2 * Real.log p.1))
        atTop (𝓝 ((3 * Real.pi / 2) * (m₂ - am₁)))) ∧
    (∃ am₁ m₂ ℓ : ℝ, 0 < am₁ ∧ 0 < m₂ ∧ 0 < ℓ ∧ IsBalancedNegBlackSaturn5D am₁ m₂ ℓ ∧
      Tendsto (wp5KomarSphereIntegral
          (fun p ↦ negBlackSaturn5DU m₂ p + negBlackSaturn5DV am₁ m₂ ℓ p - 2 * Real.log p.1))
        atTop (𝓝 0)) ∧
    (∃ am₁ m₂ ℓ : ℝ, 0 < am₁ ∧ 0 < m₂ ∧ 0 < ℓ ∧ IsBalancedNegBlackSaturn5D am₁ m₂ ℓ ∧
      (3 * Real.pi / 2) * (m₂ - am₁) < 0 ∧
      Tendsto (wp5KomarSphereIntegral
          (fun p ↦ negBlackSaturn5DU m₂ p + negBlackSaturn5DV am₁ m₂ ℓ p - 2 * Real.log p.1))
        atTop (𝓝 ((3 * Real.pi / 2) * (m₂ - am₁)))) ∧
    (∃ m ℓ : ℝ, 0 < m ∧ 0 < ℓ ∧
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
            (threeSphere5DAlpha m m m ℓ ℓ) z 0) ∧
        0 < (3 * Real.pi / 2) * (m - m + m) ∧
        Tendsto (wp5KomarSphereIntegral
            (fun p ↦ threeSphere5DU m m m ℓ ℓ p + threeSphere5DV m m ℓ ℓ p - 2 * Real.log p.1))
          atTop (𝓝 ((3 * Real.pi / 2) * (m - m + m)))) ∧
    (∃ am₁ m₂ am₃ ℓ : ℝ, 0 < am₁ ∧ 0 < m₂ ∧ 0 < am₃ ∧ 0 < ℓ ∧
      IsBalancedRingThree5D am₁ m₂ am₃ ℓ ℓ ∧
      (3 * Real.pi / 2) * (-am₁ + m₂ - am₃) < 0 ∧
      Tendsto (wp5KomarSphereIntegral
          (fun p ↦ ringThree5DU m₂ am₃ ℓ ℓ p + ringThree5DV am₁ m₂ am₃ ℓ ℓ p -
            2 * Real.log p.1))
        atTop (𝓝 ((3 * Real.pi / 2) * (-am₁ + m₂ - am₃)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι₁ ι₂ I J pw a qw c hpw hqw
    have hvac := isWp5VacuumOn_wp5RayCombo I J pw a qw c hpw hqw
    obtain ⟨hu, hv, hα, _⟩ := (isWp5VacuumOn_def _ _ _ _).mp hvac
    exact ⟨hvac,
      fun x hx j k ↦ (wp5Ricci_eq_zero_iff_vacuum isOpen_meridionalHalfPlane Subset.rfl
        hu hv hα).mpr hvac x ((mem_meridionalHalfPlane_iff _).mpr (mem_wp5Domain_iff.mp hx)) j k,
      fun z ha hc ↦ hasWp5LogAngleDefect10At_wp5RayCombo_north I J pw a qw c hpw hqw ha hc,
      fun z ha hc ↦ hasWp5LogAngleDefect01At_wp5RayCombo_south I J pw a qw c hpw hqw ha hc⟩
  · intro ι₁ ι₂ I_h I_s s_h n_h s_s n_s
    exact tendsto_wp5KomarSphereIntegral_superposition I_h I_s s_h n_h s_s n_s
  · have h2s := twoSphere5D_balanced (ℓ := 1) one_pos
    exact ⟨(3 + 2 * Real.sqrt 3) * 1, 1, by positivity, one_pos, h2s.1, h2s.2.1, h2s.2.2.1,
      h2s.2.2.2.1, h2s.2.2.2.2, twoSphere5D_balanced_zero_mass (ℓ := 1)⟩
  · have hsp := negBlackSaturn5D_balanced_pos_mass (ℓ := 1) one_pos
    exact ⟨1 / 2, Real.sqrt (1 ^ 2 + 2 * (1 / 2) * 1) / 2, 1, by positivity, by positivity,
      one_pos, hsp.1, hsp.2.1, hsp.2.2⟩
  · have hsz := negBlackSaturn5D_balanced_zero_mass (ℓ := 1) one_pos
    exact ⟨((1 + Real.sqrt 5) / 4) * 1,
      Real.sqrt (1 ^ 2 + 2 * (((1 + Real.sqrt 5) / 4) * 1) * 1) / 2, 1, by positivity,
      by positivity, one_pos, hsz.1, hsz.2⟩
  · have hsn := negBlackSaturn5D_balanced_neg_mass (ℓ := 1) one_pos
    exact ⟨(3 / 2) * 1, Real.sqrt (1 ^ 2 + 2 * ((3 / 2) * 1) * 1) / 2, 1, by positivity,
      by positivity, one_pos, hsn.1, hsn.2.1, hsn.2.2⟩
  · have h3s := threeSphere5D_balanced (ℓ := 1) one_pos
    have h3m := threeSphere5D_balanced_pos_mass (ℓ := 1) one_pos
    exact ⟨(2 + Real.sqrt 5) * 1, 1, by positivity, one_pos, h3s.1, h3s.2.1, h3s.2.2.1,
      h3s.2.2.2.1, h3s.2.2.2.2, h3m.1, h3m.2⟩
  · obtain ⟨am₁, m₂, am₃, ham₁, hm₂, ham₃, hbal, hneg, hlim⟩ :=
      ringThree5D_balanced_exists_neg_mass (ℓ := 1) one_pos
    exact ⟨am₁, m₂, am₃, 1, ham₁, hm₂, ham₃, one_pos, hbal, hneg, hlim⟩

end TheoremTwo5D

end Papers.arxiv_2105_13260
