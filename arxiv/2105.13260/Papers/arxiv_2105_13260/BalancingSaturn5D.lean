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

public import Papers.arxiv_2105_13260.BalancingTwoBody5D

/-!
# Balancing a Signed-Mass Black Saturn in 5D (Section 7.2)

Constructs the genuine 5D static bi-axisymmetric vacuum black Saturn configuration consisting of a
ring negative-mass singularity (`m₁ < 0`) and a spherical horizon (`m₂ > 0`), derives the exact
conical singularity propagation formula across the ring NMS, and exhibits balanced solutions with
positive, zero, and negative ADM/Komar mass.

## Main declarations

- **Section 7.2 (Signed-mass black Saturn)**: `negBlackSaturn5DU`, `negBlackSaturn5DV`,
  `negBlackSaturn5DAlpha`, `negBlackSaturn5DU_def`, `negBlackSaturn5DV_def`,
  `negBlackSaturn5DAlpha_def`, `negBlackSaturn5DU_eq`, `negBlackSaturn5DV_eq`,
  `negBlackSaturn5DLapsePot_eq`, `isWp5VacuumOn_negBlackSaturn5D`,
  `hasWp5LogAngleDefect10At_negBlackSaturn5D_north`,
  `hasWp5LogAngleDefect01At_negBlackSaturn5D_south`,
  `hasWp5LogAngleDefect10At_negBlackSaturn5D_gamma2`, `negBlackSaturn5D_balanced`,
  `tendsto_wp5KomarSphereIntegral_negBlackSaturn5D`, `negBlackSaturn5D_balanced_pos_mass`,
  `negBlackSaturn5D_balanced_zero_mass`, `negBlackSaturn5D_balanced_neg_mass`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 7.2 (lines 1388–1443), ``: balancing a ring NMS and spherical horizon
  (negative-mass black Saturn) with ADM mass of any sign.

## Formalization Notes

- In Section 7.2 (line 1419), $r_{S_2} + (z - S_2)$ is a capitalization typo for $r_{S_2} +
  (z - s_2)$.
-/

public section

open scoped BigOperators ContDiff Topology
open Filter Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. Signed-Mass Black Saturn Potentials and Defect Propagation (Section 7.2) -/

section BlackSaturn5D

private theorem pw1_saturn_sum : ∑ i : Fin 1, (![-1] : Fin 1 → ℝ) i = -1 := by
  simp

private theorem qw3_saturn_sum : ∑ j : Fin 3, (![1, -1, 1] : Fin 3 → ℝ) j = 1 := by
  simp [Fin.sum_univ_three]

/-- Potential $u(\rho, z) = G_{\Gamma_1 \cup \Gamma_s^1 \cup \Gamma_2} = G_{\{z > n_2\}}$ of the
signed-mass black Saturn configuration ($am_1 = |m_1| > 0$, $m_2 > 0$, rod length $\ell > 0$). -/
noncomputable def negBlackSaturn5DU (m₂ : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboU Finset.univ ![-1] ![m₂]

/-- Potential $v(\rho, z) = G_{\Gamma_s^1} + G_{\Gamma_3}$ of the signed-mass black Saturn
configuration ($am_1 = |m_1| > 0$, $m_2 > 0$, rod length $\ell > 0$). -/
noncomputable def negBlackSaturn5DV (am₁ m₂ ℓ : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboV Finset.univ ![1, -1, 1] ![-m₂, ℓ + m₂, ℓ + 2 * am₁ + m₂]

/-- Exact conformal factor $\alpha(\rho, z)$ of the signed-mass black Saturn configuration. -/
noncomputable def negBlackSaturn5DAlpha (am₁ m₂ ℓ : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboAlpha Finset.univ Finset.univ ![-1] ![m₂]
    ![1, -1, 1] ![-m₂, ℓ + m₂, ℓ + 2 * am₁ + m₂]

theorem negBlackSaturn5DU_def (m₂ : ℝ) (p : ℝ × ℝ) :
    negBlackSaturn5DU m₂ p = wp5RayComboU Finset.univ ![-1] ![m₂] p := by rfl

theorem negBlackSaturn5DV_def (am₁ m₂ ℓ : ℝ) (p : ℝ × ℝ) :
    negBlackSaturn5DV am₁ m₂ ℓ p =
      wp5RayComboV Finset.univ ![1, -1, 1] ![-m₂, ℓ + m₂, ℓ + 2 * am₁ + m₂] p := by rfl

theorem negBlackSaturn5DAlpha_def (am₁ m₂ ℓ : ℝ) (p : ℝ × ℝ) :
    negBlackSaturn5DAlpha am₁ m₂ ℓ p =
      wp5RayComboAlpha Finset.univ Finset.univ ![-1] ![m₂]
        ![1, -1, 1] ![-m₂, ℓ + m₂, ℓ + 2 * am₁ + m₂] p := by rfl

/-- Explicit Green's-function expansion of $u$ for $\rho > 0$: $u = G_{\{z > n_2\}}$. -/
theorem negBlackSaturn5DU_eq {m₂ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    negBlackSaturn5DU m₂ p = upperRayGreen m₂ p := by
  have hpart := lowerRayGreen_add_upperRayGreen (a := m₂) hp
  rw [negBlackSaturn5DU_def, wp5RayComboU_def, lowerRayCombo_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero]
  linarith

/-- Explicit Green's-function expansion of $v$: $v = G_{\Gamma_s^1} + G_{\{z < s_2\}}$. -/
theorem negBlackSaturn5DV_eq (am₁ m₂ ℓ : ℝ) (p : ℝ × ℝ) :
    negBlackSaturn5DV am₁ m₂ ℓ p =
      intervalGreen (ℓ + m₂) (ℓ + 2 * am₁ + m₂) p + lowerRayGreen (-m₂) p := by
  rw [negBlackSaturn5DV_def, wp5RayComboV_def, lowerRayCombo_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [intervalGreen_def]; ring

/-- Exact lapse potential decomposition $U = u + v - 2 \log \rho$ showing `negBlackSaturn5D`
equals `wp5SuperpositionLapsePot` with one spherical horizon $(s_2, n_2)$ and one ring NMS
$(s_1, n_1)$. -/
theorem negBlackSaturn5DLapsePot_eq {am₁ m₂ ℓ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    negBlackSaturn5DU m₂ p + negBlackSaturn5DV am₁ m₂ ℓ p - 2 * Real.log p.1 =
      wp5SuperpositionLapsePot (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1))
        (fun _ ↦ -m₂) (fun _ ↦ m₂) (fun _ ↦ ℓ + m₂) (fun _ ↦ ℓ + 2 * am₁ + m₂) p := by
  rw [negBlackSaturn5DU_eq hp, negBlackSaturn5DV_eq, wp5SuperpositionLapsePot_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hpart := lowerRayGreen_add_upperRayGreen (a := m₂) hp
  rw [zAxisGreen_def] at hpart
  rw [intervalGreen_def, intervalGreen_def]
  linarith

/-- Vacuum verification of `(negBlackSaturn5DU, negBlackSaturn5DV, negBlackSaturn5DAlpha)` on
`meridionalHalfPlane`. -/
theorem isWp5VacuumOn_negBlackSaturn5D (am₁ m₂ ℓ : ℝ) :
    IsWp5VacuumOn meridionalHalfPlane (negBlackSaturn5DU m₂) (negBlackSaturn5DV am₁ m₂ ℓ)
      (negBlackSaturn5DAlpha am₁ m₂ ℓ) :=
  isWp5VacuumOn_wp5RayCombo Finset.univ Finset.univ
    ![-1] ![m₂] ![1, -1, 1] ![-m₂, ℓ + m₂, ℓ + 2 * am₁ + m₂] pw1_saturn_sum qw3_saturn_sum

/-- Vanishing $(1, 0)$ logarithmic angle defect $b_1 = 0$ on the semi-infinite north axis rod
$\Gamma_1 = (n_1, \infty)$ of the signed-mass black Saturn configuration. -/
theorem hasWp5LogAngleDefect10At_negBlackSaturn5D_north {am₁ m₂ ℓ z : ℝ} (hm₁ : 0 < am₁)
    (hm₂ : 0 < m₂) (hℓ : 0 < ℓ) (hz : ℓ + 2 * am₁ + m₂ < z) :
    HasWp5LogAngleDefect10At (negBlackSaturn5DU m₂) (negBlackSaturn5DAlpha am₁ m₂ ℓ) z 0 :=
  hasWp5LogAngleDefect10At_wp5RayCombo_north Finset.univ Finset.univ
    ![-1] ![m₂] ![1, -1, 1] ![-m₂, ℓ + m₂, ℓ + 2 * am₁ + m₂] pw1_saturn_sum qw3_saturn_sum
    (fun i _ ↦ by fin_cases i; dsimp; linarith)
    (fun j _ ↦ by fin_cases j <;> dsimp <;> linarith)

/-- Vanishing $(0, 1)$ logarithmic angle defect $b_3 = 0$ on the semi-infinite south axis rod
$\Gamma_3 = (-\infty, s_2)$ of the signed-mass black Saturn configuration. -/
theorem hasWp5LogAngleDefect01At_negBlackSaturn5D_south {am₁ m₂ ℓ z : ℝ} (hm₁ : 0 < am₁)
    (hm₂ : 0 < m₂) (hℓ : 0 < ℓ) (hz : z < -m₂) :
    HasWp5LogAngleDefect01At (negBlackSaturn5DV am₁ m₂ ℓ) (negBlackSaturn5DAlpha am₁ m₂ ℓ) z 0 :=
  hasWp5LogAngleDefect01At_wp5RayCombo_south Finset.univ Finset.univ
    ![-1] ![m₂] ![1, -1, 1] ![-m₂, ℓ + m₂, ℓ + 2 * am₁ + m₂] pw1_saturn_sum qw3_saturn_sum
    (fun i _ ↦ by fin_cases i; dsimp; linarith)
    (fun j _ ↦ by fin_cases j <;> dsimp <;> linarith)

/-- Exact $(1, 0)$ logarithmic angle defect $b_2$ along the finite interior rod $\Gamma_2 = (n_2,
s_1)$ of the signed-mass black Saturn, matching the ring-NMS propagation formula $b_1 - b_2 =
\frac{1}{2} \log\left[\frac{\ell(\ell + 2|m_1| + 2m_2)^2}{(\ell + 2|m_1|)(\ell + 2m_2)^2}\right]$.
-/
theorem hasWp5LogAngleDefect10At_negBlackSaturn5D_gamma2 {am₁ m₂ ℓ z : ℝ} (hm₁ : 0 < am₁)
    (hm₂ : 0 < m₂) (hℓ : 0 < ℓ) (hz₁ : m₂ < z) (hz₂ : z < ℓ + m₂) :
    HasWp5LogAngleDefect10At (negBlackSaturn5DU m₂) (negBlackSaturn5DAlpha am₁ m₂ ℓ) z
      (-(1 / 2) * Real.log ((ℓ * (ℓ + 2 * am₁ + 2 * m₂) ^ 2) /
        ((ℓ + 2 * am₁) * (ℓ + 2 * m₂) ^ 2))) := by
  let a : Fin 1 → ℝ := ![m₂]
  let c : Fin 3 → ℝ := ![-m₂, ℓ + m₂, ℓ + 2 * am₁ + m₂]
  have h := hasWp5LogAngleDefect10At_wp5RayCombo Finset.univ Finset.univ
    ![-1] a ![1, -1, 1] c pw1_saturn_sum qw3_saturn_sum (z := z)
    (fun i _ ↦ by fin_cases i; dsimp [a]; linarith)
    (fun j _ ↦ by fin_cases j <;> dsimp [c] <;> linarith)
    (by simp [a, not_lt.mpr hz₁.le])
    (by
      have hc0 : ¬(z < c 0) := by dsimp [c]; linarith
      have hc1 : z < c 1 := by dsimp [c]; exact hz₂
      have hc2 : z < c 2 := by dsimp [c]; linarith
      simp [Fin.sum_univ_three, hc0, hc1, hc2])
  have hval : (-(1 / 2 : ℝ) * (∑ i : Fin 1, ∑ i' : Fin 1,
        if (a i < z) ≠ (a i' < z) then (![-1] : Fin 1 → ℝ) i * (![-1] : Fin 1 → ℝ) i' *
          Real.log |a i' - a i| else 0) -
      (1 / 2) * (∑ j : Fin 3, ∑ j' : Fin 3,
        if (c j < z) ≠ (c j' < z) then (![1, -1, 1] : Fin 3 → ℝ) j * (![1, -1, 1] : Fin 3 → ℝ) j' *
          Real.log |c j' - c j| else 0) -
      (1 / 2) * (∑ i : Fin 1, ∑ j : Fin 3,
        if (a i < z) ≠ (c j < z) then (![-1] : Fin 1 → ℝ) i * (![1, -1, 1] : Fin 3 → ℝ) j *
          Real.log |c j - a i| else 0)) =
      -(1 / 2) * Real.log ((ℓ * (ℓ + 2 * am₁ + 2 * m₂) ^ 2) /
        ((ℓ + 2 * am₁) * (ℓ + 2 * m₂) ^ 2)) := by
    have hc₀ : -m₂ < z := by linarith
    have hc₁ : ¬(ℓ + m₂ < z) := not_lt.mpr hz₂.le
    have hc₂ : ¬(ℓ + 2 * am₁ + m₂ < z) := by linarith
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      ne_self_iff_false, ↓reduceIte, mul_zero, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, a, c, hz₁, hc₀, hc₁, hc₂]
    split_ifs <;> try contradiction
    rw [abs_of_pos (by linarith : 0 < ℓ + m₂ - -m₂),
      abs_of_neg (by linarith : -m₂ - (ℓ + m₂) < 0),
      abs_of_pos (by linarith : 0 < ℓ + 2 * am₁ + m₂ - -m₂),
      abs_of_neg (by linarith : -m₂ - (ℓ + 2 * am₁ + m₂) < 0),
      abs_of_pos (by linarith : 0 < ℓ + m₂ - m₂),
      abs_of_pos (by linarith : 0 < ℓ + 2 * am₁ + m₂ - m₂)]
    have ha : -m₂ - (ℓ + m₂) = -(ℓ + 2 * m₂) := by ring
    have hb : -m₂ - (ℓ + 2 * am₁ + m₂) = -(ℓ + 2 * am₁ + 2 * m₂) := by ring
    have hc' : ℓ + m₂ - -m₂ = ℓ + 2 * m₂ := by ring
    have hd' : ℓ + 2 * am₁ + m₂ - -m₂ = ℓ + 2 * am₁ + 2 * m₂ := by ring
    have he : ℓ + m₂ - m₂ = ℓ := by ring
    have hf : ℓ + 2 * am₁ + m₂ - m₂ = ℓ + 2 * am₁ := by ring
    rw [ha, hb, hc', hd', he, hf, neg_neg, neg_neg,
      Real.log_div (by positivity) (by positivity),
      Real.log_mul hℓ.ne' (by positivity),
      Real.log_mul (by positivity : ℓ + 2 * am₁ ≠ 0) (by positivity),
      Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    ring
  rwa [hval] at h

/-- Balancing predicate asserting that the signed-mass black Saturn spacetime
`(negBlackSaturn5DU m₂, negBlackSaturn5DV am₁ m₂ ℓ, negBlackSaturn5DAlpha am₁ m₂ ℓ)` is static
vacuum on `meridionalHalfPlane` and has vanishing logarithmic angle defects on all three axis
rods $\Gamma_1, \Gamma_2, \Gamma_3$. -/
def IsBalancedNegBlackSaturn5D (am₁ m₂ ℓ : ℝ) : Prop :=
  IsWp5VacuumOn meridionalHalfPlane (negBlackSaturn5DU m₂) (negBlackSaturn5DV am₁ m₂ ℓ)
      (negBlackSaturn5DAlpha am₁ m₂ ℓ) ∧
    (∀ z > ℓ + 2 * am₁ + m₂,
      HasWp5LogAngleDefect10At (negBlackSaturn5DU m₂) (negBlackSaturn5DAlpha am₁ m₂ ℓ) z 0) ∧
    (∀ z ∈ Ioo m₂ (ℓ + m₂),
      HasWp5LogAngleDefect10At (negBlackSaturn5DU m₂) (negBlackSaturn5DAlpha am₁ m₂ ℓ) z 0) ∧
    (∀ z < -m₂,
      HasWp5LogAngleDefect01At (negBlackSaturn5DV am₁ m₂ ℓ)
        (negBlackSaturn5DAlpha am₁ m₂ ℓ) z 0)

theorem isBalancedNegBlackSaturn5D_iff (am₁ m₂ ℓ : ℝ) :
    IsBalancedNegBlackSaturn5D am₁ m₂ ℓ ↔
      IsWp5VacuumOn meridionalHalfPlane (negBlackSaturn5DU m₂) (negBlackSaturn5DV am₁ m₂ ℓ)
          (negBlackSaturn5DAlpha am₁ m₂ ℓ) ∧
        (∀ z > ℓ + 2 * am₁ + m₂,
          HasWp5LogAngleDefect10At (negBlackSaturn5DU m₂) (negBlackSaturn5DAlpha am₁ m₂ ℓ) z 0) ∧
        (∀ z ∈ Ioo m₂ (ℓ + m₂),
          HasWp5LogAngleDefect10At (negBlackSaturn5DU m₂) (negBlackSaturn5DAlpha am₁ m₂ ℓ) z 0) ∧
        (∀ z < -m₂,
          HasWp5LogAngleDefect01At (negBlackSaturn5DV am₁ m₂ ℓ)
            (negBlackSaturn5DAlpha am₁ m₂ ℓ) z 0) := by rfl

/-- Complete black Saturn balancing theorem: for any $\ell > 0$, $am_1 = |m_1| > 0$, and
$2 m_2 = \sqrt{\ell^2 + 2 |m_1| \ell}$, all three axis rods $\Gamma_1, \Gamma_2, \Gamma_3$ of
`(negBlackSaturn5DU, negBlackSaturn5DV, negBlackSaturn5DAlpha)` are free of conical singularities
($b_1 = b_2 = b_3 = 0$). -/
theorem negBlackSaturn5D_balanced {am₁ ℓ : ℝ} (hm₁ : 0 < am₁) (hℓ : 0 < ℓ) :
    let m₂ := Real.sqrt (ℓ ^ 2 + 2 * am₁ * ℓ) / 2
    IsBalancedNegBlackSaturn5D am₁ m₂ ℓ := by
  intro m₂
  have hm₂ : 0 < m₂ := div_pos (Real.sqrt_pos.mpr (by positivity)) (by norm_num)
  have hsq : (2 * m₂) ^ 2 = ℓ ^ 2 + 2 * am₁ * ℓ := by
    have h2 : 2 * m₂ = Real.sqrt (ℓ ^ 2 + 2 * am₁ * ℓ) := by ring
    rw [h2, Real.sq_sqrt (by positivity)]
  have hfrac : (ℓ * (ℓ + 2 * am₁ + 2 * m₂) ^ 2) / ((ℓ + 2 * am₁) * (ℓ + 2 * m₂) ^ 2) = 1 := by
    rw [div_eq_one_iff_eq (by positivity)]
    linear_combination -2 * am₁ * hsq
  refine ⟨isWp5VacuumOn_negBlackSaturn5D am₁ m₂ ℓ, ?_, ?_, ?_⟩
  · intro z hz
    exact hasWp5LogAngleDefect10At_negBlackSaturn5D_north hm₁ hm₂ hℓ hz
  · intro z hz
    have h := hasWp5LogAngleDefect10At_negBlackSaturn5D_gamma2 hm₁ hm₂ hℓ hz.1 hz.2
    rw [hfrac, Real.log_one, mul_zero] at h
    exact h
  · intro z hz
    exact hasWp5LogAngleDefect01At_negBlackSaturn5D_south hm₁ hm₂ hℓ hz

/-- 5D Hopf Komar sphere integral limit for `negBlackSaturn5D`, proving $m_{\mathrm{ADM}} =
\frac{3\pi}{2}(m_2 - |m_1|)$. -/
theorem tendsto_wp5KomarSphereIntegral_negBlackSaturn5D (am₁ m₂ ℓ : ℝ) :
    Tendsto (wp5KomarSphereIntegral
        (fun p ↦ negBlackSaturn5DU m₂ p + negBlackSaturn5DV am₁ m₂ ℓ p - 2 * Real.log p.1))
      atTop (𝓝 ((3 * Real.pi / 2) * (m₂ - am₁))) :=
  tendsto_wp5KomarSphereIntegral_of_lapsePot_eq
    (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1))
    (fun _ ↦ -m₂) (fun _ ↦ m₂) (fun _ ↦ ℓ + m₂) (fun _ ↦ ℓ + 2 * am₁ + m₂)
    _ _ (fun _ hp ↦ negBlackSaturn5DLapsePot_eq hp)
    (by simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; ring)

/-- Balanced signed-mass black Saturn with strictly positive ADM/Komar mass ($|m_1| = \ell / 2$).
-/
theorem negBlackSaturn5D_balanced_pos_mass {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let am₁ := ℓ / 2
    let m₂ := Real.sqrt (ℓ ^ 2 + 2 * am₁ * ℓ) / 2
    IsBalancedNegBlackSaturn5D am₁ m₂ ℓ ∧
      0 < (3 * Real.pi / 2) * (m₂ - am₁) ∧
      Tendsto (wp5KomarSphereIntegral
          (fun p ↦ negBlackSaturn5DU m₂ p + negBlackSaturn5DV am₁ m₂ ℓ p - 2 * Real.log p.1))
        atTop (𝓝 ((3 * Real.pi / 2) * (m₂ - am₁))) := by
  intro am₁ m₂
  have hbal := negBlackSaturn5D_balanced (by positivity : 0 < am₁) hℓ
  have hsq : Real.sqrt (ℓ ^ 2 + 2 * (ℓ / 2) * ℓ) = Real.sqrt 2 * ℓ := by
    have heq : ℓ ^ 2 + 2 * (ℓ / 2) * ℓ = 2 * ℓ ^ 2 := by ring
    rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hℓ.le]
  have hpos : 0 < (3 * Real.pi / 2) * (m₂ - am₁) := by
    have hrt : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hdiff : 0 < m₂ - am₁ := by
      change 0 < Real.sqrt (ℓ ^ 2 + 2 * (ℓ / 2) * ℓ) / 2 - ℓ / 2
      rw [hsq]; nlinarith
    exact mul_pos (by positivity) hdiff
  exact ⟨hbal, hpos, tendsto_wp5KomarSphereIntegral_negBlackSaturn5D am₁ m₂ ℓ⟩

/-- Balanced signed-mass black Saturn with vanishing ADM/Komar mass ($|m_1| = m_2 =
\frac{1 + \sqrt{5}}{4} \ell$). -/
theorem negBlackSaturn5D_balanced_zero_mass {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let am₁ := ((1 + Real.sqrt 5) / 4) * ℓ
    let m₂ := Real.sqrt (ℓ ^ 2 + 2 * am₁ * ℓ) / 2
    IsBalancedNegBlackSaturn5D am₁ m₂ ℓ ∧
      Tendsto (wp5KomarSphereIntegral
          (fun p ↦ negBlackSaturn5DU m₂ p + negBlackSaturn5DV am₁ m₂ ℓ p - 2 * Real.log p.1))
        atTop (𝓝 0) := by
  intro am₁ m₂
  have ham₁ : 0 < am₁ := mul_pos (by positivity) hℓ
  have hbal := negBlackSaturn5D_balanced ham₁ hℓ
  have heq_m : m₂ = am₁ := by
    have hm₂_nonneg : 0 ≤ m₂ := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq_eq : (2 * m₂) ^ 2 = (2 * am₁) ^ 2 := by
      have h1 : (2 * m₂) ^ 2 = ℓ ^ 2 + 2 * am₁ * ℓ := by
        have h2 : 2 * m₂ = Real.sqrt (ℓ ^ 2 + 2 * am₁ * ℓ) := by ring
        rw [h2, Real.sq_sqrt (by positivity)]
      rw [h1]
      change ℓ ^ 2 + 2 * (((1 + Real.sqrt 5) / 4) * ℓ) * ℓ =
        (2 * (((1 + Real.sqrt 5) / 4) * ℓ)) ^ 2
      linear_combination (-(1 / 4) * ℓ ^ 2) * hsq5
    nlinarith [mul_self_eq_mul_self_iff.mp (by nlinarith : m₂ * m₂ = am₁ * am₁)]
  have hlim := tendsto_wp5KomarSphereIntegral_negBlackSaturn5D am₁ m₂ ℓ
  have hzero : (3 * Real.pi / 2) * (m₂ - am₁) = 0 := by rw [heq_m, sub_self, mul_zero]
  rw [hzero] at hlim
  exact ⟨hbal, hlim⟩

/-- Balanced signed-mass black Saturn with strictly negative ADM/Komar mass ($|m_1| =
\frac{3}{2} \ell$). -/
theorem negBlackSaturn5D_balanced_neg_mass {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let am₁ := (3 / 2) * ℓ
    let m₂ := Real.sqrt (ℓ ^ 2 + 2 * am₁ * ℓ) / 2
    IsBalancedNegBlackSaturn5D am₁ m₂ ℓ ∧
      (3 * Real.pi / 2) * (m₂ - am₁) < 0 ∧
      Tendsto (wp5KomarSphereIntegral
          (fun p ↦ negBlackSaturn5DU m₂ p + negBlackSaturn5DV am₁ m₂ ℓ p - 2 * Real.log p.1))
        atTop (𝓝 ((3 * Real.pi / 2) * (m₂ - am₁))) := by
  intro am₁ m₂
  have hbal := negBlackSaturn5D_balanced (by positivity : 0 < am₁) hℓ
  have hsq : Real.sqrt (ℓ ^ 2 + 2 * ((3 / 2) * ℓ) * ℓ) = 2 * ℓ := by
    have heq : ℓ ^ 2 + 2 * ((3 / 2) * ℓ) * ℓ = (2 * ℓ) ^ 2 := by ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have hneg : (3 * Real.pi / 2) * (m₂ - am₁) < 0 := by
    have hdiff : m₂ - am₁ < 0 := by
      change Real.sqrt (ℓ ^ 2 + 2 * ((3 / 2) * ℓ) * ℓ) / 2 - (3 / 2) * ℓ < 0
      rw [hsq]; linarith
    exact mul_neg_of_pos_of_neg (by positivity) hdiff
  exact ⟨hbal, hneg, tendsto_wp5KomarSphereIntegral_negBlackSaturn5D am₁ m₂ ℓ⟩

end BlackSaturn5D

end Papers.arxiv_2105_13260
