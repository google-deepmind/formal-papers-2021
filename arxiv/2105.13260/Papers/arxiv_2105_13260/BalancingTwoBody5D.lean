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

public import Papers.arxiv_2105_13260.MultiRodDefect5D

/-!
# Reusable Section 7 Multi-Rod Helpers and Two-Body Balancing in 5D (Section 7.1)

Reusable three-pole logarithmic angle defect and Komar mass convergence lemmas for Section 7,
together with Section 7.1: balancing a spherical horizon and a spherical negative-mass singularity
(NMS) in five dimensions, Erratum #2, and the no-balancing obstruction for like-sign spherical
masses.

## Main declarations

- **Reusable Section 7 helpers**: `tendsto_wp5KomarSphereIntegral_of_lapsePot_eq`,
  `hasWp5LogAngleDefect01At_fin3_21`, `hasWp5LogAngleDefect10At_fin3_12`,
  `hasWp5LogAngleDefect01At_fin3_20`.
- **Section 7.1 (Spherical horizon + spherical NMS)**: `twoSphere5DU`, `twoSphere5DV`,
  `twoSphere5DAlpha`, `twoSphere5DU_eq`, `twoSphere5DV_eq`, `twoSphere5DLapsePot_eq`,
  `twoSphere5D_printed_lowerRay_counterexample`, `twoSphere5D_repaired_lowerRay_eq`,
  `isWp5VacuumOn_twoSphere5D`, `hasWp5LogAngleDefect10At_twoSphere5D_north`,
  `hasWp5LogAngleDefect01At_twoSphere5D_south`, `hasWp5LogAngleDefect01At_twoSphere5D_gamma2`,
  `hasWp5LogAngleDefect10At_twoSphere5D_gamma3`, `twoSphere5D_balanced`,
  `tendsto_wp5KomarSphereIntegral_twoSphere5D`, `twoSphere5D_balanced_zero_mass`,
  `twoLikeSphericalMasses5D_defectDiff_pos`, `twoHorizonSpheres5DU`, `twoHorizonSpheres5DV`,
  `twoHorizonSpheres5DAlpha`, `isWp5VacuumOn_twoHorizonSpheres5D`,
  `hasWp5LogAngleDefect01At_twoHorizonSpheres5D_gamma2`, `twoHorizonSpheres5D_unbalanced`,
  `twoNMSSpheres5DU`, `twoNMSSpheres5DV`, `twoNMSSpheres5DAlpha`,
  `isWp5VacuumOn_twoNMSSpheres5D`, `hasWp5LogAngleDefect01At_twoNMSSpheres5D_gamma2`,
  `twoNMSSpheres5D_unbalanced`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 7.1 (lines 1292–1386), ``, ``, Eq. (7.15):
  balancing a spherical horizon and spherical NMS, and impossibility for two horizons / two NMSs.

## Formalization Notes

- In Section 7.1 (line 1311), the printed potential $v$ includes
  $+\log(r_{N_2} - (z - n_2))$ instead of $+\log(r_{N_2} + (z - n_2)) = G_{\{z < n_2\}}$
  (matching $G_{\Gamma_4 \cup \Gamma_s^2} = G_{\{z < n_2\}}$ and lines 1330, 1348, 1358).
  `twoSphere5D_repaired_lowerRay_eq` proves the repaired identity and
  `twoSphere5D_printed_lowerRay_counterexample` proves the printed sign disagrees with
  `lowerRayGreen n₂` at `(1, n₂ + 1)`.
- In Section 7.1 (line 1348), $\tilde{v}_s$ is a typo for $\tilde{v}_n$ (the function applied at
  $N_2$ in ``).
-/

public section

open scoped BigOperators ContDiff Topology
open Filter Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. Reusable Three-Pole Defect and Komar Mass Helpers -/

section BalancingHelpers5D

private theorem pw3_sum : ∑ i : Fin 3, (![-1, 1, -1] : Fin 3 → ℝ) i = -1 := by
  simp [Fin.sum_univ_three]

private theorem qw3_sum : ∑ j : Fin 3, (![1, -1, 1] : Fin 3 → ℝ) j = 1 := by
  simp [Fin.sum_univ_three]

private theorem sum3_pair_eval (pw a : Fin 3 → ℝ) (qw c : Fin 3 → ℝ) (z : ℝ) :
    (∑ i : Fin 3, ∑ i' : Fin 3,
      if (a i < z) ≠ (a i' < z) then pw i * pw i' * Real.log |a i' - a i| else 0) =
      (if (a 0 < z) ≠ (a 1 < z) then 2 * pw 0 * pw 1 * Real.log |a 1 - a 0| else 0) +
      (if (a 0 < z) ≠ (a 2 < z) then 2 * pw 0 * pw 2 * Real.log |a 2 - a 0| else 0) +
      (if (a 1 < z) ≠ (a 2 < z) then 2 * pw 1 * pw 2 * Real.log |a 2 - a 1| else 0) ∧
    (∑ j : Fin 3, ∑ j' : Fin 3,
      if (c j < z) ≠ (c j' < z) then qw j * qw j' * Real.log |c j' - c j| else 0) =
      (if (c 0 < z) ≠ (c 1 < z) then 2 * qw 0 * qw 1 * Real.log |c 1 - c 0| else 0) +
      (if (c 0 < z) ≠ (c 2 < z) then 2 * qw 0 * qw 2 * Real.log |c 2 - c 0| else 0) +
      (if (c 1 < z) ≠ (c 2 < z) then 2 * qw 1 * qw 2 * Real.log |c 2 - c 1| else 0) ∧
    (∑ i : Fin 3, ∑ j : Fin 3,
      if (a i < z) ≠ (c j < z) then pw i * qw j * Real.log |c j - a i| else 0) =
      (if (a 0 < z) ≠ (c 0 < z) then pw 0 * qw 0 * Real.log |c 0 - a 0| else 0) +
      (if (a 0 < z) ≠ (c 1 < z) then pw 0 * qw 1 * Real.log |c 1 - a 0| else 0) +
      (if (a 0 < z) ≠ (c 2 < z) then pw 0 * qw 2 * Real.log |c 2 - a 0| else 0) +
      (if (a 1 < z) ≠ (c 0 < z) then pw 1 * qw 0 * Real.log |c 0 - a 1| else 0) +
      (if (a 1 < z) ≠ (c 1 < z) then pw 1 * qw 1 * Real.log |c 1 - a 1| else 0) +
      (if (a 1 < z) ≠ (c 2 < z) then pw 1 * qw 2 * Real.log |c 2 - a 1| else 0) +
      (if (a 2 < z) ≠ (c 0 < z) then pw 2 * qw 0 * Real.log |c 0 - a 2| else 0) +
      (if (a 2 < z) ≠ (c 1 < z) then pw 2 * qw 1 * Real.log |c 1 - a 2| else 0) +
      (if (a 2 < z) ≠ (c 2 < z) then pw 2 * qw 2 * Real.log |c 2 - a 2| else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_three, ne_self_iff_false, ↓reduceIte, ne_comm]
    rw [abs_sub_comm (a 0) (a 1), abs_sub_comm (a 0) (a 2), abs_sub_comm (a 1) (a 2)]
    split_ifs <;> ring
  · simp only [Fin.sum_univ_three, ne_self_iff_false, ↓reduceIte, ne_comm]
    rw [abs_sub_comm (c 0) (c 1), abs_sub_comm (c 0) (c 2), abs_sub_comm (c 1) (c 2)]
    split_ifs <;> ring
  · simp only [Fin.sum_univ_three]; ring

/-- Hopf Komar sphere integral limit for any 5D metric lapse potential agreeing with
`wp5SuperpositionLapsePot` on `meridionalHalfPlane`. -/
theorem tendsto_wp5KomarSphereIntegral_of_lapsePot_eq {ι₁ ι₂ : Type*} (I_h : Finset ι₁)
    (I_s : Finset ι₂) (s_h n_h : ι₁ → ℝ) (s_s n_s : ι₂ → ℝ) (U : ℝ × ℝ → ℝ) (M : ℝ)
    (hU : ∀ p : ℝ × ℝ, 0 < p.1 → U p = wp5SuperpositionLapsePot I_h I_s s_h n_h s_s n_s p)
    (hM : (3 * Real.pi / 4) *
      ((∑ i ∈ I_h, (n_h i - s_h i)) - (∑ j ∈ I_s, (n_s j - s_s j))) = M) :
    Tendsto (wp5KomarSphereIntegral U) atTop (𝓝 M) := by
  have hlim := tendsto_wp5KomarSphereIntegral_superposition I_h I_s s_h n_h s_s n_s
  rw [hM] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [wp5KomarSphereIntegral_eq_theta_integral, wp5KomarSphereIntegral_eq_theta_integral]
  congr 1
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le (half_pos Real.pi_pos).le] at hθ
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ₀
  · simp
  · rcases eq_or_lt_of_le hθ.2 with rfl | hθ₁
    · simp [show 2 * (Real.pi / 2) = Real.pi by ring]
    · have hsin : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have h_eq : (fun s ↦ U (wp5HopfPolar s θ)) =ᶠ[𝓝 r]
          (fun s ↦ wp5SuperpositionLapsePot I_h I_s s_h n_h s_s n_s (wp5HopfPolar s θ)) := by
        filter_upwards [Ioi_mem_nhds hr] with s hs
        exact hU (wp5HopfPolar s θ)
          (by rw [wp5HopfPolar_fst]; exact mul_pos (sq_pos_of_pos hs) hsin)
      rw [h_eq.deriv_eq]

private theorem wp5_fin3_12_sum_lt (a : Fin 3 → ℝ) (w : Fin 3 → ℝ) (z : ℝ)
    (h0 : ¬(z < a 0)) (h1 : z < a 1) (h2 : z < a 2) (hw : w = ![-1, 1, -1] ∨ w = ![1, -1, 1]) :
    ∑ i : Fin 3, (if z < a i then w i else 0) = 0 := by
  rcases hw with rfl | rfl <;>
    simp [Fin.sum_univ_three, h0, h1, h2]

private theorem wp5_fin3_21_sum_lt (a : Fin 3 → ℝ) (w : Fin 3 → ℝ) (z : ℝ)
    (h0 : a 0 < z) (h1 : a 1 < z) (h2 : ¬(a 2 < z)) (hw : w = ![-1, 1, -1] ∨ w = ![1, -1, 1]) :
    ∑ i : Fin 3, (if a i < z then w i else 0) = 0 := by
  rcases hw with rfl | rfl <;>
    simp [Fin.sum_univ_three, h0, h1, h2]

private theorem wp5_fin3_20_sum_lt (a : Fin 3 → ℝ) (w : Fin 3 → ℝ) (z : ℝ)
    (h0 : ¬(a 0 < z)) (h1 : ¬(a 1 < z)) (h2 : ¬(a 2 < z)) :
    ∑ i : Fin 3, (if a i < z then w i else 0) = 0 := by
  simp [Fin.sum_univ_three, h0, h1, h2]

private noncomputable def wp5Fin3SplitExpr (a c : Fin 3 → ℝ) (z : ℝ) : ℝ :=
  -(1 / 2) * ((if (a 0 < z) ≠ (a 1 < z) then -2 * Real.log |a 1 - a 0| else 0) +
      (if (a 0 < z) ≠ (a 2 < z) then 2 * Real.log |a 2 - a 0| else 0) +
      (if (a 1 < z) ≠ (a 2 < z) then -2 * Real.log |a 2 - a 1| else 0)) -
    (1 / 2) * ((if (c 0 < z) ≠ (c 1 < z) then -2 * Real.log |c 1 - c 0| else 0) +
      (if (c 0 < z) ≠ (c 2 < z) then 2 * Real.log |c 2 - c 0| else 0) +
      (if (c 1 < z) ≠ (c 2 < z) then -2 * Real.log |c 2 - c 1| else 0)) -
    (1 / 2) * ((if (a 0 < z) ≠ (c 0 < z) then -Real.log |c 0 - a 0| else 0) +
      (if (a 0 < z) ≠ (c 1 < z) then Real.log |c 1 - a 0| else 0) +
      (if (a 0 < z) ≠ (c 2 < z) then -Real.log |c 2 - a 0| else 0) +
      (if (a 1 < z) ≠ (c 0 < z) then Real.log |c 0 - a 1| else 0) +
      (if (a 1 < z) ≠ (c 1 < z) then -Real.log |c 1 - a 1| else 0) +
      (if (a 1 < z) ≠ (c 2 < z) then Real.log |c 2 - a 1| else 0) +
      (if (a 2 < z) ≠ (c 0 < z) then -Real.log |c 0 - a 2| else 0) +
      (if (a 2 < z) ≠ (c 1 < z) then Real.log |c 1 - a 2| else 0) +
      (if (a 2 < z) ≠ (c 2 < z) then -Real.log |c 2 - a 2| else 0))

private theorem wp5Fin3SplitExpr_def (a c : Fin 3 → ℝ) (z : ℝ) :
    wp5Fin3SplitExpr a c z =
      -(1 / 2) * ((if (a 0 < z) ≠ (a 1 < z) then -2 * Real.log |a 1 - a 0| else 0) +
          (if (a 0 < z) ≠ (a 2 < z) then 2 * Real.log |a 2 - a 0| else 0) +
          (if (a 1 < z) ≠ (a 2 < z) then -2 * Real.log |a 2 - a 1| else 0)) -
        (1 / 2) * ((if (c 0 < z) ≠ (c 1 < z) then -2 * Real.log |c 1 - c 0| else 0) +
          (if (c 0 < z) ≠ (c 2 < z) then 2 * Real.log |c 2 - c 0| else 0) +
          (if (c 1 < z) ≠ (c 2 < z) then -2 * Real.log |c 2 - c 1| else 0)) -
        (1 / 2) * ((if (a 0 < z) ≠ (c 0 < z) then -Real.log |c 0 - a 0| else 0) +
          (if (a 0 < z) ≠ (c 1 < z) then Real.log |c 1 - a 0| else 0) +
          (if (a 0 < z) ≠ (c 2 < z) then -Real.log |c 2 - a 0| else 0) +
          (if (a 1 < z) ≠ (c 0 < z) then Real.log |c 0 - a 1| else 0) +
          (if (a 1 < z) ≠ (c 1 < z) then -Real.log |c 1 - a 1| else 0) +
          (if (a 1 < z) ≠ (c 2 < z) then Real.log |c 2 - a 1| else 0) +
          (if (a 2 < z) ≠ (c 0 < z) then -Real.log |c 0 - a 2| else 0) +
          (if (a 2 < z) ≠ (c 1 < z) then Real.log |c 1 - a 2| else 0) +
          (if (a 2 < z) ≠ (c 2 < z) then -Real.log |c 2 - a 2| else 0)) := by rfl

private theorem wp5_fin3_raw_split (a c : Fin 3 → ℝ) (z : ℝ) :
    (-(1 / 2 : ℝ) * (∑ i : Fin 3, ∑ i' : Fin 3,
        if (a i < z) ≠ (a i' < z) then (![-1, 1, -1] : Fin 3 → ℝ) i *
          (![-1, 1, -1] : Fin 3 → ℝ) i' * Real.log |a i' - a i| else 0) -
      (1 / 2) * (∑ j : Fin 3, ∑ j' : Fin 3,
        if (c j < z) ≠ (c j' < z) then (![1, -1, 1] : Fin 3 → ℝ) j *
          (![1, -1, 1] : Fin 3 → ℝ) j' * Real.log |c j' - c j| else 0) -
      (1 / 2) * (∑ i : Fin 3, ∑ j : Fin 3,
        if (a i < z) ≠ (c j < z) then (![-1, 1, -1] : Fin 3 → ℝ) i *
          (![1, -1, 1] : Fin 3 → ℝ) j * Real.log |c j - a i| else 0)) =
      wp5Fin3SplitExpr a c z := by
  rw [wp5Fin3SplitExpr_def]
  have hsplit := sum3_pair_eval ![-1, 1, -1] a ![1, -1, 1] c z
  rw [hsplit.1, hsplit.2.1, hsplit.2.2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring_nf

/-- General $(0, 1)$ logarithmic angle defect formula along an interior axis rod when $a_0, a_1
< z < a_2$ and $c_0, c_1 < z < c_2$ with weights `![-1, 1, -1]` and `![1, -1, 1]`. -/
theorem hasWp5LogAngleDefect01At_fin3_21 {a c : Fin 3 → ℝ} {z : ℝ}
    (ha0 : a 0 < z) (ha1 : a 1 < z) (ha2 : z < a 2)
    (hc0 : c 0 < z) (hc1 : c 1 < z) (hc2 : z < c 2) :
    HasWp5LogAngleDefect01At (wp5RayComboV Finset.univ ![1, -1, 1] c)
      (wp5RayComboAlpha Finset.univ Finset.univ ![-1, 1, -1] a ![1, -1, 1] c) z
      (-(1 / 2) * Real.log (((a 2 - a 0) ^ 2 * (c 2 - c 0) ^ 2 * (c 2 - a 1) * (a 2 - c 1)) /
        ((a 2 - a 1) ^ 2 * (c 2 - c 1) ^ 2 * (c 2 - a 0) * (a 2 - c 0)))) := by
  have ha2_n : ¬(a 2 < z) := not_lt.mpr ha2.le
  have hc2_n : ¬(c 2 < z) := not_lt.mpr hc2.le
  have h := hasWp5LogAngleDefect01At_wp5RayCombo Finset.univ Finset.univ
    ![-1, 1, -1] a ![1, -1, 1] c pw3_sum qw3_sum (z := z)
    (fun i _ ↦ by fin_cases i <;> dsimp <;> linarith)
    (fun j _ ↦ by fin_cases j <;> dsimp <;> linarith)
    (wp5_fin3_21_sum_lt a _ z ha0 ha1 ha2_n (Or.inl rfl))
    (wp5_fin3_21_sum_lt c _ z hc0 hc1 hc2_n (Or.inr rfl))
  rw [wp5_fin3_raw_split a c z] at h
  have hval : wp5Fin3SplitExpr a c z =
      -(1 / 2) * Real.log (((a 2 - a 0) ^ 2 * (c 2 - c 0) ^ 2 * (c 2 - a 1) * (a 2 - c 1)) /
        ((a 2 - a 1) ^ 2 * (c 2 - c 1) ^ 2 * (c 2 - a 0) * (a 2 - c 0))) := by
    rw [wp5Fin3SplitExpr_def]
    simp only [ha0, ha1, ha2_n, hc0, hc1, hc2_n, ne_self_iff_false, ↓reduceIte]
    split_ifs <;> try contradiction
    rw [abs_of_pos (by linarith : 0 < a 2 - a 0), abs_of_pos (by linarith : 0 < a 2 - a 1),
      abs_of_pos (by linarith : 0 < c 2 - c 0), abs_of_pos (by linarith : 0 < c 2 - c 1),
      abs_of_pos (by linarith : 0 < c 2 - a 0), abs_of_pos (by linarith : 0 < c 2 - a 1),
      abs_of_neg (by linarith : c 0 - a 2 < 0), abs_of_neg (by linarith : c 1 - a 2 < 0)]
    have h_a2a0 : 0 < a 2 - a 0 := sub_pos.mpr (lt_trans ha0 ha2)
    have h_c2c0 : 0 < c 2 - c 0 := sub_pos.mpr (lt_trans hc0 hc2)
    have h_c2a1 : 0 < c 2 - a 1 := sub_pos.mpr (lt_trans ha1 hc2)
    have h_a2c1 : 0 < a 2 - c 1 := sub_pos.mpr (lt_trans hc1 ha2)
    have h_a2a1 : 0 < a 2 - a 1 := sub_pos.mpr (lt_trans ha1 ha2)
    have h_c2c1 : 0 < c 2 - c 1 := sub_pos.mpr (lt_trans hc1 hc2)
    have h_c2a0 : 0 < c 2 - a 0 := sub_pos.mpr (lt_trans ha0 hc2)
    have h_a2c0 : 0 < a 2 - c 0 := sub_pos.mpr (lt_trans hc0 ha2)
    have hn : (a 2 - a 0) ^ 2 * (c 2 - c 0) ^ 2 * (c 2 - a 1) * (a 2 - c 1) ≠ 0 := by positivity
    have hd : (a 2 - a 1) ^ 2 * (c 2 - c 1) ^ 2 * (c 2 - a 0) * (a 2 - c 0) ≠ 0 := by positivity
    rw [Real.log_div hn hd,
      Real.log_mul (by positivity : (a 2 - a 0) ^ 2 * (c 2 - c 0) ^ 2 * (c 2 - a 1) ≠ 0)
        h_a2c1.ne',
      Real.log_mul (by positivity : (a 2 - a 0) ^ 2 * (c 2 - c 0) ^ 2 ≠ 0) h_c2a1.ne',
      Real.log_mul (by positivity : (a 2 - a 0) ^ 2 ≠ 0) (by positivity : (c 2 - c 0) ^ 2 ≠ 0),
      Real.log_mul (by positivity : (a 2 - a 1) ^ 2 * (c 2 - c 1) ^ 2 * (c 2 - a 0) ≠ 0)
        h_a2c0.ne',
      Real.log_mul (by positivity : (a 2 - a 1) ^ 2 * (c 2 - c 1) ^ 2 ≠ 0) h_c2a0.ne',
      Real.log_mul (by positivity : (a 2 - a 1) ^ 2 ≠ 0) (by positivity : (c 2 - c 1) ^ 2 ≠ 0),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat,
      show -(c 0 - a 2) = a 2 - c 0 by ring, show -(c 1 - a 2) = a 2 - c 1 by ring]
    ring
  rwa [hval] at h

/-- General $(1, 0)$ logarithmic angle defect formula along an interior axis rod when
$a_0 < z < a_1, a_2$ and $c_0 < z < c_1, c_2$ with weights `![-1, 1, -1]` and `![1, -1, 1]`. -/
theorem hasWp5LogAngleDefect10At_fin3_12 {a c : Fin 3 → ℝ} {z : ℝ}
    (ha0 : a 0 < z) (ha1 : z < a 1) (ha2 : z < a 2)
    (hc0 : c 0 < z) (hc1 : z < c 1) (hc2 : z < c 2) :
    HasWp5LogAngleDefect10At (wp5RayComboU Finset.univ ![-1, 1, -1] a)
      (wp5RayComboAlpha Finset.univ Finset.univ ![-1, 1, -1] a ![1, -1, 1] c) z
      ((1 / 2) * Real.log (((a 1 - a 0) ^ 2 * (c 1 - c 0) ^ 2 * (c 2 - a 0) * (a 2 - c 0)) /
        ((a 2 - a 0) ^ 2 * (c 2 - c 0) ^ 2 * (c 1 - a 0) * (a 1 - c 0)))) := by
  have ha1_n : ¬(a 1 < z) := not_lt.mpr ha1.le
  have ha2_n : ¬(a 2 < z) := not_lt.mpr ha2.le
  have hc1_n : ¬(c 1 < z) := not_lt.mpr hc1.le
  have hc2_n : ¬(c 2 < z) := not_lt.mpr hc2.le
  have h := hasWp5LogAngleDefect10At_wp5RayCombo Finset.univ Finset.univ
    ![-1, 1, -1] a ![1, -1, 1] c pw3_sum qw3_sum (z := z)
    (fun i _ ↦ by fin_cases i <;> dsimp <;> linarith)
    (fun j _ ↦ by fin_cases j <;> dsimp <;> linarith)
    (wp5_fin3_12_sum_lt a _ z (not_lt.mpr ha0.le) ha1 ha2 (Or.inl rfl))
    (wp5_fin3_12_sum_lt c _ z (not_lt.mpr hc0.le) hc1 hc2 (Or.inr rfl))
  rw [wp5_fin3_raw_split a c z] at h
  have hval : wp5Fin3SplitExpr a c z =
      (1 / 2) * Real.log (((a 1 - a 0) ^ 2 * (c 1 - c 0) ^ 2 * (c 2 - a 0) * (a 2 - c 0)) /
        ((a 2 - a 0) ^ 2 * (c 2 - c 0) ^ 2 * (c 1 - a 0) * (a 1 - c 0))) := by
    rw [wp5Fin3SplitExpr_def]
    simp only [ha0, ha1_n, ha2_n, hc0, hc1_n, hc2_n, ne_self_iff_false, ↓reduceIte]
    split_ifs <;> try contradiction
    rw [abs_of_pos (by linarith : 0 < a 1 - a 0), abs_of_pos (by linarith : 0 < a 2 - a 0),
      abs_of_pos (by linarith : 0 < c 1 - c 0), abs_of_pos (by linarith : 0 < c 2 - c 0),
      abs_of_pos (by linarith : 0 < c 1 - a 0), abs_of_pos (by linarith : 0 < c 2 - a 0),
      abs_of_neg (by linarith : c 0 - a 1 < 0), abs_of_neg (by linarith : c 0 - a 2 < 0)]
    have h_a1a0 : 0 < a 1 - a 0 := sub_pos.mpr (lt_trans ha0 ha1)
    have h_c1c0 : 0 < c 1 - c 0 := sub_pos.mpr (lt_trans hc0 hc1)
    have h_c2a0 : 0 < c 2 - a 0 := sub_pos.mpr (lt_trans ha0 hc2)
    have h_a2c0 : 0 < a 2 - c 0 := sub_pos.mpr (lt_trans hc0 ha2)
    have h_a2a0 : 0 < a 2 - a 0 := sub_pos.mpr (lt_trans ha0 ha2)
    have h_c2c0 : 0 < c 2 - c 0 := sub_pos.mpr (lt_trans hc0 hc2)
    have h_c1a0 : 0 < c 1 - a 0 := sub_pos.mpr (lt_trans ha0 hc1)
    have h_a1c0 : 0 < a 1 - c 0 := sub_pos.mpr (lt_trans hc0 ha1)
    have hn : (a 1 - a 0) ^ 2 * (c 1 - c 0) ^ 2 * (c 2 - a 0) * (a 2 - c 0) ≠ 0 := by positivity
    have hd : (a 2 - a 0) ^ 2 * (c 2 - c 0) ^ 2 * (c 1 - a 0) * (a 1 - c 0) ≠ 0 := by positivity
    rw [Real.log_div hn hd,
      Real.log_mul (by positivity : (a 1 - a 0) ^ 2 * (c 1 - c 0) ^ 2 * (c 2 - a 0) ≠ 0)
        h_a2c0.ne',
      Real.log_mul (by positivity : (a 1 - a 0) ^ 2 * (c 1 - c 0) ^ 2 ≠ 0) h_c2a0.ne',
      Real.log_mul (by positivity : (a 1 - a 0) ^ 2 ≠ 0) (by positivity : (c 1 - c 0) ^ 2 ≠ 0),
      Real.log_mul (by positivity : (a 2 - a 0) ^ 2 * (c 2 - c 0) ^ 2 * (c 1 - a 0) ≠ 0)
        h_a1c0.ne',
      Real.log_mul (by positivity : (a 2 - a 0) ^ 2 * (c 2 - c 0) ^ 2 ≠ 0) h_c1a0.ne',
      Real.log_mul (by positivity : (a 2 - a 0) ^ 2 ≠ 0) (by positivity : (c 2 - c 0) ^ 2 ≠ 0),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat,
      show -(c 0 - a 1) = a 1 - c 0 by ring, show -(c 0 - a 2) = a 2 - c 0 by ring]
    ring
  rwa [hval] at h

/-- General $(0, 1)$ logarithmic angle defect formula along an interior axis rod when
$a_0, a_1 < z < a_2$ and $z < c_0, c_1, c_2$ with weights `![-1, 1, -1]` and `![1, -1, 1]`. -/
theorem hasWp5LogAngleDefect01At_fin3_20 {a c : Fin 3 → ℝ} {z : ℝ}
    (ha0 : a 0 < z) (ha1 : a 1 < z) (ha2 : z < a 2)
    (hc0 : z < c 0) (hc1 : z < c 1) (hc2 : z < c 2) :
    HasWp5LogAngleDefect01At (wp5RayComboV Finset.univ ![1, -1, 1] c)
      (wp5RayComboAlpha Finset.univ Finset.univ ![-1, 1, -1] a ![1, -1, 1] c) z
      ((1 / 2) * Real.log (((a 2 - a 1) ^ 2 * (c 0 - a 0) * (c 1 - a 1) * (c 2 - a 0)) /
        ((a 2 - a 0) ^ 2 * (c 1 - a 0) * (c 0 - a 1) * (c 2 - a 1)))) := by
  have ha2_n : ¬(a 2 < z) := not_lt.mpr ha2.le
  have hc0_n : ¬(c 0 < z) := not_lt.mpr hc0.le
  have hc1_n : ¬(c 1 < z) := not_lt.mpr hc1.le
  have hc2_n : ¬(c 2 < z) := not_lt.mpr hc2.le
  have h := hasWp5LogAngleDefect01At_wp5RayCombo Finset.univ Finset.univ
    ![-1, 1, -1] a ![1, -1, 1] c pw3_sum qw3_sum (z := z)
    (fun i _ ↦ by fin_cases i <;> dsimp <;> linarith)
    (fun j _ ↦ by fin_cases j <;> dsimp <;> linarith)
    (wp5_fin3_21_sum_lt a _ z ha0 ha1 ha2_n (Or.inl rfl))
    (wp5_fin3_20_sum_lt c _ z hc0_n hc1_n hc2_n)
  rw [wp5_fin3_raw_split a c z] at h
  have hval : wp5Fin3SplitExpr a c z =
      (1 / 2) * Real.log (((a 2 - a 1) ^ 2 * (c 0 - a 0) * (c 1 - a 1) * (c 2 - a 0)) /
        ((a 2 - a 0) ^ 2 * (c 1 - a 0) * (c 0 - a 1) * (c 2 - a 1))) := by
    rw [wp5Fin3SplitExpr_def]
    simp only [ha0, ha1, ha2_n, hc0_n, hc1_n, hc2_n, ne_self_iff_false, ↓reduceIte]
    split_ifs <;> try contradiction
    rw [abs_of_pos (by linarith : 0 < a 2 - a 0), abs_of_pos (by linarith : 0 < a 2 - a 1),
      abs_of_pos (by linarith : 0 < c 0 - a 0), abs_of_pos (by linarith : 0 < c 1 - a 0),
      abs_of_pos (by linarith : 0 < c 2 - a 0), abs_of_pos (by linarith : 0 < c 0 - a 1),
      abs_of_pos (by linarith : 0 < c 1 - a 1), abs_of_pos (by linarith : 0 < c 2 - a 1)]
    have h_a2a1 : 0 < a 2 - a 1 := sub_pos.mpr (lt_trans ha1 ha2)
    have h_c0a0 : 0 < c 0 - a 0 := sub_pos.mpr (lt_trans ha0 hc0)
    have h_c1a1 : 0 < c 1 - a 1 := sub_pos.mpr (lt_trans ha1 hc1)
    have h_c2a0 : 0 < c 2 - a 0 := sub_pos.mpr (lt_trans ha0 hc2)
    have h_a2a0 : 0 < a 2 - a 0 := sub_pos.mpr (lt_trans ha0 ha2)
    have h_c1a0 : 0 < c 1 - a 0 := sub_pos.mpr (lt_trans ha0 hc1)
    have h_c0a1 : 0 < c 0 - a 1 := sub_pos.mpr (lt_trans ha1 hc0)
    have h_c2a1 : 0 < c 2 - a 1 := sub_pos.mpr (lt_trans ha1 hc2)
    have hn : (a 2 - a 1) ^ 2 * (c 0 - a 0) * (c 1 - a 1) * (c 2 - a 0) ≠ 0 := by positivity
    have hd : (a 2 - a 0) ^ 2 * (c 1 - a 0) * (c 0 - a 1) * (c 2 - a 1) ≠ 0 := by positivity
    rw [Real.log_div hn hd,
      Real.log_mul (by positivity : (a 2 - a 1) ^ 2 * (c 0 - a 0) * (c 1 - a 1) ≠ 0)
        h_c2a0.ne',
      Real.log_mul (by positivity : (a 2 - a 1) ^ 2 * (c 0 - a 0) ≠ 0) h_c1a1.ne',
      Real.log_mul (by positivity : (a 2 - a 1) ^ 2 ≠ 0) h_c0a0.ne',
      Real.log_mul (by positivity : (a 2 - a 0) ^ 2 * (c 1 - a 0) * (c 0 - a 1) ≠ 0)
        h_c2a1.ne',
      Real.log_mul (by positivity : (a 2 - a 0) ^ 2 * (c 1 - a 0) ≠ 0) h_c0a1.ne',
      Real.log_mul (by positivity : (a 2 - a 0) ^ 2 ≠ 0) h_c1a0.ne',
      Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    ring
  rwa [hval] at h

end BalancingHelpers5D

/-! ### 2. Balancing Two Signed Spherical Masses (Section 7.1) -/

section TwoSphere5D

/-- Potential $u(\rho, z) = G_{\{z > n_1\}} + G_{\{s_2 < z < c\}}$ of the two-sphere
horizon--NMS configuration ($m_1 > 0$, $am_2 = |m_2| > 0$, rod lengths $\ell_2, \ell_3 > 0$). -/
noncomputable def twoSphere5DU (m₁ am₂ ℓ₂ ℓ₃ : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboU Finset.univ ![-1, 1, -1] ![-am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂ + 2 * m₁]

/-- Potential $v(\rho, z) = G_{\{c < z < s_1\}} + G_{\{z < n_2\}}$ of the two-sphere
horizon--NMS configuration ($m_1 > 0$, $am_2 = |m_2| > 0$, rod lengths $\ell_2, \ell_3 > 0$). -/
noncomputable def twoSphere5DV (am₂ ℓ₂ ℓ₃ : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboV Finset.univ ![1, -1, 1] ![am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂]

/-- Exact conformal factor $\alpha(\rho, z)$ of the two-sphere horizon--NMS configuration. -/
noncomputable def twoSphere5DAlpha (m₁ am₂ ℓ₂ ℓ₃ : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboAlpha Finset.univ Finset.univ
    ![-1, 1, -1] ![-am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂ + 2 * m₁]
    ![1, -1, 1] ![am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂]

theorem twoSphere5DU_def (m₁ am₂ ℓ₂ ℓ₃ : ℝ) (p : ℝ × ℝ) :
    twoSphere5DU m₁ am₂ ℓ₂ ℓ₃ p =
      wp5RayComboU Finset.univ ![-1, 1, -1] ![-am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂ + 2 * m₁] p := by rfl

theorem twoSphere5DV_def (am₂ ℓ₂ ℓ₃ : ℝ) (p : ℝ × ℝ) :
    twoSphere5DV am₂ ℓ₂ ℓ₃ p =
      wp5RayComboV Finset.univ ![1, -1, 1] ![am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂] p := by rfl

theorem twoSphere5DAlpha_def (m₁ am₂ ℓ₂ ℓ₃ : ℝ) (p : ℝ × ℝ) :
    twoSphere5DAlpha m₁ am₂ ℓ₂ ℓ₃ p =
      wp5RayComboAlpha Finset.univ Finset.univ
        ![-1, 1, -1] ![-am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂ + 2 * m₁]
        ![1, -1, 1] ![am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂] p := by rfl

/-- Explicit Green's-function expansion of $u$ for $\rho > 0$:
$u = G_{\{z > n_1\}} + G_{\{s_2 < z < c\}}$. -/
theorem twoSphere5DU_eq {m₁ am₂ ℓ₂ ℓ₃ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    twoSphere5DU m₁ am₂ ℓ₂ ℓ₃ p =
      upperRayGreen (ℓ₂ + ℓ₃ + am₂ + 2 * m₁) p +
        intervalGreen (-am₂) (ℓ₃ + am₂) p := by
  have hpart := lowerRayGreen_add_upperRayGreen (a := ℓ₂ + ℓ₃ + am₂ + 2 * m₁) hp
  rw [twoSphere5DU_def, wp5RayComboU_def, lowerRayCombo_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [intervalGreen_def]; linarith

/-- Explicit Green's-function expansion of $v$:
$v = G_{\{c < z < s_1\}} + G_{\{z < n_2\}}$. -/
theorem twoSphere5DV_eq (am₂ ℓ₂ ℓ₃ : ℝ) (p : ℝ × ℝ) :
    twoSphere5DV am₂ ℓ₂ ℓ₃ p =
      intervalGreen (ℓ₃ + am₂) (ℓ₂ + ℓ₃ + am₂) p + lowerRayGreen am₂ p := by
  rw [twoSphere5DV_def, wp5RayComboV_def, lowerRayCombo_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [intervalGreen_def]; ring

/-- Exact cancellation of the corner terms showing $U = u + v - 2 \log \rho$ equals
`wp5SuperpositionLapsePot` with one horizon rod $(s_1, n_1)$ and one NMS rod $(s_2, n_2)$. -/
theorem twoSphere5DLapsePot_eq {m₁ am₂ ℓ₂ ℓ₃ : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    twoSphere5DU m₁ am₂ ℓ₂ ℓ₃ p + twoSphere5DV am₂ ℓ₂ ℓ₃ p - 2 * Real.log p.1 =
      wp5SuperpositionLapsePot (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1))
        (fun _ ↦ ℓ₂ + ℓ₃ + am₂) (fun _ ↦ ℓ₂ + ℓ₃ + am₂ + 2 * m₁)
        (fun _ ↦ -am₂) (fun _ ↦ am₂) p := by
  rw [twoSphere5DU_eq hp, twoSphere5DV_eq, wp5SuperpositionLapsePot_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hpart := lowerRayGreen_add_upperRayGreen (a := ℓ₂ + ℓ₃ + am₂ + 2 * m₁) hp
  rw [zAxisGreen_def] at hpart
  rw [intervalGreen_def, intervalGreen_def, intervalGreen_def, intervalGreen_def]
  linarith

/-- Erratum #2 repair: the Green's function $G_{\{z < n_2\}}$ is
$\log(r_{N_2} + (z - n_2))$ rather than $\log(r_{N_2} - (z - n_2))$. -/
theorem twoSphere5D_repaired_lowerRay_eq (n₂ : ℝ) (p : ℝ × ℝ) :
    Real.log (poleDist n₂ p + (p.2 - n₂)) = lowerRayGreen n₂ p := by
  rw [lowerRayGreen_def, lowerRayArg_def]

/-- Erratum #2 counterexample: the printed term $\log(r_{N_2} - (z - n_2))$ disagrees with
$G_{\{z < n_2\}}$ at $(\rho, z) = (1, n_2 + 1)$ for every $n_2 \in \mathbb{R}$. -/
theorem twoSphere5D_printed_lowerRay_counterexample (n₂ : ℝ) :
    Real.log (poleDist n₂ (1, n₂ + 1) - ((n₂ + 1) - n₂)) ≠
      lowerRayGreen n₂ (1, n₂ + 1) := by
  rw [lowerRayGreen_def, lowerRayArg_apply, poleDist_apply]
  have hr : Real.sqrt (1 ^ 2 + (n₂ + 1 - n₂) ^ 2) = Real.sqrt 2 := by ring_nf
  rw [hr]
  have h1 : Real.sqrt 2 - ((n₂ + 1) - n₂) = Real.sqrt 2 - 1 := by ring
  have h2 : Real.sqrt 2 + (n₂ + 1 - n₂) = Real.sqrt 2 + 1 := by ring
  rw [h1, h2]
  have hsq : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ne_of_lt (Real.log_lt_log (by linarith) (by linarith))

/-- Vacuum verification of `(twoSphere5DU, twoSphere5DV, twoSphere5DAlpha)` on
`meridionalHalfPlane`. -/
theorem isWp5VacuumOn_twoSphere5D (m₁ am₂ ℓ₂ ℓ₃ : ℝ) :
    IsWp5VacuumOn meridionalHalfPlane (twoSphere5DU m₁ am₂ ℓ₂ ℓ₃) (twoSphere5DV am₂ ℓ₂ ℓ₃)
      (twoSphere5DAlpha m₁ am₂ ℓ₂ ℓ₃) :=
  isWp5VacuumOn_wp5RayCombo Finset.univ Finset.univ
    ![-1, 1, -1] ![-am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂ + 2 * m₁]
    ![1, -1, 1] ![am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂] pw3_sum qw3_sum

/-- Vanishing $(1, 0)$ logarithmic angle defect $b_1 = 0$ on the semi-infinite north axis rod
$\Gamma_1 = (n_1, \infty)$ of the two-sphere configuration. -/
theorem hasWp5LogAngleDefect10At_twoSphere5D_north {m₁ am₂ ℓ₂ ℓ₃ z : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < am₂) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃) (hz : ℓ₂ + ℓ₃ + am₂ + 2 * m₁ < z) :
    HasWp5LogAngleDefect10At (twoSphere5DU m₁ am₂ ℓ₂ ℓ₃)
      (twoSphere5DAlpha m₁ am₂ ℓ₂ ℓ₃) z 0 :=
  hasWp5LogAngleDefect10At_wp5RayCombo_north Finset.univ Finset.univ
    ![-1, 1, -1] ![-am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂ + 2 * m₁]
    ![1, -1, 1] ![am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂] pw3_sum qw3_sum
    (fun i _ ↦ by fin_cases i <;> dsimp <;> linarith)
    (fun j _ ↦ by fin_cases j <;> dsimp <;> linarith)

/-- Vanishing $(0, 1)$ logarithmic angle defect $b_4 = 0$ on the semi-infinite south axis rod
$\Gamma_4 = (-\infty, s_2)$ of the two-sphere configuration. -/
theorem hasWp5LogAngleDefect01At_twoSphere5D_south {m₁ am₂ ℓ₂ ℓ₃ z : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < am₂) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃) (hz : z < -am₂) :
    HasWp5LogAngleDefect01At (twoSphere5DV am₂ ℓ₂ ℓ₃)
      (twoSphere5DAlpha m₁ am₂ ℓ₂ ℓ₃) z 0 :=
  hasWp5LogAngleDefect01At_wp5RayCombo_south Finset.univ Finset.univ
    ![-1, 1, -1] ![-am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂ + 2 * m₁]
    ![1, -1, 1] ![am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂] pw3_sum qw3_sum
    (fun i _ ↦ by fin_cases i <;> dsimp <;> linarith)
    (fun j _ ↦ by fin_cases j <;> dsimp <;> linarith)

/-- Exact $(0, 1)$ logarithmic angle defect $b_2$ along the finite axis rod $\Gamma_2 = (c, s_1)$
of the two-sphere configuration, giving $b_1 - b_2 = -b_2$ as in the propagation formula. -/
theorem hasWp5LogAngleDefect01At_twoSphere5D_gamma2 {m₁ am₂ ℓ₂ ℓ₃ z : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < am₂) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃)
    (hz₁ : ℓ₃ + am₂ < z) (hz₂ : z < ℓ₂ + ℓ₃ + am₂) :
    HasWp5LogAngleDefect01At (twoSphere5DV am₂ ℓ₂ ℓ₃) (twoSphere5DAlpha m₁ am₂ ℓ₂ ℓ₃) z
      (-(1 / 2) * Real.log (((ℓ₂ + ℓ₃) ^ 2 * (ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂) ^ 2) /
        (ℓ₂ * (ℓ₂ + 2 * m₁) * (ℓ₂ + ℓ₃ + 2 * am₂) * (ℓ₂ + ℓ₃ + 2 * m₁)))) := by
  have h := hasWp5LogAngleDefect01At_fin3_21
    (a := ![-am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂ + 2 * m₁])
    (c := ![am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂]) (z := z)
    (by dsimp; linarith) (by dsimp; exact hz₁) (by dsimp; linarith)
    (by dsimp; linarith) (by dsimp; exact hz₁) (by dsimp; exact hz₂)
  have hsimp : (((ℓ₂ + ℓ₃ + am₂ + 2 * m₁ - -am₂) ^ 2 * (ℓ₂ + ℓ₃ + am₂ - am₂) ^ 2 *
        (ℓ₂ + ℓ₃ + am₂ - (ℓ₃ + am₂)) * (ℓ₂ + ℓ₃ + am₂ + 2 * m₁ - (ℓ₃ + am₂))) /
        ((ℓ₂ + ℓ₃ + am₂ + 2 * m₁ - (ℓ₃ + am₂)) ^ 2 * (ℓ₂ + ℓ₃ + am₂ - (ℓ₃ + am₂)) ^ 2 *
          (ℓ₂ + ℓ₃ + am₂ - -am₂) * (ℓ₂ + ℓ₃ + am₂ + 2 * m₁ - am₂))) =
      ((ℓ₂ + ℓ₃) ^ 2 * (ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂) ^ 2) /
        (ℓ₂ * (ℓ₂ + 2 * m₁) * (ℓ₂ + ℓ₃ + 2 * am₂) * (ℓ₂ + ℓ₃ + 2 * m₁)) := by
    have h1 : 0 < ℓ₂ + 2 * m₁ := by positivity
    have h2 : 0 < ℓ₂ + ℓ₃ + 2 * am₂ := by positivity
    have h3 : 0 < ℓ₂ + ℓ₃ + 2 * m₁ := by positivity
    have h4 : (ℓ₂ + ℓ₃ + am₂ + 2 * m₁ - (ℓ₃ + am₂)) ^ 2 * (ℓ₂ + ℓ₃ + am₂ - (ℓ₃ + am₂)) ^ 2 *
        (ℓ₂ + ℓ₃ + am₂ - -am₂) * (ℓ₂ + ℓ₃ + am₂ + 2 * m₁ - am₂) ≠ 0 := by
      have : ℓ₂ + ℓ₃ + am₂ + 2 * m₁ - (ℓ₃ + am₂) = ℓ₂ + 2 * m₁ := by ring
      have : ℓ₂ + ℓ₃ + am₂ - (ℓ₃ + am₂) = ℓ₂ := by ring
      have : ℓ₂ + ℓ₃ + am₂ - -am₂ = ℓ₂ + ℓ₃ + 2 * am₂ := by ring
      have : ℓ₂ + ℓ₃ + am₂ + 2 * m₁ - am₂ = ℓ₂ + ℓ₃ + 2 * m₁ := by ring
      rw [‹ℓ₂ + ℓ₃ + am₂ + 2 * m₁ - (ℓ₃ + am₂) = _›, ‹ℓ₂ + ℓ₃ + am₂ - (ℓ₃ + am₂) = _›,
        ‹ℓ₂ + ℓ₃ + am₂ - -am₂ = _›, ‹ℓ₂ + ℓ₃ + am₂ + 2 * m₁ - am₂ = _›]
      positivity
    rw [div_eq_div_iff h4 (by positivity)]; ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  rwa [hsimp] at h

/-- Exact $(1, 0)$ logarithmic angle defect $b_3$ along the finite axis rod $\Gamma_3 = (n_2, c)$
of the two-sphere configuration, giving $b_3 - b_4 = b_3$. -/
theorem hasWp5LogAngleDefect10At_twoSphere5D_gamma3 {m₁ am₂ ℓ₂ ℓ₃ z : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < am₂) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃) (hz₁ : am₂ < z) (hz₂ : z < ℓ₃ + am₂) :
    HasWp5LogAngleDefect10At (twoSphere5DU m₁ am₂ ℓ₂ ℓ₃) (twoSphere5DAlpha m₁ am₂ ℓ₂ ℓ₃) z
      ((1 / 2) * Real.log ((ℓ₃ * (ℓ₂ + ℓ₃ + 2 * m₁) * (ℓ₂ + ℓ₃ + 2 * am₂) * (ℓ₃ + 2 * am₂)) /
        ((ℓ₂ + ℓ₃) ^ 2 * (ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂) ^ 2))) := by
  have h := hasWp5LogAngleDefect10At_fin3_12
    (a := ![-am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂ + 2 * m₁])
    (c := ![am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂]) (z := z)
    (by dsimp; linarith) (by dsimp; exact hz₂) (by dsimp; linarith)
    (by dsimp; exact hz₁) (by dsimp; exact hz₂) (by dsimp; linarith)
  have hsimp : (((ℓ₃ + am₂ - -am₂) ^ 2 * (ℓ₃ + am₂ - am₂) ^ 2 *
        (ℓ₂ + ℓ₃ + am₂ - -am₂) * (ℓ₂ + ℓ₃ + am₂ + 2 * m₁ - am₂)) /
        ((ℓ₂ + ℓ₃ + am₂ + 2 * m₁ - -am₂) ^ 2 * (ℓ₂ + ℓ₃ + am₂ - am₂) ^ 2 *
          (ℓ₃ + am₂ - -am₂) * (ℓ₃ + am₂ - am₂))) =
      (ℓ₃ * (ℓ₂ + ℓ₃ + 2 * m₁) * (ℓ₂ + ℓ₃ + 2 * am₂) * (ℓ₃ + 2 * am₂)) /
        ((ℓ₂ + ℓ₃) ^ 2 * (ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂) ^ 2) := by
    have h4 : (ℓ₂ + ℓ₃ + am₂ + 2 * m₁ - -am₂) ^ 2 * (ℓ₂ + ℓ₃ + am₂ - am₂) ^ 2 *
        (ℓ₃ + am₂ - -am₂) * (ℓ₃ + am₂ - am₂) ≠ 0 := by
      have : ℓ₂ + ℓ₃ + am₂ + 2 * m₁ - -am₂ = ℓ₂ + ℓ₃ + 2 * m₁ + 2 * am₂ := by ring
      have : ℓ₂ + ℓ₃ + am₂ - am₂ = ℓ₂ + ℓ₃ := by ring
      have : ℓ₃ + am₂ - -am₂ = ℓ₃ + 2 * am₂ := by ring
      have : ℓ₃ + am₂ - am₂ = ℓ₃ := by ring
      rw [‹ℓ₂ + ℓ₃ + am₂ + 2 * m₁ - -am₂ = _›, ‹ℓ₂ + ℓ₃ + am₂ - am₂ = _›,
        ‹ℓ₃ + am₂ - -am₂ = _›, ‹ℓ₃ + am₂ - am₂ = _›]
      positivity
    rw [div_eq_div_iff h4 (by positivity)]; ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  rwa [hsimp] at h

/-- Complete two-sphere balancing theorem: for $\ell > 0$ and $m_1 = |m_2| = (3 + 2\sqrt{3})\ell$,
all four axis rods $\Gamma_1, \Gamma_2, \Gamma_3, \Gamma_4$ of `(twoSphere5DU, twoSphere5DV,
twoSphere5DAlpha)` are free of conical singularities ($b_1 = b_2 = b_3 = b_4 = 0$). -/
theorem twoSphere5D_balanced {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let m := (3 + 2 * Real.sqrt 3) * ℓ
    IsWp5VacuumOn meridionalHalfPlane (twoSphere5DU m m ℓ ℓ) (twoSphere5DV m ℓ ℓ)
        (twoSphere5DAlpha m m ℓ ℓ) ∧
      (∀ z > 2 * ℓ + 3 * m,
        HasWp5LogAngleDefect10At (twoSphere5DU m m ℓ ℓ) (twoSphere5DAlpha m m ℓ ℓ) z 0) ∧
      (∀ z ∈ Ioo (ℓ + m) (2 * ℓ + m),
        HasWp5LogAngleDefect01At (twoSphere5DV m ℓ ℓ) (twoSphere5DAlpha m m ℓ ℓ) z 0) ∧
      (∀ z ∈ Ioo m (ℓ + m),
        HasWp5LogAngleDefect10At (twoSphere5DU m m ℓ ℓ) (twoSphere5DAlpha m m ℓ ℓ) z 0) ∧
      (∀ z < -m,
        HasWp5LogAngleDefect01At (twoSphere5DV m ℓ ℓ) (twoSphere5DAlpha m m ℓ ℓ) z 0) := by
  intro m
  have hm : 0 < m := mul_pos (by positivity) hℓ
  have hroot : (1 + (3 + 2 * Real.sqrt 3)) ^ 2 = 4 * (1 + 2 * (3 + 2 * Real.sqrt 3)) := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination 4 * hsq
  have hfrac2 : ((ℓ + ℓ) ^ 2 * (ℓ + ℓ + 2 * m + 2 * m) ^ 2) /
      (ℓ * (ℓ + 2 * m) * (ℓ + ℓ + 2 * m) * (ℓ + ℓ + 2 * m)) = 1 := by
    have hd : ℓ * (ℓ + 2 * m) * (ℓ + ℓ + 2 * m) * (ℓ + ℓ + 2 * m) ≠ 0 := by positivity
    rw [div_eq_one_iff_eq hd]
    have h4 : (ℓ + m) ^ 2 = 4 * ℓ * (ℓ + 2 * m) := by
      have h1 : (ℓ + (3 + 2 * Real.sqrt 3) * ℓ) ^ 2 =
          (1 + (3 + 2 * Real.sqrt 3)) ^ 2 * ℓ ^ 2 := by ring
      have h2 : 4 * ℓ * (ℓ + 2 * ((3 + 2 * Real.sqrt 3) * ℓ)) =
          4 * (1 + 2 * (3 + 2 * Real.sqrt 3)) * ℓ ^ 2 := by ring
      change (ℓ + (3 + 2 * Real.sqrt 3) * ℓ) ^ 2 =
        4 * ℓ * (ℓ + 2 * ((3 + 2 * Real.sqrt 3) * ℓ))
      rw [h1, h2, hroot]
    have h5 : (ℓ + ℓ) ^ 2 * (ℓ + ℓ + 2 * m + 2 * m) ^ 2 =
        (4 * ℓ * (ℓ + 2 * m)) ^ 2 := by ring
    have h6 : ℓ * (ℓ + 2 * m) * (ℓ + ℓ + 2 * m) * (ℓ + ℓ + 2 * m) =
        (4 * ℓ * (ℓ + 2 * m)) * (ℓ + m) ^ 2 := by ring
    rw [h5, h6, h4]; ring
  have hfrac3 : (ℓ * (ℓ + ℓ + 2 * m) * (ℓ + ℓ + 2 * m) * (ℓ + 2 * m)) /
      ((ℓ + ℓ) ^ 2 * (ℓ + ℓ + 2 * m + 2 * m) ^ 2) = 1 := by
    have hd : (ℓ + ℓ) ^ 2 * (ℓ + ℓ + 2 * m + 2 * m) ^ 2 ≠ 0 := by positivity
    rw [div_eq_one_iff_eq hd]
    rw [div_eq_one_iff_eq (by positivity)] at hfrac2
    linarith
  refine ⟨isWp5VacuumOn_twoSphere5D m m ℓ ℓ, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hasWp5LogAngleDefect10At_twoSphere5D_north hm hm hℓ hℓ (by linarith)
  · intro z hz
    have h := hasWp5LogAngleDefect01At_twoSphere5D_gamma2 hm hm hℓ hℓ hz.1 (by linarith [hz.2])
    rw [hfrac2, Real.log_one, mul_zero] at h
    exact h
  · intro z hz
    have h := hasWp5LogAngleDefect10At_twoSphere5D_gamma3 hm hm hℓ hℓ hz.1 hz.2
    rw [hfrac3, Real.log_one, mul_zero] at h
    exact h
  · intro z hz
    exact hasWp5LogAngleDefect01At_twoSphere5D_south hm hm hℓ hℓ hz

/-- 5D Hopf Komar sphere integral limit for `twoSphere5D`, proving $m_{\mathrm{ADM}} =
\frac{3\pi}{2}(m_1 - |m_2|)$. -/
theorem tendsto_wp5KomarSphereIntegral_twoSphere5D (m₁ am₂ ℓ₂ ℓ₃ : ℝ) :
    Tendsto (wp5KomarSphereIntegral
        (fun p ↦ twoSphere5DU m₁ am₂ ℓ₂ ℓ₃ p + twoSphere5DV am₂ ℓ₂ ℓ₃ p - 2 * Real.log p.1))
      atTop (𝓝 ((3 * Real.pi / 2) * (m₁ - am₂))) :=
  tendsto_wp5KomarSphereIntegral_of_lapsePot_eq
    (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1))
    (fun _ ↦ ℓ₂ + ℓ₃ + am₂) (fun _ ↦ ℓ₂ + ℓ₃ + am₂ + 2 * m₁) (fun _ ↦ -am₂) (fun _ ↦ am₂)
    _ _ (fun _ hp ↦ twoSphere5DLapsePot_eq hp)
    (by simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; ring)

/-- Vanishing ADM/Komar mass of the balanced two-sphere configuration ($m_1 = |m_2| =
(3 + 2\sqrt{3})\ell$). -/
theorem twoSphere5D_balanced_zero_mass {ℓ : ℝ} :
    let m := (3 + 2 * Real.sqrt 3) * ℓ
    Tendsto (wp5KomarSphereIntegral
        (fun p ↦ twoSphere5DU m m ℓ ℓ p + twoSphere5DV m ℓ ℓ p - 2 * Real.log p.1))
      atTop (𝓝 0) := by
  intro m
  simpa using tendsto_wp5KomarSphereIntegral_twoSphere5D m m ℓ ℓ

/-- No-balancing obstruction for like-sign spherical masses: for either two spherical horizons
($m_1, m_2 > 0$) or two spherical NMSs ($m_1, m_2 < 0$) separated by finite axis rods of lengths
$\ell_2, \ell_3 > 0$, $b_1 - b_2 > 0$ strictly, so balancing is impossible. -/
theorem twoLikeSphericalMasses5D_defectDiff_pos {am₁ am₂ ℓ₂ ℓ₃ : ℝ}
    (hm₁ : 0 < am₁) (hm₂ : 0 < am₂) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃) :
    0 < (1 / 2 : ℝ) * Real.log (((ℓ₂ + ℓ₃ + 2 * am₁) ^ 2 * (ℓ₂ + ℓ₃ + 2 * am₂) ^ 2) /
      (ℓ₂ * (ℓ₂ + ℓ₃) * (ℓ₂ + 2 * am₁) * (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * am₂))) := by
  have hd : 0 < ℓ₂ * (ℓ₂ + ℓ₃) * (ℓ₂ + 2 * am₁) * (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * am₂) := by positivity
  have ha : ℓ₂ * (ℓ₂ + 2 * am₁) < (ℓ₂ + ℓ₃ + 2 * am₁) * (ℓ₂ + ℓ₃ + 2 * am₂) := by nlinarith
  have hb : (ℓ₂ + ℓ₃) * (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * am₂) <
      (ℓ₂ + ℓ₃ + 2 * am₁) * (ℓ₂ + ℓ₃ + 2 * am₂) := by nlinarith
  have hprod : ℓ₂ * (ℓ₂ + ℓ₃) * (ℓ₂ + 2 * am₁) * (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * am₂) <
      (ℓ₂ + ℓ₃ + 2 * am₁) ^ 2 * (ℓ₂ + ℓ₃ + 2 * am₂) ^ 2 := by
    calc ℓ₂ * (ℓ₂ + ℓ₃) * (ℓ₂ + 2 * am₁) * (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * am₂)
        = (ℓ₂ * (ℓ₂ + 2 * am₁)) * ((ℓ₂ + ℓ₃) * (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * am₂)) := by ring
      _ < ((ℓ₂ + ℓ₃ + 2 * am₁) * (ℓ₂ + ℓ₃ + 2 * am₂)) *
            ((ℓ₂ + ℓ₃ + 2 * am₁) * (ℓ₂ + ℓ₃ + 2 * am₂)) :=
          mul_lt_mul' ha.le hb (by positivity) (by positivity)
      _ = (ℓ₂ + ℓ₃ + 2 * am₁) ^ 2 * (ℓ₂ + ℓ₃ + 2 * am₂) ^ 2 := by ring
  exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div hd).mpr hprod))

/-- Potential $u(\rho, z) = G_{\{z > n_1\}} + G_{\{n_2 < z < c\}}$ of two spherical horizons
($m_1, m_2 > 0$) separated by finite axis rods of lengths $\ell_2, \ell_3 > 0$. -/
noncomputable def twoHorizonSpheres5DU (m₁ m₂ ℓ₂ ℓ₃ : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboU Finset.univ ![-1, 1, -1] ![m₂, ℓ₃ + m₂, ℓ₂ + ℓ₃ + m₂ + 2 * m₁]

/-- Potential $v(\rho, z) = G_{\{c < z < s_1\}} + G_{\{z < s_2\}}$ of two spherical horizons
($m_1, m_2 > 0$) separated by finite axis rods of lengths $\ell_2, \ell_3 > 0$. -/
noncomputable def twoHorizonSpheres5DV (m₂ ℓ₂ ℓ₃ : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboV Finset.univ ![1, -1, 1] ![-m₂, ℓ₃ + m₂, ℓ₂ + ℓ₃ + m₂]

/-- Exact conformal factor $\alpha(\rho, z)$ of two spherical horizons. -/
noncomputable def twoHorizonSpheres5DAlpha (m₁ m₂ ℓ₂ ℓ₃ : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboAlpha Finset.univ Finset.univ
    ![-1, 1, -1] ![m₂, ℓ₃ + m₂, ℓ₂ + ℓ₃ + m₂ + 2 * m₁]
    ![1, -1, 1] ![-m₂, ℓ₃ + m₂, ℓ₂ + ℓ₃ + m₂]

/-- Vacuum verification of `(twoHorizonSpheres5DU, twoHorizonSpheres5DV,
twoHorizonSpheres5DAlpha)` on `meridionalHalfPlane`. -/
theorem isWp5VacuumOn_twoHorizonSpheres5D (m₁ m₂ ℓ₂ ℓ₃ : ℝ) :
    IsWp5VacuumOn meridionalHalfPlane (twoHorizonSpheres5DU m₁ m₂ ℓ₂ ℓ₃)
      (twoHorizonSpheres5DV m₂ ℓ₂ ℓ₃) (twoHorizonSpheres5DAlpha m₁ m₂ ℓ₂ ℓ₃) :=
  isWp5VacuumOn_wp5RayCombo Finset.univ Finset.univ
    ![-1, 1, -1] ![m₂, ℓ₃ + m₂, ℓ₂ + ℓ₃ + m₂ + 2 * m₁]
    ![1, -1, 1] ![-m₂, ℓ₃ + m₂, ℓ₂ + ℓ₃ + m₂] pw3_sum qw3_sum

/-- Exact $(0, 1)$ logarithmic angle defect $b_2$ along $\Gamma_2 = (c, s_1)$ for two spherical
horizons ($m_1, m_2 > 0$), matching Eq. (7.15) with $b_1 = 0$ on $\Gamma_1$. -/
theorem hasWp5LogAngleDefect01At_twoHorizonSpheres5D_gamma2 {m₁ m₂ ℓ₂ ℓ₃ z : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃)
    (hz₁ : ℓ₃ + m₂ < z) (hz₂ : z < ℓ₂ + ℓ₃ + m₂) :
    HasWp5LogAngleDefect01At (twoHorizonSpheres5DV m₂ ℓ₂ ℓ₃)
      (twoHorizonSpheres5DAlpha m₁ m₂ ℓ₂ ℓ₃) z
      (-(1 / 2) * Real.log (((ℓ₂ + ℓ₃ + 2 * m₁) ^ 2 * (ℓ₂ + ℓ₃ + 2 * m₂) ^ 2) /
        (ℓ₂ * (ℓ₂ + ℓ₃) * (ℓ₂ + 2 * m₁) * (ℓ₂ + ℓ₃ + 2 * m₁ + 2 * m₂)))) := by
  have h := hasWp5LogAngleDefect01At_fin3_21
    (a := ![m₂, ℓ₃ + m₂, ℓ₂ + ℓ₃ + m₂ + 2 * m₁])
    (c := ![-m₂, ℓ₃ + m₂, ℓ₂ + ℓ₃ + m₂]) (z := z)
    (by dsimp; linarith) (by dsimp; exact hz₁) (by dsimp; linarith)
    (by dsimp; linarith) (by dsimp; exact hz₁) (by dsimp; exact hz₂)
  have hsimp : (((ℓ₂ + ℓ₃ + m₂ + 2 * m₁ - m₂) ^ 2 * (ℓ₂ + ℓ₃ + m₂ - -m₂) ^ 2 *
        (ℓ₂ + ℓ₃ + m₂ - (ℓ₃ + m₂)) * (ℓ₂ + ℓ₃ + m₂ + 2 * m₁ - (ℓ₃ + m₂))) /
        ((ℓ₂ + ℓ₃ + m₂ + 2 * m₁ - (ℓ₃ + m₂)) ^ 2 * (ℓ₂ + ℓ₃ + m₂ - (ℓ₃ + m₂)) ^ 2 *
          (ℓ₂ + ℓ₃ + m₂ - m₂) * (ℓ₂ + ℓ₃ + m₂ + 2 * m₁ - -m₂))) =
      ((ℓ₂ + ℓ₃ + 2 * m₁) ^ 2 * (ℓ₂ + ℓ₃ + 2 * m₂) ^ 2) /
        (ℓ₂ * (ℓ₂ + ℓ₃) * (ℓ₂ + 2 * m₁) * (ℓ₂ + ℓ₃ + 2 * m₁ + 2 * m₂)) := by
    have h4 : (ℓ₂ + ℓ₃ + m₂ + 2 * m₁ - (ℓ₃ + m₂)) ^ 2 * (ℓ₂ + ℓ₃ + m₂ - (ℓ₃ + m₂)) ^ 2 *
        (ℓ₂ + ℓ₃ + m₂ - m₂) * (ℓ₂ + ℓ₃ + m₂ + 2 * m₁ - -m₂) ≠ 0 := by
      have : ℓ₂ + ℓ₃ + m₂ + 2 * m₁ - (ℓ₃ + m₂) = ℓ₂ + 2 * m₁ := by ring
      have : ℓ₂ + ℓ₃ + m₂ - (ℓ₃ + m₂) = ℓ₂ := by ring
      have : ℓ₂ + ℓ₃ + m₂ - m₂ = ℓ₂ + ℓ₃ := by ring
      have : ℓ₂ + ℓ₃ + m₂ + 2 * m₁ - -m₂ = ℓ₂ + ℓ₃ + 2 * m₁ + 2 * m₂ := by ring
      rw [‹ℓ₂ + ℓ₃ + m₂ + 2 * m₁ - (ℓ₃ + m₂) = _›, ‹ℓ₂ + ℓ₃ + m₂ - (ℓ₃ + m₂) = _›,
        ‹ℓ₂ + ℓ₃ + m₂ - m₂ = _›, ‹ℓ₂ + ℓ₃ + m₂ + 2 * m₁ - -m₂ = _›]
      positivity
    rw [div_eq_div_iff h4 (by positivity)]; ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  rwa [hsimp] at h

/-- Non-balancing obstruction for two spherical horizons ($m_1, m_2 > 0$): on the north
semi-infinite axis $\Gamma_1 = (n_1, \infty)$ we have $b_1 = 0$, while on $\Gamma_2 = (c, s_1)$
we have $b_2 < 0$ (hence $b_1 - b_2 > 0$ and $b_2 \neq 0$). -/
theorem twoHorizonSpheres5D_unbalanced {m₁ m₂ ℓ₂ ℓ₃ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃) :
    IsWp5VacuumOn meridionalHalfPlane (twoHorizonSpheres5DU m₁ m₂ ℓ₂ ℓ₃)
        (twoHorizonSpheres5DV m₂ ℓ₂ ℓ₃) (twoHorizonSpheres5DAlpha m₁ m₂ ℓ₂ ℓ₃) ∧
      (∀ z > ℓ₂ + ℓ₃ + m₂ + 2 * m₁,
        HasWp5LogAngleDefect10At (twoHorizonSpheres5DU m₁ m₂ ℓ₂ ℓ₃)
          (twoHorizonSpheres5DAlpha m₁ m₂ ℓ₂ ℓ₃) z 0) ∧
      ∃ b₂ : ℝ, b₂ < 0 ∧ b₂ ≠ 0 ∧
        ∀ z ∈ Ioo (ℓ₃ + m₂) (ℓ₂ + ℓ₃ + m₂),
          HasWp5LogAngleDefect01At (twoHorizonSpheres5DV m₂ ℓ₂ ℓ₃)
            (twoHorizonSpheres5DAlpha m₁ m₂ ℓ₂ ℓ₃) z b₂ := by
  have hpos := twoLikeSphericalMasses5D_defectDiff_pos hm₁ hm₂ hℓ₂ hℓ₃
  refine ⟨isWp5VacuumOn_twoHorizonSpheres5D m₁ m₂ ℓ₂ ℓ₃, fun z hz ↦ ?_, _,
    neg_lt_zero.mpr hpos, (neg_lt_zero.mpr hpos).ne, fun z hz ↦ ?_⟩
  · exact hasWp5LogAngleDefect10At_wp5RayCombo_north Finset.univ Finset.univ
      ![-1, 1, -1] ![m₂, ℓ₃ + m₂, ℓ₂ + ℓ₃ + m₂ + 2 * m₁]
      ![1, -1, 1] ![-m₂, ℓ₃ + m₂, ℓ₂ + ℓ₃ + m₂] pw3_sum qw3_sum
      (fun i _ ↦ by fin_cases i <;> dsimp <;> linarith)
      (fun j _ ↦ by fin_cases j <;> dsimp <;> linarith)
  · simpa [neg_mul] using
      hasWp5LogAngleDefect01At_twoHorizonSpheres5D_gamma2 hm₁ hm₂ hℓ₂ hℓ₃ hz.1 hz.2

/-- Potential $u(\rho, z) = G_{\{z > s_1\}} + G_{\{s_2 < z < c\}}$ of two spherical NMSs
($am_1 = |m_1| > 0$, $am_2 = |m_2| > 0$) separated by finite axis rods $\ell_2, \ell_3 > 0$. -/
noncomputable def twoNMSSpheres5DU (am₂ ℓ₂ ℓ₃ : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboU Finset.univ ![-1, 1, -1] ![-am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂]

/-- Potential $v(\rho, z) = G_{\{c < z < n_1\}} + G_{\{z < n_2\}}$ of two spherical NMSs
($am_1 = |m_1| > 0$, $am_2 = |m_2| > 0$) separated by finite axis rods $\ell_2, \ell_3 > 0$. -/
noncomputable def twoNMSSpheres5DV (am₁ am₂ ℓ₂ ℓ₃ : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboV Finset.univ ![1, -1, 1] ![am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂ + 2 * am₁]

/-- Exact conformal factor $\alpha(\rho, z)$ of two spherical NMSs. -/
noncomputable def twoNMSSpheres5DAlpha (am₁ am₂ ℓ₂ ℓ₃ : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboAlpha Finset.univ Finset.univ
    ![-1, 1, -1] ![-am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂]
    ![1, -1, 1] ![am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂ + 2 * am₁]

/-- Vacuum verification of `(twoNMSSpheres5DU, twoNMSSpheres5DV, twoNMSSpheres5DAlpha)` on
`meridionalHalfPlane`. -/
theorem isWp5VacuumOn_twoNMSSpheres5D (am₁ am₂ ℓ₂ ℓ₃ : ℝ) :
    IsWp5VacuumOn meridionalHalfPlane (twoNMSSpheres5DU am₂ ℓ₂ ℓ₃)
      (twoNMSSpheres5DV am₁ am₂ ℓ₂ ℓ₃) (twoNMSSpheres5DAlpha am₁ am₂ ℓ₂ ℓ₃) :=
  isWp5VacuumOn_wp5RayCombo Finset.univ Finset.univ
    ![-1, 1, -1] ![-am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂]
    ![1, -1, 1] ![am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂ + 2 * am₁] pw3_sum qw3_sum

/-- Exact $(0, 1)$ logarithmic angle defect $b_2$ along $\Gamma_2 = (c, s_1)$ for two spherical
NMSs ($am_1, am_2 > 0$), matching Eq. (7.15) with $b_1 = 0$ on $\Gamma_1$. -/
theorem hasWp5LogAngleDefect01At_twoNMSSpheres5D_gamma2 {am₁ am₂ ℓ₂ ℓ₃ z : ℝ} (hm₁ : 0 < am₁)
    (hm₂ : 0 < am₂) (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃)
    (hz₁ : ℓ₃ + am₂ < z) (hz₂ : z < ℓ₂ + ℓ₃ + am₂) :
    HasWp5LogAngleDefect01At (twoNMSSpheres5DV am₁ am₂ ℓ₂ ℓ₃)
      (twoNMSSpheres5DAlpha am₁ am₂ ℓ₂ ℓ₃) z
      (-(1 / 2) * Real.log (((ℓ₂ + ℓ₃ + 2 * am₁) ^ 2 * (ℓ₂ + ℓ₃ + 2 * am₂) ^ 2) /
        (ℓ₂ * (ℓ₂ + ℓ₃) * (ℓ₂ + 2 * am₁) * (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * am₂)))) := by
  have h := hasWp5LogAngleDefect01At_fin3_21
    (a := ![-am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂])
    (c := ![am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂ + 2 * am₁]) (z := z)
    (by dsimp; linarith) (by dsimp; exact hz₁) (by dsimp; exact hz₂)
    (by dsimp; linarith) (by dsimp; exact hz₁) (by dsimp; linarith)
  have hsimp : (((ℓ₂ + ℓ₃ + am₂ - -am₂) ^ 2 * (ℓ₂ + ℓ₃ + am₂ + 2 * am₁ - am₂) ^ 2 *
        (ℓ₂ + ℓ₃ + am₂ + 2 * am₁ - (ℓ₃ + am₂)) * (ℓ₂ + ℓ₃ + am₂ - (ℓ₃ + am₂))) /
        ((ℓ₂ + ℓ₃ + am₂ - (ℓ₃ + am₂)) ^ 2 * (ℓ₂ + ℓ₃ + am₂ + 2 * am₁ - (ℓ₃ + am₂)) ^ 2 *
          (ℓ₂ + ℓ₃ + am₂ + 2 * am₁ - -am₂) * (ℓ₂ + ℓ₃ + am₂ - am₂))) =
      ((ℓ₂ + ℓ₃ + 2 * am₁) ^ 2 * (ℓ₂ + ℓ₃ + 2 * am₂) ^ 2) /
        (ℓ₂ * (ℓ₂ + ℓ₃) * (ℓ₂ + 2 * am₁) * (ℓ₂ + ℓ₃ + 2 * am₁ + 2 * am₂)) := by
    have h4 : (ℓ₂ + ℓ₃ + am₂ - (ℓ₃ + am₂)) ^ 2 * (ℓ₂ + ℓ₃ + am₂ + 2 * am₁ - (ℓ₃ + am₂)) ^ 2 *
        (ℓ₂ + ℓ₃ + am₂ + 2 * am₁ - -am₂) * (ℓ₂ + ℓ₃ + am₂ - am₂) ≠ 0 := by
      have : ℓ₂ + ℓ₃ + am₂ - (ℓ₃ + am₂) = ℓ₂ := by ring
      have : ℓ₂ + ℓ₃ + am₂ + 2 * am₁ - (ℓ₃ + am₂) = ℓ₂ + 2 * am₁ := by ring
      have : ℓ₂ + ℓ₃ + am₂ + 2 * am₁ - -am₂ = ℓ₂ + ℓ₃ + 2 * am₁ + 2 * am₂ := by ring
      have : ℓ₂ + ℓ₃ + am₂ - am₂ = ℓ₂ + ℓ₃ := by ring
      rw [‹ℓ₂ + ℓ₃ + am₂ - (ℓ₃ + am₂) = _›, ‹ℓ₂ + ℓ₃ + am₂ + 2 * am₁ - (ℓ₃ + am₂) = _›,
        ‹ℓ₂ + ℓ₃ + am₂ + 2 * am₁ - -am₂ = _›, ‹ℓ₂ + ℓ₃ + am₂ - am₂ = _›]
      positivity
    rw [div_eq_div_iff h4 (by positivity)]; ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  rwa [hsimp] at h

/-- Non-balancing obstruction for two spherical NMSs ($m_1, m_2 < 0$): on the north
semi-infinite axis $\Gamma_1 = (n_1, \infty)$ we have $b_1 = 0$, while on $\Gamma_2 = (c, s_1)$
we have $b_2 < 0$ (hence $b_1 - b_2 > 0$ and $b_2 \neq 0$). -/
theorem twoNMSSpheres5D_unbalanced {am₁ am₂ ℓ₂ ℓ₃ : ℝ} (hm₁ : 0 < am₁) (hm₂ : 0 < am₂)
    (hℓ₂ : 0 < ℓ₂) (hℓ₃ : 0 < ℓ₃) :
    IsWp5VacuumOn meridionalHalfPlane (twoNMSSpheres5DU am₂ ℓ₂ ℓ₃)
        (twoNMSSpheres5DV am₁ am₂ ℓ₂ ℓ₃) (twoNMSSpheres5DAlpha am₁ am₂ ℓ₂ ℓ₃) ∧
      (∀ z > ℓ₂ + ℓ₃ + am₂ + 2 * am₁,
        HasWp5LogAngleDefect10At (twoNMSSpheres5DU am₂ ℓ₂ ℓ₃)
          (twoNMSSpheres5DAlpha am₁ am₂ ℓ₂ ℓ₃) z 0) ∧
      ∃ b₂ : ℝ, b₂ < 0 ∧ b₂ ≠ 0 ∧
        ∀ z ∈ Ioo (ℓ₃ + am₂) (ℓ₂ + ℓ₃ + am₂),
          HasWp5LogAngleDefect01At (twoNMSSpheres5DV am₁ am₂ ℓ₂ ℓ₃)
            (twoNMSSpheres5DAlpha am₁ am₂ ℓ₂ ℓ₃) z b₂ := by
  have hpos := twoLikeSphericalMasses5D_defectDiff_pos hm₁ hm₂ hℓ₂ hℓ₃
  refine ⟨isWp5VacuumOn_twoNMSSpheres5D am₁ am₂ ℓ₂ ℓ₃, fun z hz ↦ ?_, _,
    neg_lt_zero.mpr hpos, (neg_lt_zero.mpr hpos).ne, fun z hz ↦ ?_⟩
  · exact hasWp5LogAngleDefect10At_wp5RayCombo_north Finset.univ Finset.univ
      ![-1, 1, -1] ![-am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂]
      ![1, -1, 1] ![am₂, ℓ₃ + am₂, ℓ₂ + ℓ₃ + am₂ + 2 * am₁] pw3_sum qw3_sum
      (fun i _ ↦ by fin_cases i <;> dsimp <;> linarith)
      (fun j _ ↦ by fin_cases j <;> dsimp <;> linarith)
  · simpa [neg_mul] using
      hasWp5LogAngleDefect01At_twoNMSSpheres5D_gamma2 hm₁ hm₂ hℓ₂ hℓ₃ hz.1 hz.2

end TwoSphere5D

end Papers.arxiv_2105_13260
