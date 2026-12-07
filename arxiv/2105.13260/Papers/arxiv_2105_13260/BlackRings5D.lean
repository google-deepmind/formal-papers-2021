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

public import Papers.arxiv_2105_13260.SignedMassExamples5D

/-!
# Signed-Mass Static Black Rings in 5D (Section 5.2)

Weyl–Papapetrou coordinate presentation of the positive- and negative-mass static black rings in
five dimensions: vacuum Einstein verification, vanishing logarithmic angle defects on both
semi-infinite axis rods ($b_1 = b_4 = 0$), and exact nonzero logarithmic angle defect $b_2 \neq 0$
along the finite axis rod separating the outer horizon/NMS poles from the inner ring axis.

## Main declarations

- **Positive-mass static black ring**: `posBlackRingU`, `posBlackRingV`, `posBlackRingAlpha`,
  `posBlackRingU_eq`, `posBlackRingV_eq`, `isWp5VacuumOn_posBlackRing`,
  `hasWp5LogAngleDefect10At_posBlackRing_north`, `hasWp5LogAngleDefect01At_posBlackRing_south`,
  `hasWp5LogAngleDefect01At_posBlackRing_middle`.
- **Negative-mass static ring NMS**: `negBlackRingU`, `negBlackRingV`, `negBlackRingAlpha`,
  `negBlackRingU_eq`, `negBlackRingV_eq`, `isWp5VacuumOn_negBlackRing`,
  `hasWp5LogAngleDefect10At_negBlackRing_north`, `hasWp5LogAngleDefect01At_negBlackRing_south`,
  `hasWp5LogAngleDefect01At_negBlackRing_middle`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 5.2 (``, lines 875–889): positive- and negative-mass static black rings and
  nonvanishing of the finite-rod conical singularity.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ContDiff Topology
open Filter Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. Signed-Mass Static Black Rings (Section 5.2) -/

section StaticBlackRings5D

private theorem tendsto_rayPairQuad_self_lt {a z : ℝ} (ha : z < a) :
    Tendsto (fun ρ ↦ rayPairQuad a a (ρ, z)) (𝓝[>] 0) (𝓝 (Real.log (a - z))) := by
  have hc : ContinuousAt (fun ρ ↦ Real.log (poleDist a (ρ, z))) 0 :=
    ((continuous_poleDist a).comp (continuous_id.prodMk continuous_const)).continuousAt.log
      (poleDist_pos (Or.inr ha.ne)).ne'
  have h0 : poleDist a (0, z) = a - z := by
    rw [poleDist_zero_fst, abs_of_neg (by linarith)]; ring
  rw [← h0]
  exact (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto).congr fun ρ ↦ (rayPairQuad_self a _).symm

private theorem tendsto_lowerRayGreen_sub_two_log_of_lt {a z : ℝ} (ha : z < a) :
    Tendsto (fun ρ ↦ lowerRayGreen a (ρ, z) - 2 * Real.log ρ) (𝓝[>] 0)
      (𝓝 (-Real.log (2 * (a - z)))) := by
  refine (tendsto_upperRayGreen_nhdsWithin_zero_of_lt ha).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  have hp := lowerRayGreen_add_upperRayGreen (a := a) (p := (ρ, z)) hρ
  rw [zAxisGreen_apply] at hp; linarith

private theorem blackRing_middle_log_eval {a₀ a₁ a₂ z m l : ℝ} (ha0 : a₀ < z) (ha1 : a₁ < z)
    (ha2 : z < a₂) (hl : 0 < l) (hm : 0 < m) (hd0 : a₂ - a₀ = 2 * m + l) (hd1 : a₂ - a₁ = l) :
    -(1 / 4 : ℝ) * Real.log (2 * (z - a₀)) + (1 / 4) * Real.log (2 * (z - a₁)) -
        (1 / 2) * (1 / 2 * Real.log ((z - a₀) * (z - a₀)) +
          1 / 2 * Real.log ((z - a₁) * (z - a₁)) + Real.log (a₂ - z) -
          2 * (1 / 2 * Real.log ((z - a₀) * (z - a₁))) +
          1 / 2 * Real.log ((a₂ - a₀) ^ 2 / (4 * (z - a₀) * (a₂ - z))) -
          1 / 2 * Real.log ((a₂ - a₁) ^ 2 / (4 * (z - a₁) * (a₂ - z)))) +
        (1 / 2) * Real.log (a₂ - z) =
      -(1 / 2) * Real.log ((2 * m + l) / l) := by
  have hz_a0 : 0 < z - a₀ := sub_pos.mpr ha0
  have hz_a1 : 0 < z - a₁ := sub_pos.mpr ha1
  have ha2_z : 0 < a₂ - z := sub_pos.mpr ha2
  have ha2_a0 : 0 < a₂ - a₀ := by linarith
  have ha2_a1 : 0 < a₂ - a₁ := by linarith
  rw [Real.log_mul two_ne_zero hz_a0.ne', Real.log_mul two_ne_zero hz_a1.ne',
    Real.log_mul hz_a0.ne' hz_a0.ne', Real.log_mul hz_a1.ne' hz_a1.ne',
    Real.log_mul hz_a0.ne' hz_a1.ne',
    Real.log_div (sq_pos_of_pos ha2_a0).ne' (by positivity),
    Real.log_div (sq_pos_of_pos ha2_a1).ne' (by positivity),
    Real.log_pow, Real.log_pow, Nat.cast_ofNat,
    Real.log_mul (by positivity : 4 * (z - a₀) ≠ 0) ha2_z.ne',
    Real.log_mul (by positivity : 4 * (z - a₁) ≠ 0) ha2_z.ne',
    Real.log_mul (by norm_num) hz_a0.ne', Real.log_mul (by norm_num) hz_a1.ne',
    Real.log_div (by positivity : (2 * m + l) ≠ 0) hl.ne', hd0, hd1]
  ring

private theorem sum_rayPairQuad_ring_middle (p₀ p₁ p₂ : ℝ) (a₀ a₁ a₂ : ℝ) (q : ℝ × ℝ) :
    let F : Fin 3 → ℝ := ![p₀, p₁, p₂]
    let A : Fin 3 → ℝ := ![a₀, a₁, a₂]
    ∑ i : Fin 3, ∑ j : Fin 3, F i * F j * rayPairQuad (A i) (A j) q =
      p₀ * p₀ * rayPairQuad a₀ a₀ q + p₁ * p₁ * rayPairQuad a₁ a₁ q +
        p₂ * p₂ * rayPairQuad a₂ a₂ q + 2 * p₀ * p₁ * rayPairQuad a₀ a₁ q +
        2 * p₀ * p₂ * rayPairQuad a₂ a₀ q + 2 * p₁ * p₂ * rayPairQuad a₂ a₁ q := by
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [rayPairQuad_comm a₀ a₁, rayPairQuad_comm a₀ a₂, rayPairQuad_comm a₁ a₂]; ring

/-- Potential $u(\rho, z) = G_{\{z > m + l\}}(\rho, z) = 2\log\rho - G_{\{z < m + l\}}$ of the
positive-mass static black ring ($m > 0$, $l > 0$). -/
noncomputable def posBlackRingU (m l : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboU (Finset.univ : Finset (Fin 1)) (fun _ ↦ -1) (fun _ ↦ m + l)

/-- Potential $v(\rho, z) = G_{\{z < -m\}} + G_{\{m < z < m + l\}} =
G_{\{z < -m\}} - G_{\{z < m\}} + G_{\{z < m + l\}}$ of the positive-mass static black ring. -/
noncomputable def posBlackRingV (m l : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboV (Finset.univ : Finset (Fin 3)) ![1, -1, 1] ![-m, m, m + l]

/-- Exact conformal factor $\alpha(\rho, z)$ of the positive-mass static black ring. -/
noncomputable def posBlackRingAlpha (m l : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboAlpha (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 3))
    (fun _ ↦ -1) (fun _ ↦ m + l) ![1, -1, 1] ![-m, m, m + l]

theorem posBlackRingU_eq {m l : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    posBlackRingU m l p = upperRayGreen (m + l) p := by
  have hpart := lowerRayGreen_add_upperRayGreen (a := m + l) hp
  rw [posBlackRingU, wp5RayComboU_def, lowerRayCombo_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, neg_one_mul]
  linarith

theorem posBlackRingV_eq (m l : ℝ) (p : ℝ × ℝ) :
    posBlackRingV m l p = lowerRayGreen (-m) p + intervalGreen m (m + l) p := by
  rw [posBlackRingV, wp5RayComboV_def, lowerRayCombo_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [intervalGreen_def]; ring

/-- Vacuum verification of the positive-mass static black ring triple
`(posBlackRingU m l, posBlackRingV m l, posBlackRingAlpha m l)` on `meridionalHalfPlane`. -/
theorem isWp5VacuumOn_posBlackRing (m l : ℝ) :
    IsWp5VacuumOn meridionalHalfPlane (posBlackRingU m l) (posBlackRingV m l)
      (posBlackRingAlpha m l) :=
  isWp5VacuumOn_wp5RayCombo Finset.univ Finset.univ (fun _ ↦ -1) (fun _ ↦ m + l)
    ![1, -1, 1] ![-m, m, m + l] (by simp) (by simp [Fin.sum_univ_three])

/-- Vanishing $(1, 0)$ logarithmic angle defect $b_1 = 0$ on $\Gamma_1 = (m + l, \infty)$ for the
positive-mass static black ring. -/
theorem hasWp5LogAngleDefect10At_posBlackRing_north {m l z : ℝ} (hm : 0 < m) (hl : 0 < l)
    (hz : m + l < z) :
    HasWp5LogAngleDefect10At (posBlackRingU m l) (posBlackRingAlpha m l) z 0 :=
  hasWp5LogAngleDefect10At_wp5RayCombo_north Finset.univ Finset.univ (fun _ ↦ -1) (fun _ ↦ m + l)
    ![1, -1, 1] ![-m, m, m + l] (by simp) (by simp [Fin.sum_univ_three])
    (fun _ _ ↦ hz) (fun j _ ↦ by fin_cases j <;> dsimp <;> linarith)

/-- Vanishing $(0, 1)$ logarithmic angle defect $b_4 = 0$ on $\Gamma_4 = (-\infty, -m)$ for the
positive-mass static black ring. -/
theorem hasWp5LogAngleDefect01At_posBlackRing_south {m l z : ℝ} (hm : 0 < m) (hl : 0 < l)
    (hz : z < -m) :
    HasWp5LogAngleDefect01At (posBlackRingV m l) (posBlackRingAlpha m l) z 0 :=
  hasWp5LogAngleDefect01At_wp5RayCombo_south Finset.univ Finset.univ (fun _ ↦ -1) (fun _ ↦ m + l)
    ![1, -1, 1] ![-m, m, m + l] (by simp) (by simp [Fin.sum_univ_three])
    (fun _ _ ↦ by linarith) (fun j _ ↦ by fin_cases j <;> dsimp <;> linarith)

/-- Exact $(0, 1)$ logarithmic angle defect $b_2 = -\frac{1}{2} \log\frac{2m + l}{l} \neq 0$ along
the finite axis rod $\Gamma_2 = (m, m + l)$ of the positive-mass static black ring for all
$m > 0$ and $l > 0$. -/
theorem hasWp5LogAngleDefect01At_posBlackRing_middle {m l z : ℝ} (hm : 0 < m) (hl : 0 < l)
    (hz₁ : m < z) (hz₂ : z < m + l) :
    ∃ b₂ : ℝ, HasWp5LogAngleDefect01At (posBlackRingV m l) (posBlackRingAlpha m l) z b₂ ∧
      b₂ = -(1 / 2) * Real.log ((2 * m + l) / l) ∧ b₂ ≠ 0 := by
  refine ⟨-(1 / 2) * Real.log ((2 * m + l) / l), ?_, rfl, ?_⟩
  · rw [hasWp5LogAngleDefect01At_iff]
    set a₀ := -m; set a₁ := m; set a₂ := m + l
    have ha0 : a₀ < z := by dsimp [a₀]; linarith
    have ha1 : a₁ < z := by dsimp [a₁]; linarith
    have ha2 : z < a₂ := by dsimp [a₂]; linarith
    have hL0 := tendsto_lowerRayGreen_nhdsWithin_zero_of_gt ha0
    have hL1 := tendsto_lowerRayGreen_nhdsWithin_zero_of_gt ha1
    have hL2_sub := tendsto_lowerRayGreen_sub_two_log_of_lt ha2
    have hq_00 := tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_gt ha0 ha0
    have hq_11 := tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_gt ha1 ha1
    have hq_01 := tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_gt ha0 ha1
    have hq_22 := tendsto_rayPairQuad_self_lt ha2
    have hq_20 := tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_lt ha0 ha2
    have hq_21 := tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_lt ha1 ha2
    have h_expr : ∀ ρ : ℝ,
        wp5AngleDefectExpr01 (posBlackRingV m l) (posBlackRingAlpha m l) (ρ, z) =
          -(1 / 2) * (lowerRayGreen a₂ (ρ, z) - 2 * Real.log ρ) -
            (1 / 4) * lowerRayGreen a₀ (ρ, z) + (1 / 4) * lowerRayGreen a₁ (ρ, z) -
            (1 / 2) * (rayPairQuad a₂ a₂ (ρ, z) + rayPairQuad a₀ a₀ (ρ, z) +
              rayPairQuad a₁ a₁ (ρ, z) - 2 * rayPairQuad a₀ a₁ (ρ, z) +
              (rayPairQuad a₂ a₀ (ρ, z) - Real.log ρ) -
              (rayPairQuad a₂ a₁ (ρ, z) - Real.log ρ)) -
            (1 / 2) * Real.log 2 := by
      intro ρ
      rw [wp5AngleDefectExpr01_def, posBlackRingV, wp5RayComboV_def, posBlackRingAlpha,
        wp5RayComboAlpha_def, lowerRayCombo_def, lowerRayCombo_def]
      have h_s1 : ∑ x ∈ (Finset.univ : Finset (Fin 1)),
          ∑ y ∈ (Finset.univ : Finset (Fin 1)),
            (fun _ : Fin 1 ↦ (-1 : ℝ)) x * (fun _ : Fin 1 ↦ (-1 : ℝ)) y *
              rayPairQuad a₂ a₂ (ρ, z) = rayPairQuad a₂ a₂ (ρ, z) := by simp
      have h_s2 := sum_rayPairQuad_ring_middle (1 : ℝ) (-1) 1 a₀ a₁ a₂ (ρ, z)
      have h_s3 : ∑ x ∈ (Finset.univ : Finset (Fin 1)),
          ∑ j : Fin 3, (fun _ : Fin 1 ↦ (-1 : ℝ)) x * (![1, -1, 1] : Fin 3 → ℝ) j *
            rayPairQuad a₂ ((![a₀, a₁, a₂] : Fin 3 → ℝ) j) (ρ, z) =
          -rayPairQuad a₂ a₀ (ρ, z) + rayPairQuad a₂ a₁ (ρ, z) - rayPairQuad a₂ a₂ (ρ, z) := by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      change Real.log ρ +
          ((1 / 4) *
              (∑ x ∈ Finset.univ, (-1 : ℝ) * lowerRayGreen a₂ (ρ, z) +
                ∑ x : Fin 3, (![1, -1, 1] : Fin 3 → ℝ) x *
                  lowerRayGreen ((![a₀, a₁, a₂] : Fin 3 → ℝ) x) (ρ, z)) -
            (1 / 2) *
              ((∑ x ∈ Finset.univ, ∑ y ∈ Finset.univ,
                  (fun _ : Fin 1 ↦ (-1 : ℝ)) x * (fun _ : Fin 1 ↦ (-1 : ℝ)) y *
                    rayPairQuad a₂ a₂ (ρ, z)) +
                (∑ i : Fin 3, ∑ j : Fin 3,
                  (![1, -1, 1] : Fin 3 → ℝ) i * (![1, -1, 1] : Fin 3 → ℝ) j *
                    rayPairQuad ((![a₀, a₁, a₂] : Fin 3 → ℝ) i)
                      ((![a₀, a₁, a₂] : Fin 3 → ℝ) j) (ρ, z)) +
                (∑ x ∈ Finset.univ, ∑ j : Fin 3,
                  (fun _ : Fin 1 ↦ (-1 : ℝ)) x * (![1, -1, 1] : Fin 3 → ℝ) j *
                    rayPairQuad a₂ ((![a₀, a₁, a₂] : Fin 3 → ℝ) j) (ρ, z))) -
            (1 / 2) * Real.log 2) -
          (1 / 2) * ∑ x : Fin 3, (![1, -1, 1] : Fin 3 → ℝ) x *
            lowerRayGreen ((![a₀, a₁, a₂] : Fin 3 → ℝ) x) (ρ, z) = _
      rw [h_s1, h_s2, h_s3]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, neg_one_mul,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have h_lim := ((((hL2_sub.const_mul (-(1 / 2 : ℝ))).sub (hL0.const_mul (1 / 4 : ℝ))).add
      (hL1.const_mul (1 / 4 : ℝ))).sub
      ((((((hq_22.add hq_00).add hq_11).sub (hq_01.const_mul 2)).add hq_20).sub hq_21).const_mul
        (1 / 2 : ℝ))).sub_const ((1 / 2 : ℝ) * Real.log 2)
    have h_tgt :
        -(1 / 2 : ℝ) * -Real.log (2 * (a₂ - z)) - (1 / 4) * Real.log (2 * (z - a₀)) +
            (1 / 4) * Real.log (2 * (z - a₁)) -
            (1 / 2) * (Real.log (a₂ - z) + 1 / 2 * Real.log ((z - a₀) * (z - a₀)) +
              1 / 2 * Real.log ((z - a₁) * (z - a₁)) -
              2 * (1 / 2 * Real.log ((z - a₀) * (z - a₁))) +
              1 / 2 * Real.log ((a₂ - a₀) ^ 2 / (4 * (z - a₀) * (a₂ - z))) -
              1 / 2 * Real.log ((a₂ - a₁) ^ 2 / (4 * (z - a₁) * (a₂ - z)))) -
            (1 / 2) * Real.log 2 =
          -(1 / 2) * Real.log ((2 * m + l) / l) := by
      have ha2_z : 0 < a₂ - z := sub_pos.mpr ha2
      have h_id := blackRing_middle_log_eval ha0 ha1 ha2 hl hm
        (by dsimp [a₂, a₀]; ring) (by dsimp [a₂, a₁]; ring)
      rw [Real.log_mul two_ne_zero ha2_z.ne']
      linarith
    rw [h_tgt] at h_lim
    exact h_lim.congr fun ρ ↦ (h_expr ρ).symm
  · have h_gt : 1 < (2 * m + l) / l := by rw [one_lt_div hl]; linarith
    have hlog : 0 < Real.log ((2 * m + l) / l) := Real.log_pos h_gt
    linarith

/-- Potential $u(\rho, z) = G_{\{z > r + l\}} + G_{\{-r < z < r\}} =
2\log\rho - G_{\{z < -r\}} + G_{\{z < r\}} - G_{\{z < r + l\}}$ of the negative-mass
static ring NMS solution for $m < 0$ and $l > 0$ (parameterized by $r = |m| > 0$). -/
noncomputable def negBlackRingU (r l : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboU (Finset.univ : Finset (Fin 3)) ![-1, 1, -1] ![-r, r, r + l]

/-- Potential $v(\rho, z) = G_{\{z < r + l\}}$ of the negative-mass static ring NMS solution. -/
noncomputable def negBlackRingV (r l : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboV (Finset.univ : Finset (Fin 1)) (fun _ ↦ 1) (fun _ ↦ r + l)

/-- Exact conformal factor $\alpha(\rho, z)$ of the negative-mass static ring NMS solution. -/
noncomputable def negBlackRingAlpha (r l : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboAlpha (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 1))
    ![-1, 1, -1] ![-r, r, r + l] (fun _ ↦ 1) (fun _ ↦ r + l)

theorem negBlackRingU_eq {r l : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    negBlackRingU r l p = upperRayGreen (r + l) p + intervalGreen (-r) r p := by
  have hpart := lowerRayGreen_add_upperRayGreen (a := r + l) hp
  rw [negBlackRingU, wp5RayComboU_def, lowerRayCombo_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [intervalGreen_def]; linarith

theorem negBlackRingV_eq (r l : ℝ) (p : ℝ × ℝ) :
    negBlackRingV r l p = lowerRayGreen (r + l) p := by
  rw [negBlackRingV, wp5RayComboV_def, lowerRayCombo_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]

/-- Vacuum verification of the negative-mass static ring NMS triple
`(negBlackRingU r l, negBlackRingV r l, negBlackRingAlpha r l)` on `meridionalHalfPlane`. -/
theorem isWp5VacuumOn_negBlackRing (r l : ℝ) :
    IsWp5VacuumOn meridionalHalfPlane (negBlackRingU r l) (negBlackRingV r l)
      (negBlackRingAlpha r l) :=
  isWp5VacuumOn_wp5RayCombo Finset.univ Finset.univ ![-1, 1, -1] ![-r, r, r + l]
    (fun _ ↦ 1) (fun _ ↦ r + l) (by simp [Fin.sum_univ_three]) (by simp)

/-- Vanishing $(1, 0)$ logarithmic angle defect $b_1 = 0$ on $\Gamma_1 = (r + l, \infty)$ for the
negative-mass static ring NMS solution ($r = |m| > 0, l > 0$). -/
theorem hasWp5LogAngleDefect10At_negBlackRing_north {r l z : ℝ} (hr : 0 < r) (hl : 0 < l)
    (hz : r + l < z) :
    HasWp5LogAngleDefect10At (negBlackRingU r l) (negBlackRingAlpha r l) z 0 :=
  hasWp5LogAngleDefect10At_wp5RayCombo_north Finset.univ Finset.univ ![-1, 1, -1] ![-r, r, r + l]
    (fun _ ↦ 1) (fun _ ↦ r + l) (by simp [Fin.sum_univ_three]) (by simp)
    (fun i _ ↦ by fin_cases i <;> dsimp <;> linarith) (fun _ _ ↦ hz)

/-- Vanishing $(0, 1)$ logarithmic angle defect $b_4 = 0$ on $\Gamma_4 = (-\infty, -r)$ for the
negative-mass static ring NMS solution ($r = |m| > 0, l > 0$). -/
theorem hasWp5LogAngleDefect01At_negBlackRing_south {r l z : ℝ} (hr : 0 < r) (hl : 0 < l)
    (hz : z < -r) :
    HasWp5LogAngleDefect01At (negBlackRingV r l) (negBlackRingAlpha r l) z 0 :=
  hasWp5LogAngleDefect01At_wp5RayCombo_south Finset.univ Finset.univ ![-1, 1, -1] ![-r, r, r + l]
    (fun _ ↦ 1) (fun _ ↦ r + l) (by simp [Fin.sum_univ_three]) (by simp)
    (fun i _ ↦ by fin_cases i <;> dsimp <;> linarith) (fun _ _ ↦ by linarith)

/-- Exact $(0, 1)$ logarithmic angle defect $b_2 = -\frac{1}{2} \log\frac{2r + l}{l} \neq 0$ along
the finite axis rod $\Gamma_2 = (r, r + l)$ of the negative-mass static ring NMS for all
$r = |m| > 0$ and $l > 0$. -/
theorem hasWp5LogAngleDefect01At_negBlackRing_middle {r l z : ℝ} (hr : 0 < r) (hl : 0 < l)
    (hz₁ : r < z) (hz₂ : z < r + l) :
    ∃ b₂ : ℝ, HasWp5LogAngleDefect01At (negBlackRingV r l) (negBlackRingAlpha r l) z b₂ ∧
      b₂ = -(1 / 2) * Real.log ((2 * r + l) / l) ∧ b₂ ≠ 0 := by
  refine ⟨-(1 / 2) * Real.log ((2 * r + l) / l), ?_, rfl, ?_⟩
  · rw [hasWp5LogAngleDefect01At_iff]
    set a₀ := -r; set a₁ := r; set a₂ := r + l
    have ha0 : a₀ < z := by dsimp [a₀]; linarith
    have ha1 : a₁ < z := by dsimp [a₁]; linarith
    have ha2 : z < a₂ := by dsimp [a₂]; linarith
    have hL0 := tendsto_lowerRayGreen_nhdsWithin_zero_of_gt ha0
    have hL1 := tendsto_lowerRayGreen_nhdsWithin_zero_of_gt ha1
    have hL2_sub := tendsto_lowerRayGreen_sub_two_log_of_lt ha2
    have hq_00 := tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_gt ha0 ha0
    have hq_11 := tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_gt ha1 ha1
    have hq_01 := tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_gt ha0 ha1
    have hq_22 := tendsto_rayPairQuad_self_lt ha2
    have hq_20 := tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_lt ha0 ha2
    have hq_21 := tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_lt ha1 ha2
    have h_expr : ∀ ρ : ℝ,
        wp5AngleDefectExpr01 (negBlackRingV r l) (negBlackRingAlpha r l) (ρ, z) =
          -(1 / 2) * (lowerRayGreen a₂ (ρ, z) - 2 * Real.log ρ) -
            (1 / 4) * lowerRayGreen a₀ (ρ, z) + (1 / 4) * lowerRayGreen a₁ (ρ, z) -
            (1 / 2) * (rayPairQuad a₀ a₀ (ρ, z) + rayPairQuad a₁ a₁ (ρ, z) +
              rayPairQuad a₂ a₂ (ρ, z) - 2 * rayPairQuad a₀ a₁ (ρ, z) +
              (rayPairQuad a₂ a₀ (ρ, z) - Real.log ρ) -
              (rayPairQuad a₂ a₁ (ρ, z) - Real.log ρ)) -
            (1 / 2) * Real.log 2 := by
      intro ρ
      rw [wp5AngleDefectExpr01_def, negBlackRingV, wp5RayComboV_def, negBlackRingAlpha,
        wp5RayComboAlpha_def, lowerRayCombo_def, lowerRayCombo_def]
      have h_s1 := sum_rayPairQuad_ring_middle (-1 : ℝ) 1 (-1) a₀ a₁ a₂ (ρ, z)
      have h_s2 : ∑ x ∈ (Finset.univ : Finset (Fin 1)),
          ∑ y ∈ (Finset.univ : Finset (Fin 1)),
            (fun _ : Fin 1 ↦ (1 : ℝ)) x * (fun _ : Fin 1 ↦ (1 : ℝ)) y *
              rayPairQuad a₂ a₂ (ρ, z) = rayPairQuad a₂ a₂ (ρ, z) := by simp
      have h_s3 : ∑ i : Fin 3, ∑ y ∈ (Finset.univ : Finset (Fin 1)),
          (![-1, 1, -1] : Fin 3 → ℝ) i * (fun _ : Fin 1 ↦ (1 : ℝ)) y *
            rayPairQuad ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) a₂ (ρ, z) =
          -rayPairQuad a₂ a₀ (ρ, z) + rayPairQuad a₂ a₁ (ρ, z) - rayPairQuad a₂ a₂ (ρ, z) := by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [rayPairQuad_comm a₀ a₂, rayPairQuad_comm a₁ a₂]; ring
      change Real.log ρ +
          ((1 / 4) *
              (∑ i : Fin 3, (![-1, 1, -1] : Fin 3 → ℝ) i *
                  lowerRayGreen ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) (ρ, z) +
                ∑ x ∈ Finset.univ, (1 : ℝ) * lowerRayGreen a₂ (ρ, z)) -
            (1 / 2) *
              ((∑ i : Fin 3, ∑ j : Fin 3,
                  (![-1, 1, -1] : Fin 3 → ℝ) i * (![-1, 1, -1] : Fin 3 → ℝ) j *
                    rayPairQuad ((![a₀, a₁, a₂] : Fin 3 → ℝ) i)
                      ((![a₀, a₁, a₂] : Fin 3 → ℝ) j) (ρ, z)) +
                (∑ x ∈ Finset.univ, ∑ y ∈ Finset.univ,
                  (fun _ : Fin 1 ↦ (1 : ℝ)) x * (fun _ : Fin 1 ↦ (1 : ℝ)) y *
                    rayPairQuad a₂ a₂ (ρ, z)) +
                (∑ i : Fin 3, ∑ y ∈ Finset.univ,
                  (![-1, 1, -1] : Fin 3 → ℝ) i * (fun _ : Fin 1 ↦ (1 : ℝ)) y *
                    rayPairQuad ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) a₂ (ρ, z))) -
            (1 / 2) * Real.log 2) -
          (1 / 2) * ∑ x ∈ Finset.univ, (1 : ℝ) * lowerRayGreen a₂ (ρ, z) = _
      rw [h_s1, h_s2, h_s3]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have h_lim := ((((hL2_sub.const_mul (-(1 / 2 : ℝ))).sub (hL0.const_mul (1 / 4 : ℝ))).add
      (hL1.const_mul (1 / 4 : ℝ))).sub
      ((((((hq_00.add hq_11).add hq_22).sub (hq_01.const_mul 2)).add hq_20).sub hq_21).const_mul
        (1 / 2 : ℝ))).sub_const ((1 / 2 : ℝ) * Real.log 2)
    have h_tgt :
        -(1 / 2 : ℝ) * -Real.log (2 * (a₂ - z)) - (1 / 4) * Real.log (2 * (z - a₀)) +
            (1 / 4) * Real.log (2 * (z - a₁)) -
            (1 / 2) * (1 / 2 * Real.log ((z - a₀) * (z - a₀)) +
              1 / 2 * Real.log ((z - a₁) * (z - a₁)) + Real.log (a₂ - z) -
              2 * (1 / 2 * Real.log ((z - a₀) * (z - a₁))) +
              1 / 2 * Real.log ((a₂ - a₀) ^ 2 / (4 * (z - a₀) * (a₂ - z))) -
              1 / 2 * Real.log ((a₂ - a₁) ^ 2 / (4 * (z - a₁) * (a₂ - z)))) -
            (1 / 2) * Real.log 2 =
          -(1 / 2) * Real.log ((2 * r + l) / l) := by
      have ha2_z : 0 < a₂ - z := sub_pos.mpr ha2
      have h_id := blackRing_middle_log_eval ha0 ha1 ha2 hl hr
        (by dsimp [a₂, a₀]; ring) (by dsimp [a₂, a₁]; ring)
      rw [Real.log_mul two_ne_zero ha2_z.ne']
      linarith
    rw [h_tgt] at h_lim
    exact h_lim.congr fun ρ ↦ (h_expr ρ).symm
  · have h_gt : 1 < (2 * r + l) / l := by rw [one_lt_div hl]; linarith
    have hlog : 0 < Real.log ((2 * r + l) / l) := Real.log_pos h_gt
    linarith

end StaticBlackRings5D

end Papers.arxiv_2105_13260
