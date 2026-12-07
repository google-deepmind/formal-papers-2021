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

public import Papers.arxiv_2105_13260.RodGreensFunctions

/-!
# Axis Blow-Up and Spatial Infinity Asymptotics of Rod Green's Functions

Axis approach limits ($\rho \to 0^+$) of ray and rod interval Green's functions on and off their
singular support intervals, together with quantitative monopole and Euler radial derivative bounds
at spatial infinity in 4D spherical and 5D Hopf polar coordinates.

## Main declarations

- **Axis limits**: `tendsto_lowerRayGreen_nhdsWithin_zero_of_gt`,
  `tendsto_upperRayGreen_nhdsWithin_zero_of_lt`,
  `tendsto_intervalGreen_nhdsWithin_zero_of_lt`,
  `tendsto_intervalGreen_nhdsWithin_zero_of_gt`,
  `tendsto_intervalGreen_sub_two_log_nhdsWithin_zero`.
- **Spatial infinity asymptotics**: `abs_intervalGreen_sub_div_poleDist_zero_le`,
  `abs_euler_intervalGreen_sub_le`, `poleDist_zero_polar4D`, `abs_intervalGreen_polar4D_sub_le`,
  `tendsto_mul_intervalGreen_polar4D_atTop`, `poleDist_zero_polar5D`,
  `abs_intervalGreen_polar5D_sub_le`, `tendsto_sq_mul_intervalGreen_polar5D_atTop`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 2.1, `` (axis blow-up and boundedness off singular support).
- Section 4.3 (``), `` and 4D expansion at infinity.
- Section 7.5 (``), `` and 5D Hopf expansion at infinity.

## Formalization Notes

None.
-/

public section

open scoped Topology
open Filter Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-- Axis limit of `lowerRayGreen a (ρ, z)` as $\rho \to 0^+$ when $a < z$. -/
theorem tendsto_lowerRayGreen_nhdsWithin_zero_of_gt {a z : ℝ} (h : a < z) :
    Tendsto (fun ρ ↦ lowerRayGreen a (ρ, z)) (𝓝[>] 0) (𝓝 (Real.log (2 * (z - a)))) := by
  have ha0 : lowerRayArg a (0, z) ≠ 0 := (lowerRayArg_pos_of_lt (p := (0, z)) h).ne'
  have hcont : ContinuousAt (fun ρ ↦ lowerRayGreen a (ρ, z)) 0 := by
    have hc : Continuous fun ρ ↦ lowerRayArg a (ρ, z) :=
      (continuous_lowerRayArg a).comp (continuous_id.prodMk continuous_const)
    simpa [lowerRayGreen_def] using hc.continuousAt.log ha0
  rw [← lowerRayGreen_zero_fst_of_lt h]
  exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto

/-- Axis limit of `upperRayGreen b (ρ, z)` as $\rho \to 0^+$ when $z < b$. -/
theorem tendsto_upperRayGreen_nhdsWithin_zero_of_lt {b z : ℝ} (h : z < b) :
    Tendsto (fun ρ ↦ upperRayGreen b (ρ, z)) (𝓝[>] 0) (𝓝 (Real.log (2 * (b - z)))) := by
  have hb0 : upperRayArg b (0, z) ≠ 0 := (upperRayArg_pos_of_lt (p := (0, z)) h).ne'
  have hcont : ContinuousAt (fun ρ ↦ upperRayGreen b (ρ, z)) 0 := by
    have hc : Continuous fun ρ ↦ upperRayArg b (ρ, z) :=
      (continuous_upperRayArg b).comp (continuous_id.prodMk continuous_const)
    simpa [upperRayGreen_def] using hc.continuousAt.log hb0
  rw [← upperRayGreen_zero_fst_of_lt h]
  exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto

/-- For $z < a < b$, `intervalGreen a b (ρ, z)` converges to $\log\frac{a - z}{b - z}$ as
$\rho \to 0^+$. -/
theorem tendsto_intervalGreen_nhdsWithin_zero_of_lt {a b z : ℝ} (hz : z < a) (hab : a < b) :
    Tendsto (fun ρ ↦ intervalGreen a b (ρ, z)) (𝓝[>] 0)
      (𝓝 (Real.log ((a - z) / (b - z)))) := by
  have hzb : z < b := hz.trans hab
  have h_sub := (tendsto_upperRayGreen_nhdsWithin_zero_of_lt hz).sub
    (tendsto_upperRayGreen_nhdsWithin_zero_of_lt hzb)
  have h_eq : Real.log (2 * (a - z)) - Real.log (2 * (b - z)) = Real.log ((a - z) / (b - z)) := by
    rw [← Real.log_div (by linarith) (by linarith), mul_div_mul_left _ _ two_ne_zero]
  rw [h_eq] at h_sub
  refine h_sub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  exact (intervalGreen_eq_upperRayGreen_sub (p := (ρ, z)) hρ).symm

/-- For $a < b < z$, `intervalGreen a b (ρ, z)` converges to $\log\frac{z - b}{z - a}$ as
$\rho \to 0^+$. -/
theorem tendsto_intervalGreen_nhdsWithin_zero_of_gt {a b z : ℝ} (hab : a < b) (hz : b < z) :
    Tendsto (fun ρ ↦ intervalGreen a b (ρ, z)) (𝓝[>] 0)
      (𝓝 (Real.log ((z - b) / (z - a)))) := by
  have haz : a < z := hab.trans hz
  have h_sub := (tendsto_lowerRayGreen_nhdsWithin_zero_of_gt hz).sub
    (tendsto_lowerRayGreen_nhdsWithin_zero_of_gt haz)
  have h_eq : Real.log (2 * (z - b)) - Real.log (2 * (z - a)) = Real.log ((z - b) / (z - a)) := by
    rw [← Real.log_div (by linarith) (by linarith), mul_div_mul_left _ _ two_ne_zero]
  rw [h_eq] at h_sub
  exact h_sub.congr' (Filter.Eventually.of_forall fun ρ ↦ (intervalGreen_def a b (ρ, z)).symm)

/-- Logarithmic axis blow-up on the interior of the rod ($a < z < b$):
$G_{\{a < z < b\}}(\rho, z) - 2 \log \rho \to -\log(4 (z - a)(b - z))$ as $\rho \to 0^+$. -/
theorem tendsto_intervalGreen_sub_two_log_nhdsWithin_zero {a b z : ℝ}
    (haz : a < z) (hzb : z < b) :
    Tendsto (fun ρ ↦ intervalGreen a b (ρ, z) - 2 * Real.log ρ) (𝓝[>] 0)
      (𝓝 (-Real.log (4 * (z - a) * (b - z)))) := by
  have h_sum := ((tendsto_lowerRayGreen_nhdsWithin_zero_of_gt haz).add
    (tendsto_upperRayGreen_nhdsWithin_zero_of_lt hzb)).neg
  have h_lim : -(Real.log (2 * (z - a)) + Real.log (2 * (b - z))) =
      -Real.log (4 * (z - a) * (b - z)) := by
    rw [← Real.log_mul (by linarith) (by linarith)]; ring_nf
  rw [h_lim] at h_sum
  refine h_sum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hpart := lowerRayGreen_add_upperRayGreen (a := b) (p := (ρ, z)) hρ
  rw [zAxisGreen_apply] at hpart; rw [intervalGreen_def]; linarith

/-- Quantitative monopole expansion bound at spatial infinity on `meridionalHalfPlane`: for
$|a| + |b| < r_0(p)$,
$|G_{\{a < z < b\}}(p) - \frac{a - b}{r_0(p)}| \le
\frac{|a - b| (|a| + |b|)}{r_0(p) (r_0(p) - (|a| + |b|))}$. -/
theorem abs_intervalGreen_sub_div_poleDist_zero_le {a b : ℝ} {p : ℝ × ℝ}
    (hp : 0 < p.1) (hr : |a| + |b| < poleDist 0 p) :
    |intervalGreen a b p - (a - b) / poleDist 0 p| ≤
      |a - b| * (|a| + |b|) / (poleDist 0 p * (poleDist 0 p - (|a| + |b|))) := by
  set r0 := poleDist 0 p
  set D := poleDist a p + poleDist b p
  set c := a - b
  set M := |a| + |b|
  have hM_nonneg : 0 ≤ M := add_nonneg (abs_nonneg a) (abs_nonneg b)
  have hr0_sub_pos : 0 < r0 - M := sub_pos.mpr hr
  have hr0_pos : 0 < r0 := lt_of_le_of_lt hM_nonneg hr
  have h_ra := abs_le.mp (abs_poleDist_sub_poleDist_zero_le a p)
  have h_rb := abs_le.mp (abs_poleDist_sub_poleDist_zero_le b p)
  have hc_abs : |c| ≤ M := (abs_sub a b).trans (by dsimp [M]; linarith)
  have hc_le := abs_le.mp hc_abs
  have hD_sub_ge : 2 * (r0 - M) ≤ D - c := by dsimp [D, M, r0] at *; linarith
  have hD_add_ge : 2 * (r0 - M) ≤ D + c := by dsimp [D, M, r0] at *; linarith
  have hD_sub_pos : 0 < D - c := by linarith
  have hD_add_pos : 0 < D + c := by linarith
  have h_log_upper : Real.log ((D + c) / (D - c)) ≤ 2 * c / (D - c) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hD_add_pos hD_sub_pos)
    have h2 : (D + c) / (D - c) - 1 = 2 * c / (D - c) := by field_simp [hD_sub_pos.ne']; ring
    linarith
  have h_log_lower : 2 * c / (D + c) ≤ Real.log ((D + c) / (D - c)) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hD_sub_pos hD_add_pos)
    have h_inv : Real.log ((D - c) / (D + c)) = -Real.log ((D + c) / (D - c)) := by
      rw [← Real.log_inv, inv_div]
    have h2 : (D - c) / (D + c) - 1 = -(2 * c / (D + c)) := by field_simp [hD_add_pos.ne']; ring
    linarith
  rw [intervalGreen_eq_log_poleDist_add hp]
  change |Real.log ((D + c) / (D - c)) - c / r0| ≤ |c| * M / (r0 * (r0 - M))
  rw [abs_sub_le_iff]
  have h_denom_pos : 0 < r0 * (r0 - M) := mul_pos hr0_pos hr0_sub_pos
  have h_cmr : 0 ≤ |c| * M * r0 := mul_nonneg (mul_nonneg (abs_nonneg c) hM_nonneg) hr0_pos.le
  constructor
  · have h_diff : 2 * c / (D - c) - c / r0 = c * (2 * r0 - (D - c)) / ((D - c) * r0) := by
      field_simp [hD_sub_pos.ne', hr0_pos.ne']
    have h_num_abs : |2 * r0 - (D - c)| ≤ 2 * M := by
      rw [abs_le]; dsimp [D, M, r0] at *; constructor <;> linarith
    have h_num_le : c * (2 * r0 - (D - c)) ≤ |c| * (2 * M) :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left h_num_abs (abs_nonneg c)))
    have h_frac : c * (2 * r0 - (D - c)) / ((D - c) * r0) ≤ |c| * M / (r0 * (r0 - M)) := by
      rw [div_le_div_iff₀ (mul_pos hD_sub_pos hr0_pos) h_denom_pos]
      have h1 := mul_le_mul_of_nonneg_right h_num_le h_denom_pos.le
      have h2 : (|c| * (2 * M)) * (r0 * (r0 - M)) ≤ |c| * M * ((D - c) * r0) := by
        have := mul_le_mul_of_nonneg_left hD_sub_ge h_cmr; linarith
      exact h1.trans h2
    linarith
  · have h_diff : c / r0 - 2 * c / (D + c) = c * (D + c - 2 * r0) / ((D + c) * r0) := by
      field_simp [hD_add_pos.ne', hr0_pos.ne']
    have h_num_abs : |D + c - 2 * r0| ≤ 2 * M := by
      rw [abs_le]; dsimp [D, M, r0] at *; constructor <;> linarith
    have h_num_le : c * (D + c - 2 * r0) ≤ |c| * (2 * M) :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left h_num_abs (abs_nonneg c)))
    have h_frac : c * (D + c - 2 * r0) / ((D + c) * r0) ≤ |c| * M / (r0 * (r0 - M)) := by
      rw [div_le_div_iff₀ (mul_pos hD_add_pos hr0_pos) h_denom_pos]
      have h1 := mul_le_mul_of_nonneg_right h_num_le h_denom_pos.le
      have h2 : (|c| * (2 * M)) * (r0 * (r0 - M)) ≤ |c| * M * ((D + c) * r0) := by
        have := mul_le_mul_of_nonneg_left hD_add_ge h_cmr; linarith
      exact h1.trans h2
    linarith

/-- Quantitative asymptotic bound on the Euler radial derivative of `intervalGreen a b` at spatial
infinity: for $|a| + |b| < r_0(p)$ and $\rho > 0$,
$|(\rho \partial_\rho + z \partial_z) G_{\{a < z < b\}}(p) - \frac{b - a}{r_0(p)}| \le
\frac{(|a| + |b|)^2}{r_0(p) (r_0(p) - (|a| + |b|))}$. -/
theorem abs_euler_intervalGreen_sub_le {a b : ℝ} {p : ℝ × ℝ}
    (hp : 0 < p.1) (hr : |a| + |b| < poleDist 0 p) :
    |p.1 * partialRho (intervalGreen a b) p + p.2 * partialZ (intervalGreen a b) p -
        (b - a) / poleDist 0 p| ≤
      (|a| + |b|) ^ 2 / (poleDist 0 p * (poleDist 0 p - (|a| + |b|))) := by
  set r0 := poleDist 0 p
  set M := |a| + |b|
  have hM_nonneg : 0 ≤ M := add_nonneg (abs_nonneg a) (abs_nonneg b)
  have hr0_sub : 0 < r0 - M := sub_pos.mpr hr
  have hr0_pos : 0 < r0 := lt_of_le_of_lt hM_nonneg hr
  have hra_ge : r0 - M ≤ poleDist a p := by
    have h := (abs_le.mp (abs_poleDist_sub_poleDist_zero_le a p)).1
    dsimp [M, r0] at *; linarith [abs_nonneg b]
  have hrb_ge : r0 - M ≤ poleDist b p := by
    have h := (abs_le.mp (abs_poleDist_sub_poleDist_zero_le b p)).1
    dsimp [M, r0] at *; linarith [abs_nonneg a]
  have hra_pos : 0 < poleDist a p := lt_of_lt_of_le hr0_sub hra_ge
  have hrb_pos : 0 < poleDist b p := lt_of_lt_of_le hr0_sub hrb_ge
  have h_term : ∀ c : ℝ, r0 - M ≤ poleDist c p → 0 < poleDist c p →
      |c / poleDist c p - c / r0| ≤ |c| * |c| / (r0 * (r0 - M)) := by
    intro c hrc_ge hrc_pos
    have h_eq : c / poleDist c p - c / r0 =
        c * (r0 - poleDist c p) / (poleDist c p * r0) := by
      field_simp [hrc_pos.ne', hr0_pos.ne']
    rw [h_eq, abs_div, abs_mul, abs_of_pos (mul_pos hrc_pos hr0_pos),
      abs_sub_comm r0 (poleDist c p)]
    have h_num : |c| * |poleDist c p - r0| ≤ |c| * |c| :=
      mul_le_mul_of_nonneg_left (abs_poleDist_sub_poleDist_zero_le c p) (abs_nonneg c)
    rw [div_le_div_iff₀ (mul_pos hrc_pos hr0_pos) (mul_pos hr0_pos hr0_sub)]
    have h1 := mul_le_mul_of_nonneg_right h_num (mul_pos hr0_pos hr0_sub).le
    have h2 : |c| * |c| * (r0 * (r0 - M)) ≤ |c| * |c| * (poleDist c p * r0) := by
      have h_nonneg : 0 ≤ |c| * |c| * r0 :=
        mul_nonneg (mul_nonneg (abs_nonneg c) (abs_nonneg c)) hr0_pos.le
      nlinarith [mul_le_mul_of_nonneg_left hrc_ge h_nonneg]
    exact h1.trans h2
  rw [euler_intervalGreen hp,
    show b / poleDist b p - a / poleDist a p - (b - a) / r0 =
      (b / poleDist b p - b / r0) - (a / poleDist a p - a / r0) by ring]
  calc |(b / poleDist b p - b / r0) - (a / poleDist a p - a / r0)|
      ≤ |b / poleDist b p - b / r0| + |a / poleDist a p - a / r0| := abs_sub _ _
    _ ≤ |b| * |b| / (r0 * (r0 - M)) + |a| * |a| / (r0 * (r0 - M)) :=
        add_le_add (h_term b hrb_ge hrb_pos) (h_term a hra_ge hra_pos)
    _ ≤ M ^ 2 / (r0 * (r0 - M)) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right
          (by dsimp [M]; nlinarith [abs_nonneg a, abs_nonneg b])
          (mul_pos hr0_pos hr0_sub).le

@[simp, grind =]
theorem poleDist_zero_polar4D {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    poleDist 0 (r * Real.sin θ, r * Real.cos θ) = r := by
  have htrig : (r * Real.sin θ) ^ 2 + (r * Real.cos θ - 0) ^ 2 = r ^ 2 := by
    calc (r * Real.sin θ) ^ 2 + (r * Real.cos θ - 0) ^ 2
      _ = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [poleDist_def, htrig, Real.sqrt_sq hr]

/-- Quantitative 4D polar expansion bound for `intervalGreen a b` at spatial infinity. -/
theorem abs_intervalGreen_polar4D_sub_le {a b r θ : ℝ}
    (hθ : 0 < Real.sin θ) (hr : |a| + |b| < r) :
    |intervalGreen a b (r * Real.sin θ, r * Real.cos θ) - (a - b) / r| ≤
      |a - b| * (|a| + |b|) / (r * (r - (|a| + |b|))) := by
  have hr_pos : 0 < r := lt_of_le_of_lt (add_nonneg (abs_nonneg a) (abs_nonneg b)) hr
  have hp : 0 < (r * Real.sin θ, r * Real.cos θ).1 := mul_pos hr_pos hθ
  have h_r0 : poleDist 0 (r * Real.sin θ, r * Real.cos θ) = r :=
    poleDist_zero_polar4D hr_pos.le θ
  have h := abs_intervalGreen_sub_div_poleDist_zero_le (a := a) (b := b) hp (by rwa [h_r0])
  rwa [h_r0] at h

/-- 4D spatial infinity monopole limit $\lim_{r \to \infty} r \, G_{\{a < z < b\}}(r \sin\theta,
r \cos\theta) = a - b$ for $\sin\theta > 0$. -/
theorem tendsto_mul_intervalGreen_polar4D_atTop (a b : ℝ) {θ : ℝ} (hθ : 0 < Real.sin θ) :
    Tendsto (fun r ↦ r * intervalGreen a b (r * Real.sin θ, r * Real.cos θ))
      atTop (𝓝 (a - b)) := by
  set C := 2 * |a - b| * (|a| + |b|)
  have h_zero : Tendsto (fun r : ℝ ↦ C * r⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul tendsto_inv_atTop_zero
  have h_lower : Tendsto (fun r : ℝ ↦ (a - b) - C * r⁻¹) atTop (𝓝 (a - b)) := by
    simpa using (tendsto_const_nhds (x := a - b)).sub h_zero
  have h_upper : Tendsto (fun r : ℝ ↦ (a - b) + C * r⁻¹) atTop (𝓝 (a - b)) := by
    simpa using (tendsto_const_nhds (x := a - b)).add h_zero
  have h_ev : ∀ᶠ r in atTop,
      |r * intervalGreen a b (r * Real.sin θ, r * Real.cos θ) - (a - b)| ≤ C * r⁻¹ := by
    filter_upwards [eventually_gt_atTop (2 * (|a| + |b|) + 1)] with r hr
    have hM_nonneg : 0 ≤ |a| + |b| := add_nonneg (abs_nonneg a) (abs_nonneg b)
    have hr_gt : |a| + |b| < r := by linarith
    have hr_pos : 0 < r := by linarith
    have h_sub_pos : 0 < r - (|a| + |b|) := by linarith
    have h_bound := abs_intervalGreen_polar4D_sub_le (a := a) (b := b) hθ hr_gt
    have h_mul := mul_le_mul_of_nonneg_left h_bound hr_pos.le
    have h_lhs : |r * intervalGreen a b (r * Real.sin θ, r * Real.cos θ) - (a - b)| =
        r * |intervalGreen a b (r * Real.sin θ, r * Real.cos θ) - (a - b) / r| := by
      have h_alg : r * intervalGreen a b (r * Real.sin θ, r * Real.cos θ) - (a - b) =
          r * (intervalGreen a b (r * Real.sin θ, r * Real.cos θ) - (a - b) / r) := by
        field_simp [hr_pos.ne']
      rw [h_alg, abs_mul, abs_of_pos hr_pos]
    have h_rhs : r * (|a - b| * (|a| + |b|) / (r * (r - (|a| + |b|)))) ≤ C * r⁻¹ := by
      have h_eq : r * (|a - b| * (|a| + |b|) / (r * (r - (|a| + |b|)))) =
          |a - b| * (|a| + |b|) / (r - (|a| + |b|)) := by
        field_simp [hr_pos.ne', h_sub_pos.ne']
      rw [h_eq, ← div_eq_mul_inv, div_le_div_iff₀ h_sub_pos hr_pos]
      have : 0 ≤ |a - b| * (|a| + |b|) := mul_nonneg (abs_nonneg _) hM_nonneg
      dsimp [C]; nlinarith
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower h_upper
    (h_ev.mono fun r hr ↦ by linarith [(abs_sub_le_iff.mp hr).2])
    (h_ev.mono fun r hr ↦ by linarith [(abs_sub_le_iff.mp hr).1])

@[simp, grind =]
theorem poleDist_zero_polar5D (r θ : ℝ) :
    poleDist 0 (r ^ 2 * Real.sin (2 * θ), r ^ 2 * Real.cos (2 * θ)) = r ^ 2 :=
  poleDist_zero_polar4D (sq_nonneg r) (2 * θ)

/-- Quantitative 5D Hopf polar expansion bound for `intervalGreen a b` at spatial infinity. -/
theorem abs_intervalGreen_polar5D_sub_le {a b r θ : ℝ}
    (hθ : 0 < Real.sin (2 * θ)) (hr : |a| + |b| < r ^ 2) :
    |intervalGreen a b (r ^ 2 * Real.sin (2 * θ), r ^ 2 * Real.cos (2 * θ)) -
        (a - b) / r ^ 2| ≤
      |a - b| * (|a| + |b|) / (r ^ 2 * (r ^ 2 - (|a| + |b|))) :=
  abs_intervalGreen_polar4D_sub_le hθ hr

/-- 5D Hopf spatial infinity monopole limit
$\lim_{r \to \infty} r^2 \, G_{\{a < z < b\}}(r^2 \sin(2\theta), r^2 \cos(2\theta)) = a - b$ for
$\sin(2\theta) > 0$. -/
theorem tendsto_sq_mul_intervalGreen_polar5D_atTop (a b : ℝ) {θ : ℝ}
    (hθ : 0 < Real.sin (2 * θ)) :
    Tendsto (fun r ↦
      r ^ 2 * intervalGreen a b (r ^ 2 * Real.sin (2 * θ), r ^ 2 * Real.cos (2 * θ)))
      atTop (𝓝 (a - b)) :=
  (tendsto_mul_intervalGreen_polar4D_atTop a b hθ).comp (tendsto_pow_atTop (by decide))

end Papers.arxiv_2105_13260
