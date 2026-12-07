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

public import Papers.arxiv_2105_13260.KomarMass5D

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Signed-Mass Schwarzschild–Tangherlini and Kaluza–Klein Circle-Product Solutions in 5D

Weyl–Papapetrou coordinate presentation of the positive- and negative-mass 5D
Schwarzschild–Tangherlini spacetimes (including the $\mu/4$ vs $\mu/2$ formula erratum and
spherical negative-mass singularity logarithmic blow-up), together with the Kaluza–Klein
circle-product correspondence with 4D static axisymmetric vacuum solutions.

## Main declarations

- **Sec 5.1 Signed-mass Schwarzschild–Tangherlini**: `st5HopfWeylRho`, `st5HopfWeylZ`,
  `st5Hopf_u_eq`, `st5Hopf_v_repaired_middle_eq`, `st5Hopf_v_eq`,
  `st5Hopf_v_printed_quarter_counterexample`, `negST5U`, `negST5V`, `negST5Alpha`,
  `negST5U_eq`, `negST5V_eq`, `isWp5VacuumOn_negST5`, `hasWp5LogAngleDefect10At_negST5_north`,
  `hasWp5LogAngleDefect01At_negST5_south`, `tendsto_negST5U_sub_two_log_nms`,
  `tendsto_negST5V_sub_two_log_nms`, `tendsto_negST5Alpha_sub_log_nms`.
- **Sec 5.2 Kaluza–Klein circle product**: `isWp5VacuumOn_const_v_iff`,
  `isWp5VacuumOn_negSchwarzschild4D_kk`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 5.1 (``, ``, lines 806–873): positive/negative mass
  Schwarzschild–Tangherlini in Weyl–Papapetrou coordinates and spherical NMS blow-up.
- Section 5.2 (``, lines 890–891): Kaluza–Klein circle-product solutions.

## Formalization Notes

- In Section 5.1 (line 827), the middle equality for $v$ of the positive-mass
  Schwarzschild–Tangherlini solution prints $\sqrt{\rho^2 + (z + \mu / 4)^2} - (z + \mu / 4)$
  in the denominator instead of $\sqrt{\rho^2 + (z + \mu / 2)^2} - (z + \mu / 2)$;
  `st5Hopf_v_repaired_middle_eq` proves the repaired identity with $\mu / 2$, and
  `st5Hopf_v_printed_quarter_counterexample` proves that the printed $\mu / 4$ formula disagrees
  with $G_{\{z < -\mu / 2\}} - \log 2$ at $\mu = 1$ ($m = 3\pi/4$), $\bar{r} = 2$, $\theta = \pi/4$.
-/

public section

open scoped BigOperators ContDiff Topology
open Filter Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. Signed-Mass Schwarzschild–Tangherlini Solution (Section 5.1) -/

section SignedMassST5D

/-- Weyl cylindrical radius coordinate $\rho(\bar{r}, \bar{\theta}) = \bar{r}^2 \sin(2\bar{\theta})
\sqrt{1 - \mu / \bar{r}^2}$ of the positive-mass Schwarzschild–Tangherlini metric. -/
noncomputable def st5HopfWeylRho (μ rBar θ : ℝ) : ℝ :=
  rBar ^ 2 * Real.sin (2 * θ) * Real.sqrt (1 - μ / rBar ^ 2)

/-- Weyl axial coordinate $z(\bar{r}, \bar{\theta}) = (\bar{r}^2 - \frac{\mu}{2})
\cos(2\bar{\theta})$ of the positive-mass Schwarzschild–Tangherlini metric. -/
noncomputable def st5HopfWeylZ (μ rBar θ : ℝ) : ℝ :=
  (rBar ^ 2 - μ / 2) * Real.cos (2 * θ)

theorem st5HopfWeylRho_def (μ rBar θ : ℝ) :
    st5HopfWeylRho μ rBar θ = rBar ^ 2 * Real.sin (2 * θ) * Real.sqrt (1 - μ / rBar ^ 2) := by
  rfl

theorem st5HopfWeylZ_def (μ rBar θ : ℝ) :
    st5HopfWeylZ μ rBar θ = (rBar ^ 2 - μ / 2) * Real.cos (2 * θ) := by rfl

private theorem st5_poleDist_pos {μ rBar θ : ℝ} (hμ : 0 < μ) (hr : μ < rBar ^ 2) :
    poleDist (μ / 2) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) =
      rBar ^ 2 - μ / 2 - (μ / 2) * Real.cos (2 * θ) := by
  have hr2 : 0 < rBar ^ 2 := lt_trans hμ hr
  have h1 : 0 ≤ 1 - μ / rBar ^ 2 := by rw [sub_nonneg, div_le_one hr2]; exact hr.le
  have hsub_div : 1 - μ / rBar ^ 2 = (rBar ^ 2 - μ) / rBar ^ 2 := by
    rw [sub_div, div_self hr2.ne']
  have hsq : st5HopfWeylRho μ rBar θ ^ 2 + (st5HopfWeylZ μ rBar θ - μ / 2) ^ 2 =
      (rBar ^ 2 - μ / 2 - (μ / 2) * Real.cos (2 * θ)) ^ 2 := by
    rw [st5HopfWeylRho_def, st5HopfWeylZ_def, mul_pow, mul_pow, Real.sq_sqrt h1, Real.sin_sq,
      hsub_div]
    have : rBar ^ 2 ≠ 0 := hr2.ne'
    field_simp; ring
  have hnonneg : 0 ≤ rBar ^ 2 - μ / 2 - (μ / 2) * Real.cos (2 * θ) := by
    have hc := Real.cos_le_one (2 * θ); nlinarith
  rw [poleDist_def, hsq, Real.sqrt_sq hnonneg]

private theorem st5_poleDist_neg {μ rBar θ : ℝ} (hμ : 0 < μ) (hr : μ < rBar ^ 2) :
    poleDist (-(μ / 2)) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) =
      rBar ^ 2 - μ / 2 + (μ / 2) * Real.cos (2 * θ) := by
  have hr2 : 0 < rBar ^ 2 := lt_trans hμ hr
  have h1 : 0 ≤ 1 - μ / rBar ^ 2 := by rw [sub_nonneg, div_le_one hr2]; exact hr.le
  have hsub_div : 1 - μ / rBar ^ 2 = (rBar ^ 2 - μ) / rBar ^ 2 := by
    rw [sub_div, div_self hr2.ne']
  have hsq : st5HopfWeylRho μ rBar θ ^ 2 + (st5HopfWeylZ μ rBar θ - -(μ / 2)) ^ 2 =
      (rBar ^ 2 - μ / 2 + (μ / 2) * Real.cos (2 * θ)) ^ 2 := by
    rw [st5HopfWeylRho_def, st5HopfWeylZ_def, mul_pow, mul_pow, Real.sq_sqrt h1, Real.sin_sq,
      hsub_div]
    have : rBar ^ 2 ≠ 0 := hr2.ne'
    field_simp; ring
  have hnonneg : 0 ≤ rBar ^ 2 - μ / 2 + (μ / 2) * Real.cos (2 * θ) := by
    have hc := Real.neg_one_le_cos (2 * θ); nlinarith
  rw [poleDist_def, hsq, Real.sqrt_sq hnonneg]

/-- Positive-mass Schwarzschild–Tangherlini potential $u$: for $\mu > 0$, $\bar{r}^2 > \mu$, and
$\theta \in (0, \pi / 2)$,
$\log\frac{\rho^2}{4(\bar{r}^2 - \mu)\cos^2\theta} =
\log\frac{\frac{1}{2}\rho^2}{r_{\mu/2} + (z - \mu/2)} = G_{\{z > \mu/2\}} - \log 2$. -/
theorem st5Hopf_u_eq {μ rBar θ : ℝ} (hμ : 0 < μ) (hr : μ < rBar ^ 2) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    Real.log (st5HopfWeylRho μ rBar θ ^ 2 / (4 * (rBar ^ 2 - μ) * Real.cos θ ^ 2)) =
        Real.log ((1 / 2) * st5HopfWeylRho μ rBar θ ^ 2 /
          (poleDist (μ / 2) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) +
            (st5HopfWeylZ μ rBar θ - μ / 2))) ∧
      Real.log ((1 / 2) * st5HopfWeylRho μ rBar θ ^ 2 /
          (poleDist (μ / 2) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) +
            (st5HopfWeylZ μ rBar θ - μ / 2))) =
        upperRayGreen (μ / 2) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) - Real.log 2 := by
  have hr2 : 0 < rBar ^ 2 := lt_trans hμ hr
  have hsin_pos : 0 < Real.sin (2 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₁⟩
  have hsqrt_pos : 0 < Real.sqrt (1 - μ / rBar ^ 2) :=
    Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one hr2]; exact hr)
  have hρ_pos : 0 < st5HopfWeylRho μ rBar θ := by
    rw [st5HopfWeylRho_def]; exact mul_pos (mul_pos hr2 hsin_pos) hsqrt_pos
  have hden1 : poleDist (μ / 2) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) +
      (st5HopfWeylZ μ rBar θ - μ / 2) = 2 * (rBar ^ 2 - μ) * Real.cos θ ^ 2 := by
    rw [st5_poleDist_pos hμ hr, st5HopfWeylZ_def, Real.cos_two_mul]; ring
  have h1 : Real.log (st5HopfWeylRho μ rBar θ ^ 2 / (4 * (rBar ^ 2 - μ) * Real.cos θ ^ 2)) =
      Real.log ((1 / 2) * st5HopfWeylRho μ rBar θ ^ 2 /
        (poleDist (μ / 2) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) +
          (st5HopfWeylZ μ rBar θ - μ / 2))) := by
    rw [hden1]; congr 1
    have hrmu : rBar ^ 2 - μ ≠ 0 := (sub_pos.mpr hr).ne'
    have hc : Real.cos θ ^ 2 ≠ 0 := (sq_pos_of_pos hcos_pos).ne'
    field_simp [hrmu, hc]; ring
  have h_conj : (poleDist (μ / 2) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) +
        (st5HopfWeylZ μ rBar θ - μ / 2)) *
      upperRayArg (μ / 2) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) =
      st5HopfWeylRho μ rBar θ ^ 2 := by
    simpa [lowerRayArg_apply] using
      lowerRayArg_mul_upperRayArg (μ / 2) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ)
  have hL_ne : poleDist (μ / 2) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) +
      (st5HopfWeylZ μ rBar θ - μ / 2) ≠ 0 := by
    rw [hden1]; exact (mul_pos (mul_pos two_pos (sub_pos.mpr hr)) (sq_pos_of_pos hcos_pos)).ne'
  have hU_pos : 0 < upperRayArg (μ / 2) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) :=
    upperRayArg_pos_of_fst_pos hρ_pos
  have h_quot : (1 / 2) * st5HopfWeylRho μ rBar θ ^ 2 /
      (poleDist (μ / 2) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) +
        (st5HopfWeylZ μ rBar θ - μ / 2)) =
      upperRayArg (μ / 2) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) / 2 := by
    rw [div_eq_div_iff hL_ne two_ne_zero]; linarith [h_conj]
  refine ⟨h1, ?_⟩
  rw [h_quot, Real.log_div hU_pos.ne' two_ne_zero, upperRayGreen_def]

/-- Repaired middle identity for $v$ of the positive-mass Schwarzschild–Tangherlini solution:
using $z + \mu / 2$ (rather than the printed $z + \mu / 4$),
$\log\frac{\rho^2}{4(\bar{r}^2 - \mu)\sin^2\theta} =
\log\frac{\frac{1}{2}\rho^2}{r_{-\mu/2} - (z + \mu/2)} = G_{\{z < -\mu/2\}} - \log 2$. -/
theorem st5Hopf_v_repaired_middle_eq {μ rBar θ : ℝ} (hμ : 0 < μ) (hr : μ < rBar ^ 2)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) :
    Real.log (st5HopfWeylRho μ rBar θ ^ 2 / (4 * (rBar ^ 2 - μ) * Real.sin θ ^ 2)) =
        Real.log ((1 / 2) * st5HopfWeylRho μ rBar θ ^ 2 /
          (poleDist (-(μ / 2)) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) -
            (st5HopfWeylZ μ rBar θ + μ / 2))) ∧
      Real.log ((1 / 2) * st5HopfWeylRho μ rBar θ ^ 2 /
          (poleDist (-(μ / 2)) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) -
            (st5HopfWeylZ μ rBar θ + μ / 2))) =
        lowerRayGreen (-(μ / 2)) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) - Real.log 2 := by
  have hr2 : 0 < rBar ^ 2 := lt_trans hμ hr
  have hsin_pos : 0 < Real.sin (2 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin1_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (1 - μ / rBar ^ 2) :=
    Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one hr2]; exact hr)
  have hρ_pos : 0 < st5HopfWeylRho μ rBar θ := by
    rw [st5HopfWeylRho_def]; exact mul_pos (mul_pos hr2 hsin_pos) hsqrt_pos
  have hden1 : poleDist (-(μ / 2)) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) -
      (st5HopfWeylZ μ rBar θ + μ / 2) = 2 * (rBar ^ 2 - μ) * Real.sin θ ^ 2 := by
    rw [st5_poleDist_neg hμ hr, st5HopfWeylZ_def, Real.cos_two_mul]
    have hsc : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    calc rBar ^ 2 - μ / 2 + μ / 2 * (2 * Real.cos θ ^ 2 - 1) -
          ((rBar ^ 2 - μ / 2) * (2 * Real.cos θ ^ 2 - 1) + μ / 2)
        = (rBar ^ 2 - μ) * (2 * (1 - Real.cos θ ^ 2)) := by ring
      _ = 2 * (rBar ^ 2 - μ) * Real.sin θ ^ 2 := by rw [hsc]; ring
  have h1 : Real.log (st5HopfWeylRho μ rBar θ ^ 2 / (4 * (rBar ^ 2 - μ) * Real.sin θ ^ 2)) =
      Real.log ((1 / 2) * st5HopfWeylRho μ rBar θ ^ 2 /
        (poleDist (-(μ / 2)) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) -
          (st5HopfWeylZ μ rBar θ + μ / 2))) := by
    rw [hden1]; congr 1
    have hrmu : rBar ^ 2 - μ ≠ 0 := (sub_pos.mpr hr).ne'
    have hs : Real.sin θ ^ 2 ≠ 0 := (sq_pos_of_pos hsin1_pos).ne'
    field_simp [hrmu, hs]; ring
  have h_conj : lowerRayArg (-(μ / 2)) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) *
      (poleDist (-(μ / 2)) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) -
        (st5HopfWeylZ μ rBar θ + μ / 2)) =
      st5HopfWeylRho μ rBar θ ^ 2 := by
    have := lowerRayArg_mul_upperRayArg (-(μ / 2))
      (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ)
    rw [upperRayArg_apply] at this
    simpa [sub_neg_eq_add] using this
  have hL_pos : 0 < lowerRayArg (-(μ / 2)) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) :=
    lowerRayArg_pos_of_fst_pos hρ_pos
  have hU_ne : poleDist (-(μ / 2)) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) -
      (st5HopfWeylZ μ rBar θ + μ / 2) ≠ 0 := by
    rw [hden1]; exact (mul_pos (mul_pos two_pos (sub_pos.mpr hr)) (sq_pos_of_pos hsin1_pos)).ne'
  have h_quot : (1 / 2) * st5HopfWeylRho μ rBar θ ^ 2 /
      (poleDist (-(μ / 2)) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) -
        (st5HopfWeylZ μ rBar θ + μ / 2)) =
      lowerRayArg (-(μ / 2)) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) / 2 := by
    rw [div_eq_div_iff hU_ne two_ne_zero]; linarith [h_conj]
  refine ⟨h1, ?_⟩
  rw [h_quot, Real.log_div hL_pos.ne' two_ne_zero, lowerRayGreen_def]

/-- Positive-mass Schwarzschild–Tangherlini outer equality $v = G_{\{z < -\mu/2\}} - \log 2$
linking the Schwarzschild ratio $\frac{\rho^2}{4(\bar{r}^2 - \mu)\sin^2\theta}$ directly to the
lower ray Green's function. -/
theorem st5Hopf_v_eq {μ rBar θ : ℝ} (hμ : 0 < μ) (hr : μ < rBar ^ 2) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    Real.log (st5HopfWeylRho μ rBar θ ^ 2 / (4 * (rBar ^ 2 - μ) * Real.sin θ ^ 2)) =
      lowerRayGreen (-(μ / 2)) (st5HopfWeylRho μ rBar θ, st5HopfWeylZ μ rBar θ) - Real.log 2 :=
  (st5Hopf_v_repaired_middle_eq hμ hr hθ₀ hθ₁).1.trans
    (st5Hopf_v_repaired_middle_eq hμ hr hθ₀ hθ₁).2

/-- Counterexample to the printed $\mu / 4$ denominator in Section 5.1 for $v$: at $\mu = 1$
($m = 3\pi / 4$), $\bar{r} = 2$ ($\bar{r}^2 = 4 > 1$), $\theta = \pi / 4$ ($\rho = 2\sqrt{3}$,
$z = 0$), $\log\frac{\frac{1}{2}\rho^2}{\sqrt{\rho^2 + (z + \mu/4)^2} - (z + \mu/4)}$ strictly
differs from $G_{\{z < -\mu/2\}}(\rho, z) - \log 2$. -/
theorem st5Hopf_v_printed_quarter_counterexample :
    let μ : ℝ := 1
    let rBar : ℝ := 2
    let θ : ℝ := Real.pi / 4
    let ρ := st5HopfWeylRho μ rBar θ
    let z := st5HopfWeylZ μ rBar θ
    Real.log ((1 / 2) * ρ ^ 2 / (Real.sqrt (ρ ^ 2 + (z + μ / 4) ^ 2) - (z + μ / 4))) ≠
      lowerRayGreen (-(μ / 2)) (ρ, z) - Real.log 2 := by
  intro μ rBar θ ρ z
  have hθ₀ : (0 : ℝ) < θ := by positivity
  have hθ₁ : θ < Real.pi / 2 := by dsimp [θ]; linarith [Real.pi_pos]
  have hr : μ < rBar ^ 2 := by norm_num [μ, rBar]
  have hz0 : z = 0 := by
    change st5HopfWeylZ 1 2 (Real.pi / 4) = 0
    rw [st5HopfWeylZ_def, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two,
      mul_zero]
  have hρ_sq : ρ ^ 2 = 12 := by
    change st5HopfWeylRho 1 2 (Real.pi / 4) ^ 2 = 12
    rw [st5HopfWeylRho_def, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have h34 : (1 : ℝ) - 1 / 2 ^ 2 = 3 / 4 := by norm_num
    rw [h34, mul_one, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hrep := (st5Hopf_v_repaired_middle_eq (by norm_num : (0 : ℝ) < 1) hr hθ₀ hθ₁).2
  change Real.log ((1 / 2) * ρ ^ 2 / (Real.sqrt (ρ ^ 2 + (z + μ / 4) ^ 2) - (z + μ / 4))) ≠
    lowerRayGreen (-(μ / 2)) (ρ, z) - Real.log 2
  rw [← hrep]
  have hden2 : poleDist (-(μ / 2)) (ρ, z) - (z + μ / 2) = Real.sqrt (12 + (1 / 2) ^ 2) - 1 / 2 := by
    rw [poleDist_def, hρ_sq, hz0]; norm_num [μ]
  have hden1 : Real.sqrt (ρ ^ 2 + (z + μ / 4) ^ 2) - (z + μ / 4) =
      Real.sqrt (12 + (1 / 4) ^ 2) - 1 / 4 := by
    rw [hρ_sq, hz0]; norm_num [μ]
  have hnum : (1 / 2) * ρ ^ 2 = 6 := by rw [hρ_sq]; norm_num
  intro heq
  rw [hden1, hden2, hnum] at heq
  have hd1_pos : 0 < Real.sqrt (12 + (1 / 4 : ℝ) ^ 2) - 1 / 4 := by
    have : (1 / 4 : ℝ) < Real.sqrt (12 + (1 / 4) ^ 2) := by
      rw [Real.lt_sqrt (by positivity)]; norm_num
    linarith
  have hd2_pos : 0 < Real.sqrt (12 + (1 / 2 : ℝ) ^ 2) - 1 / 2 := by
    have : (1 / 2 : ℝ) < Real.sqrt (12 + (1 / 2) ^ 2) := by
      rw [Real.lt_sqrt (by positivity)]; norm_num
    linarith
  have h_inj := Real.log_injOn_pos (Set.mem_Ioi.mpr (div_pos (by norm_num) hd1_pos))
    (Set.mem_Ioi.mpr (div_pos (by norm_num) hd2_pos)) heq
  have h_deq : Real.sqrt (12 + (1 / 4 : ℝ) ^ 2) - 1 / 4 =
      Real.sqrt (12 + (1 / 2 : ℝ) ^ 2) - 1 / 2 := by
    have := congrArg (fun x : ℝ ↦ 6 / x) h_inj
    simpa [div_div_cancel₀ (by norm_num : (6 : ℝ) ≠ 0)] using this
  have h_sqrt_diff : Real.sqrt (12 + (1 / 2 : ℝ) ^ 2) - Real.sqrt (12 + (1 / 4) ^ 2) = 1 / 4 := by
    linarith
  have h_s1 : Real.sqrt (12 + (1 / 2 : ℝ) ^ 2) < 3.51 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h_s2 : 3.46 < Real.sqrt (12 + (1 / 4 : ℝ) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- Potential $u(\rho, z) = G_{\{z > -r\}}(\rho, z) = 2 \log\rho - G_{\{z < -r\}}$
of the negative-mass Schwarzschild–Tangherlini solution for $r = |\mu|/2 > 0$. -/
noncomputable def negST5U (r : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboU (Finset.univ : Finset (Fin 1)) (fun _ ↦ -1) (fun _ ↦ -r)

/-- Potential $v(\rho, z) = G_{\{z < r\}}(\rho, z)$ of the negative-mass
Schwarzschild–Tangherlini solution for $r = |\mu|/2 > 0$. -/
noncomputable def negST5V (r : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboV (Finset.univ : Finset (Fin 1)) (fun _ ↦ 1) (fun _ ↦ r)

/-- Exact conformal factor $\alpha(\rho, z)$ of the negative-mass Schwarzschild–Tangherlini
solution for $r = |\mu|/2 > 0$. -/
noncomputable def negST5Alpha (r : ℝ) : ℝ × ℝ → ℝ :=
  wp5RayComboAlpha (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1))
    (fun _ ↦ -1) (fun _ ↦ -r) (fun _ ↦ 1) (fun _ ↦ r)

theorem negST5U_eq {r : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    negST5U r p = upperRayGreen (-r) p := by
  have hpart := lowerRayGreen_add_upperRayGreen (a := -r) hp
  rw [negST5U, wp5RayComboU_def, lowerRayCombo_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, neg_one_mul]
  linarith

theorem negST5V_eq (r : ℝ) (p : ℝ × ℝ) :
    negST5V r p = lowerRayGreen r p := by
  rw [negST5V, wp5RayComboV_def, lowerRayCombo_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]

/-- Vacuum verification of the negative-mass Schwarzschild–Tangherlini triple
`(negST5U r, negST5V r, negST5Alpha r)` on `meridionalHalfPlane`. -/
theorem isWp5VacuumOn_negST5 (r : ℝ) :
    IsWp5VacuumOn meridionalHalfPlane (negST5U r) (negST5V r) (negST5Alpha r) :=
  isWp5VacuumOn_wp5RayCombo Finset.univ Finset.univ (fun _ ↦ -1) (fun _ ↦ -r)
    (fun _ ↦ 1) (fun _ ↦ r) (by simp) (by simp)

/-- Vanishing $(1, 0)$ logarithmic angle defect on the north axis rod $\Gamma_+ = (r, \infty)$
of the negative-mass Schwarzschild–Tangherlini solution. -/
theorem hasWp5LogAngleDefect10At_negST5_north {r z : ℝ} (hr : 0 < r) (hz : r < z) :
    HasWp5LogAngleDefect10At (negST5U r) (negST5Alpha r) z 0 :=
  hasWp5LogAngleDefect10At_wp5RayCombo_north Finset.univ Finset.univ (fun _ ↦ -1) (fun _ ↦ -r)
    (fun _ ↦ 1) (fun _ ↦ r) (by simp) (by simp)
    (fun _ _ ↦ by linarith) (fun _ _ ↦ hz)

/-- Vanishing $(0, 1)$ logarithmic angle defect on the south axis rod $\Gamma_- = (-\infty, -r)$
of the negative-mass Schwarzschild–Tangherlini solution. -/
theorem hasWp5LogAngleDefect01At_negST5_south {r z : ℝ} (hr : 0 < r) (hz : z < -r) :
    HasWp5LogAngleDefect01At (negST5V r) (negST5Alpha r) z 0 :=
  hasWp5LogAngleDefect01At_wp5RayCombo_south Finset.univ Finset.univ (fun _ ↦ -1) (fun _ ↦ -r)
    (fun _ ↦ 1) (fun _ ↦ r) (by simp) (by simp)
    (fun _ _ ↦ hz) (fun _ _ ↦ by linarith)

/-- Spherical NMS blow-up of $u$ on $\Gamma_s = (-r, r)$:
$u(\rho, z) - 2 \log \rho \to -\log(2(r + z))$ as $\rho \to 0^+$ (so $u = 2\log\rho + O(1)$). -/
theorem tendsto_negST5U_sub_two_log_nms {r z : ℝ} (h1 : -r < z) (_h2 : z < r) :
    Tendsto (fun ρ ↦ negST5U r (ρ, z) - 2 * Real.log ρ) (𝓝[>] 0)
      (𝓝 (-Real.log (2 * (z - -r)))) := by
  have hlim := (tendsto_lowerRayGreen_nhdsWithin_zero_of_gt h1).neg
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  rw [negST5U_eq hρ]
  have hpart := lowerRayGreen_add_upperRayGreen (a := -r) (p := (ρ, z)) hρ
  rw [zAxisGreen_apply] at hpart; linarith

/-- Spherical NMS blow-up of $v$ on $\Gamma_s = (-r, r)$:
$v(\rho, z) - 2 \log \rho \to -\log(2(r - z))$ as $\rho \to 0^+$ (so $v = 2\log\rho + O(1)$). -/
theorem tendsto_negST5V_sub_two_log_nms {r z : ℝ} (_h1 : -r < z) (h2 : z < r) :
    Tendsto (fun ρ ↦ negST5V r (ρ, z) - 2 * Real.log ρ) (𝓝[>] 0)
      (𝓝 (-Real.log (2 * (r - z)))) := by
  have hlim := (tendsto_upperRayGreen_nhdsWithin_zero_of_lt h2).neg
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  rw [negST5V_eq]
  have hpart := lowerRayGreen_add_upperRayGreen (a := r) (p := (ρ, z)) hρ
  rw [zAxisGreen_def] at hpart; linarith

/-- Spherical NMS blow-up of $\alpha$ on $\Gamma_s = (-r, r)$:
$\alpha(\rho, z) - \log \rho$ converges as $\rho \to 0^+$ to a finite constant depending on
$z \in (-r, r)$ (so $\alpha = \log\rho + O(1)$ along the spherical NMS rod). -/
theorem tendsto_negST5Alpha_sub_log_nms {r z : ℝ} (h1 : -r < z) (h2 : z < r) :
    Tendsto (fun ρ ↦ negST5Alpha r (ρ, z) - Real.log ρ) (𝓝[>] 0)
      (𝓝 (-(1 / 4) * Real.log (2 * (z + r)) - (1 / 4) * Real.log (2 * (r - z)) -
        (1 / 2) * (Real.log (z + r) + Real.log (r - z) -
          (1 / 2) * Real.log ((2 * r) ^ 2 / (4 * (z + r) * (r - z)))) -
        (1 / 2) * Real.log 2)) := by
  have hL := (tendsto_lowerRayGreen_nhdsWithin_zero_of_gt h1).const_mul (-(1 / 4 : ℝ))
  have hU_sub := tendsto_upperRayGreen_nhdsWithin_zero_of_lt h2
  have hV_term : Tendsto (fun ρ ↦ (1 / 4 : ℝ) * (lowerRayGreen r (ρ, z) - 2 * Real.log ρ))
      (𝓝[>] 0) (𝓝 ((1 / 4) * (-Real.log (2 * (r - z))))) := by
    refine hU_sub.neg.const_mul (1 / 4 : ℝ) |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    have hp := lowerRayGreen_add_upperRayGreen (a := r) (p := (ρ, z)) hρ
    rw [zAxisGreen_apply] at hp; linarith
  have h_self1 : Tendsto (fun ρ ↦ rayPairQuad (-r) (-r) (ρ, z)) (𝓝[>] 0)
      (𝓝 (Real.log (z + r))) := by
    have hc : ContinuousAt (fun ρ ↦ Real.log (poleDist (-r) (ρ, z))) 0 :=
      ((continuous_poleDist (-r)).comp (continuous_id.prodMk continuous_const)).continuousAt.log
        (poleDist_pos (Or.inr (by linarith))).ne'
    have h0 : poleDist (-r) (0, z) = z + r := by
      rw [poleDist_zero_fst, abs_of_pos (by linarith)]; ring
    rw [← h0]
    exact (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto).congr fun ρ ↦
      (rayPairQuad_self (-r) _).symm
  have h_self2 : Tendsto (fun ρ ↦ rayPairQuad r r (ρ, z)) (𝓝[>] 0)
      (𝓝 (Real.log (r - z))) := by
    have hc : ContinuousAt (fun ρ ↦ Real.log (poleDist r (ρ, z))) 0 :=
      ((continuous_poleDist r).comp (continuous_id.prodMk continuous_const)).continuousAt.log
        (poleDist_pos (Or.inr (by linarith))).ne'
    have h0 : poleDist r (0, z) = r - z := by
      rw [poleDist_zero_fst, abs_of_neg (by linarith)]; ring
    rw [← h0]
    exact (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto).congr fun ρ ↦ (rayPairQuad_self r _).symm
  have hQ12 := tendsto_rayPairQuad_nhdsWithin_zero_of_lt_of_gt h1 h2
  have h_sum := ((hL.add hV_term).sub
    (((h_self1.add h_self2).sub hQ12).const_mul (1 / 2 : ℝ))).sub_const
    ((1 / 2 : ℝ) * Real.log 2)
  have h_lim_eq :
      -(1 / 4 : ℝ) * Real.log (2 * (z - -r)) + (1 / 4) * (-Real.log (2 * (r - z))) -
          (1 / 2) * (Real.log (z + r) + Real.log (r - z) -
            (1 / 2) * Real.log ((r - -r) ^ 2 / (4 * (z - -r) * (r - z)))) -
          (1 / 2) * Real.log 2 =
        -(1 / 4) * Real.log (2 * (z + r)) - (1 / 4) * Real.log (2 * (r - z)) -
          (1 / 2) * (Real.log (z + r) + Real.log (r - z) -
            (1 / 2) * Real.log ((2 * r) ^ 2 / (4 * (z + r) * (r - z)))) -
          (1 / 2) * Real.log 2 := by
    rw [sub_neg_eq_add]; ring_nf
  rw [h_lim_eq] at h_sum
  refine h_sum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (_hρ : 0 < ρ)
  rw [negST5Alpha, wp5RayComboAlpha_def, lowerRayCombo_def, lowerRayCombo_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, neg_one_mul, one_mul]
  ring

end SignedMassST5D

/-! ### 2. Kaluza–Klein Circle-Product Correspondence (Section 5.2) -/

section KaluzaKlein5D

/-- Kaluza–Klein circle-product correspondence: for any constant $c \in \mathbb{R}$ (e.g. $c = 1$),
`(u, fun _ ↦ c, α)` solves the 5D Weyl–Papapetrou vacuum system on $s$ if and only if `(u, α)`
solves the 4D static axisymmetric vacuum system (`IsAxisymmetricHarmonicOn u s` and
$\alpha_\rho = \frac{\rho}{4}(u_\rho^2 - u_z^2 - \frac{2}{\rho} u_\rho)$,
$\alpha_z = \frac{\rho}{2}(u_\rho u_z - \frac{1}{\rho} u_z)$). -/
theorem isWp5VacuumOn_const_v_iff {s : Set (ℝ × ℝ)} {u α : ℝ × ℝ → ℝ} (c : ℝ) :
    IsWp5VacuumOn s u (fun _ ↦ c) α ↔
      ContDiffOn ℝ 2 u s ∧ ContDiffOn ℝ 2 α s ∧ IsAxisymmetricHarmonicOn u s ∧
        ∀ p ∈ s,
          partialRho α p =
            (p.1 / 4) * (partialRho u p ^ 2 - partialZ u p ^ 2 - (2 / p.1) * partialRho u p) ∧
          partialZ α p =
            (p.1 / 2) * (partialRho u p * partialZ u p - (1 / p.1) * partialZ u p) := by
  have hv_cd : ContDiffOn ℝ 2 (fun _ : ℝ × ℝ ↦ c) s := contDiffOn_const
  have hv_harm : IsAxisymmetricHarmonicOn (fun _ : ℝ × ℝ ↦ c) s :=
    IsAxisymmetricHarmonicOn.const c s
  have hvr : ∀ p : ℝ × ℝ, partialRho (fun _ : ℝ × ℝ ↦ c) p = 0 := fun p ↦ by
    rw [partialRho_def, deriv_const]
  have hvz : ∀ p : ℝ × ℝ, partialZ (fun _ : ℝ × ℝ ↦ c) p = 0 := fun p ↦ by
    rw [partialZ_def, deriv_const]
  rw [isWp5VacuumOn_def]
  constructor
  · rintro ⟨hu, _, hα, hdu, _, hq⟩
    refine ⟨hu, hα, hdu, fun p hp ↦ ?_⟩
    have hqp := hq p hp
    rw [wp5AlphaRhoRhs_def, wp5AlphaZRhs_def, hvr p, hvz p] at hqp
    exact ⟨by linear_combination hqp.1, by linear_combination hqp.2⟩
  · rintro ⟨hu, hα, hdu, hq⟩
    refine ⟨hu, hv_cd, hα, hdu, hv_harm, fun p hp ↦ ?_⟩
    have hqp := hq p hp
    rw [wp5AlphaRhoRhs_def, wp5AlphaZRhs_def, hvr p, hvz p]
    exact ⟨by linear_combination hqp.1, by linear_combination hqp.2⟩

/-- Asymptotically Kaluza–Klein negative-mass black ring obtained by taking the circle product
($v = 1$) with the 4D negative-mass Schwarzschild potential
$u = G_{\{z > |m|\}} - G_{\{z < -|m|\}} + 2\log\rho$ for $r = |m| > 0$: it is a 5D vacuum
solution on `meridionalHalfPlane` with $u = 4\log\rho + O(1)$ on the circle NMS rod $(-r, r)$
and vanishing $(1, 0)$ angle defects on $(-\infty, -r)$ and $(r, \infty)$. -/
theorem isWp5VacuumOn_negSchwarzschild4D_kk {r : ℝ} (hr : 0 < r) :
    IsWp5VacuumOn meridionalHalfPlane
        (wp4RayComboU Finset.univ ![-1, 1] ![-r, r]) (fun _ ↦ (1 : ℝ))
        (wp4RayComboAlpha Finset.univ ![-1, 1] ![-r, r]) ∧
      (∀ z ∈ Ioo (-r) r,
        Tendsto (fun ρ ↦ wp4RayComboU Finset.univ ![-1, 1] ![-r, r] (ρ, z) - 4 * Real.log ρ)
          (𝓝[>] 0) (𝓝 (-Real.log (4 * (z + r) * (r - z))))) ∧
      (∀ z, r < z →
        HasWp5LogAngleDefect10At (wp4RayComboU Finset.univ ![-1, 1] ![-r, r])
          (wp4RayComboAlpha Finset.univ ![-1, 1] ![-r, r]) z 0) ∧
      (∀ z, z < -r →
        HasWp5LogAngleDefect10At (wp4RayComboU Finset.univ ![-1, 1] ![-r, r])
          (wp4RayComboAlpha Finset.univ ![-1, 1] ![-r, r]) z 0) := by
  set u := wp4RayComboU Finset.univ ![-1, 1] ![-r, r]
  set α := wp4RayComboAlpha Finset.univ ![-1, 1] ![-r, r]
  set L := lowerRayCombo Finset.univ ![-1, 1] ![-r, r]
  have hc : (∑ i : Fin 2, (![-1, 1] : Fin 2 → ℝ) i) = 0 := by simp [Fin.sum_univ_two]
  have hvac : IsWp5VacuumOn meridionalHalfPlane u (fun _ ↦ (1 : ℝ)) α := by
    rw [isWp5VacuumOn_const_v_iff]
    refine ⟨contDiffOn_wp4RayComboU _ _ _, contDiffOn_wp4RayComboAlpha _ _ _,
      isAxisymmetricHarmonicOn_wp4RayComboU _ _ _, ?_⟩
    rintro ⟨ρ, z⟩ (hp : 0 < ρ)
    have hu_r : partialRho u (ρ, z) = 2 / ρ + partialRho L (ρ, z) := by
      have h1 : HasDerivAt (fun s ↦ zAxisGreen (s, z)) (2 / ρ) ρ := by
        simpa [zAxisGreen_apply, div_eq_mul_inv] using (Real.hasDerivAt_log hp.ne').const_mul 2
      have h2 := hasDerivAt_lowerRayCombo_fst Finset.univ ![-1, 1] ![-r, r] (z := z) hp
      rw [← partialRho_lowerRayCombo Finset.univ ![-1, 1] ![-r, r] (p := (ρ, z)) hp] at h2
      rw [partialRho_def]
      exact ((h1.fun_add h2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦
        wp4RayComboU_def Finset.univ ![-1, 1] ![-r, r] (s, z))).deriv
    have hu_z : partialZ u (ρ, z) = partialZ L (ρ, z) := by
      have h1 : HasDerivAt (fun s ↦ zAxisGreen (ρ, s)) 0 z := by
        simpa [zAxisGreen_apply] using hasDerivAt_const z (2 * Real.log ρ)
      have h2 := hasDerivAt_lowerRayCombo_snd Finset.univ ![-1, 1] ![-r, r] (z := z) hp
      rw [← partialZ_lowerRayCombo Finset.univ ![-1, 1] ![-r, r] (p := (ρ, z)) hp] at h2
      rw [partialZ_def]
      simpa using ((h1.fun_add h2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦
        wp4RayComboU_def Finset.univ ![-1, 1] ![-r, r] (ρ, s))).deriv
    have hα_r := partialRho_wp4RayComboAlpha_sub_half Finset.univ ![-1, 1] ![-r, r] hc
      (p := (ρ, z)) hp
    have hα_z := partialZ_wp4RayComboAlpha_sub_half Finset.univ ![-1, 1] ![-r, r] hc
      (p := (ρ, z)) hp
    have hα_cd : ContDiffOn ℝ 2 α meridionalHalfPlane := contDiffOn_wp4RayComboAlpha _ _ _
    have hL_cd : ContDiffOn ℝ 2 L meridionalHalfPlane := contDiffOn_lowerRayCombo _ _ _
    have hsub_r : partialRho α (ρ, z) =
        (1 / 2) * partialRho L (ρ, z) + (1 / 2) * quadFieldFst L L (ρ, z) := by
      have hdiff_α : DifferentiableAt ℝ α (ρ, z) :=
        (hα_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt (by norm_num)
      have hdiff_L : DifferentiableAt ℝ L (ρ, z) :=
        (hL_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt (by norm_num)
      have hlin : partialRho (fun q ↦ α q - (1 / 2) * L q) (ρ, z) =
          partialRho α (ρ, z) - (1 / 2) * partialRho L (ρ, z) := by
        rw [partialRho_def, partialRho_def, partialRho_def]
        exact ((hasDerivAt_partialRho_slice hdiff_α).fun_sub
          ((hasDerivAt_partialRho_slice hdiff_L).const_mul (1 / 2))).deriv
      linarith [hα_r]
    have hsub_z : partialZ α (ρ, z) =
        (1 / 2) * partialZ L (ρ, z) + (1 / 2) * quadFieldSnd L L (ρ, z) := by
      have hdiff_α : DifferentiableAt ℝ α (ρ, z) :=
        (hα_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt (by norm_num)
      have hdiff_L : DifferentiableAt ℝ L (ρ, z) :=
        (hL_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt (by norm_num)
      have hlin : partialZ (fun q ↦ α q - (1 / 2) * L q) (ρ, z) =
          partialZ α (ρ, z) - (1 / 2) * partialZ L (ρ, z) := by
        rw [partialZ_def, partialZ_def, partialZ_def]
        exact ((hasDerivAt_partialZ_slice hdiff_α).fun_sub
          ((hasDerivAt_partialZ_slice hdiff_L).const_mul (1 / 2))).deriv
      linarith [hα_z]
    rw [hsub_r, hsub_z, hu_r, hu_z, quadFieldFst_def, quadFieldSnd_def]
    dsimp only; have hρ : ρ ≠ 0 := hp.ne'
    refine ⟨?_, ?_⟩
    · field_simp [hρ]; ring
    · field_simp [hρ]; ring
  refine ⟨hvac, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hlim := tendsto_intervalGreen_sub_two_log_nhdsWithin_zero hz.1 hz.2
    have h_lim_eq : -Real.log (4 * (z - -r) * (r - z)) = -Real.log (4 * (z + r) * (r - z)) := by
      rw [sub_neg_eq_add]
    rw [h_lim_eq] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    dsimp only [u]
    rw [wp4RayComboU_def, zAxisGreen_apply, lowerRayCombo_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_one_mul]
    rw [intervalGreen_def]; ring
  · rw [hasWp5LogAngleDefect10At_iff]
    exact (tendsto_wp4RayCombo_defect_north Finset.univ ![-1, 1] ![-r, r] hc
      (fun i _ ↦ by fin_cases i <;> dsimp <;> linarith)).congr fun ρ ↦
      (wp5AngleDefectExpr10_def u α (ρ, z)).symm
  · rw [hasWp5LogAngleDefect10At_iff]
    exact (tendsto_wp4RayCombo_defect_south Finset.univ ![-1, 1] ![-r, r] hc
      (fun i _ ↦ by fin_cases i <;> dsimp <;> linarith)).congr fun ρ ↦
      (wp5AngleDefectExpr10_def u α (ρ, z)).symm

end KaluzaKlein5D

end Papers.arxiv_2105_13260
