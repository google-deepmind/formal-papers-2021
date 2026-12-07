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

public import PaperLib.Analysis.PDE.AxisymmetricHarmonic.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Axisymmetric Rod Green's Functions on $\mathbb{R}^3$ and Harmonicity

Axisymmetric Green's functions on `TauCeti.PDE.meridionalHalfPlane` with singular support along
rays and finite rod intervals of the $z$-axis, together with partial derivatives, Euler radial
identities, and axisymmetric and 3D Euclidean harmonicity.

## Main declarations

- **Euclidean pole distance**: `poleDist`, `poleDist_zero_eq_meridionalRadius`, `poleDist_sq`,
  `hasDerivAt_poleDist_fst`, `hasDerivAt_poleDist_snd`, `partialRho_poleDist`, `partialZ_poleDist`,
  `contDiffOn_poleDist`.
- **Ray and rod interval Green's functions**: `zAxisGreen`, `lowerRayArg`, `upperRayArg`,
  `lowerRayGreen`, `upperRayGreen`, `intervalGreen`, `lowerRayGreen_add_upperRayGreen`,
  `intervalGreen_eq_log_div_lower`, `intervalGreen_eq_upperRayGreen_sub`,
  `intervalGreen_eq_log_div_upper`, `intervalGreen_eq_log_poleDist_add`.
- **Derivatives and harmonicity**: `partialRho_lowerRayGreen`, `partialZ_lowerRayGreen`,
  `partialRho_upperRayGreen`, `partialZ_upperRayGreen`, `euler_lowerRayGreen`,
  `euler_intervalGreen`, `isAxisymmetricHarmonicOn_zAxisGreen`,
  `isAxisymmetricHarmonicOn_lowerRayGreen`, `isAxisymmetricHarmonicOn_upperRayGreen`,
  `isAxisymmetricHarmonicOn_intervalGreen`, `harmonicOnNhd_intervalGreen`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 2.1 ("Green's functions on $\mathbb{R}^3$"), equations (2.8)–(2.12).

## Formalization Notes

None.
-/

public section

open scoped BigOperators ContDiff Topology
open Filter InnerProductSpace Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. Euclidean Pole Distance on the Meridional Half-Plane -/

section PoleDist

/-- Euclidean distance $r_a(\rho, z) = \sqrt{\rho^2 + (z - a)^2}$ from $(\rho, z)$ to a pole
$(0, a)$ on the $z$-axis. -/
noncomputable def poleDist (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (p.1 ^ 2 + (p.2 - a) ^ 2)

theorem poleDist_def (a : ℝ) (p : ℝ × ℝ) :
    poleDist a p = Real.sqrt (p.1 ^ 2 + (p.2 - a) ^ 2) := by rfl

theorem poleDist_apply (a ρ z : ℝ) :
    poleDist a (ρ, z) = Real.sqrt (ρ ^ 2 + (z - a) ^ 2) := by rfl

/-- At $a = 0$, `poleDist 0` agrees with `TauCeti.PDE.meridionalRadius`. -/
theorem poleDist_zero_eq_meridionalRadius (p : ℝ × ℝ) :
    poleDist 0 p = meridionalRadius p := by
  simp [poleDist_def, meridionalRadius_def]

/-- The Euclidean pole distance is nonnegative everywhere. -/
theorem poleDist_nonneg (a : ℝ) (p : ℝ × ℝ) : 0 ≤ poleDist a p :=
  Real.sqrt_nonneg _

/-- Squared Euclidean pole distance identity $r_a(\rho, z)^2 = \rho^2 + (z - a)^2$. -/
@[simp, grind =]
theorem poleDist_sq (a : ℝ) (p : ℝ × ℝ) :
    (poleDist a p) ^ 2 = p.1 ^ 2 + (p.2 - a) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The pole distance is strictly positive whenever $\rho \neq 0$ or $z \neq a$. -/
theorem poleDist_pos {a : ℝ} {p : ℝ × ℝ} (hp : p.1 ≠ 0 ∨ p.2 ≠ a) : 0 < poleDist a p := by
  rw [poleDist_def, Real.sqrt_pos]
  rcases hp with h1 | h2
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h2))

/-- The pole distance is strictly positive on `meridionalHalfPlane` ($\rho > 0$). -/
theorem poleDist_pos_of_fst_pos {a : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) : 0 < poleDist a p :=
  poleDist_pos (Or.inl hp.ne')

/-- The pole distance is strictly positive whenever $z \neq a$. -/
theorem poleDist_pos_of_snd_ne {a : ℝ} {p : ℝ × ℝ} (hp : p.2 ≠ a) : 0 < poleDist a p :=
  poleDist_pos (Or.inr hp)

/-- On the $z$-axis ($\rho = 0$), the pole distance simplifies to $|z - a|$. -/
@[simp, grind =]
theorem poleDist_zero_fst (a z : ℝ) : poleDist a (0, z) = |z - a| := by
  simp [poleDist_def, Real.sqrt_sq_eq_abs]

/-- Vertical bound $|z - a| \le r_a(\rho, z)$. -/
theorem abs_sub_le_poleDist (a : ℝ) (p : ℝ × ℝ) : |p.2 - a| ≤ poleDist a p := by
  rw [← Real.sqrt_sq_eq_abs, poleDist_def]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg p.1))

/-- Radial bound $|\rho| \le r_a(\rho, z)$. -/
theorem abs_fst_le_poleDist (a : ℝ) (p : ℝ × ℝ) : |p.1| ≤ poleDist a p := by
  rw [← Real.sqrt_sq_eq_abs, poleDist_def]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (p.2 - a)))

/-- Strict vertical bound $|z - a| < r_a(\rho, z)$ when $\rho > 0$. -/
theorem abs_sub_lt_poleDist {a : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) : |p.2 - a| < poleDist a p := by
  rw [← Real.sqrt_sq_eq_abs, poleDist_def]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_left _ (sq_pos_of_pos hp))

/-- Reverse triangle inequality $|r_a(p) - r_b(p)| \le |a - b|$. -/
theorem abs_poleDist_sub_poleDist_le (a b : ℝ) (p : ℝ × ℝ) :
    |poleDist a p - poleDist b p| ≤ |a - b| := by
  have h_le : ∀ c d : ℝ, poleDist c p ≤ poleDist d p + |c - d| := by
    intro c d
    have h1 : |p.2 - d| ≤ poleDist d p := abs_sub_le_poleDist d p
    have h2 : (p.2 - c) ^ 2 ≤ (poleDist d p + |c - d|) ^ 2 - p.1 ^ 2 := by
      have h3 : (p.2 - d) * (d - c) ≤ poleDist d p * |c - d| := by
        calc (p.2 - d) * (d - c) ≤ |p.2 - d| * |d - c| := le_abs_self _ |>.trans (by rw [abs_mul])
          _ = |p.2 - d| * |c - d| := by rw [abs_sub_comm d c]
          _ ≤ poleDist d p * |c - d| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      have h4 : (poleDist d p) ^ 2 = p.1 ^ 2 + (p.2 - d) ^ 2 := poleDist_sq d p
      have h5 : |c - d| ^ 2 = (c - d) ^ 2 := sq_abs (c - d)
      nlinarith
    have h6 : (poleDist c p) ^ 2 ≤ (poleDist d p + |c - d|) ^ 2 := by rw [poleDist_sq]; linarith
    nlinarith [poleDist_nonneg c p, poleDist_nonneg d p, abs_nonneg (c - d)]
  rw [abs_sub_le_iff]
  refine ⟨by linarith [h_le a b], ?_⟩
  have hba := h_le b a; rw [abs_sub_comm b a] at hba; linarith

/-- Comparison of `poleDist a p` with the origin distance `poleDist 0 p`:
$|r_a(p) - r_0(p)| \le |a|$. -/
theorem abs_poleDist_sub_poleDist_zero_le (a : ℝ) (p : ℝ × ℝ) :
    |poleDist a p - poleDist 0 p| ≤ |a| := by
  simpa using abs_poleDist_sub_poleDist_le a 0 p

/-- Continuity of `poleDist a` on $\mathbb{R}^2$. -/
theorem continuous_poleDist (a : ℝ) : Continuous (poleDist a) :=
  ((continuous_fst.pow 2).add ((continuous_snd.sub continuous_const).pow 2)).sqrt

/-- Partial derivative of `poleDist a` with respect to $\rho$:
$\partial_\rho r_a(\rho, z) = \rho / r_a(\rho, z)$. -/
theorem hasDerivAt_poleDist_fst {a ρ z : ℝ} (h : ρ ≠ 0 ∨ z ≠ a) :
    HasDerivAt (fun s ↦ poleDist a (s, z)) (ρ / poleDist a (ρ, z)) ρ := by
  have hpos : 0 < ρ ^ 2 + (z - a) ^ 2 := by
    have := poleDist_pos (a := a) (p := (ρ, z)) h; rwa [poleDist_def, Real.sqrt_pos] at this
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + (z - a) ^ 2) (2 * ρ) ρ := by
    simpa using (hasDerivAt_pow 2 ρ).add_const ((z - a) ^ 2)
  have h2 := (Real.hasDerivAt_sqrt hpos.ne').comp ρ h1
  have h_eq : 1 / (2 * Real.sqrt (ρ ^ 2 + (z - a) ^ 2)) * (2 * ρ) = ρ / poleDist a (ρ, z) := by
    rw [poleDist_def]; ring
  rw [h_eq] at h2
  exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ (poleDist_def a (s, z)).symm)

/-- Partial derivative of `poleDist a` with respect to $z$:
$\partial_z r_a(\rho, z) = (z - a) / r_a(\rho, z)$. -/
theorem hasDerivAt_poleDist_snd {a ρ z : ℝ} (h : ρ ≠ 0 ∨ z ≠ a) :
    HasDerivAt (fun s ↦ poleDist a (ρ, s)) ((z - a) / poleDist a (ρ, z)) z := by
  have hpos : 0 < ρ ^ 2 + (z - a) ^ 2 := by
    have := poleDist_pos (a := a) (p := (ρ, z)) h; rwa [poleDist_def, Real.sqrt_pos] at this
  have h1 : HasDerivAt (fun s : ℝ ↦ ρ ^ 2 + (s - a) ^ 2) (2 * (z - a)) z := by
    have hs : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2) (2 * (z - a) ^ (2 - 1) * 1) z :=
      ((hasDerivAt_id z).sub_const a).pow 2
    simpa using hs.const_add (ρ ^ 2)
  have h2 := (Real.hasDerivAt_sqrt hpos.ne').comp z h1
  have h_eq : 1 / (2 * Real.sqrt (ρ ^ 2 + (z - a) ^ 2)) * (2 * (z - a)) =
      (z - a) / poleDist a (ρ, z) := by rw [poleDist_def]; ring
  rw [h_eq] at h2
  exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ (poleDist_def a (ρ, s)).symm)

/-- Evaluation of `partialRho (poleDist a)` away from the pole $(0, a)$. -/
theorem partialRho_poleDist {a : ℝ} {p : ℝ × ℝ} (hp : p.1 ≠ 0 ∨ p.2 ≠ a) :
    partialRho (poleDist a) p = p.1 / poleDist a p := by
  rw [partialRho_def, (hasDerivAt_poleDist_fst hp).deriv]

/-- Evaluation of `partialZ (poleDist a)` away from the pole $(0, a)$. -/
theorem partialZ_poleDist {a : ℝ} {p : ℝ × ℝ} (hp : p.1 ≠ 0 ∨ p.2 ≠ a) :
    partialZ (poleDist a) p = (p.2 - a) / poleDist a p := by
  rw [partialZ_def, (hasDerivAt_poleDist_snd hp).deriv]

/-- Smoothness (`C^n`) of `poleDist a` at any point $p \neq (0, a)$. -/
theorem contDiffAt_poleDist {a : ℝ} {p : ℝ × ℝ} (hp : p.1 ≠ 0 ∨ p.2 ≠ a) {n : ℕ∞ω} :
    ContDiffAt ℝ n (poleDist a) p := by
  have hpos : p.1 ^ 2 + (p.2 - a) ^ 2 ≠ 0 := by
    have := poleDist_pos hp; rw [poleDist_def, Real.sqrt_pos] at this; exact this.ne'
  exact (Real.contDiffAt_sqrt hpos).comp p
    ((contDiff_fst.pow 2).add ((contDiff_snd.sub contDiff_const).pow 2)).contDiffAt

/-- Smoothness (`C^n`) of `poleDist a` on `meridionalHalfPlane`. -/
theorem contDiffOn_poleDist (a : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (poleDist a) meridionalHalfPlane :=
  fun _ hp ↦ (contDiffAt_poleDist (Or.inl hp.ne')).contDiffWithinAt

end PoleDist

/-! ### 2. Rod Green's Functions on $\mathbb{R}^3$ and Harmonicity -/

section RodGreens

/-- Full $z$-axis Green's function $G_{\{z\text{-axis}\}}(\rho, z) = 2 \log \rho$. -/
noncomputable def zAxisGreen (p : ℝ × ℝ) : ℝ := 2 * Real.log p.1

theorem zAxisGreen_def (p : ℝ × ℝ) : zAxisGreen p = 2 * Real.log p.1 := by rfl

@[simp, grind =]
theorem zAxisGreen_apply (ρ z : ℝ) : zAxisGreen (ρ, z) = 2 * Real.log ρ := by rfl

/-- On `meridionalHalfPlane`, `zAxisGreen` agrees with `TauCeti.PDE.axisymmetricLogPot`. -/
theorem zAxisGreen_eq_axisymmetricLogPot {p : ℝ × ℝ} (_hp : p ∈ meridionalHalfPlane) :
    zAxisGreen p = axisymmetricLogPot p := by
  rw [zAxisGreen_def, axisymmetricLogPot_def, Real.log_pow, Nat.cast_ofNat]

/-- Argument $r_a(\rho, z) + (z - a)$ of the lower semi-infinite ray Green's function
$G_{\{z < a\}}$. -/
noncomputable def lowerRayArg (a : ℝ) (p : ℝ × ℝ) : ℝ := poleDist a p + (p.2 - a)

theorem lowerRayArg_def (a : ℝ) (p : ℝ × ℝ) : lowerRayArg a p = poleDist a p + (p.2 - a) := by rfl

theorem lowerRayArg_apply (a ρ z : ℝ) :
    lowerRayArg a (ρ, z) = poleDist a (ρ, z) + (z - a) := by rfl

/-- Argument $r_b(\rho, z) - (z - b)$ of the upper semi-infinite ray Green's function
$G_{\{b < z\}}$. -/
noncomputable def upperRayArg (b : ℝ) (p : ℝ × ℝ) : ℝ := poleDist b p - (p.2 - b)

theorem upperRayArg_def (b : ℝ) (p : ℝ × ℝ) : upperRayArg b p = poleDist b p - (p.2 - b) := by rfl

theorem upperRayArg_apply (b ρ z : ℝ) :
    upperRayArg b (ρ, z) = poleDist b (ρ, z) - (z - b) := by rfl

theorem lowerRayArg_nonneg (a : ℝ) (p : ℝ × ℝ) : 0 ≤ lowerRayArg a p := by
  have := abs_le.mp (abs_sub_le_poleDist a p); rw [lowerRayArg_def]; linarith

theorem upperRayArg_nonneg (b : ℝ) (p : ℝ × ℝ) : 0 ≤ upperRayArg b p := by
  have := abs_le.mp (abs_sub_le_poleDist b p); rw [upperRayArg_def]; linarith

/-- Conjugate product identity $(r_a + (z - a))(r_a - (z - a)) = \rho^2$. -/
@[simp, grind =]
theorem lowerRayArg_mul_upperRayArg (a : ℝ) (p : ℝ × ℝ) :
    lowerRayArg a p * upperRayArg a p = p.1 ^ 2 := by
  rw [lowerRayArg_def, upperRayArg_def]; have := poleDist_sq a p; linarith

theorem lowerRayArg_pos_of_fst_pos {a : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    0 < lowerRayArg a p := by
  have := abs_lt.mp (abs_sub_lt_poleDist (a := a) hp); rw [lowerRayArg_def]; linarith

theorem upperRayArg_pos_of_fst_pos {b : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    0 < upperRayArg b p := by
  have := abs_lt.mp (abs_sub_lt_poleDist (a := b) hp); rw [upperRayArg_def]; linarith

theorem lowerRayArg_pos_of_lt {a : ℝ} {p : ℝ × ℝ} (h : a < p.2) :
    0 < lowerRayArg a p := by
  have := (le_abs_self _).trans (abs_sub_le_poleDist a p); rw [lowerRayArg_def]; linarith

theorem upperRayArg_pos_of_lt {b : ℝ} {p : ℝ × ℝ} (h : p.2 < b) :
    0 < upperRayArg b p := by
  have := (neg_le_abs _).trans (abs_sub_le_poleDist b p); rw [upperRayArg_def]; linarith

@[simp, grind =]
theorem lowerRayArg_zero_fst_of_le {a z : ℝ} (h : a ≤ z) :
    lowerRayArg a (0, z) = 2 * (z - a) := by
  rw [lowerRayArg_apply, poleDist_zero_fst, abs_of_nonneg (sub_nonneg.mpr h)]; ring

@[simp, grind =]
theorem upperRayArg_zero_fst_of_le {b z : ℝ} (h : z ≤ b) :
    upperRayArg b (0, z) = 2 * (b - z) := by
  rw [upperRayArg_apply, poleDist_zero_fst, abs_of_nonpos (sub_nonpos.mpr h)]; ring

theorem continuous_lowerRayArg (a : ℝ) : Continuous (lowerRayArg a) :=
  (continuous_poleDist a).add (continuous_snd.sub continuous_const)

theorem continuous_upperRayArg (b : ℝ) : Continuous (upperRayArg b) :=
  (continuous_poleDist b).sub (continuous_snd.sub continuous_const)

/-- Lower semi-infinite ray Green's function
$G_{\{z < a\}}(\rho, z) = \log(\sqrt{\rho^2 + (z - a)^2} + (z - a))$. -/
noncomputable def lowerRayGreen (a : ℝ) (p : ℝ × ℝ) : ℝ := Real.log (lowerRayArg a p)

theorem lowerRayGreen_def (a : ℝ) (p : ℝ × ℝ) :
    lowerRayGreen a p = Real.log (lowerRayArg a p) := by rfl

@[simp]
theorem lowerRayGreen_zero_fst_of_lt {a z : ℝ} (h : a < z) :
    lowerRayGreen a (0, z) = Real.log (2 * (z - a)) := by
  rw [lowerRayGreen_def, lowerRayArg_zero_fst_of_le h.le]

/-- Upper semi-infinite ray Green's function
$G_{\{b < z\}}(\rho, z) = \log(\sqrt{\rho^2 + (z - b)^2} - (z - b))$. -/
noncomputable def upperRayGreen (b : ℝ) (p : ℝ × ℝ) : ℝ := Real.log (upperRayArg b p)

theorem upperRayGreen_def (b : ℝ) (p : ℝ × ℝ) :
    upperRayGreen b p = Real.log (upperRayArg b p) := by rfl

@[simp]
theorem upperRayGreen_zero_fst_of_lt {b z : ℝ} (h : z < b) :
    upperRayGreen b (0, z) = Real.log (2 * (b - z)) := by
  rw [upperRayGreen_def, upperRayArg_zero_fst_of_le h.le]

/-- Partition of the full $z$-axis Green's function into complementary semi-infinite rays:
$G_{\{z < a\}} + G_{\{z > a\}} = 2 \log \rho$ for $\rho > 0$. -/
theorem lowerRayGreen_add_upperRayGreen {a : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    lowerRayGreen a p + upperRayGreen a p = zAxisGreen p := by
  rw [lowerRayGreen_def, upperRayGreen_def, zAxisGreen_def,
    ← Real.log_mul (lowerRayArg_pos_of_fst_pos hp).ne' (upperRayArg_pos_of_fst_pos hp).ne',
    lowerRayArg_mul_upperRayArg, Real.log_pow, Nat.cast_ofNat]

/-- Finite interval Green's function $G_{\{a < z < b\}} = G_{\{z < b\}} - G_{\{z < a\}}$. -/
noncomputable def intervalGreen (a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  lowerRayGreen b p - lowerRayGreen a p

theorem intervalGreen_def (a b : ℝ) (p : ℝ × ℝ) :
    intervalGreen a b p = lowerRayGreen b p - lowerRayGreen a p := by rfl

/-- Quotient logarithm representation of `intervalGreen` in terms of `lowerRayArg`. -/
theorem intervalGreen_eq_log_div_lower {a b : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    intervalGreen a b p = Real.log (lowerRayArg b p / lowerRayArg a p) := by
  rw [intervalGreen_def, lowerRayGreen_def, lowerRayGreen_def,
    Real.log_div (lowerRayArg_pos_of_fst_pos hp).ne' (lowerRayArg_pos_of_fst_pos hp).ne']

/-- Equivalent representation of `intervalGreen` via upper ray Green's functions:
$G_{\{a < z < b\}} = G_{\{z > a\}} - G_{\{z > b\}}$ for $\rho > 0$. -/
theorem intervalGreen_eq_upperRayGreen_sub {a b : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    intervalGreen a b p = upperRayGreen a p - upperRayGreen b p := by
  have ha := lowerRayGreen_add_upperRayGreen (a := a) hp
  have hb := lowerRayGreen_add_upperRayGreen (a := b) hp
  rw [intervalGreen_def]; linarith

/-- Quotient logarithm representation of `intervalGreen` in terms of `upperRayArg`. -/
theorem intervalGreen_eq_log_div_upper {a b : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    intervalGreen a b p = Real.log (upperRayArg a p / upperRayArg b p) := by
  rw [intervalGreen_eq_upperRayGreen_sub hp, upperRayGreen_def, upperRayGreen_def,
    Real.log_div (upperRayArg_pos_of_fst_pos hp).ne' (upperRayArg_pos_of_fst_pos hp).ne']

/-- Symmetric pole-distance representation of `intervalGreen` for $\rho > 0$:
$G_{\{a < z < b\}}(\rho, z) = \log\frac{r_a + r_b + (a - b)}{r_a + r_b - (a - b)}$. -/
theorem intervalGreen_eq_log_poleDist_add {a b : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    intervalGreen a b p =
      Real.log ((poleDist a p + poleDist b p + (a - b)) /
        (poleDist a p + poleDist b p - (a - b))) := by
  rw [intervalGreen_eq_log_div_lower hp]; congr 1
  have hLa : lowerRayArg a p ≠ 0 := (lowerRayArg_pos_of_fst_pos hp).ne'
  have hdenom : poleDist a p + poleDist b p - (a - b) = lowerRayArg a p + upperRayArg b p := by
    rw [lowerRayArg_def, upperRayArg_def]; ring
  have hnum : poleDist a p + poleDist b p + (a - b) = lowerRayArg b p + upperRayArg a p := by
    rw [lowerRayArg_def, upperRayArg_def]; ring
  have hdenom_pos : 0 < poleDist a p + poleDist b p - (a - b) := by
    rw [hdenom]; exact add_pos (lowerRayArg_pos_of_fst_pos hp) (upperRayArg_pos_of_fst_pos hp)
  rw [div_eq_div_iff hLa hdenom_pos.ne', hdenom, hnum]
  linarith [lowerRayArg_mul_upperRayArg a p, lowerRayArg_mul_upperRayArg b p]

/-- On the $z$-axis above $b$ ($a < b < z$), $G_{\{a < z < b\}}(0, z) = \log\frac{z - b}{z - a}$. -/
theorem intervalGreen_zero_fst_of_gt {a b z : ℝ} (hab : a < b) (hz : b < z) :
    intervalGreen a b (0, z) = Real.log ((z - b) / (z - a)) := by
  have haz : a < z := hab.trans hz
  rw [intervalGreen_def, lowerRayGreen_zero_fst_of_lt hz, lowerRayGreen_zero_fst_of_lt haz,
    ← Real.log_div (by linarith) (by linarith), mul_div_mul_left _ _ two_ne_zero]

/-- Partial derivative of `lowerRayGreen a` with respect to $\rho$:
$\partial_\rho G_{\{z < a\}}(\rho, z) = \frac{\rho}{r_a (r_a + (z - a))}$. -/
theorem hasDerivAt_lowerRayGreen_fst {a ρ z : ℝ} (h : 0 < ρ) :
    HasDerivAt (fun s ↦ lowerRayGreen a (s, z))
      (ρ / (poleDist a (ρ, z) * lowerRayArg a (ρ, z))) ρ := by
  have hd_arg : HasDerivAt (fun s ↦ lowerRayArg a (s, z)) (ρ / poleDist a (ρ, z)) ρ := by
    simpa [lowerRayArg_def] using
      (hasDerivAt_poleDist_fst (a := a) (ρ := ρ) (z := z) (Or.inl h.ne')).add_const (z - a)
  have hd_log := hd_arg.log (lowerRayArg_pos_of_fst_pos (p := (ρ, z)) h).ne'
  rwa [div_div] at hd_log

/-- Partial derivative of `lowerRayGreen a` with respect to $z$:
$\partial_z G_{\{z < a\}}(\rho, z) = 1 / r_a(\rho, z)$. -/
theorem hasDerivAt_lowerRayGreen_snd {a ρ z : ℝ} (h : 0 < ρ) :
    HasDerivAt (fun s ↦ lowerRayGreen a (ρ, s)) (1 / poleDist a (ρ, z)) z := by
  have hd_arg : HasDerivAt (fun s ↦ lowerRayArg a (ρ, s))
      ((z - a) / poleDist a (ρ, z) + 1) z :=
    (hasDerivAt_poleDist_snd (Or.inl h.ne')).add ((hasDerivAt_id z).sub_const a)
  have h_pos : 0 < lowerRayArg a (ρ, z) := lowerRayArg_pos_of_fst_pos (p := (ρ, z)) h
  have hr_pos : 0 < poleDist a (ρ, z) := poleDist_pos_of_fst_pos (p := (ρ, z)) h
  have hd_log := hd_arg.log h_pos.ne'
  have h_alg : ((z - a) / poleDist a (ρ, z) + 1) / lowerRayArg a (ρ, z) =
      1 / poleDist a (ρ, z) := by
    have h1 : (z - a) / poleDist a (ρ, z) + 1 = lowerRayArg a (ρ, z) / poleDist a (ρ, z) := by
      rw [lowerRayArg_apply, add_comm (poleDist a (ρ, z)), add_div, div_self hr_pos.ne']
    rw [h1, div_div, mul_comm (poleDist a (ρ, z)), ← div_div, div_self h_pos.ne']
  rwa [h_alg] at hd_log

/-- Partial derivative of `upperRayGreen b` with respect to $\rho$:
$\partial_\rho G_{\{b < z\}}(\rho, z) = \frac{\rho}{r_b (r_b - (z - b))}$. -/
theorem hasDerivAt_upperRayGreen_fst {b ρ z : ℝ} (h : 0 < ρ) :
    HasDerivAt (fun s ↦ upperRayGreen b (s, z))
      (ρ / (poleDist b (ρ, z) * upperRayArg b (ρ, z))) ρ := by
  have hd_arg : HasDerivAt (fun s ↦ upperRayArg b (s, z)) (ρ / poleDist b (ρ, z)) ρ := by
    simpa [upperRayArg_def] using
      (hasDerivAt_poleDist_fst (a := b) (ρ := ρ) (z := z) (Or.inl h.ne')).sub_const (z - b)
  have hd_log := hd_arg.log (upperRayArg_pos_of_fst_pos (p := (ρ, z)) h).ne'
  rwa [div_div] at hd_log

/-- Partial derivative of `upperRayGreen b` with respect to $z$:
$\partial_z G_{\{b < z\}}(\rho, z) = -1 / r_b(\rho, z)$. -/
theorem hasDerivAt_upperRayGreen_snd {b ρ z : ℝ} (h : 0 < ρ) :
    HasDerivAt (fun s ↦ upperRayGreen b (ρ, s)) (-1 / poleDist b (ρ, z)) z := by
  have hd_arg : HasDerivAt (fun s ↦ upperRayArg b (ρ, s))
      ((z - b) / poleDist b (ρ, z) - 1) z :=
    (hasDerivAt_poleDist_snd (Or.inl h.ne')).sub ((hasDerivAt_id z).sub_const b)
  have h_pos : 0 < upperRayArg b (ρ, z) := upperRayArg_pos_of_fst_pos (p := (ρ, z)) h
  have hr_pos : 0 < poleDist b (ρ, z) := poleDist_pos_of_fst_pos (p := (ρ, z)) h
  have hd_log := hd_arg.log h_pos.ne'
  have h_alg : ((z - b) / poleDist b (ρ, z) - 1) / upperRayArg b (ρ, z) =
      -1 / poleDist b (ρ, z) := by
    have h1 : (z - b) / poleDist b (ρ, z) - 1 = -upperRayArg b (ρ, z) / poleDist b (ρ, z) := by
      rw [upperRayArg_apply]; field_simp [hr_pos.ne']; ring
    rw [h1, div_div, mul_comm (poleDist b (ρ, z)), ← div_div, neg_div, div_self h_pos.ne']
  rwa [h_alg] at hd_log

/-- Conjugate radial derivative formula
$\partial_\rho G_{\{z < a\}} = \frac{r_a - (z - a)}{\rho r_a}$ on `meridionalHalfPlane`. -/
theorem partialRho_lowerRayGreen {a : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    partialRho (lowerRayGreen a) p =
      (poleDist a p - (p.2 - a)) / (p.1 * poleDist a p) := by
  rcases p with ⟨ρ, z⟩; simp only at hp
  rw [partialRho_def, (hasDerivAt_lowerRayGreen_fst hp).deriv]
  have hr : poleDist a (ρ, z) ≠ 0 := (poleDist_pos_of_fst_pos (p := (ρ, z)) hp).ne'
  have hL : lowerRayArg a (ρ, z) ≠ 0 := (lowerRayArg_pos_of_fst_pos (p := (ρ, z)) hp).ne'
  have hmul := lowerRayArg_mul_upperRayArg a (ρ, z)
  rw [upperRayArg_apply] at hmul; have : ρ ≠ 0 := hp.ne'; field_simp; linarith

/-- Axial derivative formula $\partial_z G_{\{z < a\}} = 1 / r_a$ on `meridionalHalfPlane`. -/
theorem partialZ_lowerRayGreen {a : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    partialZ (lowerRayGreen a) p = 1 / poleDist a p := by
  rcases p with ⟨ρ, z⟩; rw [partialZ_def, (hasDerivAt_lowerRayGreen_snd hp).deriv]

/-- Conjugate radial derivative formula
$\partial_\rho G_{\{b < z\}} = \frac{r_b + (z - b)}{\rho r_b}$ on `meridionalHalfPlane`. -/
theorem partialRho_upperRayGreen {b : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    partialRho (upperRayGreen b) p =
      (poleDist b p + (p.2 - b)) / (p.1 * poleDist b p) := by
  rcases p with ⟨ρ, z⟩; simp only at hp
  rw [partialRho_def, (hasDerivAt_upperRayGreen_fst hp).deriv]
  have hr : poleDist b (ρ, z) ≠ 0 := (poleDist_pos_of_fst_pos (p := (ρ, z)) hp).ne'
  have hU : upperRayArg b (ρ, z) ≠ 0 := (upperRayArg_pos_of_fst_pos (p := (ρ, z)) hp).ne'
  have hmul := lowerRayArg_mul_upperRayArg b (ρ, z)
  rw [lowerRayArg_apply] at hmul; have : ρ ≠ 0 := hp.ne'; field_simp; linarith

/-- Axial derivative formula $\partial_z G_{\{b < z\}} = -1 / r_b$ on `meridionalHalfPlane`. -/
theorem partialZ_upperRayGreen {b : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    partialZ (upperRayGreen b) p = -1 / poleDist b p := by
  rcases p with ⟨ρ, z⟩; rw [partialZ_def, (hasDerivAt_upperRayGreen_snd hp).deriv]

/-- Exact Euler radial identity $\rho \partial_\rho G_{\{z < a\}} + z \partial_z G_{\{z < a\}} =
1 + a / r_a$ on `meridionalHalfPlane`. -/
theorem euler_lowerRayGreen {a : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    p.1 * partialRho (lowerRayGreen a) p + p.2 * partialZ (lowerRayGreen a) p =
      1 + a / poleDist a p := by
  rw [partialRho_lowerRayGreen hp, partialZ_lowerRayGreen hp]
  have hr : poleDist a p ≠ 0 := (poleDist_pos_of_fst_pos hp).ne'
  have hρ : p.1 ≠ 0 := hp.ne'
  field_simp; ring

/-- Smoothness (`C^n`) of `zAxisGreen` on `meridionalHalfPlane`. -/
theorem contDiffOn_zAxisGreen {n : ℕ∞ω} :
    ContDiffOn ℝ n zAxisGreen meridionalHalfPlane :=
  fun _ hp ↦ (contDiffAt_const.mul (contDiffAt_fst.log (ne_of_gt hp))).contDiffWithinAt

/-- Smoothness (`C^n`) of `lowerRayGreen a` on `meridionalHalfPlane`. -/
theorem contDiffOn_lowerRayGreen (a : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (lowerRayGreen a) meridionalHalfPlane :=
  fun _ hp ↦ (((contDiffAt_poleDist (Or.inl (ne_of_gt hp))).add
    (contDiffAt_snd.sub contDiffAt_const)).log
    (lowerRayArg_pos_of_fst_pos hp).ne').contDiffWithinAt

/-- Smoothness (`C^n`) of `upperRayGreen b` on `meridionalHalfPlane`. -/
theorem contDiffOn_upperRayGreen (b : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (upperRayGreen b) meridionalHalfPlane :=
  fun _ hp ↦ (((contDiffAt_poleDist (Or.inl (ne_of_gt hp))).sub
    (contDiffAt_snd.sub contDiffAt_const)).log
    (upperRayArg_pos_of_fst_pos hp).ne').contDiffWithinAt

/-- Smoothness (`C^n`) of `intervalGreen a b` on `meridionalHalfPlane`. -/
theorem contDiffOn_intervalGreen (a b : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (intervalGreen a b) meridionalHalfPlane :=
  (contDiffOn_lowerRayGreen b).sub (contDiffOn_lowerRayGreen a)

/-- Radial derivative of `intervalGreen a b` on `meridionalHalfPlane`. -/
theorem partialRho_intervalGreen {a b : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    partialRho (intervalGreen a b) p =
      partialRho (lowerRayGreen b) p - partialRho (lowerRayGreen a) p := by
  rcases p with ⟨ρ, z⟩; simp only at hp
  rw [partialRho_def, partialRho_def, partialRho_def,
    (hasDerivAt_lowerRayGreen_fst (a := b) (z := z) hp).deriv,
    (hasDerivAt_lowerRayGreen_fst (a := a) (z := z) hp).deriv]
  exact ((hasDerivAt_lowerRayGreen_fst (a := b) (z := z) hp).fun_sub
    (hasDerivAt_lowerRayGreen_fst (a := a) (z := z) hp)).deriv

/-- Axial derivative of `intervalGreen a b` on `meridionalHalfPlane`. -/
theorem partialZ_intervalGreen {a b : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    partialZ (intervalGreen a b) p = 1 / poleDist b p - 1 / poleDist a p := by
  rcases p with ⟨ρ, z⟩; simp only at hp
  rw [partialZ_def]
  exact ((hasDerivAt_lowerRayGreen_snd (a := b) (z := z) hp).fun_sub
    (hasDerivAt_lowerRayGreen_snd (a := a) (z := z) hp)).deriv

/-- Exact Euler radial identity for `intervalGreen a b` on `meridionalHalfPlane`:
$\rho \partial_\rho G_{\{a < z < b\}} + z \partial_z G_{\{a < z < b\}} =
\frac{b}{r_b} - \frac{a}{r_a}$. -/
theorem euler_intervalGreen {a b : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    p.1 * partialRho (intervalGreen a b) p + p.2 * partialZ (intervalGreen a b) p =
      b / poleDist b p - a / poleDist a p := by
  rw [partialRho_intervalGreen hp, partialZ_intervalGreen hp, ← partialZ_lowerRayGreen (a := b) hp,
    ← partialZ_lowerRayGreen (a := a) hp]
  linarith [euler_lowerRayGreen (a := a) hp, euler_lowerRayGreen (a := b) hp]

/-- Axisymmetric harmonicity of `zAxisGreen` on `meridionalHalfPlane`. -/
theorem isAxisymmetricHarmonicOn_zAxisGreen :
    IsAxisymmetricHarmonicOn zAxisGreen meridionalHalfPlane := by
  rw [isAxisymmetricHarmonicOn_iff]
  intro p hp
  have heq : EqOn zAxisGreen axisymmetricLogPot meridionalHalfPlane :=
    fun _ hq ↦ zAxisGreen_eq_axisymmetricLogPot hq
  have hr : partialRho zAxisGreen p = partialRho axisymmetricLogPot p :=
    partialRho_congr_open isOpen_meridionalHalfPlane heq hp
  have hrr : partialRho (partialRho zAxisGreen) p =
      partialRho (partialRho axisymmetricLogPot) p :=
    partialRho_congr_open isOpen_meridionalHalfPlane
      (fun _ hq ↦ partialRho_congr_open isOpen_meridionalHalfPlane heq hq) hp
  have hzz : partialZ (partialZ zAxisGreen) p = partialZ (partialZ axisymmetricLogPot) p :=
    partialZ_congr_open isOpen_meridionalHalfPlane
      (fun _ hq ↦ partialZ_congr_open isOpen_meridionalHalfPlane heq hq) hp
  rw [axisymmetricLaplacian_def, hrr, hr, hzz, ← axisymmetricLaplacian_def]
  exact isAxisymmetricHarmonicOn_axisymmetricLogPot p hp

/-- Axisymmetric harmonicity of `lowerRayGreen a` on `meridionalHalfPlane`. -/
theorem isAxisymmetricHarmonicOn_lowerRayGreen (a : ℝ) :
    IsAxisymmetricHarmonicOn (lowerRayGreen a) meridionalHalfPlane := by
  rw [isAxisymmetricHarmonicOn_iff]
  rintro ⟨ρ, z⟩ hρ
  have hp : 0 < ρ := hρ
  have h_ev_ρ : (fun s ↦ partialRho (lowerRayGreen a) (s, z)) =ᶠ[𝓝 ρ]
      fun s ↦ s⁻¹ * (1 - (z - a) / poleDist a (s, z)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hp] with s (hs : 0 < s)
    rw [partialRho_lowerRayGreen (p := (s, z)) hs]
    have hr : poleDist a (s, z) ≠ 0 := (poleDist_pos_of_fst_pos (p := (s, z)) hs).ne'
    field_simp [hs.ne', hr]
  have hr_pos : 0 < poleDist a (ρ, z) := poleDist_pos_of_fst_pos (p := (ρ, z)) hp
  have hd_ρ2 : HasDerivAt (fun s ↦ s⁻¹ * (1 - (z - a) / poleDist a (s, z)))
      (-(ρ ^ 2)⁻¹ * (1 - (z - a) / poleDist a (ρ, z)) +
        ρ⁻¹ * (0 - (0 * poleDist a (ρ, z) - (z - a) * (ρ / poleDist a (ρ, z))) /
          (poleDist a (ρ, z)) ^ 2)) ρ :=
    (hasDerivAt_inv hp.ne').mul ((hasDerivAt_const ρ (1 : ℝ)).sub
      ((hasDerivAt_const ρ (z - a)).div
        (hasDerivAt_poleDist_fst (Or.inl hp.ne')) hr_pos.ne'))
  have h_ev_z : (fun s ↦ partialZ (lowerRayGreen a) (ρ, s)) =
      fun s ↦ 1 / poleDist a (ρ, s) := funext fun _ ↦ partialZ_lowerRayGreen hp
  have hd_z2 : HasDerivAt (fun s ↦ 1 / poleDist a (ρ, s))
      ((0 * poleDist a (ρ, z) - 1 * ((z - a) / poleDist a (ρ, z))) /
        (poleDist a (ρ, z)) ^ 2) z :=
    (hasDerivAt_const z (1 : ℝ)).div (hasDerivAt_poleDist_snd (Or.inl hp.ne')) hr_pos.ne'
  rw [axisymmetricLaplacian_def, partialRho_def (partialRho (lowerRayGreen a)), h_ev_ρ.deriv_eq,
    hd_ρ2.deriv, partialRho_lowerRayGreen (p := (ρ, z)) hp,
    partialZ_def (partialZ (lowerRayGreen a)), h_ev_z, hd_z2.deriv]
  have : ρ ≠ 0 := hp.ne'; have : poleDist a (ρ, z) ≠ 0 := hr_pos.ne'
  field_simp; ring

/-- Axisymmetric harmonicity of `upperRayGreen b` on `meridionalHalfPlane`. -/
theorem isAxisymmetricHarmonicOn_upperRayGreen (b : ℝ) :
    IsAxisymmetricHarmonicOn (upperRayGreen b) meridionalHalfPlane := by
  have heq : EqOn (upperRayGreen b) (zAxisGreen - lowerRayGreen b) meridionalHalfPlane := by
    intro p hp
    have h := lowerRayGreen_add_upperRayGreen (a := b) hp
    simp only [Pi.sub_apply]; linarith
  have hsub : IsAxisymmetricHarmonicOn (zAxisGreen - lowerRayGreen b) meridionalHalfPlane :=
    isAxisymmetricHarmonicOn_zAxisGreen.sub
      (fun _ hp ↦ contDiffOn_zAxisGreen.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp))
      (fun _ hp ↦ (contDiffOn_lowerRayGreen b).contDiffAt
        (isOpen_meridionalHalfPlane.mem_nhds hp))
      (isAxisymmetricHarmonicOn_lowerRayGreen b)
  rw [isAxisymmetricHarmonicOn_iff]
  intro p hp
  have hr : partialRho (upperRayGreen b) p = partialRho (zAxisGreen - lowerRayGreen b) p :=
    partialRho_congr_open isOpen_meridionalHalfPlane heq hp
  have hrr : partialRho (partialRho (upperRayGreen b)) p =
      partialRho (partialRho (zAxisGreen - lowerRayGreen b)) p :=
    partialRho_congr_open isOpen_meridionalHalfPlane
      (fun _ hq ↦ partialRho_congr_open isOpen_meridionalHalfPlane heq hq) hp
  have hzz : partialZ (partialZ (upperRayGreen b)) p =
      partialZ (partialZ (zAxisGreen - lowerRayGreen b)) p :=
    partialZ_congr_open isOpen_meridionalHalfPlane
      (fun _ hq ↦ partialZ_congr_open isOpen_meridionalHalfPlane heq hq) hp
  rw [axisymmetricLaplacian_def, hrr, hr, hzz, ← axisymmetricLaplacian_def]
  exact hsub p hp

/-- Axisymmetric harmonicity of `intervalGreen a b` on `meridionalHalfPlane`. -/
theorem isAxisymmetricHarmonicOn_intervalGreen (a b : ℝ) :
    IsAxisymmetricHarmonicOn (intervalGreen a b) meridionalHalfPlane :=
  (isAxisymmetricHarmonicOn_lowerRayGreen b).sub
    (fun _ hp ↦ (contDiffOn_lowerRayGreen b).contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp))
    (fun _ hp ↦ (contDiffOn_lowerRayGreen a).contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp))
    (isAxisymmetricHarmonicOn_lowerRayGreen a)

/-- Three-dimensional Euclidean harmonicity (`HarmonicOnNhd`) of the cylindrical lift of
`intervalGreen a b` on $\mathbb{R}^3 \setminus \{z\text{-axis}\}$. -/
theorem harmonicOnNhd_intervalGreen (a b : ℝ) :
    HarmonicOnNhd (axisymmetricScalarField (intervalGreen a b))
      (cylCoords ⁻¹' meridionalHalfPlane) :=
  (harmonicOnNhd_axisymmetricScalarField_iff isOpen_meridionalHalfPlane Subset.rfl
    (contDiffOn_intervalGreen a b)).mpr (isAxisymmetricHarmonicOn_intervalGreen a b)

end RodGreens

end Papers.arxiv_2105_13260
