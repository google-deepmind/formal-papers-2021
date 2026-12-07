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

public import Papers.arxiv_2105_13260.RodAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Symmetric Bilinear Weyl–Papapetrou Quadrature Primitive

Closed-form two-pole quadrature primitive $\Phi(a, b)$ solving the pairwise bilinear interaction in
the Weyl–Papapetrou $\alpha$-quadrature equations on `TauCeti.PDE.meridionalHalfPlane`, together
with smoothness, partial derivatives, axis limits, and spatial infinity comparison.

## Main declarations

- **Symmetric bilinear quadrature fields and two-pole primitive**: `quadFieldFst`, `quadFieldSnd`,
  `rayPairQuad`, `rayPairQuad_comm`, `rayPairQuad_self`, `contDiffOn_rayPairQuad`,
  `hasDerivAt_rayPairQuad_fst`, `hasDerivAt_rayPairQuad_snd`, `partialRho_rayPairQuad`,
  `partialZ_rayPairQuad`.
- **Ray bilinear quadrature identities and asymptotics**: `quadFieldFst_lowerRayGreen_eq`,
  `quadFieldSnd_lowerRayGreen_eq`, `quadFieldFst_upperRayGreen_eq`, `quadFieldSnd_upperRayGreen_eq`,
  `tendsto_rayPairQuad_nhdsWithin_zero_of_lt_of_lt`,
  `tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_gt`,
  `tendsto_rayPairQuad_nhdsWithin_zero_of_lt_of_gt`,
  `tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_lt`,
  `abs_rayPairQuad_sub_rayPairQuad_zero_le`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 2 (``), `` and Schwarzschild $\alpha$ formula (line 275).
- Section 4.3 (``) and Section 5 (``).

## Formalization Notes

None.
-/

public section

open scoped ContDiff Topology
open Filter Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-- Radial ($\rho$) component $\frac{\rho}{2} (u_\rho v_\rho - u_z v_z)$ of the symmetric bilinear
Weyl–Papapetrou quadrature 1-form. -/
noncomputable def quadFieldFst (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 / 2) * (partialRho u p * partialRho v p - partialZ u p * partialZ v p)

theorem quadFieldFst_def (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    quadFieldFst u v p =
      (p.1 / 2) * (partialRho u p * partialRho v p - partialZ u p * partialZ v p) := by rfl

/-- Axial ($z$) component $\frac{\rho}{2} (u_\rho v_z + u_z v_\rho)$ of the symmetric bilinear
Weyl–Papapetrou quadrature 1-form. -/
noncomputable def quadFieldSnd (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 / 2) * (partialRho u p * partialZ v p + partialZ u p * partialRho v p)

theorem quadFieldSnd_def (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    quadFieldSnd u v p =
      (p.1 / 2) * (partialRho u p * partialZ v p + partialZ u p * partialRho v p) := by rfl

theorem quadFieldFst_comm (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    quadFieldFst u v p = quadFieldFst v u p := by
  rw [quadFieldFst_def, quadFieldFst_def]; ring

theorem quadFieldSnd_comm (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    quadFieldSnd u v p = quadFieldSnd v u p := by
  rw [quadFieldSnd_def, quadFieldSnd_def]; ring

/-- Two-pole quadrature primitive
$\Phi(a, b)(\rho, z) = \frac{1}{2} \log\left(\frac{r_a r_b + \rho^2 + (z - a)(z - b)}{2}\right)$
governing pairwise Green's-function interactions in the Weyl–Papapetrou $\alpha$ equations. -/
noncomputable def rayPairQuad (a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2) * Real.log ((poleDist a p * poleDist b p + (p.1 ^ 2 + (p.2 - a) * (p.2 - b))) / 2)

theorem rayPairQuad_def (a b : ℝ) (p : ℝ × ℝ) :
    rayPairQuad a b p =
      (1 / 2) *
        Real.log ((poleDist a p * poleDist b p + (p.1 ^ 2 + (p.2 - a) * (p.2 - b))) / 2) := by rfl

/-- Symmetry of `rayPairQuad` in the two pole positions $a$ and $b$. -/
theorem rayPairQuad_comm (a b : ℝ) (p : ℝ × ℝ) :
    rayPairQuad a b p = rayPairQuad b a p := by
  rw [rayPairQuad_def, rayPairQuad_def]; congr 2; ring

/-- Diagonal evaluation $\Phi(a, a)(p) = \log r_a(p)$. -/
@[simp, grind =]
theorem rayPairQuad_self (a : ℝ) (p : ℝ × ℝ) :
    rayPairQuad a a p = Real.log (poleDist a p) := by
  have h_arg : (poleDist a p * poleDist a p + (p.1 ^ 2 + (p.2 - a) * (p.2 - a))) / 2 =
      (poleDist a p) ^ 2 := by
    have hsq := poleDist_sq a p; linarith
  rw [rayPairQuad_def, h_arg, Real.log_pow, Nat.cast_ofNat]; ring

private theorem two_mul_poleDist_mul_add (a b : ℝ) (p : ℝ × ℝ) :
    2 * (poleDist a p * poleDist b p + (p.1 ^ 2 + (p.2 - a) * (p.2 - b))) =
      (poleDist a p + poleDist b p) ^ 2 - (a - b) ^ 2 := by
  have ha := poleDist_sq a p; have hb := poleDist_sq b p; linarith

private theorem two_mul_poleDist_mul_add_eq_rayArg (a b : ℝ) (p : ℝ × ℝ) :
    2 * (poleDist a p * poleDist b p + (p.1 ^ 2 + (p.2 - a) * (p.2 - b))) =
      (lowerRayArg a p + upperRayArg b p) * (upperRayArg a p + lowerRayArg b p) := by
  rw [two_mul_poleDist_mul_add, lowerRayArg_def, upperRayArg_def,
    upperRayArg_def, lowerRayArg_def]; ring

private theorem poleDist_mul_add_pos_of_fst_pos {a b : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    0 < poleDist a p * poleDist b p + (p.1 ^ 2 + (p.2 - a) * (p.2 - b)) := by
  have h1 : 0 < lowerRayArg a p + upperRayArg b p :=
    add_pos (lowerRayArg_pos_of_fst_pos hp) (upperRayArg_pos_of_fst_pos hp)
  have h2 : 0 < upperRayArg a p + lowerRayArg b p :=
    add_pos (upperRayArg_pos_of_fst_pos hp) (lowerRayArg_pos_of_fst_pos hp)
  have h_prod := mul_pos h1 h2
  rw [← two_mul_poleDist_mul_add_eq_rayArg] at h_prod; linarith

/-- Smoothness (`C^n`) of `rayPairQuad a b` on `meridionalHalfPlane`. -/
theorem contDiffOn_rayPairQuad (a b : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (rayPairQuad a b) meridionalHalfPlane := by
  intro p hp
  have hW : (poleDist a p * poleDist b p + (p.1 ^ 2 + (p.2 - a) * (p.2 - b))) / 2 ≠ 0 :=
    (div_pos (poleDist_mul_add_pos_of_fst_pos hp) two_pos).ne'
  have hcd_arg : ContDiffAt ℝ n
      (fun q : ℝ × ℝ ↦ (poleDist a q * poleDist b q + (q.1 ^ 2 + (q.2 - a) * (q.2 - b))) / 2) p :=
    ((((contDiffAt_poleDist (Or.inl (ne_of_gt hp))).mul
      (contDiffAt_poleDist (Or.inl (ne_of_gt hp)))).add
      ((contDiffAt_fst.pow 2).add
        ((contDiffAt_snd.sub contDiffAt_const).mul
          (contDiffAt_snd.sub contDiffAt_const)))).div_const 2)
  exact (contDiffAt_const.mul (hcd_arg.log hW)).contDiffWithinAt

/-- Partial derivative of `rayPairQuad a b` with respect to $\rho$ for $\rho > 0$. -/
theorem hasDerivAt_rayPairQuad_fst {a b ρ z : ℝ} (h : 0 < ρ) :
    HasDerivAt (fun s ↦ rayPairQuad a b (s, z))
      ((poleDist a (ρ, z) * poleDist b (ρ, z) + ρ ^ 2 - (z - a) * (z - b)) /
        (2 * ρ * poleDist a (ρ, z) * poleDist b (ρ, z))) ρ := by
  set ra := poleDist a (ρ, z)
  set rb := poleDist b (ρ, z)
  set W := ra * rb + (ρ ^ 2 + (z - a) * (z - b))
  have hra_pos : 0 < ra := poleDist_pos_of_fst_pos (p := (ρ, z)) h
  have hrb_pos : 0 < rb := poleDist_pos_of_fst_pos (p := (ρ, z)) h
  have hW_pos : 0 < W := poleDist_mul_add_pos_of_fst_pos (p := (ρ, z)) h
  have hd_ra := hasDerivAt_poleDist_fst (a := a) (ρ := ρ) (z := z) (Or.inl h.ne')
  have hd_rb := hasDerivAt_poleDist_fst (a := b) (ρ := ρ) (z := z) (Or.inl h.ne')
  have hd_quad : HasDerivAt (fun s : ℝ ↦ s ^ 2 + (z - a) * (z - b)) (2 * ρ) ρ := by
    simpa using (hasDerivAt_pow 2 ρ).add_const ((z - a) * (z - b))
  have hd_half := ((hd_ra.mul hd_rb).add hd_quad).div_const 2
  have hd_log := (hd_half.log (div_pos hW_pos zero_lt_two).ne').const_mul (1 / 2 : ℝ)
  have h_alg : (1 / 2 : ℝ) * (((((ρ / ra) * rb + ra * (ρ / rb)) + 2 * ρ) / 2) / (W / 2)) =
      (ra * rb + ρ ^ 2 - (z - a) * (z - b)) / (2 * ρ * ra * rb) := by
    have ha_sq : ra ^ 2 = ρ ^ 2 + (z - a) ^ 2 := poleDist_sq a (ρ, z)
    have hb_sq : rb ^ 2 = ρ ^ 2 + (z - b) ^ 2 := poleDist_sq b (ρ, z)
    have hW_def : W = ra * rb + (ρ ^ 2 + (z - a) * (z - b)) := rfl
    have : ρ ≠ 0 := h.ne'; have : ra ≠ 0 := hra_pos.ne'
    have : rb ≠ 0 := hrb_pos.ne'; have : W ≠ 0 := hW_pos.ne'
    field_simp; nlinarith
  exact h_alg ▸ hd_log

/-- Partial derivative of `rayPairQuad a b` with respect to $z$ for $\rho > 0$. -/
theorem hasDerivAt_rayPairQuad_snd {a b ρ z : ℝ} (h : 0 < ρ) :
    HasDerivAt (fun s ↦ rayPairQuad a b (ρ, s))
      (((z - a) + (z - b)) / (2 * poleDist a (ρ, z) * poleDist b (ρ, z))) z := by
  set ra := poleDist a (ρ, z)
  set rb := poleDist b (ρ, z)
  set W := ra * rb + (ρ ^ 2 + (z - a) * (z - b))
  have hra_pos : 0 < ra := poleDist_pos_of_fst_pos (p := (ρ, z)) h
  have hrb_pos : 0 < rb := poleDist_pos_of_fst_pos (p := (ρ, z)) h
  have hW_pos : 0 < W := poleDist_mul_add_pos_of_fst_pos (p := (ρ, z)) h
  have hd_ra := hasDerivAt_poleDist_snd (a := a) (ρ := ρ) (z := z) (Or.inl h.ne')
  have hd_rb := hasDerivAt_poleDist_snd (a := b) (ρ := ρ) (z := z) (Or.inl h.ne')
  have hd_quad : HasDerivAt (fun s : ℝ ↦ ρ ^ 2 + (s - a) * (s - b))
      (1 * (z - b) + (z - a) * 1) z :=
    (((hasDerivAt_id z).sub_const a).mul ((hasDerivAt_id z).sub_const b)).const_add (ρ ^ 2)
  have hd_half := ((hd_ra.mul hd_rb).add hd_quad).div_const 2
  have hd_log := (hd_half.log (div_pos hW_pos zero_lt_two).ne').const_mul (1 / 2 : ℝ)
  have h_alg :
      (1 / 2 : ℝ) *
        ((((((z - a) / ra) * rb + ra * ((z - b) / rb)) + (1 * (z - b) + (z - a) * 1)) / 2) /
          (W / 2)) =
      ((z - a) + (z - b)) / (2 * ra * rb) := by
    have ha_sq : ra ^ 2 = ρ ^ 2 + (z - a) ^ 2 := poleDist_sq a (ρ, z)
    have hb_sq : rb ^ 2 = ρ ^ 2 + (z - b) ^ 2 := poleDist_sq b (ρ, z)
    have hW_def : W = ra * rb + (ρ ^ 2 + (z - a) * (z - b)) := rfl
    have : ra ≠ 0 := hra_pos.ne'; have : rb ≠ 0 := hrb_pos.ne'; have : W ≠ 0 := hW_pos.ne'
    field_simp; rw [ha_sq, hb_sq, hW_def]; ring
  exact h_alg ▸ hd_log

theorem partialRho_rayPairQuad {a b : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    partialRho (rayPairQuad a b) p =
      (poleDist a p * poleDist b p + p.1 ^ 2 - (p.2 - a) * (p.2 - b)) /
        (2 * p.1 * poleDist a p * poleDist b p) := by
  rcases p with ⟨ρ, z⟩; rw [partialRho_def, (hasDerivAt_rayPairQuad_fst hp).deriv]

theorem partialZ_rayPairQuad {a b : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    partialZ (rayPairQuad a b) p =
      ((p.2 - a) + (p.2 - b)) / (2 * poleDist a p * poleDist b p) := by
  rcases p with ⟨ρ, z⟩; rw [partialZ_def, (hasDerivAt_rayPairQuad_snd hp).deriv]

/-- Radial quadrature identity for two lower ray Green's functions. -/
theorem quadFieldFst_lowerRayGreen_eq {a b : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    quadFieldFst (lowerRayGreen a) (lowerRayGreen b) p =
      (1 / 2) * partialRho (lowerRayGreen a) p +
        (1 / 2) * partialRho (lowerRayGreen b) p -
        partialRho (rayPairQuad a b) p := by
  rw [quadFieldFst_def, partialRho_lowerRayGreen hp, partialRho_lowerRayGreen hp,
    partialZ_lowerRayGreen hp, partialZ_lowerRayGreen hp, partialRho_rayPairQuad hp]
  have : poleDist a p ≠ 0 := (poleDist_pos_of_fst_pos hp).ne'
  have : poleDist b p ≠ 0 := (poleDist_pos_of_fst_pos hp).ne'
  have : p.1 ≠ 0 := hp.ne'; field_simp; ring

/-- Axial quadrature identity for two lower ray Green's functions. -/
theorem quadFieldSnd_lowerRayGreen_eq {a b : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    quadFieldSnd (lowerRayGreen a) (lowerRayGreen b) p =
      (1 / 2) * partialZ (lowerRayGreen a) p +
        (1 / 2) * partialZ (lowerRayGreen b) p -
        partialZ (rayPairQuad a b) p := by
  rw [quadFieldSnd_def, partialRho_lowerRayGreen hp, partialRho_lowerRayGreen hp,
    partialZ_lowerRayGreen hp, partialZ_lowerRayGreen hp, partialZ_rayPairQuad hp]
  have : poleDist a p ≠ 0 := (poleDist_pos_of_fst_pos hp).ne'
  have : poleDist b p ≠ 0 := (poleDist_pos_of_fst_pos hp).ne'
  have : p.1 ≠ 0 := hp.ne'; field_simp; ring

/-- Radial quadrature identity for two upper ray Green's functions. -/
theorem quadFieldFst_upperRayGreen_eq {a b : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    quadFieldFst (upperRayGreen a) (upperRayGreen b) p =
      (1 / 2) * partialRho (upperRayGreen a) p +
        (1 / 2) * partialRho (upperRayGreen b) p -
        partialRho (rayPairQuad a b) p := by
  rw [quadFieldFst_def, partialRho_upperRayGreen hp, partialRho_upperRayGreen hp,
    partialZ_upperRayGreen hp, partialZ_upperRayGreen hp, partialRho_rayPairQuad hp]
  have : poleDist a p ≠ 0 := (poleDist_pos_of_fst_pos hp).ne'
  have : poleDist b p ≠ 0 := (poleDist_pos_of_fst_pos hp).ne'
  have : p.1 ≠ 0 := hp.ne'; field_simp; ring

/-- Axial quadrature identity for two upper ray Green's functions. -/
theorem quadFieldSnd_upperRayGreen_eq {a b : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    quadFieldSnd (upperRayGreen a) (upperRayGreen b) p =
      (1 / 2) * partialZ (upperRayGreen a) p +
        (1 / 2) * partialZ (upperRayGreen b) p -
        partialZ (rayPairQuad a b) p := by
  rw [quadFieldSnd_def, partialRho_upperRayGreen hp, partialRho_upperRayGreen hp,
    partialZ_upperRayGreen hp, partialZ_upperRayGreen hp, partialZ_rayPairQuad hp]
  have : poleDist a p ≠ 0 := (poleDist_pos_of_fst_pos hp).ne'
  have : poleDist b p ≠ 0 := (poleDist_pos_of_fst_pos hp).ne'
  have : p.1 ≠ 0 := hp.ne'; field_simp; ring

private theorem continuous_rayPairArg (a b z : ℝ) :
    Continuous fun ρ : ℝ ↦
      (poleDist a (ρ, z) * poleDist b (ρ, z) + (ρ ^ 2 + (z - a) * (z - b))) / 2 :=
  ((((continuous_poleDist a).comp (continuous_id.prodMk continuous_const)).mul
    ((continuous_poleDist b).comp (continuous_id.prodMk continuous_const))).add
    ((continuous_pow 2).add continuous_const)).div_const 2

/-- Axis limit of `rayPairQuad a b (ρ, z)` as $\rho \to 0^+$ when $z < a$ and $z < b$. -/
theorem tendsto_rayPairQuad_nhdsWithin_zero_of_lt_of_lt {a b z : ℝ}
    (hza : z < a) (hzb : z < b) :
    Tendsto (fun ρ ↦ rayPairQuad a b (ρ, z)) (𝓝[>] 0)
      (𝓝 ((1 / 2) * Real.log ((a - z) * (b - z)))) := by
  have h_pos : 0 < (a - z) * (b - z) := mul_pos (sub_pos.mpr hza) (sub_pos.mpr hzb)
  have h_eval : (poleDist a (0, z) * poleDist b (0, z) + (0 ^ 2 + (z - a) * (z - b))) / 2 =
      (a - z) * (b - z) := by
    rw [poleDist_zero_fst, poleDist_zero_fst, abs_of_neg (sub_neg.mpr hza),
      abs_of_neg (sub_neg.mpr hzb)]; ring
  have h_at : ContinuousAt (fun ρ ↦ rayPairQuad a b (ρ, z)) 0 := by
    have hc := continuousAt_const (x := 0) (y := (1 / 2 : ℝ)).mul
      ((continuous_rayPairArg a b z).continuousAt.log (by rw [h_eval]; exact h_pos.ne'))
    exact hc.congr (Filter.Eventually.of_forall fun _ ↦ (rayPairQuad_def a b _).symm)
  have h_lim : rayPairQuad a b (0, z) = (1 / 2) * Real.log ((a - z) * (b - z)) := by
    rw [rayPairQuad_def, h_eval]
  rw [← h_lim]; exact tendsto_nhdsWithin_of_tendsto_nhds h_at.tendsto

/-- Axis limit of `rayPairQuad a b (ρ, z)` as $\rho \to 0^+$ when $a < z$ and $b < z$. -/
theorem tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_gt {a b z : ℝ}
    (haz : a < z) (hbz : b < z) :
    Tendsto (fun ρ ↦ rayPairQuad a b (ρ, z)) (𝓝[>] 0)
      (𝓝 ((1 / 2) * Real.log ((z - a) * (z - b)))) := by
  have h_pos : 0 < (z - a) * (z - b) := mul_pos (sub_pos.mpr haz) (sub_pos.mpr hbz)
  have h_eval : (poleDist a (0, z) * poleDist b (0, z) + (0 ^ 2 + (z - a) * (z - b))) / 2 =
      (z - a) * (z - b) := by
    rw [poleDist_zero_fst, poleDist_zero_fst, abs_of_pos (sub_pos.mpr haz),
      abs_of_pos (sub_pos.mpr hbz)]; ring
  have h_at : ContinuousAt (fun ρ ↦ rayPairQuad a b (ρ, z)) 0 := by
    have hc := continuousAt_const (x := 0) (y := (1 / 2 : ℝ)).mul
      ((continuous_rayPairArg a b z).continuousAt.log (by rw [h_eval]; exact h_pos.ne'))
    exact hc.congr (Filter.Eventually.of_forall fun _ ↦ (rayPairQuad_def a b _).symm)
  have h_lim : rayPairQuad a b (0, z) = (1 / 2) * Real.log ((z - a) * (z - b)) := by
    rw [rayPairQuad_def, h_eval]
  rw [← h_lim]; exact tendsto_nhdsWithin_of_tendsto_nhds h_at.tendsto

/-- Logarithmic axis blow-up of `rayPairQuad a b (ρ, z)` when $a < z < b$. -/
theorem tendsto_rayPairQuad_nhdsWithin_zero_of_lt_of_gt {a b z : ℝ}
    (haz : a < z) (hzb : z < b) :
    Tendsto (fun ρ ↦ rayPairQuad a b (ρ, z) - Real.log ρ) (𝓝[>] 0)
      (𝓝 ((1 / 2) * Real.log ((b - a) ^ 2 / (4 * (z - a) * (b - z))))) := by
  let g : ℝ → ℝ := fun ρ ↦
    (lowerRayArg a (ρ, z) + upperRayArg b (ρ, z)) ^ 2 /
      (4 * lowerRayArg a (ρ, z) * upperRayArg b (ρ, z))
  have hLa0 : lowerRayArg a (0, z) = 2 * (z - a) := lowerRayArg_zero_fst_of_le haz.le
  have hUb0 : upperRayArg b (0, z) = 2 * (b - z) := upperRayArg_zero_fst_of_le hzb.le
  have hLa_pos : 0 < lowerRayArg a (0, z) := by rw [hLa0]; linarith
  have hUb_pos : 0 < upperRayArg b (0, z) := by rw [hUb0]; linarith
  have hg0 : g 0 = (b - a) ^ 2 / (4 * (z - a) * (b - z)) := by
    dsimp only [g]; rw [hLa0, hUb0]
    have : z - a ≠ 0 := (sub_pos.mpr haz).ne'; have : b - z ≠ 0 := (sub_pos.mpr hzb).ne'
    field_simp; ring
  have hg0_pos : 0 < g 0 := by
    rw [hg0]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr (haz.trans hzb)))
      (mul_pos (mul_pos (by norm_num) (sub_pos.mpr haz)) (sub_pos.mpr hzb))
  have hcont_La : Continuous fun ρ : ℝ ↦ lowerRayArg a (ρ, z) :=
    (continuous_lowerRayArg a).comp (continuous_id.prodMk continuous_const)
  have hcont_Ub : Continuous fun ρ : ℝ ↦ upperRayArg b (ρ, z) :=
    (continuous_upperRayArg b).comp (continuous_id.prodMk continuous_const)
  have hcont_g : ContinuousAt g 0 :=
    (((hcont_La.add hcont_Ub).pow 2).continuousAt).div
      (((continuous_const.mul hcont_La).mul hcont_Ub).continuousAt)
      (mul_pos (mul_pos (by norm_num) hLa_pos) hUb_pos).ne'
  have h_tendsto : Tendsto (fun ρ ↦ (1 / 2) * Real.log (g ρ)) (𝓝[>] 0)
      (𝓝 ((1 / 2) * Real.log ((b - a) ^ 2 / (4 * (z - a) * (b - z))))) := by
    rw [← hg0]
    exact tendsto_nhdsWithin_of_tendsto_nhds
      (continuousAt_const.mul (hcont_g.log hg0_pos.ne')).tendsto
  refine h_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hLa_ρ : 0 < lowerRayArg a (ρ, z) := lowerRayArg_pos_of_fst_pos (p := (ρ, z)) hρ
  have hUb_ρ : 0 < upperRayArg b (ρ, z) := upperRayArg_pos_of_fst_pos (p := (ρ, z)) hρ
  have hg_pos : 0 < g ρ :=
    div_pos (sq_pos_of_pos (add_pos hLa_ρ hUb_ρ))
      (mul_pos (mul_pos (by norm_num) hLa_ρ) hUb_ρ)
  have h_id : (poleDist a (ρ, z) * poleDist b (ρ, z) + (ρ ^ 2 + (z - a) * (z - b))) / 2 =
      ρ ^ 2 * g ρ := by
    have h2 := two_mul_poleDist_mul_add_eq_rayArg a b (ρ, z)
    have hmul_a := lowerRayArg_mul_upperRayArg a (ρ, z)
    have hmul_b := lowerRayArg_mul_upperRayArg b (ρ, z)
    dsimp only at h2 hmul_a hmul_b; dsimp only [g]
    have : lowerRayArg a (ρ, z) ≠ 0 := hLa_ρ.ne'; have : upperRayArg b (ρ, z) ≠ 0 := hUb_ρ.ne'
    field_simp
    calc (poleDist a (ρ, z) * poleDist b (ρ, z) + (ρ ^ 2 + (z - a) * (z - b))) *
          lowerRayArg a (ρ, z) * upperRayArg b (ρ, z) * 4
      _ = 2 * (poleDist a (ρ, z) * poleDist b (ρ, z) + (ρ ^ 2 + (z - a) * (z - b))) *
            (2 * lowerRayArg a (ρ, z) * upperRayArg b (ρ, z)) := by ring
      _ = (lowerRayArg a (ρ, z) + upperRayArg b (ρ, z)) *
            (upperRayArg a (ρ, z) + lowerRayArg b (ρ, z)) *
            (2 * lowerRayArg a (ρ, z) * upperRayArg b (ρ, z)) := by rw [h2]
      _ = 2 * (lowerRayArg a (ρ, z) + upperRayArg b (ρ, z)) *
            (lowerRayArg a (ρ, z) * upperRayArg a (ρ, z) * upperRayArg b (ρ, z) +
              lowerRayArg a (ρ, z) * (lowerRayArg b (ρ, z) * upperRayArg b (ρ, z))) := by ring
      _ = ρ ^ 2 * 2 * (lowerRayArg a (ρ, z) + upperRayArg b (ρ, z)) ^ 2 := by
            rw [hmul_a, hmul_b]; ring
  rw [rayPairQuad_def, h_id, Real.log_mul (sq_pos_of_pos hρ).ne' hg_pos.ne',
    Real.log_pow, Nat.cast_ofNat]; ring

/-- Logarithmic axis blow-up of `rayPairQuad a b (ρ, z)` when $b < z < a$. -/
theorem tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_lt {a b z : ℝ}
    (hbz : b < z) (hza : z < a) :
    Tendsto (fun ρ ↦ rayPairQuad a b (ρ, z) - Real.log ρ) (𝓝[>] 0)
      (𝓝 ((1 / 2) * Real.log ((a - b) ^ 2 / (4 * (z - b) * (a - z))))) := by
  simpa [rayPairQuad_comm a b] using tendsto_rayPairQuad_nhdsWithin_zero_of_lt_of_gt hbz hza

/-- Quantitative comparison of `rayPairQuad a b p` with `rayPairQuad 0 0 p = log (poleDist 0 p)`
for $|a| + |b| < r_0(p)$. -/
theorem abs_rayPairQuad_sub_rayPairQuad_zero_le {a b : ℝ} {p : ℝ × ℝ}
    (hr : |a| + |b| < poleDist 0 p) :
    |rayPairQuad a b p - rayPairQuad 0 0 p| ≤
      (|a| + |b|) / (poleDist 0 p - (|a| + |b|)) := by
  set r0 := poleDist 0 p
  set M := |a| + |b|
  set A := (poleDist a p * poleDist b p + (p.1 ^ 2 + (p.2 - a) * (p.2 - b))) / 2
  have hM_nonneg : 0 ≤ M := add_nonneg (abs_nonneg a) (abs_nonneg b)
  have hr0_sub_pos : 0 < r0 - M := sub_pos.mpr hr
  have hr0_pos : 0 < r0 := lt_of_le_of_lt hM_nonneg hr
  have h_self := rayPairQuad_self 0 p
  have h_ra := abs_le.mp (abs_poleDist_sub_poleDist_zero_le a p)
  have h_rb := abs_le.mp (abs_poleDist_sub_poleDist_zero_le b p)
  have h_ab' := abs_le.mp ((abs_sub a b).trans (by dsimp [M]; linarith) : |a - b| ≤ M)
  have h4A : 4 * A = (poleDist a p + poleDist b p - (a - b)) *
      (poleDist a p + poleDist b p + (a - b)) := by
    have h2 := two_mul_poleDist_mul_add a b p; dsimp [A]; linarith
  have h_f1_ge : 2 * (r0 - M) ≤ poleDist a p + poleDist b p - (a - b) := by
    dsimp [M, r0] at *; linarith
  have h_f2_ge : 2 * (r0 - M) ≤ poleDist a p + poleDist b p + (a - b) := by
    dsimp [M, r0] at *; linarith
  have h_f1_le : poleDist a p + poleDist b p - (a - b) ≤ 2 * (r0 + M) := by
    dsimp [M, r0] at *; linarith
  have h_f2_le : poleDist a p + poleDist b p + (a - b) ≤ 2 * (r0 + M) := by
    dsimp [M, r0] at *; linarith
  have hA_lower : (r0 - M) ^ 2 ≤ A := by
    have := mul_le_mul h_f1_ge h_f2_ge (by linarith) (by linarith); linarith
  have hA_upper : A ≤ (r0 + M) ^ 2 := by
    have := mul_le_mul h_f1_le h_f2_le (by linarith) (by linarith); linarith
  have hA_pos : 0 < A := lt_of_lt_of_le (sq_pos_of_pos hr0_sub_pos) hA_lower
  have h_log_lower : Real.log (r0 - M) ≤ (1 / 2) * Real.log A := by
    have h1 := Real.log_le_log (sq_pos_of_pos hr0_sub_pos) hA_lower
    rw [Real.log_pow, Nat.cast_ofNat] at h1; linarith
  have h_log_upper : (1 / 2) * Real.log A ≤ Real.log (r0 + M) := by
    have h1 := Real.log_le_log hA_pos hA_upper
    rw [Real.log_pow, Nat.cast_ofNat] at h1; linarith
  rw [h_self, rayPairQuad_def]; change |(1 / 2) * Real.log A - Real.log r0| ≤ M / (r0 - M)
  rw [abs_sub_le_iff]; constructor
  · have h1 : Real.log (r0 + M) - Real.log r0 ≤ M / r0 := by
      rw [← Real.log_div (by linarith) hr0_pos.ne']
      have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < r0 + M) hr0_pos)
      have h3 : (r0 + M) / r0 - 1 = M / r0 := by field_simp [hr0_pos.ne']; ring
      linarith
    have h2 : M / r0 ≤ M / (r0 - M) := by rw [div_le_div_iff₀ hr0_pos hr0_sub_pos]; nlinarith
    linarith
  · have h1 : Real.log r0 - Real.log (r0 - M) ≤ M / (r0 - M) := by
      rw [← Real.log_div hr0_pos.ne' hr0_sub_pos.ne']
      have h2 := Real.log_le_sub_one_of_pos (div_pos hr0_pos hr0_sub_pos)
      have h3 : r0 / (r0 - M) - 1 = M / (r0 - M) := by field_simp [hr0_sub_pos.ne']; ring
      linarith
    linarith

end Papers.arxiv_2105_13260
