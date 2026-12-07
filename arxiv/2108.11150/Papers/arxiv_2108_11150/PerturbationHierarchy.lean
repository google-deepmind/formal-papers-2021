module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Karczewska, Piotr Rozmej,
   "Boussinesq's equations for (2+1)-dimensional gravity-surface waves in an ideal fluid model",
   arXiv:2108.11150, https://arxiv.org/abs/2108.11150, DOI:
   https://doi.org/10.1007/s11071-022-07385-8. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11150.Case1KdV

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Perturbation Hierarchy for the Single Wave Equation and End-to-End Solution Witness

This module formalizes Appendix B (``, lines 531–577) of `arXiv:2108.11150v3`
(Anna Karczewska and Piotr Rozmej, *Boussinesq's equations for (2+1)-dimensional surface gravity
waves in an ideal fluid model*) under standard Lean axioms, together with an explicit smooth
anisotropic `(2+1)`-dimensional uneven-bottom solution witness verifying joint satisfaction of the
perturbation hierarchy, the Case 1 Boussinesq and wave equations, and the dimensionless Euler
water-wave equations.

## Main declarations

- `appBWaveOp`, `appBPerturbedF`: zeroth-order anisotropic wave operator and first-order
  four-parameter perturbation ansatz with smoothness closure and derivative linearity.
- `appBAlphaRes`, `appBBetaRes`, `appBGammaExactRes`, `appBGammaPaperRes`, `appBDeltaRes`:
  inhomogeneous wave-equation residuals for the correction functions `a`, `b`, `g`, and `d`.
- `appBLinearizedExactRes`, `appBLinearizedPaperRes`, `case1WaveRawRes_appBPerturbedF_isBigO`,
  `case1WaveEqRes_appBPerturbedF_isBigO`: first-order linearized wave residuals and `O(β ^ 2)`
  asymptotic remainder bounds on `𝓝[>] (0 : ℝ)`.
- `appBLinearizedExactRes_forall_weights_iff`, `appBLinearizedExactRes_ray_iff`,
  `appBLinearizedExactRes_flat_bottom`, `appB_reconstruct_full_hierarchy`:
  parameter-arbitrariness decoupling, flat-bottom (`δ = 0`) specialization, and surface-elevation
  plus Euler velocity-potential reconstruction.
- `r23a_rg_misprint_counterexample`: smooth zeroth-order wave solution separating the printed
  transverse dispersion coefficients in `` and `` from `O(β ^ 2)`
  satisfaction of `` and ``.
- `appBWitnessF0`, `appBWitnessA`, `appBWitnessB`, `appBWitnessG`, `appBWitnessD`,
  `appBWitnessBathymetry`, `appBWitness_end_to_end`: explicit smooth `(2+1)`-dimensional
  anisotropic uneven-bottom solution witness satisfying the full hierarchy.

## Source correspondence

- `main.tex` Appendix B (``, lines 531–577):
  - ``, `` (lines 533–540): `appBWaveOp`, `appBPerturbedF`,
    `IsSmooth3.appBPerturbedF`, `appBWaveOp_appBPerturbedF`.
  - `` (lines 541–557): `appBLinearizedExactRes`, `appBLinearizedPaperRes`,
    `case1WaveRawRes_appBPerturbedF_isBigO`, `case1WaveEqRes_appBPerturbedF_isBigO`.
  - ``–`` (lines 558–572): `appBAlphaRes`, `appBBetaRes`, `appBGammaExactRes`,
    `appBGammaPaperRes`, `appBDeltaRes`, `appBLinearizedExactRes_forall_weights_iff`,
    `appBLinearizedExactRes_ray_iff`.
  - Flat-bottom reduction `δ = 0` and `` reconstruction (lines 573–577):
    `appBLinearizedExactRes_flat_bottom`, `appBLinearizedPaperRes_flat_bottom`,
    `appB_reconstruct_full_hierarchy`.

## Formalization Notes

- In `` (lines 553–556) and `` (lines 566–568), splitting the dispersive
  group `-β (1/6) (f_{4x} + 2 (γ/β) f_{2x2y} + (γ/β)^2 f_{4y})` of `` omits `1/6` on
  the two `γ`-proportional terms, printing `-(γ/β) f^{(0)}_{4y} - 2 f^{(0)}_{xxyy}` in
  `` (and `(γ/β) f^{(0)}_{4y} + 2 f^{(0)}_{xxyy}` in ``) instead of
  `-(1/6)(γ/β) f^{(0)}_{4y} - (1/3) f^{(0)}_{xxyy}` (and
  `(1/6)(γ/β) f^{(0)}_{4y} + (1/3) f^{(0)}_{xxyy}`). Both versions are formalized, and
  `r23a_rg_misprint_counterexample` proves on a smooth homogeneous wave solution `f^{(0)}` that
  exact global solutions of the printed equations fail to satisfy either `` or
  `` to `O(β ^ 2)` whenever `G ≠ 0`.
-/

public section

namespace Papers.arxiv_2108_11150

open Asymptotics Filter Topology

private lemma ext3 {a b : ℝ → ℝ → ℝ → ℝ} (h : ∀ x y t, a x y t = b x y t) : a = b := by
  ext x y t; exact h x y t
private lemma ext4 {a b : ℝ → ℝ → ℝ → ℝ → ℝ} (h : ∀ x y z t, a x y z t = b x y z t) : a = b := by
  ext x y z t; exact h x y z t

private lemma iterate_const_mul_op (L : (ℝ → ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ → ℝ))
    (hL : ∀ c h, L (fun x y t ↦ c * h x y t) = fun x y t ↦ c * L h x y t) (c : ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) :
    ∀ k, L^[k] (fun x y t ↦ c * u x y t) = fun x y t ↦ c * L^[k] u x y t
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_const_mul_op L hL c u k, hL]

private lemma deriv3_const_mul (c : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (nx ny nt : ℕ) :
    deriv3 nx ny nt (fun x y t ↦ c * u x y t) = fun x y t ↦ c * deriv3 nx ny nt u x y t := by
  rw [deriv3_def, deriv3_def, iterate_const_mul_op partialT partialT_const_mul c u nt,
    iterate_const_mul_op partialY partialY_const_mul c _ ny,
    iterate_const_mul_op partialX partialX_const_mul c _ nx]

private lemma iterate_zero_op (L : (ℝ → ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ → ℝ))
    (hL : ∀ c, L (fun _ _ _ ↦ c) = fun _ _ _ ↦ 0) :
    (∀ k, L^[k] (fun _ _ _ ↦ (0 : ℝ)) = fun _ _ _ ↦ 0) ∧
      ∀ k c, L^[k + 1] (fun _ _ _ ↦ c) = fun _ _ _ ↦ 0 :=
  ⟨fun k ↦ Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, hL]) k,
   fun k c ↦ Nat.rec (hL c) (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, hL]) k⟩

private lemma deriv3_const_zero (c : ℝ) {nx ny nt : ℕ} (h : nx + ny + nt ≠ 0) :
    deriv3 nx ny nt (fun _ _ _ ↦ c) = fun _ _ _ ↦ 0 := by
  obtain ⟨hx0, hxs⟩ := iterate_zero_op partialX partialX_const
  obtain ⟨hy0, hys⟩ := iterate_zero_op partialY partialY_const
  obtain ⟨_, hts⟩ := iterate_zero_op partialT partialT_const
  rcases Nat.eq_zero_or_pos nt with rfl | hnt
  · rcases Nat.eq_zero_or_pos ny with rfl | hny
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : nx ≠ 0)
      simpa [deriv3_def] using hxs k c
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hny.ne'
      rw [deriv3_def, Function.iterate_zero_apply, hys k c, hx0 nx]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnt.ne'
    rw [deriv3_def, hts k c, hy0 ny, hx0 nx]

private lemma deriv3_add {u v : ℝ → ℝ → ℝ → ℝ} (hu : IsSmooth3 u) (hv : IsSmooth3 v)
    (nx ny nt : ℕ) :
    deriv3 nx ny nt (fun x y t ↦ u x y t + v x y t) =
      fun x y t ↦ deriv3 nx ny nt u x y t + deriv3 nx ny nt v x y t := by
  have hstepT : ∀ k w, deriv3 0 0 (k + 1) w = partialT (deriv3 0 0 k w) := fun _ _ ↦ by
    simp only [deriv3_def, Function.iterate_zero_apply, Function.iterate_succ_apply']
  have hstepY : ∀ k w, deriv3 0 (k + 1) nt w = partialY (deriv3 0 k nt w) := fun _ _ ↦ by
    simp only [deriv3_def, Function.iterate_zero_apply, Function.iterate_succ_apply']
  have ht : ∀ k, deriv3 0 0 k (fun x y t ↦ u x y t + v x y t) =
      fun x y t ↦ deriv3 0 0 k u x y t + deriv3 0 0 k v x y t :=
    Nat.rec rfl fun k ih ↦ ext3 fun _ _ _ ↦ by
      rw [hstepT, hstepT, hstepT, ih, partialT_add_apply (hu.deriv3 0 0 k) (hv.deriv3 0 0 k)]
  have hy : ∀ k, deriv3 0 k nt (fun x y t ↦ u x y t + v x y t) =
      fun x y t ↦ deriv3 0 k nt u x y t + deriv3 0 k nt v x y t :=
    Nat.rec (ht nt) fun k ih ↦ ext3 fun _ _ _ ↦ by
      rw [hstepY, hstepY, hstepY, ih, partialY_add_apply (hu.deriv3 0 k nt) (hv.deriv3 0 k nt)]
  exact Nat.rec (hy ny) (fun k ih ↦ ext3 fun _ _ _ ↦ by
    rw [← partialX_deriv3, ih, partialX_add_apply (hu.deriv3 k ny nt) (hv.deriv3 k ny nt),
      partialX_deriv3, partialX_deriv3]) nx

/-! ### Zeroth-Order Wave Operator and First-Order Perturbation Ansatz -/

/-- Anisotropic zeroth-order linear wave operator `u_{xx} + (γ / β) u_{yy} - u_{tt}`. -/
noncomputable def appBWaveOp (β γ : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv3 2 0 0 u x y t + (γ / β) * deriv3 0 2 0 u x y t - deriv3 0 0 2 u x y t
theorem appBWaveOp_def (β γ : ℝ) (u : ℝ → ℝ → ℝ → ℝ) :
    appBWaveOp β γ u = fun x y t ↦
      deriv3 2 0 0 u x y t + (γ / β) * deriv3 0 2 0 u x y t - deriv3 0 0 2 u x y t := by rfl
@[simp, grind =] theorem appBWaveOp_apply (β γ : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBWaveOp β γ u x y t =
      deriv3 2 0 0 u x y t + (γ / β) * deriv3 0 2 0 u x y t - deriv3 0 0 2 u x y t := by rfl

/-- Agreement between `appBWaveOp` and `case1ZerothWaveRes`. -/
theorem appBWaveOp_eq_case1ZerothWaveRes (β γ : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBWaveOp β γ u x y t = case1ZerothWaveRes β γ u x y t := by
  rw [appBWaveOp_apply, case1ZerothWaveRes_apply]

/-- Smoothness closure of `appBWaveOp` on `IsSmooth3` fields. -/
theorem IsSmooth3.appBWaveOp {u : ℝ → ℝ → ℝ → ℝ} (hu : IsSmooth3 u) (β γ : ℝ) :
    IsSmooth3 (appBWaveOp β γ u) := by
  rw [appBWaveOp_def]
  exact ((hu.deriv3 2 0 0).add ((hu.deriv3 0 2 0).const_mul (γ / β))).sub (hu.deriv3 0 0 2)

/-- Scale invariance of `appBWaveOp` along `γ = G * β` for `β ≠ 0`. -/
theorem appBWaveOp_scale_right {β : ℝ} (hβ : β ≠ 0) (G : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBWaveOp β (G * β) u x y t = appBWaveOp 1 G u x y t := by
  rw [appBWaveOp_apply, appBWaveOp_apply, mul_div_cancel_right₀ G hβ, div_one]

/-- Linearity of `appBWaveOp` under scalar multiplication and smooth addition. -/
theorem appBWaveOp_const_mul (β γ c : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBWaveOp β γ (fun x' y' t' ↦ c * u x' y' t') x y t = c * appBWaveOp β γ u x y t := by
  simp only [appBWaveOp_apply, deriv3_const_mul]; ring

theorem appBWaveOp_add {u v : ℝ → ℝ → ℝ → ℝ} (hu : IsSmooth3 u) (hv : IsSmooth3 v)
    (β γ x y t : ℝ) :
    appBWaveOp β γ (fun x' y' t' ↦ u x' y' t' + v x' y' t') x y t =
      appBWaveOp β γ u x y t + appBWaveOp β γ v x y t := by
  simp only [appBWaveOp_apply, deriv3_add hu hv]; ring

/-- First-order four-parameter perturbation ansatz `f0 + α a + β b + γ g + δ d`. -/
noncomputable def appBPerturbedF
    (α β γ δ : ℝ) (f0 a b g d : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  f0 x y t + α * a x y t + β * b x y t + γ * g x y t + δ * d x y t
theorem appBPerturbedF_def (α β γ δ : ℝ) (f0 a b g d : ℝ → ℝ → ℝ → ℝ) :
    appBPerturbedF α β γ δ f0 a b g d = fun x y t ↦
      f0 x y t + α * a x y t + β * b x y t + γ * g x y t + δ * d x y t := by rfl
@[simp, grind =] theorem appBPerturbedF_apply
    (α β γ δ : ℝ) (f0 a b g d : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBPerturbedF α β γ δ f0 a b g d x y t =
      f0 x y t + α * a x y t + β * b x y t + γ * g x y t + δ * d x y t := by rfl

/-- Smoothness closure of `appBPerturbedF` on `IsSmooth3` components. -/
theorem IsSmooth3.appBPerturbedF {f0 a b g d : ℝ → ℝ → ℝ → ℝ}
    (hf0 : IsSmooth3 f0) (ha : IsSmooth3 a) (hb : IsSmooth3 b)
    (hg : IsSmooth3 g) (hd : IsSmooth3 d) (α β γ δ : ℝ) :
    IsSmooth3 (appBPerturbedF α β γ δ f0 a b g d) := by
  rw [appBPerturbedF_def]
  exact (((hf0.add (ha.const_mul α)).add (hb.const_mul β)).add (hg.const_mul γ)).add
    (hd.const_mul δ)

/-- Iterated partial derivative expansion of `appBPerturbedF` on smooth components. -/
theorem deriv3_appBPerturbedF {f0 a b g d : ℝ → ℝ → ℝ → ℝ}
    (hf0 : IsSmooth3 f0) (ha : IsSmooth3 a) (hb : IsSmooth3 b)
    (hg : IsSmooth3 g) (hd : IsSmooth3 d) (α β γ δ : ℝ) (nx ny nt : ℕ) (x y t : ℝ) :
    deriv3 nx ny nt (appBPerturbedF α β γ δ f0 a b g d) x y t =
      deriv3 nx ny nt f0 x y t + α * deriv3 nx ny nt a x y t + β * deriv3 nx ny nt b x y t +
        γ * deriv3 nx ny nt g x y t + δ * deriv3 nx ny nt d x y t := by
  have hs1 := hf0.add (ha.const_mul α)
  have hs2 := hs1.add (hb.const_mul β)
  rw [appBPerturbedF_def, deriv3_add (hs2.add (hg.const_mul γ)) (hd.const_mul δ),
    deriv3_add hs2 (hg.const_mul γ), deriv3_add hs1 (hb.const_mul β),
    deriv3_add hf0 (ha.const_mul α)]
  simp only [deriv3_const_mul]

/-- Linearity of `appBWaveOp` across the perturbation ansatz `appBPerturbedF`. -/
theorem appBWaveOp_appBPerturbedF {f0 a b g d : ℝ → ℝ → ℝ → ℝ}
    (hf0 : IsSmooth3 f0) (ha : IsSmooth3 a) (hb : IsSmooth3 b)
    (hg : IsSmooth3 g) (hd : IsSmooth3 d) (α β γ δ x y t : ℝ) :
    appBWaveOp β γ (appBPerturbedF α β γ δ f0 a b g d) x y t =
      appBWaveOp β γ f0 x y t + α * appBWaveOp β γ a x y t + β * appBWaveOp β γ b x y t +
        γ * appBWaveOp β γ g x y t + δ * appBWaveOp β γ d x y t := by
  simp only [appBWaveOp_apply, deriv3_appBPerturbedF hf0 ha hb hg hd]; ring

/-! ### Inhomogeneous Wave Residuals and First-Order Linearized Wave Equation -/

/-- Nonlinear amplitude correction residual for `a(x, y, t)`. -/
noncomputable def appBAlphaRes (β γ : ℝ) (f0 a : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  appBWaveOp β γ a x y t -
    (2 * partialX f0 x y t * deriv3 1 0 1 f0 x y t + partialT f0 x y t * deriv3 2 0 0 f0 x y t +
      (γ / β) * (2 * partialY f0 x y t * deriv3 0 1 1 f0 x y t +
        partialT f0 x y t * deriv3 0 2 0 f0 x y t))
theorem appBAlphaRes_def (β γ : ℝ) (f0 a : ℝ → ℝ → ℝ → ℝ) :
    appBAlphaRes β γ f0 a = fun x y t ↦ appBWaveOp β γ a x y t -
      (2 * partialX f0 x y t * deriv3 1 0 1 f0 x y t + partialT f0 x y t * deriv3 2 0 0 f0 x y t +
        (γ / β) * (2 * partialY f0 x y t * deriv3 0 1 1 f0 x y t +
          partialT f0 x y t * deriv3 0 2 0 f0 x y t)) := by rfl
@[simp, grind =] theorem appBAlphaRes_apply (β γ : ℝ) (f0 a : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBAlphaRes β γ f0 a x y t = appBWaveOp β γ a x y t -
      (2 * partialX f0 x y t * deriv3 1 0 1 f0 x y t + partialT f0 x y t * deriv3 2 0 0 f0 x y t +
        (γ / β) * (2 * partialY f0 x y t * deriv3 0 1 1 f0 x y t +
          partialT f0 x y t * deriv3 0 2 0 f0 x y t)) := by rfl

/-- Longitudinal dispersion correction residual for `b(x, y, t)`. -/
noncomputable def appBBetaRes (β γ : ℝ) (f0 b : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  appBWaveOp β γ b x y t - (-(1 / 2) * deriv3 2 0 2 f0 x y t + (1 / 6) * deriv3 4 0 0 f0 x y t)
theorem appBBetaRes_def (β γ : ℝ) (f0 b : ℝ → ℝ → ℝ → ℝ) :
    appBBetaRes β γ f0 b = fun x y t ↦ appBWaveOp β γ b x y t -
      (-(1 / 2) * deriv3 2 0 2 f0 x y t + (1 / 6) * deriv3 4 0 0 f0 x y t) := by rfl
@[simp, grind =] theorem appBBetaRes_apply (β γ : ℝ) (f0 b : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBBetaRes β γ f0 b x y t = appBWaveOp β γ b x y t -
      (-(1 / 2) * deriv3 2 0 2 f0 x y t + (1 / 6) * deriv3 4 0 0 f0 x y t) := by rfl

/-- Exact transverse dispersion correction residual for `g(x, y, t)` retaining the `1 / 6` factor
from the fourth-order dispersive operator. -/
noncomputable def appBGammaExactRes (β γ : ℝ) (f0 g : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  appBWaveOp β γ g x y t -
    ((1 / 6) * (γ / β) * deriv3 0 4 0 f0 x y t - (1 / 2) * deriv3 0 2 2 f0 x y t +
      (1 / 3) * deriv3 2 2 0 f0 x y t)
theorem appBGammaExactRes_def (β γ : ℝ) (f0 g : ℝ → ℝ → ℝ → ℝ) :
    appBGammaExactRes β γ f0 g = fun x y t ↦ appBWaveOp β γ g x y t -
      ((1 / 6) * (γ / β) * deriv3 0 4 0 f0 x y t - (1 / 2) * deriv3 0 2 2 f0 x y t +
        (1 / 3) * deriv3 2 2 0 f0 x y t) := by rfl
@[simp, grind =] theorem appBGammaExactRes_apply
    (β γ : ℝ) (f0 g : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBGammaExactRes β γ f0 g x y t = appBWaveOp β γ g x y t -
      ((1 / 6) * (γ / β) * deriv3 0 4 0 f0 x y t - (1 / 2) * deriv3 0 2 2 f0 x y t +
        (1 / 3) * deriv3 2 2 0 f0 x y t) := by rfl

/-- Printed transverse dispersion correction residual for `g(x, y, t)` omitting the `1 / 6` factor
on `(γ / β) f0_{4y}` and `2 f0_{xxyy}`. -/
noncomputable def appBGammaPaperRes (β γ : ℝ) (f0 g : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  appBWaveOp β γ g x y t -
    ((γ / β) * deriv3 0 4 0 f0 x y t - (1 / 2) * deriv3 0 2 2 f0 x y t +
      2 * deriv3 2 2 0 f0 x y t)
theorem appBGammaPaperRes_def (β γ : ℝ) (f0 g : ℝ → ℝ → ℝ → ℝ) :
    appBGammaPaperRes β γ f0 g = fun x y t ↦ appBWaveOp β γ g x y t -
      ((γ / β) * deriv3 0 4 0 f0 x y t - (1 / 2) * deriv3 0 2 2 f0 x y t +
        2 * deriv3 2 2 0 f0 x y t) := by rfl
@[simp, grind =] theorem appBGammaPaperRes_apply
    (β γ : ℝ) (f0 g : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBGammaPaperRes β γ f0 g x y t = appBWaveOp β γ g x y t -
      ((γ / β) * deriv3 0 4 0 f0 x y t - (1 / 2) * deriv3 0 2 2 f0 x y t +
        2 * deriv3 2 2 0 f0 x y t) := by rfl

/-- Bottom-variation correction residual for `d(x, y, t)` over bathymetry `h(x, y)`. -/
noncomputable def appBDeltaRes
    (β γ : ℝ) (f0 d : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  appBWaveOp β γ d x y t -
    ((γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f0 x' y' t') x y t +
      partialX (fun x' y' t' ↦ h x' y' * partialX f0 x' y' t') x y t)
theorem appBDeltaRes_def (β γ : ℝ) (f0 d : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    appBDeltaRes β γ f0 d h = fun x y t ↦ appBWaveOp β γ d x y t -
      ((γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f0 x' y' t') x y t +
        partialX (fun x' y' t' ↦ h x' y' * partialX f0 x' y' t') x y t) := by rfl
@[simp, grind =] theorem appBDeltaRes_apply
    (β γ : ℝ) (f0 d : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBDeltaRes β γ f0 d h x y t = appBWaveOp β γ d x y t -
      ((γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f0 x' y' t') x y t +
        partialX (fun x' y' t' ↦ h x' y' * partialX f0 x' y' t') x y t) := by rfl

/-- Exact first-order linearized wave residual combining the zeroth-order wave operator and the
four exact inhomogeneous correction residuals. -/
noncomputable def appBLinearizedExactRes
    (α β γ δ : ℝ) (f0 a b g d : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  appBWaveOp β γ f0 x y t + α * appBAlphaRes β γ f0 a x y t + β * appBBetaRes β γ f0 b x y t +
    δ * appBDeltaRes β γ f0 d h x y t + γ * appBGammaExactRes β γ f0 g x y t
theorem appBLinearizedExactRes_def
    (α β γ δ : ℝ) (f0 a b g d : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    appBLinearizedExactRes α β γ δ f0 a b g d h = fun x y t ↦
      appBWaveOp β γ f0 x y t + α * appBAlphaRes β γ f0 a x y t + β * appBBetaRes β γ f0 b x y t +
        δ * appBDeltaRes β γ f0 d h x y t + γ * appBGammaExactRes β γ f0 g x y t := by rfl
@[simp, grind =] theorem appBLinearizedExactRes_apply
    (α β γ δ : ℝ) (f0 a b g d : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBLinearizedExactRes α β γ δ f0 a b g d h x y t =
      appBWaveOp β γ f0 x y t + α * appBAlphaRes β γ f0 a x y t + β * appBBetaRes β γ f0 b x y t +
        δ * appBDeltaRes β γ f0 d h x y t + γ * appBGammaExactRes β γ f0 g x y t := by rfl

/-- Printed first-order linearized wave residual using `appBGammaPaperRes`. -/
noncomputable def appBLinearizedPaperRes
    (α β γ δ : ℝ) (f0 a b g d : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  appBWaveOp β γ f0 x y t + α * appBAlphaRes β γ f0 a x y t + β * appBBetaRes β γ f0 b x y t +
    δ * appBDeltaRes β γ f0 d h x y t + γ * appBGammaPaperRes β γ f0 g x y t
theorem appBLinearizedPaperRes_def
    (α β γ δ : ℝ) (f0 a b g d : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    appBLinearizedPaperRes α β γ δ f0 a b g d h = fun x y t ↦
      appBWaveOp β γ f0 x y t + α * appBAlphaRes β γ f0 a x y t + β * appBBetaRes β γ f0 b x y t +
        δ * appBDeltaRes β γ f0 d h x y t + γ * appBGammaPaperRes β γ f0 g x y t := by rfl
@[simp, grind =] theorem appBLinearizedPaperRes_apply
    (α β γ δ : ℝ) (f0 a b g d : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBLinearizedPaperRes α β γ δ f0 a b g d h x y t =
      appBWaveOp β γ f0 x y t + α * appBAlphaRes β γ f0 a x y t + β * appBBetaRes β γ f0 b x y t +
        δ * appBDeltaRes β γ f0 d h x y t + γ * appBGammaPaperRes β γ f0 g x y t := by rfl

/-- Difference between exact and printed linearized residuals. -/
theorem appBLinearizedExactRes_sub_paper
    (α β γ δ : ℝ) (f0 a b g d : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBLinearizedExactRes α β γ δ f0 a b g d h x y t -
        appBLinearizedPaperRes α β γ δ f0 a b g d h x y t =
      γ * ((5 / 6) * (γ / β) * deriv3 0 4 0 f0 x y t + (5 / 3) * deriv3 2 2 0 f0 x y t) := by
  rw [appBLinearizedExactRes_apply, appBLinearizedPaperRes_apply,
    appBGammaExactRes_apply, appBGammaPaperRes_apply]; ring

/-- Scale invariance of the inhomogeneous first-order wave residuals along `γ = G * β` (`β ≠ 0`). -/
theorem appBAlphaRes_scale_right {β : ℝ} (hβ : β ≠ 0) (G : ℝ)
    (f0 a : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBAlphaRes β (G * β) f0 a x y t = appBAlphaRes 1 G f0 a x y t := by
  rw [appBAlphaRes_apply, appBAlphaRes_apply, appBWaveOp_scale_right hβ,
    mul_div_cancel_right₀ G hβ, div_one]

theorem appBBetaRes_scale_right {β : ℝ} (hβ : β ≠ 0) (G : ℝ)
    (f0 b : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBBetaRes β (G * β) f0 b x y t = appBBetaRes 1 G f0 b x y t := by
  rw [appBBetaRes_apply, appBBetaRes_apply, appBWaveOp_scale_right hβ]

theorem appBGammaExactRes_scale_right {β : ℝ} (hβ : β ≠ 0) (G : ℝ)
    (f0 g : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBGammaExactRes β (G * β) f0 g x y t = appBGammaExactRes 1 G f0 g x y t := by
  rw [appBGammaExactRes_apply, appBGammaExactRes_apply, appBWaveOp_scale_right hβ,
    mul_div_cancel_right₀ G hβ, div_one]

theorem appBGammaPaperRes_scale_right {β : ℝ} (hβ : β ≠ 0) (G : ℝ)
    (f0 g : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBGammaPaperRes β (G * β) f0 g x y t = appBGammaPaperRes 1 G f0 g x y t := by
  rw [appBGammaPaperRes_apply, appBGammaPaperRes_apply, appBWaveOp_scale_right hβ,
    mul_div_cancel_right₀ G hβ, div_one]

theorem appBDeltaRes_scale_right {β : ℝ} (hβ : β ≠ 0) (G : ℝ)
    (f0 d : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBDeltaRes β (G * β) f0 d h x y t = appBDeltaRes 1 G f0 d h x y t := by
  rw [appBDeltaRes_apply, appBDeltaRes_apply, appBWaveOp_scale_right hβ,
    mul_div_cancel_right₀ G hβ, div_one]

private noncomputable def appBFirstOrderCombo
    (A G D : ℝ) (a b g d : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  A * a x y t + b x y t + G * g x y t + D * d x y t
private lemma isSmooth3_appBFirstOrderCombo {a b g d : ℝ → ℝ → ℝ → ℝ}
    (ha : IsSmooth3 a) (hb : IsSmooth3 b) (hg : IsSmooth3 g) (hd : IsSmooth3 d) (A G D : ℝ) :
    IsSmooth3 (appBFirstOrderCombo A G D a b g d) :=
  (((ha.const_mul A).add hb).add (hg.const_mul G)).add (hd.const_mul D)
private lemma appBPerturbedF_ray_eq (A β G D : ℝ) (f0 a b g d : ℝ → ℝ → ℝ → ℝ) :
    appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d =
      fun x y t ↦ f0 x y t + β * appBFirstOrderCombo A G D a b g d x y t :=
  ext3 fun _ _ _ ↦ by simp only [appBFirstOrderCombo, appBPerturbedF_apply]; ring
private lemma deriv3_appBFirstOrderCombo {a b g d : ℝ → ℝ → ℝ → ℝ}
    (ha : IsSmooth3 a) (hb : IsSmooth3 b) (hg : IsSmooth3 g) (hd : IsSmooth3 d)
    (A G D : ℝ) (nx ny nt : ℕ) (x y t : ℝ) :
    deriv3 nx ny nt (appBFirstOrderCombo A G D a b g d) x y t =
      A * deriv3 nx ny nt a x y t + deriv3 nx ny nt b x y t +
        G * deriv3 nx ny nt g x y t + D * deriv3 nx ny nt d x y t := by
  have hs1 := (ha.const_mul A).add hb
  change deriv3 nx ny nt (fun x' y' t' ↦
    A * a x' y' t' + b x' y' t' + G * g x' y' t' + D * d x' y' t') x y t = _
  rw [deriv3_add (hs1.add (hg.const_mul G)) (hd.const_mul D), deriv3_add hs1 (hg.const_mul G),
    deriv3_add (ha.const_mul A) hb]
  simp only [deriv3_const_mul]

/-- Substituting the perturbation ansatz `appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d`
into `case1WaveRawRes` yields `appBLinearizedExactRes` up to `O(β ^ 2)` on `𝓝[>] (0 : ℝ)`. -/
theorem case1WaveRawRes_appBPerturbedF_isBigO
    {f0 a b g d : ℝ → ℝ → ℝ → ℝ} (hf0 : IsSmooth3 f0) (ha : IsSmooth3 a) (hb : IsSmooth3 b)
    (hg : IsSmooth3 g) (hd : IsSmooth3 d) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (A G D x y t : ℝ) :
    (fun β ↦ case1WaveRawRes (A * β) β (G * β) (D * β)
          (appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d) h x y t -
        appBLinearizedExactRes (A * β) β (G * β) (D * β) f0 a b g d h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) := by
  set u1 := appBFirstOrderCombo A G D a b g d
  have hu1 : IsSmooth3 u1 := isSmooth3_appBFirstOrderCombo ha hb hg hd A G D
  set L0 := deriv3 2 0 0 f0 x y t + G * deriv3 0 2 0 f0 x y t
  set L1 := deriv3 2 0 0 u1 x y t + G * deriv3 0 2 0 u1 x y t
  set Q : ℝ → ℝ := fun β ↦
    -A * (partialT f0 x y t * L1 + partialT u1 x y t * (L0 + β * L1) +
        2 * partialX f0 x y t * deriv3 1 0 1 u1 x y t +
        2 * partialX u1 x y t * (deriv3 1 0 1 f0 x y t + β * deriv3 1 0 1 u1 x y t) +
        2 * G * partialY f0 x y t * deriv3 0 1 1 u1 x y t +
        2 * G * partialY u1 x y t * (deriv3 0 1 1 f0 x y t + β * deriv3 0 1 1 u1 x y t)) -
      ((1 / 6) * (deriv3 4 0 0 u1 x y t + 2 * G * deriv3 2 2 0 u1 x y t +
          G ^ 2 * deriv3 0 4 0 u1 x y t) -
        (1 / 2) * (deriv3 2 0 2 u1 x y t + G * deriv3 0 2 2 u1 x y t)) -
      D * (partialX (fun x' y' t' ↦ h x' y' * partialX u1 x' y' t') x y t +
        G * partialY (fun x' y' t' ↦ h x' y' * partialY u1 x' y' t') x y t)
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := Q) (by fun_prop) fun β hβ ↦ ?_
  have hβ0 : β ≠ 0 := hβ.ne'
  have hf := hf0.appBPerturbedF ha hb hg hd (A * β) β (G * β) (D * β)
  have hbx : (fun x' y' t' ↦
      h x' y' * partialX (appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d) x' y' t') =
      fun x' y' t' ↦ liftBathymetry h x' y' t' * partialX f0 x' y' t' +
        β * (liftBathymetry h x' y' t' * partialX u1 x' y' t') := ext3 fun _ _ _ ↦ by
    rw [appBPerturbedF_ray_eq, partialX_add_apply hf0 (hu1.const_mul β),
      partialX_const_mul_apply, liftBathymetry_apply]; ring
  have hby : (fun x' y' t' ↦
      h x' y' * partialY (appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d) x' y' t') =
      fun x' y' t' ↦ liftBathymetry h x' y' t' * partialY f0 x' y' t' +
        β * (liftBathymetry h x' y' t' * partialY u1 x' y' t') := ext3 fun _ _ _ ↦ by
    rw [appBPerturbedF_ray_eq, partialY_add_apply hf0 (hu1.const_mul β),
      partialY_const_mul_apply, liftBathymetry_apply]; ring
  have hray : appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d =
      fun x' y' t' ↦ f0 x' y' t' + β * u1 x' y' t' :=
    appBPerturbedF_ray_eq A β G D f0 a b g d
  have hu1_wave : deriv3 2 0 0 u1 x y t + G * deriv3 0 2 0 u1 x y t - deriv3 0 0 2 u1 x y t =
      A * appBWaveOp 1 G a x y t + appBWaveOp 1 G b x y t +
        G * appBWaveOp 1 G g x y t + D * appBWaveOp 1 G d x y t := by
    simp only [u1, deriv3_appBFirstOrderCombo ha hb hg hd, appBWaveOp_apply, div_one]; ring
  rw [case1WaveRawRes_apply, partialT_gradSq_eq hf, hbx, hby,
    partialX_add_apply (hh.liftBathymetry.mul hf0.partialX)
      ((hh.liftBathymetry.mul hu1.partialX).const_mul β), partialX_const_mul_apply,
    partialY_add_apply (hh.liftBathymetry.mul hf0.partialY)
      ((hh.liftBathymetry.mul hu1.partialY).const_mul β), partialY_const_mul_apply,
    appBLinearizedExactRes_apply, appBAlphaRes_scale_right hβ0, appBBetaRes_scale_right hβ0,
    appBGammaExactRes_scale_right hβ0, appBDeltaRes_scale_right hβ0, appBWaveOp_scale_right hβ0,
    appBAlphaRes_apply, appBBetaRes_apply, appBGammaExactRes_apply, appBDeltaRes_apply,
    appBWaveOp_apply]
  simp only [hray, liftBathymetry_apply, div_one, mul_div_cancel_right₀ G hβ0,
    partialX_add_apply hf0 (hu1.const_mul β), partialY_add_apply hf0 (hu1.const_mul β),
    partialT_add_apply hf0 (hu1.const_mul β), partialX_const_mul_apply,
    partialY_const_mul_apply, partialT_const_mul_apply,
    deriv3_add hf0 (hu1.const_mul β), deriv3_const_mul]
  dsimp only [Q, L0, L1]
  linear_combination β * hu1_wave

/-- When `f0` solves the zeroth-order wave equation `appBWaveOp 1 G f0 = 0`, substituting
`appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d` into `case1WaveEqRes` also yields
`appBLinearizedExactRes` up to `O(β ^ 2)` on `𝓝[>] (0 : ℝ)`. -/
theorem case1WaveEqRes_appBPerturbedF_isBigO
    {f0 a b g d : ℝ → ℝ → ℝ → ℝ} (hf0 : IsSmooth3 f0) (ha : IsSmooth3 a) (hb : IsSmooth3 b)
    (hg : IsSmooth3 g) (hd : IsSmooth3 d) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    {G : ℝ} (h0 : ∀ x' y' t', appBWaveOp 1 G f0 x' y' t' = 0) (A D x y t : ℝ) :
    (fun β ↦ case1WaveEqRes (A * β) β (G * β) (D * β)
          (appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d) h x y t -
        appBLinearizedExactRes (A * β) β (G * β) (D * β) f0 a b g d h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) := by
  set u1 := appBFirstOrderCombo A G D a b g d
  have hu1 : IsSmooth3 u1 := isSmooth3_appBFirstOrderCombo ha hb hg hd A G D
  have hdiff : (fun β ↦ case1WaveRawRes (A * β) β (G * β) (D * β)
        (appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d) h x y t -
      case1WaveEqRes (A * β) β (G * β) (D * β)
        (appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) := by
    refine isBigO_pow_nhdsGT_of_eq_mul
      (Q := fun _ ↦ -(1 / 2) * (deriv3 2 0 0 (appBWaveOp 1 G u1) x y t +
        G * deriv3 0 2 0 (appBWaveOp 1 G u1) x y t))
      continuousAt_const fun β hβ ↦ ?_
    have hβ0 : β ≠ 0 := hβ.ne'
    have hf := hf0.appBPerturbedF ha hb hg hd (A * β) β (G * β) (D * β)
    have hzw : case1ZerothWaveRes β (G * β)
        (appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d) =
        fun x' y' t' ↦ β * appBWaveOp 1 G u1 x' y' t' := ext3 fun x' y' t' ↦ by
      rw [← appBWaveOp_eq_case1ZerothWaveRes, appBWaveOp_scale_right hβ0, appBPerturbedF_ray_eq,
        appBWaveOp_add hf0 (hu1.const_mul β), appBWaveOp_const_mul, h0 x' y' t', zero_add]
    rw [case1WaveRawRes_sub_case1WaveEqRes _ _ _ _ hf, hzw, deriv3_const_mul, deriv3_const_mul,
      mul_div_cancel_right₀ G hβ0]
    ring
  simpa only [sub_sub_sub_cancel_left] using
    (case1WaveRawRes_appBPerturbedF_isBigO hf0 ha hb hg hd hh A G D x y t).sub hdiff

/-! ### Parameter-Arbitrariness Decoupling, Flat-Bottom Case, and Reconstruction -/

/-- Forward sufficiency: if `f0` solves the zeroth-order wave equation and `(a, b, g, d)` solve
the four exact inhomogeneous wave equations, `appBLinearizedExactRes` vanishes identically. -/
theorem appBLinearizedExactRes_eq_zero_of_inhomogeneous
    {α β γ δ : ℝ} {f0 a b g d : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ} {x y t : ℝ}
    (h0 : appBWaveOp β γ f0 x y t = 0) (ha : appBAlphaRes β γ f0 a x y t = 0)
    (hb : appBBetaRes β γ f0 b x y t = 0) (hg : appBGammaExactRes β γ f0 g x y t = 0)
    (hd : appBDeltaRes β γ f0 d h x y t = 0) :
    appBLinearizedExactRes α β γ δ f0 a b g d h x y t = 0 := by
  rw [appBLinearizedExactRes_apply, h0, ha, hb, hg, hd]; ring

private lemma linear_four_weights_eq_zero_iff {r0 ra rb rg rd : ℝ} (h0 : r0 = 0) :
    (∀ A B C D : ℝ, r0 + A * ra + B * rb + D * rd + C * rg = 0) ↔
      ra = 0 ∧ rb = 0 ∧ rg = 0 ∧ rd = 0 := by
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := hall 1 0 0 0; linarith
    · have h1 := hall 0 1 0 0; linarith
    · have h1 := hall 0 0 1 0; linarith
    · have h1 := hall 0 0 0 1; linarith
  · rintro ⟨rfl, rfl, rfl, rfl⟩ A B C D; rw [h0]; ring

/-- Four-parameter arbitrariness equivalence at fixed anisotropy `G`: when `f0` solves the
zeroth-order wave equation, vanishing of the linear combination across arbitrary first-order
weights `(A, B, C, D)` is equivalent to individual satisfaction of all four inhomogeneous wave
equations. -/
theorem appBLinearizedExactRes_forall_weights_iff
    {G : ℝ} {f0 a b g d : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ} {x y t : ℝ}
    (h0 : appBWaveOp 1 G f0 x y t = 0) :
    (∀ A B C D : ℝ,
      appBWaveOp 1 G f0 x y t + A * appBAlphaRes 1 G f0 a x y t +
        B * appBBetaRes 1 G f0 b x y t + D * appBDeltaRes 1 G f0 d h x y t +
        C * appBGammaExactRes 1 G f0 g x y t = 0) ↔
      appBAlphaRes 1 G f0 a x y t = 0 ∧ appBBetaRes 1 G f0 b x y t = 0 ∧
        appBGammaExactRes 1 G f0 g x y t = 0 ∧ appBDeltaRes 1 G f0 d h x y t = 0 :=
  linear_four_weights_eq_zero_iff h0

/-- Analogous four-weight arbitrariness equivalence for the printed residual. -/
theorem appBLinearizedPaperRes_forall_weights_iff
    {G : ℝ} {f0 a b g d : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ} {x y t : ℝ}
    (h0 : appBWaveOp 1 G f0 x y t = 0) :
    (∀ A B C D : ℝ,
      appBWaveOp 1 G f0 x y t + A * appBAlphaRes 1 G f0 a x y t +
        B * appBBetaRes 1 G f0 b x y t + D * appBDeltaRes 1 G f0 d h x y t +
        C * appBGammaPaperRes 1 G f0 g x y t = 0) ↔
      appBAlphaRes 1 G f0 a x y t = 0 ∧ appBBetaRes 1 G f0 b x y t = 0 ∧
        appBGammaPaperRes 1 G f0 g x y t = 0 ∧ appBDeltaRes 1 G f0 d h x y t = 0 :=
  linear_four_weights_eq_zero_iff h0

/-- Proportional-scaling ray equivalence (`α = A * β`, `γ = G * β`, `δ = D * β`, `β ≠ 0`): varying
`(A, D)` at fixed anisotropy `G` decouples `appBAlphaRes = 0`,
`appBBetaRes + G * appBGammaExactRes = 0`, and `appBDeltaRes = 0`. -/
theorem appBLinearizedExactRes_ray_iff
    {β G : ℝ} (hβ : β ≠ 0) {f0 a b g d : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ} {x y t : ℝ}
    (h0 : appBWaveOp β (G * β) f0 x y t = 0) :
    (∀ A D : ℝ, appBLinearizedExactRes (A * β) β (G * β) (D * β) f0 a b g d h x y t = 0) ↔
      appBAlphaRes β (G * β) f0 a x y t = 0 ∧
        appBBetaRes β (G * β) f0 b x y t + G * appBGammaExactRes β (G * β) f0 g x y t = 0 ∧
        appBDeltaRes β (G * β) f0 d h x y t = 0 := by
  constructor
  · intro hall
    have h00 := hall 0 0; have h10 := hall 1 0; have h01 := hall 0 1
    rw [appBLinearizedExactRes_apply, h0] at h00 h10 h01
    have hbg : appBBetaRes β (G * β) f0 b x y t +
        G * appBGammaExactRes β (G * β) f0 g x y t = 0 := mul_left_cancel₀ hβ (by linarith)
    refine ⟨mul_left_cancel₀ hβ ?_, hbg, mul_left_cancel₀ hβ ?_⟩ <;> linarith
  · rintro ⟨ha, hbg, hd⟩ A D
    rw [appBLinearizedExactRes_apply, h0, ha, hd]
    calc 0 + A * β * 0 + β * appBBetaRes β (G * β) f0 b x y t + D * β * 0 +
          G * β * appBGammaExactRes β (G * β) f0 g x y t
        = β * (appBBetaRes β (G * β) f0 b x y t +
            G * appBGammaExactRes β (G * β) f0 g x y t) := by ring
      _ = 0 := by rw [hbg, mul_zero]

/-- Flat-bottom specialization (`δ = 0`): the bottom-correction equation `appBDeltaRes` and the
fields `d` and `h` drop out of `appBPerturbedF`, `appBLinearizedExactRes`, and
`appBLinearizedPaperRes`. -/
theorem appBPerturbedF_flat_bottom
    (α β γ : ℝ) (f0 a b g d : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBPerturbedF α β γ 0 f0 a b g d x y t =
      f0 x y t + α * a x y t + β * b x y t + γ * g x y t := by rw [appBPerturbedF_apply]; ring

theorem appBLinearizedExactRes_flat_bottom
    (α β γ : ℝ) (f0 a b g d : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBLinearizedExactRes α β γ 0 f0 a b g d h x y t =
      appBWaveOp β γ f0 x y t + α * appBAlphaRes β γ f0 a x y t +
        β * appBBetaRes β γ f0 b x y t + γ * appBGammaExactRes β γ f0 g x y t := by
  rw [appBLinearizedExactRes_apply]; ring

theorem appBLinearizedPaperRes_flat_bottom
    (α β γ : ℝ) (f0 a b g d : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    appBLinearizedPaperRes α β γ 0 f0 a b g d h x y t =
      appBWaveOp β γ f0 x y t + α * appBAlphaRes β γ f0 a x y t +
        β * appBBetaRes β γ f0 b x y t + γ * appBGammaPaperRes β γ f0 g x y t := by
  rw [appBLinearizedPaperRes_apply]; ring

/-! ### Euler Velocity-Potential and Surface-Elevation Reconstruction -/

private noncomputable def vpTerm (β G D : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    Fin 4 → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0 => zPowMul 0 u
  | 1 => zPowMul 2 (fun x y t ↦ -(1 / 2) * β * (deriv3 2 0 0 u x y t + G * deriv3 0 2 0 u x y t))
  | 2 => zPowMul 4 (fun x y t ↦ (1 / 24) * β ^ 2 *
      (deriv3 4 0 0 u x y t + 2 * G * deriv3 2 2 0 u x y t + G ^ 2 * deriv3 0 4 0 u x y t))
  | 3 => zPowMul 1 (case1BottomF β G D u h)

private lemma isSmooth4_vpTerm {u : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hu : IsSmooth3 u) (hh : IsSmooth2 h) (β G D : ℝ) (i : Fin 4) :
    IsSmooth4 (vpTerm β G D u h i) := by
  fin_cases i
  · exact hu.zPowMul 0
  · exact (((hu.deriv3 2 0 0).add ((hu.deriv3 0 2 0).const_mul G)).const_mul
      (-(1 / 2) * β)).zPowMul 2
  · exact ((((hu.deriv3 4 0 0).add ((hu.deriv3 2 2 0).const_mul (2 * G))).add
      ((hu.deriv3 0 4 0).const_mul (G ^ 2))).const_mul ((1 / 24) * β ^ 2)).zPowMul 4
  · exact (hu.case1BottomF hh β G D).zPowMul 1

private lemma case1VelocityPotential_eq_sum_vpTerm
    (β G D : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case1VelocityPotential β G D u h = fun x y z t ↦ ∑ i : Fin 4, vpTerm β G D u h i x y z t :=
  ext4 fun _ _ _ _ ↦ by
    rw [Fin.sum_univ_four, case1VelocityPotential_apply]; simp only [vpTerm, zPowMul_apply]; ring

private lemma case1BottomF_linear_add {u v : ℝ → ℝ → ℝ → ℝ}
    (hu : IsSmooth3 u) (hv : IsSmooth3 v) (h : ℝ → ℝ → ℝ) (β G D c : ℝ) :
    case1BottomF β G D (fun x y t ↦ u x y t + c * v x y t) h =
      fun x y t ↦ case1BottomF β G D u h x y t + c * case1BottomF β G D v h x y t :=
  ext3 fun _ _ _ ↦ by
    simp only [case1BottomF_apply, partialX_add_apply hu (hv.const_mul c),
      partialY_add_apply hu (hv.const_mul c), partialX_const_mul_apply, partialY_const_mul_apply,
      deriv3_add hu (hv.const_mul c), deriv3_const_mul]; ring

private lemma case1VelocityPotential_linear_add {u v : ℝ → ℝ → ℝ → ℝ}
    (hu : IsSmooth3 u) (hv : IsSmooth3 v) (h : ℝ → ℝ → ℝ) (β G D c : ℝ) :
    case1VelocityPotential β G D (fun x y t ↦ u x y t + c * v x y t) h = fun x y z t ↦
      case1VelocityPotential β G D u h x y z t + c * case1VelocityPotential β G D v h x y z t :=
  ext4 fun _ _ _ _ ↦ by
    simp only [case1VelocityPotential_apply, case1BottomF_linear_add hu hv,
      deriv3_add hu (hv.const_mul c), deriv3_const_mul]; ring

private lemma partial4_vp_eval {u : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hu : IsSmooth3 u) (hh : IsSmooth2 h) (β G D x y z t : ℝ) :
    partial4X (case1VelocityPotential β G D u h) x y z t =
      partialX u x y t - (1 / 2) * β * z ^ 2 * (deriv3 3 0 0 u x y t + G * deriv3 1 2 0 u x y t) +
        (1 / 24) * β ^ 2 * z ^ 4 * (deriv3 5 0 0 u x y t + 2 * G * deriv3 3 2 0 u x y t +
          G ^ 2 * deriv3 1 4 0 u x y t) +
        β ^ 2 * z * partialX (case1BottomF 1 G D u h) x y t ∧
    partial4Y (case1VelocityPotential β G D u h) x y z t =
      partialY u x y t - (1 / 2) * β * z ^ 2 * (deriv3 2 1 0 u x y t + G * deriv3 0 3 0 u x y t) +
        (1 / 24) * β ^ 2 * z ^ 4 * (deriv3 4 1 0 u x y t + 2 * G * deriv3 2 3 0 u x y t +
          G ^ 2 * deriv3 0 5 0 u x y t) +
        β ^ 2 * z * partialY (case1BottomF 1 G D u h) x y t ∧
    partial4Z (case1VelocityPotential β G D u h) x y z t =
      -β * z * (deriv3 2 0 0 u x y t + G * deriv3 0 2 0 u x y t) +
        (1 / 6) * β ^ 2 * z ^ 3 * (deriv3 4 0 0 u x y t + 2 * G * deriv3 2 2 0 u x y t +
          G ^ 2 * deriv3 0 4 0 u x y t) +
        β ^ 2 * case1BottomF 1 G D u h x y t ∧
    partial4T (case1VelocityPotential β G D u h) x y z t =
      partialT u x y t - (1 / 2) * β * z ^ 2 * (deriv3 2 0 1 u x y t + G * deriv3 0 2 1 u x y t) +
        (1 / 24) * β ^ 2 * z ^ 4 * (deriv3 4 0 1 u x y t + 2 * G * deriv3 2 2 1 u x y t +
          G ^ 2 * deriv3 0 4 1 u x y t) +
        β ^ 2 * z * partialT (case1BottomF 1 G D u h) x y t := by
  have hsm : ∀ i ∈ Finset.univ, IsSmooth4 (vpTerm β G D u h i) :=
    fun i _ ↦ isSmooth4_vpTerm hu hh β G D i
  have hFscale : case1BottomF β G D u h = fun x' y' t' ↦ β ^ 2 * case1BottomF 1 G D u h x' y' t' :=
    ext3 fun _ _ _ ↦ by simp only [case1BottomF_apply]; ring
  have hs21 := hu.deriv3 2 0 0; have hs02 := (hu.deriv3 0 2 0).const_mul G
  have hs41 := hu.deriv3 4 0 0; have hs22 := (hu.deriv3 2 2 0).const_mul (2 * G)
  have hs04 := (hu.deriv3 0 4 0).const_mul (G ^ 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [case1VelocityPotential_eq_sum_vpTerm, partial4X_finset_sum_apply Finset.univ hsm,
      Fin.sum_univ_four]
    simp only [vpTerm, partial4X_zPowMul, zPowMul_apply, partialX_const_mul_apply,
      partialX_add_apply hs21 hs02, partialX_add_apply (hs41.add hs22) hs04,
      partialX_add_apply hs41 hs22, partialX_deriv3, hFscale]; ring
  · rw [case1VelocityPotential_eq_sum_vpTerm, partial4Y_finset_sum_apply Finset.univ hsm,
      Fin.sum_univ_four]
    simp only [vpTerm, partial4Y_zPowMul, zPowMul_apply, partialY_const_mul_apply,
      partialY_add_apply hs21 hs02, partialY_add_apply (hs41.add hs22) hs04,
      partialY_add_apply hs41 hs22, partialY_deriv3 hu, hFscale]; ring
  · rw [case1VelocityPotential_eq_sum_vpTerm, partial4Z_finset_sum_apply Finset.univ hsm,
      Fin.sum_univ_four]
    simp only [vpTerm, partial4Z_zPowMul, zPowMul_apply, hFscale]; norm_num; ring
  · rw [case1VelocityPotential_eq_sum_vpTerm, partial4T_finset_sum_apply Finset.univ hsm,
      Fin.sum_univ_four]
    simp only [vpTerm, partial4T_zPowMul, zPowMul_apply, partialT_const_mul_apply,
      partialT_add_apply hs21 hs02, partialT_add_apply (hs41.add hs22) hs04,
      partialT_add_apply hs41 hs22, partialT_deriv3 hu, hFscale]; ring

private noncomputable def surfCorr (A G : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  -(1 / 2) * A * (partialX u x y t ^ 2 + G * partialY u x y t ^ 2) +
    (1 / 2) * (deriv3 2 0 1 u x y t + G * deriv3 0 2 1 u x y t)
private lemma isSmooth3_surfCorr {u : ℝ → ℝ → ℝ → ℝ} (hu : IsSmooth3 u) (A G : ℝ) :
    IsSmooth3 (surfCorr A G u) :=
  ((((hu.partialX.pow 2).add ((hu.partialY.pow 2).const_mul G)).const_mul (-(1 / 2) * A)).add
    (((hu.deriv3 2 0 1).add ((hu.deriv3 0 2 1).const_mul G)).const_mul (1 / 2)))

private lemma partial_surfCorr_eval {u : ℝ → ℝ → ℝ → ℝ} (hu : IsSmooth3 u) (A G x y t : ℝ) :
    partialX (surfCorr A G u) x y t =
      -(1 / 2) * A * (2 * deriv3 1 0 0 u x y t * deriv3 2 0 0 u x y t +
          G * (2 * deriv3 0 1 0 u x y t * deriv3 1 1 0 u x y t)) +
        (1 / 2) * (deriv3 3 0 1 u x y t + G * deriv3 1 2 1 u x y t) ∧
    partialY (surfCorr A G u) x y t =
      -(1 / 2) * A * (2 * deriv3 1 0 0 u x y t * deriv3 1 1 0 u x y t +
          G * (2 * deriv3 0 1 0 u x y t * deriv3 0 2 0 u x y t)) +
        (1 / 2) * (deriv3 2 1 1 u x y t + G * deriv3 0 3 1 u x y t) := by
  have ha1 := (hu.partialX.pow 2).add ((hu.partialY.pow 2).const_mul G)
  have ha2 := (hu.deriv3 2 0 1).add ((hu.deriv3 0 2 1).const_mul G)
  have hxy : partialX (partialY u) = deriv3 1 1 0 u := by rw [deriv3_def]; rfl
  refine ⟨?_, ?_⟩
  · change partialX (fun x' y' t' ↦
      -(1 / 2) * A * (partialX u x' y' t' ^ 2 + G * partialY u x' y' t' ^ 2) +
        (1 / 2) * (deriv3 2 0 1 u x' y' t' + G * deriv3 0 2 1 u x' y' t')) x y t = _
    rw [partialX_add_apply (ha1.const_mul (-(1 / 2) * A)) (ha2.const_mul (1 / 2)),
      partialX_const_mul_apply, partialX_const_mul_apply,
      partialX_add_apply (hu.partialX.pow 2) ((hu.partialY.pow 2).const_mul G),
      partialX_const_mul_apply, partialX_sq_apply hu.partialX, partialX_sq_apply hu.partialY,
      partialX_add_apply (hu.deriv3 2 0 1) ((hu.deriv3 0 2 1).const_mul G),
      partialX_const_mul_apply, partialX_deriv3, partialX_deriv3,
      ← deriv3_two_zero_zero, hxy, ← deriv3_one_zero_zero, ← deriv3_zero_one_zero]
  · change partialY (fun x' y' t' ↦
      -(1 / 2) * A * (partialX u x' y' t' ^ 2 + G * partialY u x' y' t' ^ 2) +
        (1 / 2) * (deriv3 2 0 1 u x' y' t' + G * deriv3 0 2 1 u x' y' t')) x y t = _
    rw [partialY_add_apply (ha1.const_mul (-(1 / 2) * A)) (ha2.const_mul (1 / 2)),
      partialY_const_mul_apply, partialY_const_mul_apply,
      partialY_add_apply (hu.partialX.pow 2) ((hu.partialY.pow 2).const_mul G),
      partialY_const_mul_apply, partialY_sq_apply hu.partialX, partialY_sq_apply hu.partialY,
      partialY_add_apply (hu.deriv3 2 0 1) ((hu.deriv3 0 2 1).const_mul G),
      partialY_const_mul_apply, partialY_deriv3 hu, partialY_deriv3 hu,
      ← deriv3_zero_two_zero, ← partialX_partialY_comm hu, hxy,
      ← deriv3_one_zero_zero, ← deriv3_zero_one_zero]

private lemma partial_bathy_grad_eval {u : ℝ → ℝ → ℝ → ℝ} (hu : IsSmooth3 u)
    {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (x y t : ℝ) :
    partialX (fun x' y' t' ↦ h x' y' * partialX u x' y' t') x y t =
      partial2X h x y * deriv3 1 0 0 u x y t + h x y * deriv3 2 0 0 u x y t ∧
    partialY (fun x' y' t' ↦ h x' y' * partialY u x' y' t') x y t =
      partial2Y h x y * deriv3 0 1 0 u x y t + h x y * deriv3 0 2 0 u x y t := by
  refine ⟨?_, ?_⟩
  · change partialX (fun x' y' t' ↦ liftBathymetry h x' y' t' * partialX u x' y' t') x y t = _
    rw [partialX_mul_apply hh.liftBathymetry hu.partialX, partialX_liftBathymetry,
      liftBathymetry_apply, liftBathymetry_apply, ← deriv3_two_zero_zero, ← deriv3_one_zero_zero]
  · change partialY (fun x' y' t' ↦ liftBathymetry h x' y' t' * partialY u x' y' t') x y t = _
    rw [partialY_mul_apply hh.liftBathymetry hu.partialY, partialY_liftBathymetry,
      liftBathymetry_apply, liftBathymetry_apply, ← deriv3_zero_two_zero, ← deriv3_zero_one_zero]

private noncomputable def rayField (f0 u1 : ℝ → ℝ → ℝ → ℝ) (β x y t : ℝ) : ℝ :=
  f0 x y t + β * u1 x y t
private lemma isSmooth3_rayField {f0 u1 : ℝ → ℝ → ℝ → ℝ} (hf0 : IsSmooth3 f0) (hu1 : IsSmooth3 u1)
    (β : ℝ) : IsSmooth3 (rayField f0 u1 β) := hf0.add (hu1.const_mul β)
private noncomputable def rayDeriv (f0 u1 : ℝ → ℝ → ℝ → ℝ) (nx ny nt : ℕ) (x y t β : ℝ) : ℝ :=
  deriv3 nx ny nt f0 x y t + β * deriv3 nx ny nt u1 x y t
private lemma deriv3_rayField_eq {f0 u1 : ℝ → ℝ → ℝ → ℝ} (hf0 : IsSmooth3 f0) (hu1 : IsSmooth3 u1)
    (nx ny nt : ℕ) (x y t β : ℝ) :
    deriv3 nx ny nt (rayField f0 u1 β) x y t = rayDeriv f0 u1 nx ny nt x y t β := by
  change deriv3 nx ny nt (fun x' y' t' ↦ f0 x' y' t' + β * u1 x' y' t') x y t =
    deriv3 nx ny nt f0 x y t + β * deriv3 nx ny nt u1 x y t
  rw [deriv3_add hf0 (hu1.const_mul β), deriv3_const_mul]

private noncomputable def raySurfSx (f0 u1 : ℝ → ℝ → ℝ → ℝ) (A G x y t β : ℝ) : ℝ :=
  let df := fun nx ny nt ↦ rayDeriv f0 u1 nx ny nt x y t β;
  (-(1 / 2) * A * (2 * df 1 0 0 * df 2 0 0 + G * (2 * df 0 1 0 * df 1 1 0))) +
    (1 / 2) * (df 3 0 1 + G * df 1 2 1)
private noncomputable def raySurfSy (f0 u1 : ℝ → ℝ → ℝ → ℝ) (A G x y t β : ℝ) : ℝ :=
  let df := fun nx ny nt ↦ rayDeriv f0 u1 nx ny nt x y t β;
  (-(1 / 2) * A * (2 * df 1 0 0 * df 1 1 0 + G * (2 * df 0 1 0 * df 0 2 0))) +
    (1 / 2) * (df 2 1 1 + G * df 0 3 1)
private noncomputable def rayEtaPoly (f0 u1 : ℝ → ℝ → ℝ → ℝ) (A G x y t β : ℝ) : ℝ :=
  let df := fun nx ny nt ↦ rayDeriv f0 u1 nx ny nt x y t β;
  (-df 0 0 1) + β * (-(1 / 2) * A * (df 1 0 0 ^ 2 + G * df 0 1 0 ^ 2) +
    (1 / 2) * (df 2 0 1 + G * df 0 2 1))
private lemma continuousAt_rayEtaPoly (f0 u1 : ℝ → ℝ → ℝ → ℝ) (A G x y t : ℝ) :
    ContinuousAt (rayEtaPoly f0 u1 A G x y t) 0 := by
  change ContinuousAt (fun β ↦ rayEtaPoly f0 u1 A G x y t β) 0
  dsimp only [rayEtaPoly, rayDeriv]; fun_prop

private lemma case1SurfaceFromF_rayField_eq {f0 u1 : ℝ → ℝ → ℝ → ℝ}
    (hf0 : IsSmooth3 f0) (hu1 : IsSmooth3 u1) (A G x y t : ℝ) {β : ℝ} (hβ0 : β ≠ 0) :
    case1SurfaceFromF (A * β) β (G * β) (rayField f0 u1 β) x y t =
      rayEtaPoly f0 u1 A G x y t β := by
  rw [case1SurfaceFromF_apply, mul_div_cancel_right₀ G hβ0,
    ← deriv3_one_zero_zero, ← deriv3_zero_one_zero, ← deriv3_zero_zero_one]
  simp only [deriv3_rayField_eq hf0 hu1, rayEtaPoly]; ring

private lemma boussinesq1_ray_sub_waveRaw_isBigO
    {f0 u1 : ℝ → ℝ → ℝ → ℝ} (hf0 : IsSmooth3 f0) (hu1 : IsSmooth3 u1) (h : ℝ → ℝ → ℝ)
    (A G D x y t : ℝ) :
    let f : ℝ → ℝ → ℝ → ℝ → ℝ := rayField f0 u1
    let η : ℝ → ℝ → ℝ → ℝ → ℝ := fun β ↦ case1SurfaceFromF (A * β) β (G * β) (f β)
    (fun β ↦ case1Boussinesq1Res (A * β) β (G * β) (D * β) (f β) (η β) h x y t -
      case1WaveRawRes (A * β) β (G * β) (D * β) (f β) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) := by
  dsimp only
  let s0 (β : ℝ) : ℝ :=
    let df := fun nx ny nt ↦ rayDeriv f0 u1 nx ny nt x y t β;
    (-(1 / 2) * A * (df 1 0 0 ^ 2 + G * df 0 1 0 ^ 2)) + (1 / 2) * (df 2 0 1 + G * df 0 2 1)
  have hQ : ContinuousAt (fun β ↦
      let df := fun nx ny nt ↦ rayDeriv f0 u1 nx ny nt x y t β;
      A * (raySurfSx f0 u1 A G x y t β * df 1 0 0 + s0 β * df 2 0 0 +
        G * (raySurfSy f0 u1 A G x y t β * df 0 1 0 + s0 β * df 0 2 0))) 0 := by
    dsimp only [s0, raySurfSx, raySurfSy, rayDeriv]; fun_prop
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := _) hQ fun β hβ ↦ ?_
  have hβ0 : β ≠ 0 := hβ.ne'
  have hf_sm := isSmooth3_rayField hf0 hu1 β
  obtain ⟨hscx, hscy⟩ := partial_surfCorr_eval hf_sm A G x y t
  have hmx : (fun x' y' t' ↦
      (case1SurfaceFromF (A * β) β (G * β) (rayField f0 u1 β) x' y' t' +
        partialT (rayField f0 u1 β) x' y' t') * partialX (rayField f0 u1 β) x' y' t') =
      fun x' y' t' ↦ β * (surfCorr A G (rayField f0 u1 β) x' y' t' *
        partialX (rayField f0 u1 β) x' y' t') :=
    ext3 fun _ _ _ ↦ by
      rw [case1SurfaceFromF_apply, mul_div_cancel_right₀ G hβ0]; dsimp only [surfCorr]; ring
  have hmy : (fun x' y' t' ↦
      (case1SurfaceFromF (A * β) β (G * β) (rayField f0 u1 β) x' y' t' +
        partialT (rayField f0 u1 β) x' y' t') * partialY (rayField f0 u1 β) x' y' t') =
      fun x' y' t' ↦ β * (surfCorr A G (rayField f0 u1 β) x' y' t' *
        partialY (rayField f0 u1 β) x' y' t') :=
    ext3 fun _ _ _ ↦ by
      rw [case1SurfaceFromF_apply, mul_div_cancel_right₀ G hβ0]; dsimp only [surfCorr]; ring
  rw [case1Boussinesq1Res_case1SurfaceFromF_sub_waveRaw_eq _ _ _ _ hf_sm, hmx, hmy,
    partialX_const_mul_apply, partialY_const_mul_apply,
    partialX_mul_apply (isSmooth3_surfCorr hf_sm A G) hf_sm.partialX,
    partialY_mul_apply (isSmooth3_surfCorr hf_sm A G) hf_sm.partialY,
    ← deriv3_two_zero_zero, ← deriv3_zero_two_zero, hscx, hscy, mul_div_cancel_right₀ G hβ0]
  dsimp only [surfCorr, s0, raySurfSx, raySurfSy]
  simp only [← deriv3_one_zero_zero, ← deriv3_zero_one_zero, deriv3_rayField_eq hf0 hu1]
  ring

private noncomputable def rayZSurf (f0 u1 : ℝ → ℝ → ℝ → ℝ) (A G x y t β : ℝ) : ℝ :=
  1 + A * β * rayEtaPoly f0 u1 A G x y t β

private noncomputable def rayVpRx (f0 u1 : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ)
    (A G D x y t β : ℝ) : ℝ :=
  let df := fun nx ny nt ↦ rayDeriv f0 u1 nx ny nt x y t β;
  let zs := rayZSurf f0 u1 A G x y t β;
  (-(1 / 2) * zs ^ 2 * (df 3 0 0 + G * df 1 2 0)) +
    (1 / 24) * β * zs ^ 4 * (df 5 0 0 + 2 * G * df 3 2 0 + G ^ 2 * df 1 4 0) +
    β * zs * (partialX (case1BottomF 1 G D f0 h) x y t +
      β * partialX (case1BottomF 1 G D u1 h) x y t)

private noncomputable def rayVpRy (f0 u1 : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ)
    (A G D x y t β : ℝ) : ℝ :=
  let df := fun nx ny nt ↦ rayDeriv f0 u1 nx ny nt x y t β;
  let zs := rayZSurf f0 u1 A G x y t β;
  (-(1 / 2) * zs ^ 2 * (df 2 1 0 + G * df 0 3 0)) +
    (1 / 24) * β * zs ^ 4 * (df 4 1 0 + 2 * G * df 2 3 0 + G ^ 2 * df 0 5 0) +
    β * zs * (partialY (case1BottomF 1 G D f0 h) x y t +
      β * partialY (case1BottomF 1 G D u1 h) x y t)

private noncomputable def rayVpRz (f0 u1 : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ)
    (A G D x y t β : ℝ) : ℝ :=
  let df := fun nx ny nt ↦ rayDeriv f0 u1 nx ny nt x y t β;
  let zs := rayZSurf f0 u1 A G x y t β;
  (-zs * (df 2 0 0 + G * df 0 2 0)) +
    (1 / 6) * β * zs ^ 3 * (df 4 0 0 + 2 * G * df 2 2 0 + G ^ 2 * df 0 4 0) +
    β * (case1BottomF 1 G D f0 h x y t + β * case1BottomF 1 G D u1 h x y t)

private lemma continuousAt_rayVpParts (f0 u1 : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ)
    (A G D x y t : ℝ) :
    ContinuousAt (rayZSurf f0 u1 A G x y t) 0 ∧
    ContinuousAt (rayVpRx f0 u1 h A G D x y t) 0 ∧
    ContinuousAt (rayVpRy f0 u1 h A G D x y t) 0 ∧
    ContinuousAt (rayVpRz f0 u1 h A G D x y t) 0 := by
  have hz : ContinuousAt (rayZSurf f0 u1 A G x y t) 0 := by
    have := continuousAt_rayEtaPoly f0 u1 A G x y t
    change ContinuousAt (fun β ↦ rayZSurf f0 u1 A G x y t β) 0
    dsimp only [rayZSurf]; fun_prop
  refine ⟨hz, ?_, ?_, ?_⟩
  · change ContinuousAt (fun β ↦ rayVpRx f0 u1 h A G D x y t β) 0
    dsimp only [rayVpRx, rayDeriv]; fun_prop
  · change ContinuousAt (fun β ↦ rayVpRy f0 u1 h A G D x y t β) 0
    dsimp only [rayVpRy, rayDeriv]; fun_prop
  · change ContinuousAt (fun β ↦ rayVpRz f0 u1 h A G D x y t β) 0
    dsimp only [rayVpRz, rayDeriv]; fun_prop

private lemma ray_vp_surface_eval {f0 u1 : ℝ → ℝ → ℝ → ℝ} (hf0 : IsSmooth3 f0)
    (hu1 : IsSmooth3 u1) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (A G D x y t : ℝ) {β : ℝ} (hβ0 : β ≠ 0) :
    let f := rayField f0 u1 β
    let z := 1 + A * β * case1SurfaceFromF (A * β) β (G * β) f x y t
    let zs := rayZSurf f0 u1 A G x y t β
    let df := fun nx ny nt ↦ rayDeriv f0 u1 nx ny nt x y t β
    partial4X (case1VelocityPotential β G D f h) x y z t =
      df 1 0 0 + β * rayVpRx f0 u1 h A G D x y t β ∧
    partial4Y (case1VelocityPotential β G D f h) x y z t =
      df 0 1 0 + β * rayVpRy f0 u1 h A G D x y t β ∧
    partial4Z (case1VelocityPotential β G D f h) x y z t =
      β * rayVpRz f0 u1 h A G D x y t β ∧
    partial4T (case1VelocityPotential β G D f h) x y z t =
      df 0 0 1 - (1 / 2) * β * zs ^ 2 * (df 2 0 1 + G * df 0 2 1) +
        (1 / 24) * β ^ 2 * zs ^ 4 * (df 4 0 1 + 2 * G * df 2 2 1 + G ^ 2 * df 0 4 1) +
        β ^ 2 * zs * (partialT (case1BottomF 1 G D f0 h) x y t +
          β * partialT (case1BottomF 1 G D u1 h) x y t) := by
  dsimp only
  have hf := isSmooth3_rayField hf0 hu1 β
  have hbf0 := hf0.case1BottomF hh 1 G D
  have hbf1 := hu1.case1BottomF hh 1 G D
  have hp1 : case1BottomF 1 G D (rayField f0 u1 β) h = fun x' y' t' ↦
      case1BottomF 1 G D f0 h x' y' t' + β * case1BottomF 1 G D u1 h x' y' t' :=
    case1BottomF_linear_add hf0 hu1 h 1 G D β
  have hzs : 1 + A * β * case1SurfaceFromF (A * β) β (G * β) (rayField f0 u1 β) x y t =
      rayZSurf f0 u1 A G x y t β := by
    rw [case1SurfaceFromF_rayField_eq hf0 hu1 A G x y t hβ0]; rfl
  obtain ⟨hpx, hpy, hpz, hpt⟩ :=
    partial4_vp_eval hf hh β G D x y (rayZSurf f0 u1 A G x y t β) t
  rw [hzs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpx, hp1, partialX_add_apply hbf0 (hbf1.const_mul β), partialX_const_mul_apply,
      ← deriv3_one_zero_zero]
    simp only [deriv3_rayField_eq hf0 hu1, rayVpRx]
    generalize rayZSurf f0 u1 A G x y t β = zsv; ring
  · rw [hpy, hp1, partialY_add_apply hbf0 (hbf1.const_mul β), partialY_const_mul_apply,
      ← deriv3_zero_one_zero]
    simp only [deriv3_rayField_eq hf0 hu1, rayVpRy]
    generalize rayZSurf f0 u1 A G x y t β = zsv; ring
  · rw [hpz, hp1]
    simp only [deriv3_rayField_eq hf0 hu1, rayVpRz]
    generalize rayZSurf f0 u1 A G x y t β = zsv; ring
  · rw [hpt, hp1, partialT_add_apply hbf0 (hbf1.const_mul β), partialT_const_mul_apply,
      ← deriv3_zero_zero_one]
    simp only [deriv3_rayField_eq hf0 hu1]

private lemma kinematic_ray_sub_isBigO
    {f0 u1 : ℝ → ℝ → ℝ → ℝ} (hf0 : IsSmooth3 f0) (hu1 : IsSmooth3 u1)
    {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (A G D x y t : ℝ) :
    let f : ℝ → ℝ → ℝ → ℝ → ℝ := rayField f0 u1
    let η : ℝ → ℝ → ℝ → ℝ → ℝ := fun β ↦ case1SurfaceFromF (A * β) β (G * β) (f β)
    let φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun β ↦ case1VelocityPotential β G D (f β) h
    (fun β ↦ scaledKinematicRes (A * β) β (G * β) (φ β) (η β) x y t -
      case1Boussinesq1Res (A * β) β (G * β) (D * β) (f β) (η β) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) := by
  dsimp only
  obtain ⟨_, hRx_c, hRy_c, _⟩ := continuousAt_rayVpParts f0 u1 h A G D x y t
  have hηp_c := continuousAt_rayEtaPoly f0 u1 A G x y t
  have hsx_c : ContinuousAt (raySurfSx f0 u1 A G x y t) 0 := by
    change ContinuousAt (fun β ↦ raySurfSx f0 u1 A G x y t β) 0
    dsimp only [raySurfSx, rayDeriv]; fun_prop
  have hsy_c : ContinuousAt (raySurfSy f0 u1 A G x y t) 0 := by
    change ContinuousAt (fun β ↦ raySurfSy f0 u1 A G x y t β) 0
    dsimp only [raySurfSy, rayDeriv]; fun_prop
  have hQk_c : ContinuousAt (fun β ↦
      let df := fun nx ny nt ↦ rayDeriv f0 u1 nx ny nt x y t β;
      let ηp := rayEtaPoly f0 u1 A G x y t β;
      A * (-df 1 0 1 + β * raySurfSx f0 u1 A G x y t β) * rayVpRx f0 u1 h A G D x y t β +
        A * G * (-df 0 1 1 + β * raySurfSy f0 u1 A G x y t β) * rayVpRy f0 u1 h A G D x y t β -
        (1 / 6) * (3 * A * ηp + 3 * A ^ 2 * β * ηp ^ 2 + A ^ 3 * β ^ 2 * ηp ^ 3) *
          (df 4 0 0 + 2 * G * df 2 2 0 + G ^ 2 * df 0 4 0)) 0 := by
    dsimp only [rayDeriv]; fun_prop
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := _) hQk_c fun β hβ ↦ ?_
  have hβ0 : β ≠ 0 := hβ.ne'
  have hf_sm := isSmooth3_rayField hf0 hu1 β
  have hη_sm := hf_sm.case1SurfaceFromF (A * β) β (G * β)
  obtain ⟨hpx', hpy', hpz', _⟩ := ray_vp_surface_eval hf0 hu1 hh A G D x y t hβ0
  obtain ⟨hscx, hscy⟩ := partial_surfCorr_eval hf_sm A G x y t
  obtain ⟨hbx0, hby0⟩ := partial_bathy_grad_eval hf_sm hh x y t
  have hη_fn : case1SurfaceFromF (A * β) β (G * β) (rayField f0 u1 β) = fun x' y' t' ↦
      -partialT (rayField f0 u1 β) x' y' t' + β * surfCorr A G (rayField f0 u1 β) x' y' t' :=
    ext3 fun _ _ _ ↦ by
      rw [case1SurfaceFromF_apply, mul_div_cancel_right₀ G hβ0]; dsimp only [surfCorr]; ring
  have hηx_eq : partialX (case1SurfaceFromF (A * β) β (G * β) (rayField f0 u1 β)) x y t =
      -rayDeriv f0 u1 1 0 1 x y t β + β * raySurfSx f0 u1 A G x y t β := by
    rw [hη_fn, partialX_add_apply hf_sm.partialT.neg ((isSmooth3_surfCorr hf_sm A G).const_mul β),
      partialX_neg_apply, partialX_const_mul_apply, hscx,
      show partialX (partialT (rayField f0 u1 β)) = deriv3 1 0 1 (rayField f0 u1 β)
        by rw [deriv3_def]; rfl]
    simp only [deriv3_rayField_eq hf0 hu1, raySurfSx]
  have hηy_eq : partialY (case1SurfaceFromF (A * β) β (G * β) (rayField f0 u1 β)) x y t =
      -rayDeriv f0 u1 0 1 1 x y t β + β * raySurfSy f0 u1 A G x y t β := by
    rw [hη_fn, partialY_add_apply hf_sm.partialT.neg ((isSmooth3_surfCorr hf_sm A G).const_mul β),
      partialY_neg_apply, partialY_const_mul_apply, hscy,
      show partialY (partialT (rayField f0 u1 β)) = deriv3 0 1 1 (rayField f0 u1 β)
        by rw [deriv3_def]; rfl]
    simp only [deriv3_rayField_eq hf0 hu1, raySurfSy]
  have hp1_val : case1BottomF 1 G D f0 h x y t + β * case1BottomF 1 G D u1 h x y t =
      D * (partial2X h x y * rayDeriv f0 u1 1 0 0 x y t β +
        G * partial2Y h x y * rayDeriv f0 u1 0 1 0 x y t β +
        h x y * (rayDeriv f0 u1 2 0 0 x y t β + G * rayDeriv f0 u1 0 2 0 x y t β)) := by
    have hp1 : case1BottomF 1 G D (rayField f0 u1 β) h x y t =
        case1BottomF 1 G D f0 h x y t + β * case1BottomF 1 G D u1 h x y t :=
      congr_fun (congr_fun (congr_fun (case1BottomF_linear_add hf0 hu1 h 1 G D β) x) y) t
    rw [← hp1, case1BottomF_apply, ← deriv3_one_zero_zero, ← deriv3_zero_one_zero]
    simp only [deriv3_rayField_eq hf0 hu1]; ring
  rw [scaledKinematicRes_apply, case1Boussinesq1Res_apply,
    show 1 + (A * β) * case1SurfaceFromF (A * β) β (G * β) (rayField f0 u1 β) x y t =
      1 + A * β * case1SurfaceFromF (A * β) β (G * β) (rayField f0 u1 β) x y t by ring,
    hpx', hpy', hpz', partialX_mul_apply hη_sm hf_sm.partialX,
    partialY_mul_apply hη_sm hf_sm.partialY, ← deriv3_two_zero_zero, ← deriv3_zero_two_zero,
    hbx0, hby0, hηx_eq, hηy_eq, case1SurfaceFromF_rayField_eq hf0 hu1 A G x y t hβ0,
    mul_div_cancel_right₀ G hβ0,
    show (1 / β) * (β * rayVpRz f0 u1 h A G D x y t β) = rayVpRz f0 u1 h A G D x y t β
      by field_simp [hβ0]]
  simp only [← deriv3_one_zero_zero, ← deriv3_zero_one_zero, deriv3_rayField_eq hf0 hu1,
    rayVpRz, rayZSurf, hp1_val]
  generalize rayEtaPoly f0 u1 A G x y t β = ev,
    rayVpRx f0 u1 h A G D x y t β = rxv, rayVpRy f0 u1 h A G D x y t β = ryv,
    raySurfSx f0 u1 A G x y t β = sxv, raySurfSy f0 u1 A G x y t β = syv,
    rayDeriv f0 u1 1 0 0 x y t β = d100, rayDeriv f0 u1 0 1 0 x y t β = d010,
    rayDeriv f0 u1 2 0 0 x y t β = d200, rayDeriv f0 u1 0 2 0 x y t β = d020,
    rayDeriv f0 u1 1 0 1 x y t β = d101, rayDeriv f0 u1 0 1 1 x y t β = d011,
    rayDeriv f0 u1 4 0 0 x y t β = d400, rayDeriv f0 u1 2 2 0 x y t β = d220,
    rayDeriv f0 u1 0 4 0 x y t β = d040
  ring

private lemma dynamic_ray_sub_isBigO
    {f0 u1 : ℝ → ℝ → ℝ → ℝ} (hf0 : IsSmooth3 f0) (hu1 : IsSmooth3 u1)
    {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (A G D x y t : ℝ) :
    let f : ℝ → ℝ → ℝ → ℝ → ℝ := rayField f0 u1
    let η : ℝ → ℝ → ℝ → ℝ → ℝ := fun β ↦ case1SurfaceFromF (A * β) β (G * β) (f β)
    let φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun β ↦ case1VelocityPotential β G D (f β) h
    (fun β ↦ scaledDynamicRes (A * β) β (G * β) 0 (φ β) (η β) x y t -
      case1Boussinesq2Res (A * β) β (G * β) (f β) (η β) x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) := by
  dsimp only
  obtain ⟨hzs_c, hRx_c, hRy_c, hRz_c⟩ := continuousAt_rayVpParts f0 u1 h A G D x y t
  have hηp_c := continuousAt_rayEtaPoly f0 u1 A G x y t
  let P1ft (β : ℝ) : ℝ :=
    partialT (case1BottomF 1 G D f0 h) x y t + β * partialT (case1BottomF 1 G D u1 h) x y t
  have hP1ft_c : ContinuousAt P1ft 0 := by dsimp only [P1ft]; fun_prop
  have hQd_c : ContinuousAt (fun β ↦
      let df := fun nx ny nt ↦ rayDeriv f0 u1 nx ny nt x y t β;
      let ηp := rayEtaPoly f0 u1 A G x y t β;
      let zs := rayZSurf f0 u1 A G x y t β;
      let rx := rayVpRx f0 u1 h A G D x y t β;
      let ry := rayVpRy f0 u1 h A G D x y t β;
      let rz := rayVpRz f0 u1 h A G D x y t β;
      (-(1 / 2) * (2 * A * ηp + A ^ 2 * β * ηp ^ 2) * (df 2 0 1 + G * df 0 2 1)) +
        (1 / 24) * zs ^ 4 * (df 4 0 1 + 2 * G * df 2 2 1 + G ^ 2 * df 0 4 1) +
        zs * P1ft β + (1 / 2) * A * rx * (2 * df 1 0 0 + β * rx) +
        (1 / 2) * A * G * ry * (2 * df 0 1 0 + β * ry) + (1 / 2) * A * rz ^ 2) 0 := by
    dsimp only [rayDeriv]; fun_prop
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := _) hQd_c fun β hβ ↦ ?_
  have hβ0 : β ≠ 0 := hβ.ne'
  obtain ⟨hpx', hpy', hpz', hpt'⟩ := ray_vp_surface_eval hf0 hu1 hh A G D x y t hβ0
  have hst0 : scaledSurfaceTensionExact 0 (A * β) β (G * β)
      (case1SurfaceFromF (A * β) β (G * β) (rayField f0 u1 β)) x y t = 0 := by
    rw [scaledSurfaceTensionExact_apply]; ring
  rw [scaledDynamicRes_apply, hst0, case1Boussinesq2Res_apply,
    show 1 + (A * β) * case1SurfaceFromF (A * β) β (G * β) (rayField f0 u1 β) x y t =
      1 + A * β * case1SurfaceFromF (A * β) β (G * β) (rayField f0 u1 β) x y t by ring,
    hpt', hpx', hpy', hpz', case1SurfaceFromF_rayField_eq hf0 hu1 A G x y t hβ0,
    mul_div_cancel_right₀ G hβ0,
    show (1 / β) * (β * rayVpRz f0 u1 h A G D x y t β) ^ 2 =
      β * rayVpRz f0 u1 h A G D x y t β ^ 2 by field_simp [hβ0],
    ← deriv3_one_zero_zero (rayField f0 u1 β), ← deriv3_zero_one_zero (rayField f0 u1 β),
    ← deriv3_zero_zero_one (rayField f0 u1 β)]
  simp only [deriv3_rayField_eq hf0 hu1]
  have hzs_sq : rayZSurf f0 u1 A G x y t β ^ 2 =
      (1 + A * β * rayEtaPoly f0 u1 A G x y t β) ^ 2 := rfl
  rw [hzs_sq]
  change _ = β ^ 2 * (-(1 / 2) * (2 * A * rayEtaPoly f0 u1 A G x y t β +
        A ^ 2 * β * rayEtaPoly f0 u1 A G x y t β ^ 2) *
      (rayDeriv f0 u1 2 0 1 x y t β + G * rayDeriv f0 u1 0 2 1 x y t β) +
    (1 / 24) * rayZSurf f0 u1 A G x y t β ^ 4 *
      (rayDeriv f0 u1 4 0 1 x y t β + 2 * G * rayDeriv f0 u1 2 2 1 x y t β +
        G ^ 2 * rayDeriv f0 u1 0 4 1 x y t β) +
    rayZSurf f0 u1 A G x y t β * P1ft β +
    (1 / 2) * A * rayVpRx f0 u1 h A G D x y t β *
      (2 * rayDeriv f0 u1 1 0 0 x y t β + β * rayVpRx f0 u1 h A G D x y t β) +
    (1 / 2) * A * G * rayVpRy f0 u1 h A G D x y t β *
      (2 * rayDeriv f0 u1 0 1 0 x y t β + β * rayVpRy f0 u1 h A G D x y t β) +
    (1 / 2) * A * rayVpRz f0 u1 h A G D x y t β ^ 2)
  dsimp only [P1ft]
  generalize rayZSurf f0 u1 A G x y t β = zsv, rayEtaPoly f0 u1 A G x y t β = ev,
    rayVpRx f0 u1 h A G D x y t β = rxv, rayVpRy f0 u1 h A G D x y t β = ryv,
    rayVpRz f0 u1 h A G D x y t β = rzv,
    rayDeriv f0 u1 0 0 1 x y t β = d001, rayDeriv f0 u1 1 0 0 x y t β = d100,
    rayDeriv f0 u1 0 1 0 x y t β = d010, rayDeriv f0 u1 2 0 1 x y t β = d201,
    rayDeriv f0 u1 0 2 1 x y t β = d021, rayDeriv f0 u1 4 0 1 x y t β = d401,
    rayDeriv f0 u1 2 2 1 x y t β = d221, rayDeriv f0 u1 0 4 1 x y t β = d041
  ring

/-- End-to-end reconstruction theorem: if smooth `(f0, a, b, g, d)` and `h` solve the
zeroth-order wave equation and all four exact inhomogeneous wave equations, then the perturbed
potential trace `f_β = appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d`, reconstructed surface
elevation `η_β = case1SurfaceFromF (A * β) β (G * β) f_β`, and velocity potential
`φ_β = case1VelocityPotential β G D f_β h` simultaneously satisfy the single wave equations
(`O(β ^ 2)`), both Boussinesq equations (`O(β ^ 2)` and `= 0`), and all four dimensionless Euler
water-wave equations (`O(β ^ 3)`, `O(β ^ 4)`, `O(β ^ 2)`, `O(β ^ 2)`). -/
theorem appB_reconstruct_full_hierarchy
    {f0 a b g d : ℝ → ℝ → ℝ → ℝ} (hf0 : IsSmooth3 f0) (ha : IsSmooth3 a) (hb : IsSmooth3 b)
    (hg : IsSmooth3 g) (hd : IsSmooth3 d) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    {G : ℝ} (h0 : ∀ x' y' t', appBWaveOp 1 G f0 x' y' t' = 0)
    (hRa : ∀ x' y' t', appBAlphaRes 1 G f0 a x' y' t' = 0)
    (hRb : ∀ x' y' t', appBBetaRes 1 G f0 b x' y' t' = 0)
    (hRg : ∀ x' y' t', appBGammaExactRes 1 G f0 g x' y' t' = 0)
    (hRd : ∀ x' y' t', appBDeltaRes 1 G f0 d h x' y' t' = 0) (A D x y z t : ℝ) :
    let f : ℝ → ℝ → ℝ → ℝ → ℝ := fun β ↦ appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d
    let η : ℝ → ℝ → ℝ → ℝ → ℝ := fun β ↦ case1SurfaceFromF (A * β) β (G * β) (f β)
    let φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun β ↦ case1VelocityPotential β G D (f β) h
    (fun β ↦ case1WaveRawRes (A * β) β (G * β) (D * β) (f β) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) ∧
    (fun β ↦ case1WaveEqRes (A * β) β (G * β) (D * β) (f β) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) ∧
    (fun β ↦ case1Boussinesq1Res (A * β) β (G * β) (D * β) (f β) (η β) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) ∧
    (∀ β, case1Boussinesq2Res (A * β) β (G * β) (f β) (η β) x y t = 0) ∧
    (fun β ↦ scaledLaplaceRes β (G * β) (φ β) x y z t) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) ∧
    (fun β ↦ scaledBottomRes β (G * β) (D * β) (φ β) h x y t) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 4) ∧
    (fun β ↦ scaledKinematicRes (A * β) β (G * β) (φ β) (η β) x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) ∧
    (fun β ↦ scaledDynamicRes (A * β) β (G * β) 0 (φ β) (η β) x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) := by
  dsimp only
  let fβ (β : ℝ) := appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d
  set u1 := appBFirstOrderCombo A G D a b g d
  have hu1 : IsSmooth3 u1 := isSmooth3_appBFirstOrderCombo ha hb hg hd A G D
  have hf_lin : ∀ β, fβ β = rayField f0 u1 β := fun β ↦ appBPerturbedF_ray_eq A β G D f0 a b g d
  have hlin_ev : (fun β ↦ appBLinearizedExactRes (A * β) β (G * β) (D * β) f0 a b g d h x y t)
      =ᶠ[𝓝[>] (0 : ℝ)] (fun _ ↦ 0) :=
    eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun β (hβ : 0 < β) ↦ by
      have hβ0 : β ≠ 0 := hβ.ne'
      exact appBLinearizedExactRes_eq_zero_of_inhomogeneous
        ((appBWaveOp_scale_right hβ0 G f0 x y t).trans (h0 x y t))
        ((appBAlphaRes_scale_right hβ0 G f0 a x y t).trans (hRa x y t))
        ((appBBetaRes_scale_right hβ0 G f0 b x y t).trans (hRb x y t))
        ((appBGammaExactRes_scale_right hβ0 G f0 g x y t).trans (hRg x y t))
        ((appBDeltaRes_scale_right hβ0 G f0 d h x y t).trans (hRd x y t)))
  have hraw : (fun β ↦ case1WaveRawRes (A * β) β (G * β) (D * β) (fβ β) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) :=
    (case1WaveRawRes_appBPerturbedF_isBigO hf0 ha hb hg hd hh A G D x y t).congr'
      (hlin_ev.mono fun β h0β ↦ by dsimp only at h0β ⊢; rw [h0β, sub_zero]) EventuallyEq.rfl
  have heq_w : (fun β ↦ case1WaveEqRes (A * β) β (G * β) (D * β) (fβ β) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) :=
    (case1WaveEqRes_appBPerturbedF_isBigO hf0 ha hb hg hd hh h0 A D x y t).congr'
      (hlin_ev.mono fun β h0β ↦ by dsimp only at h0β ⊢; rw [h0β, sub_zero]) EventuallyEq.rfl
  have hb1_sub := boussinesq1_ray_sub_waveRaw_isBigO hf0 hu1 h A G D x y t
  dsimp only at hb1_sub; simp only [← hf_lin] at hb1_sub
  have hb1 : (fun β ↦ case1Boussinesq1Res (A * β) β (G * β) (D * β) (fβ β)
      (case1SurfaceFromF (A * β) β (G * β) (fβ β)) h x y t) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) := by
    simpa only [sub_add_cancel] using hb1_sub.add hraw
  have hkin_sub := kinematic_ray_sub_isBigO hf0 hu1 hh A G D x y t
  have hdyn_sub := dynamic_ray_sub_isBigO hf0 hu1 hh A G D x y t
  dsimp only at hkin_sub hdyn_sub; simp only [← hf_lin] at hkin_sub hdyn_sub
  have hkin := (by simpa only [sub_add_cancel] using hkin_sub.add hb1)
  have hdyn : (fun β ↦ scaledDynamicRes (A * β) β (G * β) 0
      (case1VelocityPotential β G D (fβ β) h)
      (case1SurfaceFromF (A * β) β (G * β) (fβ β)) x y t) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) :=
    hdyn_sub.congr' (Filter.Eventually.of_forall fun β ↦ by
      dsimp only; rw [case1Boussinesq2Res_case1SurfaceFromF, sub_zero]) EventuallyEq.rfl
  have hb_o : (fun β : ℝ ↦ β) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    (continuousAt_id.tendsto.isBigO_one ℝ).mono nhdsWithin_le_nhds
  have hφeq : ∀ β, case1VelocityPotential β G D
      (appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d) h = fun x' y' z' t' ↦
        case1VelocityPotential β G D f0 h x' y' z' t' +
          β * case1VelocityPotential β G D u1 h x' y' z' t' := fun β ↦ by
    rw [show appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d = rayField f0 u1 β from hf_lin β]
    exact case1VelocityPotential_linear_add hf0 hu1 h β G D β
  have hlap : (fun β ↦ scaledLaplaceRes β (G * β) (case1VelocityPotential β G D (fβ β) h) x y z t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
    have hl0 := scaledLaplaceRes_case1VelocityPotential_isBigO
      (ζ := fun _ ↦ z) continuousAt_const hf0 hh G D x y t
    have hl1 := scaledLaplaceRes_case1VelocityPotential_isBigO
      (ζ := fun _ ↦ z) continuousAt_const hu1 hh G D x y t
    have hmul : (fun β ↦ β * scaledLaplaceRes β (G * β)
        (case1VelocityPotential β G D u1 h) x y z t) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
      simpa only [one_mul] using hb_o.mul hl1
    refine (hl0.add hmul).congr' (Filter.Eventually.of_forall fun β ↦ ?_) EventuallyEq.rfl
    have hvp0 := IsSmooth4.case1VelocityPotential hf0 hh β G D
    have hvp1 := IsSmooth4.case1VelocityPotential hu1 hh β G D
    dsimp only
    rw [hφeq β, scaledLaplaceRes_apply, scaledLaplaceRes_apply, scaledLaplaceRes_apply,
      partial4X_add hvp0 (hvp1.const_mul β), partial4X_const_mul,
      partial4X_add_apply hvp0.partial4X (hvp1.partial4X.const_mul β), partial4X_const_mul_apply,
      partial4Y_add hvp0 (hvp1.const_mul β), partial4Y_const_mul,
      partial4Y_add_apply hvp0.partial4Y (hvp1.partial4Y.const_mul β), partial4Y_const_mul_apply,
      partial4Z_add hvp0 (hvp1.const_mul β), partial4Z_const_mul,
      partial4Z_add_apply hvp0.partial4Z (hvp1.partial4Z.const_mul β), partial4Z_const_mul_apply]
    ring
  have hbot : (fun β ↦ scaledBottomRes β (G * β) (D * β)
      (case1VelocityPotential β G D (fβ β) h) h x y t) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 4) := by
    have hb0 := scaledBottomRes_case1VelocityPotential_isBigO hf0 hh G D x y t
    have hb1' := scaledBottomRes_case1VelocityPotential_isBigO hu1 hh G D x y t
    have hmul : (fun β ↦ β * scaledBottomRes β (G * β) (D * β)
        (case1VelocityPotential β G D u1 h) h x y t) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 4) := by
      simpa only [one_mul] using hb_o.mul hb1'
    refine (hb0.add hmul).congr' (Filter.Eventually.of_forall fun β ↦ ?_) EventuallyEq.rfl
    have hvp0 := IsSmooth4.case1VelocityPotential hf0 hh β G D
    have hvp1 := IsSmooth4.case1VelocityPotential hu1 hh β G D
    dsimp only
    rw [hφeq β, scaledBottomRes_apply, scaledBottomRes_apply, scaledBottomRes_apply,
      partial4Z_add_apply hvp0 (hvp1.const_mul β), partial4Z_const_mul_apply,
      partial4X_add_apply hvp0 (hvp1.const_mul β), partial4X_const_mul_apply,
      partial4Y_add_apply hvp0 (hvp1.const_mul β), partial4Y_const_mul_apply]
    ring
  exact ⟨hraw, heq_w, hb1, fun β ↦ case1Boussinesq2Res_case1SurfaceFromF _ _ _ _ x y t,
    hlap, hbot, hkin, hdyn⟩

/-! ### Misprint Counterexample and Intended-Domain `(2+1)`D Uneven-Bottom Witness -/

private def descFact (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (n - k) * descFact n k
private def monomial3 (c : ℝ) (px py pt : ℕ) (x y t : ℝ) : ℝ := c * x ^ px * y ^ py * t ^ pt
private lemma isSmooth3_monomial3 (c : ℝ) (px py pt : ℕ) : IsSmooth3 (monomial3 c px py pt) :=
  (((isSmooth3_coordX.pow px).const_mul c).mul (isSmooth3_coordY.pow py)).mul
    (isSmooth3_coordT.pow pt)

private lemma partialX_monomial3 (c : ℝ) (px py pt : ℕ) :
    partialX (monomial3 c px py pt) = monomial3 (c * px) (px - 1) py pt :=
  ext3 fun _ _ _ ↦ by
    simp only [partialX_apply, monomial3, deriv_mul_const_field, deriv_const_mul_field,
      deriv_pow_field]; ring
private lemma partialY_monomial3 (c : ℝ) (px py pt : ℕ) :
    partialY (monomial3 c px py pt) = monomial3 (c * py) px (py - 1) pt :=
  ext3 fun _ _ _ ↦ by
    simp only [partialY_apply, monomial3, deriv_mul_const_field, deriv_const_mul_field,
      deriv_pow_field]; ring
private lemma partialT_monomial3 (c : ℝ) (px py pt : ℕ) :
    partialT (monomial3 c px py pt) = monomial3 (c * pt) px py (pt - 1) :=
  ext3 fun _ _ _ ↦ by
    simp only [partialT_apply, monomial3, deriv_const_mul_field, deriv_pow_field]; ring

private lemma iterate_scale_shift {α : Type*} (L : α → α) (M : ℝ → ℕ → α)
    (hL : ∀ d m, L (M d m) = M (d * m) (m - 1)) (c : ℝ) (n : ℕ) :
    ∀ k, L^[k] (M c n) = M (c * (descFact n k : ℝ)) (n - k)
  | 0 => by simp [descFact]
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_scale_shift L M hL c n k, hL, Nat.sub_sub]
    congr 1; simp only [descFact, Nat.cast_mul]; ring

private lemma deriv3_monomial3 (nx ny nt : ℕ) (c : ℝ) (px py pt : ℕ) :
    deriv3 nx ny nt (monomial3 c px py pt) =
      monomial3 (c * (descFact pt nt : ℝ) * (descFact py ny : ℝ) * (descFact px nx : ℝ))
        (px - nx) (py - ny) (pt - nt) := by
  rw [deriv3_def,
    iterate_scale_shift partialT (fun d m ↦ monomial3 d px py m)
      (fun d m ↦ partialT_monomial3 d px py m) c pt nt,
    iterate_scale_shift partialY (fun d m ↦ monomial3 d px m (pt - nt))
      (fun d m ↦ partialY_monomial3 d px m (pt - nt)) _ py ny,
    iterate_scale_shift partialX (fun d m ↦ monomial3 d m (py - ny) (pt - nt))
      (fun d m ↦ partialX_monomial3 d m (py - ny) (pt - nt)) _ px nx]

private def poly3 : List (ℝ × ℕ × ℕ × ℕ) → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | (c, px, py, pt) :: tl, x, y, t => monomial3 c px py pt x y t + poly3 tl x y t
private lemma isSmooth3_poly3 : ∀ L : List (ℝ × ℕ × ℕ × ℕ), IsSmooth3 (poly3 L)
  | [] => IsSmooth3.const 0
  | (c, px, py, pt) :: tl => (isSmooth3_monomial3 c px py pt).add (isSmooth3_poly3 tl)

private lemma deriv3_poly3 (nx ny nt : ℕ) :
    ∀ L : List (ℝ × ℕ × ℕ × ℕ), deriv3 nx ny nt (poly3 L) = poly3 (L.map fun p ↦
      (p.1 * (descFact p.2.2.2 nt : ℝ) * (descFact p.2.2.1 ny : ℝ) * (descFact p.2.1 nx : ℝ),
        p.2.1 - nx, p.2.2.1 - ny, p.2.2.2 - nt))
  | [] => by
    rcases Nat.eq_zero_or_pos (nx + ny + nt) with h0 | hpos
    · obtain ⟨rfl, rfl, rfl⟩ : nx = 0 ∧ ny = 0 ∧ nt = 0 := by omega
      rfl
    · exact deriv3_const_zero 0 hpos.ne'
  | (c, px, py, pt) :: tl => by
    change deriv3 nx ny nt (fun x y t ↦ monomial3 c px py pt x y t + poly3 tl x y t) = _
    rw [deriv3_add (isSmooth3_monomial3 c px py pt) (isSmooth3_poly3 tl),
      deriv3_monomial3, deriv3_poly3 nx ny nt tl]; rfl

/-- Smooth homogeneous wave solution `f0(x, y, t) = y ^ 4 + 6 G y ^ 2 t ^ 2 + G ^ 2 t ^ 4`
demonstrating that exact global polynomial solutions `(a, b, g, d)` of the printed
transverse-dispersion correction equations fail to satisfy either `case1WaveRawRes` or
`case1WaveEqRes` to `O(β ^ 2)` whenever `G ≠ 0`. -/
theorem r23a_rg_misprint_counterexample {G : ℝ} (hG : G ≠ 0) (A D x y t : ℝ) :
    let f0 : ℝ → ℝ → ℝ → ℝ := fun _ y' t' ↦ y' ^ 4 + 6 * G * y' ^ 2 * t' ^ 2 + G ^ 2 * t' ^ 4
    let a : ℝ → ℝ → ℝ → ℝ := fun _ y' t' ↦
      -56 * G ^ 2 * y' ^ 4 * t' ^ 3 - 72 * G ^ 3 * y' ^ 2 * t' ^ 5 - (32 / 7) * G ^ 4 * t' ^ 7
    let b : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let g : ℝ → ℝ → ℝ → ℝ := fun _ _ t' ↦ -6 * G * t' ^ 2
    let d : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let f : ℝ → ℝ → ℝ → ℝ → ℝ := fun β ↦ appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d
    IsSmooth3 f0 ∧ IsSmooth3 a ∧ IsSmooth3 b ∧ IsSmooth3 g ∧ IsSmooth3 d ∧ IsSmooth2 h ∧
    (∀ x' y' t', appBWaveOp 1 G f0 x' y' t' = 0) ∧
    (∀ x' y' t', appBAlphaRes 1 G f0 a x' y' t' = 0) ∧
    (∀ x' y' t', appBBetaRes 1 G f0 b x' y' t' = 0) ∧
    (∀ x' y' t', appBGammaPaperRes 1 G f0 g x' y' t' = 0) ∧
    (∀ x' y' t', appBDeltaRes 1 G f0 d h x' y' t' = 0) ∧
    (∀ β, β ≠ 0 → appBLinearizedPaperRes (A * β) β (G * β) (D * β) f0 a b g d h x y t = 0) ∧
    ¬ ((fun β ↦ case1WaveRawRes (A * β) β (G * β) (D * β) (f β) h x y t)
        =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2)) ∧
    ¬ ((fun β ↦ case1WaveEqRes (A * β) β (G * β) (D * β) (f β) h x y t)
        =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2)) := by
  dsimp only
  set f0 : ℝ → ℝ → ℝ → ℝ := fun _ y' t' ↦ y' ^ 4 + 6 * G * y' ^ 2 * t' ^ 2 + G ^ 2 * t' ^ 4
  set a : ℝ → ℝ → ℝ → ℝ := fun _ y' t' ↦
    -56 * G ^ 2 * y' ^ 4 * t' ^ 3 - 72 * G ^ 3 * y' ^ 2 * t' ^ 5 - (32 / 7) * G ^ 4 * t' ^ 7
  set b : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  set g : ℝ → ℝ → ℝ → ℝ := fun _ _ t' ↦ -6 * G * t' ^ 2
  set d : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  set h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hf0_p : f0 = poly3 [(1, 0, 4, 0), (6 * G, 0, 2, 2), (G ^ 2, 0, 0, 4)] :=
    ext3 fun _ _ _ ↦ by simp only [f0, poly3, monomial3]; ring
  have ha_p : a = poly3 [(-56 * G ^ 2, 0, 4, 3), (-72 * G ^ 3, 0, 2, 5),
      (-(32 / 7) * G ^ 4, 0, 0, 7)] :=
    ext3 fun _ _ _ ↦ by simp only [a, poly3, monomial3]; ring
  have hb_p : b = poly3 [] := rfl
  have hg_p : g = poly3 [(-6 * G, 0, 0, 2)] :=
    ext3 fun _ _ _ ↦ by simp only [g, poly3, monomial3]; ring
  have hd_p : d = poly3 [] := rfl
  have hf0 : IsSmooth3 f0 := hf0_p ▸ isSmooth3_poly3 _
  have ha : IsSmooth3 a := ha_p ▸ isSmooth3_poly3 _
  have hb : IsSmooth3 b := IsSmooth3.const 0
  have hg : IsSmooth3 g := hg_p ▸ isSmooth3_poly3 _
  have hd : IsSmooth3 d := IsSmooth3.const 0
  have hh : IsSmooth2 h := IsSmooth2.const 0
  have h0 : ∀ x' y' t', appBWaveOp 1 G f0 x' y' t' = 0 := fun _ _ _ ↦ by
    simp only [appBWaveOp_apply, hf0_p, deriv3_poly3]
    simp only [List.map, poly3, monomial3, descFact]; norm_num; ring
  have hRa : ∀ x' y' t', appBAlphaRes 1 G f0 a x' y' t' = 0 := fun _ _ _ ↦ by
    simp only [appBAlphaRes_apply, appBWaveOp_apply, ← deriv3_one_zero_zero,
      ← deriv3_zero_one_zero, ← deriv3_zero_zero_one, hf0_p, ha_p, deriv3_poly3]
    simp only [List.map, poly3, monomial3, descFact]; norm_num; ring
  have hRb : ∀ x' y' t', appBBetaRes 1 G f0 b x' y' t' = 0 := fun _ _ _ ↦ by
    simp only [appBBetaRes_apply, appBWaveOp_apply, hf0_p, hb_p, deriv3_poly3]
    simp only [List.map, poly3, monomial3, descFact]; norm_num
  have hRgP : ∀ x' y' t', appBGammaPaperRes 1 G f0 g x' y' t' = 0 := fun _ _ _ ↦ by
    simp only [appBGammaPaperRes_apply, appBWaveOp_apply, hf0_p, hg_p, deriv3_poly3]
    simp only [List.map, poly3, monomial3, descFact]; norm_num; ring
  have hRd : ∀ x' y' t', appBDeltaRes 1 G f0 d h x' y' t' = 0 := fun _ _ _ ↦ by
    simp only [appBDeltaRes_apply, appBWaveOp_apply, h, zero_mul, partialX_const_apply,
      partialY_const_apply, hd_p, deriv3_poly3]; simp only [List.map, poly3]; ring
  have hPap : ∀ β, β ≠ 0 →
      appBLinearizedPaperRes (A * β) β (G * β) (D * β) f0 a b g d h x y t = 0 := fun β hβ0 ↦ by
    rw [appBLinearizedPaperRes_apply, appBWaveOp_scale_right hβ0, appBAlphaRes_scale_right hβ0,
      appBBetaRes_scale_right hβ0, appBGammaPaperRes_scale_right hβ0,
      appBDeltaRes_scale_right hβ0, h0, hRa, hRb, hRgP, hRd]; ring
  have hexact_ev : ∀ {β}, β ≠ 0 →
      appBLinearizedExactRes (A * β) β (G * β) (D * β) f0 a b g d h x y t =
        (20 * G ^ 2) * β ^ 1 := fun {β} hβ0 ↦ by
    have hsub := appBLinearizedExactRes_sub_paper (A * β) β (G * β) (D * β) f0 a b g d h x y t
    rw [hPap β hβ0, sub_zero, mul_div_cancel_right₀ G hβ0] at hsub
    rw [hsub, hf0_p, deriv3_poly3, deriv3_poly3]
    simp only [List.map, poly3, monomial3, descFact]; norm_num; ring
  have hc0 : 20 * G ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hG)
  have hraw_rem : (fun β ↦ case1WaveRawRes (A * β) β (G * β) (D * β)
        (appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d) h x y t -
      (20 * G ^ 2) * β ^ 1) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) :=
    (case1WaveRawRes_appBPerturbedF_isBigO hf0 ha hb hg hd hh A G D x y t).congr'
      (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun β (hβ : 0 < β) ↦ by
        dsimp only; rw [hexact_ev hβ.ne'])) EventuallyEq.rfl
  have heq_rem : (fun β ↦ case1WaveEqRes (A * β) β (G * β) (D * β)
        (appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d) h x y t -
      (20 * G ^ 2) * β ^ 1) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) :=
    (case1WaveEqRes_appBPerturbedF_isBigO hf0 ha hb hg hd hh h0 A D x y t).congr'
      (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun β (hβ : 0 < β) ↦ by
        dsimp only; rw [hexact_ev hβ.ne'])) EventuallyEq.rfl
  exact ⟨hf0, ha, hb, hg, hd, hh, h0, hRa, hRb, hRgP, hRd, hPap,
    not_isBigO_pow_nhdsGT_of_eq_add_bigO hc0 one_lt_two hraw_rem,
    not_isBigO_pow_nhdsGT_of_eq_add_bigO hc0 one_lt_two heq_rem⟩

/-- Uneven `(2+1)`-dimensional bathymetry profile `h(x, y) = x + y` for the end-to-end witness. -/
def appBWitnessBathymetry (x y : ℝ) : ℝ := x + y
theorem appBWitnessBathymetry_def : appBWitnessBathymetry = fun x y ↦ x + y := by rfl
@[simp, grind =] theorem appBWitnessBathymetry_apply (x y : ℝ) :
    appBWitnessBathymetry x y = x + y := by rfl

/-- Zeroth-order anisotropic `(2+1)`-dimensional wave profile
`f0(x, y, t) = x y + x ^ 2 + y ^ 2 + (1 + G) t ^ 2`. -/
def appBWitnessF0 (G x y t : ℝ) : ℝ := x * y + x ^ 2 + y ^ 2 + (1 + G) * t ^ 2
theorem appBWitnessF0_def (G : ℝ) :
    appBWitnessF0 G = fun x y t ↦ x * y + x ^ 2 + y ^ 2 + (1 + G) * t ^ 2 := by rfl
@[simp, grind =] theorem appBWitnessF0_apply (G x y t : ℝ) :
    appBWitnessF0 G x y t = x * y + x ^ 2 + y ^ 2 + (1 + G) * t ^ 2 := by rfl

/-- Amplitude correction `a(x, y, t) = -(2 / 3) (1 + G) ^ 2 t ^ 3` solving `appBAlphaRes = 0`. -/
noncomputable def appBWitnessA (G _ _ t : ℝ) : ℝ := -(2 / 3) * (1 + G) ^ 2 * t ^ 3
theorem appBWitnessA_def (G : ℝ) :
    appBWitnessA G = fun _ _ t ↦ -(2 / 3) * (1 + G) ^ 2 * t ^ 3 := by rfl
@[simp, grind =] theorem appBWitnessA_apply (G x y t : ℝ) :
    appBWitnessA G x y t = -(2 / 3) * (1 + G) ^ 2 * t ^ 3 := by rfl

/-- Longitudinal dispersion correction `b(x, y, t) = x * t` solving `appBBetaRes = 0`. -/
def appBWitnessB (x _ t : ℝ) : ℝ := x * t
theorem appBWitnessB_def : appBWitnessB = fun x _ t ↦ x * t := by rfl
@[simp, grind =] theorem appBWitnessB_apply (x y t : ℝ) : appBWitnessB x y t = x * t := by rfl

/-- Transverse dispersion correction `g(x, y, t) = y * t` solving `appBGammaExactRes = 0`. -/
def appBWitnessG (_ y t : ℝ) : ℝ := y * t
theorem appBWitnessG_def : appBWitnessG = fun _ y t ↦ y * t := by rfl
@[simp, grind =] theorem appBWitnessG_apply (x y t : ℝ) : appBWitnessG x y t = y * t := by rfl

/-- Bottom-variation correction `d(x, y, t) = -(1 / 2) ((4 + 3 G) x + (3 + 4 G) y) t ^ 2` solving
`appBDeltaRes = 0` for `appBWitnessF0` over `appBWitnessBathymetry`. -/
noncomputable def appBWitnessD (G x y t : ℝ) : ℝ :=
  -(1 / 2) * ((4 + 3 * G) * x + (3 + 4 * G) * y) * t ^ 2
theorem appBWitnessD_def (G : ℝ) :
    appBWitnessD G = fun x y t ↦ -(1 / 2) * ((4 + 3 * G) * x + (3 + 4 * G) * y) * t ^ 2 := by rfl
@[simp, grind =] theorem appBWitnessD_apply (G x y t : ℝ) :
    appBWitnessD G x y t = -(1 / 2) * ((4 + 3 * G) * x + (3 + 4 * G) * y) * t ^ 2 := by rfl

/-- End-to-end verification on the explicit smooth `(2+1)`-dimensional anisotropic uneven-bottom
witness `(appBWitnessF0 G, appBWitnessA G, appBWitnessB, appBWitnessG, appBWitnessD G,
appBWitnessBathymetry)` in the physical regime `A > 0`, `G > 0`, `G ≠ 1`, `D > 0`, proving
non-degeneracy, global satisfaction of the zeroth-order and inhomogeneous wave equations, and full
asymptotic/exact satisfaction of the single wave, Boussinesq, and dimensionless Euler equations. -/
theorem appBWitness_end_to_end {A G D : ℝ} (hA : 0 < A) (hG : 0 < G) (hG1 : G ≠ 1) (hD : 0 < D)
    (x y z t : ℝ) :
    let f0 := appBWitnessF0 G; let a := appBWitnessA G; let b := appBWitnessB
    let g := appBWitnessG; let d := appBWitnessD G; let h := appBWitnessBathymetry
    let f : ℝ → ℝ → ℝ → ℝ → ℝ := fun β ↦ appBPerturbedF (A * β) β (G * β) (D * β) f0 a b g d
    let η : ℝ → ℝ → ℝ → ℝ → ℝ := fun β ↦ case1SurfaceFromF (A * β) β (G * β) (f β)
    let φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun β ↦ case1VelocityPotential β G D (f β) h
    IsSmooth3 f0 ∧ IsSmooth3 a ∧ IsSmooth3 b ∧ IsSmooth3 g ∧ IsSmooth3 d ∧ IsSmooth2 h ∧
    partial2X h 0 0 ≠ 0 ∧ partial2Y h 0 0 ≠ 0 ∧ deriv3 1 1 0 f0 0 0 0 ≠ 0 ∧
    A * a 0 0 1 ≠ 0 ∧ G * deriv3 0 2 0 f0 0 0 0 ≠ deriv3 2 0 0 f0 0 0 0 ∧ D * d 1 0 1 ≠ 0 ∧
    (∀ x' y' t', appBWaveOp 1 G f0 x' y' t' = 0) ∧
    (∀ x' y' t', appBAlphaRes 1 G f0 a x' y' t' = 0) ∧
    (∀ x' y' t', appBBetaRes 1 G f0 b x' y' t' = 0) ∧
    (∀ x' y' t', appBGammaExactRes 1 G f0 g x' y' t' = 0) ∧
    (∀ x' y' t', appBDeltaRes 1 G f0 d h x' y' t' = 0) ∧
    (fun β ↦ case1WaveRawRes (A * β) β (G * β) (D * β) (f β) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) ∧
    (fun β ↦ case1WaveEqRes (A * β) β (G * β) (D * β) (f β) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) ∧
    (fun β ↦ case1Boussinesq1Res (A * β) β (G * β) (D * β) (f β) (η β) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) ∧
    (∀ β, case1Boussinesq2Res (A * β) β (G * β) (f β) (η β) x y t = 0) ∧
    (fun β ↦ scaledLaplaceRes β (G * β) (φ β) x y z t) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) ∧
    (fun β ↦ scaledBottomRes β (G * β) (D * β) (φ β) h x y t) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 4) ∧
    (fun β ↦ scaledKinematicRes (A * β) β (G * β) (φ β) (η β) x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) ∧
    (fun β ↦ scaledDynamicRes (A * β) β (G * β) 0 (φ β) (η β) x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) := by
  dsimp only
  have hf0_p : appBWitnessF0 G =
      poly3 [(1, 1, 1, 0), (1, 2, 0, 0), (1, 0, 2, 0), (1 + G, 0, 0, 2)] :=
    ext3 fun _ _ _ ↦ by simp only [appBWitnessF0_apply, poly3, monomial3]; ring
  have ha_p : appBWitnessA G = poly3 [(-(2 / 3) * (1 + G) ^ 2, 0, 0, 3)] :=
    ext3 fun _ _ _ ↦ by simp only [appBWitnessA_apply, poly3, monomial3]; ring
  have hb_p : appBWitnessB = poly3 [(1, 1, 0, 1)] :=
    ext3 fun _ _ _ ↦ by simp only [appBWitnessB_apply, poly3, monomial3]; ring
  have hg_p : appBWitnessG = poly3 [(1, 0, 1, 1)] :=
    ext3 fun _ _ _ ↦ by simp only [appBWitnessG_apply, poly3, monomial3]; ring
  have hd_p : appBWitnessD G =
      poly3 [(-(1 / 2) * (4 + 3 * G), 1, 0, 2), (-(1 / 2) * (3 + 4 * G), 0, 1, 2)] :=
    ext3 fun _ _ _ ↦ by simp only [appBWitnessD_apply, poly3, monomial3]; ring
  have hf0 : IsSmooth3 (appBWitnessF0 G) := hf0_p ▸ isSmooth3_poly3 _
  have ha : IsSmooth3 (appBWitnessA G) := ha_p ▸ isSmooth3_poly3 _
  have hb : IsSmooth3 appBWitnessB := hb_p ▸ isSmooth3_poly3 _
  have hg : IsSmooth3 appBWitnessG := hg_p ▸ isSmooth3_poly3 _
  have hd : IsSmooth3 (appBWitnessD G) := hd_p ▸ isSmooth3_poly3 _
  have hh : IsSmooth2 appBWitnessBathymetry := by
    rw [appBWitnessBathymetry_def]; exact isSmooth2_fst.add isSmooth2_snd
  have hhx : ∀ x' y', partial2X appBWitnessBathymetry x' y' = 1 := fun _ _ ↦ by
    rw [appBWitnessBathymetry_def, partial2X_add_apply isSmooth2_fst isSmooth2_snd,
      partial2X_apply, partial2X_apply, deriv_id'', deriv_const]; ring
  have hhy : ∀ x' y', partial2Y appBWitnessBathymetry x' y' = 1 := fun _ _ ↦ by
    rw [appBWitnessBathymetry_def, partial2Y_add_apply isSmooth2_fst isSmooth2_snd,
      partial2Y_apply, partial2Y_apply, deriv_const, deriv_id'']; ring
  have hxy0 : deriv3 1 1 0 (appBWitnessF0 G) 0 0 0 ≠ 0 := by
    rw [hf0_p, deriv3_poly3]; simp only [List.map, poly3, monomial3, descFact]; norm_num
  have haniso : G * deriv3 0 2 0 (appBWitnessF0 G) 0 0 0 ≠
      deriv3 2 0 0 (appBWitnessF0 G) 0 0 0 := by
    rw [hf0_p, deriv3_poly3, deriv3_poly3]
    simp only [List.map, poly3, monomial3, descFact]; norm_num; intro heq; exact hG1 (by linarith)
  have ha_ne : A * appBWitnessA G 0 0 1 ≠ 0 := by
    rw [appBWitnessA_apply]
    exact mul_ne_zero hA.ne' (mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (by linarith))) (by norm_num))
  have hd_ne : D * appBWitnessD G 1 0 1 ≠ 0 := by
    rw [appBWitnessD_apply]; exact mul_ne_zero hD.ne' (by nlinarith)
  have h0 : ∀ x' y' t', appBWaveOp 1 G (appBWitnessF0 G) x' y' t' = 0 := fun _ _ _ ↦ by
    simp only [appBWaveOp_apply, hf0_p, deriv3_poly3]
    simp only [List.map, poly3, monomial3, descFact]; norm_num; ring
  have hRa : ∀ x' y' t', appBAlphaRes 1 G (appBWitnessF0 G) (appBWitnessA G) x' y' t' = 0 :=
    fun _ _ _ ↦ by
      simp only [appBAlphaRes_apply, appBWaveOp_apply, ← deriv3_one_zero_zero,
        ← deriv3_zero_one_zero, ← deriv3_zero_zero_one, hf0_p, ha_p, deriv3_poly3]
      simp only [List.map, poly3, monomial3, descFact]; norm_num; ring
  have hRb : ∀ x' y' t', appBBetaRes 1 G (appBWitnessF0 G) appBWitnessB x' y' t' = 0 :=
    fun _ _ _ ↦ by
      simp only [appBBetaRes_apply, appBWaveOp_apply, hf0_p, hb_p, deriv3_poly3]
      simp only [List.map, poly3, monomial3, descFact]; norm_num
  have hRg : ∀ x' y' t', appBGammaExactRes 1 G (appBWitnessF0 G) appBWitnessG x' y' t' = 0 :=
    fun _ _ _ ↦ by
      simp only [appBGammaExactRes_apply, appBWaveOp_apply, hf0_p, hg_p, deriv3_poly3]
      simp only [List.map, poly3, monomial3, descFact]; norm_num
  have hRd : ∀ x' y' t',
      appBDeltaRes 1 G (appBWitnessF0 G) (appBWitnessD G) appBWitnessBathymetry x' y' t' = 0 :=
    fun x' y' t' ↦ by
      obtain ⟨hbx, hby⟩ := partial_bathy_grad_eval hf0 hh x' y' t'
      rw [appBDeltaRes_apply, hbx, hby, hhx, hhy, appBWitnessBathymetry_apply, appBWaveOp_apply]
      simp only [hf0_p, hd_p, deriv3_poly3]
      simp only [List.map, poly3, monomial3, descFact]; norm_num; ring
  have hrec := appB_reconstruct_full_hierarchy hf0 ha hb hg hd hh h0 hRa hRb hRg hRd A D x y z t
  exact ⟨hf0, ha, hb, hg, hd, hh, by rw [hhx]; norm_num, by rw [hhy]; norm_num, hxy0,
    ha_ne, haniso, hd_ne, h0, hRa, hRb, hRg, hRd, hrec⟩

end Papers.arxiv_2108_11150
