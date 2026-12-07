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

public import Papers.arxiv_2108_11150.EulerScaling
public import Papers.arxiv_2108_11150.VelocityPotential

/-!
# Case 1 ($\alpha = A\beta, \gamma = G\beta, \delta = D\beta$): Boussinesq and KdV Equations

This module formalizes Section 3 (``, lines 160–247) of `arXiv:2108.11150v3`
(Anna Karczewska and Piotr Rozmej, *Boussinesq's equations for (2+1)-dimensional surface gravity
waves in an ideal fluid model*), covering perturbative resolution of `` into `F`
(``, ``) and ``, first-order (2+1)D Boussinesq equations
(``–``), (1+1)D reductions (``–``) and generalized
KdV (``), and elimination of $\eta$ (``) to the single wave equation for $f$
(``, ``, ``).

## Main declarations

- `case1BottomF`, `case1BottomFNext`, `case1BottomF_eq`, `case1VelocityPotential`: bottom expansion
  (``, ``) and second-order velocity potential (``), with `O(β ^ 5)`
  and `O(β ^ 4)` `scaledBottomRes` bounds and `O(β ^ 3)` `scaledLaplaceRes` bound.
- `case1Boussinesq1Res`, `case1Boussinesq2Res`: first-order (2+1)D Boussinesq system (``,
  ``) with `O(β ^ 2)` approximations of `scaledKinematicRes` and `scaledDynamicRes`.
- `case1Boussinesq1D1Res`, `case1Boussinesq1D2Res`, `case1Boussinesq1DW1Res`,
  `case1Boussinesq1DW2Res`, `case1KdVExactRes`, `case1KdVPaperRes`,
  `kdvg_beta_misprint_counterexample`: (1+1)D Boussinesq reductions and unidirectional KdV.
- `case1SurfaceFromF`, `case1WaveRawRes`, `case1ZerothWaveRes`, `case1WaveEqRes`: single wave
  equation for $f$ (``, ``, ``) and converse reconstruction.

## Source correspondence

- `main.tex` Section 3 (``):
  - ``, ``, ``: `case1BottomF`, `case1BottomFNext`,
    `case1BottomF_eq`, `scaledBottomRes_potentialTrunc_five_sub_case1BottomFNext_isBigO`,
    `case1VelocityPotential`, `scaledLaplaceRes_case1VelocityPotential_isBigO`,
    `scaledBottomRes_case1VelocityPotential_isBigO`.
  - ``, ``: `case1Boussinesq1Res`, `case1Boussinesq2Res`,
    `scaledKinematicRes_case1VelocityPotential_sub_boussinesq1_isBigO`,
    `scaledDynamicRes_case1VelocityPotential_sub_boussinesq2_isBigO`.
  - ``–``, ``: `case1Boussinesq1D1Res`,
    `case1Boussinesq1D2Res`, `case1Boussinesq1DW1Res`, `case1Boussinesq1DW2Res`, `case1KdVExactRes`,
    `case1KdVPaperRes`, `case1KdV_unidirectional_avg_isBigO`,
    `case1KdV_unidirectional_system_isBigO`.
  - ``, ``, ``, ``: `case1SurfaceFromF`,
    `case1WaveRawRes`, `case1ZerothWaveRes`, `case1WaveEqRes`,
    `case1Boussinesq1Res_case1SurfaceFromF_sub_waveRaw_isBigO`, `case1WaveRawRes_eq_case1WaveEqRes`,
    `case1WaveEqRes_reconstruct_boussinesq1_isBigO`.

## Formalization Notes

- In `` (Section 3, line 210), the dispersive term is printed as
  `+\frac{1}{6}\eta_{xxx}` without $\beta$, whereas ``–`` yield
  `+\frac{1}{6}\beta\eta_{xxx}` (`case1KdVExactRes` vs. `case1KdVPaperRes`, separated by
  `kdvg_beta_misprint_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2108_11150

open Asymptotics Filter Topology

private lemma ext2 {a b : ℝ → ℝ → ℝ} (h : ∀ x t, a x t = b x t) : a = b := by
  ext x t; exact h x t
private lemma ext3 {a b : ℝ → ℝ → ℝ → ℝ} (h : ∀ x y t, a x y t = b x y t) : a = b := by
  ext x y t; exact h x y t
private lemma ext4 {a b : ℝ → ℝ → ℝ → ℝ → ℝ} (h : ∀ x y z t, a x y z t = b x y z t) : a = b := by
  ext x y z t; exact h x y z t

private lemma deriv3_one_zero_one (g : ℝ → ℝ → ℝ → ℝ) :
    deriv3 1 0 1 g = partialX (partialT g) := by rw [deriv3_def]; rfl
private lemma deriv3_zero_one_one (g : ℝ → ℝ → ℝ → ℝ) :
    deriv3 0 1 1 g = partialY (partialT g) := by rw [deriv3_def]; rfl
private lemma deriv3_zero_zero_two (g : ℝ → ℝ → ℝ → ℝ) :
    deriv3 0 0 2 g = partialT (partialT g) := by rw [deriv3_def]; rfl

private lemma deriv3_partialX {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (nx ny nt : ℕ) :
    deriv3 nx ny nt (partialX g) = deriv3 (nx + 1) ny nt g := by
  simpa only [Nat.add_zero] using (by
    rw [← deriv3_one_zero_zero, deriv3_comm_deriv3 hg nx ny nt 1 0 0] :
      deriv3 nx ny nt (partialX g) = deriv3 (nx + 1) (ny + 0) (nt + 0) g)

private lemma deriv3_partialY {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (nx ny nt : ℕ) :
    deriv3 nx ny nt (partialY g) = deriv3 nx (ny + 1) nt g := by
  simpa only [Nat.add_zero] using (by
    rw [← deriv3_zero_one_zero, deriv3_comm_deriv3 hg nx ny nt 0 1 0] :
      deriv3 nx ny nt (partialY g) = deriv3 (nx + 0) (ny + 1) (nt + 0) g)

private lemma iterate_const_mul_op (L : (ℝ → ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ → ℝ))
    (hL : ∀ c h, L (fun x y t ↦ c * h x y t) = fun x y t ↦ c * L h x y t) (c : ℝ)
    (h : ℝ → ℝ → ℝ → ℝ) :
    ∀ k, L^[k] (fun x y t ↦ c * h x y t) = fun x y t ↦ c * L^[k] h x y t
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_const_mul_op L hL c h k, hL]

private lemma deriv3_const_mul (c : ℝ) (g : ℝ → ℝ → ℝ → ℝ) (nx ny nt : ℕ) :
    deriv3 nx ny nt (fun x y t ↦ c * g x y t) = fun x y t ↦ c * deriv3 nx ny nt g x y t := by
  rw [deriv3_def, deriv3_def,
    iterate_const_mul_op partialT partialT_const_mul c g nt,
    iterate_const_mul_op partialY partialY_const_mul c _ ny,
    iterate_const_mul_op partialX partialX_const_mul c _ nx]

/-! ### Bottom Boundary Resolution (``, ``) and Potential (``) -/

/-- Leading-order bottom boundary function `F = β^2 D (h_x f_x + G h_y f_y + h (f_{xx} + G f_{yy}))`
in Case 1 (``, ``). -/
noncomputable def case1BottomF (β G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  β ^ 2 * D * (partial2X h x y * partialX f x y t + G * partial2Y h x y * partialY f x y t +
    h x y * (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t))
theorem case1BottomF_def (β G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case1BottomF β G D f h = fun x y t ↦ β ^ 2 * D *
      (partial2X h x y * partialX f x y t + G * partial2Y h x y * partialY f x y t +
        h x y * (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t)) := rfl
@[simp, grind =] theorem case1BottomF_apply
    (β G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case1BottomF β G D f h x y t = β ^ 2 * D *
      (partial2X h x y * partialX f x y t + G * partial2Y h x y * partialY f x y t +
        h x y * (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t)) := rfl

private lemma case1BottomF_scale (β G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case1BottomF β G D f h = fun x y t ↦ β ^ 2 * case1BottomF 1 G D f h x y t :=
  ext3 fun _ _ _ ↦ by simp only [case1BottomF_apply]; ring

/-- Next-order bottom boundary correction
`β^3 D^2 (h h_x F_x + G h h_y F_y + (1/2) h^2 (F_{xx} + G F_{yy}))` in ``. -/
noncomputable def case1BottomFNext
    (β G D : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  β ^ 3 * D ^ 2 * (h x y * partial2X h x y * partialX F x y t +
    G * h x y * partial2Y h x y * partialY F x y t +
    (1 / 2) * h x y ^ 2 * (deriv3 2 0 0 F x y t + G * deriv3 0 2 0 F x y t))
theorem case1BottomFNext_def (β G D : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case1BottomFNext β G D F h = fun x y t ↦ β ^ 3 * D ^ 2 *
      (h x y * partial2X h x y * partialX F x y t + G * h x y * partial2Y h x y * partialY F x y t +
        (1 / 2) * h x y ^ 2 * (deriv3 2 0 0 F x y t + G * deriv3 0 2 0 F x y t)) := rfl
@[simp, grind =] theorem case1BottomFNext_apply
    (β G D : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case1BottomFNext β G D F h x y t = β ^ 3 * D ^ 2 *
      (h x y * partial2X h x y * partialX F x y t + G * h x y * partial2Y h x y * partialY F x y t +
        (1 / 2) * h x y ^ 2 * (deriv3 2 0 0 F x y t + G * deriv3 0 2 0 F x y t)) := rfl

/-- Smoothness closure of `case1BottomF` and `case1BottomFNext` on `IsSmooth3` and `IsSmooth2`. -/
theorem IsSmooth3.case1BottomF {f : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hf : IsSmooth3 f) (hh : IsSmooth2 h) (β G D : ℝ) : IsSmooth3 (case1BottomF β G D f h) := by
  rw [case1BottomF_def]
  exact (((hh.partial2X.liftBathymetry.mul hf.partialX).add
    ((hh.partial2Y.liftBathymetry.const_mul G).mul hf.partialY)).add
    (hh.liftBathymetry.mul ((hf.deriv3 2 0 0).add
      ((hf.deriv3 0 2 0).const_mul G)))).const_mul (β ^ 2 * D)

theorem IsSmooth3.case1BottomFNext {F : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hF : IsSmooth3 F) (hh : IsSmooth2 h) (β G D : ℝ) : IsSmooth3 (case1BottomFNext β G D F h) := by
  rw [case1BottomFNext_def]
  exact ((((hh.liftBathymetry.mul hh.partial2X.liftBathymetry).mul hF.partialX).add
    (((hh.liftBathymetry.const_mul G).mul hh.partial2Y.liftBathymetry).mul hF.partialY)).add
    (((hh.liftBathymetry.pow 2).const_mul (1 / 2)).mul
      ((hF.deriv3 2 0 0).add ((hF.deriv3 0 2 0).const_mul G)))).const_mul (β ^ 3 * D ^ 2)

private lemma partialX_bathymetry_mul_partialX
    {f : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hh : IsSmooth2 h) (x y t : ℝ) :
    partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t =
      partial2X h x y * partialX f x y t + h x y * deriv3 2 0 0 f x y t := by
  have hl : (fun x' y' t' ↦ h x' y' * partialX f x' y' t') =
      fun x' y' t' ↦ liftBathymetry h x' y' t' * partialX f x' y' t' := rfl
  rw [hl, partialX_mul_apply hh.liftBathymetry hf.partialX, partialX_liftBathymetry,
    liftBathymetry_apply, liftBathymetry_apply, ← deriv3_two_zero_zero]

private lemma partialY_bathymetry_mul_partialY
    {f : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hh : IsSmooth2 h) (x y t : ℝ) :
    partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t =
      partial2Y h x y * partialY f x y t + h x y * deriv3 0 2 0 f x y t := by
  have hl : (fun x' y' t' ↦ h x' y' * partialY f x' y' t') =
      fun x' y' t' ↦ liftBathymetry h x' y' t' * partialY f x' y' t' := rfl
  rw [hl, partialY_mul_apply hh.liftBathymetry hf.partialY, partialY_liftBathymetry,
    liftBathymetry_apply, liftBathymetry_apply, ← deriv3_zero_two_zero]

/-- Divergence equivalence ``: when `γ = G * β`, `δ = D * β`, and `β ≠ 0`,
`case1BottomF β G D f h` equals `β * δ * ((h f_x)_x + (γ / β) (h f_y)_y)`. -/
theorem case1BottomF_eq {β γ δ G D : ℝ} (hβ : β ≠ 0) (hγ : γ = G * β) (hδ : δ = D * β)
    {f : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hh : IsSmooth2 h) (x y t : ℝ) :
    case1BottomF β G D f h x y t =
      β * δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
        (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := by
  rw [case1BottomF_apply, partialX_bathymetry_mul_partialX hf hh,
    partialY_bathymetry_mul_partialY hf hh, hγ, hδ, mul_div_cancel_right₀ G hβ]; ring

/-- Full perturbative bottom expansion ``: substituting `potentialTrunc 5 β (G * β) f F`
into `scaledBottomRes` (``) yields `F - case1BottomF - case1BottomFNext` up to `O(β ^ 5)`
on `𝓝[>] (0 : ℝ)`. -/
theorem scaledBottomRes_potentialTrunc_five_sub_case1BottomFNext_isBigO
    {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F) (h : ℝ → ℝ → ℝ) (G D x y t : ℝ) :
    (fun β ↦ scaledBottomRes β (G * β) (D * β) (potentialTrunc 5 β (G * β) f F) h x y t -
        (F x y t - case1BottomF β G D f h x y t - case1BottomFNext β G D F h x y t))
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 5) := by
  set c0 : ℝ := (1 / 6) * (D * h x y) ^ 3 *
      (deriv3 4 0 0 f x y t + 2 * G * deriv3 2 2 0 f x y t + G ^ 2 * deriv3 0 4 0 f x y t) +
    (1 / 2) * D * partial2X h x y * (D * h x y) ^ 2 *
      (deriv3 3 0 0 f x y t + G * deriv3 1 2 0 f x y t) +
    (1 / 2) * G * D * partial2Y h x y * (D * h x y) ^ 2 *
      (deriv3 2 1 0 f x y t + G * deriv3 0 3 0 f x y t)
  set c1 : ℝ := (1 / 24) * (D * h x y) ^ 4 *
      (deriv3 4 0 0 F x y t + 2 * G * deriv3 2 2 0 F x y t + G ^ 2 * deriv3 0 4 0 F x y t) +
    (1 / 6) * D * partial2X h x y * (D * h x y) ^ 3 *
      (deriv3 3 0 0 F x y t + G * deriv3 1 2 0 F x y t) +
    (1 / 6) * G * D * partial2Y h x y * (D * h x y) ^ 3 *
      (deriv3 2 1 0 F x y t + G * deriv3 0 3 0 F x y t)
  set c3 : ℝ := -(1 / 24) * D * partial2X h x y * (D * h x y) ^ 4 *
      (deriv3 5 0 0 f x y t + 2 * G * deriv3 3 2 0 f x y t + G ^ 2 * deriv3 1 4 0 f x y t) -
    (1 / 24) * G * D * partial2Y h x y * (D * h x y) ^ 4 *
      (deriv3 4 1 0 f x y t + 2 * G * deriv3 2 3 0 f x y t + G ^ 2 * deriv3 0 5 0 f x y t)
  set c4 : ℝ := -(1 / 120) * D * partial2X h x y * (D * h x y) ^ 5 *
      (deriv3 5 0 0 F x y t + 2 * G * deriv3 3 2 0 F x y t + G ^ 2 * deriv3 1 4 0 F x y t) -
    (1 / 120) * G * D * partial2Y h x y * (D * h x y) ^ 5 *
      (deriv3 4 1 0 F x y t + 2 * G * deriv3 2 3 0 F x y t + G ^ 2 * deriv3 0 5 0 F x y t)
  refine isBigO_pow_nhdsGT_of_eq_mul
    (Q := fun β ↦ c0 + c1 * β + c3 * β ^ 3 + c4 * β ^ 4) (by fun_prop) fun β _ ↦ ?_
  rw [scaledBottomRes_apply, partial4Z_potentialTrunc_five hf hF,
    partial4X_potentialTrunc_five hf hF, partial4Y_potentialTrunc_five hf hF,
    case1BottomF_apply, case1BottomFNext_apply]
  dsimp only [c0, c1, c3, c4]; ring

/-- Substituting `F = case1BottomF β G D f h` (``) into `potentialTrunc 5` satisfies the
dimensionless bottom condition `scaledBottomRes` (``) up to `O(β ^ 4)` on
`𝓝[>] (0 : ℝ)`. -/
theorem scaledBottomRes_potentialTrunc_five_case1BottomF_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hh : IsSmooth2 h) (G D x y t : ℝ) :
    (fun β ↦ scaledBottomRes β (G * β) (D * β)
        (potentialTrunc 5 β (G * β) f (case1BottomF β G D f h)) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 4) := by
  set P1 : ℝ → ℝ → ℝ → ℝ := case1BottomF 1 G D f h
  set c1 : ℝ := -(1 / 2) * (D * h x y) ^ 2 *
    (deriv3 2 0 0 P1 x y t + G * deriv3 0 2 0 P1 x y t) +
    (1 / 6) * (D * h x y) ^ 3 *
      (deriv3 4 0 0 f x y t + 2 * G * deriv3 2 2 0 f x y t + G ^ 2 * deriv3 0 4 0 f x y t) -
    D * partial2X h x y * (-(1 / 2) * (D * h x y) ^ 2 *
      (deriv3 3 0 0 f x y t + G * deriv3 1 2 0 f x y t) + (D * h x y) * partialX P1 x y t) -
    G * D * partial2Y h x y * (-(1 / 2) * (D * h x y) ^ 2 *
      (deriv3 2 1 0 f x y t + G * deriv3 0 3 0 f x y t) + (D * h x y) * partialY P1 x y t)
  set c4 : ℝ := (1 / 24) * (D * h x y) ^ 4 *
    (deriv3 4 0 0 P1 x y t + 2 * G * deriv3 2 2 0 P1 x y t + G ^ 2 * deriv3 0 4 0 P1 x y t) -
    D * partial2X h x y * ((1 / 24) * (D * h x y) ^ 4 *
      (deriv3 5 0 0 f x y t + 2 * G * deriv3 3 2 0 f x y t + G ^ 2 * deriv3 1 4 0 f x y t) -
      (1 / 6) * (D * h x y) ^ 3 * (deriv3 3 0 0 P1 x y t + G * deriv3 1 2 0 P1 x y t)) -
    G * D * partial2Y h x y * ((1 / 24) * (D * h x y) ^ 4 *
      (deriv3 4 1 0 f x y t + 2 * G * deriv3 2 3 0 f x y t + G ^ 2 * deriv3 0 5 0 f x y t) -
      (1 / 6) * (D * h x y) ^ 3 * (deriv3 2 1 0 P1 x y t + G * deriv3 0 3 0 P1 x y t))
  set c7 : ℝ := -D * partial2X h x y * ((1 / 120) * (D * h x y) ^ 5 *
      (deriv3 5 0 0 P1 x y t + 2 * G * deriv3 3 2 0 P1 x y t + G ^ 2 * deriv3 1 4 0 P1 x y t)) -
    G * D * partial2Y h x y * ((1 / 120) * (D * h x y) ^ 5 *
      (deriv3 4 1 0 P1 x y t + 2 * G * deriv3 2 3 0 P1 x y t + G ^ 2 * deriv3 0 5 0 P1 x y t))
  refine isBigO_pow_nhdsGT_of_eq_mul
    (Q := fun β ↦ c1 * β + c4 * β ^ 4 + c7 * β ^ 7) (by fun_prop) fun β _ ↦ ?_
  have hF_sm : IsSmooth3 (case1BottomF β G D f h) := hf.case1BottomF hh β G D
  rw [scaledBottomRes_apply, partial4Z_potentialTrunc_five hf hF_sm,
    partial4X_potentialTrunc_five hf hF_sm, partial4Y_potentialTrunc_five hf hF_sm,
    case1BottomF_scale β G D f h]
  simp only [partialX_const_mul_apply, partialY_const_mul_apply, deriv3_const_mul]
  dsimp only [c1, c4, c7, P1]; rw [case1BottomF_apply]; ring

/-- Second-order velocity potential `` in Case 1 expressed solely in terms of `f` and
`h`. -/
noncomputable def case1VelocityPotential
    (β G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  f x y t - (1 / 2) * β * z ^ 2 * (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t) +
    (1 / 24) * β ^ 2 * z ^ 4 * (deriv3 4 0 0 f x y t + 2 * G * deriv3 2 2 0 f x y t +
      G ^ 2 * deriv3 0 4 0 f x y t) + z * case1BottomF β G D f h x y t
theorem case1VelocityPotential_def (β G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case1VelocityPotential β G D f h = fun x y z t ↦
      f x y t - (1 / 2) * β * z ^ 2 * (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t) +
        (1 / 24) * β ^ 2 * z ^ 4 * (deriv3 4 0 0 f x y t + 2 * G * deriv3 2 2 0 f x y t +
          G ^ 2 * deriv3 0 4 0 f x y t) + z * case1BottomF β G D f h x y t := rfl
@[simp, grind =] theorem case1VelocityPotential_apply
    (β G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y z t : ℝ) :
    case1VelocityPotential β G D f h x y z t =
      f x y t - (1 / 2) * β * z ^ 2 * (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t) +
        (1 / 24) * β ^ 2 * z ^ 4 * (deriv3 4 0 0 f x y t + 2 * G * deriv3 2 2 0 f x y t +
          G ^ 2 * deriv3 0 4 0 f x y t) + z * case1BottomF β G D f h x y t := rfl

private lemma case1VelocityPotential_eq_zPowMul
    (β G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case1VelocityPotential β G D f h = fun x y z t ↦
      zPowMul 0 f x y z t - ((1 / 2) * β) *
        zPowMul 2 (fun x y t ↦ deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t) x y z t +
      ((1 / 24) * β ^ 2) * zPowMul 4 (fun x y t ↦ deriv3 4 0 0 f x y t +
        2 * G * deriv3 2 2 0 f x y t + G ^ 2 * deriv3 0 4 0 f x y t) x y z t +
      zPowMul 1 (case1BottomF β G D f h) x y z t :=
  ext4 fun _ _ _ _ ↦ by simp only [case1VelocityPotential_apply, zPowMul_apply]; ring

/-- Smoothness closure of `case1VelocityPotential`. -/
theorem IsSmooth4.case1VelocityPotential {f : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hf : IsSmooth3 f) (hh : IsSmooth2 h) (β G D : ℝ) :
    IsSmooth4 (case1VelocityPotential β G D f h) := by
  rw [case1VelocityPotential_eq_zPowMul]
  have h2 := (((hf.deriv3 2 0 0).add ((hf.deriv3 0 2 0).const_mul G)).zPowMul 2).const_mul
    ((1 / 2) * β)
  have h4 := ((((hf.deriv3 4 0 0).add ((hf.deriv3 2 2 0).const_mul (2 * G))).add
    ((hf.deriv3 0 4 0).const_mul (G ^ 2))).zPowMul 4).const_mul ((1 / 24) * β ^ 2)
  exact (((hf.zPowMul 0).sub h2).add h4).add ((hf.case1BottomF hh β G D).zPowMul 1)

/-- Exact identity relating `case1VelocityPotential` (``) to `potentialTrunc 4` with
`F = case1BottomF β G D f h`: they differ only by the `O(β ^ 3)` cubic-in-`z` term. -/
theorem case1VelocityPotential_eq_potentialTrunc_four_sub
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (h : ℝ → ℝ → ℝ) (β G D x y z t : ℝ) :
    case1VelocityPotential β G D f h x y z t =
      potentialTrunc 4 β (G * β) f (case1BottomF β G D f h) x y z t +
        (1 / 6) * z ^ 3 * (β * deriv3 2 0 0 (case1BottomF β G D f h) x y t +
          (G * β) * deriv3 0 2 0 (case1BottomF β G D f h) x y t) := by
  rw [case1VelocityPotential_apply, potentialTrunc_four_eq hf]; ring

/-- Along any continuous vertical profile `ζ(β)`, `case1VelocityPotential` agrees with
`potentialTrunc 4 β (G * β) f (case1BottomF β G D f h)` up to `O(β ^ 3)` on `𝓝[>] (0 : ℝ)`. -/
theorem case1VelocityPotential_sub_potentialTrunc_four_isBigO
    {ζ : ℝ → ℝ} (hζ : ContinuousAt ζ 0) {f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsSmooth3 f) (h : ℝ → ℝ → ℝ) (G D x y t : ℝ) :
    (fun β ↦ case1VelocityPotential β G D f h x y (ζ β) t -
        potentialTrunc 4 β (G * β) f (case1BottomF β G D f h) x y (ζ β) t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
  set P1 : ℝ → ℝ → ℝ → ℝ := case1BottomF 1 G D f h
  refine isBigO_pow_nhdsGT_of_eq_mul
    (Q := fun β ↦ (1 / 6) * ζ β ^ 3 * (deriv3 2 0 0 P1 x y t + G * deriv3 0 2 0 P1 x y t))
    ((continuousAt_const.mul (hζ.pow 3)).mul continuousAt_const) fun β _ ↦ ?_
  rw [case1VelocityPotential_eq_potentialTrunc_four_sub hf, case1BottomF_scale β G D f h]
  simp only [deriv3_const_mul, P1]; ring

private noncomputable abbrev case1CubicRem
    (β G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (1 / 6) * (β * deriv3 2 0 0 (case1BottomF β G D f h) x y t +
    (G * β) * deriv3 0 2 0 (case1BottomF β G D f h) x y t)

private lemma isSmooth3_case1CubicRem {f : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hf : IsSmooth3 f) (hh : IsSmooth2 h) (β G D : ℝ) :
    IsSmooth3 (case1CubicRem β G D f h) := by
  have hF := hf.case1BottomF hh β G D
  exact (((hF.deriv3 2 0 0).const_mul β).add
    ((hF.deriv3 0 2 0).const_mul (G * β))).const_mul (1 / 6)

private lemma case1VelocityPotential_eq_trunc4_add_zPowMul
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (h : ℝ → ℝ → ℝ) (β G D : ℝ) :
    case1VelocityPotential β G D f h = fun x y z t ↦
      potentialTrunc 4 β (G * β) f (case1BottomF β G D f h) x y z t +
        zPowMul 3 (case1CubicRem β G D f h) x y z t :=
  ext4 fun _ _ _ _ ↦ by
    rw [case1VelocityPotential_eq_potentialTrunc_four_sub hf, zPowMul_apply]; ring

private lemma partial4X_case1VelocityPotential {f : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hf : IsSmooth3 f) (hh : IsSmooth2 h) (β G D x y z t : ℝ) :
    partial4X (case1VelocityPotential β G D f h) x y z t =
      partialX f x y t - (1 / 2) * β * z ^ 2 * (deriv3 3 0 0 f x y t + G * deriv3 1 2 0 f x y t) +
        (1 / 24) * β ^ 2 * z ^ 4 * (deriv3 5 0 0 f x y t + 2 * G * deriv3 3 2 0 f x y t +
          G ^ 2 * deriv3 1 4 0 f x y t) + z * partialX (case1BottomF β G D f h) x y t := by
  have hF := hf.case1BottomF hh β G D
  rw [case1VelocityPotential_eq_trunc4_add_zPowMul hf,
    partial4X_add_apply (hf.potentialTrunc hF 4 β (G * β))
      ((isSmooth3_case1CubicRem hf hh β G D).zPowMul 3),
    partial4X_potentialTrunc_four hf hF, partial4X_zPowMul, zPowMul_apply,
    partialX_const_mul_apply, partialX_add_apply ((hF.deriv3 2 0 0).const_mul β)
      ((hF.deriv3 0 2 0).const_mul (G * β)),
    partialX_const_mul_apply, partialX_const_mul_apply, partialX_deriv3, partialX_deriv3]; ring

private lemma partial4Y_case1VelocityPotential {f : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hf : IsSmooth3 f) (hh : IsSmooth2 h) (β G D x y z t : ℝ) :
    partial4Y (case1VelocityPotential β G D f h) x y z t =
      partialY f x y t - (1 / 2) * β * z ^ 2 * (deriv3 2 1 0 f x y t + G * deriv3 0 3 0 f x y t) +
        (1 / 24) * β ^ 2 * z ^ 4 * (deriv3 4 1 0 f x y t + 2 * G * deriv3 2 3 0 f x y t +
          G ^ 2 * deriv3 0 5 0 f x y t) + z * partialY (case1BottomF β G D f h) x y t := by
  have hF := hf.case1BottomF hh β G D
  rw [case1VelocityPotential_eq_trunc4_add_zPowMul hf,
    partial4Y_add_apply (hf.potentialTrunc hF 4 β (G * β))
      ((isSmooth3_case1CubicRem hf hh β G D).zPowMul 3),
    partial4Y_potentialTrunc_four hf hF, partial4Y_zPowMul, zPowMul_apply,
    partialY_const_mul_apply, partialY_add_apply ((hF.deriv3 2 0 0).const_mul β)
      ((hF.deriv3 0 2 0).const_mul (G * β)),
    partialY_const_mul_apply, partialY_const_mul_apply, partialY_deriv3 hF, partialY_deriv3 hF]
  ring

private lemma partial4Z_case1VelocityPotential {f : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hf : IsSmooth3 f) (hh : IsSmooth2 h) (β G D x y z t : ℝ) :
    partial4Z (case1VelocityPotential β G D f h) x y z t =
      -β * z * (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t) +
        (1 / 6) * β ^ 2 * z ^ 3 * (deriv3 4 0 0 f x y t + 2 * G * deriv3 2 2 0 f x y t +
          G ^ 2 * deriv3 0 4 0 f x y t) + case1BottomF β G D f h x y t := by
  have hF := hf.case1BottomF hh β G D
  rw [case1VelocityPotential_eq_trunc4_add_zPowMul hf,
    partial4Z_add_apply (hf.potentialTrunc hF 4 β (G * β))
      ((isSmooth3_case1CubicRem hf hh β G D).zPowMul 3),
    partial4Z_potentialTrunc_four hf hF, partial4Z_zPowMul, zPowMul_apply]; norm_num; ring

private lemma partial4T_case1VelocityPotential {f : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hf : IsSmooth3 f) (hh : IsSmooth2 h) (β G D x y z t : ℝ) :
    partial4T (case1VelocityPotential β G D f h) x y z t =
      partialT f x y t - (1 / 2) * β * z ^ 2 * (deriv3 2 0 1 f x y t + G * deriv3 0 2 1 f x y t) +
        (1 / 24) * β ^ 2 * z ^ 4 * (deriv3 4 0 1 f x y t + 2 * G * deriv3 2 2 1 f x y t +
          G ^ 2 * deriv3 0 4 1 f x y t) + z * partialT (case1BottomF β G D f h) x y t := by
  have hF := hf.case1BottomF hh β G D
  rw [case1VelocityPotential_eq_trunc4_add_zPowMul hf,
    partial4T_add_apply (hf.potentialTrunc hF 4 β (G * β))
      ((isSmooth3_case1CubicRem hf hh β G D).zPowMul 3),
    partial4T_potentialTrunc_four hf hF, partial4T_zPowMul, zPowMul_apply,
    partialT_const_mul_apply, partialT_add_apply ((hF.deriv3 2 0 0).const_mul β)
      ((hF.deriv3 0 2 0).const_mul (G * β)),
    partialT_const_mul_apply, partialT_const_mul_apply, partialT_deriv3 hF, partialT_deriv3 hF]
  ring

private lemma partial4XX_case1VelocityPotential {f : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hf : IsSmooth3 f) (hh : IsSmooth2 h) (β G D x y z t : ℝ) :
    partial4X (partial4X (case1VelocityPotential β G D f h)) x y z t =
      deriv3 2 0 0 f x y t -
        (1 / 2) * β * z ^ 2 * (deriv3 4 0 0 f x y t + G * deriv3 2 2 0 f x y t) +
        (1 / 24) * β ^ 2 * z ^ 4 * (deriv3 6 0 0 f x y t + 2 * G * deriv3 4 2 0 f x y t +
          G ^ 2 * deriv3 2 4 0 f x y t) + z * deriv3 2 0 0 (case1BottomF β G D f h) x y t := by
  have hF := hf.case1BottomF hh β G D
  have hpx : partial4X (case1VelocityPotential β G D f h) = fun x y z t ↦
      partial4X (potentialTrunc 4 β (G * β) f (case1BottomF β G D f h)) x y z t +
        zPowMul 3 (fun x y t ↦ (1 / 6) * (β * deriv3 3 0 0 (case1BottomF β G D f h) x y t +
          (G * β) * deriv3 1 2 0 (case1BottomF β G D f h) x y t)) x y z t := ext4 fun _ _ _ _ ↦ by
    rw [partial4X_case1VelocityPotential hf hh, partial4X_potentialTrunc_four hf hF, zPowMul_apply]
    ring
  have hD3 : IsSmooth3 (fun x y t ↦ (1 / 6) * (β * deriv3 3 0 0 (case1BottomF β G D f h) x y t +
      (G * β) * deriv3 1 2 0 (case1BottomF β G D f h) x y t)) :=
    (((hF.deriv3 3 0 0).const_mul β).add ((hF.deriv3 1 2 0).const_mul (G * β))).const_mul (1 / 6)
  rw [hpx, partial4X_add_apply (hf.potentialTrunc hF 4 β (G * β)).partial4X (hD3.zPowMul 3),
    partial4X_potentialTrunc_eq hf hF, partial4X_potentialTrunc_four hf.partialX hF.partialX,
    partial4X_zPowMul, zPowMul_apply, partialX_const_mul_apply,
    partialX_add_apply ((hF.deriv3 3 0 0).const_mul β) ((hF.deriv3 1 2 0).const_mul (G * β)),
    partialX_const_mul_apply, partialX_const_mul_apply,
    deriv3_partialX hf, deriv3_partialX hf, deriv3_partialX hf, deriv3_partialX hf,
    deriv3_partialX hf, deriv3_partialX hF, deriv3_partialX hF,
    partialX_deriv3, partialX_deriv3, ← deriv3_two_zero_zero, ← deriv3_two_zero_zero]; ring

private lemma partial4YY_case1VelocityPotential {f : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hf : IsSmooth3 f) (hh : IsSmooth2 h) (β G D x y z t : ℝ) :
    partial4Y (partial4Y (case1VelocityPotential β G D f h)) x y z t =
      deriv3 0 2 0 f x y t -
        (1 / 2) * β * z ^ 2 * (deriv3 2 2 0 f x y t + G * deriv3 0 4 0 f x y t) +
        (1 / 24) * β ^ 2 * z ^ 4 * (deriv3 4 2 0 f x y t + 2 * G * deriv3 2 4 0 f x y t +
          G ^ 2 * deriv3 0 6 0 f x y t) + z * deriv3 0 2 0 (case1BottomF β G D f h) x y t := by
  have hF := hf.case1BottomF hh β G D
  have hpy : partial4Y (case1VelocityPotential β G D f h) = fun x y z t ↦
      partial4Y (potentialTrunc 4 β (G * β) f (case1BottomF β G D f h)) x y z t +
        zPowMul 3 (fun x y t ↦ (1 / 6) * (β * deriv3 2 1 0 (case1BottomF β G D f h) x y t +
          (G * β) * deriv3 0 3 0 (case1BottomF β G D f h) x y t)) x y z t := ext4 fun _ _ _ _ ↦ by
    rw [partial4Y_case1VelocityPotential hf hh, partial4Y_potentialTrunc_four hf hF, zPowMul_apply]
    ring
  have hD3 : IsSmooth3 (fun x y t ↦ (1 / 6) * (β * deriv3 2 1 0 (case1BottomF β G D f h) x y t +
      (G * β) * deriv3 0 3 0 (case1BottomF β G D f h) x y t)) :=
    (((hF.deriv3 2 1 0).const_mul β).add ((hF.deriv3 0 3 0).const_mul (G * β))).const_mul (1 / 6)
  rw [hpy, partial4Y_add_apply (hf.potentialTrunc hF 4 β (G * β)).partial4Y (hD3.zPowMul 3),
    partial4Y_potentialTrunc_eq hf hF, partial4Y_potentialTrunc_four hf.partialY hF.partialY,
    partial4Y_zPowMul, zPowMul_apply, partialY_const_mul_apply,
    partialY_add_apply ((hF.deriv3 2 1 0).const_mul β) ((hF.deriv3 0 3 0).const_mul (G * β)),
    partialY_const_mul_apply, partialY_const_mul_apply,
    deriv3_partialY hf, deriv3_partialY hf, deriv3_partialY hf, deriv3_partialY hf,
    deriv3_partialY hf, deriv3_partialY hF, deriv3_partialY hF,
    partialY_deriv3 hF, partialY_deriv3 hF, ← deriv3_zero_two_zero, ← deriv3_zero_two_zero]; ring

private lemma partial4ZZ_case1VelocityPotential {f : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hf : IsSmooth3 f) (hh : IsSmooth2 h) (β G D x y z t : ℝ) :
    partial4Z (partial4Z (case1VelocityPotential β G D f h)) x y z t =
      -β * (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t) +
        (1 / 2) * β ^ 2 * z ^ 2 * (deriv3 4 0 0 f x y t + 2 * G * deriv3 2 2 0 f x y t +
          G ^ 2 * deriv3 0 4 0 f x y t) := by
  set g1 : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ -β * (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t)
  set g3 : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ (1 / 6) * β ^ 2 *
    (deriv3 4 0 0 f x y t + 2 * G * deriv3 2 2 0 f x y t + G ^ 2 * deriv3 0 4 0 f x y t)
  have hg1 : IsSmooth3 g1 := ((hf.deriv3 2 0 0).add ((hf.deriv3 0 2 0).const_mul G)).const_mul (-β)
  have hg3 : IsSmooth3 g3 := (((hf.deriv3 4 0 0).add ((hf.deriv3 2 2 0).const_mul (2 * G))).add
    ((hf.deriv3 0 4 0).const_mul (G ^ 2))).const_mul ((1 / 6) * β ^ 2)
  have hF := hf.case1BottomF hh β G D
  have hpz : partial4Z (case1VelocityPotential β G D f h) = fun x y z t ↦
      (zPowMul 1 g1 x y z t + zPowMul 3 g3 x y z t) +
        zPowMul 0 (case1BottomF β G D f h) x y z t := ext4 fun _ _ _ _ ↦ by
    rw [partial4Z_case1VelocityPotential hf hh, zPowMul_apply, zPowMul_apply, zPowMul_apply]
    dsimp only [g1, g3]; ring
  rw [hpz, partial4Z_add_apply ((hg1.zPowMul 1).add (hg3.zPowMul 3)) (hF.zPowMul 0),
    partial4Z_add_apply (hg1.zPowMul 1) (hg3.zPowMul 3),
    partial4Z_zPowMul, partial4Z_zPowMul, partial4Z_zPowMul,
    zPowMul_apply, zPowMul_apply, zPowMul_apply]
  dsimp only [g1, g3]; norm_num; ring

/-- Substituting `case1VelocityPotential` (``) into the dimensionless Laplace equation
`scaledLaplaceRes` (``) leaves an `O(β ^ 3)` residual along any continuous profile
`ζ(β)` on `𝓝[>] (0 : ℝ)`. -/
theorem scaledLaplaceRes_case1VelocityPotential_isBigO
    {ζ : ℝ → ℝ} (hζ : ContinuousAt ζ 0) {f : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hf : IsSmooth3 f) (hh : IsSmooth2 h) (G D x y t : ℝ) :
    (fun β ↦ scaledLaplaceRes β (G * β) (case1VelocityPotential β G D f h) x y (ζ β) t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
  set P1 : ℝ → ℝ → ℝ → ℝ := case1BottomF 1 G D f h
  set Q : ℝ → ℝ := fun β ↦
    (1 / 24) * ζ β ^ 4 * (deriv3 6 0 0 f x y t + 3 * G * deriv3 4 2 0 f x y t +
      3 * G ^ 2 * deriv3 2 4 0 f x y t + G ^ 3 * deriv3 0 6 0 f x y t) +
    ζ β * (deriv3 2 0 0 P1 x y t + G * deriv3 0 2 0 P1 x y t)
  have hQ : ContinuousAt Q 0 :=
    ((continuousAt_const.mul (hζ.pow 4)).mul continuousAt_const).add (hζ.mul continuousAt_const)
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := Q) hQ fun β _ ↦ ?_
  rw [scaledLaplaceRes_apply, partial4XX_case1VelocityPotential hf hh,
    partial4YY_case1VelocityPotential hf hh, partial4ZZ_case1VelocityPotential hf hh,
    case1BottomF_scale β G D f h]
  simp only [deriv3_const_mul, Q, P1]; ring

/-- Substituting `case1VelocityPotential` (``) into the dimensionless bottom condition
`scaledBottomRes` (``) leaves an `O(β ^ 4)` residual on `𝓝[>] (0 : ℝ)`. -/
theorem scaledBottomRes_case1VelocityPotential_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hh : IsSmooth2 h) (G D x y t : ℝ) :
    (fun β ↦ scaledBottomRes β (G * β) (D * β)
        (case1VelocityPotential β G D f h) h x y t) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 4) := by
  set P1 : ℝ → ℝ → ℝ → ℝ := case1BottomF 1 G D f h
  set e1 : ℝ := (1 / 6) * (D * h x y) ^ 3 *
      (deriv3 4 0 0 f x y t + 2 * G * deriv3 2 2 0 f x y t + G ^ 2 * deriv3 0 4 0 f x y t) -
    D * partial2X h x y * (-(1 / 2) * (D * h x y) ^ 2 *
      (deriv3 3 0 0 f x y t + G * deriv3 1 2 0 f x y t) + (D * h x y) * partialX P1 x y t) -
    G * D * partial2Y h x y * (-(1 / 2) * (D * h x y) ^ 2 *
      (deriv3 2 1 0 f x y t + G * deriv3 0 3 0 f x y t) + (D * h x y) * partialY P1 x y t)
  set e4 : ℝ := -D * partial2X h x y * ((1 / 24) * (D * h x y) ^ 4 *
      (deriv3 5 0 0 f x y t + 2 * G * deriv3 3 2 0 f x y t + G ^ 2 * deriv3 1 4 0 f x y t)) -
    G * D * partial2Y h x y * ((1 / 24) * (D * h x y) ^ 4 *
      (deriv3 4 1 0 f x y t + 2 * G * deriv3 2 3 0 f x y t + G ^ 2 * deriv3 0 5 0 f x y t))
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := fun β ↦ e1 * β + e4 * β ^ 4) (by fun_prop) fun β _ ↦ ?_
  rw [scaledBottomRes_apply, partial4Z_case1VelocityPotential hf hh,
    partial4X_case1VelocityPotential hf hh, partial4Y_case1VelocityPotential hf hh,
    case1BottomF_scale β G D f h]
  simp only [partialX_const_mul_apply, partialY_const_mul_apply]
  dsimp only [e1, e4, P1]; rw [case1BottomF_apply]; ring

/-! ### First-Order (2+1)D Boussinesq Equations (``, ``) -/

/-- First-order (2+1)-dimensional kinematic Boussinesq residual `` in Case 1. -/
noncomputable def case1Boussinesq1Res
    (α β γ δ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialT η x y t + deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t +
    α * (partialX (fun x' y' t' ↦ η x' y' t' * partialX f x' y' t') x y t +
      (γ / β) * partialY (fun x' y' t' ↦ η x' y' t' * partialY f x' y' t') x y t) -
    (1 / 6) * β * (deriv3 4 0 0 f x y t + 2 * (γ / β) * deriv3 2 2 0 f x y t +
      (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
    δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
      (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t)
theorem case1Boussinesq1Res_def (α β γ δ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case1Boussinesq1Res α β γ δ f η h = fun x y t ↦
      partialT η x y t + deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t +
        α * (partialX (fun x' y' t' ↦ η x' y' t' * partialX f x' y' t') x y t +
          (γ / β) * partialY (fun x' y' t' ↦ η x' y' t' * partialY f x' y' t') x y t) -
        (1 / 6) * β * (deriv3 4 0 0 f x y t + 2 * (γ / β) * deriv3 2 2 0 f x y t +
          (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
        δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
          (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := rfl
@[simp, grind =] theorem case1Boussinesq1Res_apply
    (α β γ δ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case1Boussinesq1Res α β γ δ f η h x y t =
      partialT η x y t + deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t +
        α * (partialX (fun x' y' t' ↦ η x' y' t' * partialX f x' y' t') x y t +
          (γ / β) * partialY (fun x' y' t' ↦ η x' y' t' * partialY f x' y' t') x y t) -
        (1 / 6) * β * (deriv3 4 0 0 f x y t + 2 * (γ / β) * deriv3 2 2 0 f x y t +
          (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
        δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
          (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := rfl

/-- First-order (2+1)-dimensional dynamic Boussinesq residual `` in Case 1. -/
noncomputable def case1Boussinesq2Res (α β γ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  η x y t + partialT f x y t +
    (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
    (1 / 2) * β * (deriv3 2 0 1 f x y t + (γ / β) * deriv3 0 2 1 f x y t)
theorem case1Boussinesq2Res_def (α β γ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) :
    case1Boussinesq2Res α β γ f η = fun x y t ↦ η x y t + partialT f x y t +
      (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
      (1 / 2) * β * (deriv3 2 0 1 f x y t + (γ / β) * deriv3 0 2 1 f x y t) := rfl
@[simp, grind =] theorem case1Boussinesq2Res_apply
    (α β γ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case1Boussinesq2Res α β γ f η x y t = η x y t + partialT f x y t +
      (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
      (1 / 2) * β * (deriv3 2 0 1 f x y t + (γ / β) * deriv3 0 2 1 f x y t) := rfl

/-- Asymptotic derivation of `case1Boussinesq1Res` (``) from `scaledKinematicRes`
(``) evaluated on `case1VelocityPotential` (``) up to `O(β ^ 2)` on
`𝓝[>] (0 : ℝ)`. -/
theorem scaledKinematicRes_case1VelocityPotential_sub_boussinesq1_isBigO
    {f η : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hη : IsSmooth3 η)
    {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (A G D x y t : ℝ) :
    (fun β ↦ scaledKinematicRes (A * β) β (G * β)
        (case1VelocityPotential β G D f h) η x y t -
      case1Boussinesq1Res (A * β) β (G * β) (D * β) f η h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) := by
  set P1 : ℝ → ℝ → ℝ → ℝ := case1BottomF 1 G D f h
  set z : ℝ → ℝ := fun β ↦ 1 + A * β * η x y t
  set Q : ℝ → ℝ := fun β ↦
    A * partialX η x y t * (-(1 / 2) * z β ^ 2 * (deriv3 3 0 0 f x y t + G * deriv3 1 2 0 f x y t) +
      (1 / 24) * β * z β ^ 4 * (deriv3 5 0 0 f x y t + 2 * G * deriv3 3 2 0 f x y t +
        G ^ 2 * deriv3 1 4 0 f x y t) + β * z β * partialX P1 x y t) +
    A * G * partialY η x y t *
      (-(1 / 2) * z β ^ 2 * (deriv3 2 1 0 f x y t + G * deriv3 0 3 0 f x y t) +
      (1 / 24) * β * z β ^ 4 * (deriv3 4 1 0 f x y t + 2 * G * deriv3 2 3 0 f x y t +
        G ^ 2 * deriv3 0 5 0 f x y t) + β * z β * partialY P1 x y t) -
    (1 / 6) * (3 * A * η x y t + 3 * A ^ 2 * β * η x y t ^ 2 + A ^ 3 * β ^ 2 * η x y t ^ 3) *
      (deriv3 4 0 0 f x y t + 2 * G * deriv3 2 2 0 f x y t + G ^ 2 * deriv3 0 4 0 f x y t)
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := Q) (by fun_prop) fun β hβ ↦ ?_
  have hβ0 : β ≠ 0 := hβ.ne'
  rw [scaledKinematicRes_apply, case1Boussinesq1Res_apply,
    partial4X_case1VelocityPotential hf hh, partial4Y_case1VelocityPotential hf hh,
    partial4Z_case1VelocityPotential hf hh,
    partialX_mul_apply hη hf.partialX, partialY_mul_apply hη hf.partialY,
    ← deriv3_two_zero_zero, ← deriv3_zero_two_zero,
    partialX_bathymetry_mul_partialX hf hh, partialY_bathymetry_mul_partialY hf hh,
    case1BottomF_scale β G D f h]
  simp only [partialX_const_mul_apply, partialY_const_mul_apply]
  dsimp only [Q, z, P1]; rw [case1BottomF_apply]; field_simp [hβ0]; ring

/-- Asymptotic derivation of `case1Boussinesq2Res` (``) from `scaledDynamicRes`
(`` with `τ = 0`) evaluated on `case1VelocityPotential` (``) up to `O(β ^ 2)`
on `𝓝[>] (0 : ℝ)`. -/
theorem scaledDynamicRes_case1VelocityPotential_sub_boussinesq2_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (η : ℝ → ℝ → ℝ → ℝ)
    {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (A G D x y t : ℝ) :
    (fun β ↦ scaledDynamicRes (A * β) β (G * β) 0
        (case1VelocityPotential β G D f h) η x y t -
      case1Boussinesq2Res (A * β) β (G * β) f η x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) := by
  set P1 : ℝ → ℝ → ℝ → ℝ := case1BottomF 1 G D f h
  set z : ℝ → ℝ := fun β ↦ 1 + A * β * η x y t
  set Rx : ℝ → ℝ := fun β ↦ -(1 / 2) * z β ^ 2 * (deriv3 3 0 0 f x y t + G * deriv3 1 2 0 f x y t) +
    (1 / 24) * β * z β ^ 4 * (deriv3 5 0 0 f x y t + 2 * G * deriv3 3 2 0 f x y t +
      G ^ 2 * deriv3 1 4 0 f x y t) + β * z β * partialX P1 x y t
  set Ry : ℝ → ℝ := fun β ↦ -(1 / 2) * z β ^ 2 * (deriv3 2 1 0 f x y t + G * deriv3 0 3 0 f x y t) +
    (1 / 24) * β * z β ^ 4 * (deriv3 4 1 0 f x y t + 2 * G * deriv3 2 3 0 f x y t +
      G ^ 2 * deriv3 0 5 0 f x y t) + β * z β * partialY P1 x y t
  set Rz : ℝ → ℝ := fun β ↦ -z β * (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t) +
    (1 / 6) * β * z β ^ 3 * (deriv3 4 0 0 f x y t + 2 * G * deriv3 2 2 0 f x y t +
      G ^ 2 * deriv3 0 4 0 f x y t) + β * P1 x y t
  set Q : ℝ → ℝ := fun β ↦ -(1 / 2) * (2 * A * η x y t + A ^ 2 * β * η x y t ^ 2) *
      (deriv3 2 0 1 f x y t + G * deriv3 0 2 1 f x y t) +
    (1 / 24) * z β ^ 4 * (deriv3 4 0 1 f x y t + 2 * G * deriv3 2 2 1 f x y t +
      G ^ 2 * deriv3 0 4 1 f x y t) + z β * partialT P1 x y t +
    (1 / 2) * A * Rx β * (2 * partialX f x y t + β * Rx β) +
    (1 / 2) * A * G * Ry β * (2 * partialY f x y t + β * Ry β) + (1 / 2) * A * Rz β ^ 2
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := Q) (by fun_prop) fun β hβ ↦ ?_
  have hβ0 : β ≠ 0 := hβ.ne'
  rw [scaledDynamicRes_apply, scaledSurfaceTensionExact_apply, case1Boussinesq2Res_apply,
    partial4T_case1VelocityPotential hf hh, partial4X_case1VelocityPotential hf hh,
    partial4Y_case1VelocityPotential hf hh, partial4Z_case1VelocityPotential hf hh,
    case1BottomF_scale β G D f h]
  simp only [partialT_const_mul_apply, partialX_const_mul_apply, partialY_const_mul_apply]
  dsimp only [Q, Rx, Ry, Rz, z, P1]; field_simp [hβ0]; ring

/-! ### (1+1)D Boussinesq Reductions (``–``) and KdV (``) -/

/-- First (1+1)-dimensional Boussinesq residual `` in Case 1. -/
noncomputable def case1Boussinesq1D1Res
    (α β δ : ℝ) (f₁ η₁ : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  partial2Y η₁ x t + deriv2 2 0 f₁ x t +
    α * partial2X (fun x' t' ↦ η₁ x' t' * partial2X f₁ x' t') x t -
    (1 / 6) * β * deriv2 4 0 f₁ x t -
    δ * partial2X (fun x' t' ↦ h₁ x' * partial2X f₁ x' t') x t
theorem case1Boussinesq1D1Res_def (α β δ : ℝ) (f₁ η₁ : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) :
    case1Boussinesq1D1Res α β δ f₁ η₁ h₁ = fun x t ↦
      partial2Y η₁ x t + deriv2 2 0 f₁ x t +
        α * partial2X (fun x' t' ↦ η₁ x' t' * partial2X f₁ x' t') x t -
        (1 / 6) * β * deriv2 4 0 f₁ x t -
        δ * partial2X (fun x' t' ↦ h₁ x' * partial2X f₁ x' t') x t := rfl
@[simp, grind =] theorem case1Boussinesq1D1Res_apply
    (α β δ : ℝ) (f₁ η₁ : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) :
    case1Boussinesq1D1Res α β δ f₁ η₁ h₁ x t =
      partial2Y η₁ x t + deriv2 2 0 f₁ x t +
        α * partial2X (fun x' t' ↦ η₁ x' t' * partial2X f₁ x' t') x t -
        (1 / 6) * β * deriv2 4 0 f₁ x t -
        δ * partial2X (fun x' t' ↦ h₁ x' * partial2X f₁ x' t') x t := rfl

/-- Second (1+1)-dimensional Boussinesq residual `` in Case 1. -/
noncomputable def case1Boussinesq1D2Res (α β : ℝ) (f₁ η₁ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  η₁ x t + partial2Y f₁ x t + (1 / 2) * α * partial2X f₁ x t ^ 2 - (1 / 2) * β * deriv2 2 1 f₁ x t
theorem case1Boussinesq1D2Res_def (α β : ℝ) (f₁ η₁ : ℝ → ℝ → ℝ) :
    case1Boussinesq1D2Res α β f₁ η₁ = fun x t ↦ η₁ x t + partial2Y f₁ x t +
      (1 / 2) * α * partial2X f₁ x t ^ 2 - (1 / 2) * β * deriv2 2 1 f₁ x t := rfl
@[simp, grind =] theorem case1Boussinesq1D2Res_apply
    (α β : ℝ) (f₁ η₁ : ℝ → ℝ → ℝ) (x t : ℝ) :
    case1Boussinesq1D2Res α β f₁ η₁ x t = η₁ x t + partial2Y f₁ x t +
      (1 / 2) * α * partial2X f₁ x t ^ 2 - (1 / 2) * β * deriv2 2 1 f₁ x t := rfl

/-- First (1+1)-dimensional Boussinesq residual `` in terms of `w = f_x`. -/
noncomputable def case1Boussinesq1DW1Res
    (α β δ : ℝ) (w η₁ : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  partial2Y η₁ x t + partial2X w x t + α * partial2X (fun x' t' ↦ η₁ x' t' * w x' t') x t -
    (1 / 6) * β * deriv2 3 0 w x t - δ * partial2X (fun x' t' ↦ h₁ x' * w x' t') x t
theorem case1Boussinesq1DW1Res_def (α β δ : ℝ) (w η₁ : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) :
    case1Boussinesq1DW1Res α β δ w η₁ h₁ = fun x t ↦
      partial2Y η₁ x t + partial2X w x t + α * partial2X (fun x' t' ↦ η₁ x' t' * w x' t') x t -
        (1 / 6) * β * deriv2 3 0 w x t - δ * partial2X (fun x' t' ↦ h₁ x' * w x' t') x t := rfl
@[simp, grind =] theorem case1Boussinesq1DW1Res_apply
    (α β δ : ℝ) (w η₁ : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) :
    case1Boussinesq1DW1Res α β δ w η₁ h₁ x t =
      partial2Y η₁ x t + partial2X w x t + α * partial2X (fun x' t' ↦ η₁ x' t' * w x' t') x t -
        (1 / 6) * β * deriv2 3 0 w x t - δ * partial2X (fun x' t' ↦ h₁ x' * w x' t') x t := rfl

/-- Second (1+1)-dimensional Boussinesq residual `` in terms of `w = f_x`. -/
noncomputable def case1Boussinesq1DW2Res (α β : ℝ) (w η₁ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partial2Y w x t + partial2X η₁ x t + α * w x t * partial2X w x t - (1 / 2) * β * deriv2 2 1 w x t
theorem case1Boussinesq1DW2Res_def (α β : ℝ) (w η₁ : ℝ → ℝ → ℝ) :
    case1Boussinesq1DW2Res α β w η₁ = fun x t ↦ partial2Y w x t + partial2X η₁ x t +
      α * w x t * partial2X w x t - (1 / 2) * β * deriv2 2 1 w x t := rfl
@[simp, grind =] theorem case1Boussinesq1DW2Res_apply (α β : ℝ) (w η₁ : ℝ → ℝ → ℝ) (x t : ℝ) :
    case1Boussinesq1DW2Res α β w η₁ x t = partial2Y w x t + partial2X η₁ x t +
      α * w x t * partial2X w x t - (1 / 2) * β * deriv2 2 1 w x t := rfl

private lemma deriv3_lift1DSurface_pos (nx k nt : ℕ) (u : ℝ → ℝ → ℝ) :
    deriv3 nx (k + 1) nt (lift1DSurface u) = fun _ _ _ ↦ 0 := by
  have h0 := deriv3_lift1DSurface 0 nt u
  rw [deriv3_def, Function.iterate_zero_apply, Function.iterate_zero_apply] at h0
  rw [deriv3_def, h0, Function.iterate_succ_apply, partialY_lift1DSurface]
  have hy : ∀ m, partialY^[m] (fun _ _ _ ↦ (0 : ℝ)) = fun _ _ _ ↦ 0 := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, partialY_const, ih]
  have hx : ∀ m, partialX^[m] (fun _ _ _ ↦ (0 : ℝ)) = fun _ _ _ ↦ 0 := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, partialX_const, ih]
  rw [hy k, hx nx]

/-- Exact (1+1)D reductions of `case1Boussinesq1Res` (``) and `case1Boussinesq2Res`
(``) to ``–`` and ``–``. -/
theorem case1Boussinesq1Res_lift1D
    (α β γ δ : ℝ) (f₁ η₁ : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x y t : ℝ) :
    case1Boussinesq1Res α β γ δ (lift1DSurface f₁) (lift1DSurface η₁)
        (lift1DBathymetry h₁) x y t =
      case1Boussinesq1D1Res α β δ f₁ η₁ h₁ x t := by
  have hprod1 : (fun x' y' t' ↦ lift1DSurface η₁ x' y' t' * partialX (lift1DSurface f₁) x' y' t') =
      lift1DSurface (fun x' t' ↦ η₁ x' t' * partial2X f₁ x' t') := rfl
  have hprod2 : (fun x' y' t' ↦ lift1DBathymetry h₁ x' y' * partialX (lift1DSurface f₁) x' y' t') =
      lift1DSurface (fun x' t' ↦ h₁ x' * partial2X f₁ x' t') := rfl
  rw [case1Boussinesq1Res_apply, case1Boussinesq1D1Res_apply, hprod1, hprod2]
  simp only [partialT_lift1DSurface, partialX_lift1DSurface, partialY_lift1DSurface, mul_zero,
    partialY_const, deriv3_lift1DSurface, deriv3_lift1DSurface_pos, lift1DSurface_apply]
  ring

theorem case1Boussinesq2Res_lift1D
    (α β γ : ℝ) (f₁ η₁ : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case1Boussinesq2Res α β γ (lift1DSurface f₁) (lift1DSurface η₁) x y t =
      case1Boussinesq1D2Res α β f₁ η₁ x t := by
  rw [case1Boussinesq2Res_apply, case1Boussinesq1D2Res_apply]
  simp only [lift1DSurface_apply, partialT_lift1DSurface, partialX_lift1DSurface,
    partialY_lift1DSurface, deriv3_lift1DSurface, deriv3_lift1DSurface_pos]
  ring

private lemma deriv2_succ_zero_eq_partial2X (k : ℕ) (f₁ : ℝ → ℝ → ℝ) :
    deriv2 (k + 1) 0 f₁ = deriv2 k 0 (partial2X f₁) := by
  rw [deriv2_def, deriv2_def, Function.iterate_zero_apply, Function.iterate_zero_apply,
    Function.iterate_succ_apply]

theorem case1Boussinesq1D1Res_eq_w
    (α β δ : ℝ) (f₁ η₁ : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) :
    case1Boussinesq1D1Res α β δ f₁ η₁ h₁ x t =
      case1Boussinesq1DW1Res α β δ (partial2X f₁) η₁ h₁ x t := by
  rw [case1Boussinesq1D1Res_apply, case1Boussinesq1DW1Res_apply,
    deriv2_succ_zero_eq_partial2X 1 f₁, deriv2_succ_zero_eq_partial2X 3 f₁]
  simp [deriv2_def]

theorem partial2X_case1Boussinesq1D2Res
    (α β : ℝ) {f₁ η₁ : ℝ → ℝ → ℝ} (hf₁ : IsSmooth2 f₁) (hη₁ : IsSmooth2 η₁) (x t : ℝ) :
    partial2X (case1Boussinesq1D2Res α β f₁ η₁) x t =
      case1Boussinesq1DW2Res α β (partial2X f₁) η₁ x t := by
  have h3 := (hf₁.partial2X.pow 2).const_mul ((1 / 2) * α)
  have h4 := (hf₁.deriv2 2 1).const_mul ((1 / 2) * β)
  have hd10 : deriv2 1 0 f₁ = partial2X f₁ := by rw [deriv2_def]; rfl
  rw [case1Boussinesq1D2Res_def, partial2X_sub_apply ((hη₁.add hf₁.partial2Y).add h3) h4,
    partial2X_add_apply (hη₁.add hf₁.partial2Y) h3, partial2X_add_apply hη₁ hf₁.partial2Y,
    partial2X_const_mul_apply, partial2X_const_mul_apply, partial2X_sq_apply hf₁.partial2X,
    partial2X_partial2Y_comm hf₁, partial2X_deriv2 2 1 f₁,
    ← deriv2_comm_deriv2 hf₁ 2 1 1 0, hd10, case1Boussinesq1DW2Res_apply]
  ring

theorem partialX_case1Boussinesq2Res_lift1D
    (α β γ : ℝ) {f₁ η₁ : ℝ → ℝ → ℝ} (hf₁ : IsSmooth2 f₁) (hη₁ : IsSmooth2 η₁) (x y t : ℝ) :
    partialX (case1Boussinesq2Res α β γ (lift1DSurface f₁) (lift1DSurface η₁)) x y t =
      case1Boussinesq1DW2Res α β (partial2X f₁) η₁ x t := by
  have hlift : case1Boussinesq2Res α β γ (lift1DSurface f₁) (lift1DSurface η₁) =
      lift1DSurface (case1Boussinesq1D2Res α β f₁ η₁) :=
    ext3 fun x' y' t' ↦ case1Boussinesq2Res_lift1D α β γ f₁ η₁ x' y' t'
  rw [hlift, partialX_lift1DSurface, lift1DSurface_apply,
    partial2X_case1Boussinesq1D2Res α β hf₁ hη₁]

/-- Exact dimensionless generalized KdV residual `` with the dispersion parameter `β`
on `+(1/6) β η_{xxx}`. -/
noncomputable def case1KdVExactRes
    (α β δ : ℝ) (η₁ : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  partial2Y η₁ x t + partial2X η₁ x t + (3 / 2) * α * η₁ x t * partial2X η₁ x t +
    (1 / 6) * β * deriv2 3 0 η₁ x t -
    (1 / 4) * δ * (2 * h₁ x * partial2X η₁ x t + deriv h₁ x * η₁ x t)
theorem case1KdVExactRes_def (α β δ : ℝ) (η₁ : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) :
    case1KdVExactRes α β δ η₁ h₁ = fun x t ↦
      partial2Y η₁ x t + partial2X η₁ x t + (3 / 2) * α * η₁ x t * partial2X η₁ x t +
        (1 / 6) * β * deriv2 3 0 η₁ x t -
        (1 / 4) * δ * (2 * h₁ x * partial2X η₁ x t + deriv h₁ x * η₁ x t) := rfl
@[simp, grind =] theorem case1KdVExactRes_apply
    (α β δ : ℝ) (η₁ : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) :
    case1KdVExactRes α β δ η₁ h₁ x t =
      partial2Y η₁ x t + partial2X η₁ x t + (3 / 2) * α * η₁ x t * partial2X η₁ x t +
        (1 / 6) * β * deriv2 3 0 η₁ x t -
        (1 / 4) * δ * (2 * h₁ x * partial2X η₁ x t + deriv h₁ x * η₁ x t) := rfl

/-- Generalized KdV residual `` as printed in Section 3 (line 210), omitting the
dispersion parameter `β` on `+(1/6) η_{xxx}`. -/
noncomputable def case1KdVPaperRes
    (α δ : ℝ) (η₁ : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  partial2Y η₁ x t + partial2X η₁ x t + (3 / 2) * α * η₁ x t * partial2X η₁ x t +
    (1 / 6) * deriv2 3 0 η₁ x t - (1 / 4) * δ * (2 * h₁ x * partial2X η₁ x t + deriv h₁ x * η₁ x t)
theorem case1KdVPaperRes_def (α δ : ℝ) (η₁ : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) :
    case1KdVPaperRes α δ η₁ h₁ = fun x t ↦
      partial2Y η₁ x t + partial2X η₁ x t + (3 / 2) * α * η₁ x t * partial2X η₁ x t +
        (1 / 6) * deriv2 3 0 η₁ x t -
        (1 / 4) * δ * (2 * h₁ x * partial2X η₁ x t + deriv h₁ x * η₁ x t) := rfl
@[simp, grind =] theorem case1KdVPaperRes_apply
    (α δ : ℝ) (η₁ : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) :
    case1KdVPaperRes α δ η₁ h₁ x t =
      partial2Y η₁ x t + partial2X η₁ x t + (3 / 2) * α * η₁ x t * partial2X η₁ x t +
        (1 / 6) * deriv2 3 0 η₁ x t -
        (1 / 4) * δ * (2 * h₁ x * partial2X η₁ x t + deriv h₁ x * η₁ x t) := rfl

/-- Unidirectional velocity reconstruction `w = η - (1/4) α η² + (1/3) β η_{xx} + (1/2) δ h η`
making `` and `` compatible with ``. -/
noncomputable def case1UnidirectionalW
    (α β δ : ℝ) (η₁ : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  η₁ x t - (1 / 4) * α * η₁ x t ^ 2 + (1 / 3) * β * deriv2 2 0 η₁ x t + (1 / 2) * δ * h₁ x * η₁ x t
theorem case1UnidirectionalW_def (α β δ : ℝ) (η₁ : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) :
    case1UnidirectionalW α β δ η₁ h₁ = fun x t ↦ η₁ x t - (1 / 4) * α * η₁ x t ^ 2 +
      (1 / 3) * β * deriv2 2 0 η₁ x t + (1 / 2) * δ * h₁ x * η₁ x t := rfl
@[simp, grind =] theorem case1UnidirectionalW_apply
    (α β δ : ℝ) (η₁ : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) :
    case1UnidirectionalW α β δ η₁ h₁ x t = η₁ x t - (1 / 4) * α * η₁ x t ^ 2 +
      (1 / 3) * β * deriv2 2 0 η₁ x t + (1 / 2) * δ * h₁ x * η₁ x t := rfl

private lemma isSmooth2_case1UnidirectionalW
    {η₁ : ℝ → ℝ → ℝ} (hη₁ : IsSmooth2 η₁) {h₁ : ℝ → ℝ} (hh₁ : IsSmooth1 h₁)
    (α β δ : ℝ) : IsSmooth2 (case1UnidirectionalW α β δ η₁ h₁) := by
  rw [case1UnidirectionalW_def]
  exact ((hη₁.sub ((hη₁.pow 2).const_mul ((1 / 4) * α))).add
    ((hη₁.deriv2 2 0).const_mul ((1 / 3) * β))).add
    ((hh₁.lift1DBathymetry.const_mul ((1 / 2) * δ)).mul hη₁)

private lemma partial2X_case1UnidirectionalW
    {η₁ : ℝ → ℝ → ℝ} (hη₁ : IsSmooth2 η₁) {h₁ : ℝ → ℝ} (hh₁ : IsSmooth1 h₁)
    (α β δ x t : ℝ) :
    partial2X (case1UnidirectionalW α β δ η₁ h₁) x t =
      partial2X η₁ x t - (1 / 2) * α * η₁ x t * partial2X η₁ x t +
        (1 / 3) * β * deriv2 3 0 η₁ x t +
        (1 / 2) * δ * (deriv h₁ x * η₁ x t + h₁ x * partial2X η₁ x t) := by
  have h2 := (hη₁.pow 2).const_mul ((1 / 4) * α)
  have h3 := (hη₁.deriv2 2 0).const_mul ((1 / 3) * β)
  have h4 := (hh₁.lift1DBathymetry.const_mul ((1 / 2) * δ)).mul hη₁
  have hl : case1UnidirectionalW α β δ η₁ h₁ = fun x t ↦
      η₁ x t - (1 / 4) * α * η₁ x t ^ 2 + (1 / 3) * β * deriv2 2 0 η₁ x t +
        (1 / 2) * δ * lift1DBathymetry h₁ x t * η₁ x t := rfl
  rw [hl, partial2X_add_apply ((hη₁.sub h2).add h3) h4,
    partial2X_add_apply (hη₁.sub h2) h3, partial2X_sub_apply hη₁ h2,
    partial2X_const_mul_apply, partial2X_const_mul_apply,
    partial2X_sq_apply hη₁, partial2X_deriv2 2 0 η₁,
    partial2X_mul_apply (hh₁.lift1DBathymetry.const_mul ((1 / 2) * δ)) hη₁,
    partial2X_const_mul_apply, partial2X_lift1DBathymetry,
    lift1DBathymetry_apply, lift1DBathymetry_apply]
  ring

private lemma partial2Y_case1UnidirectionalW
    {η₁ : ℝ → ℝ → ℝ} (hη₁ : IsSmooth2 η₁) {h₁ : ℝ → ℝ} (hh₁ : IsSmooth1 h₁)
    (α β δ x t : ℝ) :
    partial2Y (case1UnidirectionalW α β δ η₁ h₁) x t =
      partial2Y η₁ x t - (1 / 2) * α * η₁ x t * partial2Y η₁ x t +
        (1 / 3) * β * deriv2 2 1 η₁ x t + (1 / 2) * δ * h₁ x * partial2Y η₁ x t := by
  have h2 := (hη₁.pow 2).const_mul ((1 / 4) * α)
  have h3 := (hη₁.deriv2 2 0).const_mul ((1 / 3) * β)
  have h4 := (hh₁.lift1DBathymetry.const_mul ((1 / 2) * δ)).mul hη₁
  have hl : case1UnidirectionalW α β δ η₁ h₁ = fun x t ↦
      η₁ x t - (1 / 4) * α * η₁ x t ^ 2 + (1 / 3) * β * deriv2 2 0 η₁ x t +
        (1 / 2) * δ * lift1DBathymetry h₁ x t * η₁ x t := rfl
  rw [hl, partial2Y_add_apply ((hη₁.sub h2).add h3) h4,
    partial2Y_add_apply (hη₁.sub h2) h3, partial2Y_sub_apply hη₁ h2,
    partial2Y_const_mul_apply, partial2Y_const_mul_apply,
    partial2Y_sq_apply hη₁, partial2Y_deriv2 hη₁ 2 0,
    partial2Y_mul_apply (hh₁.lift1DBathymetry.const_mul ((1 / 2) * δ)) hη₁,
    partial2Y_const_mul_apply, partial2Y_lift1DBathymetry, lift1DBathymetry_apply]
  ring

private lemma deriv2_three_zero_case1UnidirectionalW
    {η₁ : ℝ → ℝ → ℝ} (hη₁ : IsSmooth2 η₁) {h₁ : ℝ → ℝ} (hh₁ : IsSmooth1 h₁)
    (hh₁_lin : ∀ x, deriv (deriv h₁) x = 0) (α β δ x t : ℝ) :
    deriv2 3 0 (case1UnidirectionalW α β δ η₁ h₁) x t =
      deriv2 3 0 η₁ x t -
        (1 / 2) * α * (3 * partial2X η₁ x t * deriv2 2 0 η₁ x t + η₁ x t * deriv2 3 0 η₁ x t) +
        (1 / 3) * β * deriv2 5 0 η₁ x t +
        (1 / 2) * δ * (3 * deriv h₁ x * deriv2 2 0 η₁ x t + h₁ x * deriv2 3 0 η₁ x t) := by
  have h1 : partial2X (case1UnidirectionalW α β δ η₁ h₁) = fun x' t' ↦
      partial2X η₁ x' t' - (1 / 2) * α * (η₁ x' t' * partial2X η₁ x' t') +
        (1 / 3) * β * deriv2 3 0 η₁ x' t' +
        (1 / 2) * δ * (lift1DBathymetry (deriv h₁) x' t' * η₁ x' t' +
          lift1DBathymetry h₁ x' t' * partial2X η₁ x' t') :=
    ext2 fun _ _ ↦ by
      rw [partial2X_case1UnidirectionalW hη₁ hh₁, lift1DBathymetry_apply, lift1DBathymetry_apply]
      ring
  have hs2 := (hη₁.mul hη₁.partial2X).const_mul ((1 / 2) * α)
  have hs3 := (hη₁.deriv2 3 0).const_mul ((1 / 3) * β)
  have hs4 := ((hh₁.deriv.lift1DBathymetry.mul hη₁).add
    (hh₁.lift1DBathymetry.mul hη₁.partial2X)).const_mul ((1 / 2) * δ)
  have h2 : partial2X (partial2X (case1UnidirectionalW α β δ η₁ h₁)) = fun x' t' ↦
      deriv2 2 0 η₁ x' t' -
        (1 / 2) * α * (partial2X η₁ x' t' ^ 2 + η₁ x' t' * deriv2 2 0 η₁ x' t') +
        (1 / 3) * β * deriv2 4 0 η₁ x' t' +
        (1 / 2) * δ * (2 * lift1DBathymetry (deriv h₁) x' t' * partial2X η₁ x' t' +
          lift1DBathymetry h₁ x' t' * deriv2 2 0 η₁ x' t') := ext2 fun x' _ ↦ by
    rw [h1, partial2X_add_apply ((hη₁.partial2X.sub hs2).add hs3) hs4,
      partial2X_add_apply (hη₁.partial2X.sub hs2) hs3, partial2X_sub_apply hη₁.partial2X hs2,
      partial2X_const_mul_apply, partial2X_const_mul_apply, partial2X_const_mul_apply,
      partial2X_add_apply (hh₁.deriv.lift1DBathymetry.mul hη₁)
        (hh₁.lift1DBathymetry.mul hη₁.partial2X),
      partial2X_mul_apply hη₁ hη₁.partial2X, partial2X_mul_apply hh₁.deriv.lift1DBathymetry hη₁,
      partial2X_mul_apply hh₁.lift1DBathymetry hη₁.partial2X, partial2X_lift1DBathymetry,
      partial2X_lift1DBathymetry, lift1DBathymetry_apply, lift1DBathymetry_apply, hh₁_lin x',
      partial2X_deriv2 3 0 η₁]
    simp only [deriv2_def, Function.iterate_succ_apply', Function.iterate_zero_apply]; ring
  have ht2 := ((hη₁.partial2X.pow 2).add (hη₁.mul (hη₁.deriv2 2 0))).const_mul ((1 / 2) * α)
  have ht3 := (hη₁.deriv2 4 0).const_mul ((1 / 3) * β)
  have ht4a := (hh₁.deriv.lift1DBathymetry.const_mul 2).mul hη₁.partial2X
  have ht4b := hh₁.lift1DBathymetry.mul (hη₁.deriv2 2 0)
  rw [show deriv2 3 0 (case1UnidirectionalW α β δ η₁ h₁) =
      partial2X (partial2X (partial2X (case1UnidirectionalW α β δ η₁ h₁))) by rw [deriv2_def]; rfl,
    h2, partial2X_add_apply (((hη₁.deriv2 2 0).sub ht2).add ht3)
      ((ht4a.add ht4b).const_mul ((1 / 2) * δ)),
    partial2X_add_apply ((hη₁.deriv2 2 0).sub ht2) ht3, partial2X_sub_apply (hη₁.deriv2 2 0) ht2,
    partial2X_const_mul_apply, partial2X_const_mul_apply, partial2X_const_mul_apply,
    partial2X_add_apply (hη₁.partial2X.pow 2) (hη₁.mul (hη₁.deriv2 2 0)),
    partial2X_add_apply ht4a ht4b, partial2X_sq_apply hη₁.partial2X,
    partial2X_mul_apply hη₁ (hη₁.deriv2 2 0),
    partial2X_mul_apply (hh₁.deriv.lift1DBathymetry.const_mul 2) hη₁.partial2X,
    partial2X_const_mul_apply, partial2X_mul_apply hh₁.lift1DBathymetry (hη₁.deriv2 2 0),
    partial2X_lift1DBathymetry, partial2X_lift1DBathymetry,
    partial2X_deriv2 2 0 η₁, partial2X_deriv2 4 0 η₁]
  simp only [deriv2_def, Function.iterate_succ_apply', Function.iterate_zero_apply,
    lift1DBathymetry_apply, hh₁_lin x]; ring

private lemma deriv2_two_one_case1UnidirectionalW
    {η₁ : ℝ → ℝ → ℝ} (hη₁ : IsSmooth2 η₁) {h₁ : ℝ → ℝ} (hh₁ : IsSmooth1 h₁)
    (hh₁_lin : ∀ x, deriv (deriv h₁) x = 0) (α β δ x t : ℝ) :
    deriv2 2 1 (case1UnidirectionalW α β δ η₁ h₁) x t =
      deriv2 2 1 η₁ x t -
        (1 / 2) * α * (deriv2 2 0 η₁ x t * partial2Y η₁ x t +
          2 * partial2X η₁ x t * deriv2 1 1 η₁ x t + η₁ x t * deriv2 2 1 η₁ x t) +
        (1 / 3) * β * deriv2 4 1 η₁ x t +
        (1 / 2) * δ * (2 * deriv h₁ x * deriv2 1 1 η₁ x t + h₁ x * deriv2 2 1 η₁ x t) := by
  have hy : partial2Y (case1UnidirectionalW α β δ η₁ h₁) = fun x' t' ↦
      partial2Y η₁ x' t' - (1 / 2) * α * (η₁ x' t' * partial2Y η₁ x' t') +
        (1 / 3) * β * deriv2 2 1 η₁ x' t' +
        (1 / 2) * δ * (lift1DBathymetry h₁ x' t' * partial2Y η₁ x' t') :=
    ext2 fun _ _ ↦ by rw [partial2Y_case1UnidirectionalW hη₁ hh₁, lift1DBathymetry_apply]; ring
  have hs2 := (hη₁.mul hη₁.partial2Y).const_mul ((1 / 2) * α)
  have hs3 := (hη₁.deriv2 2 1).const_mul ((1 / 3) * β)
  have hs4 := (hh₁.lift1DBathymetry.mul hη₁.partial2Y).const_mul ((1 / 2) * δ)
  have hxy : partial2X (partial2Y (case1UnidirectionalW α β δ η₁ h₁)) = fun x' t' ↦
      deriv2 1 1 η₁ x' t' -
        (1 / 2) * α * (partial2X η₁ x' t' * partial2Y η₁ x' t' + η₁ x' t' * deriv2 1 1 η₁ x' t') +
        (1 / 3) * β * deriv2 3 1 η₁ x' t' +
        (1 / 2) * δ * (lift1DBathymetry (deriv h₁) x' t' * partial2Y η₁ x' t' +
          lift1DBathymetry h₁ x' t' * deriv2 1 1 η₁ x' t') := ext2 fun _ _ ↦ by
    rw [hy, partial2X_add_apply ((hη₁.partial2Y.sub hs2).add hs3) hs4,
      partial2X_add_apply (hη₁.partial2Y.sub hs2) hs3, partial2X_sub_apply hη₁.partial2Y hs2,
      partial2X_const_mul_apply, partial2X_const_mul_apply, partial2X_const_mul_apply,
      partial2X_mul_apply hη₁ hη₁.partial2Y,
      partial2X_mul_apply hh₁.lift1DBathymetry hη₁.partial2Y,
      partial2X_lift1DBathymetry, lift1DBathymetry_apply, partial2X_deriv2 2 1 η₁]
    simp [deriv2_def]
  have ht2 := ((hη₁.partial2X.mul hη₁.partial2Y).add (hη₁.mul (hη₁.deriv2 1 1))).const_mul
    ((1 / 2) * α)
  have ht3 := (hη₁.deriv2 3 1).const_mul ((1 / 3) * β)
  have ht4a := hh₁.deriv.lift1DBathymetry.mul hη₁.partial2Y
  have ht4b := hh₁.lift1DBathymetry.mul (hη₁.deriv2 1 1)
  rw [show deriv2 2 1 (case1UnidirectionalW α β δ η₁ h₁) =
      partial2X (partial2X (partial2Y (case1UnidirectionalW α β δ η₁ h₁))) by rw [deriv2_def]; rfl,
    hxy, partial2X_add_apply (((hη₁.deriv2 1 1).sub ht2).add ht3)
      ((ht4a.add ht4b).const_mul ((1 / 2) * δ)),
    partial2X_add_apply ((hη₁.deriv2 1 1).sub ht2) ht3, partial2X_sub_apply (hη₁.deriv2 1 1) ht2,
    partial2X_const_mul_apply, partial2X_const_mul_apply, partial2X_const_mul_apply,
    partial2X_add_apply (hη₁.partial2X.mul hη₁.partial2Y) (hη₁.mul (hη₁.deriv2 1 1)),
    partial2X_add_apply ht4a ht4b, partial2X_mul_apply hη₁.partial2X hη₁.partial2Y,
    partial2X_mul_apply hη₁ (hη₁.deriv2 1 1),
    partial2X_mul_apply hh₁.deriv.lift1DBathymetry hη₁.partial2Y,
    partial2X_mul_apply hh₁.lift1DBathymetry (hη₁.deriv2 1 1),
    partial2X_lift1DBathymetry, partial2X_lift1DBathymetry,
    partial2X_deriv2 1 1 η₁, partial2X_deriv2 3 1 η₁]
  simp only [deriv2_def, Function.iterate_succ_apply', Function.iterate_zero_apply,
    lift1DBathymetry_apply, hh₁_lin x]; ring

/-- Componentwise unidirectional reduction of `` and `` on
`w = case1UnidirectionalW (A * β) β (D * β) η₁ h₁` for a right-going wave (`η_t + η_x = 0`) over
piecewise-linear bathymetry (`h₁'' = 0`) up to `O(β ^ 2)` on `𝓝[>] (0 : ℝ)`. -/
theorem case1KdV_unidirectional_system_isBigO
    {η₁ : ℝ → ℝ → ℝ} (hη₁ : IsSmooth2 η₁)
    (hwave : ∀ x t, partial2Y η₁ x t + partial2X η₁ x t = 0)
    {h₁ : ℝ → ℝ} (hh₁ : IsSmooth1 h₁) (hh₁_lin : ∀ x, deriv (deriv h₁) x = 0)
    (A D x t : ℝ) :
    (fun β ↦ case1Boussinesq1DW1Res (A * β) β (D * β)
        (case1UnidirectionalW (A * β) β (D * β) η₁ h₁) η₁ h₁ x t -
      (case1KdVExactRes (A * β) β (D * β) η₁ h₁ x t -
        (1 / 4) * (D * β) * deriv h₁ x * η₁ x t))
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) ∧
    (fun β ↦ case1Boussinesq1DW2Res (A * β) β
        (case1UnidirectionalW (A * β) β (D * β) η₁ h₁) η₁ x t -
      (case1KdVExactRes (A * β) β (D * β) η₁ h₁ x t +
        (1 / 4) * (D * β) * deriv h₁ x * η₁ x t))
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) := by
  have ht_eq : partial2Y η₁ = fun x' t' ↦ -partial2X η₁ x' t' :=
    ext2 fun x' t' ↦ eq_neg_of_add_eq_zero_left (hwave x' t')
  have h21_eq : deriv2 2 1 η₁ x t = -deriv2 3 0 η₁ x t := by
    have hstep : deriv2 2 1 η₁ = partial2X (partial2X (partial2Y η₁)) := by rw [deriv2_def]; rfl
    rw [hstep, ht_eq]
    simp [deriv2_def]
  refine ⟨?_, ?_⟩
  · set Q1 : ℝ → ℝ := fun _ ↦
      A * (partial2X η₁ x t * (-(1 / 4) * A * η₁ x t ^ 2 + (1 / 3) * deriv2 2 0 η₁ x t +
            (1 / 2) * D * h₁ x * η₁ x t) +
          η₁ x t * (-(1 / 2) * A * η₁ x t * partial2X η₁ x t + (1 / 3) * deriv2 3 0 η₁ x t +
            (1 / 2) * D * (deriv h₁ x * η₁ x t + h₁ x * partial2X η₁ x t))) -
      (1 / 6) * (-(1 / 2) * A * (3 * partial2X η₁ x t * deriv2 2 0 η₁ x t +
            η₁ x t * deriv2 3 0 η₁ x t) +
          (1 / 3) * deriv2 5 0 η₁ x t +
          (1 / 2) * D * (3 * deriv h₁ x * deriv2 2 0 η₁ x t + h₁ x * deriv2 3 0 η₁ x t)) -
      D * (deriv h₁ x * (-(1 / 4) * A * η₁ x t ^ 2 + (1 / 3) * deriv2 2 0 η₁ x t +
            (1 / 2) * D * h₁ x * η₁ x t) +
          h₁ x * (-(1 / 2) * A * η₁ x t * partial2X η₁ x t + (1 / 3) * deriv2 3 0 η₁ x t +
            (1 / 2) * D * (deriv h₁ x * η₁ x t + h₁ x * partial2X η₁ x t)))
    refine isBigO_pow_nhdsGT_of_eq_mul (Q := Q1) continuousAt_const fun β _ ↦ ?_
    have hw := isSmooth2_case1UnidirectionalW hη₁ hh₁ (A * β) β (D * β)
    have hl : (fun x' t' ↦ h₁ x' * case1UnidirectionalW (A * β) β (D * β) η₁ h₁ x' t') =
        fun x' t' ↦ lift1DBathymetry h₁ x' t' *
          case1UnidirectionalW (A * β) β (D * β) η₁ h₁ x' t' := rfl
    rw [case1Boussinesq1DW1Res_apply, case1KdVExactRes_apply, hl,
      partial2X_mul_apply hη₁ hw, partial2X_mul_apply hh₁.lift1DBathymetry hw,
      partial2X_lift1DBathymetry, lift1DBathymetry_apply, lift1DBathymetry_apply,
      case1UnidirectionalW_apply, partial2X_case1UnidirectionalW hη₁ hh₁,
      deriv2_three_zero_case1UnidirectionalW hη₁ hh₁ hh₁_lin]
    dsimp only [Q1]; ring
  · set Q2 : ℝ → ℝ := fun β ↦
      A * ((η₁ x t + β * (-(1 / 4) * A * η₁ x t ^ 2 + (1 / 3) * deriv2 2 0 η₁ x t +
              (1 / 2) * D * h₁ x * η₁ x t)) *
            (-(1 / 2) * A * η₁ x t * partial2X η₁ x t + (1 / 3) * deriv2 3 0 η₁ x t +
              (1 / 2) * D * (deriv h₁ x * η₁ x t + h₁ x * partial2X η₁ x t)) +
          (-(1 / 4) * A * η₁ x t ^ 2 + (1 / 3) * deriv2 2 0 η₁ x t +
            (1 / 2) * D * h₁ x * η₁ x t) * partial2X η₁ x t) -
      (1 / 2) * (-(1 / 2) * A * (deriv2 2 0 η₁ x t * partial2Y η₁ x t +
            2 * partial2X η₁ x t * deriv2 1 1 η₁ x t + η₁ x t * deriv2 2 1 η₁ x t) +
          (1 / 3) * deriv2 4 1 η₁ x t +
          (1 / 2) * D * (2 * deriv h₁ x * deriv2 1 1 η₁ x t + h₁ x * deriv2 2 1 η₁ x t))
    refine isBigO_pow_nhdsGT_of_eq_mul (Q := Q2) (by fun_prop) fun β _ ↦ ?_
    dsimp only [Q2]
    rw [case1Boussinesq1DW2Res_apply, case1KdVExactRes_apply,
      case1UnidirectionalW_apply, partial2Y_case1UnidirectionalW hη₁ hh₁,
      partial2X_case1UnidirectionalW hη₁ hh₁,
      deriv2_two_one_case1UnidirectionalW hη₁ hh₁ hh₁_lin, congr_fun (congr_fun ht_eq x) t, h21_eq]
    ring

/-- Symmetric average of `` and `` eliminates the `±(1/4) δ h_x η`
compatibility splitting and yields the generalized KdV residual `case1KdVExactRes` (``)
up to `O(β ^ 2)` on `𝓝[>] (0 : ℝ)`. -/
theorem case1KdV_unidirectional_avg_isBigO
    {η₁ : ℝ → ℝ → ℝ} (hη₁ : IsSmooth2 η₁)
    (hwave : ∀ x t, partial2Y η₁ x t + partial2X η₁ x t = 0)
    {h₁ : ℝ → ℝ} (hh₁ : IsSmooth1 h₁) (hh₁_lin : ∀ x, deriv (deriv h₁) x = 0)
    (A D x t : ℝ) :
    (fun β ↦ (1 / 2) *
        (case1Boussinesq1DW1Res (A * β) β (D * β)
            (case1UnidirectionalW (A * β) β (D * β) η₁ h₁) η₁ h₁ x t +
          case1Boussinesq1DW2Res (A * β) β
            (case1UnidirectionalW (A * β) β (D * β) η₁ h₁) η₁ x t) -
      case1KdVExactRes (A * β) β (D * β) η₁ h₁ x t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) := by
  obtain ⟨h1, h2⟩ := case1KdV_unidirectional_system_isBigO hη₁ hwave hh₁ hh₁_lin A D x t
  refine ((h1.add h2).const_mul_left (1 / 2)).congr' (Filter.Eventually.of_forall fun β ↦ ?_)
    EventuallyEq.rfl
  dsimp only; ring

/-- On the smooth profile `η₁(x, t) = x ^ 3` and flat bottom `h₁(x) = 0`, whenever `β ≠ 1`,
`case1KdVExactRes` differs at `(0, 0)` from the printed `case1KdVPaperRes` (``). -/
theorem kdvg_beta_misprint_counterexample {α β δ : ℝ} (hβ1 : β ≠ 1) :
    let η₁ : ℝ → ℝ → ℝ := fun x _ ↦ x ^ 3
    let h₁ : ℝ → ℝ := fun _ ↦ 0
    IsSmooth2 η₁ ∧ IsSmooth1 h₁ ∧
      case1KdVExactRes α β δ η₁ h₁ 0 0 ≠ case1KdVPaperRes α δ η₁ h₁ 0 0 := by
  dsimp only; set η₁ : ℝ → ℝ → ℝ := fun x _ ↦ x ^ 3; set h₁ : ℝ → ℝ := fun _ ↦ 0
  refine ⟨isSmooth2_fst.pow 3, IsSmooth1.const 0, ?_⟩
  have hid : ∀ x t, partial2X (fun x' _ ↦ x') x t = 1 := fun x _ ↦ by
    rw [partial2X_apply]; exact deriv_id x
  have hx1 : partial2X η₁ = fun x _ ↦ 3 * x ^ 2 := ext2 fun x t ↦ by
    simpa [η₁, hid x t] using partial2X_pow_apply isSmooth2_fst 3 x t
  have hx2 : partial2X (partial2X η₁) = fun x _ ↦ 6 * x := ext2 fun x t ↦ by
    rw [hx1, partial2X_const_mul_apply, partial2X_sq_apply isSmooth2_fst, hid x t]; ring
  have hx3 : deriv2 3 0 η₁ 0 0 = 6 := by
    have hstep : deriv2 3 0 η₁ = partial2X (partial2X (partial2X η₁)) := by rw [deriv2_def]; rfl
    rw [hstep, hx2, partial2X_const_mul_apply, hid 0 0]; ring
  have hy1 : partial2Y η₁ 0 0 = 0 := by rw [partial2Y_apply]; exact deriv_const 0 (0 ^ 3)
  rw [case1KdVExactRes_apply, case1KdVPaperRes_apply, hy1,
    show partial2X η₁ 0 0 = 0 by rw [hx1]; ring, hx3, show deriv h₁ 0 = 0 from deriv_const 0 0]
  dsimp only [h₁]; intro heq; apply hβ1; linarith

/-! ### Single Wave Equation for `f` (``–``) -/

/-- Surface elevation reconstruction `η` from `f` via `` (``). -/
noncomputable def case1SurfaceFromF (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  -(partialT f x y t + (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
    (1 / 2) * β * (deriv3 2 0 1 f x y t + (γ / β) * deriv3 0 2 1 f x y t))
theorem case1SurfaceFromF_def (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    case1SurfaceFromF α β γ f = fun x y t ↦
      -(partialT f x y t + (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
        (1 / 2) * β * (deriv3 2 0 1 f x y t + (γ / β) * deriv3 0 2 1 f x y t)) := rfl
@[simp, grind =] theorem case1SurfaceFromF_apply
    (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case1SurfaceFromF α β γ f x y t =
      -(partialT f x y t + (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
        (1 / 2) * β * (deriv3 2 0 1 f x y t + (γ / β) * deriv3 0 2 1 f x y t)) := rfl

/-- Smoothness closure of `case1SurfaceFromF` and exact vanishing of `case1Boussinesq2Res`. -/
theorem IsSmooth3.case1SurfaceFromF {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (α β γ : ℝ) :
    IsSmooth3 (case1SurfaceFromF α β γ f) := by
  rw [case1SurfaceFromF_def]
  exact ((hf.partialT.add (((hf.partialX.pow 2).add
      ((hf.partialY.pow 2).const_mul (γ / β))).const_mul ((1 / 2) * α))).sub
    (((hf.deriv3 2 0 1).add ((hf.deriv3 0 2 1).const_mul (γ / β))).const_mul ((1 / 2) * β))).neg

/-- Exact vanishing of `case1Boussinesq2Res` (``) at `η = case1SurfaceFromF`
(``). -/
theorem case1Boussinesq2Res_case1SurfaceFromF
    (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case1Boussinesq2Res α β γ f (case1SurfaceFromF α β γ f) x y t = 0 := by
  rw [case1Boussinesq2Res_apply, case1SurfaceFromF_apply]; ring

/-- Unsimplified first-order single wave residual `` obtained by substituting
`` into ``. -/
noncomputable def case1WaveRawRes
    (α β γ δ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t - deriv3 0 0 2 f x y t -
    α * (partialT f x y t * (deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t) +
      partialT (fun x' y' t' ↦
        partialX f x' y' t' ^ 2 + (γ / β) * partialY f x' y' t' ^ 2) x y t) -
    β * ((1 / 6) * (deriv3 4 0 0 f x y t + 2 * (γ / β) * deriv3 2 2 0 f x y t +
        (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
      (1 / 2) * (deriv3 2 0 2 f x y t + (γ / β) * deriv3 0 2 2 f x y t)) -
    δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
      (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t)
theorem case1WaveRawRes_def (α β γ δ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case1WaveRawRes α β γ δ f h = fun x y t ↦
      deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t - deriv3 0 0 2 f x y t -
        α * (partialT f x y t * (deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t) +
          partialT (fun x' y' t' ↦
            partialX f x' y' t' ^ 2 + (γ / β) * partialY f x' y' t' ^ 2) x y t) -
        β * ((1 / 6) * (deriv3 4 0 0 f x y t + 2 * (γ / β) * deriv3 2 2 0 f x y t +
            (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
          (1 / 2) * (deriv3 2 0 2 f x y t + (γ / β) * deriv3 0 2 2 f x y t)) -
        δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
          (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := rfl
@[simp, grind =] theorem case1WaveRawRes_apply
    (α β γ δ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case1WaveRawRes α β γ δ f h x y t =
      deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t - deriv3 0 0 2 f x y t -
        α * (partialT f x y t * (deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t) +
          partialT (fun x' y' t' ↦
            partialX f x' y' t' ^ 2 + (γ / β) * partialY f x' y' t' ^ 2) x y t) -
        β * ((1 / 6) * (deriv3 4 0 0 f x y t + 2 * (γ / β) * deriv3 2 2 0 f x y t +
            (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
          (1 / 2) * (deriv3 2 0 2 f x y t + (γ / β) * deriv3 0 2 2 f x y t)) -
        δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
          (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := rfl

/-- Zeroth-order wave residual `f_{xx} + (γ / β) f_{yy} - f_{tt}` deduced from ``. -/
noncomputable def case1ZerothWaveRes (β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t - deriv3 0 0 2 f x y t
theorem case1ZerothWaveRes_def (β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    case1ZerothWaveRes β γ f = fun x y t ↦
      deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t - deriv3 0 0 2 f x y t := rfl
@[simp, grind =] theorem case1ZerothWaveRes_apply (β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case1ZerothWaveRes β γ f x y t =
      deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t - deriv3 0 0 2 f x y t := rfl

/-- Zeroth-order Boussinesq elimination (``): `η_t + f_{xx} + (γ / β) f_{yy} = 0` and
`η + f_t = 0` imply `case1ZerothWaveRes β γ f = 0`. -/
theorem case1ZerothWaveRes_eq_zero_of_zeroth_boussinesq
    {β γ : ℝ} {f η : ℝ → ℝ → ℝ → ℝ}
    (h1 : ∀ x y t, partialT η x y t + deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t = 0)
    (h2 : ∀ x y t, η x y t + partialT f x y t = 0) (x y t : ℝ) :
    case1ZerothWaveRes β γ f x y t = 0 := by
  have hη : η = fun x' y' t' ↦ -partialT f x' y' t' :=
    ext3 fun x' y' t' ↦ eq_neg_of_add_eq_zero_left (h2 x' y' t')
  have h1' := h1 x y t
  rw [hη, partialT_neg_apply, ← deriv3_zero_zero_two] at h1'
  rw [case1ZerothWaveRes_apply]; linarith

/-- Simplified first-order single wave residual `` for `f` in Case 1. -/
noncomputable def case1WaveEqRes
    (α β γ δ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t - deriv3 0 0 2 f x y t -
    α * (partialT f x y t * (deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t) +
      partialT (fun x' y' t' ↦
        partialX f x' y' t' ^ 2 + (γ / β) * partialY f x' y' t' ^ 2) x y t) +
    (1 / 3) * β * (deriv3 4 0 0 f x y t + 2 * (γ / β) * deriv3 2 2 0 f x y t +
      (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
    δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
      (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t)
theorem case1WaveEqRes_def (α β γ δ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case1WaveEqRes α β γ δ f h = fun x y t ↦
      deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t - deriv3 0 0 2 f x y t -
        α * (partialT f x y t * (deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t) +
          partialT (fun x' y' t' ↦
            partialX f x' y' t' ^ 2 + (γ / β) * partialY f x' y' t' ^ 2) x y t) +
        (1 / 3) * β * (deriv3 4 0 0 f x y t + 2 * (γ / β) * deriv3 2 2 0 f x y t +
          (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
        δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
          (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := rfl
@[simp, grind =] theorem case1WaveEqRes_apply
    (α β γ δ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case1WaveEqRes α β γ δ f h x y t =
      deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t - deriv3 0 0 2 f x y t -
        α * (partialT f x y t * (deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t) +
          partialT (fun x' y' t' ↦
            partialX f x' y' t' ^ 2 + (γ / β) * partialY f x' y' t' ^ 2) x y t) +
        (1 / 3) * β * (deriv3 4 0 0 f x y t + 2 * (γ / β) * deriv3 2 2 0 f x y t +
          (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
        δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
          (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := rfl

/-- Explicit time derivative of `f_x ^ 2 + (γ / β) * f_y ^ 2` appearing in `` and
``. -/
theorem partialT_gradSq_eq {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (β γ x y t : ℝ) :
    partialT (fun x' y' t' ↦
      partialX f x' y' t' ^ 2 + (γ / β) * partialY f x' y' t' ^ 2) x y t =
    2 * partialX f x y t * deriv3 1 0 1 f x y t +
      2 * (γ / β) * partialY f x y t * deriv3 0 1 1 f x y t := by
  rw [partialT_add_apply (hf.partialX.pow 2) ((hf.partialY.pow 2).const_mul (γ / β)),
    partialT_const_mul_apply, partialT_sq_apply hf.partialX, partialT_sq_apply hf.partialY,
    ← partialX_partialT_comm hf, ← partialY_partialT_comm hf,
    ← deriv3_one_zero_one, ← deriv3_zero_one_one]
  ring

private noncomputable abbrev case1SurfaceFirstOrder
    (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  -(1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) +
    (1 / 2) * β * (deriv3 2 0 1 f x y t + (γ / β) * deriv3 0 2 1 f x y t)

private lemma isSmooth3_case1SurfaceFirstOrder {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f)
    (α β γ : ℝ) : IsSmooth3 (case1SurfaceFirstOrder α β γ f) :=
  (((hf.partialX.pow 2).add ((hf.partialY.pow 2).const_mul (γ / β))).const_mul (-(1 / 2) * α)).add
    (((hf.deriv3 2 0 1).add ((hf.deriv3 0 2 1).const_mul (γ / β))).const_mul ((1 / 2) * β))

/-- Exact algebraic difference between `case1Boussinesq1Res` (``) evaluated at
`η = case1SurfaceFromF α β γ f` (``) and `case1WaveRawRes` (``). -/
theorem case1Boussinesq1Res_case1SurfaceFromF_sub_waveRaw_eq
    (α β γ δ : ℝ) {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case1Boussinesq1Res α β γ δ f (case1SurfaceFromF α β γ f) h x y t -
        case1WaveRawRes α β γ δ f h x y t =
      α * (partialX (fun x' y' t' ↦
          (case1SurfaceFromF α β γ f x' y' t' + partialT f x' y' t') *
            partialX f x' y' t') x y t +
        (γ / β) * partialY (fun x' y' t' ↦
          (case1SurfaceFromF α β γ f x' y' t' + partialT f x' y' t') *
            partialY f x' y' t') x y t) := by
  set η₁ := case1SurfaceFirstOrder α β γ f
  have hη₁ : IsSmooth3 η₁ := isSmooth3_case1SurfaceFirstOrder hf α β γ
  have hsurf : case1SurfaceFromF α β γ f = fun x' y' t' ↦ -partialT f x' y' t' + η₁ x' y' t' :=
    ext3 fun _ _ _ ↦ by simp only [case1SurfaceFromF_apply, η₁]; ring
  have h1x := ((hf.partialX.pow 2).add ((hf.partialY.pow 2).const_mul (γ / β))).const_mul
    (-(1 / 2) * α)
  have h1t := ((hf.deriv3 2 0 1).add ((hf.deriv3 0 2 1).const_mul (γ / β))).const_mul ((1 / 2) * β)
  have hpt : partialT (case1SurfaceFromF α β γ f) x y t =
      -deriv3 0 0 2 f x y t - (1 / 2) * α * partialT (fun x' y' t' ↦
          partialX f x' y' t' ^ 2 + (γ / β) * partialY f x' y' t' ^ 2) x y t +
        (1 / 2) * β * (deriv3 2 0 2 f x y t + (γ / β) * deriv3 0 2 2 f x y t) := by
    rw [hsurf, partialT_add_apply hf.partialT.neg hη₁, partialT_neg_apply, ← deriv3_zero_zero_two,
      partialT_add_apply h1x h1t, partialT_const_mul_apply, partialT_const_mul_apply,
      partialT_add_apply (hf.deriv3 2 0 1) ((hf.deriv3 0 2 1).const_mul (γ / β)),
      partialT_const_mul_apply, partialT_deriv3 hf 2 0 1, partialT_deriv3 hf 0 2 1]
    ring
  have hmulx : (fun x' y' t' ↦ case1SurfaceFromF α β γ f x' y' t' * partialX f x' y' t') =
      fun x' y' t' ↦ -(partialT f x' y' t' * partialX f x' y' t') +
        η₁ x' y' t' * partialX f x' y' t' := ext3 fun _ _ _ ↦ by rw [hsurf]; ring
  have hmuly : (fun x' y' t' ↦ case1SurfaceFromF α β γ f x' y' t' * partialY f x' y' t') =
      fun x' y' t' ↦ -(partialT f x' y' t' * partialY f x' y' t') +
        η₁ x' y' t' * partialY f x' y' t' := ext3 fun _ _ _ ↦ by rw [hsurf]; ring
  have hpx : partialX (fun x' y' t' ↦
      case1SurfaceFromF α β γ f x' y' t' * partialX f x' y' t') x y t =
      -(deriv3 1 0 1 f x y t * partialX f x y t + partialT f x y t * deriv3 2 0 0 f x y t) +
        partialX (fun x' y' t' ↦ η₁ x' y' t' * partialX f x' y' t') x y t := by
    rw [hmulx, partialX_add_apply (hf.partialT.mul hf.partialX).neg (hη₁.mul hf.partialX),
      partialX_neg_apply, partialX_mul_apply hf.partialT hf.partialX,
      ← deriv3_one_zero_one, ← deriv3_two_zero_zero]
  have hpy : partialY (fun x' y' t' ↦
      case1SurfaceFromF α β γ f x' y' t' * partialY f x' y' t') x y t =
      -(deriv3 0 1 1 f x y t * partialY f x y t + partialT f x y t * deriv3 0 2 0 f x y t) +
        partialY (fun x' y' t' ↦ η₁ x' y' t' * partialY f x' y' t') x y t := by
    rw [hmuly, partialY_add_apply (hf.partialT.mul hf.partialY).neg (hη₁.mul hf.partialY),
      partialY_neg_apply, partialY_mul_apply hf.partialT hf.partialY,
      ← deriv3_zero_one_one, ← deriv3_zero_two_zero]
  have hsumx : (fun x' y' t' ↦
      (case1SurfaceFromF α β γ f x' y' t' + partialT f x' y' t') * partialX f x' y' t') =
      fun x' y' t' ↦ η₁ x' y' t' * partialX f x' y' t' :=
    ext3 fun _ _ _ ↦ by simp only [case1SurfaceFromF_apply, η₁]; ring
  have hsumy : (fun x' y' t' ↦
      (case1SurfaceFromF α β γ f x' y' t' + partialT f x' y' t') * partialY f x' y' t') =
      fun x' y' t' ↦ η₁ x' y' t' * partialY f x' y' t' :=
    ext3 fun _ _ _ ↦ by simp only [case1SurfaceFromF_apply, η₁]; ring
  rw [case1Boussinesq1Res_apply, case1WaveRawRes_apply, hpt, hpx, hpy, partialT_gradSq_eq hf,
    hsumx, hsumy]
  ring

/-- Eliminating `η` via `` in `` produces `case1WaveRawRes` (``)
up to `O(β ^ 2)` on `𝓝[>] (0 : ℝ)`. -/
theorem case1Boussinesq1Res_case1SurfaceFromF_sub_waveRaw_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (h : ℝ → ℝ → ℝ) (A G D x y t : ℝ) :
    (fun β ↦ case1Boussinesq1Res (A * β) β (G * β) (D * β)
        f (case1SurfaceFromF (A * β) β (G * β) f) h x y t -
      case1WaveRawRes (A * β) β (G * β) (D * β) f h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) := by
  set η₁ := case1SurfaceFirstOrder A 1 G f
  refine isBigO_pow_nhdsGT_of_eq_mul
    (Q := fun _ ↦ A * (partialX (fun x' y' t' ↦ η₁ x' y' t' * partialX f x' y' t') x y t +
      G * partialY (fun x' y' t' ↦ η₁ x' y' t' * partialY f x' y' t') x y t))
    continuousAt_const fun β hβ ↦ ?_
  have hβ0 : β ≠ 0 := hβ.ne'
  have hmx : (fun x' y' t' ↦
      (case1SurfaceFromF (A * β) β (G * β) f x' y' t' + partialT f x' y' t') *
        partialX f x' y' t') = fun x' y' t' ↦ β * (η₁ x' y' t' * partialX f x' y' t') :=
    ext3 fun _ _ _ ↦ by simp only [case1SurfaceFromF_apply, η₁]; field_simp [hβ0]; ring
  have hmy : (fun x' y' t' ↦
      (case1SurfaceFromF (A * β) β (G * β) f x' y' t' + partialT f x' y' t') *
        partialY f x' y' t') = fun x' y' t' ↦ β * (η₁ x' y' t' * partialY f x' y' t') :=
    ext3 fun _ _ _ ↦ by simp only [case1SurfaceFromF_apply, η₁]; field_simp [hβ0]; ring
  rw [case1Boussinesq1Res_case1SurfaceFromF_sub_waveRaw_eq _ _ _ _ hf, hmx, hmy,
    partialX_const_mul_apply, partialY_const_mul_apply]
  field_simp [hβ0]

/-- Exact operator identity relating `case1WaveRawRes` (``) and `case1WaveEqRes`
(``) via the horizontal Laplacian of `case1ZerothWaveRes`. -/
theorem case1WaveRawRes_sub_case1WaveEqRes
    (α β γ δ : ℝ) {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case1WaveRawRes α β γ δ f h x y t - case1WaveEqRes α β γ δ f h x y t =
      -(1 / 2) * β * (deriv3 2 0 0 (case1ZerothWaveRes β γ f) x y t +
        (γ / β) * deriv3 0 2 0 (case1ZerothWaveRes β γ f) x y t) := by
  have h1 := (hf.deriv3 2 0 0).add ((hf.deriv3 0 2 0).const_mul (γ / β))
  have hx1 : partialX (case1ZerothWaveRes β γ f) = fun x' y' t' ↦
      deriv3 3 0 0 f x' y' t' + (γ / β) * deriv3 1 2 0 f x' y' t' - deriv3 1 0 2 f x' y' t' :=
    ext3 fun _ _ _ ↦ by
      rw [case1ZerothWaveRes_def, partialX_sub_apply h1 (hf.deriv3 0 0 2),
        partialX_add_apply (hf.deriv3 2 0 0) ((hf.deriv3 0 2 0).const_mul (γ / β)),
        partialX_const_mul_apply, partialX_deriv3, partialX_deriv3, partialX_deriv3]
  have hxx : deriv3 2 0 0 (case1ZerothWaveRes β γ f) x y t =
      deriv3 4 0 0 f x y t + (γ / β) * deriv3 2 2 0 f x y t - deriv3 2 0 2 f x y t := by
    rw [deriv3_two_zero_zero, hx1,
      partialX_sub_apply ((hf.deriv3 3 0 0).add ((hf.deriv3 1 2 0).const_mul (γ / β)))
        (hf.deriv3 1 0 2),
      partialX_add_apply (hf.deriv3 3 0 0) ((hf.deriv3 1 2 0).const_mul (γ / β)),
      partialX_const_mul_apply, partialX_deriv3, partialX_deriv3, partialX_deriv3]
  have hy1 : partialY (case1ZerothWaveRes β γ f) = fun x' y' t' ↦
      deriv3 2 1 0 f x' y' t' + (γ / β) * deriv3 0 3 0 f x' y' t' - deriv3 0 1 2 f x' y' t' :=
    ext3 fun _ _ _ ↦ by
      rw [case1ZerothWaveRes_def, partialY_sub_apply h1 (hf.deriv3 0 0 2),
        partialY_add_apply (hf.deriv3 2 0 0) ((hf.deriv3 0 2 0).const_mul (γ / β)),
        partialY_const_mul_apply, partialY_deriv3 hf, partialY_deriv3 hf, partialY_deriv3 hf]
  have hyy : deriv3 0 2 0 (case1ZerothWaveRes β γ f) x y t =
      deriv3 2 2 0 f x y t + (γ / β) * deriv3 0 4 0 f x y t - deriv3 0 2 2 f x y t := by
    rw [deriv3_zero_two_zero, hy1,
      partialY_sub_apply ((hf.deriv3 2 1 0).add ((hf.deriv3 0 3 0).const_mul (γ / β)))
        (hf.deriv3 0 1 2),
      partialY_add_apply (hf.deriv3 2 1 0) ((hf.deriv3 0 3 0).const_mul (γ / β)),
      partialY_const_mul_apply, partialY_deriv3 hf, partialY_deriv3 hf, partialY_deriv3 hf]
  rw [case1WaveRawRes_apply, case1WaveEqRes_apply, hxx, hyy]; ring

/-- When `f` satisfies the zeroth-order wave equation `case1ZerothWaveRes β γ f = 0`
(``), `case1WaveRawRes` (``) simplifies identically to `case1WaveEqRes`
(``). -/
theorem case1WaveRawRes_eq_case1WaveEqRes
    (α β γ δ : ℝ) {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f)
    (h0 : ∀ x y t, case1ZerothWaveRes β γ f x y t = 0) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case1WaveRawRes α β γ δ f h x y t = case1WaveEqRes α β γ δ f h x y t := by
  have hzero : case1ZerothWaveRes β γ f = fun _ _ _ ↦ 0 := ext3 h0
  have hsub := case1WaveRawRes_sub_case1WaveEqRes α β γ δ hf h x y t
  rw [hzero, deriv3_two_zero_zero, deriv3_zero_two_zero, partialX_const, partialX_const,
    partialY_const, partialY_const] at hsub
  linarith

/-- Converse reconstruction (``, ``): if `f` satisfies `case1WaveEqRes` up to
`O(β ^ 2)` on `𝓝[>] (0 : ℝ)` everywhere, then reconstructing `η = case1SurfaceFromF` solves
`case1Boussinesq1Res` (``) up to `O(β ^ 2)` (with `case1Boussinesq2Res = 0`). -/
theorem case1WaveEqRes_reconstruct_boussinesq1_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} {A G D : ℝ}
    (hwave : ∀ x' y' t',
      (fun β ↦ case1WaveEqRes (A * β) β (G * β) (D * β) f h x' y' t') =O[𝓝[>] (0 : ℝ)]
        (fun β ↦ β ^ 2))
    (x y t : ℝ) :
    (fun β ↦ case1Boussinesq1Res (A * β) β (G * β) (D * β)
        f (case1SurfaceFromF (A * β) β (G * β) f) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) := by
  have hb21 : (fun β : ℝ ↦ β ^ 2) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 1) :=
    isBigO_pow_nhdsGT_of_eq_mul (Q := fun β ↦ β) continuousAt_id fun β _ ↦ by ring
  have h0_1G : ∀ x' y' t', case1ZerothWaveRes 1 G f x' y' t' = 0 := fun x' y' t' ↦ by
    by_contra hc
    have hrem : (fun β ↦ case1WaveEqRes (A * β) β (G * β) (D * β) f h x' y' t' -
        case1ZerothWaveRes 1 G f x' y' t' * β ^ 0) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 1) := by
      refine isBigO_pow_nhdsGT_of_eq_mul (Q := fun _ ↦
        -A * (partialT f x' y' t' * (deriv3 2 0 0 f x' y' t' + G * deriv3 0 2 0 f x' y' t') +
            (2 * partialX f x' y' t' * deriv3 1 0 1 f x' y' t' +
              2 * G * partialY f x' y' t' * deriv3 0 1 1 f x' y' t')) +
          (1 / 3) * (deriv3 4 0 0 f x' y' t' + 2 * G * deriv3 2 2 0 f x' y' t' +
            G ^ 2 * deriv3 0 4 0 f x' y' t') -
          D * (partialX (fun u v w ↦ h u v * partialX f u v w) x' y' t' +
            G * partialY (fun u v w ↦ h u v * partialY f u v w) x' y' t'))
        continuousAt_const fun β hβ ↦ ?_
      have hdiv : G * β / β = G := mul_div_cancel_right₀ G hβ.ne'
      rw [case1WaveEqRes_apply, case1ZerothWaveRes_apply, partialT_gradSq_eq hf β (G * β), hdiv]
      simp only [div_one, pow_zero, pow_one]; ring
    exact not_isBigO_pow_nhdsGT_of_eq_add_bigO hc zero_lt_one hrem ((hwave x' y' t').trans hb21)
  have heq : (fun β ↦ case1WaveRawRes (A * β) β (G * β) (D * β) f h x y t) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun β ↦ case1WaveEqRes (A * β) β (G * β) (D * β) f h x y t) :=
    eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun β (hβ : 0 < β) ↦ by
      refine case1WaveRawRes_eq_case1WaveEqRes _ _ _ _ hf (fun x' y' t' ↦ ?_) h x y t
      simpa only [case1ZerothWaveRes_apply, mul_div_cancel_right₀ G hβ.ne', div_one] using
        h0_1G x' y' t')
  have hraw : (fun β ↦ case1WaveRawRes (A * β) β (G * β) (D * β) f h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) := (hwave x y t).congr' heq.symm EventuallyEq.rfl
  simpa only [sub_add_cancel] using
    (case1Boussinesq1Res_case1SurfaceFromF_sub_waveRaw_isBigO hf h A G D x y t).add hraw

end Papers.arxiv_2108_11150
