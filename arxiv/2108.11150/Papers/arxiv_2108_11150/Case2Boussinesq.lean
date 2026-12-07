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
# Section 4: Case 2 ($\alpha = A\beta, \gamma = G\beta, \delta = D\beta^2$) Boussinesq Equations

This module formalizes the bottom boundary expansion, Laplace remainder bound, second-order
(2+1)-dimensional Boussinesq system, and (1+1)-dimensional reductions in Section 4
(``, lines 253–276 and 373–386) of `arXiv:2108.11150v3` (Anna Karczewska and
Piotr Rozmej, *Boussinesq's equations for (2+1)-dimensional surface gravity waves in an ideal
fluid model*). All proofs rely exclusively on standard Lean axioms.

## Main declarations

- `case2BottomF`, `case2BottomFNext`, `scaledBottomRes_potentialTrunc_seven_isBigO_case2`,
  `scaledBottomRes_case2BottomF_isBigO`,
  `scaledBottomRes_potentialTrunc_seven_case2BottomF_isBigO`, `scaledLaplaceRes_case2_isBigO`:
  bottom boundary expansion `` up to $O(\beta^7)$, leading-order relation
  $F = \beta^3 D [(h f_x)_x + G (h f_y)_y]$ up to $O(\beta^5)$, and $O(\beta^4)$ volume Laplace
  remainder on `potentialTrunc 6`.
- `case2Boussinesq1ExactRes`, `case2Boussinesq1PaperRes`, `scaledKinematicRes_case2_isBigO`,
  `case2Boussinesq2ExactRes`, `case2Boussinesq2PaperRes`,
  `scaledDynamicRes_zeroST_case2_isBigO`: exact Euler-derived and verbatim printed second-order
  (2+1)D Boussinesq residuals (``, ``, $\tau = 0$) and $O(\beta^3)$
  derivations from `` and ``.
- `r7c3_misprint_counterexample`, `r7c3_omitted_y_term_counterexample`,
  `r8c3_misprint_counterexample`, `r8c3_eta_yyt_sign_counterexample`: smooth counterexamples
  separating every discrepancy in `` and `` and refuting $O(\beta^3)$
  asymptotics for the printed residuals.
- `case2Boussinesq1D1ExactRes`, `case2Boussinesq1D1PaperRes`, `case2Boussinesq1D2ExactRes`,
  `case2Boussinesq1D2PaperRes`, `case2Boussinesq1ExactRes_lift1D`,
  `partialX_case2Boussinesq2ExactRes_lift1D`, `r7c3_1d_misprint_counterexample`,
  `r8c3_1d_misprint_counterexample`: (1+1)D reductions (``, ``) at
  $\gamma = 0$ with $w = f_x$, flat-bottom specialization, and 1D smooth counterexamples.

## Source correspondence

- `main.tex`:
  - Section 4 (``, ``, lines 253–262): `case2BottomF`,
    `case2BottomFNext`, `scaledBottomRes_potentialTrunc_seven_isBigO_case2`,
    `scaledBottomRes_case2BottomF_isBigO`,
    `scaledBottomRes_potentialTrunc_seven_case2BottomF_isBigO`, `scaledLaplaceRes_case2_isBigO`.
  - Section 4 (``, ``, lines 264–276): `case2Boussinesq1ExactRes`,
    `case2Boussinesq1PaperRes`, `scaledKinematicRes_case2_isBigO`, `case2Boussinesq2ExactRes`,
    `case2Boussinesq2PaperRes`, `scaledDynamicRes_zeroST_case2_isBigO`,
    `r7c3_misprint_counterexample`, `r7c3_omitted_y_term_counterexample`,
    `r8c3_misprint_counterexample`, `r8c3_eta_yyt_sign_counterexample`.
  - Section 4 (``, ``, lines 373–386): `case2Boussinesq1D1ExactRes`,
    `case2Boussinesq1D1PaperRes`, `case2Boussinesq1D2ExactRes`, `case2Boussinesq1D2PaperRes`,
    `case2Boussinesq1ExactRes_lift1D`, `case2Boussinesq1PaperRes_lift1D`,
    `case2Boussinesq1D1ExactRes_flat_bottom`, `partialX_case2Boussinesq2ExactRes_lift1D`,
    `partialX_case2Boussinesq2PaperRes_lift1D`, `r7c3_1d_misprint_counterexample`,
    `r8c3_1d_misprint_counterexample`.

## Formalization Notes

- In `` (Section 4, lines 269–270) of `arXiv:2108.11150v3`, the sixth-order dispersion
  terms are printed with minus signs ($-\frac{1}{120}\beta^2 f_{6x}$ and
  $-\frac{1}{40}\beta\gamma[\cdots]$) instead of plus signs (restored in ``), and
  $-\frac{1}{2}\frac{\alpha\gamma^2}{\beta}(\eta f_{3y})_y$ is omitted
  (`r7c3_misprint_counterexample`, `r7c3_omitted_y_term_counterexample`).
- In `` (Section 4, line 274) of `arXiv:2108.11150v3`, inside $\alpha\gamma[\cdots]$
  the term $+\eta f_{yyt}$ is printed instead of $-\eta f_{yyt}$ (corrected in `` on
  line 279), and $+\frac{\gamma}{\beta}(f_{yy}^2 - f_y f_{3y})$ omits the factor $\frac{1}{2}$
  (`r8c3_eta_yyt_sign_counterexample`, `r8c3_misprint_counterexample`).
- In `` (line 377) and `` (line 382), $-\frac{1}{120}\beta^2 w_{5x}$
  and $-\alpha\beta[\frac{1}{2}(w_x w_{2x} - w w_{3x}) - (\eta w_{xt})_x]$ are printed instead of
  $+\frac{1}{120}\beta^2 w_{5x}$ and $+\alpha\beta[\cdots]$ (`r7c3_1d_misprint_counterexample`,
  `r8c3_1d_misprint_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2108_11150

open Asymptotics Filter Topology

/-! ### Private Derivative Helpers -/

private lemma iterate_const_mul_op (L : (ℝ → ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ → ℝ))
    (hL : ∀ c g, L (fun x y t ↦ c * g x y t) = fun x y t ↦ c * L g x y t) (c : ℝ)
    (g : ℝ → ℝ → ℝ → ℝ) : ∀ k, L^[k] (fun x y t ↦ c * g x y t) = fun x y t ↦ c * L^[k] g x y t
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_const_mul_op L hL c g k, hL]

private lemma deriv3_const_mul (c : ℝ) (g : ℝ → ℝ → ℝ → ℝ) (nx ny nt : ℕ) :
    deriv3 nx ny nt (fun x y t ↦ c * g x y t) = fun x y t ↦ c * deriv3 nx ny nt g x y t := by
  rw [deriv3_def, deriv3_def, iterate_const_mul_op partialT partialT_const_mul c g nt,
    iterate_const_mul_op partialY partialY_const_mul c _ ny,
    iterate_const_mul_op partialX partialX_const_mul c _ nx]

private lemma deriv2_const_mul (c : ℝ) (g : ℝ → ℝ → ℝ) :
    ∀ k, deriv2 k 0 (fun x t ↦ c * g x t) = fun x t ↦ c * deriv2 k 0 g x t
  | 0 => rfl
  | k + 1 => by
    rw [← partial2X_deriv2, ← partial2X_deriv2, deriv2_const_mul c g k, partial2X_const_mul]

private lemma iterate_partialX_zero :
    ∀ m : ℕ, partialX^[m] (fun _ _ _ : ℝ ↦ (0 : ℝ)) = fun _ _ _ ↦ 0
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iterate_partialX_zero m, partialX_const]

private lemma iterate_partialY_zero :
    ∀ m : ℕ, partialY^[m] (fun _ _ _ : ℝ ↦ (0 : ℝ)) = fun _ _ _ ↦ 0
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iterate_partialY_zero m, partialY_const]

private lemma partialY_coordY : partialY (fun _ y _ ↦ y) = fun _ _ _ ↦ 1 := by
  ext _ y _; rw [partialY_apply]; exact deriv_id y
private lemma partialT_coordT : partialT (fun _ _ t ↦ t) = fun _ _ _ ↦ 1 := by
  ext _ _ t; rw [partialT_apply]; exact deriv_id t
private lemma partial2X_fst : partial2X (fun x _ ↦ x) = fun _ _ ↦ 1 := by
  ext x _; rw [partial2X_apply]; exact deriv_id x
private lemma partialY_coordY_pow (n : ℕ) :
    partialY (fun _ y _ ↦ y ^ n) = fun _ y _ ↦ (n : ℝ) * y ^ (n - 1) := by
  ext x y t; rw [partialY_pow_apply isSmooth3_coordY n, partialY_coordY]; ring
private lemma partial2X_fst_pow (n : ℕ) :
    partial2X (fun x _ ↦ x ^ n) = fun x _ ↦ (n : ℝ) * x ^ (n - 1) := by
  ext x t; rw [partial2X_pow_apply isSmooth2_fst n, partial2X_fst]; ring

private lemma deriv2_succ_zero_eq_partial2X (k : ℕ) (f₁ : ℝ → ℝ → ℝ) :
    deriv2 (k + 1) 0 f₁ = deriv2 k 0 (partial2X f₁) := by
  rw [deriv2_def, deriv2_def, Function.iterate_zero_apply, Function.iterate_zero_apply,
    Function.iterate_succ_apply]

private lemma deriv2_fst_pow_self :
    ∀ k : ℕ, deriv2 k 0 (fun x _ ↦ x ^ k) = fun _ _ ↦ (k.factorial : ℝ)
  | 0 => by simp [deriv2_def]
  | k + 1 => by
    rw [deriv2_succ_zero_eq_partial2X, partial2X_fst_pow, Nat.add_sub_cancel, deriv2_const_mul,
      deriv2_fst_pow_self k]; ext; simp [Nat.factorial_succ]

private lemma deriv3_lift1DSurface_succ (nx k nt : ℕ) (u : ℝ → ℝ → ℝ) :
    deriv3 nx (k + 1) nt (lift1DSurface u) = fun _ _ _ ↦ 0 := by
  have h0 : partialT^[nt] (lift1DSurface u) = lift1DSurface (deriv2 0 nt u) :=
    deriv3_lift1DSurface 0 nt u
  rw [deriv3_def, h0, Function.iterate_succ_apply, partialY_lift1DSurface, iterate_partialY_zero,
    iterate_partialX_zero]

private def liftY (v : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun _ y t ↦ v y t
private lemma iterate_partialT_liftY (v : ℝ → ℝ → ℝ) :
    ∀ m, partialT^[m] (liftY v) = liftY (partial2Y^[m] v)
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_partialT_liftY v m]; rfl
private lemma iterate_partialY_liftY (v : ℝ → ℝ → ℝ) :
    ∀ m, partialY^[m] (liftY v) = liftY (partial2X^[m] v)
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_partialY_liftY v m]; rfl
private lemma deriv3_zero_liftY (ny nt : ℕ) (v : ℝ → ℝ → ℝ) :
    deriv3 0 ny nt (liftY v) = liftY (deriv2 ny nt v) := by
  rw [deriv3_def, deriv2_def, Function.iterate_zero_apply, iterate_partialT_liftY,
    iterate_partialY_liftY]
private lemma deriv3_succ_liftY (k ny nt : ℕ) (v : ℝ → ℝ → ℝ) :
    deriv3 (k + 1) ny nt (liftY v) = fun _ _ _ ↦ 0 := by
  have hx : ∀ u : ℝ → ℝ → ℝ, partialX (liftY u) = fun _ _ _ ↦ 0 := fun u ↦ by
    ext x y t; exact partialX_const_apply (u y t) x y t
  rw [deriv3_def, iterate_partialT_liftY, iterate_partialY_liftY, Function.iterate_succ_apply, hx,
    iterate_partialX_zero]

/-! ### Bottom Boundary Expansion and Laplace Remainder -/

/-- Leading-order bottom vertical potential coefficient
$\beta^3 D [(h f_x)_x + G (h f_y)_y]$ under the scaling $\gamma = G\beta, \delta = D\beta^2$. -/
noncomputable def case2BottomF
    (β G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  β ^ 3 * D * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
    G * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t)

theorem case2BottomF_def (β G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case2BottomF β G D f h = fun x y t ↦
      β ^ 3 * D * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
        G * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := rfl

@[simp, grind =] theorem case2BottomF_apply
    (β G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2BottomF β G D f h x y t =
      β ^ 3 * D * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
        G * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := rfl

/-- Expanded product-rule evaluation of `case2BottomF` on smooth `f` and `h`. -/
theorem case2BottomF_eq {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (β G D x y t : ℝ) :
    case2BottomF β G D f h x y t =
      β ^ 3 * D * (partial2X h x y * partialX f x y t + h x y * deriv3 2 0 0 f x y t +
        G * (partial2Y h x y * partialY f x y t + h x y * deriv3 0 2 0 f x y t)) := by
  have hfx : (fun x' y' t' ↦ h x' y' * partialX f x' y' t') =
      fun x' y' t' ↦ liftBathymetry h x' y' t' * partialX f x' y' t' := rfl
  have hfy : (fun x' y' t' ↦ h x' y' * partialY f x' y' t') =
      fun x' y' t' ↦ liftBathymetry h x' y' t' * partialY f x' y' t' := rfl
  rw [case2BottomF_apply, hfx, hfy, partialX_mul_apply hh.liftBathymetry hf.partialX,
    partialY_mul_apply hh.liftBathymetry hf.partialY]
  simp only [partialX_liftBathymetry, partialY_liftBathymetry, liftBathymetry_apply,
    ← deriv3_two_zero_zero, ← deriv3_zero_two_zero]

private noncomputable def case2BottomFUnit
    (G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun x y t ↦ D * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
    G * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t)

private lemma isSmooth3_case2BottomFUnit
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (G D : ℝ) :
    IsSmooth3 (case2BottomFUnit G D f h) :=
  (((hh.liftBathymetry.mul hf.partialX).partialX).add
    (((hh.liftBathymetry.mul hf.partialY).partialY).const_mul G)).const_mul D

private lemma case2BottomF_eq_pow_mul
    (β G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case2BottomF β G D f h = fun x y t ↦ β ^ 3 * case2BottomFUnit G D f h x y t := by
  ext x y t; simp only [case2BottomF_apply, case2BottomFUnit]; ring

/-- Smoothness closure of `case2BottomF`. -/
theorem IsSmooth3.case2BottomF
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (β G D : ℝ) :
    IsSmooth3 (case2BottomF β G D f h) := by
  rw [case2BottomF_eq_pow_mul]; exact (isSmooth3_case2BottomFUnit hf hh G D).const_mul (β ^ 3)

/-- Next-order bottom vertical potential correction
$\frac{1}{2} \beta^5 D^2 [(h^2 F_x)_x + G (h^2 F_y)_y]$ under
$\gamma = G\beta, \delta = D\beta^2$. -/
noncomputable def case2BottomFNext
    (β G D : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (1 / 2) * β ^ 5 * D ^ 2 * (partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') x y t +
    G * partialY (fun x' y' t' ↦ h x' y' ^ 2 * partialY F x' y' t') x y t)

theorem case2BottomFNext_def (β G D : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case2BottomFNext β G D F h = fun x y t ↦ (1 / 2) * β ^ 5 * D ^ 2 *
      (partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') x y t +
        G * partialY (fun x' y' t' ↦ h x' y' ^ 2 * partialY F x' y' t') x y t) := rfl

@[simp, grind =] theorem case2BottomFNext_apply
    (β G D : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2BottomFNext β G D F h x y t = (1 / 2) * β ^ 5 * D ^ 2 *
      (partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') x y t +
        G * partialY (fun x' y' t' ↦ h x' y' ^ 2 * partialY F x' y' t') x y t) := rfl

/-- Expanded product-rule evaluation of `case2BottomFNext` on smooth `F` and `h`. -/
theorem case2BottomFNext_eq
    {F : ℝ → ℝ → ℝ → ℝ} (hF : IsSmooth3 F) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (β G D x y t : ℝ) :
    case2BottomFNext β G D F h x y t = (1 / 2) * β ^ 5 * D ^ 2 *
      (2 * h x y * partial2X h x y * partialX F x y t + h x y ^ 2 * deriv3 2 0 0 F x y t +
        G * (2 * h x y * partial2Y h x y * partialY F x y t +
          h x y ^ 2 * deriv3 0 2 0 F x y t)) := by
  have hFx : (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') =
      fun x' y' t' ↦ liftBathymetry h x' y' t' ^ 2 * partialX F x' y' t' := rfl
  have hFy : (fun x' y' t' ↦ h x' y' ^ 2 * partialY F x' y' t') =
      fun x' y' t' ↦ liftBathymetry h x' y' t' ^ 2 * partialY F x' y' t' := rfl
  rw [case2BottomFNext_apply, hFx, hFy,
    partialX_mul_apply (hh.liftBathymetry.pow 2) hF.partialX,
    partialY_mul_apply (hh.liftBathymetry.pow 2) hF.partialY,
    partialX_sq_apply hh.liftBathymetry, partialY_sq_apply hh.liftBathymetry]
  simp only [partialX_liftBathymetry, partialY_liftBathymetry, liftBathymetry_apply,
    ← deriv3_two_zero_zero, ← deriv3_zero_two_zero]

/-- Smoothness closure of `case2BottomFNext`. -/
theorem IsSmooth3.case2BottomFNext
    {F : ℝ → ℝ → ℝ → ℝ} (hF : IsSmooth3 F) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (β G D : ℝ) :
    IsSmooth3 (case2BottomFNext β G D F h) := by
  rw [case2BottomFNext_def]
  exact ((((hh.liftBathymetry.pow 2).mul hF.partialX).partialX).add
    ((((hh.liftBathymetry.pow 2).mul hF.partialY).partialY).const_mul G)).const_mul
    ((1 / 2) * β ^ 5 * D ^ 2)

/-- Asymptotic expansion of `scaledBottomRes` on `potentialTrunc 7` under $\gamma = G\beta$ and
$\delta = D\beta^2$ up to $O(\beta^7)$ on `𝓝[>] (0 : ℝ)`. -/
theorem scaledBottomRes_potentialTrunc_seven_isBigO_case2
    {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (G D x y t : ℝ) :
    (fun β ↦ scaledBottomRes β (G * β) (D * β ^ 2) (potentialTrunc 7 β (G * β) f F) h x y t -
      (F x y t - case2BottomF β G D f h x y t - case2BottomFNext β G D F h x y t))
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 7) := by
  set dh : ℝ := D * h x y
  set Pz : ℝ → ℝ := fun β ↦ β * ((1 / 6) * dh ^ 3 *
      (deriv3 4 0 0 f x y t + 2 * G * deriv3 2 2 0 f x y t + G ^ 2 * deriv3 0 4 0 f x y t) +
    (1 / 24) * β ^ 2 * dh ^ 4 *
      (deriv3 4 0 0 F x y t + 2 * G * deriv3 2 2 0 F x y t + G ^ 2 * deriv3 0 4 0 F x y t) -
    (1 / 120) * β ^ 5 * dh ^ 5 * (deriv3 6 0 0 f x y t + 3 * G * deriv3 4 2 0 f x y t +
      3 * G ^ 2 * deriv3 2 4 0 f x y t + G ^ 3 * deriv3 0 6 0 f x y t) -
    (1 / 720) * β ^ 7 * dh ^ 6 * (deriv3 6 0 0 F x y t + 3 * G * deriv3 4 2 0 F x y t +
      3 * G ^ 2 * deriv3 2 4 0 F x y t + G ^ 3 * deriv3 0 6 0 F x y t))
  set Px : ℝ → ℝ := fun β ↦ -D * partial2X h x y *
    (-(1 / 2) * β * dh ^ 2 * (deriv3 3 0 0 f x y t + G * deriv3 1 2 0 f x y t) +
      (1 / 24) * β ^ 6 * dh ^ 4 *
        (deriv3 5 0 0 f x y t + 2 * G * deriv3 3 2 0 f x y t + G ^ 2 * deriv3 1 4 0 f x y t) -
      (1 / 720) * β ^ 11 * dh ^ 6 * (deriv3 7 0 0 f x y t + 3 * G * deriv3 5 2 0 f x y t +
        3 * G ^ 2 * deriv3 3 4 0 f x y t + G ^ 3 * deriv3 1 6 0 f x y t) -
      (1 / 6) * β ^ 3 * dh ^ 3 * (deriv3 3 0 0 F x y t + G * deriv3 1 2 0 F x y t) +
      (1 / 120) * β ^ 8 * dh ^ 5 *
        (deriv3 5 0 0 F x y t + 2 * G * deriv3 3 2 0 F x y t + G ^ 2 * deriv3 1 4 0 F x y t) -
      (1 / 5040) * β ^ 13 * dh ^ 7 * (deriv3 7 0 0 F x y t + 3 * G * deriv3 5 2 0 F x y t +
        3 * G ^ 2 * deriv3 3 4 0 F x y t + G ^ 3 * deriv3 1 6 0 F x y t))
  set Py : ℝ → ℝ := fun β ↦ -D * G * partial2Y h x y *
    (-(1 / 2) * β * dh ^ 2 * (deriv3 2 1 0 f x y t + G * deriv3 0 3 0 f x y t) +
      (1 / 24) * β ^ 6 * dh ^ 4 *
        (deriv3 4 1 0 f x y t + 2 * G * deriv3 2 3 0 f x y t + G ^ 2 * deriv3 0 5 0 f x y t) -
      (1 / 720) * β ^ 11 * dh ^ 6 * (deriv3 6 1 0 f x y t + 3 * G * deriv3 4 3 0 f x y t +
        3 * G ^ 2 * deriv3 2 5 0 f x y t + G ^ 3 * deriv3 0 7 0 f x y t) -
      (1 / 6) * β ^ 3 * dh ^ 3 * (deriv3 2 1 0 F x y t + G * deriv3 0 3 0 F x y t) +
      (1 / 120) * β ^ 8 * dh ^ 5 *
        (deriv3 4 1 0 F x y t + 2 * G * deriv3 2 3 0 F x y t + G ^ 2 * deriv3 0 5 0 F x y t) -
      (1 / 5040) * β ^ 13 * dh ^ 7 * (deriv3 6 1 0 F x y t + 3 * G * deriv3 4 3 0 F x y t +
        3 * G ^ 2 * deriv3 2 5 0 F x y t + G ^ 3 * deriv3 0 7 0 F x y t))
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := fun β ↦ Pz β + Px β + Py β) (by fun_prop) fun β _ ↦ ?_
  rw [scaledBottomRes_apply, partial4Z_potentialTrunc_seven hf hF,
    partial4X_potentialTrunc_seven hf hF, partial4Y_potentialTrunc_seven hf hF,
    case2BottomF_eq hf hh, case2BottomFNext_eq hF hh]
  dsimp only [Pz, Px, Py, dh]; ring

/-- Substituting `F = case2BottomF β G D f h` into `potentialTrunc 6` satisfies `scaledBottomRes`
up to fourth order, i.e., with $O(\beta^5)$ remainder on `𝓝[>] (0 : ℝ)`. -/
theorem scaledBottomRes_case2BottomF_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (G D x y t : ℝ) :
    (fun β ↦ scaledBottomRes β (G * β) (D * β ^ 2)
        (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h)) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 5) := by
  set U := case2BottomFUnit G D f h; set dh : ℝ := D * h x y
  set Pz : ℝ → ℝ := fun β ↦ β ^ 3 *
    (-(1 / 2) * dh ^ 2 * (deriv3 2 0 0 U x y t + G * deriv3 0 2 0 U x y t) +
      (1 / 6) * dh ^ 3 *
        (deriv3 4 0 0 f x y t + 2 * G * deriv3 2 2 0 f x y t + G ^ 2 * deriv3 0 4 0 f x y t) +
      (1 / 24) * β ^ 5 * dh ^ 4 *
        (deriv3 4 0 0 U x y t + 2 * G * deriv3 2 2 0 U x y t + G ^ 2 * deriv3 0 4 0 U x y t) -
      (1 / 120) * β ^ 5 * dh ^ 5 * (deriv3 6 0 0 f x y t + 3 * G * deriv3 4 2 0 f x y t +
        3 * G ^ 2 * deriv3 2 4 0 f x y t + G ^ 3 * deriv3 0 6 0 f x y t))
  set Px : ℝ → ℝ := fun β ↦ -D * β ^ 3 * partial2X h x y *
    (-(1 / 2) * dh ^ 2 * (deriv3 3 0 0 f x y t + G * deriv3 1 2 0 f x y t) +
      (1 / 24) * β ^ 5 * dh ^ 4 *
        (deriv3 5 0 0 f x y t + 2 * G * deriv3 3 2 0 f x y t + G ^ 2 * deriv3 1 4 0 f x y t) -
      (1 / 720) * β ^ 10 * dh ^ 6 * (deriv3 7 0 0 f x y t + 3 * G * deriv3 5 2 0 f x y t +
        3 * G ^ 2 * deriv3 3 4 0 f x y t + G ^ 3 * deriv3 1 6 0 f x y t) + dh * partialX U x y t -
      (1 / 6) * β ^ 5 * dh ^ 3 * (deriv3 3 0 0 U x y t + G * deriv3 1 2 0 U x y t) +
      (1 / 120) * β ^ 10 * dh ^ 5 *
        (deriv3 5 0 0 U x y t + 2 * G * deriv3 3 2 0 U x y t + G ^ 2 * deriv3 1 4 0 U x y t))
  set Py : ℝ → ℝ := fun β ↦ -D * G * β ^ 3 * partial2Y h x y *
    (-(1 / 2) * dh ^ 2 * (deriv3 2 1 0 f x y t + G * deriv3 0 3 0 f x y t) +
      (1 / 24) * β ^ 5 * dh ^ 4 *
        (deriv3 4 1 0 f x y t + 2 * G * deriv3 2 3 0 f x y t + G ^ 2 * deriv3 0 5 0 f x y t) -
      (1 / 720) * β ^ 10 * dh ^ 6 * (deriv3 6 1 0 f x y t + 3 * G * deriv3 4 3 0 f x y t +
        3 * G ^ 2 * deriv3 2 5 0 f x y t + G ^ 3 * deriv3 0 7 0 f x y t) + dh * partialY U x y t -
      (1 / 6) * β ^ 5 * dh ^ 3 * (deriv3 2 1 0 U x y t + G * deriv3 0 3 0 U x y t) +
      (1 / 120) * β ^ 10 * dh ^ 5 *
        (deriv3 4 1 0 U x y t + 2 * G * deriv3 2 3 0 U x y t + G ^ 2 * deriv3 0 5 0 U x y t))
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := fun β ↦ Pz β + Px β + Py β) (by fun_prop) fun β _ ↦ ?_
  have hU_eq : β ^ 3 * U x y t = case2BottomF β G D f h x y t := by rw [case2BottomF_eq_pow_mul]
  rw [scaledBottomRes_apply, partial4Z_potentialTrunc_six hf (hf.case2BottomF hh β G D),
    partial4X_potentialTrunc_six hf (hf.case2BottomF hh β G D),
    partial4Y_potentialTrunc_six hf (hf.case2BottomF hh β G D),
    case2BottomF_eq_pow_mul β G D f h]
  simp only [partialX_const_mul, partialY_const_mul, deriv3_const_mul]
  rw [hU_eq, case2BottomF_eq hf hh]; dsimp only [Pz, Px, Py, dh, U]; ring

/-- Substituting `F = case2BottomF β G D f h` into `potentialTrunc 7` also satisfies
`scaledBottomRes` up to $O(\beta^5)$ on `𝓝[>] (0 : ℝ)`. -/
theorem scaledBottomRes_potentialTrunc_seven_case2BottomF_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (G D x y t : ℝ) :
    (fun β ↦ scaledBottomRes β (G * β) (D * β ^ 2)
        (potentialTrunc 7 β (G * β) f (case2BottomF β G D f h)) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 5) := by
  set U := case2BottomFUnit G D f h; set dh : ℝ := D * h x y
  have h6 := scaledBottomRes_case2BottomF_isBigO hf hh G D x y t
  set Rem : ℝ → ℝ := fun β ↦ β ^ 13 * (-(1 / 720) * dh ^ 6 *
      (deriv3 6 0 0 U x y t + 3 * G * deriv3 4 2 0 U x y t +
        3 * G ^ 2 * deriv3 2 4 0 U x y t + G ^ 3 * deriv3 0 6 0 U x y t) +
    (1 / 5040) * D * β ^ 5 * dh ^ 7 * partial2X h x y *
      (deriv3 7 0 0 U x y t + 3 * G * deriv3 5 2 0 U x y t +
        3 * G ^ 2 * deriv3 3 4 0 U x y t + G ^ 3 * deriv3 1 6 0 U x y t) +
    (1 / 5040) * D * G * β ^ 5 * dh ^ 7 * partial2Y h x y *
      (deriv3 6 1 0 U x y t + 3 * G * deriv3 4 3 0 U x y t +
        3 * G ^ 2 * deriv3 2 5 0 U x y t + G ^ 3 * deriv3 0 7 0 U x y t))
  have hRem : (fun β ↦ β ^ 5 * Rem β) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 5) :=
    isBigO_pow_nhdsGT_of_eq_mul (Q := Rem) (by fun_prop) fun _ _ ↦ rfl
  refine (h6.add hRem).congr' (Filter.Eventually.of_forall fun β ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [scaledBottomRes_apply, scaledBottomRes_apply,
    partial4Z_potentialTrunc_six hf (hf.case2BottomF hh β G D),
    partial4X_potentialTrunc_six hf (hf.case2BottomF hh β G D),
    partial4Y_potentialTrunc_six hf (hf.case2BottomF hh β G D),
    partial4Z_potentialTrunc_seven hf (hf.case2BottomF hh β G D),
    partial4X_potentialTrunc_seven hf (hf.case2BottomF hh β G D),
    partial4Y_potentialTrunc_seven hf (hf.case2BottomF hh β G D),
    case2BottomF_eq_pow_mul β G D f h]
  simp only [partialX_const_mul, partialY_const_mul, deriv3_const_mul]
  dsimp only [Rem, dh, U]; ring

/-- Under $\gamma = G\beta$ and $\delta = D\beta^2$, the scaled Laplace residual of
`potentialTrunc 6 β (G * β) f (case2BottomF β G D f h)` along a vertical path `ζ` continuous
at `0` is $O(\beta^4)$ on `𝓝[>] (0 : ℝ)`. -/
theorem scaledLaplaceRes_case2_surface_isBigO {ζ : ℝ → ℝ} (hζ : ContinuousAt ζ 0)
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (G D x y t : ℝ) :
    (fun β ↦ scaledLaplaceRes β (G * β)
        (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h)) x y (ζ β) t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 4) := by
  set Q : ℝ → ℝ := fun β ↦
    ζ β ^ 5 * (1 / 120) * β ^ 2 * (horizLap 1 G)^[3] (case2BottomFUnit G D f h) x y t -
      ζ β ^ 6 * (1 / 720) * (horizLap 1 G)^[4] f x y t
  have hQ : ContinuousAt Q 0 :=
    ((((hζ.pow 5).mul continuousAt_const).mul (continuous_pow 2).continuousAt).mul
      continuousAt_const).sub (((hζ.pow 6).mul continuousAt_const).mul continuousAt_const)
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := Q) hQ fun β _ ↦ ?_
  rw [scaledLaplaceRes_apply,
    scaledLaplace_potentialTrunc hf (hf.case2BottomF hh β G D) (by omega)]
  simp only [Nat.reduceSub, zPowMul_apply]
  have hparam : horizLap β (G * β) = horizLap (β * 1) (β * G) := by congr 1 <;> ring
  have h5 : horizLap β (G * β) (laplaceCoeff β (G * β) f (case2BottomF β G D f h) 5) x y t =
      (1 / 120) * β ^ 6 * (horizLap 1 G)^[3] (case2BottomFUnit G D f h) x y t := by
    have ho : laplaceCoeff β (G * β) f (case2BottomF β G D f h) 5 =
        laplaceCoeff β (G * β) f (case2BottomF β G D f h) (2 * 2 + 1) := rfl
    rw [ho, laplaceCoeff_odd, case2BottomF_eq_pow_mul β G D f h, iterate_horizLap_const_mul]
    have hmul : (fun x' y' t' ↦ ((-1 : ℝ) ^ 2 / ((2 * 2 + 1).factorial : ℝ)) *
        (β ^ 3 * (horizLap β (G * β))^[2] (case2BottomFUnit G D f h) x' y' t')) =
      fun x' y' t' ↦ ((1 / 120) * β ^ 3) *
        (horizLap β (G * β))^[2] (case2BottomFUnit G D f h) x' y' t' := by
      ext x' y' t'; norm_num [Nat.factorial]; ring
    rw [hmul, horizLap_const_mul]; dsimp only
    rw [← Function.iterate_succ_apply' (horizLap β (G * β)) 2, hparam,
      iterate_horizLap_mul β 1 G _ 3]; ring
  have h6 : horizLap β (G * β) (laplaceCoeff β (G * β) f (case2BottomF β G D f h) 6) x y t =
      -(1 / 720) * β ^ 4 * (horizLap 1 G)^[4] f x y t := by
    have he : laplaceCoeff β (G * β) f (case2BottomF β G D f h) 6 =
        laplaceCoeff β (G * β) f (case2BottomF β G D f h) (2 * 3) := rfl
    rw [he, laplaceCoeff_even, horizLap_const_mul]; dsimp only
    rw [← Function.iterate_succ_apply' (horizLap β (G * β)) 3 f, hparam,
      iterate_horizLap_mul β 1 G f 4]; norm_num [Nat.factorial]; ring
  rw [h5, h6]; dsimp only [Q]; ring

/-- Pointwise $O(\beta^4)$ scaled Laplace remainder bound at fixed `(x, y, z, t)` under
$\gamma = G\beta$ and $\delta = D\beta^2$. -/
theorem scaledLaplaceRes_case2_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (G D x y z t : ℝ) :
    (fun β ↦ scaledLaplaceRes β (G * β)
        (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h)) x y z t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 4) :=
  scaledLaplaceRes_case2_surface_isBigO continuousAt_const hf hh G D x y t

/-! ### Second-Order (2+1)-Dimensional Boussinesq Equations -/

/-- Exact Euler-derived second-order (2+1)-dimensional kinematic Boussinesq residual under
$\alpha = O(\beta), \gamma = O(\beta), \delta = O(\beta^2)$, retaining the $+\frac{1}{120}$ and
$+\frac{1}{40}$ sixth-order dispersion signs and the pure-$y$ term
$-\frac{1}{2}\frac{\alpha\gamma^2}{\beta}(\eta f_{3y})_y$. -/
noncomputable def case2Boussinesq1ExactRes
    (α β γ δ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialT η x y t + deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t +
    α * (partialX (fun x' y' t' ↦ η x' y' t' * partialX f x' y' t') x y t +
      (γ / β) * partialY (fun x' y' t' ↦ η x' y' t' * partialY f x' y' t') x y t) -
    (1 / 6) * β * (deriv3 4 0 0 f x y t + 2 * (γ / β) * deriv3 2 2 0 f x y t +
      (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
    (1 / 2) * α * β * partialX (fun x' y' t' ↦ η x' y' t' * deriv3 3 0 0 f x' y' t') x y t -
    (1 / 2) * α * γ * (partialX η x y t * deriv3 1 2 0 f x y t +
      2 * η x y t * deriv3 2 2 0 f x y t + partialY η x y t * deriv3 2 1 0 f x y t) -
    (1 / 2) * (α * γ ^ 2 / β) *
      partialY (fun x' y' t' ↦ η x' y' t' * deriv3 0 3 0 f x' y' t') x y t +
    (1 / 120) * β ^ 2 * deriv3 6 0 0 f x y t +
    (1 / 40) * β * γ * (deriv3 4 2 0 f x y t + (γ / β) * deriv3 2 4 0 f x y t +
      (1 / 3) * (γ / β) ^ 2 * deriv3 0 6 0 f x y t) -
    δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
      (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t)

theorem case2Boussinesq1ExactRes_def (α β γ δ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case2Boussinesq1ExactRes α β γ δ f η h = fun x y t ↦ partialT η x y t +
      deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t + α * (partialX (fun x' y' t' ↦
        η x' y' t' * partialX f x' y' t') x y t + (γ / β) * partialY (fun x' y' t' ↦
          η x' y' t' * partialY f x' y' t') x y t) - (1 / 6) * β * (deriv3 4 0 0 f x y t +
        2 * (γ / β) * deriv3 2 2 0 f x y t + (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
      (1 / 2) * α * β * partialX (fun x' y' t' ↦ η x' y' t' * deriv3 3 0 0 f x' y' t') x y t -
      (1 / 2) * α * γ * (partialX η x y t * deriv3 1 2 0 f x y t +
        2 * η x y t * deriv3 2 2 0 f x y t + partialY η x y t * deriv3 2 1 0 f x y t) -
      (1 / 2) * (α * γ ^ 2 / β) * partialY (fun x' y' t' ↦
        η x' y' t' * deriv3 0 3 0 f x' y' t') x y t + (1 / 120) * β ^ 2 * deriv3 6 0 0 f x y t +
      (1 / 40) * β * γ * (deriv3 4 2 0 f x y t + (γ / β) * deriv3 2 4 0 f x y t +
        (1 / 3) * (γ / β) ^ 2 * deriv3 0 6 0 f x y t) - δ * (partialX (fun x' y' t' ↦
          h x' y' * partialX f x' y' t') x y t + (γ / β) * partialY (fun x' y' t' ↦
            h x' y' * partialY f x' y' t') x y t) := rfl

@[simp, grind =] theorem case2Boussinesq1ExactRes_apply
    (α β γ δ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2Boussinesq1ExactRes α β γ δ f η h x y t = partialT η x y t +
      deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t + α * (partialX (fun x' y' t' ↦
        η x' y' t' * partialX f x' y' t') x y t + (γ / β) * partialY (fun x' y' t' ↦
          η x' y' t' * partialY f x' y' t') x y t) - (1 / 6) * β * (deriv3 4 0 0 f x y t +
        2 * (γ / β) * deriv3 2 2 0 f x y t + (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
      (1 / 2) * α * β * partialX (fun x' y' t' ↦ η x' y' t' * deriv3 3 0 0 f x' y' t') x y t -
      (1 / 2) * α * γ * (partialX η x y t * deriv3 1 2 0 f x y t +
        2 * η x y t * deriv3 2 2 0 f x y t + partialY η x y t * deriv3 2 1 0 f x y t) -
      (1 / 2) * (α * γ ^ 2 / β) * partialY (fun x' y' t' ↦
        η x' y' t' * deriv3 0 3 0 f x' y' t') x y t + (1 / 120) * β ^ 2 * deriv3 6 0 0 f x y t +
      (1 / 40) * β * γ * (deriv3 4 2 0 f x y t + (γ / β) * deriv3 2 4 0 f x y t +
        (1 / 3) * (γ / β) ^ 2 * deriv3 0 6 0 f x y t) - δ * (partialX (fun x' y' t' ↦
          h x' y' * partialX f x' y' t') x y t + (γ / β) * partialY (fun x' y' t' ↦
            h x' y' * partialY f x' y' t') x y t) := rfl

/-- Expanded product-rule evaluation of `case2Boussinesq1ExactRes` on smooth `f`, `η`, and `h`. -/
theorem case2Boussinesq1ExactRes_eq {f η : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hη : IsSmooth3 η)
    {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (α β γ δ x y t : ℝ) :
    case2Boussinesq1ExactRes α β γ δ f η h x y t = partialT η x y t + deriv3 2 0 0 f x y t +
      (γ / β) * deriv3 0 2 0 f x y t + α * ((partialX η x y t * partialX f x y t +
        η x y t * deriv3 2 0 0 f x y t) + (γ / β) * (partialY η x y t * partialY f x y t +
          η x y t * deriv3 0 2 0 f x y t)) - (1 / 6) * β * (deriv3 4 0 0 f x y t +
        2 * (γ / β) * deriv3 2 2 0 f x y t + (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
      (1 / 2) * α * β * (partialX η x y t * deriv3 3 0 0 f x y t +
        η x y t * deriv3 4 0 0 f x y t) - (1 / 2) * α * γ * (partialX η x y t *
          deriv3 1 2 0 f x y t + 2 * η x y t * deriv3 2 2 0 f x y t +
        partialY η x y t * deriv3 2 1 0 f x y t) - (1 / 2) * (α * γ ^ 2 / β) *
        (partialY η x y t * deriv3 0 3 0 f x y t + η x y t * deriv3 0 4 0 f x y t) +
      (1 / 120) * β ^ 2 * deriv3 6 0 0 f x y t + (1 / 40) * β * γ * (deriv3 4 2 0 f x y t +
        (γ / β) * deriv3 2 4 0 f x y t + (1 / 3) * (γ / β) ^ 2 * deriv3 0 6 0 f x y t) -
      δ * ((partial2X h x y * partialX f x y t + h x y * deriv3 2 0 0 f x y t) +
        (γ / β) * (partial2Y h x y * partialY f x y t + h x y * deriv3 0 2 0 f x y t)) := by
  have hbx : (fun x' y' t' ↦ h x' y' * partialX f x' y' t') =
      fun x' y' t' ↦ liftBathymetry h x' y' t' * partialX f x' y' t' := rfl
  have hby : (fun x' y' t' ↦ h x' y' * partialY f x' y' t') =
      fun x' y' t' ↦ liftBathymetry h x' y' t' * partialY f x' y' t' := rfl
  rw [case2Boussinesq1ExactRes_apply, hbx, hby, partialX_mul_apply hη hf.partialX,
    partialY_mul_apply hη hf.partialY, partialX_mul_apply hη (hf.deriv3 3 0 0),
    partialY_mul_apply hη (hf.deriv3 0 3 0), partialX_mul_apply hh.liftBathymetry hf.partialX,
    partialY_mul_apply hh.liftBathymetry hf.partialY]
  simp only [partialX_liftBathymetry, partialY_liftBathymetry, liftBathymetry_apply,
    partialX_deriv3 3 0 0 f, partialY_deriv3 hf 0 3 0, ← deriv3_two_zero_zero,
    ← deriv3_zero_two_zero]

/-- Smoothness closure of `case2Boussinesq1ExactRes`. -/
theorem IsSmooth3.case2Boussinesq1ExactRes {f η : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f)
    (hη : IsSmooth3 η) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (α β γ δ : ℝ) :
    IsSmooth3 (case2Boussinesq1ExactRes α β γ δ f η h) := by
  rw [case2Boussinesq1ExactRes_def]
  exact (((((((((hη.partialT.add (hf.deriv3 2 0 0)).add ((hf.deriv3 0 2 0).const_mul (γ / β))).add
    (((hη.mul hf.partialX).partialX.add
      (((hη.mul hf.partialY).partialY).const_mul (γ / β))).const_mul α)).sub
    ((((hf.deriv3 4 0 0).add ((hf.deriv3 2 2 0).const_mul (2 * (γ / β)))).add
      ((hf.deriv3 0 4 0).const_mul ((γ / β) ^ 2))).const_mul ((1 / 6) * β))).sub
    ((hη.mul (hf.deriv3 3 0 0)).partialX.const_mul ((1 / 2) * α * β))).sub
    ((((hη.partialX.mul (hf.deriv3 1 2 0)).add ((hη.const_mul 2).mul (hf.deriv3 2 2 0))).add
      (hη.partialY.mul (hf.deriv3 2 1 0))).const_mul ((1 / 2) * α * γ))).sub
    ((hη.mul (hf.deriv3 0 3 0)).partialY.const_mul ((1 / 2) * (α * γ ^ 2 / β)))).add
    ((hf.deriv3 6 0 0).const_mul ((1 / 120) * β ^ 2))).add
    ((((hf.deriv3 4 2 0).add ((hf.deriv3 2 4 0).const_mul (γ / β))).add
      ((hf.deriv3 0 6 0).const_mul ((1 / 3) * (γ / β) ^ 2))).const_mul ((1 / 40) * β * γ))).sub
    ((((hh.liftBathymetry.mul hf.partialX).partialX).add
      (((hh.liftBathymetry.mul hf.partialY).partialY).const_mul (γ / β))).const_mul δ)

/-- Verbatim printed second-order (2+1)-dimensional kinematic Boussinesq residual (with minus
signs on the sixth-order dispersion terms and the pure-$y$ second-order nonlinear dispersion term
omitted). -/
noncomputable def case2Boussinesq1PaperRes
    (α β γ δ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialT η x y t + deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t +
    α * (partialX (fun x' y' t' ↦ η x' y' t' * partialX f x' y' t') x y t +
      (γ / β) * partialY (fun x' y' t' ↦ η x' y' t' * partialY f x' y' t') x y t) -
    (1 / 6) * β * (deriv3 4 0 0 f x y t + 2 * (γ / β) * deriv3 2 2 0 f x y t +
      (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
    (1 / 2) * α * β * partialX (fun x' y' t' ↦ η x' y' t' * deriv3 3 0 0 f x' y' t') x y t -
    (1 / 2) * α * γ * (partialX η x y t * deriv3 1 2 0 f x y t +
      2 * η x y t * deriv3 2 2 0 f x y t + partialY η x y t * deriv3 2 1 0 f x y t) -
    (1 / 120) * β ^ 2 * deriv3 6 0 0 f x y t -
    (1 / 40) * β * γ * (deriv3 4 2 0 f x y t + (γ / β) * deriv3 2 4 0 f x y t +
      (1 / 3) * (γ / β) ^ 2 * deriv3 0 6 0 f x y t) -
    δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
      (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t)

theorem case2Boussinesq1PaperRes_def (α β γ δ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case2Boussinesq1PaperRes α β γ δ f η h = fun x y t ↦ partialT η x y t +
      deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t + α * (partialX (fun x' y' t' ↦
        η x' y' t' * partialX f x' y' t') x y t + (γ / β) * partialY (fun x' y' t' ↦
          η x' y' t' * partialY f x' y' t') x y t) - (1 / 6) * β * (deriv3 4 0 0 f x y t +
        2 * (γ / β) * deriv3 2 2 0 f x y t + (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
      (1 / 2) * α * β * partialX (fun x' y' t' ↦ η x' y' t' * deriv3 3 0 0 f x' y' t') x y t -
      (1 / 2) * α * γ * (partialX η x y t * deriv3 1 2 0 f x y t +
        2 * η x y t * deriv3 2 2 0 f x y t + partialY η x y t * deriv3 2 1 0 f x y t) -
      (1 / 120) * β ^ 2 * deriv3 6 0 0 f x y t - (1 / 40) * β * γ * (deriv3 4 2 0 f x y t +
        (γ / β) * deriv3 2 4 0 f x y t + (1 / 3) * (γ / β) ^ 2 * deriv3 0 6 0 f x y t) -
      δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
        (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := rfl

@[simp, grind =] theorem case2Boussinesq1PaperRes_apply
    (α β γ δ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2Boussinesq1PaperRes α β γ δ f η h x y t = partialT η x y t +
      deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t + α * (partialX (fun x' y' t' ↦
        η x' y' t' * partialX f x' y' t') x y t + (γ / β) * partialY (fun x' y' t' ↦
          η x' y' t' * partialY f x' y' t') x y t) - (1 / 6) * β * (deriv3 4 0 0 f x y t +
        2 * (γ / β) * deriv3 2 2 0 f x y t + (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
      (1 / 2) * α * β * partialX (fun x' y' t' ↦ η x' y' t' * deriv3 3 0 0 f x' y' t') x y t -
      (1 / 2) * α * γ * (partialX η x y t * deriv3 1 2 0 f x y t +
        2 * η x y t * deriv3 2 2 0 f x y t + partialY η x y t * deriv3 2 1 0 f x y t) -
      (1 / 120) * β ^ 2 * deriv3 6 0 0 f x y t - (1 / 40) * β * γ * (deriv3 4 2 0 f x y t +
        (γ / β) * deriv3 2 4 0 f x y t + (1 / 3) * (γ / β) ^ 2 * deriv3 0 6 0 f x y t) -
      δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
        (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := rfl

/-- Expanded product-rule evaluation of `case2Boussinesq1PaperRes` on smooth `f`, `η`, and `h`. -/
theorem case2Boussinesq1PaperRes_eq {f η : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hη : IsSmooth3 η)
    {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (α β γ δ x y t : ℝ) :
    case2Boussinesq1PaperRes α β γ δ f η h x y t = partialT η x y t + deriv3 2 0 0 f x y t +
      (γ / β) * deriv3 0 2 0 f x y t + α * ((partialX η x y t * partialX f x y t +
        η x y t * deriv3 2 0 0 f x y t) + (γ / β) * (partialY η x y t * partialY f x y t +
          η x y t * deriv3 0 2 0 f x y t)) - (1 / 6) * β * (deriv3 4 0 0 f x y t +
        2 * (γ / β) * deriv3 2 2 0 f x y t + (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
      (1 / 2) * α * β * (partialX η x y t * deriv3 3 0 0 f x y t +
        η x y t * deriv3 4 0 0 f x y t) - (1 / 2) * α * γ * (partialX η x y t *
          deriv3 1 2 0 f x y t + 2 * η x y t * deriv3 2 2 0 f x y t +
        partialY η x y t * deriv3 2 1 0 f x y t) - (1 / 120) * β ^ 2 * deriv3 6 0 0 f x y t -
      (1 / 40) * β * γ * (deriv3 4 2 0 f x y t + (γ / β) * deriv3 2 4 0 f x y t +
        (1 / 3) * (γ / β) ^ 2 * deriv3 0 6 0 f x y t) - δ * ((partial2X h x y * partialX f x y t +
          h x y * deriv3 2 0 0 f x y t) + (γ / β) * (partial2Y h x y * partialY f x y t +
            h x y * deriv3 0 2 0 f x y t)) := by
  have hbx : (fun x' y' t' ↦ h x' y' * partialX f x' y' t') =
      fun x' y' t' ↦ liftBathymetry h x' y' t' * partialX f x' y' t' := rfl
  have hby : (fun x' y' t' ↦ h x' y' * partialY f x' y' t') =
      fun x' y' t' ↦ liftBathymetry h x' y' t' * partialY f x' y' t' := rfl
  rw [case2Boussinesq1PaperRes_apply, hbx, hby, partialX_mul_apply hη hf.partialX,
    partialY_mul_apply hη hf.partialY, partialX_mul_apply hη (hf.deriv3 3 0 0),
    partialX_mul_apply hh.liftBathymetry hf.partialX,
    partialY_mul_apply hh.liftBathymetry hf.partialY]
  simp only [partialX_liftBathymetry, partialY_liftBathymetry, liftBathymetry_apply,
    partialX_deriv3 3 0 0 f, ← deriv3_two_zero_zero, ← deriv3_zero_two_zero]

/-- Smoothness closure of `case2Boussinesq1PaperRes`. -/
theorem IsSmooth3.case2Boussinesq1PaperRes {f η : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f)
    (hη : IsSmooth3 η) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (α β γ δ : ℝ) :
    IsSmooth3 (case2Boussinesq1PaperRes α β γ δ f η h) := by
  rw [case2Boussinesq1PaperRes_def]
  exact ((((((((hη.partialT.add (hf.deriv3 2 0 0)).add ((hf.deriv3 0 2 0).const_mul (γ / β))).add
    (((hη.mul hf.partialX).partialX.add
      (((hη.mul hf.partialY).partialY).const_mul (γ / β))).const_mul α)).sub
    ((((hf.deriv3 4 0 0).add ((hf.deriv3 2 2 0).const_mul (2 * (γ / β)))).add
      ((hf.deriv3 0 4 0).const_mul ((γ / β) ^ 2))).const_mul ((1 / 6) * β))).sub
    ((hη.mul (hf.deriv3 3 0 0)).partialX.const_mul ((1 / 2) * α * β))).sub
    ((((hη.partialX.mul (hf.deriv3 1 2 0)).add ((hη.const_mul 2).mul (hf.deriv3 2 2 0))).add
      (hη.partialY.mul (hf.deriv3 2 1 0))).const_mul ((1 / 2) * α * γ))).sub
    ((hf.deriv3 6 0 0).const_mul ((1 / 120) * β ^ 2))).sub
    ((((hf.deriv3 4 2 0).add ((hf.deriv3 2 4 0).const_mul (γ / β))).add
      ((hf.deriv3 0 6 0).const_mul ((1 / 3) * (γ / β) ^ 2))).const_mul ((1 / 40) * β * γ))).sub
    ((((hh.liftBathymetry.mul hf.partialX).partialX).add
      (((hh.liftBathymetry.mul hf.partialY).partialY).const_mul (γ / β))).const_mul δ)

/-- Exact difference between `case2Boussinesq1ExactRes` and `case2Boussinesq1PaperRes`. -/
theorem case2Boussinesq1ExactRes_sub_paper
    (α β γ δ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2Boussinesq1ExactRes α β γ δ f η h x y t -
        case2Boussinesq1PaperRes α β γ δ f η h x y t = -(1 / 2) * (α * γ ^ 2 / β) *
        partialY (fun x' y' t' ↦ η x' y' t' * deriv3 0 3 0 f x' y' t') x y t +
      (1 / 60) * β ^ 2 * deriv3 6 0 0 f x y t + (1 / 20) * β * γ * (deriv3 4 2 0 f x y t +
        (γ / β) * deriv3 2 4 0 f x y t + (1 / 3) * (γ / β) ^ 2 * deriv3 0 6 0 f x y t) := by
  rw [case2Boussinesq1ExactRes_apply, case2Boussinesq1PaperRes_apply]; ring

private lemma case2_surface_deriv_decomp
    {f η : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (A G D x y t : ℝ) :
    (∃ Ax : ℝ → ℝ, ContinuousAt Ax 0 ∧ ∀ β,
      partial4X (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h))
          x y (1 + A * β * η x y t) t =
        partialX f x y t - (1 / 2) * β * (deriv3 3 0 0 f x y t + G * deriv3 1 2 0 f x y t) +
          β ^ 2 * Ax β) ∧
    (∃ Ay : ℝ → ℝ, ContinuousAt Ay 0 ∧ ∀ β,
      partial4Y (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h))
          x y (1 + A * β * η x y t) t =
        partialY f x y t - (1 / 2) * β * (deriv3 2 1 0 f x y t + G * deriv3 0 3 0 f x y t) +
          β ^ 2 * Ay β) ∧
    (∃ Az : ℝ → ℝ, ContinuousAt Az 0 ∧ ∀ β,
      partial4Z (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h))
          x y (1 + A * β * η x y t) t =
        -β * (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t) + β ^ 2 * Az β) := by
  set U := case2BottomFUnit G D f h; set z : ℝ → ℝ := fun β ↦ 1 + A * β * η x y t
  refine ⟨⟨fun β ↦ -(1 / 2) * (2 * A * η x y t + A ^ 2 * β * η x y t ^ 2) *
        (deriv3 3 0 0 f x y t + G * deriv3 1 2 0 f x y t) +
      (1 / 24) * z β ^ 4 *
        (deriv3 5 0 0 f x y t + 2 * G * deriv3 3 2 0 f x y t + G ^ 2 * deriv3 1 4 0 f x y t) -
      (1 / 720) * z β ^ 6 * β * (deriv3 7 0 0 f x y t + 3 * G * deriv3 5 2 0 f x y t +
        3 * G ^ 2 * deriv3 3 4 0 f x y t + G ^ 3 * deriv3 1 6 0 f x y t) +
      z β * β * partialX U x y t -
      (1 / 6) * z β ^ 3 * β ^ 2 * (deriv3 3 0 0 U x y t + G * deriv3 1 2 0 U x y t) +
      (1 / 120) * z β ^ 5 * β ^ 3 *
        (deriv3 5 0 0 U x y t + 2 * G * deriv3 3 2 0 U x y t + G ^ 2 * deriv3 1 4 0 U x y t),
    by fun_prop, fun β ↦ ?_⟩,
    ⟨fun β ↦ -(1 / 2) * (2 * A * η x y t + A ^ 2 * β * η x y t ^ 2) *
        (deriv3 2 1 0 f x y t + G * deriv3 0 3 0 f x y t) +
      (1 / 24) * z β ^ 4 *
        (deriv3 4 1 0 f x y t + 2 * G * deriv3 2 3 0 f x y t + G ^ 2 * deriv3 0 5 0 f x y t) -
      (1 / 720) * z β ^ 6 * β * (deriv3 6 1 0 f x y t + 3 * G * deriv3 4 3 0 f x y t +
        3 * G ^ 2 * deriv3 2 5 0 f x y t + G ^ 3 * deriv3 0 7 0 f x y t) +
      z β * β * partialY U x y t -
      (1 / 6) * z β ^ 3 * β ^ 2 * (deriv3 2 1 0 U x y t + G * deriv3 0 3 0 U x y t) +
      (1 / 120) * z β ^ 5 * β ^ 3 *
        (deriv3 4 1 0 U x y t + 2 * G * deriv3 2 3 0 U x y t + G ^ 2 * deriv3 0 5 0 U x y t),
    by fun_prop, fun β ↦ ?_⟩,
    ⟨fun β ↦ β * U x y t - A * η x y t * (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t) -
      (1 / 2) * z β ^ 2 * β ^ 2 * (deriv3 2 0 0 U x y t + G * deriv3 0 2 0 U x y t) +
      (1 / 6) * z β ^ 3 *
        (deriv3 4 0 0 f x y t + 2 * G * deriv3 2 2 0 f x y t + G ^ 2 * deriv3 0 4 0 f x y t) +
      (1 / 24) * z β ^ 4 * β ^ 3 *
        (deriv3 4 0 0 U x y t + 2 * G * deriv3 2 2 0 U x y t + G ^ 2 * deriv3 0 4 0 U x y t) -
      (1 / 120) * z β ^ 5 * β * (deriv3 6 0 0 f x y t + 3 * G * deriv3 4 2 0 f x y t +
        3 * G ^ 2 * deriv3 2 4 0 f x y t + G ^ 3 * deriv3 0 6 0 f x y t),
    by fun_prop, fun β ↦ ?_⟩⟩
  · rw [partial4X_potentialTrunc_six hf (hf.case2BottomF hh β G D),
      case2BottomF_eq_pow_mul β G D f h]
    simp only [partialX_const_mul, deriv3_const_mul]; dsimp only [z, U]; ring
  · rw [partial4Y_potentialTrunc_six hf (hf.case2BottomF hh β G D),
      case2BottomF_eq_pow_mul β G D f h]
    simp only [partialY_const_mul, deriv3_const_mul]; dsimp only [z, U]; ring
  · rw [partial4Z_potentialTrunc_six hf (hf.case2BottomF hh β G D),
      case2BottomF_eq_pow_mul β G D f h]
    simp only [deriv3_const_mul]; dsimp only [z, U]; ring

/-- Asymptotic derivation of `case2Boussinesq1ExactRes` from `scaledKinematicRes` on
`potentialTrunc 6 β (G * β) f (case2BottomF β G D f h)` up to $O(\beta^3)$ on `𝓝[>] (0 : ℝ)`. -/
theorem scaledKinematicRes_case2_isBigO
    {f η : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hη : IsSmooth3 η)
    {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (A G D x y t : ℝ) :
    (fun β ↦ scaledKinematicRes (A * β) β (G * β)
        (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h)) η x y t -
      case2Boussinesq1ExactRes (A * β) β (G * β) (D * β ^ 2) f η h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
  obtain ⟨⟨Ax, hAx, hx_eq⟩, ⟨Ay, hAy, hy_eq⟩, _⟩ := case2_surface_deriv_decomp hf hh A G D x y t
  set U := case2BottomFUnit G D f h; set z : ℝ → ℝ := fun β ↦ 1 + A * β * η x y t
  set Qz : ℝ → ℝ := fun β ↦
    (1 / 2) * z β ^ 2 * (deriv3 2 0 0 U x y t + G * deriv3 0 2 0 U x y t) -
      (1 / 6) * (3 * A ^ 2 * η x y t ^ 2 + A ^ 3 * β * η x y t ^ 3) *
        (deriv3 4 0 0 f x y t + 2 * G * deriv3 2 2 0 f x y t + G ^ 2 * deriv3 0 4 0 f x y t) -
      (1 / 24) * z β ^ 4 * β *
        (deriv3 4 0 0 U x y t + 2 * G * deriv3 2 2 0 U x y t + G ^ 2 * deriv3 0 4 0 U x y t) +
      (1 / 120) * (5 * A * η x y t + 10 * A ^ 2 * β * η x y t ^ 2 +
          10 * A ^ 3 * β ^ 2 * η x y t ^ 3 + 5 * A ^ 4 * β ^ 3 * η x y t ^ 4 +
          A ^ 5 * β ^ 4 * η x y t ^ 5) *
        (deriv3 6 0 0 f x y t + 3 * G * deriv3 4 2 0 f x y t +
          3 * G ^ 2 * deriv3 2 4 0 f x y t + G ^ 3 * deriv3 0 6 0 f x y t)
  have hQz : ContinuousAt Qz 0 := by fun_prop
  set Q : ℝ → ℝ := fun β ↦ A * partialX η x y t * Ax β + A * G * partialY η x y t * Ay β + Qz β
  have hQ : ContinuousAt Q 0 :=
    ((continuousAt_const.mul hAx).add (continuousAt_const.mul hAy)).add hQz
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := Q) hQ fun β hβ ↦ ?_
  have hβ0 : β ≠ 0 := hβ.ne'
  set Mz : ℝ → ℝ := fun β ↦ -((deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t) +
    A * β * η x y t * (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t) -
    (1 / 6) * (β + 3 * A * β ^ 2 * η x y t) *
      (deriv3 4 0 0 f x y t + 2 * G * deriv3 2 2 0 f x y t + G ^ 2 * deriv3 0 4 0 f x y t) +
    (1 / 120) * β ^ 2 * (deriv3 6 0 0 f x y t + 3 * G * deriv3 4 2 0 f x y t +
      3 * G ^ 2 * deriv3 2 4 0 f x y t + G ^ 3 * deriv3 0 6 0 f x y t) -
    β ^ 2 * U x y t + β ^ 3 * Qz β)
  have hz_prod : partial4Z (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h))
      x y (1 + A * β * η x y t) t = β * Mz β := by
    rw [partial4Z_potentialTrunc_six hf (hf.case2BottomF hh β G D),
      case2BottomF_eq_pow_mul β G D f h]
    simp only [deriv3_const_mul]; dsimp only [Mz, Qz, z, U]; ring
  have h1b : (1 / β) * (β * Mz β) = Mz β := by field_simp [hβ0]
  have hdiv : G * β / β = G := mul_div_cancel_right₀ G hβ0
  have hdiv2 : A * β * (G * β) ^ 2 / β = A * β ^ 2 * G ^ 2 := by field_simp [hβ0]
  have hU_eq : U x y t = D * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
      G * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := rfl
  rw [scaledKinematicRes_apply, hx_eq β, hy_eq β, hz_prod, h1b, case2Boussinesq1ExactRes_apply,
    partialX_mul_apply hη hf.partialX, partialY_mul_apply hη hf.partialY,
    partialX_mul_apply hη (hf.deriv3 3 0 0), partialY_mul_apply hη (hf.deriv3 0 3 0),
    partialX_deriv3 3 0 0 f, partialY_deriv3 hf 0 3 0, ← deriv3_two_zero_zero,
    ← deriv3_zero_two_zero, hdiv, hdiv2]
  dsimp only [Mz, Q]; rw [hU_eq]; ring

/-- Exact Euler-derived second-order (2+1)-dimensional dynamic Boussinesq residual under
$\alpha = O(\beta), \gamma = O(\beta), \delta = O(\beta^2)$ ($\tau = 0$), retaining
$-\eta f_{yyt}$ and $+\frac{1}{2}\frac{\gamma}{\beta}(f_{yy}^2 - f_y f_{3y})$ inside
$\alpha\gamma[\cdots]$. -/
noncomputable def case2Boussinesq2ExactRes
    (α β γ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  η x y t + partialT f x y t +
    (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
    (1 / 2) * β * (deriv3 2 0 1 f x y t + (γ / β) * deriv3 0 2 1 f x y t) +
    α * β * ((1 / 2) * (deriv3 2 0 0 f x y t ^ 2 - partialX f x y t * deriv3 3 0 0 f x y t) -
      η x y t * deriv3 2 0 1 f x y t) +
    α * γ * (-η x y t * deriv3 0 2 1 f x y t + deriv3 2 0 0 f x y t * deriv3 0 2 0 f x y t -
      (1 / 2) * (partialX f x y t * deriv3 1 2 0 f x y t +
        partialY f x y t * deriv3 2 1 0 f x y t) +
      (1 / 2) * (γ / β) * (deriv3 0 2 0 f x y t ^ 2 - partialY f x y t * deriv3 0 3 0 f x y t)) +
    (1 / 24) * β ^ 2 * (deriv3 4 0 1 f x y t + 2 * (γ / β) * deriv3 2 2 1 f x y t +
      (γ / β) ^ 2 * deriv3 0 4 1 f x y t)

theorem case2Boussinesq2ExactRes_def (α β γ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) :
    case2Boussinesq2ExactRes α β γ f η = fun x y t ↦ η x y t + partialT f x y t +
      (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) - (1 / 2) * β *
        (deriv3 2 0 1 f x y t + (γ / β) * deriv3 0 2 1 f x y t) + α * β * ((1 / 2) *
          (deriv3 2 0 0 f x y t ^ 2 - partialX f x y t * deriv3 3 0 0 f x y t) -
        η x y t * deriv3 2 0 1 f x y t) + α * γ * (-η x y t * deriv3 0 2 1 f x y t +
        deriv3 2 0 0 f x y t * deriv3 0 2 0 f x y t - (1 / 2) * (partialX f x y t *
          deriv3 1 2 0 f x y t + partialY f x y t * deriv3 2 1 0 f x y t) + (1 / 2) * (γ / β) *
          (deriv3 0 2 0 f x y t ^ 2 - partialY f x y t * deriv3 0 3 0 f x y t)) +
      (1 / 24) * β ^ 2 * (deriv3 4 0 1 f x y t + 2 * (γ / β) * deriv3 2 2 1 f x y t +
        (γ / β) ^ 2 * deriv3 0 4 1 f x y t) := rfl

@[simp, grind =] theorem case2Boussinesq2ExactRes_apply
    (α β γ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2Boussinesq2ExactRes α β γ f η x y t = η x y t + partialT f x y t +
      (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) - (1 / 2) * β *
        (deriv3 2 0 1 f x y t + (γ / β) * deriv3 0 2 1 f x y t) + α * β * ((1 / 2) *
          (deriv3 2 0 0 f x y t ^ 2 - partialX f x y t * deriv3 3 0 0 f x y t) -
        η x y t * deriv3 2 0 1 f x y t) + α * γ * (-η x y t * deriv3 0 2 1 f x y t +
        deriv3 2 0 0 f x y t * deriv3 0 2 0 f x y t - (1 / 2) * (partialX f x y t *
          deriv3 1 2 0 f x y t + partialY f x y t * deriv3 2 1 0 f x y t) + (1 / 2) * (γ / β) *
          (deriv3 0 2 0 f x y t ^ 2 - partialY f x y t * deriv3 0 3 0 f x y t)) +
      (1 / 24) * β ^ 2 * (deriv3 4 0 1 f x y t + 2 * (γ / β) * deriv3 2 2 1 f x y t +
        (γ / β) ^ 2 * deriv3 0 4 1 f x y t) := rfl

/-- Smoothness closure of `case2Boussinesq2ExactRes`. -/
theorem IsSmooth3.case2Boussinesq2ExactRes {f η : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f)
    (hη : IsSmooth3 η) (α β γ : ℝ) : IsSmooth3 (case2Boussinesq2ExactRes α β γ f η) := by
  rw [case2Boussinesq2ExactRes_def]
  exact ((((((hη.add hf.partialT).add
    (((hf.partialX.pow 2).add ((hf.partialY.pow 2).const_mul (γ / β))).const_mul
      ((1 / 2) * α))).sub
    (((hf.deriv3 2 0 1).add ((hf.deriv3 0 2 1).const_mul (γ / β))).const_mul ((1 / 2) * β))).add
    (((((hf.deriv3 2 0 0).pow 2).sub (hf.partialX.mul (hf.deriv3 3 0 0))).const_mul (1 / 2) |>.sub
      (hη.mul (hf.deriv3 2 0 1))).const_mul (α * β))).add
    (((((hη.neg.mul (hf.deriv3 0 2 1)).add ((hf.deriv3 2 0 0).mul (hf.deriv3 0 2 0))).sub
      (((hf.partialX.mul (hf.deriv3 1 2 0)).add
        (hf.partialY.mul (hf.deriv3 2 1 0))).const_mul (1 / 2))).add
      ((((hf.deriv3 0 2 0).pow 2).sub
        (hf.partialY.mul (hf.deriv3 0 3 0))).const_mul ((1 / 2) * (γ / β)))).const_mul
      (α * γ))).add
    ((((hf.deriv3 4 0 1).add ((hf.deriv3 2 2 1).const_mul (2 * (γ / β)))).add
      ((hf.deriv3 0 4 1).const_mul ((γ / β) ^ 2))).const_mul ((1 / 24) * β ^ 2)))

/-- Verbatim printed second-order (2+1)-dimensional dynamic Boussinesq residual (with
$+\eta f_{yyt}$ and $+\frac{\gamma}{\beta}(f_{yy}^2 - f_y f_{3y})$ inside $\alpha\gamma[\cdots]$).
-/
noncomputable def case2Boussinesq2PaperRes
    (α β γ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  η x y t + partialT f x y t +
    (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
    (1 / 2) * β * (deriv3 2 0 1 f x y t + (γ / β) * deriv3 0 2 1 f x y t) +
    α * β * ((1 / 2) * (deriv3 2 0 0 f x y t ^ 2 - partialX f x y t * deriv3 3 0 0 f x y t) -
      η x y t * deriv3 2 0 1 f x y t) +
    α * γ * (η x y t * deriv3 0 2 1 f x y t + deriv3 2 0 0 f x y t * deriv3 0 2 0 f x y t -
      (1 / 2) * (partialX f x y t * deriv3 1 2 0 f x y t +
        partialY f x y t * deriv3 2 1 0 f x y t) +
      (γ / β) * (deriv3 0 2 0 f x y t ^ 2 - partialY f x y t * deriv3 0 3 0 f x y t)) +
    (1 / 24) * β ^ 2 * (deriv3 4 0 1 f x y t + 2 * (γ / β) * deriv3 2 2 1 f x y t +
      (γ / β) ^ 2 * deriv3 0 4 1 f x y t)

theorem case2Boussinesq2PaperRes_def (α β γ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) :
    case2Boussinesq2PaperRes α β γ f η = fun x y t ↦ η x y t + partialT f x y t +
      (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) - (1 / 2) * β *
        (deriv3 2 0 1 f x y t + (γ / β) * deriv3 0 2 1 f x y t) + α * β * ((1 / 2) *
          (deriv3 2 0 0 f x y t ^ 2 - partialX f x y t * deriv3 3 0 0 f x y t) -
        η x y t * deriv3 2 0 1 f x y t) + α * γ * (η x y t * deriv3 0 2 1 f x y t +
        deriv3 2 0 0 f x y t * deriv3 0 2 0 f x y t - (1 / 2) * (partialX f x y t *
          deriv3 1 2 0 f x y t + partialY f x y t * deriv3 2 1 0 f x y t) + (γ / β) *
          (deriv3 0 2 0 f x y t ^ 2 - partialY f x y t * deriv3 0 3 0 f x y t)) +
      (1 / 24) * β ^ 2 * (deriv3 4 0 1 f x y t + 2 * (γ / β) * deriv3 2 2 1 f x y t +
        (γ / β) ^ 2 * deriv3 0 4 1 f x y t) := rfl

@[simp, grind =] theorem case2Boussinesq2PaperRes_apply
    (α β γ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2Boussinesq2PaperRes α β γ f η x y t = η x y t + partialT f x y t +
      (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) - (1 / 2) * β *
        (deriv3 2 0 1 f x y t + (γ / β) * deriv3 0 2 1 f x y t) + α * β * ((1 / 2) *
          (deriv3 2 0 0 f x y t ^ 2 - partialX f x y t * deriv3 3 0 0 f x y t) -
        η x y t * deriv3 2 0 1 f x y t) + α * γ * (η x y t * deriv3 0 2 1 f x y t +
        deriv3 2 0 0 f x y t * deriv3 0 2 0 f x y t - (1 / 2) * (partialX f x y t *
          deriv3 1 2 0 f x y t + partialY f x y t * deriv3 2 1 0 f x y t) + (γ / β) *
          (deriv3 0 2 0 f x y t ^ 2 - partialY f x y t * deriv3 0 3 0 f x y t)) +
      (1 / 24) * β ^ 2 * (deriv3 4 0 1 f x y t + 2 * (γ / β) * deriv3 2 2 1 f x y t +
        (γ / β) ^ 2 * deriv3 0 4 1 f x y t) := rfl

/-- Smoothness closure of `case2Boussinesq2PaperRes`. -/
theorem IsSmooth3.case2Boussinesq2PaperRes {f η : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f)
    (hη : IsSmooth3 η) (α β γ : ℝ) : IsSmooth3 (case2Boussinesq2PaperRes α β γ f η) := by
  rw [case2Boussinesq2PaperRes_def]
  exact ((((((hη.add hf.partialT).add
    (((hf.partialX.pow 2).add ((hf.partialY.pow 2).const_mul (γ / β))).const_mul
      ((1 / 2) * α))).sub
    (((hf.deriv3 2 0 1).add ((hf.deriv3 0 2 1).const_mul (γ / β))).const_mul ((1 / 2) * β))).add
    (((((hf.deriv3 2 0 0).pow 2).sub (hf.partialX.mul (hf.deriv3 3 0 0))).const_mul (1 / 2) |>.sub
      (hη.mul (hf.deriv3 2 0 1))).const_mul (α * β))).add
    (((((hη.mul (hf.deriv3 0 2 1)).add ((hf.deriv3 2 0 0).mul (hf.deriv3 0 2 0))).sub
      (((hf.partialX.mul (hf.deriv3 1 2 0)).add
        (hf.partialY.mul (hf.deriv3 2 1 0))).const_mul (1 / 2))).add
      ((((hf.deriv3 0 2 0).pow 2).sub
        (hf.partialY.mul (hf.deriv3 0 3 0))).const_mul (γ / β))).const_mul (α * γ))).add
    ((((hf.deriv3 4 0 1).add ((hf.deriv3 2 2 1).const_mul (2 * (γ / β)))).add
      ((hf.deriv3 0 4 1).const_mul ((γ / β) ^ 2))).const_mul ((1 / 24) * β ^ 2)))

/-- Exact difference between `case2Boussinesq2ExactRes` and `case2Boussinesq2PaperRes`. -/
theorem case2Boussinesq2ExactRes_sub_paper (α β γ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2Boussinesq2ExactRes α β γ f η x y t - case2Boussinesq2PaperRes α β γ f η x y t =
      -2 * α * γ * η x y t * deriv3 0 2 1 f x y t - (1 / 2) * α * γ * (γ / β) *
        (deriv3 0 2 0 f x y t ^ 2 - partialY f x y t * deriv3 0 3 0 f x y t) := by
  rw [case2Boussinesq2ExactRes_apply, case2Boussinesq2PaperRes_apply]; ring

/-- Asymptotic derivation of `case2Boussinesq2ExactRes` from `scaledDynamicRes` ($\tau = 0$) on
`potentialTrunc 6 β (G * β) f (case2BottomF β G D f h)` up to $O(\beta^3)$ on `𝓝[>] (0 : ℝ)`. -/
theorem scaledDynamicRes_zeroST_case2_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (η : ℝ → ℝ → ℝ → ℝ)
    {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (A G D x y t : ℝ) :
    (fun β ↦ scaledDynamicRes (A * β) β (G * β) 0
        (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h)) η x y t -
      case2Boussinesq2ExactRes (A * β) β (G * β) f η x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
  obtain ⟨⟨Ax, hAx, hx_eq⟩, ⟨Ay, hAy, hy_eq⟩, ⟨Az, hAz, hz_eq⟩⟩ :=
    case2_surface_deriv_decomp hf hh A G D x y t
  set U := case2BottomFUnit G D f h; set z : ℝ → ℝ := fun β ↦ 1 + A * β * η x y t
  set Qt : ℝ → ℝ := fun β ↦
    -(1 / 2) * A ^ 2 * η x y t ^ 2 * (deriv3 2 0 1 f x y t + G * deriv3 0 2 1 f x y t) +
      (1 / 24) * (4 * A * η x y t + 6 * A ^ 2 * β * η x y t ^ 2 +
          4 * A ^ 3 * β ^ 2 * η x y t ^ 3 + A ^ 4 * β ^ 3 * η x y t ^ 4) *
        (deriv3 4 0 1 f x y t + 2 * G * deriv3 2 2 1 f x y t + G ^ 2 * deriv3 0 4 1 f x y t) -
      (1 / 720) * z β ^ 6 * (deriv3 6 0 1 f x y t + 3 * G * deriv3 4 2 1 f x y t +
        3 * G ^ 2 * deriv3 2 4 1 f x y t + G ^ 3 * deriv3 0 6 1 f x y t) +
      z β * partialT U x y t -
      (1 / 6) * z β ^ 3 * β * (deriv3 2 0 1 U x y t + G * deriv3 0 2 1 U x y t) +
      (1 / 120) * z β ^ 5 * β ^ 2 *
        (deriv3 4 0 1 U x y t + 2 * G * deriv3 2 2 1 U x y t + G ^ 2 * deriv3 0 4 1 U x y t)
  have hQt : ContinuousAt Qt 0 := by fun_prop
  set Bx : ℝ := -(1 / 2) * (deriv3 3 0 0 f x y t + G * deriv3 1 2 0 f x y t)
  set By : ℝ := -(1 / 2) * (deriv3 2 1 0 f x y t + G * deriv3 0 3 0 f x y t)
  set Bz : ℝ := -(deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t)
  set Q : ℝ → ℝ := fun β ↦ Qt β +
    (1 / 2) * A * (2 * partialX f x y t * Ax β + (Bx + β * Ax β) ^ 2) +
    (1 / 2) * A * G * (2 * partialY f x y t * Ay β + (By + β * Ay β) ^ 2) +
    (1 / 2) * A * (2 * Bz * Az β + β * Az β ^ 2)
  have hQ : ContinuousAt Q 0 := by
    have hqx : ContinuousAt (fun β ↦ 2 * partialX f x y t * Ax β + (Bx + β * Ax β) ^ 2) 0 :=
      (continuousAt_const.mul hAx).add ((continuousAt_const.add (continuousAt_id.mul hAx)).pow 2)
    have hqy : ContinuousAt (fun β ↦ 2 * partialY f x y t * Ay β + (By + β * Ay β) ^ 2) 0 :=
      (continuousAt_const.mul hAy).add ((continuousAt_const.add (continuousAt_id.mul hAy)).pow 2)
    have hqz : ContinuousAt (fun β ↦ 2 * Bz * Az β + β * Az β ^ 2) 0 :=
      (continuousAt_const.mul hAz).add (continuousAt_id.mul (hAz.pow 2))
    exact ((hQt.add (continuousAt_const.mul hqx)).add (continuousAt_const.mul hqy)).add
      (continuousAt_const.mul hqz)
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := Q) hQ fun β hβ ↦ ?_
  have hβ0 : β ≠ 0 := hβ.ne'
  have ht_id : partial4T (potentialTrunc 6 β (G * β) f (case2BottomF β G D f h))
      x y (1 + A * β * η x y t) t =
    partialT f x y t - (1 / 2) * β * (deriv3 2 0 1 f x y t + G * deriv3 0 2 1 f x y t) -
      A * β ^ 2 * η x y t * (deriv3 2 0 1 f x y t + G * deriv3 0 2 1 f x y t) +
      (1 / 24) * β ^ 2 * (deriv3 4 0 1 f x y t + 2 * G * deriv3 2 2 1 f x y t +
        G ^ 2 * deriv3 0 4 1 f x y t) + β ^ 3 * Qt β := by
    rw [partial4T_potentialTrunc_six hf (hf.case2BottomF hh β G D),
      case2BottomF_eq_pow_mul β G D f h]
    simp only [partialT_const_mul, deriv3_const_mul]; dsimp only [Qt, z, U]; ring
  have hdiv : G * β / β = G := mul_div_cancel_right₀ G hβ0
  have h1bz :
      (1 / β) * (-β * (deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t) + β ^ 2 * Az β) ^ 2 =
        β * (Bz + β * Az β) ^ 2 := by dsimp only [Bz]; field_simp [hβ0]
  rw [scaledDynamicRes_apply, scaledSurfaceTensionExact_apply, case2Boussinesq2ExactRes_apply,
    ht_id, hx_eq β, hy_eq β, hz_eq β, hdiv, h1bz]
  simp only [neg_zero, zero_mul, add_zero]; dsimp only [Q, Bx, By, Bz]; ring

/-! ### Smooth Counterexamples Separating Printed Formulas -/

/-- Smooth counterexample separating the sixth-order dispersion sign in the kinematic Boussinesq
equation: on $f(x,y,t) = x^6$, $\eta = 0$, $h = 0$, the exact and printed residuals differ by
$12\beta^2 \neq 0$ at $(0,0,0)$, and the printed residual fails to approximate the kinematic Euler
boundary condition to $O(\beta^3)$ on `𝓝[>] (0 : ℝ)`. -/
theorem r7c3_misprint_counterexample (α : ℝ) {β : ℝ} (hβ : 0 < β) (γ δ A G D : ℝ) :
    let f : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ x ^ 6
    let η : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsSmooth3 f ∧ IsSmooth3 η ∧ IsSmooth2 h ∧
      case2Boussinesq1ExactRes α β γ δ f η h 0 0 0 ≠
        case2Boussinesq1PaperRes α β γ δ f η h 0 0 0 ∧
      ¬ (fun b ↦ scaledKinematicRes (A * b) b (G * b)
          (potentialTrunc 6 b (G * b) f (case2BottomF b G D f h)) η 0 0 0 -
        case2Boussinesq1PaperRes (A * b) b (G * b) (D * b ^ 2) f η h 0 0 0)
        =O[𝓝[>] (0 : ℝ)] (fun b ↦ b ^ 3) := by
  dsimp only
  set f : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ x ^ 6
  set η : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  set h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hf : IsSmooth3 f := isSmooth3_coordX.pow 6
  have hη : IsSmooth3 η := IsSmooth3.const 0
  have hh : IsSmooth2 h := IsSmooth2.const 0
  have hfl : f = lift1DSurface (fun x _ ↦ x ^ 6) := rfl
  have hdiff : ∀ a b g d, case2Boussinesq1ExactRes a b g d f η h 0 0 0 -
      case2Boussinesq1PaperRes a b g d f η h 0 0 0 = 12 * b ^ 2 := fun a b g d ↦ by
    rw [case2Boussinesq1ExactRes_sub_paper, hfl, deriv3_lift1DSurface, deriv2_fst_pow_self 6,
      deriv3_lift1DSurface_succ 4 1 0, deriv3_lift1DSurface_succ 2 3 0,
      deriv3_lift1DSurface_succ 0 5 0]
    have h0 : (fun x' y' t' ↦ η x' y' t' *
        deriv3 0 3 0 (lift1DSurface fun x _ ↦ x ^ 6) x' y' t') = fun _ _ _ ↦ 0 := by ext; simp [η]
    rw [h0, partialY_const_apply, lift1DSurface_apply]; norm_num [Nat.factorial]; ring
  refine ⟨hf, hη, hh, fun heq ↦ ?_, ?_⟩
  · have hpos : 0 < 12 * β ^ 2 := by positivity
    linarith [hdiff α β γ δ]
  · refine not_isBigO_pow_nhdsGT_of_eq_add_bigO (c := 12) (m := 2) (by norm_num) (by omega) ?_
    refine (scaledKinematicRes_case2_isBigO hf hη hh A G D 0 0 0).congr'
      (Filter.Eventually.of_forall fun b ↦ ?_) EventuallyEq.rfl
    dsimp only; linarith [hdiff (A * b) b (G * b) (D * b ^ 2)]

/-- Smooth counterexample isolating the omitted pure-$y$ term
$-\frac{1}{2}\frac{\alpha\gamma^2}{\beta}(\eta f_{3y})_y$ in the kinematic Boussinesq equation: on
$f(x,y,t) = y^3$, $\eta(x,y,t) = y$, $h = 0$, the exact and printed residuals differ by
$-3\alpha\gamma^2/\beta \neq 0$ at $(0,0,0)$, and the printed residual fails to approximate the
kinematic Euler boundary condition to $O(\beta^3)$ whenever $A G^2 \neq 0$. -/
theorem r7c3_omitted_y_term_counterexample {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (δ : ℝ) {A G : ℝ} (hA : A ≠ 0) (hG : G ≠ 0) (D : ℝ) :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ y _ ↦ y ^ 3
    let η : ℝ → ℝ → ℝ → ℝ := fun _ y _ ↦ y
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsSmooth3 f ∧ IsSmooth3 η ∧ IsSmooth2 h ∧
      case2Boussinesq1ExactRes α β γ δ f η h 0 0 0 ≠
        case2Boussinesq1PaperRes α β γ δ f η h 0 0 0 ∧
      ¬ (fun b ↦ scaledKinematicRes (A * b) b (G * b)
          (potentialTrunc 6 b (G * b) f (case2BottomF b G D f h)) η 0 0 0 -
        case2Boussinesq1PaperRes (A * b) b (G * b) (D * b ^ 2) f η h 0 0 0)
        =O[𝓝[>] (0 : ℝ)] (fun b ↦ b ^ 3) := by
  dsimp only
  set f : ℝ → ℝ → ℝ → ℝ := fun _ y _ ↦ y ^ 3
  set η : ℝ → ℝ → ℝ → ℝ := fun _ y _ ↦ y
  set h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hf : IsSmooth3 f := isSmooth3_coordY.pow 3
  have hη : IsSmooth3 η := isSmooth3_coordY
  have hh : IsSmooth2 h := IsSmooth2.const 0
  have hfl : f = liftY (fun y _ ↦ y ^ 3) := rfl
  have h030 : deriv3 0 3 0 f = fun _ _ _ ↦ 6 := by
    rw [hfl, deriv3_zero_liftY, deriv2_fst_pow_self 3]; ext; norm_num [liftY, Nat.factorial]
  have h060 : deriv3 0 6 0 f = fun _ _ _ ↦ 0 := by
    have h4 : deriv3 0 4 0 f = fun _ _ _ ↦ 0 := by
      rw [← partialY_deriv3 hf 0 3 0, h030, partialY_const]
    have h5 : deriv3 0 5 0 f = fun _ _ _ ↦ 0 := by
      rw [← partialY_deriv3 hf 0 4 0, h4, partialY_const]
    rw [← partialY_deriv3 hf 0 5 0, h5, partialY_const]
  have hdiff : ∀ a b g d, case2Boussinesq1ExactRes a b g d f η h 0 0 0 -
      case2Boussinesq1PaperRes a b g d f η h 0 0 0 = -3 * (a * g ^ 2 / b) := fun a b g d ↦ by
    rw [case2Boussinesq1ExactRes_sub_paper, h030, h060, hfl, deriv3_succ_liftY 5 0 0,
      deriv3_succ_liftY 3 2 0, deriv3_succ_liftY 1 4 0]
    have hpy : (fun x' y' t' ↦ η x' y' t' * (6 : ℝ)) = fun _ y' _ ↦ 6 * y' := by
      ext; dsimp only [η]; ring
    rw [hpy, partialY_const_mul_apply, partialY_coordY]; ring
  refine ⟨hf, hη, hh, fun heq ↦ ?_, ?_⟩
  · have hpos : 0 < α * γ ^ 2 / β := by positivity
    linarith [hdiff α β γ δ]
  · have hc : -3 * A * G ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hA) (pow_ne_zero 2 hG)
    refine not_isBigO_pow_nhdsGT_of_eq_add_bigO (c := -3 * A * G ^ 2) (m := 2) hc (by omega) ?_
    refine (scaledKinematicRes_case2_isBigO hf hη hh A G D 0 0 0).congr'
      (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun b (hb : 0 < b) ↦ ?_))
      EventuallyEq.rfl
    dsimp only; have hb0 : b ≠ 0 := hb.ne'
    have hsimp : -3 * (A * b * (G * b) ^ 2 / b) = -3 * A * G ^ 2 * b ^ 2 := by field_simp [hb0]
    linarith [hdiff (A * b) b (G * b) (D * b ^ 2)]

/-- Smooth counterexample separating the factor $\frac{1}{2}$ on
$\frac{\gamma}{\beta}(f_{yy}^2 - f_y f_{3y})$ in the dynamic Boussinesq equation: on
$f(x,y,t) = y^2$, $\eta = 0$, $h = 0$, the exact and printed residuals differ by
$-2\alpha\gamma^2/\beta \neq 0$ at $(0,0,0)$, and the printed residual fails to approximate the
dynamic Euler boundary condition to $O(\beta^3)$ whenever $A G^2 \neq 0$. -/
theorem r8c3_misprint_counterexample {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {A G : ℝ} (hA : A ≠ 0) (hG : G ≠ 0) (D : ℝ) :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ y _ ↦ y ^ 2
    let η : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsSmooth3 f ∧ IsSmooth3 η ∧ IsSmooth2 h ∧
      case2Boussinesq2ExactRes α β γ f η 0 0 0 ≠ case2Boussinesq2PaperRes α β γ f η 0 0 0 ∧
      ¬ (fun b ↦ scaledDynamicRes (A * b) b (G * b) 0
          (potentialTrunc 6 b (G * b) f (case2BottomF b G D f h)) η 0 0 0 -
        case2Boussinesq2PaperRes (A * b) b (G * b) f η 0 0 0)
        =O[𝓝[>] (0 : ℝ)] (fun b ↦ b ^ 3) := by
  dsimp only
  set f : ℝ → ℝ → ℝ → ℝ := fun _ y _ ↦ y ^ 2
  set η : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  set h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hf : IsSmooth3 f := isSmooth3_coordY.pow 2
  have hη : IsSmooth3 η := IsSmooth3.const 0
  have hh : IsSmooth2 h := IsSmooth2.const 0
  have hfyy : deriv3 0 2 0 f = fun _ _ _ ↦ 2 := by
    change deriv3 0 2 0 (liftY fun y _ ↦ y ^ 2) = _
    rw [deriv3_zero_liftY, deriv2_fst_pow_self 2]; ext; norm_num [liftY, Nat.factorial]
  have hfyyy : deriv3 0 3 0 f = fun _ _ _ ↦ 0 := by
    rw [← partialY_deriv3 hf 0 2 0, hfyy, partialY_const]
  have hdiff : ∀ a b g, case2Boussinesq2ExactRes a b g f η 0 0 0 -
      case2Boussinesq2PaperRes a b g f η 0 0 0 = -2 * a * g * (g / b) := fun a b g ↦ by
    rw [case2Boussinesq2ExactRes_sub_paper, hfyy, hfyyy]; dsimp only [η]; ring
  refine ⟨hf, hη, hh, fun heq ↦ ?_, ?_⟩
  · have hpos : 0 < α * γ * (γ / β) := by positivity
    linarith [hdiff α β γ]
  · have hc : -2 * A * G ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hA) (pow_ne_zero 2 hG)
    refine not_isBigO_pow_nhdsGT_of_eq_add_bigO (c := -2 * A * G ^ 2) (m := 2) hc (by omega) ?_
    refine (scaledDynamicRes_zeroST_case2_isBigO hf η hh A G D 0 0 0).congr'
      (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun b (hb : 0 < b) ↦ ?_))
      EventuallyEq.rfl
    dsimp only; have hb0 : b ≠ 0 := hb.ne'
    have hsimp : -2 * (A * b) * (G * b) * (G * b / b) = -2 * A * G ^ 2 * b ^ 2 := by
      field_simp [hb0]
    linarith [hdiff (A * b) b (G * b)]

/-- Smooth counterexample isolating the $+\eta f_{yyt}$ sign inside $\alpha\gamma[\cdots]$ in the
dynamic Boussinesq equation: on $f(x,y,t) = y^2 t$, $\eta = 1$, $h = 0$, the exact and printed
residuals differ by $-4\alpha\gamma \neq 0$ at $(0,0,0)$, and the printed residual fails to
approximate the dynamic Euler boundary condition to $O(\beta^3)$ whenever $A G \neq 0$. -/
theorem r8c3_eta_yyt_sign_counterexample {α β γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    {A G : ℝ} (hA : A ≠ 0) (hG : G ≠ 0) (D : ℝ) :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ y t ↦ y ^ 2 * t
    let η : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsSmooth3 f ∧ IsSmooth3 η ∧ IsSmooth2 h ∧
      case2Boussinesq2ExactRes α β γ f η 0 0 0 ≠ case2Boussinesq2PaperRes α β γ f η 0 0 0 ∧
      ¬ (fun b ↦ scaledDynamicRes (A * b) b (G * b) 0
          (potentialTrunc 6 b (G * b) f (case2BottomF b G D f h)) η 0 0 0 -
        case2Boussinesq2PaperRes (A * b) b (G * b) f η 0 0 0)
        =O[𝓝[>] (0 : ℝ)] (fun b ↦ b ^ 3) := by
  dsimp only
  set f : ℝ → ℝ → ℝ → ℝ := fun _ y t ↦ y ^ 2 * t
  set η : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
  set h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hf : IsSmooth3 f := (isSmooth3_coordY.pow 2).mul isSmooth3_coordT
  have hη : IsSmooth3 η := IsSmooth3.const 1
  have hh : IsSmooth2 h := IsSmooth2.const 0
  have hpt : partialY (fun _ _ t : ℝ ↦ t) = fun _ _ _ ↦ 0 := partialY_lift1DSurface (fun _ t ↦ t)
  have hfy : partialY f = fun _ y t ↦ 2 * y * t := by
    ext x y t; rw [partialY_mul_apply (isSmooth3_coordY.pow 2) isSmooth3_coordT,
      partialY_coordY_pow, hpt]; norm_num
  have hfyy : deriv3 0 2 0 f = fun _ _ t ↦ 2 * t := by
    rw [deriv3_zero_two_zero, hfy]; ext x y t
    rw [partialY_mul_apply (isSmooth3_coordY.const_mul 2) isSmooth3_coordT,
      partialY_const_mul_apply, partialY_coordY, hpt]; ring
  have hfyyt : deriv3 0 2 1 f = fun _ _ _ ↦ 2 := by
    rw [← partialT_deriv3 hf 0 2 0, hfyy, partialT_const_mul, partialT_coordT]; ext; norm_num
  have hdiff : ∀ a b g, case2Boussinesq2ExactRes a b g f η 0 0 0 -
      case2Boussinesq2PaperRes a b g f η 0 0 0 = -4 * a * g := fun a b g ↦ by
    rw [case2Boussinesq2ExactRes_sub_paper, hfyyt, hfyy, hfy]; dsimp only [η]; ring
  refine ⟨hf, hη, hh, fun heq ↦ ?_, ?_⟩
  · have hpos : 0 < α * γ := by positivity
    linarith [hdiff α β γ]
  · have hc : -4 * A * G ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hA) hG
    refine not_isBigO_pow_nhdsGT_of_eq_add_bigO (c := -4 * A * G) (m := 2) hc (by omega) ?_
    refine (scaledDynamicRes_zeroST_case2_isBigO hf η hh A G D 0 0 0).congr'
      (Filter.Eventually.of_forall fun b ↦ ?_) EventuallyEq.rfl
    dsimp only; linarith [hdiff (A * b) b (G * b)]

/-! ### Reduction to (1+1) Dimensions -/

/-- Exact (1+1)-dimensional kinematic Boussinesq residual reduced from `case2Boussinesq1ExactRes`
at $\gamma = 0$ with $w = f_x$, carrying $+\frac{1}{120}\beta^2 w_{5x}$. -/
noncomputable def case2Boussinesq1D1ExactRes
    (α β δ : ℝ) (w u : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  partial2Y u x t + partial2X w x t + α * partial2X (fun x' t' ↦ u x' t' * w x' t') x t -
    (1 / 6) * β * deriv2 3 0 w x t -
    (1 / 2) * α * β * partial2X (fun x' t' ↦ u x' t' * deriv2 2 0 w x' t') x t +
    (1 / 120) * β ^ 2 * deriv2 5 0 w x t - δ * partial2X (fun x' t' ↦ h₁ x' * w x' t') x t

theorem case2Boussinesq1D1ExactRes_def (α β δ : ℝ) (w u : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) :
    case2Boussinesq1D1ExactRes α β δ w u h₁ = fun x t ↦ partial2Y u x t + partial2X w x t +
      α * partial2X (fun x' t' ↦ u x' t' * w x' t') x t - (1 / 6) * β * deriv2 3 0 w x t -
      (1 / 2) * α * β * partial2X (fun x' t' ↦ u x' t' * deriv2 2 0 w x' t') x t +
      (1 / 120) * β ^ 2 * deriv2 5 0 w x t -
      δ * partial2X (fun x' t' ↦ h₁ x' * w x' t') x t := rfl

@[simp, grind =] theorem case2Boussinesq1D1ExactRes_apply
    (α β δ : ℝ) (w u : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) :
    case2Boussinesq1D1ExactRes α β δ w u h₁ x t = partial2Y u x t + partial2X w x t +
      α * partial2X (fun x' t' ↦ u x' t' * w x' t') x t - (1 / 6) * β * deriv2 3 0 w x t -
      (1 / 2) * α * β * partial2X (fun x' t' ↦ u x' t' * deriv2 2 0 w x' t') x t +
      (1 / 120) * β ^ 2 * deriv2 5 0 w x t -
      δ * partial2X (fun x' t' ↦ h₁ x' * w x' t') x t := rfl

/-- Smoothness closure of `case2Boussinesq1D1ExactRes`. -/
theorem IsSmooth2.case2Boussinesq1D1ExactRes {w u : ℝ → ℝ → ℝ} (hw : IsSmooth2 w)
    (hu : IsSmooth2 u) {h₁ : ℝ → ℝ} (hh₁ : IsSmooth1 h₁) (α β δ : ℝ) :
    IsSmooth2 (case2Boussinesq1D1ExactRes α β δ w u h₁) := by
  rw [case2Boussinesq1D1ExactRes_def]
  exact (((((hu.partial2Y.add hw.partial2X).add ((hu.mul hw).partial2X.const_mul α)).sub
    ((hw.deriv2 3 0).const_mul ((1 / 6) * β))).sub
    ((hu.mul (hw.deriv2 2 0)).partial2X.const_mul ((1 / 2) * α * β))).add
    ((hw.deriv2 5 0).const_mul ((1 / 120) * β ^ 2))).sub
    ((hh₁.lift1DBathymetry.mul hw).partial2X.const_mul δ)

/-- Verbatim printed (1+1)-dimensional kinematic Boussinesq residual (with
$-\frac{1}{120}\beta^2 w_{5x}$). -/
noncomputable def case2Boussinesq1D1PaperRes
    (α β δ : ℝ) (w u : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  partial2Y u x t + partial2X w x t + α * partial2X (fun x' t' ↦ u x' t' * w x' t') x t -
    (1 / 6) * β * deriv2 3 0 w x t -
    (1 / 2) * α * β * partial2X (fun x' t' ↦ u x' t' * deriv2 2 0 w x' t') x t -
    (1 / 120) * β ^ 2 * deriv2 5 0 w x t - δ * partial2X (fun x' t' ↦ h₁ x' * w x' t') x t

theorem case2Boussinesq1D1PaperRes_def (α β δ : ℝ) (w u : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) :
    case2Boussinesq1D1PaperRes α β δ w u h₁ = fun x t ↦ partial2Y u x t + partial2X w x t +
      α * partial2X (fun x' t' ↦ u x' t' * w x' t') x t - (1 / 6) * β * deriv2 3 0 w x t -
      (1 / 2) * α * β * partial2X (fun x' t' ↦ u x' t' * deriv2 2 0 w x' t') x t -
      (1 / 120) * β ^ 2 * deriv2 5 0 w x t -
      δ * partial2X (fun x' t' ↦ h₁ x' * w x' t') x t := rfl

@[simp, grind =] theorem case2Boussinesq1D1PaperRes_apply
    (α β δ : ℝ) (w u : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) :
    case2Boussinesq1D1PaperRes α β δ w u h₁ x t = partial2Y u x t + partial2X w x t +
      α * partial2X (fun x' t' ↦ u x' t' * w x' t') x t - (1 / 6) * β * deriv2 3 0 w x t -
      (1 / 2) * α * β * partial2X (fun x' t' ↦ u x' t' * deriv2 2 0 w x' t') x t -
      (1 / 120) * β ^ 2 * deriv2 5 0 w x t -
      δ * partial2X (fun x' t' ↦ h₁ x' * w x' t') x t := rfl

/-- Smoothness closure of `case2Boussinesq1D1PaperRes`. -/
theorem IsSmooth2.case2Boussinesq1D1PaperRes {w u : ℝ → ℝ → ℝ} (hw : IsSmooth2 w)
    (hu : IsSmooth2 u) {h₁ : ℝ → ℝ} (hh₁ : IsSmooth1 h₁) (α β δ : ℝ) :
    IsSmooth2 (case2Boussinesq1D1PaperRes α β δ w u h₁) := by
  rw [case2Boussinesq1D1PaperRes_def]
  exact (((((hu.partial2Y.add hw.partial2X).add ((hu.mul hw).partial2X.const_mul α)).sub
    ((hw.deriv2 3 0).const_mul ((1 / 6) * β))).sub
    ((hu.mul (hw.deriv2 2 0)).partial2X.const_mul ((1 / 2) * α * β))).sub
    ((hw.deriv2 5 0).const_mul ((1 / 120) * β ^ 2))).sub
    ((hh₁.lift1DBathymetry.mul hw).partial2X.const_mul δ)

/-- Exact (1+1)-dimensional reduction of `case2Boussinesq1ExactRes` at $\gamma = 0$ to
`case2Boussinesq1D1ExactRes` with $w = f_x$. -/
theorem case2Boussinesq1ExactRes_lift1D
    (α β δ : ℝ) (f₁ u : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x y t : ℝ) :
    case2Boussinesq1ExactRes α β 0 δ (lift1DSurface f₁) (lift1DSurface u)
        (lift1DBathymetry h₁) x y t =
      case2Boussinesq1D1ExactRes α β δ (partial2X f₁) u h₁ x t := by
  have hp1 : (fun x' y' t' ↦ lift1DSurface u x' y' t' * partialX (lift1DSurface f₁) x' y' t') =
      lift1DSurface (fun x' t' ↦ u x' t' * partial2X f₁ x' t') := rfl
  have hp2 :
      (fun x' y' t' ↦ lift1DSurface u x' y' t' * deriv3 3 0 0 (lift1DSurface f₁) x' y' t') =
      lift1DSurface (fun x' t' ↦ u x' t' * deriv2 2 0 (partial2X f₁) x' t') := by
    ext; simp only [deriv3_lift1DSurface, lift1DSurface_apply, deriv2_succ_zero_eq_partial2X 2 f₁]
  have hp3 : (fun x' y' t' ↦ lift1DBathymetry h₁ x' y' * partialX (lift1DSurface f₁) x' y' t') =
      lift1DSurface (fun x' t' ↦ h₁ x' * partial2X f₁ x' t') := rfl
  rw [case2Boussinesq1ExactRes_apply, case2Boussinesq1D1ExactRes_apply, hp1, hp2, hp3]
  simp only [partialT_lift1DSurface, partialX_lift1DSurface, deriv3_lift1DSurface,
    lift1DSurface_apply, zero_div, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0),
    add_zero, sub_zero, deriv2_succ_zero_eq_partial2X 1 f₁, deriv2_succ_zero_eq_partial2X 3 f₁,
    deriv2_succ_zero_eq_partial2X 5 f₁, deriv2_def, Function.iterate_zero_apply,
    Function.iterate_one]

/-- Exact (1+1)-dimensional reduction of the printed `case2Boussinesq1PaperRes` at $\gamma = 0$ to
the printed `case2Boussinesq1D1PaperRes` with $w = f_x$. -/
theorem case2Boussinesq1PaperRes_lift1D
    (α β δ : ℝ) (f₁ u : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x y t : ℝ) :
    case2Boussinesq1PaperRes α β 0 δ (lift1DSurface f₁) (lift1DSurface u)
        (lift1DBathymetry h₁) x y t =
      case2Boussinesq1D1PaperRes α β δ (partial2X f₁) u h₁ x t := by
  have hsub := case2Boussinesq1ExactRes_sub_paper α β 0 δ
    (lift1DSurface f₁) (lift1DSurface u) (lift1DBathymetry h₁) x y t
  rw [case2Boussinesq1ExactRes_lift1D] at hsub
  simp only [deriv3_lift1DSurface, lift1DSurface_apply, deriv2_succ_zero_eq_partial2X 5 f₁,
    zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, zero_mul, add_zero] at hsub
  rw [case2Boussinesq1D1ExactRes_apply] at hsub
  rw [case2Boussinesq1D1PaperRes_apply]; linarith

/-- Flat-bottom specialization ($\delta = 0$) of `case2Boussinesq1D1ExactRes`. -/
theorem case2Boussinesq1D1ExactRes_flat_bottom
    (α β : ℝ) (w u : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) :
    case2Boussinesq1D1ExactRes α β 0 w u h₁ x t =
      partial2Y u x t + partial2X w x t + α * partial2X (fun x' t' ↦ u x' t' * w x' t') x t -
        (1 / 6) * β * deriv2 3 0 w x t -
        (1 / 2) * α * β * partial2X (fun x' t' ↦ u x' t' * deriv2 2 0 w x' t') x t +
        (1 / 120) * β ^ 2 * deriv2 5 0 w x t := by
  rw [case2Boussinesq1D1ExactRes_apply]; ring

/-- Smooth counterexample separating `case2Boussinesq1D1ExactRes` and `case2Boussinesq1D1PaperRes`
on $w(x, t) = x^5$, $u = 0$, $h_1 = 0$ at $(0, 0)$. -/
theorem r7c3_1d_misprint_counterexample (α : ℝ) {β : ℝ} (hβ : 0 < β) (δ : ℝ) :
    let w : ℝ → ℝ → ℝ := fun x _ ↦ x ^ 5
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let h₁ : ℝ → ℝ := fun _ ↦ 0
    IsSmooth2 w ∧ IsSmooth2 u ∧ IsSmooth1 h₁ ∧
      case2Boussinesq1D1ExactRes α β δ w u h₁ 0 0 ≠
        case2Boussinesq1D1PaperRes α β δ w u h₁ 0 0 := by
  dsimp only
  set w : ℝ → ℝ → ℝ := fun x _ ↦ x ^ 5
  set u : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  set h₁ : ℝ → ℝ := fun _ ↦ 0
  refine ⟨isSmooth2_fst.pow 5, IsSmooth2.const 0, IsSmooth1.const 0, fun heq ↦ ?_⟩
  have hsub : case2Boussinesq1D1ExactRes α β δ w u h₁ 0 0 -
      case2Boussinesq1D1PaperRes α β δ w u h₁ 0 0 = 2 * β ^ 2 := by
    rw [case2Boussinesq1D1ExactRes_apply, case2Boussinesq1D1PaperRes_apply, deriv2_fst_pow_self 5]
    norm_num [Nat.factorial]; ring
  have hpos : 0 < 2 * β ^ 2 := by positivity
  linarith

/-- Exact (1+1)-dimensional dynamic Boussinesq residual obtained by differentiating
`case2Boussinesq2ExactRes` at $\gamma = 0$ with respect to $x$ and setting $w = f_x$, carrying
$+\alpha\beta[\frac{1}{2}(w_x w_{2x} - w w_{3x}) - (u w_{xt})_x]$. -/
noncomputable def case2Boussinesq1D2ExactRes (α β : ℝ) (w u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partial2X u x t + partial2Y w x t + α * w x t * partial2X w x t -
    (1 / 2) * β * deriv2 2 1 w x t +
    α * β * ((1 / 2) * (partial2X w x t * deriv2 2 0 w x t - w x t * deriv2 3 0 w x t) -
      partial2X (fun x' t' ↦ u x' t' * deriv2 1 1 w x' t') x t) +
    (1 / 24) * β ^ 2 * deriv2 4 1 w x t

theorem case2Boussinesq1D2ExactRes_def (α β : ℝ) (w u : ℝ → ℝ → ℝ) :
    case2Boussinesq1D2ExactRes α β w u = fun x t ↦ partial2X u x t + partial2Y w x t +
      α * w x t * partial2X w x t - (1 / 2) * β * deriv2 2 1 w x t + α * β * ((1 / 2) *
        (partial2X w x t * deriv2 2 0 w x t - w x t * deriv2 3 0 w x t) - partial2X (fun x' t' ↦
          u x' t' * deriv2 1 1 w x' t') x t) + (1 / 24) * β ^ 2 * deriv2 4 1 w x t := rfl

@[simp, grind =] theorem case2Boussinesq1D2ExactRes_apply
    (α β : ℝ) (w u : ℝ → ℝ → ℝ) (x t : ℝ) :
    case2Boussinesq1D2ExactRes α β w u x t = partial2X u x t + partial2Y w x t +
      α * w x t * partial2X w x t - (1 / 2) * β * deriv2 2 1 w x t + α * β * ((1 / 2) *
        (partial2X w x t * deriv2 2 0 w x t - w x t * deriv2 3 0 w x t) - partial2X (fun x' t' ↦
          u x' t' * deriv2 1 1 w x' t') x t) + (1 / 24) * β ^ 2 * deriv2 4 1 w x t := rfl

/-- Smoothness closure of `case2Boussinesq1D2ExactRes`. -/
theorem IsSmooth2.case2Boussinesq1D2ExactRes
    {w u : ℝ → ℝ → ℝ} (hw : IsSmooth2 w) (hu : IsSmooth2 u) (α β : ℝ) :
    IsSmooth2 (case2Boussinesq1D2ExactRes α β w u) := by
  rw [case2Boussinesq1D2ExactRes_def]
  exact (((((hu.partial2X.add hw.partial2Y).add ((hw.const_mul α).mul hw.partial2X)).sub
    ((hw.deriv2 2 1).const_mul ((1 / 2) * β))).add
    ((((hw.partial2X.mul (hw.deriv2 2 0)).sub (hw.mul (hw.deriv2 3 0))).const_mul (1 / 2) |>.sub
      ((hu.mul (hw.deriv2 1 1)).partial2X)).const_mul (α * β))).add
    ((hw.deriv2 4 1).const_mul ((1 / 24) * β ^ 2)))

/-- Verbatim printed (1+1)-dimensional dynamic Boussinesq residual (with $-\alpha\beta[\cdots]$
instead of $+\alpha\beta[\cdots]$). -/
noncomputable def case2Boussinesq1D2PaperRes (α β : ℝ) (w u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partial2X u x t + partial2Y w x t + α * w x t * partial2X w x t -
    (1 / 2) * β * deriv2 2 1 w x t -
    α * β * ((1 / 2) * (partial2X w x t * deriv2 2 0 w x t - w x t * deriv2 3 0 w x t) -
      partial2X (fun x' t' ↦ u x' t' * deriv2 1 1 w x' t') x t) +
    (1 / 24) * β ^ 2 * deriv2 4 1 w x t

theorem case2Boussinesq1D2PaperRes_def (α β : ℝ) (w u : ℝ → ℝ → ℝ) :
    case2Boussinesq1D2PaperRes α β w u = fun x t ↦ partial2X u x t + partial2Y w x t +
      α * w x t * partial2X w x t - (1 / 2) * β * deriv2 2 1 w x t - α * β * ((1 / 2) *
        (partial2X w x t * deriv2 2 0 w x t - w x t * deriv2 3 0 w x t) - partial2X (fun x' t' ↦
          u x' t' * deriv2 1 1 w x' t') x t) + (1 / 24) * β ^ 2 * deriv2 4 1 w x t := rfl

@[simp, grind =] theorem case2Boussinesq1D2PaperRes_apply
    (α β : ℝ) (w u : ℝ → ℝ → ℝ) (x t : ℝ) :
    case2Boussinesq1D2PaperRes α β w u x t = partial2X u x t + partial2Y w x t +
      α * w x t * partial2X w x t - (1 / 2) * β * deriv2 2 1 w x t - α * β * ((1 / 2) *
        (partial2X w x t * deriv2 2 0 w x t - w x t * deriv2 3 0 w x t) - partial2X (fun x' t' ↦
          u x' t' * deriv2 1 1 w x' t') x t) + (1 / 24) * β ^ 2 * deriv2 4 1 w x t := rfl

/-- Smoothness closure of `case2Boussinesq1D2PaperRes`. -/
theorem IsSmooth2.case2Boussinesq1D2PaperRes
    {w u : ℝ → ℝ → ℝ} (hw : IsSmooth2 w) (hu : IsSmooth2 u) (α β : ℝ) :
    IsSmooth2 (case2Boussinesq1D2PaperRes α β w u) := by
  rw [case2Boussinesq1D2PaperRes_def]
  exact (((((hu.partial2X.add hw.partial2Y).add ((hw.const_mul α).mul hw.partial2X)).sub
    ((hw.deriv2 2 1).const_mul ((1 / 2) * β))).sub
    ((((hw.partial2X.mul (hw.deriv2 2 0)).sub (hw.mul (hw.deriv2 3 0))).const_mul (1 / 2) |>.sub
      ((hu.mul (hw.deriv2 1 1)).partial2X)).const_mul (α * β))).add
    ((hw.deriv2 4 1).const_mul ((1 / 24) * β ^ 2)))

/-- Pointwise evaluation of `case2Boussinesq2ExactRes` at $\gamma = 0$ on lifted (1+1)D fields. -/
theorem case2Boussinesq2ExactRes_lift1D (α β : ℝ) (f₁ u : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2Boussinesq2ExactRes α β 0 (lift1DSurface f₁) (lift1DSurface u) x y t =
      u x t + partial2Y f₁ x t + (1 / 2) * α * partial2X f₁ x t ^ 2 -
        (1 / 2) * β * deriv2 2 1 f₁ x t +
        α * β * ((1 / 2) * (deriv2 2 0 f₁ x t ^ 2 - partial2X f₁ x t * deriv2 3 0 f₁ x t) -
          u x t * deriv2 2 1 f₁ x t) + (1 / 24) * β ^ 2 * deriv2 4 1 f₁ x t := by
  rw [case2Boussinesq2ExactRes_apply]
  simp only [lift1DSurface_apply, partialT_lift1DSurface, partialX_lift1DSurface,
    partialY_lift1DSurface, deriv3_lift1DSurface, zero_div, mul_zero, zero_mul,
    zero_pow (by norm_num : 2 ≠ 0), add_zero, sub_zero]

/-- At $\gamma = 0$, the printed `case2Boussinesq2PaperRes` agrees identically with
`case2Boussinesq2ExactRes`. -/
theorem case2Boussinesq2PaperRes_zero_gamma (α β : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case2Boussinesq2PaperRes α β 0 f η x y t = case2Boussinesq2ExactRes α β 0 f η x y t := by
  rw [case2Boussinesq2PaperRes_apply, case2Boussinesq2ExactRes_apply]; ring

/-- Differentiating `case2Boussinesq2ExactRes` at $\gamma = 0$ with respect to $x$ yields
`case2Boussinesq1D2ExactRes` (with $+\alpha\beta[\cdots]$) for $w = f_x$. -/
theorem partialX_case2Boussinesq2ExactRes_lift1D
    (α β : ℝ) {f₁ u : ℝ → ℝ → ℝ} (hf₁ : IsSmooth2 f₁) (hu : IsSmooth2 u) (x y t : ℝ) :
    partialX (case2Boussinesq2ExactRes α β 0 (lift1DSurface f₁) (lift1DSurface u)) x y t =
      case2Boussinesq1D2ExactRes α β (partial2X f₁) u x t := by
  have hlift : case2Boussinesq2ExactRes α β 0 (lift1DSurface f₁) (lift1DSurface u) =
      lift1DSurface (fun x' t' ↦ u x' t' + partial2Y f₁ x' t' +
        (1 / 2) * α * partial2X f₁ x' t' ^ 2 - (1 / 2) * β * deriv2 2 1 f₁ x' t' +
        α * β * ((1 / 2) * (deriv2 2 0 f₁ x' t' ^ 2 - partial2X f₁ x' t' * deriv2 3 0 f₁ x' t') -
          u x' t' * deriv2 2 1 f₁ x' t') + (1 / 24) * β ^ 2 * deriv2 4 1 f₁ x' t') := by
    ext x' y' t'; exact case2Boussinesq2ExactRes_lift1D α β f₁ u x' y' t'
  have h10 : deriv2 1 0 f₁ = partial2X f₁ := by rw [deriv2_def]; rfl
  have h20 : deriv2 2 0 f₁ = partial2X (partial2X f₁) := by rw [deriv2_def]; rfl
  have h30 : deriv2 3 0 f₁ = deriv2 2 0 (partial2X f₁) := deriv2_succ_zero_eq_partial2X 2 f₁
  have h40 : deriv2 4 0 f₁ = deriv2 3 0 (partial2X f₁) := deriv2_succ_zero_eq_partial2X 3 f₁
  have h21 : deriv2 2 1 f₁ = deriv2 1 1 (partial2X f₁) := by
    simpa only [Nat.add_zero, h10] using (deriv2_comm_deriv2 hf₁ 1 1 1 0).symm
  have h31 : deriv2 3 1 f₁ = deriv2 2 1 (partial2X f₁) := by
    simpa only [Nat.add_zero, h10] using (deriv2_comm_deriv2 hf₁ 2 1 1 0).symm
  have h51 : deriv2 5 1 f₁ = deriv2 4 1 (partial2X f₁) := by
    simpa only [Nat.add_zero, h10] using (deriv2_comm_deriv2 hf₁ 4 1 1 0).symm
  have s3 := (hf₁.partial2X.pow 2).const_mul ((1 / 2) * α)
  have s4 := (hf₁.deriv2 2 1).const_mul ((1 / 2) * β)
  have s5a :=
    (((hf₁.deriv2 2 0).pow 2).sub (hf₁.partial2X.mul (hf₁.deriv2 3 0))).const_mul (1 / 2)
  have s5b := hu.mul (hf₁.deriv2 2 1)
  have s5 := (s5a.sub s5b).const_mul (α * β)
  have s6 := (hf₁.deriv2 4 1).const_mul ((1 / 24) * β ^ 2)
  rw [hlift, partialX_lift1DSurface, lift1DSurface_apply,
    partial2X_add_apply ((((hu.add hf₁.partial2Y).add s3).sub s4).add s5) s6,
    partial2X_add_apply (((hu.add hf₁.partial2Y).add s3).sub s4) s5,
    partial2X_sub_apply ((hu.add hf₁.partial2Y).add s3) s4,
    partial2X_add_apply (hu.add hf₁.partial2Y) s3, partial2X_add_apply hu hf₁.partial2Y,
    partial2X_const_mul_apply, partial2X_const_mul_apply, partial2X_const_mul_apply,
    partial2X_const_mul_apply, partial2X_sub_apply s5a s5b, partial2X_const_mul_apply,
    partial2X_sub_apply ((hf₁.deriv2 2 0).pow 2) (hf₁.partial2X.mul (hf₁.deriv2 3 0)),
    partial2X_sq_apply hf₁.partial2X, partial2X_sq_apply (hf₁.deriv2 2 0),
    partial2X_mul_apply hf₁.partial2X (hf₁.deriv2 3 0), partial2X_partial2Y_comm hf₁,
    partial2X_deriv2 2 1 f₁, partial2X_deriv2 2 0 f₁, partial2X_deriv2 3 0 f₁,
    partial2X_deriv2 4 1 f₁, h21, h31, h51, h40, h30, h20, case2Boussinesq1D2ExactRes_apply]
  ring

/-- Since `case2Boussinesq2PaperRes` agrees with `case2Boussinesq2ExactRes` at $\gamma = 0$,
differentiating `case2Boussinesq2PaperRes` at $\gamma = 0$ with respect to $x$ also produces
`case2Boussinesq1D2ExactRes` (with $+\alpha\beta[\cdots]$), not `case2Boussinesq1D2PaperRes`. -/
theorem partialX_case2Boussinesq2PaperRes_lift1D
    (α β : ℝ) {f₁ u : ℝ → ℝ → ℝ} (hf₁ : IsSmooth2 f₁) (hu : IsSmooth2 u) (x y t : ℝ) :
    partialX (case2Boussinesq2PaperRes α β 0 (lift1DSurface f₁) (lift1DSurface u)) x y t =
      case2Boussinesq1D2ExactRes α β (partial2X f₁) u x t := by
  have heq : case2Boussinesq2PaperRes α β 0 (lift1DSurface f₁) (lift1DSurface u) =
      case2Boussinesq2ExactRes α β 0 (lift1DSurface f₁) (lift1DSurface u) := by
    ext x' y' t'; exact case2Boussinesq2PaperRes_zero_gamma α β _ _ x' y' t'
  rw [heq]; exact partialX_case2Boussinesq2ExactRes_lift1D α β hf₁ hu x y t

/-- Smooth counterexample separating `case2Boussinesq1D2ExactRes` and `case2Boussinesq1D2PaperRes`
on $f_1(x, t) = \frac{1}{3}x^3$ ($w = f_{1,x} = x^2$), $u = 0$ at $(1, 0)$ whenever
$\alpha > 0, \beta > 0$: the two residuals differ by $4\alpha\beta \neq 0$, and differentiating
`case2Boussinesq2PaperRes` at $\gamma = 0$ with respect to $x$ disagrees with
`case2Boussinesq1D2PaperRes`. -/
theorem r8c3_1d_misprint_counterexample {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let f₁ : ℝ → ℝ → ℝ := fun x _ ↦ (1 / 3) * x ^ 3
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsSmooth2 f₁ ∧ IsSmooth2 u ∧
      case2Boussinesq1D2ExactRes α β (partial2X f₁) u 1 0 ≠
        case2Boussinesq1D2PaperRes α β (partial2X f₁) u 1 0 ∧
      partialX (case2Boussinesq2PaperRes α β 0 (lift1DSurface f₁) (lift1DSurface u)) 1 0 0 ≠
        case2Boussinesq1D2PaperRes α β (partial2X f₁) u 1 0 := by
  dsimp only
  set f₁ : ℝ → ℝ → ℝ := fun x _ ↦ (1 / 3) * x ^ 3
  set u : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hf₁ : IsSmooth2 f₁ := (isSmooth2_fst.pow 3).const_mul (1 / 3)
  have hu : IsSmooth2 u := IsSmooth2.const 0
  have hw : partial2X f₁ = fun x _ ↦ x ^ 2 := by
    ext x t; rw [partial2X_const_mul_apply, partial2X_fst_pow]; norm_num; ring
  have h1 : partial2X (partial2X f₁) = fun x _ ↦ 2 * x := by
    rw [hw, partial2X_fst_pow]; ext x t; norm_num
  have h2 : deriv2 2 0 (partial2X f₁) = fun _ _ ↦ 2 := by
    rw [hw, deriv2_fst_pow_self 2]; ext; norm_num [Nat.factorial]
  have h3 : deriv2 3 0 (partial2X f₁) = fun _ _ ↦ 0 := by
    rw [← partial2X_deriv2, h2, partial2X_const]
  have hu0 : (fun x' t' ↦ u x' t' * deriv2 1 1 (partial2X f₁) x' t') = fun _ _ ↦ 0 := by
    ext x' t'; simp [u]
  have hne : case2Boussinesq1D2ExactRes α β (partial2X f₁) u 1 0 ≠
      case2Boussinesq1D2PaperRes α β (partial2X f₁) u 1 0 := fun heq ↦ by
    have hsub : case2Boussinesq1D2ExactRes α β (partial2X f₁) u 1 0 -
        case2Boussinesq1D2PaperRes α β (partial2X f₁) u 1 0 = 4 * α * β := by
      rw [case2Boussinesq1D2ExactRes_apply, case2Boussinesq1D2PaperRes_apply,
        h1, h2, h3, hu0, partial2X_const_apply, hw]; ring
    have hpos : 0 < 4 * α * β := by positivity
    linarith
  refine ⟨hf₁, hu, hne, ?_⟩
  rw [partialX_case2Boussinesq2PaperRes_lift1D α β hf₁ hu]; exact hne

end Papers.arxiv_2108_11150
