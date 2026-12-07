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
# Section 6: Case 4 ($\beta = B\alpha^2, \gamma = G\alpha^2, \delta = D\alpha^2$) and Gardner System

This module formalizes Section 6 (``, lines 445–492) of `arXiv:2108.11150v3`
(Anna Karczewska and Piotr Rozmej, *Boussinesq's equations for (2+1)-dimensional surface gravity
waves in an ideal fluid model*).

## Main declarations

- `case4BottomF`, `case4BottomFLine453Paper`, `case4BottomFNext`, `case4BottomFNextPaper`,
  `scaledBottomRes_potentialTrunc_seven_isBigO_case4`, `scaledBottomRes_case4BottomF_isBigO`,
  `r9c6_misprint_counterexample`: bottom boundary expansion `` up to $O(\alpha^8)$,
  leading-order relation $F = \alpha^4 (B D (h f_x)_x + D G (h f_y)_y)$ up to $O(\alpha^6)$ on
  `𝓝[>] (0 : ℝ)`, and smooth counterexample separating the exact formulas from the printed
  misprints in `` (line 451) and line 453.
- `case4Boussinesq1Res`, `case4Boussinesq2Res`, `scaledKinematicRes_case4_isBigO`,
  `scaledDynamicApproxSTRes_case4_isBigO`, `scaledDynamicRes_case4_isBigO`: second-order
  (2+1)-dimensional Boussinesq residuals `` and `` with surface tension
  $\tau$, derived from ``, ``, and `` up to $O(\alpha^3)$ on
  `𝓝[>] (0 : ℝ)`.
- `case4Boussinesq1D1Res`, `case4Boussinesq1D2Res`, `case4Boussinesq1Res_lift1D`,
  `partialX_case4Boussinesq2Res_lift1D`, `case4Boussinesq1D1Res_flat_bottom`: exact reduction to
  the (1+1)-dimensional Gardner Boussinesq system ``–`` for $\gamma = 0$
  and $w = f_x$, plus the flat-bottom specialization ($\delta = 0$).
- `case4SurfaceFromF`, `case4WaveEqExactRes`, `case4WaveEqPaperRes`,
  `case4Boussinesq2Res_zeroST_case4SurfaceFromF`, `case4Boussinesq1Res_case4SurfaceFromF_isBigO`,
  `b12c6_misprint_counterexample`: elimination of $\eta$ when $\tau = 0$ to obtain the single
  second-order nonlinear wave equation `` for $f$ up to $O(\alpha^3)$ on
  `𝓝[>] (0 : ℝ)`, plus a smooth counterexample separating the exact derived coefficients from
  the printed misprints in ``.

## Source correspondence

- `main.tex`:
  - Section 6 (``, ``): `case4BottomF`, `case4BottomFLine453Paper`,
    `case4BottomFNext`, `case4BottomFNextPaper`,
    `scaledBottomRes_potentialTrunc_seven_isBigO_case4`, `scaledBottomRes_case4BottomF_isBigO`,
    `r9c6_misprint_counterexample`.
  - Section 6 (``, ``): `case4Boussinesq1Res`, `case4Boussinesq2Res`,
    `scaledKinematicRes_case4_isBigO`, `scaledDynamicApproxSTRes_case4_isBigO`,
    `scaledDynamicRes_case4_isBigO`.
  - Section 6 (``, ``): `case4Boussinesq1D1Res`, `case4Boussinesq1D2Res`,
    `case4Boussinesq1Res_lift1D`, `partialX_case4Boussinesq2Res_lift1D`,
    `case4Boussinesq1D1Res_flat_bottom`.
  - Section 6 (``): `case4SurfaceFromF`, `case4WaveEqExactRes`,
    `case4WaveEqPaperRes`, `case4Boussinesq1Res_case4SurfaceFromF_isBigO`,
    `b12c6_misprint_counterexample`.

## Formalization Notes

- In `` (Section 6, line 451), the second $O(\alpha^6)$ bottom-boundary term is
  printed as $G D^2 (h f_y)_y$ instead of $G D^2 (h^2 F_y)_y$, and line 453 misprints the
  leading-order relation as $F = \alpha^4 (B D (h f_y)_y + D G (h f_y)_y)$ with $(h f_y)_y$ in
  both terms instead of $B D (h f_x)_x + D G (h f_y)_y$; formalized and separated on smooth data by
  `case4BottomFLine453Paper`, `case4BottomFNextPaper`, and `r9c6_misprint_counterexample`.
- In the inline substitution formula on line 484, the nonlinear amplitude factor $\alpha$ is
  omitted in $\frac{1}{2}(f_x^2 + \frac{\gamma}{\beta} f_y^2)$ (cf. `` on line 462).
- In `` (lines 487–488), the bottom-topography term drops $\frac{\gamma}{\beta}$ on
  $(h f_y)_y$, printing $-\delta[(h f_x)_x + (h f_y)_y]$ instead of
  $-\delta[(h f_x)_x + \frac{\gamma}{\beta}(h f_y)_y]$, and the final cubic cross-term inside
  $-\alpha^2[\cdots]$ is printed as $+4 f_x f_y f_{xt}$ instead of
  $+2 \frac{\gamma}{\beta} f_x f_y f_{xy}$. Both equations are formalized as `case4WaveEqExactRes`
  and `case4WaveEqPaperRes`, separated by `b12c6_misprint_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2108_11150

open Asymptotics Filter Topology

/-! ### Asymptotic Polynomial Helpers on `𝓝[>] (0 : ℝ)` -/

private lemma ext3 {a b : ℝ → ℝ → ℝ → ℝ} (h : ∀ x y t, a x y t = b x y t) : a = b := by
  ext x y t; exact h x y t

private lemma isBigO_pow_mul_of_le {P : ℝ → ℝ} {k n : ℕ} (hkn : n ≤ k) (hP : ContinuousAt P 0) :
    (fun α : ℝ ↦ α ^ k * P α) =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ n) := by
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := fun α ↦ α ^ (k - n) * P α)
    (((continuous_pow (k - n)).continuousAt).mul hP) fun α _ ↦ ?_
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hkn]

private lemma isBigO_pow_of_le {k n : ℕ} (hkn : n ≤ k) :
    (fun α : ℝ ↦ α ^ k) =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ n) := by
  simpa using isBigO_pow_mul_of_le (P := fun _ ↦ 1) hkn continuousAt_const

private lemma isBigO_mul_pow_of_isBigO {f g : ℝ → ℝ} {k n : ℕ}
    (hf : f =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ k)) (hg : g =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ n)) :
    (fun α ↦ f α * g α) =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ (k + n)) := by
  simpa only [pow_add] using hf.mul hg

private lemma isBigO_const_of_continuousAt {P : ℝ → ℝ} (hP : ContinuousAt P 0) :
    P =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (hP.tendsto.isBigO_one ℝ).mono nhdsWithin_le_nhds

private lemma isBigO_sq_sub_sq_of_sub {g : ℝ → ℝ} {c : ℝ} {n : ℕ}
    (hg : (fun α ↦ g α - c) =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ n)) :
    (fun α ↦ g α ^ 2 - c ^ 2) =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ n) := by
  set d : ℝ → ℝ := fun α ↦ g α - c
  have hc : (fun _ : ℝ ↦ 2 * c) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_const_of_continuousAt continuousAt_const
  have hd1 : d =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (hg.trans (isBigO_pow_of_le (Nat.zero_le n))).congr'
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ pow_zero _)
  exact (hg.mul (hc.add hd1)).congr'
    (Eventually.of_forall fun α ↦ by dsimp only [d]; ring)
    (Eventually.of_forall fun _ ↦ mul_one _)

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

private lemma deriv3_zero (nx ny nt : ℕ) :
    deriv3 nx ny nt (fun _ _ _ ↦ (0 : ℝ)) = fun _ _ _ ↦ 0 := by
  simpa only [zero_mul] using deriv3_const_mul 0 (fun _ _ _ ↦ 0) nx ny nt

/-! ### Bottom Boundary Relation `` -/

/-- Leading-order bottom vertical potential coefficient
$F^{(1)} = \alpha^4 (B D (h f_x)_x + D G (h f_y)_y)$ in Case 4 (``). -/
noncomputable def case4BottomF
    (α B G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  α ^ 4 * (B * D * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
    D * G * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t)

theorem case4BottomF_def (α B G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case4BottomF α B G D f h = fun x y t ↦
      α ^ 4 * (B * D * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
        D * G * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := rfl

@[simp, grind =] theorem case4BottomF_apply
    (α B G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case4BottomF α B G D f h x y t =
      α ^ 4 * (B * D * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
        D * G * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := rfl

/-- Expanded product-rule evaluation of `case4BottomF` on smooth `f` and `h`. -/
theorem case4BottomF_eq {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (α B G D x y t : ℝ) :
    case4BottomF α B G D f h x y t =
      α ^ 4 * (B * D * (partial2X h x y * partialX f x y t + h x y * deriv3 2 0 0 f x y t) +
        D * G * (partial2Y h x y * partialY f x y t + h x y * deriv3 0 2 0 f x y t)) := by
  have hfnX : (fun x' y' t' ↦ h x' y' * partialX f x' y' t') =
      fun x' y' t' ↦ liftBathymetry h x' y' t' * partialX f x' y' t' := rfl
  have hfnY : (fun x' y' t' ↦ h x' y' * partialY f x' y' t') =
      fun x' y' t' ↦ liftBathymetry h x' y' t' * partialY f x' y' t' := rfl
  rw [case4BottomF_apply, hfnX, hfnY,
    partialX_mul_apply (f := liftBathymetry h) (g := partialX f) hh.liftBathymetry hf.partialX,
    partialY_mul_apply (f := liftBathymetry h) (g := partialY f) hh.liftBathymetry hf.partialY,
    partialX_liftBathymetry, partialY_liftBathymetry]
  simp only [liftBathymetry_apply, ← deriv3_two_zero_zero, ← deriv3_zero_two_zero]

/-- Parameterized form of `case4BottomF` when `β = B α²`, `γ = G α²`, `δ = D α²`, and `B ≠ 0`. -/
theorem case4BottomF_eq_div {α β γ δ B G D : ℝ} (hα : α ≠ 0) (hB : B ≠ 0)
    (hβ : β = B * α ^ 2) (hγ : γ = G * α ^ 2) (hδ : δ = D * α ^ 2)
    (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case4BottomF α B G D f h x y t =
      β * δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
        (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := by
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  rw [case4BottomF_apply, hβ, hγ, hδ]; field_simp [hα2, hB]

private noncomputable def case4BottomFUnit
    (B G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun x y t ↦
    B * D * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
      D * G * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t

private lemma isSmooth3_case4BottomFUnit
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (B G D : ℝ) :
    IsSmooth3 (case4BottomFUnit B G D f h) :=
  (((hh.liftBathymetry.mul hf.partialX).partialX).const_mul (B * D)).add
    (((hh.liftBathymetry.mul hf.partialY).partialY).const_mul (D * G))

private lemma case4BottomF_eq_pow_mul (α B G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case4BottomF α B G D f h = fun x y t ↦ α ^ 4 * case4BottomFUnit B G D f h x y t := by
  ext x y t; simp only [case4BottomF_apply, case4BottomFUnit]

/-- Smoothness closure of `case4BottomF`. -/
theorem IsSmooth3.case4BottomF
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (α B G D : ℝ) :
    IsSmooth3 (case4BottomF α B G D f h) := by
  rw [case4BottomF_eq_pow_mul]; exact (isSmooth3_case4BottomFUnit hf hh B G D).const_mul (α ^ 4)

/-- Printed leading-order bottom formula $\alpha^4 (B D (h f_y)_y + D G (h f_y)_y)$ on line 453 of
Section 6 (printing $(h f_y)_y$ instead of $(h f_x)_x$ in the first term). -/
noncomputable def case4BottomFLine453Paper
    (α B G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  α ^ 4 * (B * D * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t +
    D * G * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t)

theorem case4BottomFLine453Paper_def (α B G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case4BottomFLine453Paper α B G D f h = fun x y t ↦
      α ^ 4 * (B * D * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t +
        D * G * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := rfl

@[simp, grind =] theorem case4BottomFLine453Paper_apply
    (α B G D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case4BottomFLine453Paper α B G D f h x y t =
      α ^ 4 * (B * D * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t +
        D * G * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := rfl

/-- Next-order bottom correction
$\alpha^6 \frac{1}{2} (B D^2 (h^2 F_x)_x + G D^2 (h^2 F_y)_y)$ in ``. -/
noncomputable def case4BottomFNext
    (α B G D : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  α ^ 6 * (1 / 2) *
    (B * D ^ 2 * partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') x y t +
      G * D ^ 2 * partialY (fun x' y' t' ↦ h x' y' ^ 2 * partialY F x' y' t') x y t)

theorem case4BottomFNext_def (α B G D : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case4BottomFNext α B G D F h = fun x y t ↦
      α ^ 6 * (1 / 2) *
        (B * D ^ 2 * partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') x y t +
          G * D ^ 2 * partialY (fun x' y' t' ↦ h x' y' ^ 2 * partialY F x' y' t') x y t) := rfl

@[simp, grind =] theorem case4BottomFNext_apply
    (α B G D : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case4BottomFNext α B G D F h x y t =
      α ^ 6 * (1 / 2) *
        (B * D ^ 2 * partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') x y t +
          G * D ^ 2 * partialY (fun x' y' t' ↦ h x' y' ^ 2 * partialY F x' y' t') x y t) := rfl

/-- Expanded product-rule evaluation of `case4BottomFNext` on smooth `F` and `h`. -/
theorem case4BottomFNext_eq
    {F : ℝ → ℝ → ℝ → ℝ} (hF : IsSmooth3 F) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (α B G D x y t : ℝ) :
    case4BottomFNext α B G D F h x y t =
      α ^ 6 * (1 / 2) *
        (B * D ^ 2 * (2 * h x y * partial2X h x y * partialX F x y t +
            h x y ^ 2 * deriv3 2 0 0 F x y t) +
          G * D ^ 2 * (2 * h x y * partial2Y h x y * partialY F x y t +
            h x y ^ 2 * deriv3 0 2 0 F x y t)) := by
  have hfnX : (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') =
      fun x' y' t' ↦ liftBathymetry h x' y' t' ^ 2 * partialX F x' y' t' := rfl
  have hfnY : (fun x' y' t' ↦ h x' y' ^ 2 * partialY F x' y' t') =
      fun x' y' t' ↦ liftBathymetry h x' y' t' ^ 2 * partialY F x' y' t' := rfl
  rw [case4BottomFNext_apply, hfnX, hfnY,
    partialX_mul_apply (f := fun x' y' t' ↦ liftBathymetry h x' y' t' ^ 2) (g := partialX F)
      (hh.liftBathymetry.pow 2) hF.partialX,
    partialY_mul_apply (f := fun x' y' t' ↦ liftBathymetry h x' y' t' ^ 2) (g := partialY F)
      (hh.liftBathymetry.pow 2) hF.partialY,
    partialX_sq_apply hh.liftBathymetry, partialY_sq_apply hh.liftBathymetry,
    partialX_liftBathymetry, partialY_liftBathymetry]
  simp only [liftBathymetry_apply, ← deriv3_two_zero_zero, ← deriv3_zero_two_zero]

/-- Printed $O(\alpha^6)$ bottom-boundary correction
$\alpha^6 \frac{1}{2} (B D^2 (h^2 F_x)_x + G D^2 (h f_y)_y)$ in `` (line 451,
printing $G D^2 (h f_y)_y$ instead of $G D^2 (h^2 F_y)_y$). -/
noncomputable def case4BottomFNextPaper
    (α B G D : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  α ^ 6 * (1 / 2) *
    (B * D ^ 2 * partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') x y t +
      G * D ^ 2 * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t)

theorem case4BottomFNextPaper_def
    (α B G D : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case4BottomFNextPaper α B G D f F h = fun x y t ↦
      α ^ 6 * (1 / 2) *
        (B * D ^ 2 * partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') x y t +
          G * D ^ 2 * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := rfl

@[simp, grind =] theorem case4BottomFNextPaper_apply
    (α B G D : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case4BottomFNextPaper α B G D f F h x y t =
      α ^ 6 * (1 / 2) *
        (B * D ^ 2 * partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') x y t +
          G * D ^ 2 * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := rfl

/-- Asymptotic expansion of the bottom boundary residual `` on `potentialTrunc 7` in
Case 4 (`β = B α²`, `γ = G α²`, `δ = D α²`) up to `O(α ^ 8)` on `𝓝[>] (0 : ℝ)`
(``). -/
theorem scaledBottomRes_potentialTrunc_seven_isBigO_case4
    {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (B G D x y t : ℝ) :
    (fun α ↦ scaledBottomRes (B * α ^ 2) (G * α ^ 2) (D * α ^ 2)
        (potentialTrunc 7 (B * α ^ 2) (G * α ^ 2) f F) h x y t -
      (F x y t - case4BottomF α B G D f h x y t - case4BottomFNext α B G D F h x y t))
      =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 8) := by
  set Pz : ℝ → ℝ := fun α ↦
    (1 / 6) * D ^ 3 * α ^ 2 * h x y ^ 3 * (B ^ 2 * deriv3 4 0 0 f x y t +
      2 * B * G * deriv3 2 2 0 f x y t + G ^ 2 * deriv3 0 4 0 f x y t) +
    (1 / 24) * D ^ 4 * α ^ 4 * h x y ^ 4 * (B ^ 2 * deriv3 4 0 0 F x y t +
      2 * B * G * deriv3 2 2 0 F x y t + G ^ 2 * deriv3 0 4 0 F x y t) -
    (1 / 120) * D ^ 5 * α ^ 8 * h x y ^ 5 * (B ^ 3 * deriv3 6 0 0 f x y t +
      3 * B ^ 2 * G * deriv3 4 2 0 f x y t + 3 * B * G ^ 2 * deriv3 2 4 0 f x y t +
      G ^ 3 * deriv3 0 6 0 f x y t) -
    (1 / 720) * D ^ 6 * α ^ 10 * h x y ^ 6 * (B ^ 3 * deriv3 6 0 0 F x y t +
      3 * B ^ 2 * G * deriv3 4 2 0 F x y t + 3 * B * G ^ 2 * deriv3 2 4 0 F x y t +
      G ^ 3 * deriv3 0 6 0 F x y t)
  set Px : ℝ → ℝ := fun α ↦
    (1 / 2) * B * D ^ 3 * α ^ 2 * h x y ^ 2 * partial2X h x y *
      (B * deriv3 3 0 0 f x y t + G * deriv3 1 2 0 f x y t) -
    (1 / 24) * B * D ^ 5 * α ^ 8 * h x y ^ 4 * partial2X h x y * (B ^ 2 * deriv3 5 0 0 f x y t +
      2 * B * G * deriv3 3 2 0 f x y t + G ^ 2 * deriv3 1 4 0 f x y t) +
    (1 / 720) * B * D ^ 7 * α ^ 14 * h x y ^ 6 * partial2X h x y * (B ^ 3 * deriv3 7 0 0 f x y t +
      3 * B ^ 2 * G * deriv3 5 2 0 f x y t + 3 * B * G ^ 2 * deriv3 3 4 0 f x y t +
      G ^ 3 * deriv3 1 6 0 f x y t) +
    (1 / 6) * B * D ^ 4 * α ^ 4 * h x y ^ 3 * partial2X h x y *
      (B * deriv3 3 0 0 F x y t + G * deriv3 1 2 0 F x y t) -
    (1 / 120) * B * D ^ 6 * α ^ 10 * h x y ^ 5 * partial2X h x y * (B ^ 2 * deriv3 5 0 0 F x y t +
      2 * B * G * deriv3 3 2 0 F x y t + G ^ 2 * deriv3 1 4 0 F x y t) +
    (1 / 5040) * B * D ^ 8 * α ^ 16 * h x y ^ 7 * partial2X h x y * (B ^ 3 * deriv3 7 0 0 F x y t +
      3 * B ^ 2 * G * deriv3 5 2 0 F x y t + 3 * B * G ^ 2 * deriv3 3 4 0 F x y t +
      G ^ 3 * deriv3 1 6 0 F x y t)
  set Py : ℝ → ℝ := fun α ↦
    (1 / 2) * G * D ^ 3 * α ^ 2 * h x y ^ 2 * partial2Y h x y *
      (B * deriv3 2 1 0 f x y t + G * deriv3 0 3 0 f x y t) -
    (1 / 24) * G * D ^ 5 * α ^ 8 * h x y ^ 4 * partial2Y h x y * (B ^ 2 * deriv3 4 1 0 f x y t +
      2 * B * G * deriv3 2 3 0 f x y t + G ^ 2 * deriv3 0 5 0 f x y t) +
    (1 / 720) * G * D ^ 7 * α ^ 14 * h x y ^ 6 * partial2Y h x y * (B ^ 3 * deriv3 6 1 0 f x y t +
      3 * B ^ 2 * G * deriv3 4 3 0 f x y t + 3 * B * G ^ 2 * deriv3 2 5 0 f x y t +
      G ^ 3 * deriv3 0 7 0 f x y t) +
    (1 / 6) * G * D ^ 4 * α ^ 4 * h x y ^ 3 * partial2Y h x y *
      (B * deriv3 2 1 0 F x y t + G * deriv3 0 3 0 F x y t) -
    (1 / 120) * G * D ^ 6 * α ^ 10 * h x y ^ 5 * partial2Y h x y * (B ^ 2 * deriv3 4 1 0 F x y t +
      2 * B * G * deriv3 2 3 0 F x y t + G ^ 2 * deriv3 0 5 0 F x y t) +
    (1 / 5040) * G * D ^ 8 * α ^ 16 * h x y ^ 7 * partial2Y h x y * (B ^ 3 * deriv3 6 1 0 F x y t +
      3 * B ^ 2 * G * deriv3 4 3 0 F x y t + 3 * B * G ^ 2 * deriv3 2 5 0 F x y t +
      G ^ 3 * deriv3 0 7 0 F x y t)
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := fun α ↦ Pz α + Px α + Py α) (by fun_prop) fun α _ ↦ ?_
  rw [scaledBottomRes_apply, partial4Z_potentialTrunc_seven hf hF,
    partial4X_potentialTrunc_seven hf hF, partial4Y_potentialTrunc_seven hf hF,
    case4BottomF_eq hf hh, case4BottomFNext_eq hF hh]
  dsimp only [Pz, Px, Py]; ring

/-- Choosing `F = case4BottomF α B G D f h` satisfies the bottom boundary condition `` on
`potentialTrunc 7` up to `O(α ^ 6)` on `𝓝[>] (0 : ℝ)`. -/
theorem scaledBottomRes_case4BottomF_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (B G D x y t : ℝ) :
    (fun α ↦ scaledBottomRes (B * α ^ 2) (G * α ^ 2) (D * α ^ 2)
        (potentialTrunc 7 (B * α ^ 2) (G * α ^ 2) f (case4BottomF α B G D f h)) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 6) := by
  have hUnit := isSmooth3_case4BottomFUnit hf hh B G D
  set U := case4BottomFUnit B G D f h
  have hf0 :
      (fun α ↦ scaledBottomRes (B * α ^ 2) (G * α ^ 2) (D * α ^ 2)
          (potentialTrunc 7 (B * α ^ 2) (G * α ^ 2) f (fun _ _ _ ↦ 0)) h x y t +
        case4BottomF α B G D f h x y t) =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 6) := by
    have h1 := (scaledBottomRes_potentialTrunc_seven_isBigO_case4
      hf (IsSmooth3.const 0) hh B G D x y t).trans
      (isBigO_pow_of_le (by omega) : (fun α : ℝ ↦ α ^ 8) =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 6))
    refine h1.congr' (Eventually.of_forall fun α ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [case4BottomFNext_apply]
    simp only [mul_zero, partialX_const_apply, partialY_const_apply]; ring
  have hU0 :
      (fun α ↦ scaledBottomRes (B * α ^ 2) (G * α ^ 2) (D * α ^ 2)
          (potentialTrunc 7 (B * α ^ 2) (G * α ^ 2) (fun _ _ _ ↦ 0) U) h x y t -
        U x y t) =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 6) := by
    have h1 := (scaledBottomRes_potentialTrunc_seven_isBigO_case4
      (IsSmooth3.const 0) hUnit hh B G D x y t).trans
      (isBigO_pow_of_le (by omega) : (fun α : ℝ ↦ α ^ 8) =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 6))
    have hrem2 : (fun α ↦ case4BottomFNext α B G D U h x y t) =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 6) :=
      isBigO_pow_nhdsGT_of_eq_mul
        (Q := fun _ ↦ (1 / 2) *
          (B * D ^ 2 * partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX U x' y' t') x y t +
            G * D ^ 2 * partialY (fun x' y' t' ↦ h x' y' ^ 2 * partialY U x' y' t') x y t))
        continuousAt_const fun α _ ↦ by rw [case4BottomFNext_apply]; ring
    refine (h1.sub hrem2).congr' (Eventually.of_forall fun α ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [case4BottomF_apply]
    simp only [mul_zero, partialX_const_apply, partialY_const_apply]; ring
  have h4_one : (fun α : ℝ ↦ α ^ 4) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_const_of_continuousAt (continuous_pow 4).continuousAt
  have hU4 :
      (fun α ↦ α ^ 4 * (scaledBottomRes (B * α ^ 2) (G * α ^ 2) (D * α ^ 2)
          (potentialTrunc 7 (B * α ^ 2) (G * α ^ 2) (fun _ _ _ ↦ 0) U) h x y t - U x y t))
        =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 6) :=
    (h4_one.mul hU0).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ one_mul _)
  refine (hf0.add hU4).congr' (Eventually.of_forall fun α ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hFu := case4BottomF_eq_pow_mul α B G D f h
  rw [scaledBottomRes_apply, scaledBottomRes_apply, scaledBottomRes_apply,
    partial4Z_potentialTrunc_seven hf (hf.case4BottomF hh α B G D),
    partial4X_potentialTrunc_seven hf (hf.case4BottomF hh α B G D),
    partial4Y_potentialTrunc_seven hf (hf.case4BottomF hh α B G D),
    partial4Z_potentialTrunc_seven hf (IsSmooth3.const 0),
    partial4X_potentialTrunc_seven hf (IsSmooth3.const 0),
    partial4Y_potentialTrunc_seven hf (IsSmooth3.const 0),
    partial4Z_potentialTrunc_seven (IsSmooth3.const 0) hUnit,
    partial4X_potentialTrunc_seven (IsSmooth3.const 0) hUnit,
    partial4Y_potentialTrunc_seven (IsSmooth3.const 0) hUnit, hFu]
  simp only [partialX_const_mul, partialY_const_mul, deriv3_const_mul, deriv3_zero,
    partialX_const_apply, partialY_const_apply]
  dsimp only [U, case4BottomFUnit]; ring

/-- Smooth counterexample for `` (Section 6, lines 451 and 453): on
`f(x, y, t) = x ^ 2`, `F(x, y, t) = y ^ 2`, and `h(x, y) = 1` at `(0, 0, 0)` with `α ≠ 0`,
`B ≠ 0`, `G ≠ 0`, and `D ≠ 0`, `case4BottomF` differs from line 453's printed
`case4BottomFLine453Paper`, `case4BottomFNext` differs from line 451's printed
`case4BottomFNextPaper`, and replacing `case4BottomFNext` by `case4BottomFNextPaper` fails to
approximate `scaledBottomRes` to `O(α ^ 8)` on `𝓝[>] (0 : ℝ)`. -/
theorem r9c6_misprint_counterexample
    {α B G D : ℝ} (hα : α ≠ 0) (hB : B ≠ 0) (hG : G ≠ 0) (hD : D ≠ 0) :
    let f : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ x ^ 2
    let F : ℝ → ℝ → ℝ → ℝ := fun _ y _ ↦ y ^ 2
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    IsSmooth3 f ∧ IsSmooth3 F ∧ IsSmooth2 h ∧
      case4BottomF α B G D f h 0 0 0 ≠ case4BottomFLine453Paper α B G D f h 0 0 0 ∧
      case4BottomFNext α B G D F h 0 0 0 ≠ case4BottomFNextPaper α B G D f F h 0 0 0 ∧
      ¬ (fun α' ↦ scaledBottomRes (B * α' ^ 2) (G * α' ^ 2) (D * α' ^ 2)
            (potentialTrunc 7 (B * α' ^ 2) (G * α' ^ 2) f F) h 0 0 0 -
          (F 0 0 0 - case4BottomF α' B G D f h 0 0 0 -
            case4BottomFNextPaper α' B G D f F h 0 0 0))
        =O[𝓝[>] (0 : ℝ)] (fun α' ↦ α' ^ 8) := by
  dsimp only
  set f : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ x ^ 2
  set F : ℝ → ℝ → ℝ → ℝ := fun _ y _ ↦ y ^ 2
  set h : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hf : IsSmooth3 f := isSmooth3_coordX.pow 2
  have hF : IsSmooth3 F := isSmooth3_coordY.pow 2
  have hh : IsSmooth2 h := IsSmooth2.const 1
  have hfx2 : partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') 0 0 0 = 2 := by
    have heq : (fun x' y' t' ↦ h x' y' * partialX f x' y' t') = fun x' _ _ ↦ 2 * x' := by
      ext x' y' t'
      rw [partialX_sq_apply isSmooth3_coordX]; simp [partialX_apply, h]
    rw [heq, partialX_const_mul_apply]; simp [partialX_apply]
  have hfy2 : partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') 0 0 0 = 0 := by
    have heq : (fun x' y' t' ↦ h x' y' * partialY f x' y' t') = fun _ _ _ ↦ 0 := by
      ext x' y' t'; simp [f, h, partialY_apply]
    rw [heq]; exact partialY_const_apply 0 0 0 0
  have hFx2 : partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') 0 0 0 = 0 := by
    have heq : (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') = fun _ _ _ ↦ 0 := by
      ext x' y' t'; simp [F, h, partialX_apply]
    rw [heq]; exact partialX_const_apply 0 0 0 0
  have hFy2 : partialY (fun x' y' t' ↦ h x' y' ^ 2 * partialY F x' y' t') 0 0 0 = 2 := by
    have heq : (fun x' y' t' ↦ h x' y' ^ 2 * partialY F x' y' t') = fun _ y' _ ↦ 2 * y' := by
      ext x' y' t'
      rw [partialY_sq_apply isSmooth3_coordY]; simp [partialY_apply, h]
    rw [heq, partialY_const_mul_apply]; simp [partialY_apply]
  refine ⟨hf, hF, hh, ?_, ?_, ?_⟩
  · rw [case4BottomF_apply, case4BottomFLine453Paper_apply, hfx2, hfy2]
    intro heq
    have hne : 2 * α ^ 4 * B * D ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hα)) hB) hD
    exact hne (by linarith)
  · rw [case4BottomFNext_apply, case4BottomFNextPaper_apply, hFx2, hFy2, hfy2]
    intro heq
    have hne : α ^ 6 * G * D ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hα) hG) (pow_ne_zero 2 hD)
    exact hne (by linarith)
  · refine not_isBigO_pow_nhdsGT_of_eq_add_bigO (c := -G * D ^ 2) (m := 6) (n := 8)
      (mul_ne_zero (neg_ne_zero.mpr hG) (pow_ne_zero 2 hD)) (by omega) ?_
    refine (scaledBottomRes_potentialTrunc_seven_isBigO_case4 hf hF hh B G D 0 0 0).congr'
      (Eventually.of_forall fun α' ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [case4BottomFNext_apply, case4BottomFNextPaper_apply, hFx2, hFy2, hfy2]; ring

/-! ### Second-Order (2+1)D Boussinesq Equations `` and `` -/

/-- Second-order (2+1)-dimensional kinematic Boussinesq residual `` in Case 4. -/
noncomputable def case4Boussinesq1Res
    (α β γ δ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialT η x y t + deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t +
    α * (partialX (fun x' y' t' ↦ η x' y' t' * partialX f x' y' t') x y t +
      (γ / β) * partialY (fun x' y' t' ↦ η x' y' t' * partialY f x' y' t') x y t) -
    (1 / 6) * β * (deriv3 4 0 0 f x y t + (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
    (1 / 3) * γ * deriv3 2 2 0 f x y t -
    δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
      (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t)

theorem case4Boussinesq1Res_def (α β γ δ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case4Boussinesq1Res α β γ δ f η h = fun x y t ↦
      partialT η x y t + deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t +
        α * (partialX (fun x' y' t' ↦ η x' y' t' * partialX f x' y' t') x y t +
          (γ / β) * partialY (fun x' y' t' ↦ η x' y' t' * partialY f x' y' t') x y t) -
        (1 / 6) * β * (deriv3 4 0 0 f x y t + (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
        (1 / 3) * γ * deriv3 2 2 0 f x y t -
        δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
          (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := rfl

@[simp, grind =] theorem case4Boussinesq1Res_apply
    (α β γ δ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case4Boussinesq1Res α β γ δ f η h x y t =
      partialT η x y t + deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t +
        α * (partialX (fun x' y' t' ↦ η x' y' t' * partialX f x' y' t') x y t +
          (γ / β) * partialY (fun x' y' t' ↦ η x' y' t' * partialY f x' y' t') x y t) -
        (1 / 6) * β * (deriv3 4 0 0 f x y t + (γ / β) ^ 2 * deriv3 0 4 0 f x y t) -
        (1 / 3) * γ * deriv3 2 2 0 f x y t -
        δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
          (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) := rfl

/-- Second-order (2+1)-dimensional dynamic Boussinesq residual `` with surface tension
$\tau$ in Case 4. -/
noncomputable def case4Boussinesq2Res
    (α β γ τ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  η x y t + partialT f x y t +
    (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
    (1 / 2) * (β * deriv3 2 0 1 f x y t + γ * deriv3 0 2 1 f x y t) -
    τ * (β * deriv3 2 0 0 η x y t + γ * deriv3 0 2 0 η x y t)

theorem case4Boussinesq2Res_def (α β γ τ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) :
    case4Boussinesq2Res α β γ τ f η = fun x y t ↦
      η x y t + partialT f x y t +
        (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
        (1 / 2) * (β * deriv3 2 0 1 f x y t + γ * deriv3 0 2 1 f x y t) -
        τ * (β * deriv3 2 0 0 η x y t + γ * deriv3 0 2 0 η x y t) := rfl

@[simp, grind =] theorem case4Boussinesq2Res_apply
    (α β γ τ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case4Boussinesq2Res α β γ τ f η x y t =
      η x y t + partialT f x y t +
        (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
        (1 / 2) * (β * deriv3 2 0 1 f x y t + γ * deriv3 0 2 1 f x y t) -
        τ * (β * deriv3 2 0 0 η x y t + γ * deriv3 0 2 0 η x y t) := rfl

private lemma partial4X_case4_surface_sub_isBigO
    {f η : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (B G D x y t : ℝ) :
    (fun α ↦ partial4X (potentialTrunc 6 (B * α ^ 2) (G * α ^ 2) f (case4BottomF α B G D f h))
        x y (1 + α * η x y t) t - partialX f x y t)
      =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 2) := by
  have hUnit := isSmooth3_case4BottomFUnit hf hh B G D
  set U := case4BottomFUnit B G D f h; set z : ℝ → ℝ := fun α ↦ 1 + α * η x y t
  set Qx : ℝ → ℝ := fun α ↦
    -(1 / 2) * z α ^ 2 * (B * deriv3 3 0 0 f x y t + G * deriv3 1 2 0 f x y t) +
    (1 / 24) * z α ^ 4 * α ^ 2 * (B ^ 2 * deriv3 5 0 0 f x y t +
      2 * B * G * deriv3 3 2 0 f x y t + G ^ 2 * deriv3 1 4 0 f x y t) -
    (1 / 720) * z α ^ 6 * α ^ 4 * (B ^ 3 * deriv3 7 0 0 f x y t +
      3 * B ^ 2 * G * deriv3 5 2 0 f x y t + 3 * B * G ^ 2 * deriv3 3 4 0 f x y t +
      G ^ 3 * deriv3 1 6 0 f x y t) +
    z α * α ^ 2 * partialX U x y t -
    (1 / 6) * z α ^ 3 * α ^ 4 * (B * deriv3 3 0 0 U x y t + G * deriv3 1 2 0 U x y t) +
    (1 / 120) * z α ^ 5 * α ^ 6 * (B ^ 2 * deriv3 5 0 0 U x y t +
      2 * B * G * deriv3 3 2 0 U x y t + G ^ 2 * deriv3 1 4 0 U x y t)
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := Qx) (by fun_prop) fun α _ ↦ ?_
  rw [partial4X_potentialTrunc_six hf (hf.case4BottomF hh α B G D),
    case4BottomF_eq_pow_mul α B G D f h]
  simp only [partialX_const_mul, deriv3_const_mul]; dsimp only [Qx, z, U]; ring

private lemma partial4Y_case4_surface_sub_isBigO
    {f η : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (B G D x y t : ℝ) :
    (fun α ↦ partial4Y (potentialTrunc 6 (B * α ^ 2) (G * α ^ 2) f (case4BottomF α B G D f h))
        x y (1 + α * η x y t) t - partialY f x y t)
      =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 2) := by
  have hUnit := isSmooth3_case4BottomFUnit hf hh B G D
  set U := case4BottomFUnit B G D f h; set z : ℝ → ℝ := fun α ↦ 1 + α * η x y t
  set Qy : ℝ → ℝ := fun α ↦
    -(1 / 2) * z α ^ 2 * (B * deriv3 2 1 0 f x y t + G * deriv3 0 3 0 f x y t) +
    (1 / 24) * z α ^ 4 * α ^ 2 * (B ^ 2 * deriv3 4 1 0 f x y t +
      2 * B * G * deriv3 2 3 0 f x y t + G ^ 2 * deriv3 0 5 0 f x y t) -
    (1 / 720) * z α ^ 6 * α ^ 4 * (B ^ 3 * deriv3 6 1 0 f x y t +
      3 * B ^ 2 * G * deriv3 4 3 0 f x y t + 3 * B * G ^ 2 * deriv3 2 5 0 f x y t +
      G ^ 3 * deriv3 0 7 0 f x y t) +
    z α * α ^ 2 * partialY U x y t -
    (1 / 6) * z α ^ 3 * α ^ 4 * (B * deriv3 2 1 0 U x y t + G * deriv3 0 3 0 U x y t) +
    (1 / 120) * z α ^ 5 * α ^ 6 * (B ^ 2 * deriv3 4 1 0 U x y t +
      2 * B * G * deriv3 2 3 0 U x y t + G ^ 2 * deriv3 0 5 0 U x y t)
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := Qy) (by fun_prop) fun α _ ↦ ?_
  rw [partial4Y_potentialTrunc_six hf (hf.case4BottomF hh α B G D),
    case4BottomF_eq_pow_mul α B G D f h]
  simp only [partialY_const_mul, deriv3_const_mul]; dsimp only [Qy, z, U]; ring

/-- Asymptotic derivation of `case4Boussinesq1Res` (``) from the dimensionless
kinematic boundary condition `scaledKinematicRes` (``) on
`potentialTrunc 6 (B * α ^ 2) (G * α ^ 2) f (case4BottomF α B G D f h)` up to `O(α ^ 3)` on
`𝓝[>] (0 : ℝ)`. -/
theorem scaledKinematicRes_case4_isBigO
    {f η : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hη : IsSmooth3 η)
    {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) {B : ℝ} (hB : B ≠ 0) (G D x y t : ℝ) :
    (fun α ↦ scaledKinematicRes α (B * α ^ 2) (G * α ^ 2)
        (potentialTrunc 6 (B * α ^ 2) (G * α ^ 2) f (case4BottomF α B G D f h)) η x y t -
      case4Boussinesq1Res α (B * α ^ 2) (G * α ^ 2) (D * α ^ 2) f η h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 3) := by
  have hUnit := isSmooth3_case4BottomFUnit hf hh B G D
  set U := case4BottomFUnit B G D f h; set z : ℝ → ℝ := fun α ↦ 1 + α * η x y t
  set Z₃ : ℝ → ℝ := fun α ↦ 3 * η x y t + 3 * α * η x y t ^ 2 + α ^ 2 * η x y t ^ 3
  set Qz : ℝ → ℝ := fun α ↦
    (1 / (2 * B)) * z α ^ 2 * α * (B * deriv3 2 0 0 U x y t + G * deriv3 0 2 0 U x y t) -
    (1 / (6 * B)) * Z₃ α * (B ^ 2 * deriv3 4 0 0 f x y t +
      2 * B * G * deriv3 2 2 0 f x y t + G ^ 2 * deriv3 0 4 0 f x y t) -
    (1 / (24 * B)) * z α ^ 4 * α ^ 3 * (B ^ 2 * deriv3 4 0 0 U x y t +
      2 * B * G * deriv3 2 2 0 U x y t + G ^ 2 * deriv3 0 4 0 U x y t) +
    (1 / (120 * B)) * z α ^ 5 * α * (B ^ 3 * deriv3 6 0 0 f x y t +
      3 * B ^ 2 * G * deriv3 4 2 0 f x y t + 3 * B * G ^ 2 * deriv3 2 4 0 f x y t +
      G ^ 3 * deriv3 0 6 0 f x y t)
  have hα1 : (fun α : ℝ ↦ α) =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 1) :=
    isBigO_pow_nhdsGT_of_eq_mul (Q := fun _ ↦ 1) continuousAt_const fun _ _ ↦ by ring
  have h1 :
      (fun α ↦ α * partialX η x y t *
        (partial4X (potentialTrunc 6 (B * α ^ 2) (G * α ^ 2) f (case4BottomF α B G D f h))
          x y (1 + α * η x y t) t - partialX f x y t))
        =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 3) :=
    (isBigO_mul_pow_of_isBigO (hα1.const_mul_left (partialX η x y t))
      (partial4X_case4_surface_sub_isBigO (η := η) hf hh B G D x y t)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  have h2 :
      (fun α ↦ α * ((G * α ^ 2) / (B * α ^ 2)) * partialY η x y t *
        (partial4Y (potentialTrunc 6 (B * α ^ 2) (G * α ^ 2) f (case4BottomF α B G D f h))
          x y (1 + α * η x y t) t - partialY f x y t))
        =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 3) := by
    have hb1 : (fun α : ℝ ↦ α * ((G * α ^ 2) / (B * α ^ 2)) * partialY η x y t)
        =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 1) :=
      isBigO_pow_nhdsGT_of_eq_mul (Q := fun _ ↦ (G / B) * partialY η x y t) continuousAt_const
        fun α hα ↦ by field_simp [pow_ne_zero 2 hα.ne', hB]
    exact isBigO_mul_pow_of_isBigO hb1
      (partial4Y_case4_surface_sub_isBigO (η := η) hf hh B G D x y t)
  have h3 :
      (fun α ↦ -(1 / (B * α ^ 2)) *
        partial4Z (potentialTrunc 6 (B * α ^ 2) (G * α ^ 2) f (case4BottomF α B G D f h))
          x y (1 + α * η x y t) t -
        (deriv3 2 0 0 f x y t + ((G * α ^ 2) / (B * α ^ 2)) * deriv3 0 2 0 f x y t +
          α * (η x y t * deriv3 2 0 0 f x y t +
            ((G * α ^ 2) / (B * α ^ 2)) * (η x y t * deriv3 0 2 0 f x y t)) -
          (1 / 6) * (B * α ^ 2) *
            (deriv3 4 0 0 f x y t + ((G * α ^ 2) / (B * α ^ 2)) ^ 2 * deriv3 0 4 0 f x y t) -
          (1 / 3) * (G * α ^ 2) * deriv3 2 2 0 f x y t -
          (D * α ^ 2) * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
            ((G * α ^ 2) / (B * α ^ 2)) *
              partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t)))
        =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 3) := by
    refine isBigO_pow_nhdsGT_of_eq_mul (Q := Qz) (by fun_prop) fun α hα ↦ ?_
    have hα0 : α ≠ 0 := hα.ne'; have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα0
    rw [partial4Z_potentialTrunc_six hf (hf.case4BottomF hh α B G D),
      case4BottomF_eq_pow_mul α B G D f h]
    simp only [deriv3_const_mul]
    dsimp only [Qz, Z₃, z, U, case4BottomFUnit]; field_simp [hα0, hα2, hB]; ring
  refine ((h1.add h2).add h3).congr' (Eventually.of_forall fun α ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [scaledKinematicRes_apply, case4Boussinesq1Res_apply,
    partialX_mul_apply hη hf.partialX, partialY_mul_apply hη hf.partialY,
    ← deriv3_two_zero_zero, ← deriv3_zero_two_zero]
  ring

/-- Asymptotic derivation of `case4Boussinesq2Res` (``) from the leading-order
surface-tension dynamic boundary condition `scaledDynamicApproxSTRes` (``) on
`potentialTrunc 6 (B * α ^ 2) (G * α ^ 2) f (case4BottomF α B G D f h)` up to `O(α ^ 3)` on
`𝓝[>] (0 : ℝ)`. -/
theorem scaledDynamicApproxSTRes_case4_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (η : ℝ → ℝ → ℝ → ℝ)
    {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) {B : ℝ} (hB : B ≠ 0) (τ G D x y t : ℝ) :
    (fun α ↦ scaledDynamicApproxSTRes α (B * α ^ 2) (G * α ^ 2) τ
        (potentialTrunc 6 (B * α ^ 2) (G * α ^ 2) f (case4BottomF α B G D f h)) η x y t -
      case4Boussinesq2Res α (B * α ^ 2) (G * α ^ 2) τ f η x y t)
      =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 3) := by
  have hUnit := isSmooth3_case4BottomFUnit hf hh B G D
  set U := case4BottomFUnit B G D f h; set z : ℝ → ℝ := fun α ↦ 1 + α * η x y t
  set Z₂ : ℝ → ℝ := fun α ↦ 2 * η x y t + α * η x y t ^ 2
  set Qt : ℝ → ℝ := fun α ↦
    -(1 / 2) * Z₂ α * (B * deriv3 2 0 1 f x y t + G * deriv3 0 2 1 f x y t) +
    (1 / 24) * z α ^ 4 * α * (B ^ 2 * deriv3 4 0 1 f x y t +
      2 * B * G * deriv3 2 2 1 f x y t + G ^ 2 * deriv3 0 4 1 f x y t) -
    (1 / 720) * z α ^ 6 * α ^ 3 * (B ^ 3 * deriv3 6 0 1 f x y t +
      3 * B ^ 2 * G * deriv3 4 2 1 f x y t + 3 * B * G ^ 2 * deriv3 2 4 1 f x y t +
      G ^ 3 * deriv3 0 6 1 f x y t) +
    z α * α * partialT U x y t -
    (1 / 6) * z α ^ 3 * α ^ 3 * (B * deriv3 2 0 1 U x y t + G * deriv3 0 2 1 U x y t) +
    (1 / 120) * z α ^ 5 * α ^ 5 * (B ^ 2 * deriv3 4 0 1 U x y t +
      2 * B * G * deriv3 2 2 1 U x y t + G ^ 2 * deriv3 0 4 1 U x y t)
  have ht :
      (fun α ↦ partial4T (potentialTrunc 6 (B * α ^ 2) (G * α ^ 2) f (case4BottomF α B G D f h))
          x y (1 + α * η x y t) t -
        (partialT f x y t -
          (1 / 2) * (B * α ^ 2 * deriv3 2 0 1 f x y t + G * α ^ 2 * deriv3 0 2 1 f x y t)))
        =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 3) := by
    refine isBigO_pow_nhdsGT_of_eq_mul (Q := Qt) (by fun_prop) fun α _ ↦ ?_
    rw [partial4T_potentialTrunc_six hf (hf.case4BottomF hh α B G D),
      case4BottomF_eq_pow_mul α B G D f h]
    simp only [partialT_const_mul, deriv3_const_mul]; dsimp only [Qt, Z₂, z, U]; ring
  have hx :
      (fun α ↦ (1 / 2) * α *
        (partial4X (potentialTrunc 6 (B * α ^ 2) (G * α ^ 2) f (case4BottomF α B G D f h))
          x y (1 + α * η x y t) t ^ 2 - partialX f x y t ^ 2))
        =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 3) := by
    have ha1 : (fun α : ℝ ↦ (1 / 2) * α) =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 1) :=
      isBigO_pow_nhdsGT_of_eq_mul (Q := fun _ ↦ 1 / 2) continuousAt_const fun _ _ ↦ by ring
    exact isBigO_mul_pow_of_isBigO ha1
      (isBigO_sq_sub_sq_of_sub (partial4X_case4_surface_sub_isBigO (η := η) hf hh B G D x y t))
  have hy :
      (fun α ↦ (1 / 2) * α * ((G * α ^ 2) / (B * α ^ 2)) *
        (partial4Y (potentialTrunc 6 (B * α ^ 2) (G * α ^ 2) f (case4BottomF α B G D f h))
          x y (1 + α * η x y t) t ^ 2 - partialY f x y t ^ 2))
        =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 3) := by
    have ha1 : (fun α : ℝ ↦ (1 / 2) * α * ((G * α ^ 2) / (B * α ^ 2)))
        =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 1) :=
      isBigO_pow_nhdsGT_of_eq_mul (Q := fun _ ↦ (1 / 2) * (G / B)) continuousAt_const
        fun α hα ↦ by field_simp [pow_ne_zero 2 hα.ne', hB]
    exact isBigO_mul_pow_of_isBigO ha1
      (isBigO_sq_sub_sq_of_sub (partial4Y_case4_surface_sub_isBigO (η := η) hf hh B G D x y t))
  have hz :
      (fun α ↦ (1 / 2) * α * (1 / (B * α ^ 2)) *
        partial4Z (potentialTrunc 6 (B * α ^ 2) (G * α ^ 2) f (case4BottomF α B G D f h))
          x y (1 + α * η x y t) t ^ 2)
        =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 3) := by
    set Qz : ℝ → ℝ := fun α ↦
      α ^ 2 * U x y t - z α * (B * deriv3 2 0 0 f x y t + G * deriv3 0 2 0 f x y t) -
      (1 / 2) * z α ^ 2 * α ^ 4 * (B * deriv3 2 0 0 U x y t + G * deriv3 0 2 0 U x y t) +
      (1 / 6) * z α ^ 3 * α ^ 2 * (B ^ 2 * deriv3 4 0 0 f x y t +
        2 * B * G * deriv3 2 2 0 f x y t + G ^ 2 * deriv3 0 4 0 f x y t) +
      (1 / 24) * z α ^ 4 * α ^ 6 * (B ^ 2 * deriv3 4 0 0 U x y t +
        2 * B * G * deriv3 2 2 0 U x y t + G ^ 2 * deriv3 0 4 0 U x y t) -
      (1 / 120) * z α ^ 5 * α ^ 4 * (B ^ 3 * deriv3 6 0 0 f x y t +
        3 * B ^ 2 * G * deriv3 4 2 0 f x y t + 3 * B * G ^ 2 * deriv3 2 4 0 f x y t +
        G ^ 3 * deriv3 0 6 0 f x y t)
    refine isBigO_pow_nhdsGT_of_eq_mul (Q := fun α ↦ (1 / (2 * B)) * Qz α ^ 2) (by fun_prop)
      fun α hα ↦ ?_
    have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα.ne'
    have hZ : partial4Z (potentialTrunc 6 (B * α ^ 2) (G * α ^ 2) f (case4BottomF α B G D f h))
        x y (1 + α * η x y t) t = α ^ 2 * Qz α := by
      rw [partial4Z_potentialTrunc_six hf (hf.case4BottomF hh α B G D),
        case4BottomF_eq_pow_mul α B G D f h]
      simp only [deriv3_const_mul]; dsimp only [Qz, z, U]; ring
    have halg (q : ℝ) :
        (1 / 2) * α * (1 / (B * α ^ 2)) * (α ^ 2 * q) ^ 2 = α ^ 3 * ((1 / (2 * B)) * q ^ 2) := by
      field_simp [hα2, hB]
    rw [hZ]; exact halg (Qz α)
  refine (((ht.add hx).add hy).add hz).congr' (Eventually.of_forall fun α ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [scaledDynamicApproxSTRes_eq, case4Boussinesq2Res_apply,
    deriv3_two_zero_zero, deriv3_zero_two_zero]
  ring

/-- Asymptotic derivation of `case4Boussinesq2Res` (``) from the full nonlinear
surface-tension dynamic boundary condition `scaledDynamicRes` (``) up to `O(α ^ 3)` on
`𝓝[>] (0 : ℝ)`. -/
theorem scaledDynamicRes_case4_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (η : ℝ → ℝ → ℝ → ℝ)
    {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) {B : ℝ} (hB : B ≠ 0) (τ G D x y t : ℝ) :
    (fun α ↦ scaledDynamicRes α (B * α ^ 2) (G * α ^ 2) τ
        (potentialTrunc 6 (B * α ^ 2) (G * α ^ 2) f (case4BottomF α B G D f h)) η x y t -
      case4Boussinesq2Res α (B * α ^ 2) (G * α ^ 2) τ f η x y t)
      =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 3) := by
  have h1 := scaledDynamicApproxSTRes_case4_isBigO hf η hh hB τ G D x y t
  have hst := (scaledSurfaceTensionExact_sub_approx_isBigO_case4 τ B G η x y t).trans
    (isBigO_pow_of_le (by omega) : (fun α : ℝ ↦ α ^ 6) =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 3))
  refine (h1.add hst).congr' (Eventually.of_forall fun α ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [scaledDynamicRes_apply, scaledDynamicApproxSTRes_apply]; ring

/-! ### Reduction to (1+1) Dimensions `` and `` -/

/-- First (1+1)-dimensional Gardner Boussinesq residual `` (with $w = f_x$ and
$\gamma = 0$). -/
noncomputable def case4Boussinesq1D1Res
    (α β δ : ℝ) (w u : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  partial2Y u x t + partial2X w x t +
    α * partial2X (fun x' t' ↦ u x' t' * w x' t') x t -
    (1 / 6) * β * deriv2 3 0 w x t -
    δ * partial2X (fun x' t' ↦ h₁ x' * w x' t') x t

theorem case4Boussinesq1D1Res_def (α β δ : ℝ) (w u : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) :
    case4Boussinesq1D1Res α β δ w u h₁ = fun x t ↦
      partial2Y u x t + partial2X w x t +
        α * partial2X (fun x' t' ↦ u x' t' * w x' t') x t -
        (1 / 6) * β * deriv2 3 0 w x t -
        δ * partial2X (fun x' t' ↦ h₁ x' * w x' t') x t := rfl

@[simp, grind =] theorem case4Boussinesq1D1Res_apply
    (α β δ : ℝ) (w u : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) :
    case4Boussinesq1D1Res α β δ w u h₁ x t =
      partial2Y u x t + partial2X w x t +
        α * partial2X (fun x' t' ↦ u x' t' * w x' t') x t -
        (1 / 6) * β * deriv2 3 0 w x t -
        δ * partial2X (fun x' t' ↦ h₁ x' * w x' t') x t := rfl

/-- Second (1+1)-dimensional Gardner Boussinesq residual `` (obtained by
$x$-differentiation of `` at $\gamma = 0$ with $w = f_x$). -/
noncomputable def case4Boussinesq1D2Res
    (α β τ : ℝ) (w u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partial2X u x t + partial2Y w x t +
    α * w x t * partial2X w x t -
    (1 / 2) * β * deriv2 2 1 w x t -
    τ * β * deriv2 3 0 u x t

theorem case4Boussinesq1D2Res_def (α β τ : ℝ) (w u : ℝ → ℝ → ℝ) :
    case4Boussinesq1D2Res α β τ w u = fun x t ↦
      partial2X u x t + partial2Y w x t +
        α * w x t * partial2X w x t -
        (1 / 2) * β * deriv2 2 1 w x t -
        τ * β * deriv2 3 0 u x t := rfl

@[simp, grind =] theorem case4Boussinesq1D2Res_apply
    (α β τ : ℝ) (w u : ℝ → ℝ → ℝ) (x t : ℝ) :
    case4Boussinesq1D2Res α β τ w u x t =
      partial2X u x t + partial2Y w x t +
        α * w x t * partial2X w x t -
        (1 / 2) * β * deriv2 2 1 w x t -
        τ * β * deriv2 3 0 u x t := rfl

private lemma deriv2_succ_zero_eq_partial2X (k : ℕ) (f₁ : ℝ → ℝ → ℝ) :
    deriv2 (k + 1) 0 f₁ = deriv2 k 0 (partial2X f₁) := by
  simp only [deriv2_def, Function.iterate_zero_apply, Function.iterate_succ_apply]

/-- Exact (1+1)-dimensional reduction of `case4Boussinesq1Res` (``) at `γ = 0` to
`case4Boussinesq1D1Res` (``) with `w = partial2X f₁`. -/
theorem case4Boussinesq1Res_lift1D
    (α β δ : ℝ) (f₁ u : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x y t : ℝ) :
    case4Boussinesq1Res α β 0 δ (lift1DSurface f₁) (lift1DSurface u)
        (lift1DBathymetry h₁) x y t =
      case4Boussinesq1D1Res α β δ (partial2X f₁) u h₁ x t := by
  have hprod1 :
      (fun x' y' t' ↦ lift1DSurface u x' y' t' * partialX (lift1DSurface f₁) x' y' t') =
        lift1DSurface (fun x' t' ↦ u x' t' * partial2X f₁ x' t') := rfl
  have hprod2 :
      (fun x' y' t' ↦ lift1DBathymetry h₁ x' y' * partialX (lift1DSurface f₁) x' y' t') =
        lift1DSurface (fun x' t' ↦ h₁ x' * partial2X f₁ x' t') := rfl
  rw [case4Boussinesq1Res_apply, case4Boussinesq1D1Res_apply, hprod1, hprod2]
  simp only [partialT_lift1DSurface, partialX_lift1DSurface, deriv3_lift1DSurface,
    lift1DSurface_apply, zero_div, zero_mul, add_zero,
    deriv2_succ_zero_eq_partial2X 1 f₁, deriv2_succ_zero_eq_partial2X 3 f₁,
    deriv2_def, Function.iterate_zero_apply, Function.iterate_one]
  ring

/-- Pointwise evaluation of `case4Boussinesq2Res` (``) at `γ = 0` on
(1+1)-dimensional lifted fields. -/
theorem case4Boussinesq2Res_lift1D
    (α β τ : ℝ) (f₁ u : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case4Boussinesq2Res α β 0 τ (lift1DSurface f₁) (lift1DSurface u) x y t =
      u x t + partial2Y f₁ x t + (1 / 2) * α * partial2X f₁ x t ^ 2 -
        (1 / 2) * β * deriv2 2 1 f₁ x t - τ * β * deriv2 2 0 u x t := by
  rw [case4Boussinesq2Res_apply]
  simp only [lift1DSurface_apply, partialT_lift1DSurface, partialX_lift1DSurface,
    deriv3_lift1DSurface, zero_div, zero_mul, add_zero]
  ring

/-- Exact (1+1)-dimensional reduction of the $x$-derivative of `case4Boussinesq2Res`
(``) at `γ = 0` to `case4Boussinesq1D2Res` (``) with
`w = partial2X f₁`. -/
theorem partialX_case4Boussinesq2Res_lift1D
    (α β τ : ℝ) {f₁ u : ℝ → ℝ → ℝ} (hf₁ : IsSmooth2 f₁) (hu : IsSmooth2 u) (x y t : ℝ) :
    partialX (case4Boussinesq2Res α β 0 τ (lift1DSurface f₁) (lift1DSurface u)) x y t =
      case4Boussinesq1D2Res α β τ (partial2X f₁) u x t := by
  have hlift :
      case4Boussinesq2Res α β 0 τ (lift1DSurface f₁) (lift1DSurface u) =
        lift1DSurface (fun x' t' ↦ u x' t' + partial2Y f₁ x' t' +
          (1 / 2) * α * partial2X f₁ x' t' ^ 2 -
          (1 / 2) * β * deriv2 2 1 f₁ x' t' - τ * β * deriv2 2 0 u x' t') := by
    ext x' y' t'; exact case4Boussinesq2Res_lift1D α β τ f₁ u x' y' t'
  have h10 : deriv2 1 0 f₁ = partial2X f₁ := by rw [deriv2_def]; rfl
  have h1 := hu; have h2 := hf₁.partial2Y
  have h3 := (hf₁.partial2X.pow 2).const_mul ((1 / 2) * α)
  have h4 := (hf₁.deriv2 2 1).const_mul ((1 / 2) * β)
  have h5 := (hu.deriv2 2 0).const_mul (τ * β)
  rw [hlift, partialX_lift1DSurface, lift1DSurface_apply,
    partial2X_sub_apply (((h1.add h2).add h3).sub h4) h5,
    partial2X_sub_apply ((h1.add h2).add h3) h4,
    partial2X_add_apply (h1.add h2) h3, partial2X_add_apply h1 h2,
    partial2X_const_mul_apply, partial2X_const_mul_apply, partial2X_const_mul_apply,
    partial2X_sq_apply hf₁.partial2X, partial2X_partial2Y_comm hf₁,
    partial2X_deriv2 2 1 f₁, partial2X_deriv2 2 0 u,
    ← deriv2_comm_deriv2 hf₁ 2 1 1 0, h10, case4Boussinesq1D2Res_apply]
  ring

/-- Joint (1+1)-dimensional reduction of the Case 4 Boussinesq system (``–``
at `γ = 0`) to the Gardner Boussinesq pair ``–``. -/
theorem case4_lift1D_pair
    (α β δ τ : ℝ) {f₁ u : ℝ → ℝ → ℝ} (hf₁ : IsSmooth2 f₁) (hu : IsSmooth2 u)
    (h₁ : ℝ → ℝ) (x y t : ℝ) :
    case4Boussinesq1Res α β 0 δ (lift1DSurface f₁) (lift1DSurface u)
        (lift1DBathymetry h₁) x y t =
      case4Boussinesq1D1Res α β δ (partial2X f₁) u h₁ x t ∧
    partialX (case4Boussinesq2Res α β 0 τ (lift1DSurface f₁) (lift1DSurface u)) x y t =
      case4Boussinesq1D2Res α β τ (partial2X f₁) u x t :=
  ⟨case4Boussinesq1Res_lift1D α β δ f₁ u h₁ x y t,
    partialX_case4Boussinesq2Res_lift1D α β τ hf₁ hu x y t⟩

/-- Flat-bottom specialization (`δ = 0`) of `case4Boussinesq1D1Res` (``). -/
theorem case4Boussinesq1D1Res_flat_bottom
    (α β : ℝ) (w u : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) :
    case4Boussinesq1D1Res α β 0 w u h₁ x t =
      partial2Y u x t + partial2X w x t +
        α * partial2X (fun x' t' ↦ u x' t' * w x' t') x t -
        (1 / 6) * β * deriv2 3 0 w x t := by
  rw [case4Boussinesq1D1Res_apply]; ring

/-! ### Elimination of $\eta$ ($\tau = 0$) and Single Wave Equation `` -/

/-- Free-surface profile $\eta$ determined in terms of the auxiliary potential function $f$ from
`` when $\tau = 0$ (restoring the factor $\alpha$ omitted in line 484). -/
noncomputable def case4SurfaceFromF
    (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  -(partialT f x y t +
    (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
    (1 / 2) * (β * deriv3 2 0 1 f x y t + γ * deriv3 0 2 1 f x y t))

theorem case4SurfaceFromF_def (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    case4SurfaceFromF α β γ f = fun x y t ↦
      -(partialT f x y t +
        (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
        (1 / 2) * (β * deriv3 2 0 1 f x y t + γ * deriv3 0 2 1 f x y t)) := rfl

@[simp, grind =] theorem case4SurfaceFromF_apply
    (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case4SurfaceFromF α β γ f x y t =
      -(partialT f x y t +
        (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2) -
        (1 / 2) * (β * deriv3 2 0 1 f x y t + γ * deriv3 0 2 1 f x y t)) := rfl

private lemma isSmooth3_case4SurfA {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (α β γ : ℝ) :
    IsSmooth3 (fun x y t ↦ partialT f x y t +
      (1 / 2) * α * (partialX f x y t ^ 2 + (γ / β) * partialY f x y t ^ 2)) :=
  hf.partialT.add (((hf.partialX.pow 2).add
    ((hf.partialY.pow 2).const_mul (γ / β))).const_mul ((1 / 2) * α))

private lemma isSmooth3_case4SurfB {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (β γ : ℝ) :
    IsSmooth3 (fun x y t ↦
      (1 / 2) * (β * deriv3 2 0 1 f x y t + γ * deriv3 0 2 1 f x y t)) :=
  (((hf.deriv3 2 0 1).const_mul β).add ((hf.deriv3 0 2 1).const_mul γ)).const_mul (1 / 2)

/-- Smoothness closure of `case4SurfaceFromF`. -/
theorem IsSmooth3.case4SurfaceFromF
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (α β γ : ℝ) :
    IsSmooth3 (case4SurfaceFromF α β γ f) := by
  rw [case4SurfaceFromF_def]
  exact ((isSmooth3_case4SurfA hf α β γ).sub (isSmooth3_case4SurfB hf β γ)).neg

/-- Substituting `η = case4SurfaceFromF α β γ f` solves `case4Boussinesq2Res` (``)
identically when `τ = 0`. -/
theorem case4Boussinesq2Res_zeroST_case4SurfaceFromF
    (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case4Boussinesq2Res α β γ 0 f (case4SurfaceFromF α β γ f) x y t = 0 := by
  rw [case4Boussinesq2Res_apply, case4SurfaceFromF_apply]; ring

/-- Exact second-order (2+1)-dimensional nonlinear wave equation residual `` for the
auxiliary function $f$ in Case 4 when $\tau = 0$ (with exact bottom anisotropy
$\frac{\gamma}{\beta} (h f_y)_y$ and exact cubic cross-term
$+2 \frac{\gamma}{\beta} f_x f_y f_{xy}$). -/
noncomputable def case4WaveEqExactRes
    (α β γ δ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t - deriv3 0 0 2 f x y t -
    α * ((2 * partialX f x y t * deriv3 1 0 1 f x y t +
        partialT f x y t * deriv3 2 0 0 f x y t) +
      (γ / β) * (2 * partialY f x y t * deriv3 0 1 1 f x y t +
        partialT f x y t * deriv3 0 2 0 f x y t)) -
    δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
      (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) -
    (1 / 6) * β * (deriv3 4 0 0 f x y t + (γ / β) ^ 2 * deriv3 0 4 0 f x y t) +
    (1 / 2) * β * deriv3 2 0 2 f x y t + (1 / 2) * γ * deriv3 0 2 2 f x y t -
    (1 / 3) * γ * deriv3 2 2 0 f x y t -
    α ^ 2 * ((3 / 2) * (partialX f x y t ^ 2 * deriv3 2 0 0 f x y t +
        (γ / β) ^ 2 * partialY f x y t ^ 2 * deriv3 0 2 0 f x y t) +
      (1 / 2) * (γ / β) * (partialX f x y t ^ 2 * deriv3 0 2 0 f x y t +
        partialY f x y t ^ 2 * deriv3 2 0 0 f x y t) +
      2 * (γ / β) * partialX f x y t * partialY f x y t * deriv3 1 1 0 f x y t)

theorem case4WaveEqExactRes_def (α β γ δ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case4WaveEqExactRes α β γ δ f h = fun x y t ↦
      deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t - deriv3 0 0 2 f x y t -
        α * ((2 * partialX f x y t * deriv3 1 0 1 f x y t +
            partialT f x y t * deriv3 2 0 0 f x y t) +
          (γ / β) * (2 * partialY f x y t * deriv3 0 1 1 f x y t +
            partialT f x y t * deriv3 0 2 0 f x y t)) -
        δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
          (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) -
        (1 / 6) * β * (deriv3 4 0 0 f x y t + (γ / β) ^ 2 * deriv3 0 4 0 f x y t) +
        (1 / 2) * β * deriv3 2 0 2 f x y t + (1 / 2) * γ * deriv3 0 2 2 f x y t -
        (1 / 3) * γ * deriv3 2 2 0 f x y t -
        α ^ 2 * ((3 / 2) * (partialX f x y t ^ 2 * deriv3 2 0 0 f x y t +
            (γ / β) ^ 2 * partialY f x y t ^ 2 * deriv3 0 2 0 f x y t) +
          (1 / 2) * (γ / β) * (partialX f x y t ^ 2 * deriv3 0 2 0 f x y t +
            partialY f x y t ^ 2 * deriv3 2 0 0 f x y t) +
          2 * (γ / β) * partialX f x y t * partialY f x y t * deriv3 1 1 0 f x y t) := rfl

@[simp, grind =] theorem case4WaveEqExactRes_apply
    (α β γ δ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case4WaveEqExactRes α β γ δ f h x y t =
      deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t - deriv3 0 0 2 f x y t -
        α * ((2 * partialX f x y t * deriv3 1 0 1 f x y t +
            partialT f x y t * deriv3 2 0 0 f x y t) +
          (γ / β) * (2 * partialY f x y t * deriv3 0 1 1 f x y t +
            partialT f x y t * deriv3 0 2 0 f x y t)) -
        δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
          (γ / β) * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) -
        (1 / 6) * β * (deriv3 4 0 0 f x y t + (γ / β) ^ 2 * deriv3 0 4 0 f x y t) +
        (1 / 2) * β * deriv3 2 0 2 f x y t + (1 / 2) * γ * deriv3 0 2 2 f x y t -
        (1 / 3) * γ * deriv3 2 2 0 f x y t -
        α ^ 2 * ((3 / 2) * (partialX f x y t ^ 2 * deriv3 2 0 0 f x y t +
            (γ / β) ^ 2 * partialY f x y t ^ 2 * deriv3 0 2 0 f x y t) +
          (1 / 2) * (γ / β) * (partialX f x y t ^ 2 * deriv3 0 2 0 f x y t +
            partialY f x y t ^ 2 * deriv3 2 0 0 f x y t) +
          2 * (γ / β) * partialX f x y t * partialY f x y t * deriv3 1 1 0 f x y t) := rfl

/-- Printed nonlinear wave equation residual `` (lines 485–489), carrying
$-\delta[(h f_x)_x + (h f_y)_y]$ and $+4 f_x f_y f_{xt}$. -/
noncomputable def case4WaveEqPaperRes
    (α β γ δ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t - deriv3 0 0 2 f x y t -
    α * ((2 * partialX f x y t * deriv3 1 0 1 f x y t +
        partialT f x y t * deriv3 2 0 0 f x y t) +
      (γ / β) * (2 * partialY f x y t * deriv3 0 1 1 f x y t +
        partialT f x y t * deriv3 0 2 0 f x y t)) -
    δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
      partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) -
    (1 / 6) * β * (deriv3 4 0 0 f x y t + (γ / β) ^ 2 * deriv3 0 4 0 f x y t) +
    (1 / 2) * β * deriv3 2 0 2 f x y t + (1 / 2) * γ * deriv3 0 2 2 f x y t -
    (1 / 3) * γ * deriv3 2 2 0 f x y t -
    α ^ 2 * ((3 / 2) * (partialX f x y t ^ 2 * deriv3 2 0 0 f x y t +
        (γ / β) ^ 2 * partialY f x y t ^ 2 * deriv3 0 2 0 f x y t) +
      (1 / 2) * (γ / β) * (partialX f x y t ^ 2 * deriv3 0 2 0 f x y t +
        partialY f x y t ^ 2 * deriv3 2 0 0 f x y t) +
      4 * partialX f x y t * partialY f x y t * deriv3 1 0 1 f x y t)

theorem case4WaveEqPaperRes_def (α β γ δ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case4WaveEqPaperRes α β γ δ f h = fun x y t ↦
      deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t - deriv3 0 0 2 f x y t -
        α * ((2 * partialX f x y t * deriv3 1 0 1 f x y t +
            partialT f x y t * deriv3 2 0 0 f x y t) +
          (γ / β) * (2 * partialY f x y t * deriv3 0 1 1 f x y t +
            partialT f x y t * deriv3 0 2 0 f x y t)) -
        δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
          partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) -
        (1 / 6) * β * (deriv3 4 0 0 f x y t + (γ / β) ^ 2 * deriv3 0 4 0 f x y t) +
        (1 / 2) * β * deriv3 2 0 2 f x y t + (1 / 2) * γ * deriv3 0 2 2 f x y t -
        (1 / 3) * γ * deriv3 2 2 0 f x y t -
        α ^ 2 * ((3 / 2) * (partialX f x y t ^ 2 * deriv3 2 0 0 f x y t +
            (γ / β) ^ 2 * partialY f x y t ^ 2 * deriv3 0 2 0 f x y t) +
          (1 / 2) * (γ / β) * (partialX f x y t ^ 2 * deriv3 0 2 0 f x y t +
            partialY f x y t ^ 2 * deriv3 2 0 0 f x y t) +
          4 * partialX f x y t * partialY f x y t * deriv3 1 0 1 f x y t) := rfl

@[simp, grind =] theorem case4WaveEqPaperRes_apply
    (α β γ δ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case4WaveEqPaperRes α β γ δ f h x y t =
      deriv3 2 0 0 f x y t + (γ / β) * deriv3 0 2 0 f x y t - deriv3 0 0 2 f x y t -
        α * ((2 * partialX f x y t * deriv3 1 0 1 f x y t +
            partialT f x y t * deriv3 2 0 0 f x y t) +
          (γ / β) * (2 * partialY f x y t * deriv3 0 1 1 f x y t +
            partialT f x y t * deriv3 0 2 0 f x y t)) -
        δ * (partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t +
          partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t) -
        (1 / 6) * β * (deriv3 4 0 0 f x y t + (γ / β) ^ 2 * deriv3 0 4 0 f x y t) +
        (1 / 2) * β * deriv3 2 0 2 f x y t + (1 / 2) * γ * deriv3 0 2 2 f x y t -
        (1 / 3) * γ * deriv3 2 2 0 f x y t -
        α ^ 2 * ((3 / 2) * (partialX f x y t ^ 2 * deriv3 2 0 0 f x y t +
            (γ / β) ^ 2 * partialY f x y t ^ 2 * deriv3 0 2 0 f x y t) +
          (1 / 2) * (γ / β) * (partialX f x y t ^ 2 * deriv3 0 2 0 f x y t +
            partialY f x y t ^ 2 * deriv3 2 0 0 f x y t) +
          4 * partialX f x y t * partialY f x y t * deriv3 1 0 1 f x y t) := rfl

private lemma partialT_case4SurfaceFromF
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (α β γ x y t : ℝ) :
    partialT (case4SurfaceFromF α β γ f) x y t =
      -(deriv3 0 0 2 f x y t +
        α * (partialX f x y t * deriv3 1 0 1 f x y t +
          (γ / β) * partialY f x y t * deriv3 0 1 1 f x y t) -
        (1 / 2) * (β * deriv3 2 0 2 f x y t + γ * deriv3 0 2 2 f x y t)) := by
  have hsq := (hf.partialX.pow 2).add ((hf.partialY.pow 2).const_mul (γ / β))
  rw [case4SurfaceFromF_def, partialT_neg_apply,
    partialT_sub_apply (isSmooth3_case4SurfA hf α β γ) (isSmooth3_case4SurfB hf β γ),
    partialT_add_apply hf.partialT (hsq.const_mul ((1 / 2) * α)), partialT_const_mul_apply,
    partialT_add_apply (hf.partialX.pow 2) ((hf.partialY.pow 2).const_mul (γ / β)),
    partialT_sq_apply hf.partialX, partialT_const_mul_apply, partialT_sq_apply hf.partialY,
    partialT_const_mul_apply,
    partialT_add_apply ((hf.deriv3 2 0 1).const_mul β) ((hf.deriv3 0 2 1).const_mul γ),
    partialT_const_mul_apply, partialT_const_mul_apply,
    ← deriv3_zero_zero_one f, ← deriv3_one_zero_zero f, ← deriv3_zero_one_zero f,
    partialT_deriv3 hf 0 0 1, partialT_deriv3 hf 1 0 0, partialT_deriv3 hf 0 1 0,
    partialT_deriv3 hf 2 0 1, partialT_deriv3 hf 0 2 1,
    deriv3_one_zero_zero, deriv3_zero_one_zero]
  ring

private lemma partialX_case4SurfaceFromF
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (α β γ x y t : ℝ) :
    partialX (case4SurfaceFromF α β γ f) x y t =
      -(deriv3 1 0 1 f x y t +
        α * (partialX f x y t * deriv3 2 0 0 f x y t +
          (γ / β) * partialY f x y t * deriv3 1 1 0 f x y t) -
        (1 / 2) * (β * deriv3 3 0 1 f x y t + γ * deriv3 1 2 1 f x y t)) := by
  have hsq := (hf.partialX.pow 2).add ((hf.partialY.pow 2).const_mul (γ / β))
  rw [case4SurfaceFromF_def, partialX_neg_apply,
    partialX_sub_apply (isSmooth3_case4SurfA hf α β γ) (isSmooth3_case4SurfB hf β γ),
    partialX_add_apply hf.partialT (hsq.const_mul ((1 / 2) * α)), partialX_const_mul_apply,
    partialX_add_apply (hf.partialX.pow 2) ((hf.partialY.pow 2).const_mul (γ / β)),
    partialX_sq_apply hf.partialX, partialX_const_mul_apply, partialX_sq_apply hf.partialY,
    partialX_const_mul_apply,
    partialX_add_apply ((hf.deriv3 2 0 1).const_mul β) ((hf.deriv3 0 2 1).const_mul γ),
    partialX_const_mul_apply, partialX_const_mul_apply,
    ← deriv3_zero_zero_one f, ← deriv3_two_zero_zero f, ← deriv3_zero_one_zero f,
    partialX_deriv3, partialX_deriv3, partialX_deriv3, partialX_deriv3, deriv3_zero_one_zero]
  ring

private lemma partialY_case4SurfaceFromF
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (α β γ x y t : ℝ) :
    partialY (case4SurfaceFromF α β γ f) x y t =
      -(deriv3 0 1 1 f x y t +
        α * (partialX f x y t * deriv3 1 1 0 f x y t +
          (γ / β) * partialY f x y t * deriv3 0 2 0 f x y t) -
        (1 / 2) * (β * deriv3 2 1 1 f x y t + γ * deriv3 0 3 1 f x y t)) := by
  have hsq := (hf.partialX.pow 2).add ((hf.partialY.pow 2).const_mul (γ / β))
  rw [case4SurfaceFromF_def, partialY_neg_apply,
    partialY_sub_apply (isSmooth3_case4SurfA hf α β γ) (isSmooth3_case4SurfB hf β γ),
    partialY_add_apply hf.partialT (hsq.const_mul ((1 / 2) * α)), partialY_const_mul_apply,
    partialY_add_apply (hf.partialX.pow 2) ((hf.partialY.pow 2).const_mul (γ / β)),
    partialY_sq_apply hf.partialX, partialY_const_mul_apply, partialY_sq_apply hf.partialY,
    partialY_const_mul_apply,
    partialY_add_apply ((hf.deriv3 2 0 1).const_mul β) ((hf.deriv3 0 2 1).const_mul γ),
    partialY_const_mul_apply, partialY_const_mul_apply,
    ← deriv3_zero_zero_one f, ← deriv3_one_zero_zero f, ← deriv3_zero_two_zero f,
    partialY_deriv3 hf 0 0 1, partialY_deriv3 hf 1 0 0, partialY_deriv3 hf 2 0 1,
    partialY_deriv3 hf 0 2 1, deriv3_one_zero_zero]
  ring

/-- Elimination theorem (``): when `B ≠ 0`, `β = B * α ^ 2`, `γ = G * α ^ 2`, and
`δ = D * α ^ 2`, substituting `η = case4SurfaceFromF` into `case4Boussinesq1Res` yields
`case4WaveEqExactRes` up to `O(α ^ 3)` on `𝓝[>] (0 : ℝ)`. -/
theorem case4Boussinesq1Res_case4SurfaceFromF_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (h : ℝ → ℝ → ℝ)
    {B : ℝ} (hB : B ≠ 0) (G D x y t : ℝ) :
    (fun α ↦ case4Boussinesq1Res α (B * α ^ 2) (G * α ^ 2) (D * α ^ 2) f
        (case4SurfaceFromF α (B * α ^ 2) (G * α ^ 2) f) h x y t -
      case4WaveEqExactRes α (B * α ^ 2) (G * α ^ 2) (D * α ^ 2) f h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun α ↦ α ^ 3) := by
  set Q : ℝ → ℝ := fun _ ↦
    (1 / 2) * (partialX f x y t * (B * deriv3 3 0 1 f x y t + G * deriv3 1 2 1 f x y t) +
      deriv3 2 0 0 f x y t * (B * deriv3 2 0 1 f x y t + G * deriv3 0 2 1 f x y t) +
      (G / B) * (partialY f x y t * (B * deriv3 2 1 1 f x y t + G * deriv3 0 3 1 f x y t) +
        deriv3 0 2 0 f x y t * (B * deriv3 2 0 1 f x y t + G * deriv3 0 2 1 f x y t)))
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := Q) continuousAt_const fun α hα ↦ ?_
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα.ne'
  rw [case4Boussinesq1Res_apply, case4WaveEqExactRes_apply,
    partialX_mul_apply (hf.case4SurfaceFromF α (B * α ^ 2) (G * α ^ 2)) hf.partialX,
    partialY_mul_apply (hf.case4SurfaceFromF α (B * α ^ 2) (G * α ^ 2)) hf.partialY,
    partialT_case4SurfaceFromF hf, partialX_case4SurfaceFromF hf, partialY_case4SurfaceFromF hf,
    case4SurfaceFromF_apply, ← deriv3_two_zero_zero, ← deriv3_zero_two_zero]
  dsimp only [Q]; field_simp [hα2, hB]; ring

/-- Smooth counterexample separating `case4WaveEqExactRes` from the printed wave equation
`case4WaveEqPaperRes` (``) on `f(x, y, t) = x * y` and flat bottom `h = 0` at
`(1, 1, 0)` whenever `0 < α`, `0 < β`, and `0 < γ`. -/
theorem b12c6_misprint_counterexample
    {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    let f : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ x * y
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsSmooth3 f ∧ IsSmooth2 h ∧
      case4WaveEqExactRes α β γ δ f h 1 1 0 ≠ case4WaveEqPaperRes α β γ δ f h 1 1 0 := by
  dsimp only
  set f : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ x * y; set h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hf : IsSmooth3 f := isSmooth3_coordX.mul isSmooth3_coordY
  refine ⟨hf, IsSmooth2.const 0, ?_⟩
  have hfx : partialX f = fun _ y _ ↦ y := by
    ext x y t; rw [partialX_mul_apply isSmooth3_coordX isSmooth3_coordY]; simp [partialX_apply]
  have hfy : partialY f = fun x _ _ ↦ x := by
    ext x y t; rw [partialY_mul_apply isSmooth3_coordX isSmooth3_coordY]; simp [partialY_apply]
  have hft : partialT f = fun _ _ _ ↦ 0 := ext3 fun x y t ↦ partialT_const_apply (x * y) x y t
  have hfxx : deriv3 2 0 0 f = fun _ _ _ ↦ 0 := by
    rw [deriv3_two_zero_zero, hfx]; exact ext3 fun x y t ↦ partialX_const_apply y x y t
  have hfyy : deriv3 0 2 0 f = fun _ _ _ ↦ 0 := by
    rw [deriv3_zero_two_zero, hfy]; exact ext3 fun x y t ↦ partialY_const_apply x x y t
  have hftt : deriv3 0 0 2 f = fun _ _ _ ↦ 0 := by rw [deriv3_def]; simp [hft]
  have hfxt : deriv3 1 0 1 f = fun _ _ _ ↦ 0 := by rw [deriv3_def]; simp [hft]
  have hfyt : deriv3 0 1 1 f = fun _ _ _ ↦ 0 := by rw [deriv3_def]; simp [hft]
  have hfxy : deriv3 1 1 0 f = fun _ _ _ ↦ 1 := by
    rw [deriv3_def]; simp only [Function.iterate_zero_apply, Function.iterate_one, hfy]
    ext x y t; simp [partialX_apply]
  have hf4x : deriv3 4 0 0 f = fun _ _ _ ↦ 0 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, ← deriv3_comm_deriv3 hf 2 0 0 2 0 0, hfxx, deriv3_def]
    simp
  have hf4y : deriv3 0 4 0 f = fun _ _ _ ↦ 0 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, ← deriv3_comm_deriv3 hf 0 2 0 0 2 0, hfyy, deriv3_def]
    simp
  have hf2x2y : deriv3 2 2 0 f = fun _ _ _ ↦ 0 := by
    rw [← deriv3_comm_deriv3 hf 2 0 0 0 2 0, hfyy, deriv3_def]; simp
  have hf2x2t : deriv3 2 0 2 f = fun _ _ _ ↦ 0 := by
    rw [← deriv3_comm_deriv3 hf 2 0 0 0 0 2, hftt, deriv3_def]; simp
  have hf2y2t : deriv3 0 2 2 f = fun _ _ _ ↦ 0 := by
    rw [← deriv3_comm_deriv3 hf 0 2 0 0 0 2, hftt, deriv3_def]; simp
  have hbx : partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') 1 1 0 = 0 := by simp [h]
  have hby : partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') 1 1 0 = 0 := by simp [h]
  intro heq
  have hdiff : case4WaveEqExactRes α β γ δ f h 1 1 0 -
      case4WaveEqPaperRes α β γ δ f h 1 1 0 = -(2 * α ^ 2 * (γ / β)) := by
    rw [case4WaveEqExactRes_apply, case4WaveEqPaperRes_apply, hbx, hby,
      hfx, hfy, hft, hfxx, hfyy, hftt, hfxt, hfyt, hfxy, hf4x, hf4y, hf2x2y, hf2x2t, hf2y2t]
    ring
  have hpos : 0 < 2 * α ^ 2 * (γ / β) := by positivity
  linarith

end Papers.arxiv_2108_11150
