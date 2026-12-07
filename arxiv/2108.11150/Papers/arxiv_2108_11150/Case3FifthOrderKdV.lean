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
# Section 5: Case 3 ($\alpha = A\beta^2, \gamma = G\beta^2, \delta = D\beta^2$) and Fifth-Order KdV

This module formalizes Section 5 (``, including Subsection 5.1 Case 5a with surface
tension $\tau \ne 0$) of `arXiv:2108.11150v3` (Anna Karczewska and Piotr Rozmej, *Boussinesq's
equations for (2+1)-dimensional surface gravity waves in an ideal fluid model*).

## Main declarations

- `case3BottomF`, `case3BottomF2`, `case3BottomF3`, `case3BottomPaperRes`,
  `scaledBottomRes_potentialTrunc_seven_isBigO_case3`, `scaledBottomRes_case3BottomF_isBigO`,
  `r9c5_d_sq_counterexample`: bottom boundary expansion `` up to $O(\beta^6)$,
  leading-order relation $F = \beta^3 D (h f_x)_x$ up to $O(\beta^4)$ on `𝓝[>] (0 : ℝ)`, and
  smooth counterexample separating the exact $+\frac{1}{2}\beta^5 D^2 (h^2 F_x)_x$ term from the
  printed $-\frac{1}{2}\beta^5 D (h^2 F_x)_x$ term.
- `case3Boussinesq1Res`, `case3Boussinesq1PaperRes`, `case3Boussinesq2Res`,
  `scaledKinematicRes_case3_isBigO`, `scaledDynamicRes_zeroST_case3_isBigO`: second-order
  (2+1)-dimensional Boussinesq residuals `` and `` (for $\tau = 0$) and
  their asymptotic derivation from `` and `` up to $O(\beta^3)$ on
  `𝓝[>] (0 : ℝ)`.
- `case3SurfaceFromF`, `case3WaveEqRes`, `case3WaveEqPaperRes`,
  `case3Boussinesq2Res_case3SurfaceFromF`, `case3Boussinesq1Res_case3SurfaceFromF_isBigO`,
  `r7c5_sixth_deriv_sign_counterexample`: explicit surface reconstruction from ``,
  elimination theorem yielding the single second-order nonlinear wave equation `` for
  $f$ up to $O(\beta^3)$ on `𝓝[>] (0 : ℝ)`, and smooth counterexample separating the exact
  $+\frac{1}{120}\beta^2 f_{6x}$ sixth-order dispersion sign from the printed
  $-\frac{1}{120}\beta^2 f_{6x}$ sign in `` and ``.
- `case3Boussinesq1D1Res`, `case3Boussinesq1D2Res`, `case3Boussinesq1Res_lift1D`,
  `partialX_case3Boussinesq2Res_lift1D`: exact reduction to the (1+1)-dimensional fifth-order
  KdV Boussinesq system ``–`` for $\gamma = 0$ and $w = f_x$.
- `case3aBoussinesq2Res`, `case3aBoussinesq1D2Res`, `scaledDynamicApproxSTRes_case3_isBigO`,
  `scaledDynamicRes_case3_isBigO`, `partialX_case3aBoussinesq2Res_lift1D`: Subsection 5.1 Case 5a
  ($\tau \ne 0$) dynamic equation `` derived from `` (and ``) up
  to $O(\beta^3)$ and its exact (1+1)-dimensional reduction to ``–``.

## Source correspondence

- `main.tex`:
  - Section 5 (``, ``): `case3BottomF`, `case3BottomF2`,
    `case3BottomF3`, `case3BottomPaperRes`, `scaledBottomRes_potentialTrunc_seven_isBigO_case3`,
    `scaledBottomRes_case3BottomF_isBigO`, `r9c5_d_sq_counterexample`.
  - Section 5 (``, ``): `case3Boussinesq1Res`, `case3Boussinesq1PaperRes`,
    `case3Boussinesq2Res`, `scaledKinematicRes_case3_isBigO`,
    `scaledDynamicRes_zeroST_case3_isBigO`.
  - Section 5 (``): `case3SurfaceFromF`, `case3WaveEqRes`, `case3WaveEqPaperRes`,
    `case3Boussinesq2Res_case3SurfaceFromF`, `case3Boussinesq1Res_case3SurfaceFromF_isBigO`,
    `r7c5_sixth_deriv_sign_counterexample`.
  - Section 5 (``, ``): `case3Boussinesq1D1Res`,
    `case3Boussinesq1D2Res`, `case3Boussinesq1Res_lift1D`,
    `partialX_case3Boussinesq2Res_lift1D`.
  - Subsection 5.1 (``, ``, ``, ``):
    `case3aBoussinesq2Res`, `case3aBoussinesq1D2Res`, `scaledDynamicApproxSTRes_case3_isBigO`,
    `scaledDynamicRes_case3_isBigO`, `partialX_case3aBoussinesq2Res_lift1D`.

## Formalization Notes

- In `` (Section 5, line 397), the $O(\beta^5)$ bottom-boundary term is printed as
  $-\beta^5 \frac{1}{2} D (h^2 F_x)_x$ rather than $+\beta^5 \frac{1}{2} D^2 (h^2 F_x)_x$,
  flipping the sign and omitting the second factor $D$ (cf. `` in Section 4,
  line 260, and `` in Section 6, line 451, which print
  $+\frac{1}{2}\beta^5 D^2 (h^2 F_x)_x$ and $+\frac{1}{2}\alpha^6 B D^2 (h^2 F_x)_x$).
  `scaledBottomRes_potentialTrunc_seven_isBigO_case3` proves the exact $O(\beta^6)$ expansion
  using `case3BottomF3`, and `r9c5_d_sq_counterexample` refutes the $O(\beta^6)$ remainder bound
  on smooth data for both the verbatim printed term and the sign-corrected single-$D$ term.
- In `` (line 402), `` (line 420), and `` (line 439),
  the sixth-order dispersion term arising from $-\frac{1}{\beta}\phi_z$ at $z = 1$ is printed as
  $-\frac{1}{120} \beta^2 f_{6x}$ (resp. $-\frac{1}{120} \beta^2 w_{5x}$) instead of
  $+\frac{1}{120} \beta^2 f_{6x}$ (resp. $+\frac{1}{120} \beta^2 w_{5x}$), which propagates into
  `` (line 412) as $-\beta^2(\frac{1}{24} f_{4x2t} + \frac{1}{120} f_{6x})$ instead
  of $-\beta^2(\frac{1}{24} f_{4x2t} - \frac{1}{120} f_{6x})$; formalized and separated on smooth
  data by `case3Boussinesq1PaperRes`, `case3WaveEqPaperRes`, and
  `r7c5_sixth_deriv_sign_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2108_11150

open Asymptotics Filter Topology

/-! ### Asymptotic Polynomial Helpers on `𝓝[>] (0 : ℝ)` -/

private lemma isBigO_pow_mul_of_le {P : ℝ → ℝ} {k n : ℕ} (hkn : n ≤ k) (hP : ContinuousAt P 0) :
    (fun β : ℝ ↦ β ^ k * P β) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ n) := by
  refine isBigO_pow_nhdsGT_of_eq_mul
    (Q := fun β ↦ β ^ (k - n) * P β)
    (((continuous_pow (k - n)).continuousAt).mul hP)
    (fun β _ ↦ ?_)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hkn]

private lemma isBigO_pow_of_le {k n : ℕ} (hkn : n ≤ k) :
    (fun β : ℝ ↦ β ^ k) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ n) := by
  simpa using isBigO_pow_mul_of_le (P := fun _ ↦ 1) hkn continuousAt_const

private lemma isBigO_mul_pow_of_isBigO {f g : ℝ → ℝ} {k n : ℕ}
    (hf : f =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ k)) (hg : g =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ n)) :
    (fun β ↦ f β * g β) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ (k + n)) := by
  simpa only [pow_add] using hf.mul hg

private lemma isBigO_const_of_continuousAt {P : ℝ → ℝ} (hP : ContinuousAt P 0) :
    P =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (hP.tendsto.isBigO_one ℝ).mono nhdsWithin_le_nhds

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

private lemma deriv3_coordX_pow_self :
    ∀ k : ℕ, deriv3 k 0 0 (fun x _ _ ↦ x ^ k) = fun _ _ _ ↦ (Nat.factorial k : ℝ)
  | 0 => by simp [deriv3_def]
  | k + 1 => by
    have hstep : deriv3 (k + 1) 0 0 (fun x _ _ ↦ x ^ (k + 1)) =
        deriv3 k 0 0 (partialX (fun x _ _ ↦ x ^ (k + 1))) := by
      simp only [deriv3_def, Function.iterate_zero_apply, Function.iterate_succ_apply]
    have hx : partialX (fun x _ _ ↦ x ^ (k + 1)) =
        fun x y t ↦ (k + 1 : ℝ) * (fun x' _ _ ↦ x' ^ k) x y t := by
      ext x y t
      rw [partialX_pow_apply isSmooth3_coordX (k + 1)]; simp [partialX_apply]
    rw [hstep, hx, deriv3_const_mul, deriv3_coordX_pow_self k]
    ext; simp [Nat.factorial_succ]

/-! ### Bottom Boundary Relation `` -/

/-- Leading-order bottom vertical potential coefficient $F^{(1)} = \beta^3 D (h f_x)_x$ in Case 3
(``). -/
noncomputable def case3BottomF
    (β D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  β ^ 3 * D * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t

theorem case3BottomF_def (β D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case3BottomF β D f h = fun x y t ↦
      β ^ 3 * D * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t := rfl

@[simp, grind =] theorem case3BottomF_apply
    (β D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case3BottomF β D f h x y t =
      β ^ 3 * D * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t := rfl

/-- Expanded product-rule evaluation of `case3BottomF` on smooth `f` and `h`. -/
theorem case3BottomF_eq {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (β D x y t : ℝ) :
    case3BottomF β D f h x y t =
      β ^ 3 * D * (partial2X h x y * partialX f x y t + h x y * deriv3 2 0 0 f x y t) := by
  have hfn :
      (fun x' y' t' ↦ h x' y' * partialX f x' y' t') =
        fun x' y' t' ↦ liftBathymetry h x' y' t' * partialX f x' y' t' := rfl
  rw [case3BottomF_apply, hfn,
    partialX_mul_apply (f := liftBathymetry h) (g := partialX f) hh.liftBathymetry hf.partialX,
    partialX_liftBathymetry, liftBathymetry_apply, liftBathymetry_apply, ← deriv3_two_zero_zero]

private noncomputable def case3BottomFUnit
    (D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun x y t ↦ D * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t

private lemma isSmooth3_case3BottomFUnit
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (D : ℝ) :
    IsSmooth3 (case3BottomFUnit D f h) :=
  ((hh.liftBathymetry.mul hf.partialX).partialX).const_mul D

private lemma case3BottomF_eq_pow_mul (β D : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case3BottomF β D f h = fun x y t ↦ β ^ 3 * case3BottomFUnit D f h x y t := by
  ext x y t; simp only [case3BottomF_apply, case3BottomFUnit]; ring

/-- Smoothness closure of `case3BottomF`. -/
theorem IsSmooth3.case3BottomF
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (β D : ℝ) :
    IsSmooth3 (case3BottomF β D f h) := by
  rw [case3BottomF_eq_pow_mul]; exact (isSmooth3_case3BottomFUnit hf hh D).const_mul (β ^ 3)

/-- Fourth-order transverse bottom correction $\beta^4 D G (h f_y)_y$ in ``. -/
noncomputable def case3BottomF2
    (β D G : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  β ^ 4 * D * G * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t

theorem case3BottomF2_def (β D G : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case3BottomF2 β D G f h = fun x y t ↦
      β ^ 4 * D * G * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t := rfl

@[simp, grind =] theorem case3BottomF2_apply
    (β D G : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case3BottomF2 β D G f h x y t =
      β ^ 4 * D * G * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t := rfl

/-- Expanded product-rule evaluation of `case3BottomF2` on smooth `f` and `h`. -/
theorem case3BottomF2_eq {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (β D G x y t : ℝ) :
    case3BottomF2 β D G f h x y t =
      β ^ 4 * D * G * (partial2Y h x y * partialY f x y t + h x y * deriv3 0 2 0 f x y t) := by
  have hfn :
      (fun x' y' t' ↦ h x' y' * partialY f x' y' t') =
        fun x' y' t' ↦ liftBathymetry h x' y' t' * partialY f x' y' t' := rfl
  rw [case3BottomF2_apply, hfn,
    partialY_mul_apply (f := liftBathymetry h) (g := partialY f) hh.liftBathymetry hf.partialY,
    partialY_liftBathymetry, liftBathymetry_apply, liftBathymetry_apply, ← deriv3_zero_two_zero]

/-- Exact fifth-order bottom correction $+\frac{1}{2} \beta^5 D^2 (h^2 F_x)_x$ in Case 3
(correcting $-\frac{1}{2} \beta^5 D (h^2 F_x)_x$ in ``). -/
noncomputable def case3BottomF3
    (β D : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (1 / 2) * β ^ 5 * D ^ 2 * partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') x y t

theorem case3BottomF3_def (β D : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case3BottomF3 β D F h = fun x y t ↦
      (1 / 2) * β ^ 5 * D ^ 2 *
        partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') x y t := rfl

@[simp, grind =] theorem case3BottomF3_apply
    (β D : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case3BottomF3 β D F h x y t =
      (1 / 2) * β ^ 5 * D ^ 2 *
        partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') x y t := rfl

/-- Expanded product-rule evaluation of `case3BottomF3` on smooth `F` and `h`. -/
theorem case3BottomF3_eq {F : ℝ → ℝ → ℝ → ℝ} (hF : IsSmooth3 F) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (β D x y t : ℝ) :
    case3BottomF3 β D F h x y t =
      (1 / 2) * β ^ 5 * D ^ 2 *
        (2 * h x y * partial2X h x y * partialX F x y t + h x y ^ 2 * deriv3 2 0 0 F x y t) := by
  have hfn :
      (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') =
        fun x' y' t' ↦ liftBathymetry h x' y' t' ^ 2 * partialX F x' y' t' := rfl
  rw [case3BottomF3_apply, hfn,
    partialX_mul_apply (f := fun x' y' t' ↦ liftBathymetry h x' y' t' ^ 2) (g := partialX F)
      (hh.liftBathymetry.pow 2) hF.partialX,
    partialX_sq_apply hh.liftBathymetry, partialX_liftBathymetry, liftBathymetry_apply,
    liftBathymetry_apply, ← deriv3_two_zero_zero]

/-- Printed bottom-boundary residual corresponding to `` (Section 5, line 397),
carrying $-\frac{1}{2} \beta^5 D (h^2 F_x)_x$ instead of $+\frac{1}{2} \beta^5 D^2 (h^2 F_x)_x$. -/
noncomputable def case3BottomPaperRes
    (β D G : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  F x y t - (case3BottomF β D f h x y t + case3BottomF2 β D G f h x y t -
    (1 / 2) * β ^ 5 * D * partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') x y t)

theorem case3BottomPaperRes_def
    (β D G : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case3BottomPaperRes β D G f F h = fun x y t ↦
      F x y t - (case3BottomF β D f h x y t + case3BottomF2 β D G f h x y t -
        (1 / 2) * β ^ 5 * D *
          partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') x y t) := rfl

@[simp, grind =] theorem case3BottomPaperRes_apply
    (β D G : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case3BottomPaperRes β D G f F h x y t =
      F x y t - (case3BottomF β D f h x y t + case3BottomF2 β D G f h x y t -
        (1 / 2) * β ^ 5 * D *
          partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') x y t) := rfl

/-- Asymptotic expansion of the bottom boundary residual `` on `potentialTrunc 7` in
Case 3 (`γ = G β²`, `δ = D β²`) up to `O(β ^ 6)` on `𝓝[>] (0 : ℝ)` (``). -/
theorem scaledBottomRes_potentialTrunc_seven_isBigO_case3
    {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (G D x y t : ℝ) :
    (fun β ↦ scaledBottomRes β (G * β ^ 2) (D * β ^ 2)
        (potentialTrunc 7 β (G * β ^ 2) f F) h x y t -
      (F x y t - case3BottomF β D f h x y t - case3BottomF2 β D G f h x y t -
        case3BottomF3 β D F h x y t))
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 6) := by
  set Pz : ℝ → ℝ := fun β ↦
    -(1 / 2) * D ^ 2 * G * h x y ^ 2 * deriv3 0 2 0 F x y t +
    (1 / 6) * D ^ 3 * β ^ 2 * h x y ^ 3 *
      (deriv3 4 0 0 f x y t + 2 * G * β * deriv3 2 2 0 f x y t +
        G ^ 2 * β ^ 2 * deriv3 0 4 0 f x y t) +
    (1 / 24) * D ^ 4 * β ^ 4 * h x y ^ 4 *
      (deriv3 4 0 0 F x y t + 2 * G * β * deriv3 2 2 0 F x y t +
        G ^ 2 * β ^ 2 * deriv3 0 4 0 F x y t) -
    (1 / 120) * D ^ 5 * β ^ 7 * h x y ^ 5 *
      (deriv3 6 0 0 f x y t + 3 * G * β * deriv3 4 2 0 f x y t +
        3 * G ^ 2 * β ^ 2 * deriv3 2 4 0 f x y t + G ^ 3 * β ^ 3 * deriv3 0 6 0 f x y t) -
    (1 / 720) * D ^ 6 * β ^ 9 * h x y ^ 6 *
      (deriv3 6 0 0 F x y t + 3 * G * β * deriv3 4 2 0 F x y t +
        3 * G ^ 2 * β ^ 2 * deriv3 2 4 0 F x y t + G ^ 3 * β ^ 3 * deriv3 0 6 0 F x y t)
  set Px : ℝ → ℝ := fun β ↦
    (1 / 2) * D ^ 3 * β ^ 2 * h x y ^ 2 * partial2X h x y *
      (deriv3 3 0 0 f x y t + G * β * deriv3 1 2 0 f x y t) -
    (1 / 24) * D ^ 5 * β ^ 7 * h x y ^ 4 * partial2X h x y *
      (deriv3 5 0 0 f x y t + 2 * G * β * deriv3 3 2 0 f x y t +
        G ^ 2 * β ^ 2 * deriv3 1 4 0 f x y t) +
    (1 / 720) * D ^ 7 * β ^ 12 * h x y ^ 6 * partial2X h x y *
      (deriv3 7 0 0 f x y t + 3 * G * β * deriv3 5 2 0 f x y t +
        3 * G ^ 2 * β ^ 2 * deriv3 3 4 0 f x y t + G ^ 3 * β ^ 3 * deriv3 1 6 0 f x y t) +
    (1 / 6) * D ^ 4 * β ^ 4 * h x y ^ 3 * partial2X h x y *
      (deriv3 3 0 0 F x y t + G * β * deriv3 1 2 0 F x y t) -
    (1 / 120) * D ^ 6 * β ^ 9 * h x y ^ 5 * partial2X h x y *
      (deriv3 5 0 0 F x y t + 2 * G * β * deriv3 3 2 0 F x y t +
        G ^ 2 * β ^ 2 * deriv3 1 4 0 F x y t) +
    (1 / 5040) * D ^ 8 * β ^ 14 * h x y ^ 7 * partial2X h x y *
      (deriv3 7 0 0 F x y t + 3 * G * β * deriv3 5 2 0 F x y t +
        3 * G ^ 2 * β ^ 2 * deriv3 3 4 0 F x y t + G ^ 3 * β ^ 3 * deriv3 1 6 0 F x y t)
  set Py : ℝ → ℝ := fun β ↦
    -D ^ 2 * G * h x y * partial2Y h x y * partialY F x y t +
    (1 / 2) * D ^ 3 * G * β ^ 3 * h x y ^ 2 * partial2Y h x y *
      (deriv3 2 1 0 f x y t + G * β * deriv3 0 3 0 f x y t) -
    (1 / 24) * D ^ 5 * G * β ^ 8 * h x y ^ 4 * partial2Y h x y *
      (deriv3 4 1 0 f x y t + 2 * G * β * deriv3 2 3 0 f x y t +
        G ^ 2 * β ^ 2 * deriv3 0 5 0 f x y t) +
    (1 / 720) * D ^ 7 * G * β ^ 13 * h x y ^ 6 * partial2Y h x y *
      (deriv3 6 1 0 f x y t + 3 * G * β * deriv3 4 3 0 f x y t +
        3 * G ^ 2 * β ^ 2 * deriv3 2 5 0 f x y t + G ^ 3 * β ^ 3 * deriv3 0 7 0 f x y t) +
    (1 / 6) * D ^ 4 * G * β ^ 5 * h x y ^ 3 * partial2Y h x y *
      (deriv3 2 1 0 F x y t + G * β * deriv3 0 3 0 F x y t) -
    (1 / 120) * D ^ 6 * G * β ^ 10 * h x y ^ 5 * partial2Y h x y *
      (deriv3 4 1 0 F x y t + 2 * G * β * deriv3 2 3 0 F x y t +
        G ^ 2 * β ^ 2 * deriv3 0 5 0 F x y t) +
    (1 / 5040) * D ^ 8 * G * β ^ 15 * h x y ^ 7 * partial2Y h x y *
      (deriv3 6 1 0 F x y t + 3 * G * β * deriv3 4 3 0 F x y t +
        3 * G ^ 2 * β ^ 2 * deriv3 2 5 0 F x y t + G ^ 3 * β ^ 3 * deriv3 0 7 0 F x y t)
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := fun β ↦ Pz β + Px β + Py β) (by fun_prop) fun β _ ↦ ?_
  rw [scaledBottomRes_apply, partial4Z_potentialTrunc_seven hf hF,
    partial4X_potentialTrunc_seven hf hF, partial4Y_potentialTrunc_seven hf hF,
    case3BottomF_eq hf hh, case3BottomF2_eq hf hh, case3BottomF3_eq hF hh]
  dsimp only [Pz, Px, Py]; ring

/-- Choosing `F = case3BottomF β D f h` satisfies the bottom boundary condition `` on
`potentialTrunc 7` up to `O(β ^ 4)` on `𝓝[>] (0 : ℝ)`. -/
theorem scaledBottomRes_case3BottomF_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (G D x y t : ℝ) :
    (fun β ↦ scaledBottomRes β (G * β ^ 2) (D * β ^ 2)
        (potentialTrunc 7 β (G * β ^ 2) f (case3BottomF β D f h)) h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 4) := by
  have hUnit := isSmooth3_case3BottomFUnit hf hh D
  set U := case3BottomFUnit D f h
  have hf0 :
      (fun β ↦ scaledBottomRes β (G * β ^ 2) (D * β ^ 2)
          (potentialTrunc 7 β (G * β ^ 2) f (fun _ _ _ ↦ 0)) h x y t +
        case3BottomF β D f h x y t) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 4) := by
    have h1 := (scaledBottomRes_potentialTrunc_seven_isBigO_case3
      hf (IsSmooth3.const 0) hh G D x y t).trans
      (isBigO_pow_of_le (by omega) : (fun β : ℝ ↦ β ^ 6) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 4))
    have hrem2 : (fun β ↦ case3BottomF2 β D G f h x y t) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 4) :=
      isBigO_pow_nhdsGT_of_eq_mul
        (Q := fun _ ↦ D * G * partialY (fun x' y' t' ↦ h x' y' * partialY f x' y' t') x y t)
        continuousAt_const fun β _ ↦ by rw [case3BottomF2_apply]; ring
    refine (h1.sub hrem2).congr' (Eventually.of_forall fun β ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [case3BottomF3_apply]
    simp only [mul_zero, partialX_const_apply]; ring
  have hU0 :
      (fun β ↦ scaledBottomRes β (G * β ^ 2) (D * β ^ 2)
          (potentialTrunc 7 β (G * β ^ 2) (fun _ _ _ ↦ 0) U) h x y t -
        U x y t) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 4) := by
    have h1 := (scaledBottomRes_potentialTrunc_seven_isBigO_case3
      (IsSmooth3.const 0) hUnit hh G D x y t).trans
      (isBigO_pow_of_le (by omega) : (fun β : ℝ ↦ β ^ 6) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 4))
    have hrem3 : (fun β ↦ case3BottomF3 β D U h x y t) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 4) :=
      isBigO_pow_nhdsGT_of_eq_mul
        (Q := fun β ↦ (1 / 2) * β * D ^ 2 *
          partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX U x' y' t') x y t)
        (by fun_prop) fun β _ ↦ by rw [case3BottomF3_apply]; ring
    refine (h1.sub hrem3).congr' (Eventually.of_forall fun β ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [case3BottomF_apply, case3BottomF2_apply]
    simp only [mul_zero, partialX_const_apply, partialY_const_apply]; ring
  have h3_one : (fun β : ℝ ↦ β ^ 3) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_const_of_continuousAt (continuous_pow 3).continuousAt
  have hU3 :
      (fun β ↦ β ^ 3 * (scaledBottomRes β (G * β ^ 2) (D * β ^ 2)
          (potentialTrunc 7 β (G * β ^ 2) (fun _ _ _ ↦ 0) U) h x y t - U x y t))
        =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 4) :=
    (h3_one.mul hU0).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ one_mul _)
  refine (hf0.add hU3).congr' (Eventually.of_forall fun β ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hFu : case3BottomF β D f h = fun x' y' t' ↦ β ^ 3 * U x' y' t' :=
    case3BottomF_eq_pow_mul β D f h
  rw [scaledBottomRes_apply, scaledBottomRes_apply, scaledBottomRes_apply,
    partial4Z_potentialTrunc_seven hf (hf.case3BottomF hh β D),
    partial4X_potentialTrunc_seven hf (hf.case3BottomF hh β D),
    partial4Y_potentialTrunc_seven hf (hf.case3BottomF hh β D),
    partial4Z_potentialTrunc_seven hf (IsSmooth3.const 0),
    partial4X_potentialTrunc_seven hf (IsSmooth3.const 0),
    partial4Y_potentialTrunc_seven hf (IsSmooth3.const 0),
    partial4Z_potentialTrunc_seven (IsSmooth3.const 0) hUnit,
    partial4X_potentialTrunc_seven (IsSmooth3.const 0) hUnit,
    partial4Y_potentialTrunc_seven (IsSmooth3.const 0) hUnit, hFu]
  simp only [partialX_const_mul, partialY_const_mul, deriv3_const_mul, deriv3_zero,
    partialX_const_apply, partialY_const_apply]
  dsimp only [U, case3BottomFUnit]; ring

/-- Smooth counterexample for `` (Section 5, line 397): on `f = 0`,
`F(x, y, t) = x ^ 2`, and `h(x, y) = 1` at `(0, 0, 0)` with `0 < D` and `D ≠ 1`, neither the
verbatim printed residual `case3BottomPaperRes` (carrying `-(1 / 2) * β ^ 5 * D * (h ^ 2 * F_x)_x`)
nor the sign-corrected single-`D` expression (omitting the second factor `D`) matches
`scaledBottomRes` up to `O(β ^ 6)` on `𝓝[>] (0 : ℝ)`. -/
theorem r9c5_d_sq_counterexample {D : ℝ} (hD : 0 < D) (hD1 : D ≠ 1) (G : ℝ) :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let F : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ x ^ 2
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    IsSmooth3 f ∧ IsSmooth3 F ∧ IsSmooth2 h ∧
      ¬ (fun β ↦ scaledBottomRes β (G * β ^ 2) (D * β ^ 2)
            (potentialTrunc 7 β (G * β ^ 2) f F) h 0 0 0 -
          case3BottomPaperRes β D G f F h 0 0 0)
        =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 6) ∧
      ¬ (fun β ↦ scaledBottomRes β (G * β ^ 2) (D * β ^ 2)
            (potentialTrunc 7 β (G * β ^ 2) f F) h 0 0 0 -
          (F 0 0 0 - case3BottomF β D f h 0 0 0 - case3BottomF2 β D G f h 0 0 0 -
            (1 / 2) * β ^ 5 * D *
              partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') 0 0 0))
        =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 6) := by
  dsimp only
  set f : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  set F : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ x ^ 2
  set h : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hf : IsSmooth3 f := IsSmooth3.const 0
  have hF : IsSmooth3 F := isSmooth3_coordX.pow 2
  have hh : IsSmooth2 h := IsSmooth2.const 1
  have hFx2 : partialX (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') 0 0 0 = 2 := by
    have heq : (fun x' y' t' ↦ h x' y' ^ 2 * partialX F x' y' t') = partialX F := by
      ext x' y' t'; simp [h]
    rw [heq, ← deriv3_two_zero_zero, deriv3_coordX_pow_self 2]; norm_num
  have hrem := scaledBottomRes_potentialTrunc_seven_isBigO_case3 hf hF hh G D 0 0 0
  refine ⟨hf, hF, hh, ?_, ?_⟩
  · refine not_isBigO_pow_nhdsGT_of_eq_add_bigO (c := -D * (D + 1)) (m := 5) (n := 6)
      (by nlinarith) (by omega) ?_
    refine hrem.congr' (Eventually.of_forall fun β ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [case3BottomPaperRes_apply, case3BottomF3_apply, hFx2]; ring
  · refine not_isBigO_pow_nhdsGT_of_eq_add_bigO (c := D * (1 - D)) (m := 5) (n := 6)
      (mul_ne_zero hD.ne' (sub_ne_zero.mpr hD1.symm)) (by omega) ?_
    refine hrem.congr' (Eventually.of_forall fun β ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [case3BottomF3_apply, hFx2]; ring

/-! ### Second-Order Boussinesq Equations `` and `` ($\tau = 0$) -/

/-- Second-order (2+1)-dimensional kinematic Boussinesq residual `` in Case 3
(with corrected $+\frac{1}{120}\beta^2 f_{6x}$ sixth-order dispersion sign). -/
noncomputable def case3Boussinesq1Res
    (α β γ δ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialT η x y t + deriv3 2 0 0 f x y t - (1 / 6) * β * deriv3 4 0 0 f x y t +
    (γ / β) * deriv3 0 2 0 f x y t +
    α * partialX (fun x' y' t' ↦ η x' y' t' * partialX f x' y' t') x y t +
    (1 / 120) * β ^ 2 * deriv3 6 0 0 f x y t -
    (1 / 3) * γ * deriv3 2 2 0 f x y t -
    δ * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t

theorem case3Boussinesq1Res_def
    (α β γ δ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case3Boussinesq1Res α β γ δ f η h = fun x y t ↦
      partialT η x y t + deriv3 2 0 0 f x y t - (1 / 6) * β * deriv3 4 0 0 f x y t +
        (γ / β) * deriv3 0 2 0 f x y t +
        α * partialX (fun x' y' t' ↦ η x' y' t' * partialX f x' y' t') x y t +
        (1 / 120) * β ^ 2 * deriv3 6 0 0 f x y t -
        (1 / 3) * γ * deriv3 2 2 0 f x y t -
        δ * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t := rfl

@[simp, grind =] theorem case3Boussinesq1Res_apply
    (α β γ δ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case3Boussinesq1Res α β γ δ f η h x y t =
      partialT η x y t + deriv3 2 0 0 f x y t - (1 / 6) * β * deriv3 4 0 0 f x y t +
        (γ / β) * deriv3 0 2 0 f x y t +
        α * partialX (fun x' y' t' ↦ η x' y' t' * partialX f x' y' t') x y t +
        (1 / 120) * β ^ 2 * deriv3 6 0 0 f x y t -
        (1 / 3) * γ * deriv3 2 2 0 f x y t -
        δ * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t := rfl

/-- Printed (2+1)-dimensional kinematic Boussinesq residual `` (Section 5, line 402),
carrying $-\frac{1}{120} \beta^2 f_{6x}$ instead of $+\frac{1}{120} \beta^2 f_{6x}$. -/
noncomputable def case3Boussinesq1PaperRes
    (α β γ δ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialT η x y t + deriv3 2 0 0 f x y t - (1 / 6) * β * deriv3 4 0 0 f x y t +
    (γ / β) * deriv3 0 2 0 f x y t +
    α * partialX (fun x' y' t' ↦ η x' y' t' * partialX f x' y' t') x y t -
    (1 / 120) * β ^ 2 * deriv3 6 0 0 f x y t -
    (1 / 3) * γ * deriv3 2 2 0 f x y t -
    δ * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t

theorem case3Boussinesq1PaperRes_def
    (α β γ δ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case3Boussinesq1PaperRes α β γ δ f η h = fun x y t ↦
      partialT η x y t + deriv3 2 0 0 f x y t - (1 / 6) * β * deriv3 4 0 0 f x y t +
        (γ / β) * deriv3 0 2 0 f x y t +
        α * partialX (fun x' y' t' ↦ η x' y' t' * partialX f x' y' t') x y t -
        (1 / 120) * β ^ 2 * deriv3 6 0 0 f x y t -
        (1 / 3) * γ * deriv3 2 2 0 f x y t -
        δ * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t := rfl

@[simp, grind =] theorem case3Boussinesq1PaperRes_apply
    (α β γ δ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case3Boussinesq1PaperRes α β γ δ f η h x y t =
      partialT η x y t + deriv3 2 0 0 f x y t - (1 / 6) * β * deriv3 4 0 0 f x y t +
        (γ / β) * deriv3 0 2 0 f x y t +
        α * partialX (fun x' y' t' ↦ η x' y' t' * partialX f x' y' t') x y t -
        (1 / 120) * β ^ 2 * deriv3 6 0 0 f x y t -
        (1 / 3) * γ * deriv3 2 2 0 f x y t -
        δ * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t := rfl

/-- Second-order (2+1)-dimensional dynamic Boussinesq residual `` in Case 3
($\tau = 0$). -/
noncomputable def case3Boussinesq2Res
    (α β γ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  η x y t + partialT f x y t - (1 / 2) * β * deriv3 2 0 1 f x y t +
    (1 / 2) * α * partialX f x y t ^ 2 + (1 / 24) * β ^ 2 * deriv3 4 0 1 f x y t -
    (1 / 2) * γ * deriv3 0 2 1 f x y t

theorem case3Boussinesq2Res_def (α β γ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) :
    case3Boussinesq2Res α β γ f η = fun x y t ↦
      η x y t + partialT f x y t - (1 / 2) * β * deriv3 2 0 1 f x y t +
        (1 / 2) * α * partialX f x y t ^ 2 + (1 / 24) * β ^ 2 * deriv3 4 0 1 f x y t -
        (1 / 2) * γ * deriv3 0 2 1 f x y t := rfl

@[simp, grind =] theorem case3Boussinesq2Res_apply
    (α β γ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case3Boussinesq2Res α β γ f η x y t =
      η x y t + partialT f x y t - (1 / 2) * β * deriv3 2 0 1 f x y t +
        (1 / 2) * α * partialX f x y t ^ 2 + (1 / 24) * β ^ 2 * deriv3 4 0 1 f x y t -
        (1 / 2) * γ * deriv3 0 2 1 f x y t := rfl

private lemma partial4X_case3_surface_sub_isBigO
    {f η : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (A G D x y t : ℝ) :
    (fun β ↦ partial4X (potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h))
        x y (1 + (A * β ^ 2) * η x y t) t - partialX f x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 1) := by
  have hUnit := isSmooth3_case3BottomFUnit hf hh D
  set U := case3BottomFUnit D f h
  set z : ℝ → ℝ := fun β ↦ 1 + A * β ^ 2 * η x y t
  set Qx : ℝ → ℝ := fun β ↦
    -(1 / 2) * z β ^ 2 * (deriv3 3 0 0 f x y t + G * β * deriv3 1 2 0 f x y t) +
    (1 / 24) * z β ^ 4 * β *
      (deriv3 5 0 0 f x y t + 2 * G * β * deriv3 3 2 0 f x y t +
        G ^ 2 * β ^ 2 * deriv3 1 4 0 f x y t) -
    (1 / 720) * z β ^ 6 * β ^ 2 *
      (deriv3 7 0 0 f x y t + 3 * G * β * deriv3 5 2 0 f x y t +
        3 * G ^ 2 * β ^ 2 * deriv3 3 4 0 f x y t + G ^ 3 * β ^ 3 * deriv3 1 6 0 f x y t) +
    z β * β ^ 2 * partialX U x y t -
    (1 / 6) * z β ^ 3 * β ^ 3 * (deriv3 3 0 0 U x y t + G * β * deriv3 1 2 0 U x y t) +
    (1 / 120) * z β ^ 5 * β ^ 4 *
      (deriv3 5 0 0 U x y t + 2 * G * β * deriv3 3 2 0 U x y t +
        G ^ 2 * β ^ 2 * deriv3 1 4 0 U x y t)
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := Qx) (by fun_prop) fun β _ ↦ ?_
  rw [partial4X_potentialTrunc_six hf (hf.case3BottomF hh β D), case3BottomF_eq_pow_mul β D f h]
  simp only [partialX_const_mul, deriv3_const_mul]
  dsimp only [Qx, z, U]; ring

private lemma partial4Y_case3_surface_isBigO
    {f η : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (A G D x y t : ℝ) :
    (fun β ↦ partial4Y (potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h))
        x y (1 + (A * β ^ 2) * η x y t) t)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hUnit := isSmooth3_case3BottomFUnit hf hh D
  set U := case3BottomFUnit D f h
  set z : ℝ → ℝ := fun β ↦ 1 + A * β ^ 2 * η x y t
  refine isBigO_const_of_continuousAt ?_
  have heq :
      (fun β ↦ partial4Y (potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h))
        x y (1 + (A * β ^ 2) * η x y t) t) =
      (fun β ↦ partialY f x y t -
        (1 / 2) * z β ^ 2 * (β * deriv3 2 1 0 f x y t + G * β ^ 2 * deriv3 0 3 0 f x y t) +
        (1 / 24) * z β ^ 4 *
          (β ^ 2 * deriv3 4 1 0 f x y t + 2 * β * (G * β ^ 2) * deriv3 2 3 0 f x y t +
            (G * β ^ 2) ^ 2 * deriv3 0 5 0 f x y t) -
        (1 / 720) * z β ^ 6 *
          (β ^ 3 * deriv3 6 1 0 f x y t + 3 * β ^ 2 * (G * β ^ 2) * deriv3 4 3 0 f x y t +
            3 * β * (G * β ^ 2) ^ 2 * deriv3 2 5 0 f x y t +
            (G * β ^ 2) ^ 3 * deriv3 0 7 0 f x y t) +
        z β * (β ^ 3 * partialY U x y t) -
        (1 / 6) * z β ^ 3 *
          (β * (β ^ 3 * deriv3 2 1 0 U x y t) + G * β ^ 2 * (β ^ 3 * deriv3 0 3 0 U x y t)) +
        (1 / 120) * z β ^ 5 *
          (β ^ 2 * (β ^ 3 * deriv3 4 1 0 U x y t) +
            2 * β * (G * β ^ 2) * (β ^ 3 * deriv3 2 3 0 U x y t) +
            (G * β ^ 2) ^ 2 * (β ^ 3 * deriv3 0 5 0 U x y t))) := by
    ext β
    rw [partial4Y_potentialTrunc_six hf (hf.case3BottomF hh β D), case3BottomF_eq_pow_mul β D f h]
    simp only [partialY_const_mul, deriv3_const_mul]; dsimp only [z, U]
  rw [heq]; fun_prop

private lemma partial4Z_case3_surface_isBigO
    {f η : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h)
    (A G D x y t : ℝ) :
    (fun β ↦ partial4Z (potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h))
        x y (1 + (A * β ^ 2) * η x y t) t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 1) := by
  have hUnit := isSmooth3_case3BottomFUnit hf hh D
  set U := case3BottomFUnit D f h
  set z : ℝ → ℝ := fun β ↦ 1 + A * β ^ 2 * η x y t
  set Qz : ℝ → ℝ := fun β ↦
    β ^ 2 * U x y t - z β * (deriv3 2 0 0 f x y t + G * β * deriv3 0 2 0 f x y t) -
    (1 / 2) * z β ^ 2 * β ^ 3 * (deriv3 2 0 0 U x y t + G * β * deriv3 0 2 0 U x y t) +
    (1 / 6) * z β ^ 3 * β *
      (deriv3 4 0 0 f x y t + 2 * G * β * deriv3 2 2 0 f x y t +
        G ^ 2 * β ^ 2 * deriv3 0 4 0 f x y t) +
    (1 / 24) * z β ^ 4 * β ^ 4 *
      (deriv3 4 0 0 U x y t + 2 * G * β * deriv3 2 2 0 U x y t +
        G ^ 2 * β ^ 2 * deriv3 0 4 0 U x y t) -
    (1 / 120) * z β ^ 5 * β ^ 2 *
      (deriv3 6 0 0 f x y t + 3 * G * β * deriv3 4 2 0 f x y t +
        3 * G ^ 2 * β ^ 2 * deriv3 2 4 0 f x y t + G ^ 3 * β ^ 3 * deriv3 0 6 0 f x y t)
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := Qz) (by fun_prop) fun β _ ↦ ?_
  rw [partial4Z_potentialTrunc_six hf (hf.case3BottomF hh β D), case3BottomF_eq_pow_mul β D f h]
  simp only [deriv3_const_mul]; dsimp only [Qz, z, U]; ring

/-- Asymptotic derivation of `case3Boussinesq1Res` (``) from the dimensionless
kinematic boundary condition `scaledKinematicRes` (``) on
`potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h)` up to `O(β ^ 3)` on `𝓝[>] (0 : ℝ)`. -/
theorem scaledKinematicRes_case3_isBigO
    {f η : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hη : IsSmooth3 η)
    {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (A G D x y t : ℝ) :
    (fun β ↦ scaledKinematicRes (A * β ^ 2) β (G * β ^ 2)
        (potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h)) η x y t -
      case3Boussinesq1Res (A * β ^ 2) β (G * β ^ 2) (D * β ^ 2) f η h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
  have hUnit := isSmooth3_case3BottomFUnit hf hh D
  set U := case3BottomFUnit D f h
  set z : ℝ → ℝ := fun β ↦ 1 + A * β ^ 2 * η x y t
  set Z₃ : ℝ → ℝ := fun β ↦
    3 * A * η x y t + 3 * A ^ 2 * β ^ 2 * η x y t ^ 2 + A ^ 3 * β ^ 4 * η x y t ^ 3
  set Z₅ : ℝ → ℝ := fun β ↦
    5 * A * η x y t + 10 * A ^ 2 * β ^ 2 * η x y t ^ 2 + 10 * A ^ 3 * β ^ 4 * η x y t ^ 3 +
    5 * A ^ 4 * β ^ 6 * η x y t ^ 4 + A ^ 5 * β ^ 8 * η x y t ^ 5
  set Qz : ℝ → ℝ := fun β ↦
    A * G * η x y t * deriv3 0 2 0 f x y t +
    (1 / 2) * z β ^ 2 * (deriv3 2 0 0 U x y t + G * β * deriv3 0 2 0 U x y t) -
    (1 / 6) * (G ^ 2 * deriv3 0 4 0 f x y t +
      Z₃ β * (deriv3 4 0 0 f x y t + 2 * G * β * deriv3 2 2 0 f x y t +
        G ^ 2 * β ^ 2 * deriv3 0 4 0 f x y t)) -
    (1 / 24) * z β ^ 4 * β *
      (deriv3 4 0 0 U x y t + 2 * G * β * deriv3 2 2 0 U x y t +
        G ^ 2 * β ^ 2 * deriv3 0 4 0 U x y t) +
    (1 / 120) * (3 * G * deriv3 4 2 0 f x y t + 3 * G ^ 2 * β * deriv3 2 4 0 f x y t +
      G ^ 3 * β ^ 2 * deriv3 0 6 0 f x y t +
      β * Z₅ β * (deriv3 6 0 0 f x y t + 3 * G * β * deriv3 4 2 0 f x y t +
        3 * G ^ 2 * β ^ 2 * deriv3 2 4 0 f x y t + G ^ 3 * β ^ 3 * deriv3 0 6 0 f x y t))
  have h1 :
      (fun β ↦ (A * β ^ 2) * partialX η x y t *
        (partial4X (potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h))
          x y (1 + (A * β ^ 2) * η x y t) t - partialX f x y t))
        =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
    have hb2 : (fun β : ℝ ↦ A * β ^ 2) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) :=
      isBigO_pow_nhdsGT_of_eq_mul (Q := fun _ ↦ A) continuousAt_const fun _ _ ↦ by ring
    exact (isBigO_mul_pow_of_isBigO (hb2.const_mul_left (partialX η x y t))
      (partial4X_case3_surface_sub_isBigO (η := η) hf hh A G D x y t)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  have h2 :
      (fun β ↦ (A * β ^ 2) * ((G * β ^ 2) / β) * partialY η x y t *
        partial4Y (potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h))
          x y (1 + (A * β ^ 2) * η x y t) t)
        =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
    have hb3 : (fun β : ℝ ↦ (A * β ^ 2) * ((G * β ^ 2) / β) * partialY η x y t)
        =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) :=
      isBigO_pow_nhdsGT_of_eq_mul (Q := fun _ ↦ A * G * partialY η x y t) continuousAt_const
        fun β hβ ↦ by field_simp [hβ.ne']
    exact (hb3.mul (partial4Y_case3_surface_isBigO (η := η) hf hh A G D x y t)).congr'
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)
  have h3 :
      (fun β ↦ -(1 / β) * partial4Z (potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h))
          x y (1 + (A * β ^ 2) * η x y t) t -
        (deriv3 2 0 0 f x y t - (1 / 6) * β * deriv3 4 0 0 f x y t +
          (G * β ^ 2 / β) * deriv3 0 2 0 f x y t +
          (A * β ^ 2) * η x y t * deriv3 2 0 0 f x y t +
          (1 / 120) * β ^ 2 * deriv3 6 0 0 f x y t -
          (1 / 3) * (G * β ^ 2) * deriv3 2 2 0 f x y t -
          (D * β ^ 2) * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t))
        =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
    refine isBigO_pow_nhdsGT_of_eq_mul (Q := Qz) (by fun_prop) fun β hβ ↦ ?_
    have hβ0 : β ≠ 0 := hβ.ne'
    rw [partial4Z_potentialTrunc_six hf (hf.case3BottomF hh β D), case3BottomF_eq_pow_mul β D f h]
    simp only [deriv3_const_mul]
    dsimp only [Qz, Z₃, Z₅, z, U, case3BottomFUnit]; field_simp [hβ0]; ring
  refine ((h1.add h2).add h3).congr' (Eventually.of_forall fun β ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [scaledKinematicRes_apply, case3Boussinesq1Res_apply,
    partialX_mul_apply hη hf.partialX, ← deriv3_two_zero_zero]
  ring

/-- Asymptotic derivation of `case3Boussinesq2Res` (``) from the dimensionless dynamic
boundary condition `scaledDynamicRes` (`` with `τ = 0`) on
`potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h)` up to `O(β ^ 3)` on `𝓝[>] (0 : ℝ)`. -/
theorem scaledDynamicRes_zeroST_case3_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (η : ℝ → ℝ → ℝ → ℝ)
    {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (A G D x y t : ℝ) :
    (fun β ↦ scaledDynamicRes (A * β ^ 2) β (G * β ^ 2) 0
        (potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h)) η x y t -
      case3Boussinesq2Res (A * β ^ 2) β (G * β ^ 2) f η x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
  have hUnit := isSmooth3_case3BottomFUnit hf hh D
  set U := case3BottomFUnit D f h
  set z : ℝ → ℝ := fun β ↦ 1 + A * β ^ 2 * η x y t
  set Z₂ : ℝ → ℝ := fun β ↦ 2 * A * η x y t + A ^ 2 * β ^ 2 * η x y t ^ 2
  set Qt : ℝ → ℝ := fun β ↦
    -(1 / 2) * Z₂ β * (deriv3 2 0 1 f x y t + G * β * deriv3 0 2 1 f x y t) +
    (1 / 24) * z β ^ 4 * (2 * G * deriv3 2 2 1 f x y t + G ^ 2 * β * deriv3 0 4 1 f x y t) +
    (1 / 24) * (4 * A * β * η x y t + 6 * A ^ 2 * β ^ 3 * η x y t ^ 2 +
      4 * A ^ 3 * β ^ 5 * η x y t ^ 3 + A ^ 4 * β ^ 7 * η x y t ^ 4) *
      deriv3 4 0 1 f x y t -
    (1 / 720) * z β ^ 6 *
      (deriv3 6 0 1 f x y t + 3 * G * β * deriv3 4 2 1 f x y t +
        3 * G ^ 2 * β ^ 2 * deriv3 2 4 1 f x y t + G ^ 3 * β ^ 3 * deriv3 0 6 1 f x y t) +
    z β * partialT U x y t -
    (1 / 6) * z β ^ 3 * β * (deriv3 2 0 1 U x y t + G * β * deriv3 0 2 1 U x y t) +
    (1 / 120) * z β ^ 5 * β ^ 2 *
      (deriv3 4 0 1 U x y t + 2 * G * β * deriv3 2 2 1 U x y t +
        G ^ 2 * β ^ 2 * deriv3 0 4 1 U x y t)
  have ht :
      (fun β ↦ partial4T (potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h))
          x y (1 + (A * β ^ 2) * η x y t) t -
        (partialT f x y t - (1 / 2) * β * deriv3 2 0 1 f x y t +
          (1 / 24) * β ^ 2 * deriv3 4 0 1 f x y t -
          (1 / 2) * (G * β ^ 2) * deriv3 0 2 1 f x y t))
        =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
    refine isBigO_pow_nhdsGT_of_eq_mul (Q := Qt) (by fun_prop) fun β _ ↦ ?_
    rw [partial4T_potentialTrunc_six hf (hf.case3BottomF hh β D), case3BottomF_eq_pow_mul β D f h]
    simp only [partialT_const_mul, deriv3_const_mul]
    dsimp only [Qt, Z₂, z, U]; ring
  set dx : ℝ → ℝ := fun β ↦
    partial4X (potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h))
      x y (1 + (A * β ^ 2) * η x y t) t - partialX f x y t
  have hdx : dx =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 1) :=
    partial4X_case3_surface_sub_isBigO (η := η) hf hh A G D x y t
  have hx :
      (fun β ↦ (1 / 2) * (A * β ^ 2) *
        (partial4X (potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h))
          x y (1 + (A * β ^ 2) * η x y t) t ^ 2 - partialX f x y t ^ 2))
        =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
    have hb2 : (fun β : ℝ ↦ (1 / 2) * (A * β ^ 2)) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) :=
      isBigO_pow_nhdsGT_of_eq_mul (Q := fun _ ↦ (1 / 2) * A) continuousAt_const fun _ _ ↦ by ring
    have hsum :
        (fun β ↦ dx β * (2 * partialX f x y t + dx β)) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 1) := by
      have hconst : (fun _ : ℝ ↦ 2 * partialX f x y t) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
        isBigO_const_of_continuousAt continuousAt_const
      have hdx1 : dx =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
        (hdx.trans (isBigO_pow_of_le (by omega : 0 ≤ 1))).congr'
          EventuallyEq.rfl (Eventually.of_forall fun _ ↦ pow_zero _)
      exact (hdx.mul (hconst.add hdx1)).congr'
        EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)
    exact (isBigO_mul_pow_of_isBigO hb2 hsum).congr'
      (Eventually.of_forall fun β ↦ by dsimp only [dx]; ring) EventuallyEq.rfl
  have hy :
      (fun β ↦ (1 / 2) * (A * β ^ 2) * ((G * β ^ 2) / β) *
        partial4Y (potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h))
          x y (1 + (A * β ^ 2) * η x y t) t ^ 2)
        =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
    have hb3 : (fun β : ℝ ↦ (1 / 2) * (A * β ^ 2) * ((G * β ^ 2) / β))
        =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) :=
      isBigO_pow_nhdsGT_of_eq_mul (Q := fun _ ↦ (1 / 2) * A * G) continuousAt_const
        fun β hβ ↦ by field_simp [hβ.ne']
    have hy1 := partial4Y_case3_surface_isBigO (η := η) hf hh A G D x y t
    exact (hb3.mul (hy1.mul hy1)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring)
      (Eventually.of_forall fun _ ↦ by ring)
  have hz :
      (fun β ↦ (1 / 2) * (A * β ^ 2) * (1 / β) *
        partial4Z (potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h))
          x y (1 + (A * β ^ 2) * η x y t) t ^ 2)
        =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
    have hb1 : (fun β : ℝ ↦ (1 / 2) * (A * β ^ 2) * (1 / β))
        =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 1) :=
      isBigO_pow_nhdsGT_of_eq_mul (Q := fun _ ↦ (1 / 2) * A) continuousAt_const
        fun β hβ ↦ by field_simp [hβ.ne']
    have hz1 := partial4Z_case3_surface_isBigO (η := η) hf hh A G D x y t
    have hz2 : (fun β ↦ partial4Z (potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h))
          x y (1 + (A * β ^ 2) * η x y t) t ^ 2)
        =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) :=
      (isBigO_mul_pow_of_isBigO hz1 hz1).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
    exact isBigO_mul_pow_of_isBigO hb1 hz2
  refine (((ht.add hx).add hy).add hz).congr' (Eventually.of_forall fun β ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [scaledDynamicRes_apply, scaledSurfaceTensionExact_apply, case3Boussinesq2Res_apply]
  ring

/-! ### Elimination of $\eta$ and Single Wave Equation `` -/

/-- Free-surface profile $\eta$ determined in terms of the auxiliary potential function $f$ from
``. -/
noncomputable def case3SurfaceFromF
    (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  -(partialT f x y t - (1 / 2) * β * deriv3 2 0 1 f x y t +
    (1 / 2) * α * partialX f x y t ^ 2 + (1 / 24) * β ^ 2 * deriv3 4 0 1 f x y t -
    (1 / 2) * γ * deriv3 0 2 1 f x y t)

theorem case3SurfaceFromF_def (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    case3SurfaceFromF α β γ f = fun x y t ↦
      -(partialT f x y t - (1 / 2) * β * deriv3 2 0 1 f x y t +
        (1 / 2) * α * partialX f x y t ^ 2 + (1 / 24) * β ^ 2 * deriv3 4 0 1 f x y t -
        (1 / 2) * γ * deriv3 0 2 1 f x y t) := rfl

@[simp, grind =] theorem case3SurfaceFromF_apply
    (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case3SurfaceFromF α β γ f x y t =
      -(partialT f x y t - (1 / 2) * β * deriv3 2 0 1 f x y t +
        (1 / 2) * α * partialX f x y t ^ 2 + (1 / 24) * β ^ 2 * deriv3 4 0 1 f x y t -
        (1 / 2) * γ * deriv3 0 2 1 f x y t) := rfl

/-- Smoothness closure of `case3SurfaceFromF`. -/
theorem IsSmooth3.case3SurfaceFromF
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (α β γ : ℝ) :
    IsSmooth3 (case3SurfaceFromF α β γ f) := by
  rw [case3SurfaceFromF_def]
  exact ((((hf.partialT.sub ((hf.deriv3 2 0 1).const_mul ((1 / 2) * β))).add
    ((hf.partialX.pow 2).const_mul ((1 / 2) * α))).add
    ((hf.deriv3 4 0 1).const_mul ((1 / 24) * β ^ 2))).sub
    ((hf.deriv3 0 2 1).const_mul ((1 / 2) * γ))).neg

/-- Substituting `η = case3SurfaceFromF α β γ f` solves `case3Boussinesq2Res` (``)
identically. -/
theorem case3Boussinesq2Res_case3SurfaceFromF
    (α β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case3Boussinesq2Res α β γ f (case3SurfaceFromF α β γ f) x y t = 0 := by
  rw [case3Boussinesq2Res_apply, case3SurfaceFromF_apply]; ring

/-- Second-order (2+1)-dimensional nonlinear wave equation residual `` for the
auxiliary function $f$ in Case 3 (with corrected $-\frac{1}{120}\beta^2 f_{6x}$ inside
$-\beta^2(\cdots)$, i.e., $+\frac{1}{120}\beta^2 f_{6x}$). -/
noncomputable def case3WaveEqRes
    (α β γ δ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv3 2 0 0 f x y t - deriv3 0 0 2 f x y t + (γ / β) * deriv3 0 2 0 f x y t +
    β * ((1 / 2) * deriv3 2 0 2 f x y t - (1 / 6) * deriv3 4 0 0 f x y t) -
    β ^ 2 * ((1 / 24) * deriv3 4 0 2 f x y t - (1 / 120) * deriv3 6 0 0 f x y t) +
    γ * (-(1 / 3) * deriv3 2 2 0 f x y t + (1 / 2) * deriv3 0 2 2 f x y t) -
    α * (2 * partialX f x y t * deriv3 1 0 1 f x y t +
      partialT f x y t * deriv3 2 0 0 f x y t) -
    δ * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t

theorem case3WaveEqRes_def
    (α β γ δ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case3WaveEqRes α β γ δ f h = fun x y t ↦
      deriv3 2 0 0 f x y t - deriv3 0 0 2 f x y t + (γ / β) * deriv3 0 2 0 f x y t +
        β * ((1 / 2) * deriv3 2 0 2 f x y t - (1 / 6) * deriv3 4 0 0 f x y t) -
        β ^ 2 * ((1 / 24) * deriv3 4 0 2 f x y t - (1 / 120) * deriv3 6 0 0 f x y t) +
        γ * (-(1 / 3) * deriv3 2 2 0 f x y t + (1 / 2) * deriv3 0 2 2 f x y t) -
        α * (2 * partialX f x y t * deriv3 1 0 1 f x y t +
          partialT f x y t * deriv3 2 0 0 f x y t) -
        δ * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t := rfl

@[simp, grind =] theorem case3WaveEqRes_apply
    (α β γ δ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case3WaveEqRes α β γ δ f h x y t =
      deriv3 2 0 0 f x y t - deriv3 0 0 2 f x y t + (γ / β) * deriv3 0 2 0 f x y t +
        β * ((1 / 2) * deriv3 2 0 2 f x y t - (1 / 6) * deriv3 4 0 0 f x y t) -
        β ^ 2 * ((1 / 24) * deriv3 4 0 2 f x y t - (1 / 120) * deriv3 6 0 0 f x y t) +
        γ * (-(1 / 3) * deriv3 2 2 0 f x y t + (1 / 2) * deriv3 0 2 2 f x y t) -
        α * (2 * partialX f x y t * deriv3 1 0 1 f x y t +
          partialT f x y t * deriv3 2 0 0 f x y t) -
        δ * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t := rfl

/-- Printed nonlinear wave equation residual `` (Section 5, lines 412–414), carrying
$-\beta^2(\frac{1}{24} f_{4x2t} + \frac{1}{120} f_{6x})$ instead of
$-\beta^2(\frac{1}{24} f_{4x2t} - \frac{1}{120} f_{6x})$. -/
noncomputable def case3WaveEqPaperRes
    (α β γ δ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv3 2 0 0 f x y t - deriv3 0 0 2 f x y t + (γ / β) * deriv3 0 2 0 f x y t +
    β * ((1 / 2) * deriv3 2 0 2 f x y t - (1 / 6) * deriv3 4 0 0 f x y t) -
    β ^ 2 * ((1 / 24) * deriv3 4 0 2 f x y t + (1 / 120) * deriv3 6 0 0 f x y t) +
    γ * (-(1 / 3) * deriv3 2 2 0 f x y t + (1 / 2) * deriv3 0 2 2 f x y t) -
    α * (2 * partialX f x y t * deriv3 1 0 1 f x y t +
      partialT f x y t * deriv3 2 0 0 f x y t) -
    δ * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t

theorem case3WaveEqPaperRes_def
    (α β γ δ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    case3WaveEqPaperRes α β γ δ f h = fun x y t ↦
      deriv3 2 0 0 f x y t - deriv3 0 0 2 f x y t + (γ / β) * deriv3 0 2 0 f x y t +
        β * ((1 / 2) * deriv3 2 0 2 f x y t - (1 / 6) * deriv3 4 0 0 f x y t) -
        β ^ 2 * ((1 / 24) * deriv3 4 0 2 f x y t + (1 / 120) * deriv3 6 0 0 f x y t) +
        γ * (-(1 / 3) * deriv3 2 2 0 f x y t + (1 / 2) * deriv3 0 2 2 f x y t) -
        α * (2 * partialX f x y t * deriv3 1 0 1 f x y t +
          partialT f x y t * deriv3 2 0 0 f x y t) -
        δ * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t := rfl

@[simp, grind =] theorem case3WaveEqPaperRes_apply
    (α β γ δ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case3WaveEqPaperRes α β γ δ f h x y t =
      deriv3 2 0 0 f x y t - deriv3 0 0 2 f x y t + (γ / β) * deriv3 0 2 0 f x y t +
        β * ((1 / 2) * deriv3 2 0 2 f x y t - (1 / 6) * deriv3 4 0 0 f x y t) -
        β ^ 2 * ((1 / 24) * deriv3 4 0 2 f x y t + (1 / 120) * deriv3 6 0 0 f x y t) +
        γ * (-(1 / 3) * deriv3 2 2 0 f x y t + (1 / 2) * deriv3 0 2 2 f x y t) -
        α * (2 * partialX f x y t * deriv3 1 0 1 f x y t +
          partialT f x y t * deriv3 2 0 0 f x y t) -
        δ * partialX (fun x' y' t' ↦ h x' y' * partialX f x' y' t') x y t := rfl

private lemma partialT_case3SurfaceFromF
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (α β γ x y t : ℝ) :
    partialT (case3SurfaceFromF α β γ f) x y t =
      -(deriv3 0 0 2 f x y t - (1 / 2) * β * deriv3 2 0 2 f x y t +
        α * partialX f x y t * deriv3 1 0 1 f x y t +
        (1 / 24) * β ^ 2 * deriv3 4 0 2 f x y t - (1 / 2) * γ * deriv3 0 2 2 f x y t) := by
  have h1 := hf.partialT; have h2 := (hf.deriv3 2 0 1).const_mul ((1 / 2) * β)
  have h3 := (hf.partialX.pow 2).const_mul ((1 / 2) * α)
  have h4 := (hf.deriv3 4 0 1).const_mul ((1 / 24) * β ^ 2)
  have h5 := (hf.deriv3 0 2 1).const_mul ((1 / 2) * γ)
  rw [case3SurfaceFromF_def, partialT_neg_apply,
    partialT_sub_apply (((h1.sub h2).add h3).add h4) h5,
    partialT_add_apply ((h1.sub h2).add h3) h4, partialT_add_apply (h1.sub h2) h3,
    partialT_sub_apply h1 h2, partialT_const_mul_apply, partialT_const_mul_apply,
    partialT_const_mul_apply, partialT_const_mul_apply, partialT_sq_apply hf.partialX,
    ← deriv3_zero_zero_one f, ← deriv3_one_zero_zero f,
    partialT_deriv3 hf 0 0 1, partialT_deriv3 hf 2 0 1, partialT_deriv3 hf 1 0 0,
    partialT_deriv3 hf 4 0 1, partialT_deriv3 hf 0 2 1, deriv3_one_zero_zero]
  ring

private lemma partialX_case3SurfaceFromF
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (α β γ x y t : ℝ) :
    partialX (case3SurfaceFromF α β γ f) x y t =
      -(deriv3 1 0 1 f x y t - (1 / 2) * β * deriv3 3 0 1 f x y t +
        α * partialX f x y t * deriv3 2 0 0 f x y t +
        (1 / 24) * β ^ 2 * deriv3 5 0 1 f x y t - (1 / 2) * γ * deriv3 1 2 1 f x y t) := by
  have hs1 := hf.partialT.sub ((hf.deriv3 2 0 1).const_mul ((1 / 2) * β))
  have hsq := (hf.partialX.pow 2).const_mul ((1 / 2) * α)
  have h41 := (hf.deriv3 4 0 1).const_mul ((1 / 24) * β ^ 2)
  rw [case3SurfaceFromF_def, partialX_neg_apply,
    partialX_sub_apply ((hs1.add hsq).add h41) ((hf.deriv3 0 2 1).const_mul ((1 / 2) * γ)),
    partialX_add_apply (hs1.add hsq) h41, partialX_add_apply hs1 hsq,
    partialX_sub_apply hf.partialT ((hf.deriv3 2 0 1).const_mul ((1 / 2) * β)),
    partialX_const_mul_apply, partialX_const_mul_apply, partialX_const_mul_apply,
    partialX_const_mul_apply, partialX_sq_apply hf.partialX,
    ← deriv3_zero_zero_one f, partialX_deriv3, partialX_deriv3, partialX_deriv3, partialX_deriv3,
    ← deriv3_two_zero_zero]
  ring

/-- Elimination theorem (``): substituting `η = case3SurfaceFromF` into
`case3Boussinesq1Res` yields `case3WaveEqRes α β γ δ f h x y t` up to `O(β ^ 3)` on
`𝓝[>] (0 : ℝ)`. -/
theorem case3Boussinesq1Res_case3SurfaceFromF_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (h : ℝ → ℝ → ℝ) (A G D x y t : ℝ) :
    (fun β ↦ case3Boussinesq1Res (A * β ^ 2) β (G * β ^ 2) (D * β ^ 2) f
        (case3SurfaceFromF (A * β ^ 2) β (G * β ^ 2) f) h x y t -
      case3WaveEqRes (A * β ^ 2) β (G * β ^ 2) (D * β ^ 2) f h x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
  set Q : ℝ → ℝ := fun β ↦
    A * (partialX f x y t * ((1 / 2) * deriv3 3 0 1 f x y t -
          A * β * partialX f x y t * deriv3 2 0 0 f x y t -
          (1 / 24) * β * deriv3 5 0 1 f x y t + (1 / 2) * G * β * deriv3 1 2 1 f x y t) +
        deriv3 2 0 0 f x y t * ((1 / 2) * deriv3 2 0 1 f x y t -
          (1 / 2) * A * β * partialX f x y t ^ 2 -
          (1 / 24) * β * deriv3 4 0 1 f x y t + (1 / 2) * G * β * deriv3 0 2 1 f x y t))
  refine isBigO_pow_nhdsGT_of_eq_mul (Q := Q) (by fun_prop) fun β _ ↦ ?_
  rw [case3Boussinesq1Res_apply, case3WaveEqRes_apply,
    partialX_mul_apply (hf.case3SurfaceFromF (A * β ^ 2) β (G * β ^ 2)) hf.partialX,
    partialT_case3SurfaceFromF hf, partialX_case3SurfaceFromF hf,
    case3SurfaceFromF_apply, ← deriv3_two_zero_zero]
  dsimp only [Q]; ring

/-- Smooth counterexample for ``, ``, ``, and
`` (Section 5, lines 402, 412, 420, 439): on `f(x, y, t) = x ^ 6`, `η = 0`, and
`h = 0` at `(0, 0, 0)` with `β ≠ 0`, `case3Boussinesq1Res` differs from `case3Boussinesq1PaperRes`,
`case3WaveEqRes` differs from `case3WaveEqPaperRes`, and `scaledKinematicRes` minus
`case3Boussinesq1PaperRes` fails to be `O(β ^ 3)` on `𝓝[>] (0 : ℝ)`. -/
theorem r7c5_sixth_deriv_sign_counterexample
    {β : ℝ} (hβ : β ≠ 0) (α γ δ A G D : ℝ) :
    let f : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ x ^ 6
    let η : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsSmooth3 f ∧ IsSmooth3 η ∧ IsSmooth2 h ∧
      case3Boussinesq1Res α β γ δ f η h 0 0 0 ≠
        case3Boussinesq1PaperRes α β γ δ f η h 0 0 0 ∧
      case3WaveEqRes α β γ δ f h 0 0 0 ≠
        case3WaveEqPaperRes α β γ δ f h 0 0 0 ∧
      ¬ (fun β' ↦ scaledKinematicRes (A * β' ^ 2) β' (G * β' ^ 2)
            (potentialTrunc 6 β' (G * β' ^ 2) f (case3BottomF β' D f h)) η 0 0 0 -
          case3Boussinesq1PaperRes (A * β' ^ 2) β' (G * β' ^ 2) (D * β' ^ 2) f η h 0 0 0)
        =O[𝓝[>] (0 : ℝ)] (fun β' ↦ β' ^ 3) := by
  dsimp only
  set f : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ x ^ 6
  set η : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  set h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hf : IsSmooth3 f := isSmooth3_coordX.pow 6
  have hη : IsSmooth3 η := IsSmooth3.const 0
  have hh : IsSmooth2 h := IsSmooth2.const 0
  have hf6 : deriv3 6 0 0 f 0 0 0 = 720 := by
    rw [deriv3_coordX_pow_self 6]; norm_num
  have hβ2 : 12 * β ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hβ)
  refine ⟨hf, hη, hh, ?_, ?_, ?_⟩
  · intro heq
    have hdiff : case3Boussinesq1Res α β γ δ f η h 0 0 0 -
        case3Boussinesq1PaperRes α β γ δ f η h 0 0 0 = 12 * β ^ 2 := by
      rw [case3Boussinesq1Res_apply, case3Boussinesq1PaperRes_apply, hf6]; ring
    exact hβ2 (by linarith)
  · intro heq
    have hdiff : case3WaveEqRes α β γ δ f h 0 0 0 -
        case3WaveEqPaperRes α β γ δ f h 0 0 0 = 12 * β ^ 2 := by
      rw [case3WaveEqRes_apply, case3WaveEqPaperRes_apply, hf6]; ring
    exact hβ2 (by linarith)
  · refine not_isBigO_pow_nhdsGT_of_eq_add_bigO (c := 12) (m := 2) (n := 3)
      (by norm_num) (by omega) ?_
    refine (scaledKinematicRes_case3_isBigO hf hη hh A G D 0 0 0).congr'
      (Eventually.of_forall fun β' ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [case3Boussinesq1Res_apply, case3Boussinesq1PaperRes_apply, hf6]; ring

/-! ### Reduction to (1+1) Dimensions `` and `` -/

/-- First (1+1)-dimensional fifth-order KdV Boussinesq residual `` (with $w = f_x$,
$\gamma = 0$, and corrected $+\frac{1}{120}\beta^2 w_{5x}$ sign). -/
noncomputable def case3Boussinesq1D1Res
    (α β δ : ℝ) (w u : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  partial2Y u x t + partial2X w x t - (1 / 6) * β * deriv2 3 0 w x t +
    α * partial2X (fun x' t' ↦ u x' t' * w x' t') x t +
    (1 / 120) * β ^ 2 * deriv2 5 0 w x t -
    δ * partial2X (fun x' t' ↦ h₁ x' * w x' t') x t

theorem case3Boussinesq1D1Res_def
    (α β δ : ℝ) (w u : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) :
    case3Boussinesq1D1Res α β δ w u h₁ = fun x t ↦
      partial2Y u x t + partial2X w x t - (1 / 6) * β * deriv2 3 0 w x t +
        α * partial2X (fun x' t' ↦ u x' t' * w x' t') x t +
        (1 / 120) * β ^ 2 * deriv2 5 0 w x t -
        δ * partial2X (fun x' t' ↦ h₁ x' * w x' t') x t := rfl

@[simp, grind =] theorem case3Boussinesq1D1Res_apply
    (α β δ : ℝ) (w u : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) :
    case3Boussinesq1D1Res α β δ w u h₁ x t =
      partial2Y u x t + partial2X w x t - (1 / 6) * β * deriv2 3 0 w x t +
        α * partial2X (fun x' t' ↦ u x' t' * w x' t') x t +
        (1 / 120) * β ^ 2 * deriv2 5 0 w x t -
        δ * partial2X (fun x' t' ↦ h₁ x' * w x' t') x t := rfl

/-- Second (1+1)-dimensional fifth-order KdV Boussinesq residual `` (obtained by
$x$-differentiation of `` at $\gamma = 0$ with $w = f_x$). -/
noncomputable def case3Boussinesq1D2Res
    (α β : ℝ) (w u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partial2Y w x t + partial2X u x t - (1 / 2) * β * deriv2 2 1 w x t +
    α * w x t * partial2X w x t + (1 / 24) * β ^ 2 * deriv2 4 1 w x t

theorem case3Boussinesq1D2Res_def (α β : ℝ) (w u : ℝ → ℝ → ℝ) :
    case3Boussinesq1D2Res α β w u = fun x t ↦
      partial2Y w x t + partial2X u x t - (1 / 2) * β * deriv2 2 1 w x t +
        α * w x t * partial2X w x t + (1 / 24) * β ^ 2 * deriv2 4 1 w x t := rfl

@[simp, grind =] theorem case3Boussinesq1D2Res_apply
    (α β : ℝ) (w u : ℝ → ℝ → ℝ) (x t : ℝ) :
    case3Boussinesq1D2Res α β w u x t =
      partial2Y w x t + partial2X u x t - (1 / 2) * β * deriv2 2 1 w x t +
        α * w x t * partial2X w x t + (1 / 24) * β ^ 2 * deriv2 4 1 w x t := rfl

private lemma deriv2_succ_zero_eq_partial2X (k : ℕ) (f₁ : ℝ → ℝ → ℝ) :
    deriv2 (k + 1) 0 f₁ = deriv2 k 0 (partial2X f₁) := by
  simp only [deriv2_def, Function.iterate_zero_apply, Function.iterate_succ_apply]

/-- Exact (1+1)-dimensional reduction of `case3Boussinesq1Res` (``) at `γ = 0` to
`case3Boussinesq1D1Res` (``) with `w = partial2X f₁`. -/
theorem case3Boussinesq1Res_lift1D
    (α β δ : ℝ) (f₁ u : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x y t : ℝ) :
    case3Boussinesq1Res α β 0 δ (lift1DSurface f₁) (lift1DSurface u)
        (lift1DBathymetry h₁) x y t =
      case3Boussinesq1D1Res α β δ (partial2X f₁) u h₁ x t := by
  have hprod1 :
      (fun x' y' t' ↦ lift1DSurface u x' y' t' * partialX (lift1DSurface f₁) x' y' t') =
        lift1DSurface (fun x' t' ↦ u x' t' * partial2X f₁ x' t') := rfl
  have hprod2 :
      (fun x' y' t' ↦ lift1DBathymetry h₁ x' y' * partialX (lift1DSurface f₁) x' y' t') =
        lift1DSurface (fun x' t' ↦ h₁ x' * partial2X f₁ x' t') := rfl
  rw [case3Boussinesq1Res_apply, case3Boussinesq1D1Res_apply, hprod1, hprod2]
  simp only [partialT_lift1DSurface, partialX_lift1DSurface, deriv3_lift1DSurface,
    lift1DSurface_apply, zero_div, mul_zero, zero_mul, add_zero, sub_zero,
    deriv2_succ_zero_eq_partial2X 1 f₁, deriv2_succ_zero_eq_partial2X 3 f₁,
    deriv2_succ_zero_eq_partial2X 5 f₁, deriv2_def, Function.iterate_zero_apply,
    Function.iterate_one]

/-- Pointwise evaluation of `case3Boussinesq2Res` (``) at `γ = 0` on
(1+1)-dimensional lifted fields. -/
theorem case3Boussinesq2Res_lift1D
    (α β : ℝ) (f₁ u : ℝ → ℝ → ℝ) (x y t : ℝ) :
    case3Boussinesq2Res α β 0 (lift1DSurface f₁) (lift1DSurface u) x y t =
      u x t + partial2Y f₁ x t - (1 / 2) * β * deriv2 2 1 f₁ x t +
        (1 / 2) * α * partial2X f₁ x t ^ 2 + (1 / 24) * β ^ 2 * deriv2 4 1 f₁ x t := by
  rw [case3Boussinesq2Res_apply]
  simp only [lift1DSurface_apply, partialT_lift1DSurface, partialX_lift1DSurface,
    deriv3_lift1DSurface, mul_zero, zero_mul, sub_zero]

private lemma case3Boussinesq2Res_lift1D_eq (α β : ℝ) (f₁ u : ℝ → ℝ → ℝ) :
    case3Boussinesq2Res α β 0 (lift1DSurface f₁) (lift1DSurface u) =
      lift1DSurface (fun x' t' ↦ u x' t' + partial2Y f₁ x' t' -
        (1 / 2) * β * deriv2 2 1 f₁ x' t' + (1 / 2) * α * partial2X f₁ x' t' ^ 2 +
        (1 / 24) * β ^ 2 * deriv2 4 1 f₁ x' t') := by
  ext x' y' t'; exact case3Boussinesq2Res_lift1D α β f₁ u x' y' t'

/-- Exact (1+1)-dimensional reduction of the $x$-derivative of `case3Boussinesq2Res`
(``) at `γ = 0` to `case3Boussinesq1D2Res` (``) with
`w = partial2X f₁`. -/
theorem partialX_case3Boussinesq2Res_lift1D
    (α β : ℝ) {f₁ u : ℝ → ℝ → ℝ} (hf₁ : IsSmooth2 f₁) (hu : IsSmooth2 u) (x y t : ℝ) :
    partialX (case3Boussinesq2Res α β 0 (lift1DSurface f₁) (lift1DSurface u)) x y t =
      case3Boussinesq1D2Res α β (partial2X f₁) u x t := by
  have h10 : deriv2 1 0 f₁ = partial2X f₁ := by rw [deriv2_def]; rfl
  have h1 := hu
  have h2 := hf₁.partial2Y
  have h3 := (hf₁.deriv2 2 1).const_mul ((1 / 2) * β)
  have h4 := (hf₁.partial2X.pow 2).const_mul ((1 / 2) * α)
  have h5 := (hf₁.deriv2 4 1).const_mul ((1 / 24) * β ^ 2)
  rw [case3Boussinesq2Res_lift1D_eq, partialX_lift1DSurface, lift1DSurface_apply,
    partial2X_add_apply (((h1.add h2).sub h3).add h4) h5,
    partial2X_add_apply ((h1.add h2).sub h3) h4,
    partial2X_sub_apply (h1.add h2) h3,
    partial2X_add_apply h1 h2,
    partial2X_const_mul_apply, partial2X_const_mul_apply, partial2X_const_mul_apply,
    partial2X_sq_apply hf₁.partial2X, partial2X_partial2Y_comm hf₁,
    partial2X_deriv2 2 1 f₁, partial2X_deriv2 4 1 f₁,
    ← deriv2_comm_deriv2 hf₁ 2 1 1 0, ← deriv2_comm_deriv2 hf₁ 4 1 1 0, h10,
    case3Boussinesq1D2Res_apply]
  ring

/-- Flat-bottom specialization (`δ = 0`) of `case3Boussinesq1D1Res` (``). -/
theorem case3Boussinesq1D1Res_flat_bottom
    (α β : ℝ) (w u : ℝ → ℝ → ℝ) (h₁ : ℝ → ℝ) (x t : ℝ) :
    case3Boussinesq1D1Res α β 0 w u h₁ x t =
      partial2Y u x t + partial2X w x t - (1 / 6) * β * deriv2 3 0 w x t +
        α * partial2X (fun x' t' ↦ u x' t' * w x' t') x t +
        (1 / 120) * β ^ 2 * deriv2 5 0 w x t := by
  rw [case3Boussinesq1D1Res_apply]; ring

/-! ### Subsection 5.1 Case 5a ($\tau \ne 0$): Surface-Tension Boussinesq Equations -/

/-- Second-order (2+1)-dimensional dynamic Boussinesq residual `` with surface tension
($\tau \ne 0$) in Subsection 5.1 Case 5a. -/
noncomputable def case3aBoussinesq2Res
    (α β γ τ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  η x y t + partialT f x y t -
    β * ((1 / 2) * deriv3 2 0 1 f x y t + τ * deriv3 2 0 0 η x y t) +
    (1 / 2) * α * partialX f x y t ^ 2 + (1 / 24) * β ^ 2 * deriv3 4 0 1 f x y t -
    γ * ((1 / 2) * deriv3 0 2 1 f x y t + τ * deriv3 0 2 0 η x y t)

theorem case3aBoussinesq2Res_def (α β γ τ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) :
    case3aBoussinesq2Res α β γ τ f η = fun x y t ↦
      η x y t + partialT f x y t -
        β * ((1 / 2) * deriv3 2 0 1 f x y t + τ * deriv3 2 0 0 η x y t) +
        (1 / 2) * α * partialX f x y t ^ 2 + (1 / 24) * β ^ 2 * deriv3 4 0 1 f x y t -
        γ * ((1 / 2) * deriv3 0 2 1 f x y t + τ * deriv3 0 2 0 η x y t) := rfl

@[simp, grind =] theorem case3aBoussinesq2Res_apply
    (α β γ τ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case3aBoussinesq2Res α β γ τ f η x y t =
      η x y t + partialT f x y t -
        β * ((1 / 2) * deriv3 2 0 1 f x y t + τ * deriv3 2 0 0 η x y t) +
        (1 / 2) * α * partialX f x y t ^ 2 + (1 / 24) * β ^ 2 * deriv3 4 0 1 f x y t -
        γ * ((1 / 2) * deriv3 0 2 1 f x y t + τ * deriv3 0 2 0 η x y t) := rfl

/-- Exact decomposition of `case3aBoussinesq2Res` (``) into `case3Boussinesq2Res`
(``) plus the linear capillary term $-\tau (\beta \eta_{xx} + \gamma \eta_{yy})$. -/
theorem case3aBoussinesq2Res_eq
    (α β γ τ : ℝ) (f η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    case3aBoussinesq2Res α β γ τ f η x y t =
      case3Boussinesq2Res α β γ f η x y t -
        τ * (β * deriv3 2 0 0 η x y t + γ * deriv3 0 2 0 η x y t) := by
  rw [case3aBoussinesq2Res_apply, case3Boussinesq2Res_apply]; ring

/-- Second (1+1)-dimensional dynamic Boussinesq residual `` with surface tension
($\tau \ne 0$) in Subsection 5.1 Case 5a. -/
noncomputable def case3aBoussinesq1D2Res
    (α β τ : ℝ) (w u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partial2Y w x t + partial2X u x t -
    β * ((1 / 2) * deriv2 2 1 w x t + τ * deriv2 3 0 u x t) +
    α * w x t * partial2X w x t + (1 / 24) * β ^ 2 * deriv2 4 1 w x t

theorem case3aBoussinesq1D2Res_def (α β τ : ℝ) (w u : ℝ → ℝ → ℝ) :
    case3aBoussinesq1D2Res α β τ w u = fun x t ↦
      partial2Y w x t + partial2X u x t -
        β * ((1 / 2) * deriv2 2 1 w x t + τ * deriv2 3 0 u x t) +
        α * w x t * partial2X w x t + (1 / 24) * β ^ 2 * deriv2 4 1 w x t := rfl

@[simp, grind =] theorem case3aBoussinesq1D2Res_apply
    (α β τ : ℝ) (w u : ℝ → ℝ → ℝ) (x t : ℝ) :
    case3aBoussinesq1D2Res α β τ w u x t =
      partial2Y w x t + partial2X u x t -
        β * ((1 / 2) * deriv2 2 1 w x t + τ * deriv2 3 0 u x t) +
        α * w x t * partial2X w x t + (1 / 24) * β ^ 2 * deriv2 4 1 w x t := rfl

/-- Asymptotic derivation of `case3aBoussinesq2Res` (``) from the leading-order
surface-tension dynamic boundary condition `scaledDynamicApproxSTRes` (``) on
`potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h)` up to `O(β ^ 3)` on `𝓝[>] (0 : ℝ)`. -/
theorem scaledDynamicApproxSTRes_case3_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (η : ℝ → ℝ → ℝ → ℝ)
    {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (τ A G D x y t : ℝ) :
    (fun β ↦ scaledDynamicApproxSTRes (A * β ^ 2) β (G * β ^ 2) τ
        (potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h)) η x y t -
      case3aBoussinesq2Res (A * β ^ 2) β (G * β ^ 2) τ f η x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
  have h0 := scaledDynamicRes_zeroST_case3_isBigO hf η hh A G D x y t
  refine h0.congr' (Eventually.of_forall fun β ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [scaledDynamicApproxSTRes_eq, scaledDynamicRes_apply, scaledSurfaceTensionExact_apply,
    case3aBoussinesq2Res_eq, deriv3_two_zero_zero, deriv3_zero_two_zero]
  ring

/-- Asymptotic derivation of `case3aBoussinesq2Res` (``) from the full nonlinear
surface-tension dynamic boundary condition `scaledDynamicRes` (``) up to `O(β ^ 3)` on
`𝓝[>] (0 : ℝ)`. -/
theorem scaledDynamicRes_case3_isBigO
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (η : ℝ → ℝ → ℝ → ℝ)
    {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (τ A G D x y t : ℝ) :
    (fun β ↦ scaledDynamicRes (A * β ^ 2) β (G * β ^ 2) τ
        (potentialTrunc 6 β (G * β ^ 2) f (case3BottomF β D f h)) η x y t -
      case3aBoussinesq2Res (A * β ^ 2) β (G * β ^ 2) τ f η x y t)
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3) := by
  have h1 := scaledDynamicApproxSTRes_case3_isBigO hf η hh τ A G D x y t
  have hst := (scaledSurfaceTensionExact_sub_approx_isBigO_case3 τ A G η x y t).trans
    (isBigO_pow_of_le (by omega) : (fun β : ℝ ↦ β ^ 6) =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 3))
  refine (h1.add hst).congr' (Eventually.of_forall fun β ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [scaledDynamicRes_apply, scaledDynamicApproxSTRes_apply]; ring

/-- Exact (1+1)-dimensional reduction of the $x$-derivative of `case3aBoussinesq2Res`
(``) at `γ = 0` to `case3aBoussinesq1D2Res` (``) with
`w = partial2X f₁`. -/
theorem partialX_case3aBoussinesq2Res_lift1D
    (α β τ : ℝ) {f₁ u : ℝ → ℝ → ℝ} (hf₁ : IsSmooth2 f₁) (hu : IsSmooth2 u) (x y t : ℝ) :
    partialX (case3aBoussinesq2Res α β 0 τ (lift1DSurface f₁) (lift1DSurface u)) x y t =
      case3aBoussinesq1D2Res α β τ (partial2X f₁) u x t := by
  have heq :
      case3aBoussinesq2Res α β 0 τ (lift1DSurface f₁) (lift1DSurface u) =
        fun x' y' t' ↦ case3Boussinesq2Res α β 0 (lift1DSurface f₁) (lift1DSurface u) x' y' t' -
          τ * β * lift1DSurface (deriv2 2 0 u) x' y' t' := by
    ext x' y' t'
    rw [case3aBoussinesq2Res_eq, deriv3_lift1DSurface]
    simp only [lift1DSurface_apply, zero_mul, add_zero]
    ring
  have hs1 : IsSmooth3 (case3Boussinesq2Res α β 0 (lift1DSurface f₁) (lift1DSurface u)) := by
    rw [case3Boussinesq2Res_lift1D_eq]
    exact (((hu.add hf₁.partial2Y).sub ((hf₁.deriv2 2 1).const_mul ((1 / 2) * β))).add
      ((hf₁.partial2X.pow 2).const_mul ((1 / 2) * α))).add
      ((hf₁.deriv2 4 1).const_mul ((1 / 24) * β ^ 2)) |>.lift1DSurface
  have hs2 : IsSmooth3 (fun x' y' t' ↦ τ * β * lift1DSurface (deriv2 2 0 u) x' y' t') :=
    (hu.deriv2 2 0).lift1DSurface.const_mul (τ * β)
  rw [heq, partialX_sub_apply hs1 hs2, partialX_case3Boussinesq2Res_lift1D α β hf₁ hu,
    partialX_const_mul_apply, partialX_lift1DSurface, lift1DSurface_apply,
    partial2X_deriv2 2 0 u, case3Boussinesq1D2Res_apply, case3aBoussinesq1D2Res_apply]
  ring

/-- Joint (1+1)-dimensional reduction of the Case 5a system (`` and `` at
`γ = 0`) to the generalized fifth-order KdV Boussinesq pair ``–``. -/
theorem case3a_lift1D_pair
    (α β δ τ : ℝ) {f₁ u : ℝ → ℝ → ℝ} (hf₁ : IsSmooth2 f₁) (hu : IsSmooth2 u)
    (h₁ : ℝ → ℝ) (x y t : ℝ) :
    case3Boussinesq1Res α β 0 δ (lift1DSurface f₁) (lift1DSurface u)
        (lift1DBathymetry h₁) x y t =
      case3Boussinesq1D1Res α β δ (partial2X f₁) u h₁ x t ∧
    partialX (case3aBoussinesq2Res α β 0 τ (lift1DSurface f₁) (lift1DSurface u)) x y t =
      case3aBoussinesq1D2Res α β τ (partial2X f₁) u x t :=
  ⟨case3Boussinesq1Res_lift1D α β δ f₁ u h₁ x y t,
   partialX_case3aBoussinesq2Res_lift1D α β τ hf₁ hu x y t⟩

end Papers.arxiv_2108_11150
