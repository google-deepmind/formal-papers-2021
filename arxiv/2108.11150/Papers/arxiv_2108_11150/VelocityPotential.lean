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

public import Papers.arxiv_2108_11150.SmoothCalculus

/-!
# Vertical Power-Series Velocity Potential Expansion

This module formalizes the vertical power-series expansion of the velocity potential
$\phi(x, y, z, t) = \sum_{m=0}^\infty z^m \phi^{(m)}(x, y, t)$ and its determination from the
scaled three-dimensional Laplace equation $\beta \phi_{xx} + \gamma \phi_{yy} + \phi_{zz} = 0$ in
Section 2 of `arXiv:2108.11150v3` (Anna Karczewska and Piotr Rozmej, *Boussinesq's equations for
(2+1)-dimensional surface gravity waves in an ideal fluid model*).

## Main declarations

- `horizLap`: scaled horizontal Laplacian $(\beta \partial_{xx} + \gamma \partial_{yy}) g$
  of a 3D field $g(x, y, t)$, with smoothness closure, linearity, partial-derivative commutation
  (`partialX_horizLap`, `partialY_horizLap`, `partialT_horizLap`,
  `deriv3_horizLap`), parameter homogeneity (`iterate_horizLap_mul`), and
  explicit iterated expansions for $m = 0, 1, 2, 3$.
- `laplaceCoeff`: closed-form vertical power-series coefficients $\phi^{(n)}(x, y, t)$ in
  terms of $f := \phi^{(0)}$ and $F := \phi^{(1)}$, satisfying the exact Laplace recurrence
  `laplaceCoeff_add_two` and uniqueness theorem
  `laplaceCoeff_unique_of_recurrence`.
- `potentialTrunc`: truncated velocity potential
  $\sum_{m=0}^N z^m \phi^{(m)}(x, y, t)$, together with exact `Finset.range` formulas for first and
  second coordinate derivatives (`partial4X_potentialTrunc`,
  `partial4Y_potentialTrunc`, `partial4Z_potentialTrunc`,
  `partial4T_potentialTrunc`, `partial4X_partial4X_potentialTrunc`,
  `partial4Y_partial4Y_potentialTrunc`, `partial4Z_partial4Z_potentialTrunc`).
- `scaledLaplace_potentialTrunc`: exact telescoping identity showing that the scaled
  Laplacian of `potentialTrunc N β γ f F` cancels all powers $z^m$ of degree $m < N - 1$, leaving
  only degrees $N - 1$ and $N$, together with right-neighborhood `IsBigO` remainder bounds for
  $N = 5$ and $N = 6$ across all perturbation regimes of the paper.
- `potentialTrunc_four_eq`, `potentialTrunc_five_eq`,
  `potentialTrunc_six_eq`, `potentialTrunc_seven_eq`: explicit expanded
  potentials and evaluated `partial4X`, `partial4Y`, `partial4Z`, `partial4T` formulas for
  $N = 4, 5, 6, 7$.

## Source correspondence

- `main.tex`:
  - Section 2 (``, equations ``, ``, ``,
    ``): vertical power-series ansatz, recursive determination of $\phi^{(m)}$ from
    $\beta \phi_{xx} + \gamma \phi_{yy} + \phi_{zz} = 0$ in terms of $f$ and $F$, flat-bottom
    vanishing of odd terms when $F = 0$, and explicit degree-5 expansion (`horizLap`,
    `laplaceCoeff`, `laplaceCoeff_add_two`,
    `laplaceCoeff_unique_of_recurrence`, `laplaceCoeff_odd_zero_right`,
    `potentialTrunc`, `scaledLaplace_potentialTrunc`,
    `potentialTrunc_five_eq`).
  - Sections 3–6 (``, ``, ``, ``):
    higher-order truncated potentials ($N = 4, 5, 6, 7$), $(1+1)$-dimensional reduction of iterated
    horizontal Laplacians, and asymptotic $O(\varepsilon^k)$ Laplace remainder bounds
    (`iterate_horizLap_lift1DSurface`,
    `scaledLaplace_potentialTrunc_five_isBigO_sameOrder`,
    `scaledLaplace_potentialTrunc_five_isBigO_transverseSq`,
    `scaledLaplace_potentialTrunc_five_isBigO_dispSq`,
    `scaledLaplace_potentialTrunc_six_isBigO_sameOrder`,
    `scaledLaplace_potentialTrunc_six_isBigO_transverseSq`,
    `scaledLaplace_potentialTrunc_six_isBigO_dispSq`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_11150

open Asymptotics Filter Topology

private lemma ext3 {a b : ℝ → ℝ → ℝ → ℝ} (h : ∀ x y t, a x y t = b x y t) : a = b := by
  ext x y t; exact h x y t

private lemma iterate_pred {α : Type*} {P : α → Prop} {G : α → α} (hG : ∀ a, P a → P (G a)) :
    ∀ (n : ℕ) (a : α), P a → P (G^[n] a)
  | 0, _, ha => ha
  | n + 1, a, ha => by rw [Function.iterate_succ_apply']; exact hG _ (iterate_pred hG n a ha)

/-! ### Low-Order `deriv3` Bridge Identities -/

theorem deriv3_one_zero_zero (g : ℝ → ℝ → ℝ → ℝ) : deriv3 1 0 0 g = partialX g := by
  rw [deriv3_def]; rfl
theorem deriv3_zero_one_zero (g : ℝ → ℝ → ℝ → ℝ) : deriv3 0 1 0 g = partialY g := by
  rw [deriv3_def]; rfl
theorem deriv3_zero_zero_one (g : ℝ → ℝ → ℝ → ℝ) : deriv3 0 0 1 g = partialT g := by
  rw [deriv3_def]; rfl
theorem deriv3_two_zero_zero (g : ℝ → ℝ → ℝ → ℝ) : deriv3 2 0 0 g = partialX (partialX g) := by
  rw [deriv3_def]; rfl
theorem deriv3_zero_two_zero (g : ℝ → ℝ → ℝ → ℝ) : deriv3 0 2 0 g = partialY (partialY g) := by
  rw [deriv3_def]; rfl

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

private lemma deriv3_partialT {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (nx ny nt : ℕ) :
    deriv3 nx ny nt (partialT g) = deriv3 nx ny (nt + 1) g := by
  simpa only [Nat.add_zero] using (by
    rw [← deriv3_zero_zero_one, deriv3_comm_deriv3 hg nx ny nt 0 0 1] :
      deriv3 nx ny nt (partialT g) = deriv3 (nx + 0) (ny + 0) (nt + 1) g)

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

/-! ### Scaled Horizontal Laplacian `horizLap` -/

/-- Scaled horizontal Laplacian $(\beta \partial_{xx} + \gamma \partial_{yy}) g$ of a 3D field
`g(x, y, t)` governing the vertical power-series coefficients in ``. -/
noncomputable def horizLap (β γ : ℝ) (g : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun x y t ↦ β * deriv3 2 0 0 g x y t + γ * deriv3 0 2 0 g x y t

theorem horizLap_def (β γ : ℝ) (g : ℝ → ℝ → ℝ → ℝ) :
    horizLap β γ g = fun x y t ↦ β * deriv3 2 0 0 g x y t + γ * deriv3 0 2 0 g x y t := rfl
@[simp, grind =] theorem horizLap_apply (β γ : ℝ) (g : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    horizLap β γ g x y t = β * deriv3 2 0 0 g x y t + γ * deriv3 0 2 0 g x y t := rfl

/-- Pointwise evaluation of `horizLap` in terms of `partialX` and `partialY`. -/
theorem horizLap_eq_partial (β γ : ℝ) (g : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    horizLap β γ g x y t =
      β * partialX (partialX g) x y t + γ * partialY (partialY g) x y t := by
  rw [horizLap_apply, deriv3_two_zero_zero, deriv3_zero_two_zero]

/-- Smoothness closure of `horizLap` on `IsSmooth3` fields. -/
theorem IsSmooth3.horizLap {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (β γ : ℝ) :
    IsSmooth3 (horizLap β γ g) :=
  ((hg.deriv3 2 0 0).const_mul β).add ((hg.deriv3 0 2 0).const_mul γ)

/-- Linearity of `horizLap` over zero, negation, scalars, parameter scaling, sums, and
differences. -/
theorem horizLap_zero (β γ : ℝ) : horizLap β γ (fun _ _ _ ↦ 0) = fun _ _ _ ↦ 0 :=
  ext3 fun x y t ↦ by rw [horizLap_eq_partial]; simp
theorem horizLap_neg (β γ : ℝ) (g : ℝ → ℝ → ℝ → ℝ) :
    horizLap β γ (fun x y t ↦ -g x y t) = fun x y t ↦ -horizLap β γ g x y t :=
  ext3 fun x y t ↦ by simp only [horizLap_eq_partial, partialX_neg, partialY_neg]; ring
theorem horizLap_const_mul (β γ c : ℝ) (g : ℝ → ℝ → ℝ → ℝ) :
    horizLap β γ (fun x y t ↦ c * g x y t) = fun x y t ↦ c * horizLap β γ g x y t :=
  ext3 fun x y t ↦ by simp only [horizLap_eq_partial, partialX_const_mul, partialY_const_mul]; ring
theorem horizLap_mul_params (c β γ : ℝ) (g : ℝ → ℝ → ℝ → ℝ) :
    horizLap (c * β) (c * γ) g = fun x y t ↦ c * horizLap β γ g x y t :=
  ext3 fun x y t ↦ by simp only [horizLap_apply]; ring
theorem horizLap_add {f g : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hg : IsSmooth3 g) (β γ : ℝ) :
    horizLap β γ (fun x y t ↦ f x y t + g x y t) =
      fun x y t ↦ horizLap β γ f x y t + horizLap β γ g x y t :=
  ext3 fun x y t ↦ by
    simp only [horizLap_eq_partial, partialX_add hf hg, partialX_add hf.partialX hg.partialX,
      partialY_add hf hg, partialY_add hf.partialY hg.partialY]; ring
theorem horizLap_sub {f g : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hg : IsSmooth3 g) (β γ : ℝ) :
    horizLap β γ (fun x y t ↦ f x y t - g x y t) =
      fun x y t ↦ horizLap β γ f x y t - horizLap β γ g x y t :=
  ext3 fun x y t ↦ by
    simp only [horizLap_eq_partial, partialX_sub hf hg, partialX_sub hf.partialX hg.partialX,
      partialY_sub hf hg, partialY_sub hf.partialY hg.partialY]; ring

/-- Coordinate partial derivatives `partialX`, `partialY`, `partialT`, and iterated `deriv3` commute
with `horizLap` on smooth 3D fields. -/
theorem partialX_horizLap {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (β γ : ℝ) :
    partialX (horizLap β γ g) = horizLap β γ (partialX g) := by
  rw [horizLap_def, partialX_add ((hg.deriv3 2 0 0).const_mul β) ((hg.deriv3 0 2 0).const_mul γ)]
  ext x y t; simp only [partialX_const_mul, partialX_deriv3, horizLap_apply, deriv3_partialX hg]
theorem partialY_horizLap {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (β γ : ℝ) :
    partialY (horizLap β γ g) = horizLap β γ (partialY g) := by
  rw [horizLap_def, partialY_add ((hg.deriv3 2 0 0).const_mul β) ((hg.deriv3 0 2 0).const_mul γ)]
  ext x y t; simp only [partialY_const_mul, partialY_deriv3 hg, horizLap_apply, deriv3_partialY hg]
theorem partialT_horizLap {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (β γ : ℝ) :
    partialT (horizLap β γ g) = horizLap β γ (partialT g) := by
  rw [horizLap_def, partialT_add ((hg.deriv3 2 0 0).const_mul β) ((hg.deriv3 0 2 0).const_mul γ)]
  ext x y t; simp only [partialT_const_mul, partialT_deriv3 hg, horizLap_apply, deriv3_partialT hg]

theorem deriv3_horizLap {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (β γ : ℝ) (nx ny nt : ℕ) :
    deriv3 nx ny nt (horizLap β γ g) = horizLap β γ (deriv3 nx ny nt g) := by
  have ht : ∀ k, deriv3 0 0 k (horizLap β γ g) = horizLap β γ (deriv3 0 0 k g) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      calc deriv3 0 0 (k + 1) (horizLap β γ g)
          = partialT (deriv3 0 0 k (horizLap β γ g)) := by
            simp only [deriv3_def, Function.iterate_zero_apply, Function.iterate_succ_apply']
        _ = horizLap β γ (deriv3 0 0 (k + 1) g) := by
            rw [ih, partialT_horizLap (hg.deriv3 0 0 k), partialT_deriv3 hg]
  have hy : ∀ k, deriv3 0 k nt (horizLap β γ g) = horizLap β γ (deriv3 0 k nt g) := fun k ↦ by
    induction k with
    | zero => exact ht nt
    | succ k ih =>
      calc deriv3 0 (k + 1) nt (horizLap β γ g)
          = partialY (deriv3 0 k nt (horizLap β γ g)) := by
            simp only [deriv3_def, Function.iterate_zero_apply, Function.iterate_succ_apply']
        _ = horizLap β γ (deriv3 0 (k + 1) nt g) := by
            rw [ih, partialY_horizLap (hg.deriv3 0 k nt), partialY_deriv3 hg]
  induction nx with
  | zero => exact hy ny
  | succ k ih =>
    rw [← partialX_deriv3, ih, partialX_horizLap (hg.deriv3 k ny nt), partialX_deriv3]

/-- Iterating `horizLap β γ` preserves `IsSmooth3`, commutes with `deriv3` and scalar
multiplication, scales homogeneously in `(β, γ)`, and is additive on smooth fields. -/
theorem iterate_horizLap_smooth {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (β γ : ℝ) (m : ℕ) :
    IsSmooth3 ((horizLap β γ)^[m] g) :=
  iterate_pred (fun _ h ↦ h.horizLap β γ) m g hg

theorem deriv3_iterate_horizLap {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (β γ : ℝ)
    (nx ny nt m : ℕ) :
    deriv3 nx ny nt ((horizLap β γ)^[m] g) = (horizLap β γ)^[m] (deriv3 nx ny nt g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      deriv3_horizLap (iterate_horizLap_smooth hg β γ m), ih]

theorem iterate_horizLap_zero_fun (β γ : ℝ) :
    ∀ m : ℕ, (horizLap β γ)^[m + 1] (fun _ _ _ ↦ 0) = fun _ _ _ ↦ 0
  | 0 => horizLap_zero β γ
  | m + 1 => by
    rw [Function.iterate_succ_apply', iterate_horizLap_zero_fun β γ m, horizLap_zero]

theorem iterate_horizLap_const_mul (β γ c : ℝ) (g : ℝ → ℝ → ℝ → ℝ) (m : ℕ) :
    (horizLap β γ)^[m] (fun x y t ↦ c * g x y t) = fun x y t ↦ c * (horizLap β γ)^[m] g x y t :=
  iterate_const_mul_op (horizLap β γ) (horizLap_const_mul β γ) c g m

theorem iterate_horizLap_mul (c β γ : ℝ) (g : ℝ → ℝ → ℝ → ℝ) :
    ∀ m : ℕ, (horizLap (c * β) (c * γ))^[m] g = fun x y t ↦ c ^ m * (horizLap β γ)^[m] g x y t
  | 0 => ext3 fun x y t ↦ by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_horizLap_mul c β γ g m, horizLap_const_mul, horizLap_mul_params]
    exact ext3 fun x y t ↦ by ring

theorem iterate_horizLap_add {f g : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hg : IsSmooth3 g)
    (β γ : ℝ) :
    ∀ m : ℕ, (horizLap β γ)^[m] (fun x y t ↦ f x y t + g x y t) =
      fun x y t ↦ (horizLap β γ)^[m] f x y t + (horizLap β γ)^[m] g x y t
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply', iterate_horizLap_add hf hg β γ m,
      horizLap_add (iterate_horizLap_smooth hf β γ m) (iterate_horizLap_smooth hg β γ m)]
    exact ext3 fun _ _ _ ↦ by rw [Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- Explicit expansions of `(horizLap β γ)^[m] g` for `m = 0, 1, 2, 3`, matching the coefficients
in `` and the sixth-order dispersion terms in Sections 4 and 5. -/
theorem iterate_horizLap_zero (β γ : ℝ) (g : ℝ → ℝ → ℝ → ℝ) : (horizLap β γ)^[0] g = g := rfl
theorem iterate_horizLap_one (β γ : ℝ) (g : ℝ → ℝ → ℝ → ℝ) :
    (horizLap β γ)^[1] g = fun x y t ↦ β * deriv3 2 0 0 g x y t + γ * deriv3 0 2 0 g x y t := rfl

theorem iterate_horizLap_two {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (β γ : ℝ) :
    (horizLap β γ)^[2] g =
      fun x y t ↦ β ^ 2 * deriv3 4 0 0 g x y t + 2 * β * γ * deriv3 2 2 0 g x y t +
        γ ^ 2 * deriv3 0 4 0 g x y t := by
  change horizLap β γ (horizLap β γ g) = _
  rw [horizLap_def β γ g,
    horizLap_add ((hg.deriv3 2 0 0).const_mul β) ((hg.deriv3 0 2 0).const_mul γ),
    horizLap_const_mul, horizLap_const_mul]
  ext x y t; simp only [horizLap_apply, deriv3_comm_deriv3 hg]; ring

theorem iterate_horizLap_three {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (β γ : ℝ) :
    (horizLap β γ)^[3] g =
      fun x y t ↦ β ^ 3 * deriv3 6 0 0 g x y t + 3 * β ^ 2 * γ * deriv3 4 2 0 g x y t +
        3 * β * γ ^ 2 * deriv3 2 4 0 g x y t + γ ^ 3 * deriv3 0 6 0 g x y t := by
  change horizLap β γ ((horizLap β γ)^[2] g) = _
  have h1 := (hg.deriv3 4 0 0).const_mul (β ^ 2)
  have h2 := (hg.deriv3 2 2 0).const_mul (2 * β * γ)
  have h3 := (hg.deriv3 0 4 0).const_mul (γ ^ 2)
  rw [iterate_horizLap_two hg, horizLap_add (h1.add h2) h3, horizLap_add h1 h2,
    horizLap_const_mul, horizLap_const_mul, horizLap_const_mul]
  ext x y t; simp only [horizLap_apply, deriv3_comm_deriv3 hg]; ring

/-- Reduction of `horizLap` and its iterates on `(1+1)`-dimensional lifted profiles
`lift1DSurface u` to `β^m ∂_x^{2m} u` independently of `γ`. -/
theorem horizLap_lift1DSurface (β γ : ℝ) (u : ℝ → ℝ → ℝ) :
    horizLap β γ (lift1DSurface u) = lift1DSurface (fun x t ↦ β * deriv2 2 0 u x t) :=
  ext3 fun x y t ↦ by rw [horizLap_apply, deriv3_zero_two_zero]; simp

theorem iterate_horizLap_lift1DSurface (β γ : ℝ) (u : ℝ → ℝ → ℝ) :
    ∀ m : ℕ, (horizLap β γ)^[m] (lift1DSurface u) =
      lift1DSurface (fun x t ↦ β ^ m * deriv2 (2 * m) 0 u x t)
  | 0 => ext3 fun x y t ↦ by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply', iterate_horizLap_lift1DSurface β γ u m,
      horizLap_lift1DSurface]
    refine ext3 fun x y t ↦ ?_
    have hd : deriv2 2 0 (fun x t ↦ β ^ m * deriv2 (2 * m) 0 u x t) =
        fun x t ↦ β ^ m * deriv2 (2 * (m + 1)) 0 u x t := by
      calc deriv2 2 0 (fun x t ↦ β ^ m * deriv2 (2 * m) 0 u x t)
          = partial2X (partial2X (fun x t ↦ β ^ m * deriv2 (2 * m) 0 u x t)) := by
            rw [deriv2_def]; rfl
        _ = fun x t ↦ β ^ m * deriv2 (2 * (m + 1)) 0 u x t := by
            simp only [partial2X_const_mul, partial2X_deriv2]; ring_nf
    simp only [lift1DSurface_apply, hd]; ring

/-! ### Vertical Power-Series Coefficients `laplaceCoeff` (``) -/

/-- Closed-form `n`-th vertical power-series coefficient $\phi^{(n)}(x, y, t)$ of the velocity
potential (``), equal to $\frac{(-1)^m}{(2m)!} (\beta \partial_{xx} +
\gamma \partial_{yy})^m f$ for $n = 2m$ and $\frac{(-1)^m}{(2m+1)!} (\beta \partial_{xx} +
\gamma \partial_{yy})^m F$ for $n = 2m + 1$. -/
noncomputable def laplaceCoeff (β γ : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) (n : ℕ) : ℝ → ℝ → ℝ → ℝ :=
  fun x y t ↦
    ((-1 : ℝ) ^ (n / 2) / (n.factorial : ℝ)) *
      if n % 2 = 0 then (horizLap β γ)^[n / 2] f x y t else (horizLap β γ)^[n / 2] F x y t

theorem laplaceCoeff_def (β γ : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) (n : ℕ) :
    laplaceCoeff β γ f F n =
      fun x y t ↦ ((-1 : ℝ) ^ (n / 2) / (n.factorial : ℝ)) *
        if n % 2 = 0 then (horizLap β γ)^[n / 2] f x y t else (horizLap β γ)^[n / 2] F x y t :=
  rfl
@[simp, grind =] theorem laplaceCoeff_apply (β γ : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) (n : ℕ)
    (x y t : ℝ) :
    laplaceCoeff β γ f F n x y t =
      ((-1 : ℝ) ^ (n / 2) / (n.factorial : ℝ)) *
        if n % 2 = 0 then (horizLap β γ)^[n / 2] f x y t else (horizLap β γ)^[n / 2] F x y t :=
  rfl

/-- Base values `φ^{(0)} = f`, `φ^{(1)} = F`, and closed-form even/odd index formulas matching
the two sums in ``. -/
theorem laplaceCoeff_zero (β γ : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) : laplaceCoeff β γ f F 0 = f :=
  ext3 fun _ _ _ ↦ by simp
theorem laplaceCoeff_one (β γ : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) : laplaceCoeff β γ f F 1 = F :=
  ext3 fun _ _ _ ↦ by simp
theorem laplaceCoeff_even (β γ : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) (m : ℕ) :
    laplaceCoeff β γ f F (2 * m) =
      fun x y t ↦ ((-1 : ℝ) ^ m / ((2 * m).factorial : ℝ)) * (horizLap β γ)^[m] f x y t :=
  ext3 fun _ _ _ ↦ by simp [Nat.mul_div_right m zero_lt_two]
theorem laplaceCoeff_odd (β γ : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) (m : ℕ) :
    laplaceCoeff β γ f F (2 * m + 1) =
      fun x y t ↦ ((-1 : ℝ) ^ m / ((2 * m + 1).factorial : ℝ)) * (horizLap β γ)^[m] F x y t :=
  ext3 fun _ _ _ ↦ by
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simp [hmod, hdiv]

/-- For a flat bottom ($F = 0$), all odd-degree vertical coefficients $\phi^{(2m+1)}$ vanish
identically (Section 2, paragraph following ``). -/
theorem laplaceCoeff_odd_zero_right (β γ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (m : ℕ) :
    laplaceCoeff β γ f (fun _ _ _ ↦ 0) (2 * m + 1) = fun _ _ _ ↦ 0 := by
  rw [laplaceCoeff_odd]
  cases m with
  | zero => exact ext3 fun _ _ _ ↦ by simp
  | succ k => rw [iterate_horizLap_zero_fun β γ k]; exact ext3 fun _ _ _ ↦ by simp

/-- Explicit low-order coefficients $\phi^{(2)}, \dots, \phi^{(7)}$ appearing in ``
and Sections 3–6. -/
theorem laplaceCoeff_two (β γ : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laplaceCoeff β γ f F 2 x y t =
      -(1 / 2) * (β * deriv3 2 0 0 f x y t + γ * deriv3 0 2 0 f x y t) := by
  have h := congr_fun (congr_fun (congr_fun (laplaceCoeff_even β γ f F 1) x) y) t
  norm_num [Nat.factorial] at h ⊢

theorem laplaceCoeff_three (β γ : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laplaceCoeff β γ f F 3 x y t =
      -(1 / 6) * (β * deriv3 2 0 0 F x y t + γ * deriv3 0 2 0 F x y t) := by
  have h := congr_fun (congr_fun (congr_fun (laplaceCoeff_odd β γ f F 1) x) y) t
  norm_num [Nat.factorial] at h ⊢

theorem laplaceCoeff_four {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (β γ : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laplaceCoeff β γ f F 4 x y t =
      (1 / 24) * (β ^ 2 * deriv3 4 0 0 f x y t + 2 * β * γ * deriv3 2 2 0 f x y t +
        γ ^ 2 * deriv3 0 4 0 f x y t) := by
  have h := congr_fun (congr_fun (congr_fun (laplaceCoeff_even β γ f F 2) x) y) t
  rw [iterate_horizLap_two hf] at h; norm_num [Nat.factorial] at h ⊢; linarith

theorem laplaceCoeff_five {F : ℝ → ℝ → ℝ → ℝ} (hF : IsSmooth3 F) (β γ : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laplaceCoeff β γ f F 5 x y t =
      (1 / 120) * (β ^ 2 * deriv3 4 0 0 F x y t + 2 * β * γ * deriv3 2 2 0 F x y t +
        γ ^ 2 * deriv3 0 4 0 F x y t) := by
  have h := congr_fun (congr_fun (congr_fun (laplaceCoeff_odd β γ f F 2) x) y) t
  rw [iterate_horizLap_two hF] at h; norm_num [Nat.factorial] at h ⊢; linarith

theorem laplaceCoeff_six {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (β γ : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laplaceCoeff β γ f F 6 x y t =
      -(1 / 720) * (β ^ 3 * deriv3 6 0 0 f x y t + 3 * β ^ 2 * γ * deriv3 4 2 0 f x y t +
        3 * β * γ ^ 2 * deriv3 2 4 0 f x y t + γ ^ 3 * deriv3 0 6 0 f x y t) := by
  have h := congr_fun (congr_fun (congr_fun (laplaceCoeff_even β γ f F 3) x) y) t
  rw [iterate_horizLap_three hf] at h; norm_num [Nat.factorial] at h ⊢; linarith

theorem laplaceCoeff_seven {F : ℝ → ℝ → ℝ → ℝ} (hF : IsSmooth3 F) (β γ : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laplaceCoeff β γ f F 7 x y t =
      -(1 / 5040) * (β ^ 3 * deriv3 6 0 0 F x y t + 3 * β ^ 2 * γ * deriv3 4 2 0 F x y t +
        3 * β * γ ^ 2 * deriv3 2 4 0 F x y t + γ ^ 3 * deriv3 0 6 0 F x y t) := by
  have h := congr_fun (congr_fun (congr_fun (laplaceCoeff_odd β γ f F 3) x) y) t
  rw [iterate_horizLap_three hF] at h; norm_num [Nat.factorial] at h ⊢; linarith

/-- Every coefficient `laplaceCoeff β γ f F n` is `IsSmooth3` when `f` and `F` are `IsSmooth3`. -/
theorem IsSmooth3.laplaceCoeff {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ : ℝ) (n : ℕ) : IsSmooth3 (laplaceCoeff β γ f F n) := by
  rw [laplaceCoeff_def]
  by_cases hmod : n % 2 = 0
  · simpa [hmod] using
      (iterate_horizLap_smooth hf β γ (n / 2)).const_mul ((-1 : ℝ) ^ (n / 2) / (n.factorial : ℝ))
  · simpa [hmod] using
      (iterate_horizLap_smooth hF β γ (n / 2)).const_mul ((-1 : ℝ) ^ (n / 2) / (n.factorial : ℝ))

/-- Linearity and partial-derivative commutation of `laplaceCoeff`. -/
theorem laplaceCoeff_const_mul (β γ c : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) (n : ℕ) :
    laplaceCoeff β γ (fun x y t ↦ c * f x y t) (fun x y t ↦ c * F x y t) n =
      fun x y t ↦ c * laplaceCoeff β γ f F n x y t := by
  ext x y t; simp only [laplaceCoeff_apply, iterate_horizLap_const_mul]; split_ifs <;> ring

theorem laplaceCoeff_add {f₁ f₂ F₁ F₂ : ℝ → ℝ → ℝ → ℝ} (hf₁ : IsSmooth3 f₁) (hf₂ : IsSmooth3 f₂)
    (hF₁ : IsSmooth3 F₁) (hF₂ : IsSmooth3 F₂) (β γ : ℝ) (n : ℕ) :
    laplaceCoeff β γ (fun x y t ↦ f₁ x y t + f₂ x y t) (fun x y t ↦ F₁ x y t + F₂ x y t) n =
      fun x y t ↦ laplaceCoeff β γ f₁ F₁ n x y t + laplaceCoeff β γ f₂ F₂ n x y t := by
  ext x y t
  simp only [laplaceCoeff_apply, iterate_horizLap_add hf₁ hf₂, iterate_horizLap_add hF₁ hF₂]
  split_ifs <;> ring

theorem deriv3_laplaceCoeff {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ : ℝ) (nx ny nt n : ℕ) :
    deriv3 nx ny nt (laplaceCoeff β γ f F n) =
      laplaceCoeff β γ (deriv3 nx ny nt f) (deriv3 nx ny nt F) n := by
  rw [laplaceCoeff_def, laplaceCoeff_def]
  by_cases hmod : n % 2 = 0
  · simp only [hmod, ↓reduceIte, deriv3_const_mul, deriv3_iterate_horizLap hf]
  · simp only [hmod, ↓reduceIte, deriv3_const_mul, deriv3_iterate_horizLap hF]

theorem partialX_laplaceCoeff {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ : ℝ) (n : ℕ) :
    partialX (laplaceCoeff β γ f F n) = laplaceCoeff β γ (partialX f) (partialX F) n := by
  simpa only [deriv3_one_zero_zero] using deriv3_laplaceCoeff hf hF β γ 1 0 0 n
theorem partialY_laplaceCoeff {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ : ℝ) (n : ℕ) :
    partialY (laplaceCoeff β γ f F n) = laplaceCoeff β γ (partialY f) (partialY F) n := by
  simpa only [deriv3_zero_one_zero] using deriv3_laplaceCoeff hf hF β γ 0 1 0 n
theorem partialT_laplaceCoeff {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ : ℝ) (n : ℕ) :
    partialT (laplaceCoeff β γ f F n) = laplaceCoeff β γ (partialT f) (partialT F) n := by
  simpa only [deriv3_zero_zero_one] using deriv3_laplaceCoeff hf hF β γ 0 0 1 n

/-- Exact two-step recurrence `(m + 2)(m + 1) φ^{(m+2)} + (β ∂_{xx} + γ ∂_{yy}) φ^{(m)} = 0`
satisfied by `laplaceCoeff` (`` substituted into ``). -/
theorem laplaceCoeff_add_two (β γ : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) (m : ℕ) (x y t : ℝ) :
    ((m + 2) * (m + 1) : ℝ) * laplaceCoeff β γ f F (m + 2) x y t +
      horizLap β γ (laplaceCoeff β γ f F m) x y t = 0 := by
  have hmod : (m + 2) % 2 = m % 2 := Nat.add_mod_right m 2
  have hdiv : (m + 2) / 2 = m / 2 + 1 := Nat.add_div_right m zero_lt_two
  have hfact : ((m + 2).factorial : ℝ) = ((m + 2) * (m + 1) : ℝ) * (m.factorial : ℝ) := by
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm12 : (((m + 2) * (m + 1) : ℝ)) ≠ 0 := by positivity
  by_cases hm : m % 2 = 0
  · have h1 : laplaceCoeff β γ f F m =
        fun x y t ↦ ((-1 : ℝ) ^ (m / 2) / (m.factorial : ℝ)) * (horizLap β γ)^[m / 2] f x y t :=
      ext3 fun _ _ _ ↦ by simp [laplaceCoeff_apply, hm]
    rw [h1, horizLap_const_mul, laplaceCoeff_apply]
    simp only [hmod, hm, ↓reduceIte, hdiv, pow_succ, Function.iterate_succ_apply', hfact]
    field_simp; ring
  · have h1 : laplaceCoeff β γ f F m =
        fun x y t ↦ ((-1 : ℝ) ^ (m / 2) / (m.factorial : ℝ)) * (horizLap β γ)^[m / 2] F x y t :=
      ext3 fun _ _ _ ↦ by simp [laplaceCoeff_apply, hm]
    rw [h1, horizLap_const_mul, laplaceCoeff_apply]
    simp only [hmod, hm, ↓reduceIte, hdiv, pow_succ, Function.iterate_succ_apply', hfact]
    field_simp; ring

/-- Uniqueness of the vertical power-series expansion: any coefficient family `c` with `c 0 = f`,
`c 1 = F`, and the Laplace recurrence `(m + 2)(m + 1) c_{m+2} + horizLap β γ c_m = 0` must coincide
with `laplaceCoeff β γ f F` (`` and `` uniquely force ``). -/
theorem laplaceCoeff_unique_of_recurrence {β γ : ℝ} {f F : ℝ → ℝ → ℝ → ℝ}
    {c : ℕ → ℝ → ℝ → ℝ → ℝ} (hc0 : c 0 = f) (hc1 : c 1 = F)
    (hrec : ∀ (m : ℕ) (x y t : ℝ),
      ((m + 2) * (m + 1) : ℝ) * c (m + 2) x y t + horizLap β γ (c m) x y t = 0) :
    c = laplaceCoeff β γ f F := by
  have hall : ∀ n, c n = laplaceCoeff β γ f F n := fun n ↦ by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => rw [hc0, laplaceCoeff_zero]
      | 1 => rw [hc1, laplaceCoeff_one]
      | m + 2 =>
        have ihm : c m = laplaceCoeff β γ f F m := ih m (by omega)
        ext x y t
        have h1 := hrec m x y t
        have h2 := laplaceCoeff_add_two β γ f F m x y t
        rw [ihm] at h1
        exact mul_left_cancel₀ (by positivity : (((m + 2) * (m + 1) : ℝ)) ≠ 0) (by linarith)
  ext n x y t; rw [hall n]

/-! ### Truncated Velocity Potential `potentialTrunc` and Exact Derivative Sums -/

/-- Degree-`N` vertical power-series truncation of the velocity potential
$\sum_{m=0}^N z^m \phi^{(m)}(x, y, t)$ (``, ``). -/
noncomputable def potentialTrunc (N : ℕ) (β γ : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) :
    ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun x y z t ↦ ∑ m ∈ Finset.range (N + 1), zPowMul m (laplaceCoeff β γ f F m) x y z t

theorem potentialTrunc_def (N : ℕ) (β γ : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) :
    potentialTrunc N β γ f F =
      fun x y z t ↦ ∑ m ∈ Finset.range (N + 1), zPowMul m (laplaceCoeff β γ f F m) x y z t := rfl
@[simp, grind =] theorem potentialTrunc_apply (N : ℕ) (β γ : ℝ) (f F : ℝ → ℝ → ℝ → ℝ)
    (x y z t : ℝ) :
    potentialTrunc N β γ f F x y z t =
      ∑ m ∈ Finset.range (N + 1), zPowMul m (laplaceCoeff β γ f F m) x y z t := rfl

theorem potentialTrunc_zero (β γ : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    potentialTrunc 0 β γ f F x y z t = f x y t := by simp [potentialTrunc_apply]

theorem potentialTrunc_succ (N : ℕ) (β γ : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    potentialTrunc (N + 1) β γ f F x y z t =
      potentialTrunc N β γ f F x y z t + z ^ (N + 1) * laplaceCoeff β γ f F (N + 1) x y t := by
  simp [potentialTrunc_apply, Finset.sum_range_succ]

/-- Smoothness closure and linearity of `potentialTrunc` in `(f, F)`. -/
theorem IsSmooth3.potentialTrunc {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (N : ℕ) (β γ : ℝ) : IsSmooth4 (potentialTrunc N β γ f F) := by
  rw [potentialTrunc_def]
  exact IsSmooth4.finset_sum (Finset.range (N + 1)) fun m _ ↦ (hf.laplaceCoeff hF β γ m).zPowMul m

theorem potentialTrunc_const_mul (N : ℕ) (β γ c : ℝ) (f F : ℝ → ℝ → ℝ → ℝ) :
    potentialTrunc N β γ (fun x y t ↦ c * f x y t) (fun x y t ↦ c * F x y t) =
      fun x y z t ↦ c * potentialTrunc N β γ f F x y z t := by
  ext x y z t
  simp only [potentialTrunc_apply, laplaceCoeff_const_mul, zPowMul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem potentialTrunc_add {f₁ f₂ F₁ F₂ : ℝ → ℝ → ℝ → ℝ} (hf₁ : IsSmooth3 f₁) (hf₂ : IsSmooth3 f₂)
    (hF₁ : IsSmooth3 F₁) (hF₂ : IsSmooth3 F₂) (N : ℕ) (β γ : ℝ) :
    potentialTrunc N β γ (fun x y t ↦ f₁ x y t + f₂ x y t) (fun x y t ↦ F₁ x y t + F₂ x y t) =
      fun x y z t ↦ potentialTrunc N β γ f₁ F₁ x y z t + potentialTrunc N β γ f₂ F₂ x y z t := by
  ext x y z t
  simp only [potentialTrunc_apply, laplaceCoeff_add hf₁ hf₂ hF₁ hF₂, zPowMul_apply, mul_add,
    Finset.sum_add_distrib]

/-- Exact `Finset.range` sum formulas for `partial4X`, `partial4Y`, `partial4T`, and `partial4Z`
of `potentialTrunc N β γ f F`, together with commutation with differentiating `(f, F)`. -/
theorem partial4X_potentialTrunc {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (N : ℕ) (β γ : ℝ) :
    partial4X (potentialTrunc N β γ f F) =
      fun x y z t ↦ ∑ m ∈ Finset.range (N + 1),
        zPowMul m (partialX (laplaceCoeff β γ f F m)) x y z t := by
  rw [potentialTrunc_def,
    partial4X_finset_sum (Finset.range (N + 1)) fun m _ ↦ (hf.laplaceCoeff hF β γ m).zPowMul m]
  ext x y z t; simp only [partial4X_zPowMul]

theorem partial4X_potentialTrunc_eq {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (N : ℕ) (β γ : ℝ) :
    partial4X (potentialTrunc N β γ f F) = potentialTrunc N β γ (partialX f) (partialX F) := by
  rw [partial4X_potentialTrunc hf hF, potentialTrunc_def]
  ext x y z t; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [partialX_laplaceCoeff hf hF]

theorem partial4Y_potentialTrunc {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (N : ℕ) (β γ : ℝ) :
    partial4Y (potentialTrunc N β γ f F) =
      fun x y z t ↦ ∑ m ∈ Finset.range (N + 1),
        zPowMul m (partialY (laplaceCoeff β γ f F m)) x y z t := by
  rw [potentialTrunc_def,
    partial4Y_finset_sum (Finset.range (N + 1)) fun m _ ↦ (hf.laplaceCoeff hF β γ m).zPowMul m]
  ext x y z t; simp only [partial4Y_zPowMul]

theorem partial4Y_potentialTrunc_eq {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (N : ℕ) (β γ : ℝ) :
    partial4Y (potentialTrunc N β γ f F) = potentialTrunc N β γ (partialY f) (partialY F) := by
  rw [partial4Y_potentialTrunc hf hF, potentialTrunc_def]
  ext x y z t; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [partialY_laplaceCoeff hf hF]

theorem partial4T_potentialTrunc {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (N : ℕ) (β γ : ℝ) :
    partial4T (potentialTrunc N β γ f F) =
      fun x y z t ↦ ∑ m ∈ Finset.range (N + 1),
        zPowMul m (partialT (laplaceCoeff β γ f F m)) x y z t := by
  rw [potentialTrunc_def,
    partial4T_finset_sum (Finset.range (N + 1)) fun m _ ↦ (hf.laplaceCoeff hF β γ m).zPowMul m]
  ext x y z t; simp only [partial4T_zPowMul]

theorem partial4T_potentialTrunc_eq {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (N : ℕ) (β γ : ℝ) :
    partial4T (potentialTrunc N β γ f F) = potentialTrunc N β γ (partialT f) (partialT F) := by
  rw [partial4T_potentialTrunc hf hF, potentialTrunc_def]
  ext x y z t; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [partialT_laplaceCoeff hf hF]

theorem partial4Z_potentialTrunc {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (N : ℕ) (β γ : ℝ) :
    partial4Z (potentialTrunc N β γ f F) =
      fun x y z t ↦ ∑ m ∈ Finset.range N,
        zPowMul m (fun x y t ↦ ((m + 1) : ℝ) * laplaceCoeff β γ f F (m + 1) x y t) x y z t := by
  rw [potentialTrunc_def,
    partial4Z_finset_sum (Finset.range (N + 1)) fun m _ ↦ (hf.laplaceCoeff hF β γ m).zPowMul m]
  ext x y z t; rw [Finset.sum_range_succ']
  simp only [partial4Z_zPowMul, Nat.add_sub_cancel, zPowMul_apply, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero, zero_mul, mul_zero, add_zero]

theorem partial4Z_potentialTrunc_succ {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (N : ℕ) (β γ x y z t : ℝ) :
    partial4Z (potentialTrunc (N + 1) β γ f F) x y z t =
      partial4Z (potentialTrunc N β γ f F) x y z t +
        ((N + 1) : ℝ) * z ^ N * laplaceCoeff β γ f F (N + 1) x y t := by
  simp only [partial4Z_potentialTrunc hf hF, Finset.sum_range_succ, zPowMul_apply]; ring

/-- Exact `Finset.range` sum formulas for the pure second partial derivatives `φ_{xx}`, `φ_{yy}`,
and `φ_{zz}` of `potentialTrunc N β γ f F`. -/
theorem partial4X_partial4X_potentialTrunc {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f)
    (hF : IsSmooth3 F) (N : ℕ) (β γ : ℝ) :
    partial4X (partial4X (potentialTrunc N β γ f F)) =
      fun x y z t ↦ ∑ m ∈ Finset.range (N + 1),
        zPowMul m (deriv3 2 0 0 (laplaceCoeff β γ f F m)) x y z t := by
  rw [partial4X_potentialTrunc_eq hf hF, partial4X_potentialTrunc hf.partialX hF.partialX]
  ext x y z t; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← partialX_laplaceCoeff hf hF, deriv3_two_zero_zero]

theorem partial4Y_partial4Y_potentialTrunc {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f)
    (hF : IsSmooth3 F) (N : ℕ) (β γ : ℝ) :
    partial4Y (partial4Y (potentialTrunc N β γ f F)) =
      fun x y z t ↦ ∑ m ∈ Finset.range (N + 1),
        zPowMul m (deriv3 0 2 0 (laplaceCoeff β γ f F m)) x y z t := by
  rw [partial4Y_potentialTrunc_eq hf hF, partial4Y_potentialTrunc hf.partialY hF.partialY]
  ext x y z t; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← partialY_laplaceCoeff hf hF, deriv3_zero_two_zero]

theorem partial4Z_partial4Z_potentialTrunc {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f)
    (hF : IsSmooth3 F) (N : ℕ) (β γ : ℝ) :
    partial4Z (partial4Z (potentialTrunc N β γ f F)) =
      fun x y z t ↦ ∑ m ∈ Finset.range (N - 1),
        zPowMul m (fun x y t ↦ ((m + 2) * (m + 1) : ℝ) *
          laplaceCoeff β γ f F (m + 2) x y t) x y z t := by
  rw [partial4Z_potentialTrunc hf hF]
  cases N with
  | zero => ext x y z t; simp
  | succ K =>
    rw [partial4Z_finset_sum (Finset.range (K + 1)) fun m _ ↦
      ((hf.laplaceCoeff hF β γ (m + 1)).const_mul ((m + 1) : ℝ)).zPowMul m]
    ext x y z t; rw [Finset.sum_range_succ', Nat.add_sub_cancel]
    simp only [partial4Z_zPowMul, Nat.add_sub_cancel, zPowMul_apply, Nat.cast_zero, zero_mul,
      mul_zero, add_zero]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; push_cast; ring

/-! ### Exact Scaled-Laplace Telescoping Identity and Asymptotic Remainder Bounds -/

/-- Scaled Laplacian of the degree-0 truncation `potentialTrunc 0 β γ f F` equals
`horizLap β γ f`. -/
theorem scaledLaplace_potentialTrunc_zero {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f)
    (hF : IsSmooth3 F) (β γ x y z t : ℝ) :
    β * partial4X (partial4X (potentialTrunc 0 β γ f F)) x y z t +
      γ * partial4Y (partial4Y (potentialTrunc 0 β γ f F)) x y z t +
      partial4Z (partial4Z (potentialTrunc 0 β γ f F)) x y z t =
      horizLap β γ f x y t := by
  rw [partial4X_partial4X_potentialTrunc hf hF, partial4Y_partial4Y_potentialTrunc hf hF,
    partial4Z_partial4Z_potentialTrunc hf hF]
  simp [horizLap_apply, laplaceCoeff_zero]

/-- Exact scaled-Laplace telescoping identity (``, ``): for `N ≥ 1`,
substituting `potentialTrunc N β γ f F` into `β φ_{xx} + γ φ_{yy} + φ_{zz}` cancels all powers
`z^m` of degree `m < N - 1`, leaving only the top two terms of degrees `N - 1` and `N`. -/
theorem scaledLaplace_potentialTrunc {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    {N : ℕ} (hN : 1 ≤ N) (β γ x y z t : ℝ) :
    β * partial4X (partial4X (potentialTrunc N β γ f F)) x y z t +
      γ * partial4Y (partial4Y (potentialTrunc N β γ f F)) x y z t +
      partial4Z (partial4Z (potentialTrunc N β γ f F)) x y z t =
      zPowMul (N - 1) (horizLap β γ (laplaceCoeff β γ f F (N - 1))) x y z t +
        zPowMul N (horizLap β γ (laplaceCoeff β γ f F N)) x y z t := by
  rw [partial4X_partial4X_potentialTrunc hf hF, partial4Y_partial4Y_potentialTrunc hf hF,
    partial4Z_partial4Z_potentialTrunc hf hF]
  have hcomb :
      β * (∑ m ∈ Finset.range (N + 1), zPowMul m (deriv3 2 0 0 (laplaceCoeff β γ f F m)) x y z t) +
      γ * (∑ m ∈ Finset.range (N + 1), zPowMul m (deriv3 0 2 0 (laplaceCoeff β γ f F m)) x y z t) =
      ∑ m ∈ Finset.range (N + 1), zPowMul m (horizLap β γ (laplaceCoeff β γ f F m)) x y z t := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [zPowMul_apply, horizLap_apply]; ring
  rw [hcomb]
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Nat.add_sub_cancel, Finset.sum_range_succ, Finset.sum_range_succ]
  have htel :
      (∑ m ∈ Finset.range K, zPowMul m (horizLap β γ (laplaceCoeff β γ f F m)) x y z t) +
      (∑ m ∈ Finset.range K, zPowMul m (fun x y t ↦ ((m + 2) * (m + 1) : ℝ) *
        laplaceCoeff β γ f F (m + 2) x y t) x y z t) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp only [zPowMul_apply]
    linear_combination z ^ m * laplaceCoeff_add_two β γ f F m x y t
  linarith

private lemma iterate_horizLap_param_decomp {B₀ G₀ : ℝ → ℝ} (hB : Continuous B₀)
    (hG : Continuous G₀) {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) :
    ∀ m : ℕ, ∃ (K : ℕ) (c : ℕ → ℝ → ℝ) (u : ℕ → ℝ → ℝ → ℝ → ℝ),
      (∀ i < K, Continuous (c i)) ∧ (∀ i < K, IsSmooth3 (u i)) ∧
      ∀ ε, (horizLap (B₀ ε) (G₀ ε))^[m] g =
        fun x y t ↦ ∑ i ∈ Finset.range K, c i ε * u i x y t
  | 0 => ⟨1, fun _ _ ↦ 1, fun _ ↦ g, fun _ _ ↦ continuous_const, fun _ _ ↦ hg,
      fun _ ↦ ext3 fun _ _ _ ↦ by simp⟩
  | m + 1 => by
    obtain ⟨K, c, u, hc, hu, hsum⟩ := iterate_horizLap_param_decomp hB hG hg m
    refine ⟨K + K,
      fun j ε ↦ if j < K then B₀ ε * c j ε else G₀ ε * c (j - K) ε,
      fun j ↦ if j < K then deriv3 2 0 0 (u j) else deriv3 0 2 0 (u (j - K)), ?_, ?_, ?_⟩
    · intro j hj
      by_cases hlt : j < K
      · simp only [hlt, ↓reduceIte]; exact hB.mul (hc j hlt)
      · simp only [hlt, ↓reduceIte]; exact hG.mul (hc (j - K) (by omega))
    · intro j hj
      by_cases hlt : j < K
      · simpa [hlt] using (hu j hlt).deriv3 2 0 0
      · simpa [hlt] using (hu (j - K) (by omega)).deriv3 0 2 0
    · intro ε
      rw [Function.iterate_succ_apply', hsum ε]
      have hsm : ∀ i ∈ Finset.range K, IsSmooth3 (fun x y t ↦ c i ε * u i x y t) := fun i hi ↦
        (hu i (Finset.mem_range.mp hi)).const_mul (c i ε)
      ext x y t
      rw [horizLap_eq_partial, partialX_finset_sum (Finset.range K) hsm,
        partialX_finset_sum_apply (Finset.range K) fun i hi ↦ (hsm i hi).partialX,
        partialY_finset_sum (Finset.range K) hsm,
        partialY_finset_sum_apply (Finset.range K) fun i hi ↦ (hsm i hi).partialY,
        Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i hi ↦ ?_
      · have hlt : i < K := Finset.mem_range.mp hi
        simp only [hlt, ↓reduceIte, partialX_const_mul, ← deriv3_two_zero_zero]; ring
      · have hnlt : ¬ K + i < K := by omega
        simp only [hnlt, ↓reduceIte, Nat.add_sub_cancel_left, partialY_const_mul,
          ← deriv3_zero_two_zero]; ring

private lemma continuous_iterate_horizLap_param {B₀ G₀ : ℝ → ℝ} (hB : Continuous B₀)
    (hG : Continuous G₀) {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (m : ℕ) (x y t : ℝ) :
    Continuous (fun ε ↦ (horizLap (B₀ ε) (G₀ ε))^[m] g x y t) := by
  obtain ⟨K, c, u, hc, _, hsum⟩ := iterate_horizLap_param_decomp hB hG hg m
  have heq : (fun ε ↦ (horizLap (B₀ ε) (G₀ ε))^[m] g x y t) =
      fun ε ↦ ∑ i ∈ Finset.range K, c i ε * u i x y t := by ext ε; rw [hsum ε]
  rw [heq]
  have hsum_cont : ∀ n ≤ K, Continuous (fun ε ↦ ∑ i ∈ Finset.range n, c i ε * u i x y t) := by
    intro n hn
    induction n with
    | zero => simpa using continuous_const
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact (ih (by omega)).add ((hc k (by omega)).mul continuous_const)
  exact hsum_cont K le_rfl

private lemma horizLap_laplaceCoeff_scale {B₀ G₀ : ℝ → ℝ} (p m q : ℕ)
    (f F₁ : ℝ → ℝ → ℝ → ℝ) (ε x y t : ℝ) :
    horizLap (ε ^ p * B₀ ε) (ε ^ p * G₀ ε)
      (laplaceCoeff (ε ^ p * B₀ ε) (ε ^ p * G₀ ε) f (fun x y t ↦ ε ^ q * F₁ x y t) m) x y t =
      ((-1 : ℝ) ^ (m / 2) / (m.factorial : ℝ)) *
        if m % 2 = 0 then
          ε ^ (p * (m / 2 + 1)) * (horizLap (B₀ ε) (G₀ ε))^[m / 2 + 1] f x y t
        else
          ε ^ (p * (m / 2 + 1) + q) * (horizLap (B₀ ε) (G₀ ε))^[m / 2 + 1] F₁ x y t := by
  by_cases hm : m % 2 = 0
  · have h1 : laplaceCoeff (ε ^ p * B₀ ε) (ε ^ p * G₀ ε) f (fun x y t ↦ ε ^ q * F₁ x y t) m =
        fun x y t ↦ ((-1 : ℝ) ^ (m / 2) / (m.factorial : ℝ)) *
          (horizLap (ε ^ p * B₀ ε) (ε ^ p * G₀ ε))^[m / 2] f x y t :=
      ext3 fun _ _ _ ↦ by simp [laplaceCoeff_apply, hm]
    rw [h1, horizLap_const_mul]; simp only [hm, ↓reduceIte]
    have hstep : horizLap (ε ^ p * B₀ ε) (ε ^ p * G₀ ε)
        ((horizLap (ε ^ p * B₀ ε) (ε ^ p * G₀ ε))^[m / 2] f) x y t =
        (horizLap (ε ^ p * B₀ ε) (ε ^ p * G₀ ε))^[m / 2 + 1] f x y t := by
      rw [Function.iterate_succ_apply']
    rw [hstep, iterate_horizLap_mul, ← pow_mul]
  · have h1 : laplaceCoeff (ε ^ p * B₀ ε) (ε ^ p * G₀ ε) f (fun x y t ↦ ε ^ q * F₁ x y t) m =
        fun x y t ↦ ((-1 : ℝ) ^ (m / 2) / (m.factorial : ℝ)) *
          (horizLap (ε ^ p * B₀ ε) (ε ^ p * G₀ ε))^[m / 2] (fun x y t ↦ ε ^ q * F₁ x y t) x y t :=
      ext3 fun _ _ _ ↦ by simp [laplaceCoeff_apply, hm]
    rw [h1, horizLap_const_mul]; simp only [hm, ↓reduceIte]
    have hstep : horizLap (ε ^ p * B₀ ε) (ε ^ p * G₀ ε)
        ((horizLap (ε ^ p * B₀ ε) (ε ^ p * G₀ ε))^[m / 2] (fun x y t ↦ ε ^ q * F₁ x y t)) x y t =
        (horizLap (ε ^ p * B₀ ε) (ε ^ p * G₀ ε))^[m / 2 + 1] (fun x y t ↦ ε ^ q * F₁ x y t) x y t :=
      by rw [Function.iterate_succ_apply']
    rw [hstep, iterate_horizLap_const_mul, iterate_horizLap_mul, ← pow_mul, pow_add]; ring

private lemma scaledLaplace_potentialTrunc_five_isBigO_gen {B₀ G₀ ζ : ℝ → ℝ}
    (hB : Continuous B₀) (hG : Continuous G₀) (hζ : ContinuousAt ζ 0) (p : ℕ)
    {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F) (x y t : ℝ) :
    (fun ε ↦
      (ε ^ p * B₀ ε) *
        partial4X (partial4X (potentialTrunc 5 (ε ^ p * B₀ ε) (ε ^ p * G₀ ε) f F)) x y (ζ ε) t +
      (ε ^ p * G₀ ε) *
        partial4Y (partial4Y (potentialTrunc 5 (ε ^ p * B₀ ε) (ε ^ p * G₀ ε) f F)) x y (ζ ε) t +
      partial4Z (partial4Z (potentialTrunc 5 (ε ^ p * B₀ ε) (ε ^ p * G₀ ε) f F)) x y (ζ ε) t)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (3 * p)) := by
  refine isBigO_pow_nhdsGT_of_eq_mul
    (Q := fun ε ↦
      ζ ε ^ 4 * (((-1 : ℝ) ^ 2 / ((4 : ℕ).factorial : ℝ)) *
        (horizLap (B₀ ε) (G₀ ε))^[3] f x y t) +
      ζ ε ^ 5 * (((-1 : ℝ) ^ 2 / ((5 : ℕ).factorial : ℝ)) *
        (horizLap (B₀ ε) (G₀ ε))^[3] F x y t)) ?_ ?_
  · have hcf := (continuous_iterate_horizLap_param hB hG hf 3 x y t).continuousAt (x := 0)
    have hcF := (continuous_iterate_horizLap_param hB hG hF 3 x y t).continuousAt (x := 0)
    exact ((hζ.pow 4).mul (continuousAt_const.mul hcf)).add
      ((hζ.pow 5).mul (continuousAt_const.mul hcF))
  · intro ε _
    rw [scaledLaplace_potentialTrunc hf hF (by omega)]
    have hF1 : F = fun x y t ↦ ε ^ 0 * F x y t := ext3 fun _ _ _ ↦ by simp
    conv_lhs => rw [hF1]
    simp only [Nat.reduceSub, zPowMul_apply, horizLap_laplaceCoeff_scale]; norm_num; ring

private lemma scaledLaplace_potentialTrunc_six_isBigO_gen {B₀ G₀ ζ : ℝ → ℝ}
    (hB : Continuous B₀) (hG : Continuous G₀) (hζ : ContinuousAt ζ 0) (p q k : ℕ)
    (hk1 : k ≤ p * 3 + q) (hk2 : k ≤ p * 4)
    {f F₁ : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF₁ : IsSmooth3 F₁) (x y t : ℝ) :
    (fun ε ↦
      (ε ^ p * B₀ ε) * partial4X (partial4X (potentialTrunc 6 (ε ^ p * B₀ ε) (ε ^ p * G₀ ε)
        f (fun x y t ↦ ε ^ q * F₁ x y t))) x y (ζ ε) t +
      (ε ^ p * G₀ ε) * partial4Y (partial4Y (potentialTrunc 6 (ε ^ p * B₀ ε) (ε ^ p * G₀ ε)
        f (fun x y t ↦ ε ^ q * F₁ x y t))) x y (ζ ε) t +
      partial4Z (partial4Z (potentialTrunc 6 (ε ^ p * B₀ ε) (ε ^ p * G₀ ε)
        f (fun x y t ↦ ε ^ q * F₁ x y t))) x y (ζ ε) t)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ k) := by
  refine isBigO_pow_nhdsGT_of_eq_mul
    (Q := fun ε ↦
      ζ ε ^ 5 * (((-1 : ℝ) ^ 2 / ((5 : ℕ).factorial : ℝ)) *
        ε ^ (p * 3 + q - k) * (horizLap (B₀ ε) (G₀ ε))^[3] F₁ x y t) +
      ζ ε ^ 6 * (((-1 : ℝ) ^ 3 / ((6 : ℕ).factorial : ℝ)) *
        ε ^ (p * 4 - k) * (horizLap (B₀ ε) (G₀ ε))^[4] f x y t)) ?_ ?_
  · have hc1 : ContinuousAt (fun ε : ℝ ↦ ε ^ (p * 3 + q - k)) 0 := (continuous_pow _).continuousAt
    have hc2 : ContinuousAt (fun ε : ℝ ↦ ε ^ (p * 4 - k)) 0 := (continuous_pow _).continuousAt
    have hcf := (continuous_iterate_horizLap_param hB hG hf 4 x y t).continuousAt (x := 0)
    have hcF := (continuous_iterate_horizLap_param hB hG hF₁ 3 x y t).continuousAt (x := 0)
    exact ((hζ.pow 5).mul ((continuousAt_const.mul hc1).mul hcF)).add
      ((hζ.pow 6).mul ((continuousAt_const.mul hc2).mul hcf))
  · intro ε _
    rw [scaledLaplace_potentialTrunc hf (hF₁.const_mul (ε ^ q)) (by omega)]
    simp only [Nat.reduceSub, zPowMul_apply, horizLap_laplaceCoeff_scale]
    have hp1 : ε ^ (p * (5 / 2 + 1) + q) = ε ^ k * ε ^ (p * 3 + q - k) := by
      rw [← pow_add]; congr 1; omega
    have hp2 : ε ^ (p * (6 / 2 + 1)) = ε ^ k * ε ^ (p * 4 - k) := by
      rw [← pow_add]; congr 1; omega
    have hmod5 : (5 : ℕ) % 2 = 1 := rfl
    simp only [hmod5, one_ne_zero, ↓reduceIte, hp1, hp2]; norm_num; ring

/-- Scaled Laplacian of `potentialTrunc 5` is `O(ε ^ 3)` under `(β, γ) = (ε, G ε)` and
`(ε, G ε²)`, and `O(ε ^ 6)` under `(B ε², G ε²)` on `𝓝[>] (0 : ℝ)`. -/
theorem scaledLaplace_potentialTrunc_five_isBigO_sameOrder {ζ : ℝ → ℝ} (hζ : ContinuousAt ζ 0)
    {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F) (G x y t : ℝ) :
    (fun ε ↦ ε * partial4X (partial4X (potentialTrunc 5 ε (G * ε) f F)) x y (ζ ε) t +
      (G * ε) * partial4Y (partial4Y (potentialTrunc 5 ε (G * ε) f F)) x y (ζ ε) t +
      partial4Z (partial4Z (potentialTrunc 5 ε (G * ε) f F)) x y (ζ ε) t)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3) := by
  simpa only [pow_one, mul_one, mul_comm _ G] using
    scaledLaplace_potentialTrunc_five_isBigO_gen (B₀ := fun _ ↦ 1) (G₀ := fun _ ↦ G)
      continuous_const continuous_const hζ 1 hf hF x y t

theorem scaledLaplace_potentialTrunc_five_isBigO_transverseSq {ζ : ℝ → ℝ} (hζ : ContinuousAt ζ 0)
    {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F) (G x y t : ℝ) :
    (fun ε ↦ ε * partial4X (partial4X (potentialTrunc 5 ε (G * ε ^ 2) f F)) x y (ζ ε) t +
      (G * ε ^ 2) * partial4Y (partial4Y (potentialTrunc 5 ε (G * ε ^ 2) f F)) x y (ζ ε) t +
      partial4Z (partial4Z (potentialTrunc 5 ε (G * ε ^ 2) f F)) x y (ζ ε) t)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3) := by
  have hcongr : ∀ ε, ε * (G * ε) = G * ε ^ 2 := fun ε ↦ by ring
  simpa only [pow_one, mul_one, hcongr] using
    scaledLaplace_potentialTrunc_five_isBigO_gen (B₀ := fun _ ↦ 1) (G₀ := fun ε ↦ G * ε)
      continuous_const (continuous_const.mul continuous_id) hζ 1 hf hF x y t

theorem scaledLaplace_potentialTrunc_five_isBigO_dispSq {ζ : ℝ → ℝ} (hζ : ContinuousAt ζ 0)
    {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F) (B G x y t : ℝ) :
    (fun ε ↦
      (B * ε ^ 2) * partial4X (partial4X (potentialTrunc 5 (B * ε ^ 2) (G * ε ^ 2) f F)) x y (ζ ε) t
        + (G * ε ^ 2) *
          partial4Y (partial4Y (potentialTrunc 5 (B * ε ^ 2) (G * ε ^ 2) f F)) x y (ζ ε) t
        + partial4Z (partial4Z (potentialTrunc 5 (B * ε ^ 2) (G * ε ^ 2) f F)) x y (ζ ε) t)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 6) := by
  simpa only [mul_comm (_ ^ 2)] using
    scaledLaplace_potentialTrunc_five_isBigO_gen (B₀ := fun _ ↦ B) (G₀ := fun _ ↦ G)
      continuous_const continuous_const hζ 2 hf hF x y t

/-- Scaled Laplacian of `potentialTrunc 6` is `O(ε ^ 3)` (or `O(ε ^ 4)` when `F = ε * F₁`) under
`(ε, G ε)` and `(ε, G ε²)`, and `O(ε ^ 6)` (or `O(ε ^ 8)` when `F = ε ^ 2 * F₁`) under
`(B ε², G ε²)` on `𝓝[>] (0 : ℝ)`. -/
theorem scaledLaplace_potentialTrunc_six_isBigO_sameOrder {ζ : ℝ → ℝ} (hζ : ContinuousAt ζ 0)
    {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F) (G x y t : ℝ) :
    (fun ε ↦ ε * partial4X (partial4X (potentialTrunc 6 ε (G * ε) f F)) x y (ζ ε) t +
      (G * ε) * partial4Y (partial4Y (potentialTrunc 6 ε (G * ε) f F)) x y (ζ ε) t +
      partial4Z (partial4Z (potentialTrunc 6 ε (G * ε) f F)) x y (ζ ε) t)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3) := by
  simpa only [pow_one, pow_zero, one_mul, mul_one, mul_comm _ G] using
    scaledLaplace_potentialTrunc_six_isBigO_gen (B₀ := fun _ ↦ 1) (G₀ := fun _ ↦ G)
      continuous_const continuous_const hζ 1 0 3 (by omega) (by omega) hf hF x y t

theorem scaledLaplace_potentialTrunc_six_scaledF_isBigO_sameOrder {ζ : ℝ → ℝ}
    (hζ : ContinuousAt ζ 0) {f F₁ : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF₁ : IsSmooth3 F₁)
    (G x y t : ℝ) :
    (fun ε ↦
      let φ := potentialTrunc 6 ε (G * ε) f (fun x y t ↦ ε * F₁ x y t)
      ε * partial4X (partial4X φ) x y (ζ ε) t + (G * ε) * partial4Y (partial4Y φ) x y (ζ ε) t +
        partial4Z (partial4Z φ) x y (ζ ε) t)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 4) := by
  simpa only [pow_one, mul_one, mul_comm _ G] using
    scaledLaplace_potentialTrunc_six_isBigO_gen (B₀ := fun _ ↦ 1) (G₀ := fun _ ↦ G)
      continuous_const continuous_const hζ 1 1 4 (by omega) (by omega) hf hF₁ x y t

theorem scaledLaplace_potentialTrunc_six_isBigO_transverseSq {ζ : ℝ → ℝ} (hζ : ContinuousAt ζ 0)
    {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F) (G x y t : ℝ) :
    (fun ε ↦ ε * partial4X (partial4X (potentialTrunc 6 ε (G * ε ^ 2) f F)) x y (ζ ε) t +
      (G * ε ^ 2) * partial4Y (partial4Y (potentialTrunc 6 ε (G * ε ^ 2) f F)) x y (ζ ε) t +
      partial4Z (partial4Z (potentialTrunc 6 ε (G * ε ^ 2) f F)) x y (ζ ε) t)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3) := by
  have hcongr : ∀ ε, ε * (G * ε) = G * ε ^ 2 := fun ε ↦ by ring
  simpa only [pow_one, pow_zero, one_mul, mul_one, hcongr] using
    scaledLaplace_potentialTrunc_six_isBigO_gen (B₀ := fun _ ↦ 1) (G₀ := fun ε ↦ G * ε)
      continuous_const (continuous_const.mul continuous_id) hζ 1 0 3 (by omega) (by omega)
      hf hF x y t

theorem scaledLaplace_potentialTrunc_six_scaledF_isBigO_transverseSq {ζ : ℝ → ℝ}
    (hζ : ContinuousAt ζ 0) {f F₁ : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF₁ : IsSmooth3 F₁)
    (G x y t : ℝ) :
    (fun ε ↦
      let φ := potentialTrunc 6 ε (G * ε ^ 2) f (fun x y t ↦ ε * F₁ x y t)
      ε * partial4X (partial4X φ) x y (ζ ε) t +
        (G * ε ^ 2) * partial4Y (partial4Y φ) x y (ζ ε) t +
        partial4Z (partial4Z φ) x y (ζ ε) t)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 4) := by
  have hcongr : ∀ ε, ε * (G * ε) = G * ε ^ 2 := fun ε ↦ by ring
  simpa only [pow_one, mul_one, hcongr] using
    scaledLaplace_potentialTrunc_six_isBigO_gen (B₀ := fun _ ↦ 1) (G₀ := fun ε ↦ G * ε)
      continuous_const (continuous_const.mul continuous_id) hζ 1 1 4 (by omega) (by omega)
      hf hF₁ x y t

theorem scaledLaplace_potentialTrunc_six_isBigO_dispSq {ζ : ℝ → ℝ} (hζ : ContinuousAt ζ 0)
    {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F) (B G x y t : ℝ) :
    (fun ε ↦
      let φ := potentialTrunc 6 (B * ε ^ 2) (G * ε ^ 2) f F
      (B * ε ^ 2) * partial4X (partial4X φ) x y (ζ ε) t +
        (G * ε ^ 2) * partial4Y (partial4Y φ) x y (ζ ε) t +
        partial4Z (partial4Z φ) x y (ζ ε) t)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 6) := by
  simpa only [pow_zero, one_mul, mul_comm (_ ^ 2)] using
    scaledLaplace_potentialTrunc_six_isBigO_gen (B₀ := fun _ ↦ B) (G₀ := fun _ ↦ G)
      continuous_const continuous_const hζ 2 0 6 (by omega) (by omega) hf hF x y t

theorem scaledLaplace_potentialTrunc_six_scaledF_isBigO_dispSq {ζ : ℝ → ℝ}
    (hζ : ContinuousAt ζ 0) {f F₁ : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF₁ : IsSmooth3 F₁)
    (B G x y t : ℝ) :
    (fun ε ↦
      let φ := potentialTrunc 6 (B * ε ^ 2) (G * ε ^ 2) f (fun x y t ↦ ε ^ 2 * F₁ x y t)
      (B * ε ^ 2) * partial4X (partial4X φ) x y (ζ ε) t +
        (G * ε ^ 2) * partial4Y (partial4Y φ) x y (ζ ε) t +
        partial4Z (partial4Z φ) x y (ζ ε) t)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 8) := by
  simpa only [mul_comm (_ ^ 2)] using
    scaledLaplace_potentialTrunc_six_isBigO_gen (B₀ := fun _ ↦ B) (G₀ := fun _ ↦ G)
      continuous_const continuous_const hζ 2 2 8 (by omega) (by omega) hf hF₁ x y t

/-! ### Explicit Potential Expansions (``) and Evaluated Derivatives (`N = 4..7`) -/

/-- Explicit expansion of `potentialTrunc 4 β γ f F` (used in `` of Section 3). -/
theorem potentialTrunc_four_eq {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f)
    (F : ℝ → ℝ → ℝ → ℝ) (β γ x y z t : ℝ) :
    potentialTrunc 4 β γ f F x y z t =
      f x y t - (1 / 2) * z ^ 2 * (β * deriv3 2 0 0 f x y t + γ * deriv3 0 2 0 f x y t) +
        (1 / 24) * z ^ 4 * (β ^ 2 * deriv3 4 0 0 f x y t + 2 * β * γ * deriv3 2 2 0 f x y t +
          γ ^ 2 * deriv3 0 4 0 f x y t) +
        z * F x y t - (1 / 6) * z ^ 3 * (β * deriv3 2 0 0 F x y t + γ * deriv3 0 2 0 F x y t) := by
  rw [potentialTrunc_succ, potentialTrunc_succ, potentialTrunc_succ, potentialTrunc_succ,
    potentialTrunc_zero, laplaceCoeff_one, laplaceCoeff_two, laplaceCoeff_three,
    laplaceCoeff_four hf]
  ring

/-- Explicit degree-5 velocity potential expansion matching equation `` in Section 2. -/
theorem potentialTrunc_five_eq {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ x y z t : ℝ) :
    potentialTrunc 5 β γ f F x y z t =
      f x y t - (1 / 2) * z ^ 2 * (β * deriv3 2 0 0 f x y t + γ * deriv3 0 2 0 f x y t) +
        (1 / 24) * z ^ 4 * (β ^ 2 * deriv3 4 0 0 f x y t + 2 * β * γ * deriv3 2 2 0 f x y t +
          γ ^ 2 * deriv3 0 4 0 f x y t) +
        z * F x y t - (1 / 6) * z ^ 3 * (β * deriv3 2 0 0 F x y t + γ * deriv3 0 2 0 F x y t) +
        (1 / 120) * z ^ 5 * (β ^ 2 * deriv3 4 0 0 F x y t + 2 * β * γ * deriv3 2 2 0 F x y t +
          γ ^ 2 * deriv3 0 4 0 F x y t) := by
  rw [potentialTrunc_succ, potentialTrunc_four_eq hf, laplaceCoeff_five hF]; ring

/-- Explicit degree-6 velocity potential expansion including the `-1/720 z^6` sixth-derivative
dispersion term required in Sections 4 and 5. -/
theorem potentialTrunc_six_eq {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ x y z t : ℝ) :
    potentialTrunc 6 β γ f F x y z t =
      f x y t - (1 / 2) * z ^ 2 * (β * deriv3 2 0 0 f x y t + γ * deriv3 0 2 0 f x y t) +
        (1 / 24) * z ^ 4 * (β ^ 2 * deriv3 4 0 0 f x y t + 2 * β * γ * deriv3 2 2 0 f x y t +
          γ ^ 2 * deriv3 0 4 0 f x y t) -
        (1 / 720) * z ^ 6 * (β ^ 3 * deriv3 6 0 0 f x y t + 3 * β ^ 2 * γ * deriv3 4 2 0 f x y t +
          3 * β * γ ^ 2 * deriv3 2 4 0 f x y t + γ ^ 3 * deriv3 0 6 0 f x y t) +
        z * F x y t - (1 / 6) * z ^ 3 * (β * deriv3 2 0 0 F x y t + γ * deriv3 0 2 0 F x y t) +
        (1 / 120) * z ^ 5 * (β ^ 2 * deriv3 4 0 0 F x y t + 2 * β * γ * deriv3 2 2 0 F x y t +
          γ ^ 2 * deriv3 0 4 0 F x y t) := by
  rw [potentialTrunc_succ, potentialTrunc_five_eq hf hF, laplaceCoeff_six hf]; ring

/-- Explicit degree-7 velocity potential expansion. -/
theorem potentialTrunc_seven_eq {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ x y z t : ℝ) :
    potentialTrunc 7 β γ f F x y z t =
      f x y t - (1 / 2) * z ^ 2 * (β * deriv3 2 0 0 f x y t + γ * deriv3 0 2 0 f x y t) +
        (1 / 24) * z ^ 4 * (β ^ 2 * deriv3 4 0 0 f x y t + 2 * β * γ * deriv3 2 2 0 f x y t +
          γ ^ 2 * deriv3 0 4 0 f x y t) -
        (1 / 720) * z ^ 6 * (β ^ 3 * deriv3 6 0 0 f x y t + 3 * β ^ 2 * γ * deriv3 4 2 0 f x y t +
          3 * β * γ ^ 2 * deriv3 2 4 0 f x y t + γ ^ 3 * deriv3 0 6 0 f x y t) +
        z * F x y t - (1 / 6) * z ^ 3 * (β * deriv3 2 0 0 F x y t + γ * deriv3 0 2 0 F x y t) +
        (1 / 120) * z ^ 5 * (β ^ 2 * deriv3 4 0 0 F x y t + 2 * β * γ * deriv3 2 2 0 F x y t +
          γ ^ 2 * deriv3 0 4 0 F x y t) -
        (1 / 5040) * z ^ 7 * (β ^ 3 * deriv3 6 0 0 F x y t + 3 * β ^ 2 * γ * deriv3 4 2 0 F x y t +
          3 * β * γ ^ 2 * deriv3 2 4 0 F x y t + γ ^ 3 * deriv3 0 6 0 F x y t) := by
  rw [potentialTrunc_succ, potentialTrunc_six_eq hf hF, laplaceCoeff_seven hF]; ring

/-- Evaluated `partial4X` of `potentialTrunc` for degrees `4`, `5`, `6`, `7`. -/
theorem partial4X_potentialTrunc_four {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ x y z t : ℝ) :
    partial4X (potentialTrunc 4 β γ f F) x y z t =
      partialX f x y t - (1 / 2) * z ^ 2 * (β * deriv3 3 0 0 f x y t + γ * deriv3 1 2 0 f x y t) +
        (1 / 24) * z ^ 4 * (β ^ 2 * deriv3 5 0 0 f x y t + 2 * β * γ * deriv3 3 2 0 f x y t +
          γ ^ 2 * deriv3 1 4 0 f x y t) + z * partialX F x y t -
        (1 / 6) * z ^ 3 * (β * deriv3 3 0 0 F x y t + γ * deriv3 1 2 0 F x y t) := by
  rw [partial4X_potentialTrunc_eq hf hF, potentialTrunc_four_eq hf.partialX]
  simp only [deriv3_partialX hf, deriv3_partialX hF]

theorem partial4X_potentialTrunc_five {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ x y z t : ℝ) :
    partial4X (potentialTrunc 5 β γ f F) x y z t =
      partialX f x y t - (1 / 2) * z ^ 2 * (β * deriv3 3 0 0 f x y t + γ * deriv3 1 2 0 f x y t) +
        (1 / 24) * z ^ 4 * (β ^ 2 * deriv3 5 0 0 f x y t + 2 * β * γ * deriv3 3 2 0 f x y t +
          γ ^ 2 * deriv3 1 4 0 f x y t) + z * partialX F x y t -
        (1 / 6) * z ^ 3 * (β * deriv3 3 0 0 F x y t + γ * deriv3 1 2 0 F x y t) +
        (1 / 120) * z ^ 5 * (β ^ 2 * deriv3 5 0 0 F x y t + 2 * β * γ * deriv3 3 2 0 F x y t +
          γ ^ 2 * deriv3 1 4 0 F x y t) := by
  rw [partial4X_potentialTrunc_eq hf hF, potentialTrunc_five_eq hf.partialX hF.partialX]
  simp only [deriv3_partialX hf, deriv3_partialX hF]

theorem partial4X_potentialTrunc_six {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ x y z t : ℝ) :
    partial4X (potentialTrunc 6 β γ f F) x y z t =
      partialX f x y t - (1 / 2) * z ^ 2 * (β * deriv3 3 0 0 f x y t + γ * deriv3 1 2 0 f x y t) +
        (1 / 24) * z ^ 4 * (β ^ 2 * deriv3 5 0 0 f x y t + 2 * β * γ * deriv3 3 2 0 f x y t +
          γ ^ 2 * deriv3 1 4 0 f x y t) -
        (1 / 720) * z ^ 6 * (β ^ 3 * deriv3 7 0 0 f x y t + 3 * β ^ 2 * γ * deriv3 5 2 0 f x y t +
          3 * β * γ ^ 2 * deriv3 3 4 0 f x y t + γ ^ 3 * deriv3 1 6 0 f x y t) +
        z * partialX F x y t -
        (1 / 6) * z ^ 3 * (β * deriv3 3 0 0 F x y t + γ * deriv3 1 2 0 F x y t) +
        (1 / 120) * z ^ 5 * (β ^ 2 * deriv3 5 0 0 F x y t + 2 * β * γ * deriv3 3 2 0 F x y t +
          γ ^ 2 * deriv3 1 4 0 F x y t) := by
  rw [partial4X_potentialTrunc_eq hf hF, potentialTrunc_six_eq hf.partialX hF.partialX]
  simp only [deriv3_partialX hf, deriv3_partialX hF]

theorem partial4X_potentialTrunc_seven {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ x y z t : ℝ) :
    partial4X (potentialTrunc 7 β γ f F) x y z t =
      partialX f x y t - (1 / 2) * z ^ 2 * (β * deriv3 3 0 0 f x y t + γ * deriv3 1 2 0 f x y t) +
        (1 / 24) * z ^ 4 * (β ^ 2 * deriv3 5 0 0 f x y t + 2 * β * γ * deriv3 3 2 0 f x y t +
          γ ^ 2 * deriv3 1 4 0 f x y t) -
        (1 / 720) * z ^ 6 * (β ^ 3 * deriv3 7 0 0 f x y t + 3 * β ^ 2 * γ * deriv3 5 2 0 f x y t +
          3 * β * γ ^ 2 * deriv3 3 4 0 f x y t + γ ^ 3 * deriv3 1 6 0 f x y t) +
        z * partialX F x y t -
        (1 / 6) * z ^ 3 * (β * deriv3 3 0 0 F x y t + γ * deriv3 1 2 0 F x y t) +
        (1 / 120) * z ^ 5 * (β ^ 2 * deriv3 5 0 0 F x y t + 2 * β * γ * deriv3 3 2 0 F x y t +
          γ ^ 2 * deriv3 1 4 0 F x y t) -
        (1 / 5040) * z ^ 7 * (β ^ 3 * deriv3 7 0 0 F x y t + 3 * β ^ 2 * γ * deriv3 5 2 0 F x y t +
          3 * β * γ ^ 2 * deriv3 3 4 0 F x y t + γ ^ 3 * deriv3 1 6 0 F x y t) := by
  rw [partial4X_potentialTrunc_eq hf hF, potentialTrunc_seven_eq hf.partialX hF.partialX]
  simp only [deriv3_partialX hf, deriv3_partialX hF]

/-- Evaluated `partial4Y` of `potentialTrunc` for degrees `4`, `5`, `6`, `7`. -/
theorem partial4Y_potentialTrunc_four {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ x y z t : ℝ) :
    partial4Y (potentialTrunc 4 β γ f F) x y z t =
      partialY f x y t - (1 / 2) * z ^ 2 * (β * deriv3 2 1 0 f x y t + γ * deriv3 0 3 0 f x y t) +
        (1 / 24) * z ^ 4 * (β ^ 2 * deriv3 4 1 0 f x y t + 2 * β * γ * deriv3 2 3 0 f x y t +
          γ ^ 2 * deriv3 0 5 0 f x y t) + z * partialY F x y t -
        (1 / 6) * z ^ 3 * (β * deriv3 2 1 0 F x y t + γ * deriv3 0 3 0 F x y t) := by
  rw [partial4Y_potentialTrunc_eq hf hF, potentialTrunc_four_eq hf.partialY]
  simp only [deriv3_partialY hf, deriv3_partialY hF]

theorem partial4Y_potentialTrunc_five {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ x y z t : ℝ) :
    partial4Y (potentialTrunc 5 β γ f F) x y z t =
      partialY f x y t - (1 / 2) * z ^ 2 * (β * deriv3 2 1 0 f x y t + γ * deriv3 0 3 0 f x y t) +
        (1 / 24) * z ^ 4 * (β ^ 2 * deriv3 4 1 0 f x y t + 2 * β * γ * deriv3 2 3 0 f x y t +
          γ ^ 2 * deriv3 0 5 0 f x y t) + z * partialY F x y t -
        (1 / 6) * z ^ 3 * (β * deriv3 2 1 0 F x y t + γ * deriv3 0 3 0 F x y t) +
        (1 / 120) * z ^ 5 * (β ^ 2 * deriv3 4 1 0 F x y t + 2 * β * γ * deriv3 2 3 0 F x y t +
          γ ^ 2 * deriv3 0 5 0 F x y t) := by
  rw [partial4Y_potentialTrunc_eq hf hF, potentialTrunc_five_eq hf.partialY hF.partialY]
  simp only [deriv3_partialY hf, deriv3_partialY hF]

theorem partial4Y_potentialTrunc_six {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ x y z t : ℝ) :
    partial4Y (potentialTrunc 6 β γ f F) x y z t =
      partialY f x y t - (1 / 2) * z ^ 2 * (β * deriv3 2 1 0 f x y t + γ * deriv3 0 3 0 f x y t) +
        (1 / 24) * z ^ 4 * (β ^ 2 * deriv3 4 1 0 f x y t + 2 * β * γ * deriv3 2 3 0 f x y t +
          γ ^ 2 * deriv3 0 5 0 f x y t) -
        (1 / 720) * z ^ 6 * (β ^ 3 * deriv3 6 1 0 f x y t + 3 * β ^ 2 * γ * deriv3 4 3 0 f x y t +
          3 * β * γ ^ 2 * deriv3 2 5 0 f x y t + γ ^ 3 * deriv3 0 7 0 f x y t) +
        z * partialY F x y t -
        (1 / 6) * z ^ 3 * (β * deriv3 2 1 0 F x y t + γ * deriv3 0 3 0 F x y t) +
        (1 / 120) * z ^ 5 * (β ^ 2 * deriv3 4 1 0 F x y t + 2 * β * γ * deriv3 2 3 0 F x y t +
          γ ^ 2 * deriv3 0 5 0 F x y t) := by
  rw [partial4Y_potentialTrunc_eq hf hF, potentialTrunc_six_eq hf.partialY hF.partialY]
  simp only [deriv3_partialY hf, deriv3_partialY hF]

theorem partial4Y_potentialTrunc_seven {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ x y z t : ℝ) :
    partial4Y (potentialTrunc 7 β γ f F) x y z t =
      partialY f x y t - (1 / 2) * z ^ 2 * (β * deriv3 2 1 0 f x y t + γ * deriv3 0 3 0 f x y t) +
        (1 / 24) * z ^ 4 * (β ^ 2 * deriv3 4 1 0 f x y t + 2 * β * γ * deriv3 2 3 0 f x y t +
          γ ^ 2 * deriv3 0 5 0 f x y t) -
        (1 / 720) * z ^ 6 * (β ^ 3 * deriv3 6 1 0 f x y t + 3 * β ^ 2 * γ * deriv3 4 3 0 f x y t +
          3 * β * γ ^ 2 * deriv3 2 5 0 f x y t + γ ^ 3 * deriv3 0 7 0 f x y t) +
        z * partialY F x y t -
        (1 / 6) * z ^ 3 * (β * deriv3 2 1 0 F x y t + γ * deriv3 0 3 0 F x y t) +
        (1 / 120) * z ^ 5 * (β ^ 2 * deriv3 4 1 0 F x y t + 2 * β * γ * deriv3 2 3 0 F x y t +
          γ ^ 2 * deriv3 0 5 0 F x y t) -
        (1 / 5040) * z ^ 7 * (β ^ 3 * deriv3 6 1 0 F x y t + 3 * β ^ 2 * γ * deriv3 4 3 0 F x y t +
          3 * β * γ ^ 2 * deriv3 2 5 0 F x y t + γ ^ 3 * deriv3 0 7 0 F x y t) := by
  rw [partial4Y_potentialTrunc_eq hf hF, potentialTrunc_seven_eq hf.partialY hF.partialY]
  simp only [deriv3_partialY hf, deriv3_partialY hF]

/-- Evaluated `partial4T` of `potentialTrunc` for degrees `4`, `5`, `6`, `7`. -/
theorem partial4T_potentialTrunc_four {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ x y z t : ℝ) :
    partial4T (potentialTrunc 4 β γ f F) x y z t =
      partialT f x y t - (1 / 2) * z ^ 2 * (β * deriv3 2 0 1 f x y t + γ * deriv3 0 2 1 f x y t) +
        (1 / 24) * z ^ 4 * (β ^ 2 * deriv3 4 0 1 f x y t + 2 * β * γ * deriv3 2 2 1 f x y t +
          γ ^ 2 * deriv3 0 4 1 f x y t) + z * partialT F x y t -
        (1 / 6) * z ^ 3 * (β * deriv3 2 0 1 F x y t + γ * deriv3 0 2 1 F x y t) := by
  rw [partial4T_potentialTrunc_eq hf hF, potentialTrunc_four_eq hf.partialT]
  simp only [deriv3_partialT hf, deriv3_partialT hF]

theorem partial4T_potentialTrunc_five {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ x y z t : ℝ) :
    partial4T (potentialTrunc 5 β γ f F) x y z t =
      partialT f x y t - (1 / 2) * z ^ 2 * (β * deriv3 2 0 1 f x y t + γ * deriv3 0 2 1 f x y t) +
        (1 / 24) * z ^ 4 * (β ^ 2 * deriv3 4 0 1 f x y t + 2 * β * γ * deriv3 2 2 1 f x y t +
          γ ^ 2 * deriv3 0 4 1 f x y t) + z * partialT F x y t -
        (1 / 6) * z ^ 3 * (β * deriv3 2 0 1 F x y t + γ * deriv3 0 2 1 F x y t) +
        (1 / 120) * z ^ 5 * (β ^ 2 * deriv3 4 0 1 F x y t + 2 * β * γ * deriv3 2 2 1 F x y t +
          γ ^ 2 * deriv3 0 4 1 F x y t) := by
  rw [partial4T_potentialTrunc_eq hf hF, potentialTrunc_five_eq hf.partialT hF.partialT]
  simp only [deriv3_partialT hf, deriv3_partialT hF]

theorem partial4T_potentialTrunc_six {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ x y z t : ℝ) :
    partial4T (potentialTrunc 6 β γ f F) x y z t =
      partialT f x y t - (1 / 2) * z ^ 2 * (β * deriv3 2 0 1 f x y t + γ * deriv3 0 2 1 f x y t) +
        (1 / 24) * z ^ 4 * (β ^ 2 * deriv3 4 0 1 f x y t + 2 * β * γ * deriv3 2 2 1 f x y t +
          γ ^ 2 * deriv3 0 4 1 f x y t) -
        (1 / 720) * z ^ 6 * (β ^ 3 * deriv3 6 0 1 f x y t + 3 * β ^ 2 * γ * deriv3 4 2 1 f x y t +
          3 * β * γ ^ 2 * deriv3 2 4 1 f x y t + γ ^ 3 * deriv3 0 6 1 f x y t) +
        z * partialT F x y t -
        (1 / 6) * z ^ 3 * (β * deriv3 2 0 1 F x y t + γ * deriv3 0 2 1 F x y t) +
        (1 / 120) * z ^ 5 * (β ^ 2 * deriv3 4 0 1 F x y t + 2 * β * γ * deriv3 2 2 1 F x y t +
          γ ^ 2 * deriv3 0 4 1 F x y t) := by
  rw [partial4T_potentialTrunc_eq hf hF, potentialTrunc_six_eq hf.partialT hF.partialT]
  simp only [deriv3_partialT hf, deriv3_partialT hF]

theorem partial4T_potentialTrunc_seven {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ x y z t : ℝ) :
    partial4T (potentialTrunc 7 β γ f F) x y z t =
      partialT f x y t - (1 / 2) * z ^ 2 * (β * deriv3 2 0 1 f x y t + γ * deriv3 0 2 1 f x y t) +
        (1 / 24) * z ^ 4 * (β ^ 2 * deriv3 4 0 1 f x y t + 2 * β * γ * deriv3 2 2 1 f x y t +
          γ ^ 2 * deriv3 0 4 1 f x y t) -
        (1 / 720) * z ^ 6 * (β ^ 3 * deriv3 6 0 1 f x y t + 3 * β ^ 2 * γ * deriv3 4 2 1 f x y t +
          3 * β * γ ^ 2 * deriv3 2 4 1 f x y t + γ ^ 3 * deriv3 0 6 1 f x y t) +
        z * partialT F x y t -
        (1 / 6) * z ^ 3 * (β * deriv3 2 0 1 F x y t + γ * deriv3 0 2 1 F x y t) +
        (1 / 120) * z ^ 5 * (β ^ 2 * deriv3 4 0 1 F x y t + 2 * β * γ * deriv3 2 2 1 F x y t +
          γ ^ 2 * deriv3 0 4 1 F x y t) -
        (1 / 5040) * z ^ 7 * (β ^ 3 * deriv3 6 0 1 F x y t + 3 * β ^ 2 * γ * deriv3 4 2 1 F x y t +
          3 * β * γ ^ 2 * deriv3 2 4 1 F x y t + γ ^ 3 * deriv3 0 6 1 F x y t) := by
  rw [partial4T_potentialTrunc_eq hf hF, potentialTrunc_seven_eq hf.partialT hF.partialT]
  simp only [deriv3_partialT hf, deriv3_partialT hF]

/-- Evaluated `partial4Z` of `potentialTrunc` for degrees `4`, `5`, `6`, `7`. -/
theorem partial4Z_potentialTrunc_four {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ x y z t : ℝ) :
    partial4Z (potentialTrunc 4 β γ f F) x y z t =
      F x y t - z * (β * deriv3 2 0 0 f x y t + γ * deriv3 0 2 0 f x y t) -
        (1 / 2) * z ^ 2 * (β * deriv3 2 0 0 F x y t + γ * deriv3 0 2 0 F x y t) +
        (1 / 6) * z ^ 3 * (β ^ 2 * deriv3 4 0 0 f x y t + 2 * β * γ * deriv3 2 2 0 f x y t +
          γ ^ 2 * deriv3 0 4 0 f x y t) := by
  have hz0 : partial4Z (potentialTrunc 0 β γ f F) x y z t = 0 := by
    simp [partial4Z_potentialTrunc hf hF]
  rw [partial4Z_potentialTrunc_succ hf hF 3, partial4Z_potentialTrunc_succ hf hF 2,
    partial4Z_potentialTrunc_succ hf hF 1, partial4Z_potentialTrunc_succ hf hF 0, hz0,
    laplaceCoeff_one, laplaceCoeff_two, laplaceCoeff_three, laplaceCoeff_four hf]
  norm_num; ring

theorem partial4Z_potentialTrunc_five {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ x y z t : ℝ) :
    partial4Z (potentialTrunc 5 β γ f F) x y z t =
      F x y t - z * (β * deriv3 2 0 0 f x y t + γ * deriv3 0 2 0 f x y t) -
        (1 / 2) * z ^ 2 * (β * deriv3 2 0 0 F x y t + γ * deriv3 0 2 0 F x y t) +
        (1 / 6) * z ^ 3 * (β ^ 2 * deriv3 4 0 0 f x y t + 2 * β * γ * deriv3 2 2 0 f x y t +
          γ ^ 2 * deriv3 0 4 0 f x y t) +
        (1 / 24) * z ^ 4 * (β ^ 2 * deriv3 4 0 0 F x y t + 2 * β * γ * deriv3 2 2 0 F x y t +
          γ ^ 2 * deriv3 0 4 0 F x y t) := by
  rw [partial4Z_potentialTrunc_succ hf hF 4, partial4Z_potentialTrunc_four hf hF,
    laplaceCoeff_five hF]
  norm_num; ring

theorem partial4Z_potentialTrunc_six {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ x y z t : ℝ) :
    partial4Z (potentialTrunc 6 β γ f F) x y z t =
      F x y t - z * (β * deriv3 2 0 0 f x y t + γ * deriv3 0 2 0 f x y t) -
        (1 / 2) * z ^ 2 * (β * deriv3 2 0 0 F x y t + γ * deriv3 0 2 0 F x y t) +
        (1 / 6) * z ^ 3 * (β ^ 2 * deriv3 4 0 0 f x y t + 2 * β * γ * deriv3 2 2 0 f x y t +
          γ ^ 2 * deriv3 0 4 0 f x y t) +
        (1 / 24) * z ^ 4 * (β ^ 2 * deriv3 4 0 0 F x y t + 2 * β * γ * deriv3 2 2 0 F x y t +
          γ ^ 2 * deriv3 0 4 0 F x y t) -
        (1 / 120) * z ^ 5 * (β ^ 3 * deriv3 6 0 0 f x y t + 3 * β ^ 2 * γ * deriv3 4 2 0 f x y t +
          3 * β * γ ^ 2 * deriv3 2 4 0 f x y t + γ ^ 3 * deriv3 0 6 0 f x y t) := by
  rw [partial4Z_potentialTrunc_succ hf hF 5, partial4Z_potentialTrunc_five hf hF,
    laplaceCoeff_six hf]
  norm_num; ring

theorem partial4Z_potentialTrunc_seven {f F : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (hF : IsSmooth3 F)
    (β γ x y z t : ℝ) :
    partial4Z (potentialTrunc 7 β γ f F) x y z t =
      F x y t - z * (β * deriv3 2 0 0 f x y t + γ * deriv3 0 2 0 f x y t) -
        (1 / 2) * z ^ 2 * (β * deriv3 2 0 0 F x y t + γ * deriv3 0 2 0 F x y t) +
        (1 / 6) * z ^ 3 * (β ^ 2 * deriv3 4 0 0 f x y t + 2 * β * γ * deriv3 2 2 0 f x y t +
          γ ^ 2 * deriv3 0 4 0 f x y t) +
        (1 / 24) * z ^ 4 * (β ^ 2 * deriv3 4 0 0 F x y t + 2 * β * γ * deriv3 2 2 0 F x y t +
          γ ^ 2 * deriv3 0 4 0 F x y t) -
        (1 / 120) * z ^ 5 * (β ^ 3 * deriv3 6 0 0 f x y t + 3 * β ^ 2 * γ * deriv3 4 2 0 f x y t +
          3 * β * γ ^ 2 * deriv3 2 4 0 f x y t + γ ^ 3 * deriv3 0 6 0 f x y t) -
        (1 / 720) * z ^ 6 * (β ^ 3 * deriv3 6 0 0 F x y t + 3 * β ^ 2 * γ * deriv3 4 2 0 F x y t +
          3 * β * γ ^ 2 * deriv3 2 4 0 F x y t + γ ^ 3 * deriv3 0 6 0 F x y t) := by
  rw [partial4Z_potentialTrunc_succ hf hF 6, partial4Z_potentialTrunc_six hf hF,
    laplaceCoeff_seven hF]
  norm_num; ring

end Papers.arxiv_2108_11150
