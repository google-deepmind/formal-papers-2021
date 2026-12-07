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

public import PaperLib.Analysis.PDE.Biharmonic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Multivariable Smooth Calculus and Asymptotic Perturbation Foundations

This module develops curried multivariable $C^\infty$ regularity predicates, coordinate and iterated
partial derivative operators in two, three, and four real variables bridged to
`TauCeti.PDE.partialDeriv` on `EuclideanSpace ℝ (Fin d)`, Schwarz commutation identities, coordinate
lifts, vertical monomial multipliers, algebraic and scaling derivative rules, and right-neighborhood
asymptotic `IsBigO` perturbation lemmas supporting the formalization of `arXiv:2108.11150v3`
(Anna Karczewska and Piotr Rozmej, *Boussinesq's equations for (2+1)-dimensional surface gravity
waves in an ideal fluid model*).

## Main declarations

- `IsSmooth1`, `uncurry2`, `IsSmooth2`, `uncurry3`,
  `IsSmooth3`, `uncurry4`, `IsSmooth4`: curried-to-Euclidean bridges
  and $C^\infty$ smoothness predicates in 1D, 2D, 3D, and 4D.
- `partial2X`, `partial2Y`, `deriv2`, `partialX`,
  `partialY`, `partialT`, `deriv3`, `partial4X`,
  `partial4Y`, `partial4Z`, `partial4T`: coordinate and iterated
  partial derivative operators.
- `uncurry2_partial2X`, `uncurry3_partialX`, `uncurry4_partial4X`,
  `partial2X_partial2Y_comm`, `partialX_partialY_comm`,
  `partialX_partialT_comm`, `partialY_partialT_comm`,
  `deriv3_comm_deriv3`: Euclidean `TauCeti.PDE.partialDeriv` bridges and Schwarz symmetry.
- `liftBathymetry`, `lift1DSurface`, `lift1DBathymetry`,
  `zPowMul`: dimensional coordinate lifts and vertical power-series monomial terms.
- `isBigO_pow_nhdsGT_of_eq_mul`, `not_isBigO_pow_nhdsGT_of_eq_add_bigO`,
  `not_isBigO_pow_nhdsGT_const`: asymptotic order-separation and remainder bounds on
  `𝓝[>] (0 : ℝ)`.

## Source correspondence

- `main.tex`:
  - Section 2 (``, equations ``–``): 2D bathymetry, 3D surface
    elevation, 4D velocity potential calculus, dimensionless coordinate scaling, free-surface
    evaluation, and vertical monomial differentiation (`IsSmooth2`,
    `IsSmooth3`, `IsSmooth4`, `IsSmooth4.comp_surface`,
    `liftBathymetry`, `zPowMul`, `partial4X_scale`,
    `partial4Z_zPowMul`).
  - Sections 3–6 (``–``): mixed-partial commutation (`deriv3`),
    (1+1)-dimensional reductions (`lift1DSurface`, `lift1DBathymetry`), and
    asymptotic `O(ε ^ n)` perturbation bounds (`isBigO_pow_nhdsGT_of_eq_mul`,
    `not_isBigO_pow_nhdsGT_of_eq_add_bigO`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_11150

open Asymptotics Filter Topology
open scoped ContDiff Topology

private lemma ext2 {a b : ℝ → ℝ → ℝ} (h : ∀ x y, a x y = b x y) : a = b := by ext x y; exact h x y
private lemma ext3 {a b : ℝ → ℝ → ℝ → ℝ} (h : ∀ x y t, a x y t = b x y t) : a = b := by
  ext x y t; exact h x y t
private lemma ext4 {a b : ℝ → ℝ → ℝ → ℝ → ℝ} (h : ∀ x y z t, a x y z t = b x y z t) : a = b := by
  ext x y z t; exact h x y z t

private noncomputable def basisCLM {d : ℕ} (i : Fin d) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i 1)
@[simp] private lemma basisCLM_apply {d : ℕ} (i : Fin d) (s : ℝ) :
    basisCLM i s = s • EuclideanSpace.single i 1 := rfl
private noncomputable def lineAt {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (i : Fin d) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) := (p - p i • EuclideanSpace.single i 1) + basisCLM i s
private lemma lineAt_self {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    lineAt p i (p i) = p := by simp [lineAt]

private lemma hasDerivAt_lineAt_partialDeriv {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ ∞ F) (p : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    HasDerivAt (fun s ↦ F (lineAt p i s))
      (PaperLib.Analysis.PDE.partialDeriv i F p) (p i) := by
  rw [PaperLib.Analysis.PDE.partialDeriv_apply]
  have hd : DifferentiableAt ℝ F (lineAt p i (p i)) := by
    rw [lineAt_self]; exact (hF.differentiable (by simp)).differentiableAt
  have hline := (basisCLM i).hasFDerivAt.const_add (p - p i • EuclideanSpace.single i 1) (x := p i)
  simpa only [Function.comp_def, lineAt_self, ContinuousLinearMap.comp_apply,
    basisCLM_apply, one_smul] using (hd.hasFDerivAt.comp (p i) hline).hasDerivAt

private noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1
@[simp] private lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := by simp [vec2]
@[simp] private lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := by simp [vec2]
private lemma vec2_eta (p : EuclideanSpace ℝ (Fin 2)) : vec2 (p 0) (p 1) = p := by
  ext i; fin_cases i <;> simp
private lemma lineAt_vec2_zero (x y x' : ℝ) : lineAt (vec2 x y) 0 x' = vec2 x' y := by
  ext i; fin_cases i <;> simp [lineAt, vec2]
private lemma lineAt_vec2_one (x y y' : ℝ) : lineAt (vec2 x y) 1 y' = vec2 x y' := by
  ext i; fin_cases i <;> simp [lineAt, vec2]

private noncomputable def vec3 (x y t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 + t • EuclideanSpace.single 2 1
@[simp] private lemma vec3_zero (x y t : ℝ) : vec3 x y t 0 = x := by simp [vec3]
@[simp] private lemma vec3_one (x y t : ℝ) : vec3 x y t 1 = y := by simp [vec3]
@[simp] private lemma vec3_two (x y t : ℝ) : vec3 x y t 2 = t := by simp [vec3]
private lemma vec3_eta (p : EuclideanSpace ℝ (Fin 3)) : vec3 (p 0) (p 1) (p 2) = p := by
  ext i; fin_cases i <;> simp
private lemma lineAt_vec3_zero (x y t x' : ℝ) : lineAt (vec3 x y t) 0 x' = vec3 x' y t := by
  ext i; fin_cases i <;> simp [lineAt, vec3]
private lemma lineAt_vec3_one (x y t y' : ℝ) : lineAt (vec3 x y t) 1 y' = vec3 x y' t := by
  ext i; fin_cases i <;> simp [lineAt, vec3]
private lemma lineAt_vec3_two (x y t t' : ℝ) : lineAt (vec3 x y t) 2 t' = vec3 x y t' := by
  ext i; fin_cases i <;> simp [lineAt, vec3]

private noncomputable def vec4 (x y z t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 +
    z • EuclideanSpace.single 2 1 + t • EuclideanSpace.single 3 1
@[simp] private lemma vec4_zero (x y z t : ℝ) : vec4 x y z t 0 = x := by simp [vec4]
@[simp] private lemma vec4_one (x y z t : ℝ) : vec4 x y z t 1 = y := by simp [vec4]
@[simp] private lemma vec4_two (x y z t : ℝ) : vec4 x y z t 2 = z := by simp [vec4]
@[simp] private lemma vec4_three (x y z t : ℝ) : vec4 x y z t 3 = t := by simp [vec4]
private lemma vec4_eta (p : EuclideanSpace ℝ (Fin 4)) : vec4 (p 0) (p 1) (p 2) (p 3) = p := by
  ext i; fin_cases i <;> simp
private lemma lineAt_vec4_zero (x y z t x' : ℝ) : lineAt (vec4 x y z t) 0 x' = vec4 x' y z t := by
  ext i; fin_cases i <;> simp [lineAt, vec4]
private lemma lineAt_vec4_one (x y z t y' : ℝ) : lineAt (vec4 x y z t) 1 y' = vec4 x y' z t := by
  ext i; fin_cases i <;> simp [lineAt, vec4]
private lemma lineAt_vec4_two (x y z t z' : ℝ) : lineAt (vec4 x y z t) 2 z' = vec4 x y z' t := by
  ext i; fin_cases i <;> simp [lineAt, vec4]
private lemma lineAt_vec4_three (x y z t t' : ℝ) : lineAt (vec4 x y z t) 3 t' = vec4 x y z t' := by
  ext i; fin_cases i <;> simp [lineAt, vec4]

private lemma contDiff_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (fun p ↦ vec2 (a p) (b p)) :=
  (ha.smul contDiff_const).add (hb.smul contDiff_const)
private lemma contDiff_vec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b c : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun p ↦ vec3 (a p) (b p) (c p)) :=
  ((ha.smul contDiff_const).add (hb.smul contDiff_const)).add (hc.smul contDiff_const)
private lemma contDiff_vec4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b c d : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (fun p ↦ vec4 (a p) (b p) (c p) (d p)) :=
  (((ha.smul contDiff_const).add (hb.smul contDiff_const)).add (hc.smul contDiff_const)).add
    (hd.smul contDiff_const)
private lemma contDiff_coord {d : ℕ} (i : Fin d) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) ↦ p i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma iterate_pred {α : Type*} {P : α → Prop} {F : α → α} (hF : ∀ a, P a → P (F a)) :
    ∀ (n : ℕ) (a : α), P a → P (F^[n] a)
  | 0, _, ha => ha
  | n + 1, a, ha => by rw [Function.iterate_succ_apply']; exact hF _ (iterate_pred hF n a ha)

private lemma iterate_semiconj {α β : Type*} (L : α → β) (F : α → α) (G : β → β)
    (h : ∀ a, G (L a) = L (F a)) : ∀ (n : ℕ) (a : α), G^[n] (L a) = L (F^[n] a)
  | 0, _ => rfl
  | n + 1, a => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iterate_semiconj L F G h n a, h]

private lemma infty_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
private lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := by simp

/-! ### Curried-to-Euclidean Bridges and $C^\infty$ Smoothness -/

/-- Global $C^\infty$ smoothness of a scalar function `u : ℝ → ℝ`. -/
def IsSmooth1 (u : ℝ → ℝ) : Prop := ContDiff ℝ ∞ u
theorem isSmooth1_def (u : ℝ → ℝ) : IsSmooth1 u = ContDiff ℝ ∞ u := rfl
@[simp, grind =] theorem isSmooth1_iff {u : ℝ → ℝ} : IsSmooth1 u ↔ ContDiff ℝ ∞ u := Iff.rfl

/-- Evaluation of a curried two-variable function `g : ℝ → ℝ → ℝ` on `EuclideanSpace ℝ (Fin 2)`. -/
def uncurry2 (g : ℝ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ := g (p 0) (p 1)
theorem uncurry2_def (g : ℝ → ℝ → ℝ) : uncurry2 g = fun p ↦ g (p 0) (p 1) := rfl
@[simp, grind =] theorem uncurry2_apply (g : ℝ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    uncurry2 g p = g (p 0) (p 1) := rfl

/-- Global $C^\infty$ smoothness of `g : ℝ → ℝ → ℝ` on `EuclideanSpace ℝ (Fin 2)`. -/
def IsSmooth2 (g : ℝ → ℝ → ℝ) : Prop := ContDiff ℝ ∞ (uncurry2 g)
theorem isSmooth2_def (g : ℝ → ℝ → ℝ) : IsSmooth2 g = ContDiff ℝ ∞ (uncurry2 g) := rfl
@[simp, grind =] theorem isSmooth2_iff {g : ℝ → ℝ → ℝ} :
    IsSmooth2 g ↔ ContDiff ℝ ∞ (uncurry2 g) := Iff.rfl

/-- Evaluation of `f : ℝ → ℝ → ℝ → ℝ` on `EuclideanSpace ℝ (Fin 3)` as `f (p 0) (p 1) (p 2)`. -/
def uncurry3 (f : ℝ → ℝ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ := f (p 0) (p 1) (p 2)
theorem uncurry3_def (f : ℝ → ℝ → ℝ → ℝ) : uncurry3 f = fun p ↦ f (p 0) (p 1) (p 2) := rfl
@[simp, grind =] theorem uncurry3_apply (f : ℝ → ℝ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    uncurry3 f p = f (p 0) (p 1) (p 2) := rfl

/-- Global $C^\infty$ smoothness of `f : ℝ → ℝ → ℝ → ℝ` on `EuclideanSpace ℝ (Fin 3)`. -/
def IsSmooth3 (f : ℝ → ℝ → ℝ → ℝ) : Prop := ContDiff ℝ ∞ (uncurry3 f)
theorem isSmooth3_def (f : ℝ → ℝ → ℝ → ℝ) : IsSmooth3 f = ContDiff ℝ ∞ (uncurry3 f) := rfl
@[simp, grind =] theorem isSmooth3_iff {f : ℝ → ℝ → ℝ → ℝ} :
    IsSmooth3 f ↔ ContDiff ℝ ∞ (uncurry3 f) := Iff.rfl

/-- Evaluation of `φ : ℝ → ℝ → ℝ → ℝ → ℝ` on `EuclideanSpace ℝ (Fin 4)`. -/
def uncurry4 (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  φ (p 0) (p 1) (p 2) (p 3)
theorem uncurry4_def (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    uncurry4 φ = fun p ↦ φ (p 0) (p 1) (p 2) (p 3) := rfl
@[simp, grind =] theorem uncurry4_apply (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    uncurry4 φ p = φ (p 0) (p 1) (p 2) (p 3) := rfl

/-- Global $C^\infty$ smoothness of `φ : ℝ → ℝ → ℝ → ℝ → ℝ` on `EuclideanSpace ℝ (Fin 4)`. -/
def IsSmooth4 (φ : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop := ContDiff ℝ ∞ (uncurry4 φ)
theorem isSmooth4_def (φ : ℝ → ℝ → ℝ → ℝ → ℝ) : IsSmooth4 φ = ContDiff ℝ ∞ (uncurry4 φ) := rfl
@[simp, grind =] theorem isSmooth4_iff {φ : ℝ → ℝ → ℝ → ℝ → ℝ} :
    IsSmooth4 φ ↔ ContDiff ℝ ∞ (uncurry4 φ) := Iff.rfl

private lemma uncurry2_injective {f g : ℝ → ℝ → ℝ} (h : uncurry2 f = uncurry2 g) : f = g :=
  ext2 fun x y ↦ by simpa using congr_fun h (vec2 x y)
private lemma uncurry3_injective {f g : ℝ → ℝ → ℝ → ℝ} (h : uncurry3 f = uncurry3 g) : f = g :=
  ext3 fun x y t ↦ by simpa using congr_fun h (vec3 x y t)

/-! ### Coordinate Partial Derivatives and Iterated Partial Derivatives -/

/-- Partial derivative with respect to the first coordinate of `g : ℝ → ℝ → ℝ`. -/
noncomputable def partial2X (g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun x' ↦ g x' y) x
theorem partial2X_def (g : ℝ → ℝ → ℝ) : partial2X g = fun x y ↦ deriv (fun x' ↦ g x' y) x := rfl
@[grind =] theorem partial2X_apply (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    partial2X g x y = deriv (fun x' ↦ g x' y) x := rfl

/-- Partial derivative with respect to the second coordinate of `g : ℝ → ℝ → ℝ`. -/
noncomputable def partial2Y (g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun y' ↦ g x y') y
theorem partial2Y_def (g : ℝ → ℝ → ℝ) : partial2Y g = fun x y ↦ deriv (fun y' ↦ g x y') y := rfl
@[grind =] theorem partial2Y_apply (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    partial2Y g x y = deriv (fun y' ↦ g x y') y := rfl

/-- Iterated partial derivative `∂_x^{nx} ∂_y^{ny} g` of `g : ℝ → ℝ → ℝ`. -/
noncomputable def deriv2 (nx ny : ℕ) (g : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  partial2X^[nx] (partial2Y^[ny] g)
theorem deriv2_def (nx ny : ℕ) (g : ℝ → ℝ → ℝ) :
    deriv2 nx ny g = partial2X^[nx] (partial2Y^[ny] g) := rfl
@[simp] theorem deriv2_zero_zero (g : ℝ → ℝ → ℝ) : deriv2 0 0 g = g := rfl
@[simp] theorem partial2X_deriv2 (nx ny : ℕ) (g : ℝ → ℝ → ℝ) :
    partial2X (deriv2 nx ny g) = deriv2 (nx + 1) ny g := by
  rw [deriv2_def, deriv2_def, Function.iterate_succ_apply']

/-- Spatial `x`-partial derivative of `f : ℝ → ℝ → ℝ → ℝ` at `(x, y, t)`. -/
noncomputable def partialX (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := deriv (fun x' ↦ f x' y t) x
theorem partialX_def (f : ℝ → ℝ → ℝ → ℝ) :
    partialX f = fun x y t ↦ deriv (fun x' ↦ f x' y t) x := rfl
@[grind =] theorem partialX_apply (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialX f x y t = deriv (fun x' ↦ f x' y t) x := rfl

/-- Spatial `y`-partial derivative of `f : ℝ → ℝ → ℝ → ℝ` at `(x, y, t)`. -/
noncomputable def partialY (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := deriv (fun y' ↦ f x y' t) y
theorem partialY_def (f : ℝ → ℝ → ℝ → ℝ) :
    partialY f = fun x y t ↦ deriv (fun y' ↦ f x y' t) y := rfl
@[grind =] theorem partialY_apply (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialY f x y t = deriv (fun y' ↦ f x y' t) y := rfl

/-- Temporal `t`-partial derivative of `f : ℝ → ℝ → ℝ → ℝ` at `(x, y, t)`. -/
noncomputable def partialT (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := deriv (fun t' ↦ f x y t') t
theorem partialT_def (f : ℝ → ℝ → ℝ → ℝ) :
    partialT f = fun x y t ↦ deriv (fun t' ↦ f x y t') t := rfl
@[grind =] theorem partialT_apply (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialT f x y t = deriv (fun t' ↦ f x y t') t := rfl

/-- Iterated partial derivative `∂_x^{nx} ∂_y^{ny} ∂_t^{nt} f` of `f : ℝ → ℝ → ℝ → ℝ`. -/
noncomputable def deriv3 (nx ny nt : ℕ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  partialX^[nx] (partialY^[ny] (partialT^[nt] f))
theorem deriv3_def (nx ny nt : ℕ) (f : ℝ → ℝ → ℝ → ℝ) :
    deriv3 nx ny nt f = partialX^[nx] (partialY^[ny] (partialT^[nt] f)) := rfl
@[simp] theorem deriv3_zero_zero_zero (f : ℝ → ℝ → ℝ → ℝ) : deriv3 0 0 0 f = f := rfl
@[simp] theorem partialX_deriv3 (nx ny nt : ℕ) (f : ℝ → ℝ → ℝ → ℝ) :
    partialX (deriv3 nx ny nt f) = deriv3 (nx + 1) ny nt f := by
  rw [deriv3_def, deriv3_def, Function.iterate_succ_apply']

/-- Spatial `x`-partial derivative of a 4D field `φ : ℝ → ℝ → ℝ → ℝ → ℝ` at `(x, y, z, t)`. -/
noncomputable def partial4X (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  deriv (fun x' ↦ φ x' y z t) x
theorem partial4X_def (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    partial4X φ = fun x y z t ↦ deriv (fun x' ↦ φ x' y z t) x := rfl
@[grind =] theorem partial4X_apply (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partial4X φ x y z t = deriv (fun x' ↦ φ x' y z t) x := rfl

/-- Spatial `y`-partial derivative of a 4D field `φ : ℝ → ℝ → ℝ → ℝ → ℝ` at `(x, y, z, t)`. -/
noncomputable def partial4Y (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  deriv (fun y' ↦ φ x y' z t) y
theorem partial4Y_def (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    partial4Y φ = fun x y z t ↦ deriv (fun y' ↦ φ x y' z t) y := rfl
@[grind =] theorem partial4Y_apply (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partial4Y φ x y z t = deriv (fun y' ↦ φ x y' z t) y := rfl

/-- Vertical `z`-partial derivative of a 4D field `φ : ℝ → ℝ → ℝ → ℝ → ℝ` at `(x, y, z, t)`. -/
noncomputable def partial4Z (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  deriv (fun z' ↦ φ x y z' t) z
theorem partial4Z_def (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    partial4Z φ = fun x y z t ↦ deriv (fun z' ↦ φ x y z' t) z := rfl
@[grind =] theorem partial4Z_apply (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partial4Z φ x y z t = deriv (fun z' ↦ φ x y z' t) z := rfl

/-- Temporal `t`-partial derivative of a 4D field `φ : ℝ → ℝ → ℝ → ℝ → ℝ` at `(x, y, z, t)`. -/
noncomputable def partial4T (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  deriv (fun t' ↦ φ x y z t') t
theorem partial4T_def (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    partial4T φ = fun x y z t ↦ deriv (fun t' ↦ φ x y z t') t := rfl
@[grind =] theorem partial4T_apply (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partial4T φ x y z t = deriv (fun t' ↦ φ x y z t') t := rfl

/-! ### Bridges to `TauCeti.PDE.partialDeriv`, Differentiability, and Smoothness Closure -/

section Bridges1D
variable {u v : ℝ → ℝ}

/-- Smooth 1D functions are differentiable everywhere, with `HasDerivAt` and derivative closure. -/
theorem IsSmooth1.differentiableAt (hu : IsSmooth1 u) (x : ℝ) : DifferentiableAt ℝ u x :=
  (hu.differentiable (by simp)).differentiableAt
theorem IsSmooth1.hasDerivAt (hu : IsSmooth1 u) (x : ℝ) : HasDerivAt u (deriv u x) x :=
  (hu.differentiableAt x).hasDerivAt
theorem IsSmooth1.deriv (hu : IsSmooth1 u) : IsSmooth1 (_root_.deriv u) :=
  (contDiff_infty_iff_deriv.mp hu).2
theorem IsSmooth1.iterate_deriv (hu : IsSmooth1 u) (n : ℕ) : IsSmooth1 (_root_.deriv^[n] u) :=
  ContDiff.iterate_deriv n hu
theorem isSmooth1_id : IsSmooth1 (fun x ↦ x) := contDiff_id
theorem IsSmooth1.const (c : ℝ) : IsSmooth1 (fun _ ↦ c) := contDiff_const
theorem IsSmooth1.add (hu : IsSmooth1 u) (hv : IsSmooth1 v) : IsSmooth1 (fun x ↦ u x + v x) :=
  ContDiff.add hu hv
theorem IsSmooth1.sub (hu : IsSmooth1 u) (hv : IsSmooth1 v) : IsSmooth1 (fun x ↦ u x - v x) :=
  ContDiff.sub hu hv
theorem IsSmooth1.neg (hu : IsSmooth1 u) : IsSmooth1 (fun x ↦ -u x) := ContDiff.neg hu
theorem IsSmooth1.const_mul (hu : IsSmooth1 u) (c : ℝ) : IsSmooth1 (fun x ↦ c * u x) :=
  contDiff_const.mul hu
theorem IsSmooth1.mul (hu : IsSmooth1 u) (hv : IsSmooth1 v) : IsSmooth1 (fun x ↦ u x * v x) :=
  ContDiff.mul hu hv
theorem IsSmooth1.pow (hu : IsSmooth1 u) (n : ℕ) : IsSmooth1 (fun x ↦ u x ^ n) :=
  ContDiff.pow hu n
theorem IsSmooth1.finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ k ∈ s, IsSmooth1 (f k)) : IsSmooth1 (fun x ↦ ∑ k ∈ s, f k x) := ContDiff.sum hf
theorem IsSmooth1.comp (hv : IsSmooth1 v) (hu : IsSmooth1 u) : IsSmooth1 (fun x ↦ v (u x)) :=
  ContDiff.comp hv hu
theorem IsSmooth1.comp2 {g : ℝ → ℝ → ℝ} (hu : IsSmooth1 u) (hg : IsSmooth2 g) :
    IsSmooth2 (fun x y ↦ u (g x y)) := ContDiff.comp hu hg
theorem IsSmooth1.comp3 {f : ℝ → ℝ → ℝ → ℝ} (hu : IsSmooth1 u) (hf : IsSmooth3 f) :
    IsSmooth3 (fun x y t ↦ u (f x y t)) := ContDiff.comp hu hf
theorem IsSmooth1.comp4 {φ : ℝ → ℝ → ℝ → ℝ → ℝ} (hu : IsSmooth1 u) (hφ : IsSmooth4 φ) :
    IsSmooth4 (fun x y z t ↦ u (φ x y z t)) := ContDiff.comp hu hφ
theorem IsSmooth1.sin_comp (hu : IsSmooth1 u) : IsSmooth1 (fun x ↦ Real.sin (u x)) :=
  Real.contDiff_sin.comp hu
theorem IsSmooth1.cos_comp (hu : IsSmooth1 u) : IsSmooth1 (fun x ↦ Real.cos (u x)) :=
  Real.contDiff_cos.comp hu

end Bridges1D

section Bridges2D
variable {f g : ℝ → ℝ → ℝ}

private lemma hasDerivAt_partial2X_aux (hg : IsSmooth2 g) (x y : ℝ) :
    HasDerivAt (fun x' ↦ g x' y)
      (PaperLib.Analysis.PDE.partialDeriv 0 (uncurry2 g) (vec2 x y)) x := by
  simpa only [lineAt_vec2_zero, uncurry2_apply, vec2_zero, vec2_one] using
    hasDerivAt_lineAt_partialDeriv hg (vec2 x y) 0

private lemma hasDerivAt_partial2Y_aux (hg : IsSmooth2 g) (x y : ℝ) :
    HasDerivAt (fun y' ↦ g x y')
      (PaperLib.Analysis.PDE.partialDeriv 1 (uncurry2 g) (vec2 x y)) y := by
  simpa only [lineAt_vec2_one, uncurry2_apply, vec2_zero, vec2_one] using
    hasDerivAt_lineAt_partialDeriv hg (vec2 x y) 1

/-- For smooth `g`, `partial2X g` corresponds to `TauCeti.PDE.partialDeriv 0 (uncurry2 g)`. -/
theorem uncurry2_partial2X (hg : IsSmooth2 g) :
    uncurry2 (partial2X g) = PaperLib.Analysis.PDE.partialDeriv 0 (uncurry2 g) := by
  ext p; rw [uncurry2_apply, partial2X_apply,
    (hasDerivAt_partial2X_aux hg (p 0) (p 1)).deriv, vec2_eta]

/-- For smooth `g`, `partial2Y g` corresponds to `TauCeti.PDE.partialDeriv 1 (uncurry2 g)`. -/
theorem uncurry2_partial2Y (hg : IsSmooth2 g) :
    uncurry2 (partial2Y g) = PaperLib.Analysis.PDE.partialDeriv 1 (uncurry2 g) := by
  ext p; rw [uncurry2_apply, partial2Y_apply,
    (hasDerivAt_partial2Y_aux hg (p 0) (p 1)).deriv, vec2_eta]

theorem IsSmooth2.hasDerivAt_x (hg : IsSmooth2 g) (x y : ℝ) :
    HasDerivAt (fun x' ↦ g x' y) (partial2X g x y) x := by
  have h := hasDerivAt_partial2X_aux hg x y; rwa [partial2X_apply, h.deriv]
theorem IsSmooth2.hasDerivAt_y (hg : IsSmooth2 g) (x y : ℝ) :
    HasDerivAt (fun y' ↦ g x y') (partial2Y g x y) y := by
  have h := hasDerivAt_partial2Y_aux hg x y; rwa [partial2Y_apply, h.deriv]
theorem IsSmooth2.differentiableAt_x (hg : IsSmooth2 g) (x y : ℝ) :
    DifferentiableAt ℝ (fun x' ↦ g x' y) x := (hg.hasDerivAt_x x y).differentiableAt
theorem IsSmooth2.differentiableAt_y (hg : IsSmooth2 g) (x y : ℝ) :
    DifferentiableAt ℝ (fun y' ↦ g x y') y := (hg.hasDerivAt_y x y).differentiableAt
theorem IsSmooth2.partial2X (hg : IsSmooth2 g) : IsSmooth2 (partial2X g) := by
  rw [isSmooth2_iff, uncurry2_partial2X hg]
  exact PaperLib.Analysis.PDE.ContDiff.partialDeriv hg infty_add_one_le 0
theorem IsSmooth2.partial2Y (hg : IsSmooth2 g) : IsSmooth2 (partial2Y g) := by
  rw [isSmooth2_iff, uncurry2_partial2Y hg]
  exact PaperLib.Analysis.PDE.ContDiff.partialDeriv hg infty_add_one_le 1
theorem IsSmooth2.deriv2 (hg : IsSmooth2 g) (nx ny : ℕ) : IsSmooth2 (deriv2 nx ny g) :=
  iterate_pred (fun _ h ↦ h.partial2X) nx _ (iterate_pred (fun _ h ↦ h.partial2Y) ny g hg)

theorem isSmooth2_fst : IsSmooth2 (fun x _ ↦ x) := contDiff_coord 0
theorem isSmooth2_snd : IsSmooth2 (fun _ y ↦ y) := contDiff_coord 1
theorem IsSmooth2.const (c : ℝ) : IsSmooth2 (fun _ _ ↦ c) := contDiff_const
theorem IsSmooth2.add (hf : IsSmooth2 f) (hg : IsSmooth2 g) :
    IsSmooth2 (fun x y ↦ f x y + g x y) := ContDiff.add hf hg
theorem IsSmooth2.sub (hf : IsSmooth2 f) (hg : IsSmooth2 g) :
    IsSmooth2 (fun x y ↦ f x y - g x y) := ContDiff.sub hf hg
theorem IsSmooth2.neg (hg : IsSmooth2 g) : IsSmooth2 (fun x y ↦ -g x y) := ContDiff.neg hg
theorem IsSmooth2.const_mul (hg : IsSmooth2 g) (c : ℝ) : IsSmooth2 (fun x y ↦ c * g x y) :=
  contDiff_const.mul hg
theorem IsSmooth2.mul (hf : IsSmooth2 f) (hg : IsSmooth2 g) :
    IsSmooth2 (fun x y ↦ f x y * g x y) := ContDiff.mul hf hg
theorem IsSmooth2.pow (hg : IsSmooth2 g) (n : ℕ) : IsSmooth2 (fun x y ↦ g x y ^ n) :=
  ContDiff.pow hg n
theorem IsSmooth2.finset_sum {ι : Type*} (s : Finset ι) {h : ι → ℝ → ℝ → ℝ}
    (hh : ∀ k ∈ s, IsSmooth2 (h k)) : IsSmooth2 (fun x y ↦ ∑ k ∈ s, h k x y) := by
  simpa [uncurry2_def] using ContDiff.sum hh
theorem IsSmooth2.sin_comp (hg : IsSmooth2 g) : IsSmooth2 (fun x y ↦ Real.sin (g x y)) :=
  IsSmooth1.comp2 Real.contDiff_sin hg
theorem IsSmooth2.cos_comp (hg : IsSmooth2 g) : IsSmooth2 (fun x y ↦ Real.cos (g x y)) :=
  IsSmooth1.comp2 Real.contDiff_cos hg
theorem IsSmooth2.scale (hg : IsSmooth2 g) (sx sy : ℝ) :
    IsSmooth2 (fun x y ↦ g (sx * x) (sy * y)) := by
  have hv := contDiff_vec2 ((contDiff_const (c := sx)).mul (contDiff_coord (d := 2) 0))
    ((contDiff_const (c := sy)).mul (contDiff_coord (d := 2) 1))
  simpa [Function.comp_def, IsSmooth2, uncurry2_def] using ContDiff.comp hg hv

end Bridges2D

section Bridges3D
variable {f g : ℝ → ℝ → ℝ → ℝ}

private lemma hasDerivAt_partialX_aux (hf : IsSmooth3 f) (x y t : ℝ) :
    HasDerivAt (fun x' ↦ f x' y t)
      (PaperLib.Analysis.PDE.partialDeriv 0 (uncurry3 f) (vec3 x y t)) x := by
  simpa only [lineAt_vec3_zero, uncurry3_apply, vec3_zero, vec3_one, vec3_two] using
    hasDerivAt_lineAt_partialDeriv hf (vec3 x y t) 0

private lemma hasDerivAt_partialY_aux (hf : IsSmooth3 f) (x y t : ℝ) :
    HasDerivAt (fun y' ↦ f x y' t)
      (PaperLib.Analysis.PDE.partialDeriv 1 (uncurry3 f) (vec3 x y t)) y := by
  simpa only [lineAt_vec3_one, uncurry3_apply, vec3_zero, vec3_one, vec3_two] using
    hasDerivAt_lineAt_partialDeriv hf (vec3 x y t) 1

private lemma hasDerivAt_partialT_aux (hf : IsSmooth3 f) (x y t : ℝ) :
    HasDerivAt (fun t' ↦ f x y t')
      (PaperLib.Analysis.PDE.partialDeriv 2 (uncurry3 f) (vec3 x y t)) t := by
  simpa only [lineAt_vec3_two, uncurry3_apply, vec3_zero, vec3_one, vec3_two] using
    hasDerivAt_lineAt_partialDeriv hf (vec3 x y t) 2

/-- For smooth `f`, `partialX f` corresponds to `TauCeti.PDE.partialDeriv 0 (uncurry3 f)`. -/
theorem uncurry3_partialX (hf : IsSmooth3 f) :
    uncurry3 (partialX f) = PaperLib.Analysis.PDE.partialDeriv 0 (uncurry3 f) := by
  ext p; rw [uncurry3_apply, partialX_apply,
    (hasDerivAt_partialX_aux hf (p 0) (p 1) (p 2)).deriv, vec3_eta]

/-- For smooth `f`, `partialY f` corresponds to `TauCeti.PDE.partialDeriv 1 (uncurry3 f)`. -/
theorem uncurry3_partialY (hf : IsSmooth3 f) :
    uncurry3 (partialY f) = PaperLib.Analysis.PDE.partialDeriv 1 (uncurry3 f) := by
  ext p; rw [uncurry3_apply, partialY_apply,
    (hasDerivAt_partialY_aux hf (p 0) (p 1) (p 2)).deriv, vec3_eta]

/-- For smooth `f`, `partialT f` corresponds to `TauCeti.PDE.partialDeriv 2 (uncurry3 f)`. -/
theorem uncurry3_partialT (hf : IsSmooth3 f) :
    uncurry3 (partialT f) = PaperLib.Analysis.PDE.partialDeriv 2 (uncurry3 f) := by
  ext p; rw [uncurry3_apply, partialT_apply,
    (hasDerivAt_partialT_aux hf (p 0) (p 1) (p 2)).deriv, vec3_eta]

theorem IsSmooth3.hasDerivAt_x (hf : IsSmooth3 f) (x y t : ℝ) :
    HasDerivAt (fun x' ↦ f x' y t) (partialX f x y t) x := by
  have h := hasDerivAt_partialX_aux hf x y t; rwa [partialX_apply, h.deriv]
theorem IsSmooth3.hasDerivAt_y (hf : IsSmooth3 f) (x y t : ℝ) :
    HasDerivAt (fun y' ↦ f x y' t) (partialY f x y t) y := by
  have h := hasDerivAt_partialY_aux hf x y t; rwa [partialY_apply, h.deriv]
theorem IsSmooth3.hasDerivAt_t (hf : IsSmooth3 f) (x y t : ℝ) :
    HasDerivAt (fun t' ↦ f x y t') (partialT f x y t) t := by
  have h := hasDerivAt_partialT_aux hf x y t; rwa [partialT_apply, h.deriv]
theorem IsSmooth3.differentiableAt_x (hf : IsSmooth3 f) (x y t : ℝ) :
    DifferentiableAt ℝ (fun x' ↦ f x' y t) x := (hf.hasDerivAt_x x y t).differentiableAt
theorem IsSmooth3.differentiableAt_y (hf : IsSmooth3 f) (x y t : ℝ) :
    DifferentiableAt ℝ (fun y' ↦ f x y' t) y := (hf.hasDerivAt_y x y t).differentiableAt
theorem IsSmooth3.differentiableAt_t (hf : IsSmooth3 f) (x y t : ℝ) :
    DifferentiableAt ℝ (fun t' ↦ f x y t') t := (hf.hasDerivAt_t x y t).differentiableAt

theorem IsSmooth3.partialX (hf : IsSmooth3 f) : IsSmooth3 (partialX f) := by
  rw [isSmooth3_iff, uncurry3_partialX hf]
  exact PaperLib.Analysis.PDE.ContDiff.partialDeriv hf infty_add_one_le 0
theorem IsSmooth3.partialY (hf : IsSmooth3 f) : IsSmooth3 (partialY f) := by
  rw [isSmooth3_iff, uncurry3_partialY hf]
  exact PaperLib.Analysis.PDE.ContDiff.partialDeriv hf infty_add_one_le 1
theorem IsSmooth3.partialT (hf : IsSmooth3 f) : IsSmooth3 (partialT f) := by
  rw [isSmooth3_iff, uncurry3_partialT hf]
  exact PaperLib.Analysis.PDE.ContDiff.partialDeriv hf infty_add_one_le 2
theorem IsSmooth3.deriv3 (hf : IsSmooth3 f) (nx ny nt : ℕ) :
    IsSmooth3 (deriv3 nx ny nt f) :=
  iterate_pred (fun _ h ↦ h.partialX) nx _
    (iterate_pred (fun _ h ↦ h.partialY) ny _ (iterate_pred (fun _ h ↦ h.partialT) nt f hf))

theorem isSmooth3_coordX : IsSmooth3 (fun x _ _ ↦ x) := contDiff_coord 0
theorem isSmooth3_coordY : IsSmooth3 (fun _ y _ ↦ y) := contDiff_coord 1
theorem isSmooth3_coordT : IsSmooth3 (fun _ _ t ↦ t) := contDiff_coord 2
theorem IsSmooth3.const (c : ℝ) : IsSmooth3 (fun _ _ _ ↦ c) := contDiff_const
theorem IsSmooth3.add (hf : IsSmooth3 f) (hg : IsSmooth3 g) :
    IsSmooth3 (fun x y t ↦ f x y t + g x y t) := ContDiff.add hf hg
theorem IsSmooth3.sub (hf : IsSmooth3 f) (hg : IsSmooth3 g) :
    IsSmooth3 (fun x y t ↦ f x y t - g x y t) := ContDiff.sub hf hg
theorem IsSmooth3.neg (hf : IsSmooth3 f) : IsSmooth3 (fun x y t ↦ -f x y t) := ContDiff.neg hf
theorem IsSmooth3.const_mul (hf : IsSmooth3 f) (c : ℝ) :
    IsSmooth3 (fun x y t ↦ c * f x y t) := contDiff_const.mul hf
theorem IsSmooth3.mul (hf : IsSmooth3 f) (hg : IsSmooth3 g) :
    IsSmooth3 (fun x y t ↦ f x y t * g x y t) := ContDiff.mul hf hg
theorem IsSmooth3.pow (hf : IsSmooth3 f) (n : ℕ) : IsSmooth3 (fun x y t ↦ f x y t ^ n) :=
  ContDiff.pow hf n
theorem IsSmooth3.finset_sum {ι : Type*} (s : Finset ι) {h : ι → ℝ → ℝ → ℝ → ℝ}
    (hh : ∀ k ∈ s, IsSmooth3 (h k)) : IsSmooth3 (fun x y t ↦ ∑ k ∈ s, h k x y t) := by
  simpa [uncurry3_def] using ContDiff.sum hh
theorem IsSmooth3.sin_comp (hf : IsSmooth3 f) : IsSmooth3 (fun x y t ↦ Real.sin (f x y t)) :=
  IsSmooth1.comp3 Real.contDiff_sin hf
theorem IsSmooth3.cos_comp (hf : IsSmooth3 f) : IsSmooth3 (fun x y t ↦ Real.cos (f x y t)) :=
  IsSmooth1.comp3 Real.contDiff_cos hf
theorem IsSmooth3.scale (hf : IsSmooth3 f) (sx sy st : ℝ) :
    IsSmooth3 (fun x y t ↦ f (sx * x) (sy * y) (st * t)) := by
  have hv := contDiff_vec3 ((contDiff_const (c := sx)).mul (contDiff_coord (d := 3) 0))
    ((contDiff_const (c := sy)).mul (contDiff_coord (d := 3) 1))
    ((contDiff_const (c := st)).mul (contDiff_coord (d := 3) 2))
  simpa [Function.comp_def, IsSmooth3, uncurry3_def] using ContDiff.comp hf hv

end Bridges3D

section Bridges4D
variable {φ ψ : ℝ → ℝ → ℝ → ℝ → ℝ}

private lemma hasDerivAt_partial4X_aux (hφ : IsSmooth4 φ) (x y z t : ℝ) :
    HasDerivAt (fun x' ↦ φ x' y z t)
      (PaperLib.Analysis.PDE.partialDeriv 0 (uncurry4 φ) (vec4 x y z t)) x := by
  simpa only [lineAt_vec4_zero, uncurry4_apply, vec4_zero, vec4_one, vec4_two, vec4_three] using
    hasDerivAt_lineAt_partialDeriv hφ (vec4 x y z t) 0

private lemma hasDerivAt_partial4Y_aux (hφ : IsSmooth4 φ) (x y z t : ℝ) :
    HasDerivAt (fun y' ↦ φ x y' z t)
      (PaperLib.Analysis.PDE.partialDeriv 1 (uncurry4 φ) (vec4 x y z t)) y := by
  simpa only [lineAt_vec4_one, uncurry4_apply, vec4_zero, vec4_one, vec4_two, vec4_three] using
    hasDerivAt_lineAt_partialDeriv hφ (vec4 x y z t) 1

private lemma hasDerivAt_partial4Z_aux (hφ : IsSmooth4 φ) (x y z t : ℝ) :
    HasDerivAt (fun z' ↦ φ x y z' t)
      (PaperLib.Analysis.PDE.partialDeriv 2 (uncurry4 φ) (vec4 x y z t)) z := by
  simpa only [lineAt_vec4_two, uncurry4_apply, vec4_zero, vec4_one, vec4_two, vec4_three] using
    hasDerivAt_lineAt_partialDeriv hφ (vec4 x y z t) 2

private lemma hasDerivAt_partial4T_aux (hφ : IsSmooth4 φ) (x y z t : ℝ) :
    HasDerivAt (fun t' ↦ φ x y z t')
      (PaperLib.Analysis.PDE.partialDeriv 3 (uncurry4 φ) (vec4 x y z t)) t := by
  simpa only [lineAt_vec4_three, uncurry4_apply, vec4_zero, vec4_one, vec4_two, vec4_three] using
    hasDerivAt_lineAt_partialDeriv hφ (vec4 x y z t) 3

/-- For smooth `φ`, `partial4X φ` corresponds to `TauCeti.PDE.partialDeriv 0 (uncurry4 φ)`. -/
theorem uncurry4_partial4X (hφ : IsSmooth4 φ) :
    uncurry4 (partial4X φ) = PaperLib.Analysis.PDE.partialDeriv 0 (uncurry4 φ) := by
  ext p; rw [uncurry4_apply, partial4X_apply,
    (hasDerivAt_partial4X_aux hφ (p 0) (p 1) (p 2) (p 3)).deriv, vec4_eta]

/-- For smooth `φ`, `partial4Y φ` corresponds to `TauCeti.PDE.partialDeriv 1 (uncurry4 φ)`. -/
theorem uncurry4_partial4Y (hφ : IsSmooth4 φ) :
    uncurry4 (partial4Y φ) = PaperLib.Analysis.PDE.partialDeriv 1 (uncurry4 φ) := by
  ext p; rw [uncurry4_apply, partial4Y_apply,
    (hasDerivAt_partial4Y_aux hφ (p 0) (p 1) (p 2) (p 3)).deriv, vec4_eta]

/-- For smooth `φ`, `partial4Z φ` corresponds to `TauCeti.PDE.partialDeriv 2 (uncurry4 φ)`. -/
theorem uncurry4_partial4Z (hφ : IsSmooth4 φ) :
    uncurry4 (partial4Z φ) = PaperLib.Analysis.PDE.partialDeriv 2 (uncurry4 φ) := by
  ext p; rw [uncurry4_apply, partial4Z_apply,
    (hasDerivAt_partial4Z_aux hφ (p 0) (p 1) (p 2) (p 3)).deriv, vec4_eta]

/-- For smooth `φ`, `partial4T φ` corresponds to `TauCeti.PDE.partialDeriv 3 (uncurry4 φ)`. -/
theorem uncurry4_partial4T (hφ : IsSmooth4 φ) :
    uncurry4 (partial4T φ) = PaperLib.Analysis.PDE.partialDeriv 3 (uncurry4 φ) := by
  ext p; rw [uncurry4_apply, partial4T_apply,
    (hasDerivAt_partial4T_aux hφ (p 0) (p 1) (p 2) (p 3)).deriv, vec4_eta]

theorem IsSmooth4.hasDerivAt_x (hφ : IsSmooth4 φ) (x y z t : ℝ) :
    HasDerivAt (fun x' ↦ φ x' y z t) (partial4X φ x y z t) x := by
  have h := hasDerivAt_partial4X_aux hφ x y z t; rwa [partial4X_apply, h.deriv]
theorem IsSmooth4.hasDerivAt_y (hφ : IsSmooth4 φ) (x y z t : ℝ) :
    HasDerivAt (fun y' ↦ φ x y' z t) (partial4Y φ x y z t) y := by
  have h := hasDerivAt_partial4Y_aux hφ x y z t; rwa [partial4Y_apply, h.deriv]
theorem IsSmooth4.hasDerivAt_z (hφ : IsSmooth4 φ) (x y z t : ℝ) :
    HasDerivAt (fun z' ↦ φ x y z' t) (partial4Z φ x y z t) z := by
  have h := hasDerivAt_partial4Z_aux hφ x y z t; rwa [partial4Z_apply, h.deriv]
theorem IsSmooth4.hasDerivAt_t (hφ : IsSmooth4 φ) (x y z t : ℝ) :
    HasDerivAt (fun t' ↦ φ x y z t') (partial4T φ x y z t) t := by
  have h := hasDerivAt_partial4T_aux hφ x y z t; rwa [partial4T_apply, h.deriv]
theorem IsSmooth4.differentiableAt_x (hφ : IsSmooth4 φ) (x y z t : ℝ) :
    DifferentiableAt ℝ (fun x' ↦ φ x' y z t) x := (hφ.hasDerivAt_x x y z t).differentiableAt
theorem IsSmooth4.differentiableAt_y (hφ : IsSmooth4 φ) (x y z t : ℝ) :
    DifferentiableAt ℝ (fun y' ↦ φ x y' z t) y := (hφ.hasDerivAt_y x y z t).differentiableAt
theorem IsSmooth4.differentiableAt_z (hφ : IsSmooth4 φ) (x y z t : ℝ) :
    DifferentiableAt ℝ (fun z' ↦ φ x y z' t) z := (hφ.hasDerivAt_z x y z t).differentiableAt
theorem IsSmooth4.differentiableAt_t (hφ : IsSmooth4 φ) (x y z t : ℝ) :
    DifferentiableAt ℝ (fun t' ↦ φ x y z t') t := (hφ.hasDerivAt_t x y z t).differentiableAt

theorem IsSmooth4.partial4X (hφ : IsSmooth4 φ) : IsSmooth4 (partial4X φ) := by
  rw [isSmooth4_iff, uncurry4_partial4X hφ]
  exact PaperLib.Analysis.PDE.ContDiff.partialDeriv hφ infty_add_one_le 0
theorem IsSmooth4.partial4Y (hφ : IsSmooth4 φ) : IsSmooth4 (partial4Y φ) := by
  rw [isSmooth4_iff, uncurry4_partial4Y hφ]
  exact PaperLib.Analysis.PDE.ContDiff.partialDeriv hφ infty_add_one_le 1
theorem IsSmooth4.partial4Z (hφ : IsSmooth4 φ) : IsSmooth4 (partial4Z φ) := by
  rw [isSmooth4_iff, uncurry4_partial4Z hφ]
  exact PaperLib.Analysis.PDE.ContDiff.partialDeriv hφ infty_add_one_le 2
theorem IsSmooth4.partial4T (hφ : IsSmooth4 φ) : IsSmooth4 (partial4T φ) := by
  rw [isSmooth4_iff, uncurry4_partial4T hφ]
  exact PaperLib.Analysis.PDE.ContDiff.partialDeriv hφ infty_add_one_le 3

theorem isSmooth4_coordX : IsSmooth4 (fun x _ _ _ ↦ x) := contDiff_coord 0
theorem isSmooth4_coordY : IsSmooth4 (fun _ y _ _ ↦ y) := contDiff_coord 1
theorem isSmooth4_coordZ : IsSmooth4 (fun _ _ z _ ↦ z) := contDiff_coord 2
theorem isSmooth4_coordT : IsSmooth4 (fun _ _ _ t ↦ t) := contDiff_coord 3
theorem IsSmooth4.const (c : ℝ) : IsSmooth4 (fun _ _ _ _ ↦ c) := contDiff_const
theorem IsSmooth4.add (hφ : IsSmooth4 φ) (hψ : IsSmooth4 ψ) :
    IsSmooth4 (fun x y z t ↦ φ x y z t + ψ x y z t) := ContDiff.add hφ hψ
theorem IsSmooth4.sub (hφ : IsSmooth4 φ) (hψ : IsSmooth4 ψ) :
    IsSmooth4 (fun x y z t ↦ φ x y z t - ψ x y z t) := ContDiff.sub hφ hψ
theorem IsSmooth4.neg (hφ : IsSmooth4 φ) : IsSmooth4 (fun x y z t ↦ -φ x y z t) := ContDiff.neg hφ
theorem IsSmooth4.const_mul (hφ : IsSmooth4 φ) (c : ℝ) :
    IsSmooth4 (fun x y z t ↦ c * φ x y z t) := contDiff_const.mul hφ
theorem IsSmooth4.mul (hφ : IsSmooth4 φ) (hψ : IsSmooth4 ψ) :
    IsSmooth4 (fun x y z t ↦ φ x y z t * ψ x y z t) := ContDiff.mul hφ hψ
theorem IsSmooth4.pow (hφ : IsSmooth4 φ) (n : ℕ) : IsSmooth4 (fun x y z t ↦ φ x y z t ^ n) :=
  ContDiff.pow hφ n
theorem IsSmooth4.finset_sum {ι : Type*} (s : Finset ι) {χ : ι → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hχ : ∀ k ∈ s, IsSmooth4 (χ k)) : IsSmooth4 (fun x y z t ↦ ∑ k ∈ s, χ k x y z t) := by
  simpa [uncurry4_def] using ContDiff.sum hχ
theorem IsSmooth4.sin_comp (hφ : IsSmooth4 φ) :
    IsSmooth4 (fun x y z t ↦ Real.sin (φ x y z t)) := IsSmooth1.comp4 Real.contDiff_sin hφ
theorem IsSmooth4.cos_comp (hφ : IsSmooth4 φ) :
    IsSmooth4 (fun x y z t ↦ Real.cos (φ x y z t)) := IsSmooth1.comp4 Real.contDiff_cos hφ
theorem IsSmooth4.scale (hφ : IsSmooth4 φ) (sx sy sz st : ℝ) :
    IsSmooth4 (fun x y z t ↦ φ (sx * x) (sy * y) (sz * z) (st * t)) := by
  have hv := contDiff_vec4 ((contDiff_const (c := sx)).mul (contDiff_coord (d := 4) 0))
    ((contDiff_const (c := sy)).mul (contDiff_coord (d := 4) 1))
    ((contDiff_const (c := sz)).mul (contDiff_coord (d := 4) 2))
    ((contDiff_const (c := st)).mul (contDiff_coord (d := 4) 3))
  simpa [Function.comp_def, IsSmooth4, uncurry4_def] using ContDiff.comp hφ hv

/-- Evaluating a smooth 4D potential `φ(x, y, z, t)` along a smooth 3D surface `z = ζ(x, y, t)`
yields an `IsSmooth3` field. -/
theorem IsSmooth4.comp_surface {ζ : ℝ → ℝ → ℝ → ℝ} (hφ : IsSmooth4 φ) (hz : IsSmooth3 ζ) :
    IsSmooth3 (fun x y t ↦ φ x y (ζ x y t) t) := by
  have hv := contDiff_vec4 (contDiff_coord (d := 3) 0) (contDiff_coord (d := 3) 1) hz
    (contDiff_coord (d := 3) 2)
  simpa [Function.comp_def, IsSmooth3, uncurry3_def, uncurry4_def] using ContDiff.comp hφ hv

end Bridges4D

/-! ### Dimensional Lifts and Vertical Monomial Multipliers -/

/-- Lift a time-independent 2D bathymetry profile `h(x, y)` to 3D `(x, y, t)`. -/
def liftBathymetry (h : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ h x y
theorem liftBathymetry_def (h : ℝ → ℝ → ℝ) : liftBathymetry h = fun x y _ ↦ h x y := rfl
@[simp, grind =] theorem liftBathymetry_apply (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    liftBathymetry h x y t = h x y := rfl

/-- Lifting an `IsSmooth2` bathymetry profile produces an `IsSmooth3` field. -/
theorem IsSmooth2.liftBathymetry {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) :
    IsSmooth3 (liftBathymetry h) := by
  have hv := contDiff_vec2 (contDiff_coord (d := 3) 0) (contDiff_coord (d := 3) 1)
  simpa [Function.comp_def, IsSmooth3, uncurry3_def, uncurry2_def] using ContDiff.comp hh hv

@[simp] theorem partialX_liftBathymetry (h : ℝ → ℝ → ℝ) :
    partialX (liftBathymetry h) = liftBathymetry (partial2X h) := rfl
@[simp] theorem partialY_liftBathymetry (h : ℝ → ℝ → ℝ) :
    partialY (liftBathymetry h) = liftBathymetry (partial2Y h) := rfl
@[simp] theorem partialT_liftBathymetry (h : ℝ → ℝ → ℝ) :
    partialT (liftBathymetry h) = fun _ _ _ ↦ 0 := ext3 fun _ _ _ ↦ by simp [partialT_apply]

/-- Purely spatial iterated derivatives of `liftBathymetry h` equal `liftBathymetry` applied to
`deriv2 nx ny h`. -/
@[simp] theorem deriv3_liftBathymetry_zero (nx ny : ℕ) (h : ℝ → ℝ → ℝ) :
    deriv3 nx ny 0 (liftBathymetry h) = liftBathymetry (deriv2 nx ny h) := by
  simp only [deriv3_def, deriv2_def, Function.iterate_zero_apply,
    iterate_semiconj liftBathymetry partial2Y partialY partialY_liftBathymetry ny h,
    iterate_semiconj liftBathymetry partial2X partialX partialX_liftBathymetry nx _]

/-- Lift a `(1+1)`-dimensional wave profile `u(x, t)` to `(2+1)`-dimensional `(x, y, t)`
independently of the transverse coordinate `y`. -/
def lift1DSurface (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun x _ t ↦ u x t
theorem lift1DSurface_def (u : ℝ → ℝ → ℝ) : lift1DSurface u = fun x _ t ↦ u x t := rfl
@[simp, grind =] theorem lift1DSurface_apply (u : ℝ → ℝ → ℝ) (x y t : ℝ) :
    lift1DSurface u x y t = u x t := rfl

/-- Lifting an `IsSmooth2` `(1+1)`D surface profile produces an `IsSmooth3` field. -/
theorem IsSmooth2.lift1DSurface {u : ℝ → ℝ → ℝ} (hu : IsSmooth2 u) :
    IsSmooth3 (lift1DSurface u) := by
  have hv := contDiff_vec2 (contDiff_coord (d := 3) 0) (contDiff_coord (d := 3) 2)
  simpa [Function.comp_def, IsSmooth3, uncurry3_def, uncurry2_def] using ContDiff.comp hu hv

@[simp] theorem partialX_lift1DSurface (u : ℝ → ℝ → ℝ) :
    partialX (lift1DSurface u) = lift1DSurface (partial2X u) := rfl
@[simp] theorem partialY_lift1DSurface (u : ℝ → ℝ → ℝ) :
    partialY (lift1DSurface u) = fun _ _ _ ↦ 0 := ext3 fun _ _ _ ↦ by simp [partialY_apply]
@[simp] theorem partialT_lift1DSurface (u : ℝ → ℝ → ℝ) :
    partialT (lift1DSurface u) = lift1DSurface (partial2Y u) := rfl

/-- Iterated `(x, t)`-derivatives of `lift1DSurface u` with zero `y`-order equal
`lift1DSurface (deriv2 nx nt u)`. -/
@[simp] theorem deriv3_lift1DSurface (nx nt : ℕ) (u : ℝ → ℝ → ℝ) :
    deriv3 nx 0 nt (lift1DSurface u) = lift1DSurface (deriv2 nx nt u) := by
  simp only [deriv3_def, deriv2_def, Function.iterate_zero_apply,
    iterate_semiconj lift1DSurface partial2Y partialT partialT_lift1DSurface nt u,
    iterate_semiconj lift1DSurface partial2X partialX partialX_lift1DSurface nx _]

/-- Lift a 1D bottom profile `h₁(x)` to 2D `(x, y)` independently of `y`. -/
def lift1DBathymetry (h₁ : ℝ → ℝ) : ℝ → ℝ → ℝ := fun x _ ↦ h₁ x
theorem lift1DBathymetry_def (h₁ : ℝ → ℝ) : lift1DBathymetry h₁ = fun x _ ↦ h₁ x := rfl
@[simp, grind =] theorem lift1DBathymetry_apply (h₁ : ℝ → ℝ) (x y : ℝ) :
    lift1DBathymetry h₁ x y = h₁ x := rfl

/-- Lifting an `IsSmooth1` bottom profile produces an `IsSmooth2` function. -/
theorem IsSmooth1.lift1DBathymetry {h₁ : ℝ → ℝ} (hh : IsSmooth1 h₁) :
    IsSmooth2 (lift1DBathymetry h₁) := ContDiff.comp hh (contDiff_coord (d := 2) 0)

@[simp] theorem partial2X_lift1DBathymetry (h₁ : ℝ → ℝ) :
    partial2X (lift1DBathymetry h₁) = lift1DBathymetry (deriv h₁) := rfl
@[simp] theorem partial2Y_lift1DBathymetry (h₁ : ℝ → ℝ) :
    partial2Y (lift1DBathymetry h₁) = fun _ _ ↦ 0 := ext2 fun _ _ ↦ by simp [partial2Y_apply]

/-- Vertical monomial term `(x, y, z, t) ↦ z ^ m * g(x, y, t)` in the potential expansion. -/
def zPowMul (m : ℕ) (g : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ := fun x y z t ↦ z ^ m * g x y t
theorem zPowMul_def (m : ℕ) (g : ℝ → ℝ → ℝ → ℝ) :
    zPowMul m g = fun x y z t ↦ z ^ m * g x y t := rfl
@[simp, grind =] theorem zPowMul_apply (m : ℕ) (g : ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    zPowMul m g x y z t = z ^ m * g x y t := rfl

/-- Multiplying an `IsSmooth3` coefficient `g(x, y, t)` by `z ^ m` yields an `IsSmooth4` field. -/
theorem IsSmooth3.zPowMul {g : ℝ → ℝ → ℝ → ℝ} (hg : IsSmooth3 g) (m : ℕ) :
    IsSmooth4 (zPowMul m g) := by
  have hv := contDiff_vec3 (contDiff_coord (d := 4) 0) (contDiff_coord (d := 4) 1)
    (contDiff_coord (d := 4) 3)
  have hg4 : IsSmooth4 (fun x y _ t ↦ g x y t) := by
    simpa [Function.comp_def, IsSmooth4, uncurry4_def, uncurry3_def] using ContDiff.comp hg hv
  exact (isSmooth4_coordZ.pow m).mul hg4

@[simp] theorem partial4X_zPowMul (m : ℕ) (g : ℝ → ℝ → ℝ → ℝ) :
    partial4X (zPowMul m g) = zPowMul m (partialX g) :=
  ext4 fun _ _ _ _ ↦ by simp [partial4X_apply, partialX_apply, deriv_const_mul_field]
@[simp] theorem partial4Y_zPowMul (m : ℕ) (g : ℝ → ℝ → ℝ → ℝ) :
    partial4Y (zPowMul m g) = zPowMul m (partialY g) :=
  ext4 fun _ _ _ _ ↦ by simp [partial4Y_apply, partialY_apply, deriv_const_mul_field]
@[simp] theorem partial4T_zPowMul (m : ℕ) (g : ℝ → ℝ → ℝ → ℝ) :
    partial4T (zPowMul m g) = zPowMul m (partialT g) :=
  ext4 fun _ _ _ _ ↦ by simp [partial4T_apply, partialT_apply, deriv_const_mul_field]
@[simp] theorem partial4Z_zPowMul (m : ℕ) (g : ℝ → ℝ → ℝ → ℝ) :
    partial4Z (zPowMul m g) = zPowMul (m - 1) (fun x y t ↦ (m : ℝ) * g x y t) :=
  ext4 fun _ _ _ _ ↦ by
    simp only [partial4Z_apply, zPowMul_apply, deriv_mul_const_field, deriv_pow_field]; ring

/-! ### Schwarz Symmetry and Iterated Derivative Shift Laws -/

/-- Schwarz symmetry of `partial2X` and `partial2Y` on smooth 2D functions. -/
theorem partial2X_partial2Y_comm {g : ℝ → ℝ → ℝ} (hg : IsSmooth2 g) :
    partial2X (partial2Y g) = partial2Y (partial2X g) := by
  apply uncurry2_injective
  rw [uncurry2_partial2X hg.partial2Y, uncurry2_partial2Y hg,
    uncurry2_partial2Y hg.partial2X, uncurry2_partial2X hg]
  ext p
  exact PaperLib.Analysis.PDE.partialDeriv_comm (hg.contDiffAt.of_le two_le_infty) 0 1

/-- Applying `partial2Y` shifts the `y`-order of `deriv2` on smooth 2D functions. -/
theorem partial2Y_deriv2 {g : ℝ → ℝ → ℝ} (hg : IsSmooth2 g) (nx ny : ℕ) :
    partial2Y (deriv2 nx ny g) = deriv2 nx (ny + 1) g := by
  induction nx with
  | zero => simp [deriv2_def, Function.iterate_succ_apply']
  | succ k ih =>
    rw [← partial2X_deriv2, ← partial2X_partial2Y_comm (hg.deriv2 k ny), ih, partial2X_deriv2]

/-- Composition of `deriv2` operators adds multi-indices on smooth 2D functions. -/
theorem deriv2_comm_deriv2 {g : ℝ → ℝ → ℝ} (hg : IsSmooth2 g) (a₁ b₁ a₂ b₂ : ℕ) :
    deriv2 a₁ b₁ (deriv2 a₂ b₂ g) = deriv2 (a₁ + a₂) (b₁ + b₂) g := by
  have hb : ∀ k, deriv2 0 k (deriv2 a₂ b₂ g) = deriv2 a₂ (k + b₂) g := fun k ↦ by
    induction k with
    | zero => simp [deriv2_def]
    | succ k ih =>
      calc deriv2 0 (k + 1) (deriv2 a₂ b₂ g)
          = partial2Y (deriv2 0 k (deriv2 a₂ b₂ g)) := by
            simp [deriv2_def, Function.iterate_succ_apply']
        _ = deriv2 a₂ (k + 1 + b₂) g := by rw [ih, partial2Y_deriv2 hg, Nat.succ_add]
  induction a₁ with
  | zero => simpa using hb b₁
  | succ k ih => rw [← partial2X_deriv2, ih, partial2X_deriv2, Nat.succ_add]

/-- Schwarz symmetry of `partialX` and `partialY` on smooth 3D functions. -/
theorem partialX_partialY_comm {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) :
    partialX (partialY f) = partialY (partialX f) := by
  apply uncurry3_injective
  rw [uncurry3_partialX hf.partialY, uncurry3_partialY hf,
    uncurry3_partialY hf.partialX, uncurry3_partialX hf]
  ext p
  exact PaperLib.Analysis.PDE.partialDeriv_comm (hf.contDiffAt.of_le two_le_infty) 0 1

/-- Schwarz symmetry of `partialX` and `partialT` on smooth 3D functions. -/
theorem partialX_partialT_comm {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) :
    partialX (partialT f) = partialT (partialX f) := by
  apply uncurry3_injective
  rw [uncurry3_partialX hf.partialT, uncurry3_partialT hf,
    uncurry3_partialT hf.partialX, uncurry3_partialX hf]
  ext p
  exact PaperLib.Analysis.PDE.partialDeriv_comm (hf.contDiffAt.of_le two_le_infty) 0 2

/-- Schwarz symmetry of `partialY` and `partialT` on smooth 3D functions. -/
theorem partialY_partialT_comm {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) :
    partialY (partialT f) = partialT (partialY f) := by
  apply uncurry3_injective
  rw [uncurry3_partialY hf.partialT, uncurry3_partialT hf,
    uncurry3_partialT hf.partialY, uncurry3_partialY hf]
  ext p
  exact PaperLib.Analysis.PDE.partialDeriv_comm (hf.contDiffAt.of_le two_le_infty) 1 2

/-- Applying `partialY` shifts the `y`-order of `deriv3` on smooth 3D functions. -/
theorem partialY_deriv3 {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (nx ny nt : ℕ) :
    partialY (deriv3 nx ny nt f) = deriv3 nx (ny + 1) nt f := by
  induction nx with
  | zero => simp [deriv3_def, Function.iterate_succ_apply']
  | succ k ih =>
    rw [← partialX_deriv3, ← partialX_partialY_comm (hf.deriv3 k ny nt), ih, partialX_deriv3]

/-- Applying `partialT` shifts the `t`-order of `deriv3` on smooth 3D functions. -/
theorem partialT_deriv3 {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (nx ny nt : ℕ) :
    partialT (deriv3 nx ny nt f) = deriv3 nx ny (nt + 1) f := by
  have h0 : ∀ k, partialT (deriv3 0 k nt f) = deriv3 0 k (nt + 1) f := fun k ↦ by
    induction k with
    | zero => simp [deriv3_def, Function.iterate_succ_apply']
    | succ k ih =>
      rw [← partialY_deriv3 hf 0 k nt, ← partialY_partialT_comm (hf.deriv3 0 k nt), ih,
        partialY_deriv3 hf 0 k (nt + 1)]
  induction nx with
  | zero => exact h0 ny
  | succ k ih =>
    rw [← partialX_deriv3, ← partialX_partialT_comm (hf.deriv3 k ny nt), ih, partialX_deriv3]

/-- Composition of `deriv3` operators adds multi-indices on smooth 3D functions. -/
theorem deriv3_comm_deriv3 {f : ℝ → ℝ → ℝ → ℝ} (hf : IsSmooth3 f) (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    deriv3 a₁ b₁ c₁ (deriv3 a₂ b₂ c₂ f) = deriv3 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) f := by
  have hc : ∀ k, deriv3 0 0 k (deriv3 a₂ b₂ c₂ f) = deriv3 a₂ b₂ (k + c₂) f := fun k ↦ by
    induction k with
    | zero => simp [deriv3_def]
    | succ k ih =>
      calc deriv3 0 0 (k + 1) (deriv3 a₂ b₂ c₂ f)
          = partialT (deriv3 0 0 k (deriv3 a₂ b₂ c₂ f)) := by
            simp [deriv3_def, Function.iterate_succ_apply']
        _ = deriv3 a₂ b₂ (k + 1 + c₂) f := by rw [ih, partialT_deriv3 hf, Nat.succ_add]
  have hb : ∀ k, deriv3 0 k c₁ (deriv3 a₂ b₂ c₂ f) = deriv3 a₂ (k + b₂) (c₁ + c₂) f := fun k ↦ by
    induction k with
    | zero => simpa using hc c₁
    | succ k ih =>
      calc deriv3 0 (k + 1) c₁ (deriv3 a₂ b₂ c₂ f)
          = partialY (deriv3 0 k c₁ (deriv3 a₂ b₂ c₂ f)) := by
            simp [deriv3_def, Function.iterate_succ_apply']
        _ = deriv3 a₂ (k + 1 + b₂) (c₁ + c₂) f := by rw [ih, partialY_deriv3 hf, Nat.succ_add]
  induction a₁ with
  | zero => simpa using hb b₁
  | succ k ih => rw [← partialX_deriv3, ih, partialX_deriv3, Nat.succ_add]

/-! ### Unconditional, Smoothness-Guarded, and Scaling Derivative Calculus Rules -/

section Calculus2D
variable {f g : ℝ → ℝ → ℝ}

@[simp] theorem partial2X_const (c : ℝ) : partial2X (fun _ _ ↦ c) = fun _ _ ↦ 0 :=
  ext2 fun _ _ ↦ by simp [partial2X_apply]
theorem partial2X_const_apply (c x y : ℝ) : partial2X (fun _ _ ↦ c) x y = 0 := by simp
@[simp] theorem partial2Y_const (c : ℝ) : partial2Y (fun _ _ ↦ c) = fun _ _ ↦ 0 :=
  ext2 fun _ _ ↦ by simp [partial2Y_apply]
theorem partial2Y_const_apply (c x y : ℝ) : partial2Y (fun _ _ ↦ c) x y = 0 := by simp
@[simp] theorem partial2X_neg (g : ℝ → ℝ → ℝ) :
    partial2X (fun x y ↦ -g x y) = fun x y ↦ -partial2X g x y :=
  ext2 fun _ _ ↦ deriv.fun_neg
theorem partial2X_neg_apply (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    partial2X (fun x y ↦ -g x y) x y = -partial2X g x y := by simp
@[simp] theorem partial2Y_neg (g : ℝ → ℝ → ℝ) :
    partial2Y (fun x y ↦ -g x y) = fun x y ↦ -partial2Y g x y :=
  ext2 fun _ _ ↦ deriv.fun_neg
theorem partial2Y_neg_apply (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    partial2Y (fun x y ↦ -g x y) x y = -partial2Y g x y := by simp
@[simp] theorem partial2X_const_mul (c : ℝ) (g : ℝ → ℝ → ℝ) :
    partial2X (fun x y ↦ c * g x y) = fun x y ↦ c * partial2X g x y :=
  ext2 fun _ _ ↦ deriv_const_mul_field c
theorem partial2X_const_mul_apply (c : ℝ) (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    partial2X (fun x y ↦ c * g x y) x y = c * partial2X g x y := by simp
@[simp] theorem partial2Y_const_mul (c : ℝ) (g : ℝ → ℝ → ℝ) :
    partial2Y (fun x y ↦ c * g x y) = fun x y ↦ c * partial2Y g x y :=
  ext2 fun _ _ ↦ deriv_const_mul_field c
theorem partial2Y_const_mul_apply (c : ℝ) (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    partial2Y (fun x y ↦ c * g x y) x y = c * partial2Y g x y := by simp

theorem partial2X_add_apply (hf : IsSmooth2 f) (hg : IsSmooth2 g) (x y : ℝ) :
    partial2X (fun x y ↦ f x y + g x y) x y = partial2X f x y + partial2X g x y :=
  deriv_fun_add (hf.differentiableAt_x x y) (hg.differentiableAt_x x y)
theorem partial2X_add (hf : IsSmooth2 f) (hg : IsSmooth2 g) :
    partial2X (fun x y ↦ f x y + g x y) = fun x y ↦ partial2X f x y + partial2X g x y :=
  ext2 (partial2X_add_apply hf hg)
theorem partial2X_sub_apply (hf : IsSmooth2 f) (hg : IsSmooth2 g) (x y : ℝ) :
    partial2X (fun x y ↦ f x y - g x y) x y = partial2X f x y - partial2X g x y :=
  deriv_fun_sub (hf.differentiableAt_x x y) (hg.differentiableAt_x x y)
theorem partial2X_sub (hf : IsSmooth2 f) (hg : IsSmooth2 g) :
    partial2X (fun x y ↦ f x y - g x y) = fun x y ↦ partial2X f x y - partial2X g x y :=
  ext2 (partial2X_sub_apply hf hg)
theorem partial2X_mul_apply (hf : IsSmooth2 f) (hg : IsSmooth2 g) (x y : ℝ) :
    partial2X (fun x y ↦ f x y * g x y) x y = partial2X f x y * g x y + f x y * partial2X g x y :=
  deriv_fun_mul (hf.differentiableAt_x x y) (hg.differentiableAt_x x y)
theorem partial2X_mul (hf : IsSmooth2 f) (hg : IsSmooth2 g) :
    partial2X (fun x y ↦ f x y * g x y) =
      fun x y ↦ partial2X f x y * g x y + f x y * partial2X g x y :=
  ext2 (partial2X_mul_apply hf hg)
theorem partial2X_pow_apply (hg : IsSmooth2 g) (n : ℕ) (x y : ℝ) :
    partial2X (fun x y ↦ g x y ^ n) x y = (n : ℝ) * g x y ^ (n - 1) * partial2X g x y :=
  deriv_fun_pow (hg.differentiableAt_x x y) n
theorem partial2X_pow (hg : IsSmooth2 g) (n : ℕ) :
    partial2X (fun x y ↦ g x y ^ n) = fun x y ↦ (n : ℝ) * g x y ^ (n - 1) * partial2X g x y :=
  ext2 (partial2X_pow_apply hg n)
theorem partial2X_sq_apply (hg : IsSmooth2 g) (x y : ℝ) :
    partial2X (fun x y ↦ g x y ^ 2) x y = 2 * g x y * partial2X g x y := by
  simpa using partial2X_pow_apply hg 2 x y
theorem partial2X_sq (hg : IsSmooth2 g) :
    partial2X (fun x y ↦ g x y ^ 2) = fun x y ↦ 2 * g x y * partial2X g x y :=
  ext2 (partial2X_sq_apply hg)
theorem partial2X_finset_sum_apply {ι : Type*} (s : Finset ι) {h : ι → ℝ → ℝ → ℝ}
    (hh : ∀ k ∈ s, IsSmooth2 (h k)) (x y : ℝ) :
    partial2X (fun x y ↦ ∑ k ∈ s, h k x y) x y = ∑ k ∈ s, partial2X (h k) x y :=
  deriv_fun_sum fun k hk ↦ (hh k hk).differentiableAt_x x y
theorem partial2X_finset_sum {ι : Type*} (s : Finset ι) {h : ι → ℝ → ℝ → ℝ}
    (hh : ∀ k ∈ s, IsSmooth2 (h k)) :
    partial2X (fun x y ↦ ∑ k ∈ s, h k x y) = fun x y ↦ ∑ k ∈ s, partial2X (h k) x y :=
  ext2 (partial2X_finset_sum_apply s hh)

theorem partial2Y_add_apply (hf : IsSmooth2 f) (hg : IsSmooth2 g) (x y : ℝ) :
    partial2Y (fun x y ↦ f x y + g x y) x y = partial2Y f x y + partial2Y g x y :=
  deriv_fun_add (hf.differentiableAt_y x y) (hg.differentiableAt_y x y)
theorem partial2Y_add (hf : IsSmooth2 f) (hg : IsSmooth2 g) :
    partial2Y (fun x y ↦ f x y + g x y) = fun x y ↦ partial2Y f x y + partial2Y g x y :=
  ext2 (partial2Y_add_apply hf hg)
theorem partial2Y_sub_apply (hf : IsSmooth2 f) (hg : IsSmooth2 g) (x y : ℝ) :
    partial2Y (fun x y ↦ f x y - g x y) x y = partial2Y f x y - partial2Y g x y :=
  deriv_fun_sub (hf.differentiableAt_y x y) (hg.differentiableAt_y x y)
theorem partial2Y_sub (hf : IsSmooth2 f) (hg : IsSmooth2 g) :
    partial2Y (fun x y ↦ f x y - g x y) = fun x y ↦ partial2Y f x y - partial2Y g x y :=
  ext2 (partial2Y_sub_apply hf hg)
theorem partial2Y_mul_apply (hf : IsSmooth2 f) (hg : IsSmooth2 g) (x y : ℝ) :
    partial2Y (fun x y ↦ f x y * g x y) x y = partial2Y f x y * g x y + f x y * partial2Y g x y :=
  deriv_fun_mul (hf.differentiableAt_y x y) (hg.differentiableAt_y x y)
theorem partial2Y_mul (hf : IsSmooth2 f) (hg : IsSmooth2 g) :
    partial2Y (fun x y ↦ f x y * g x y) =
      fun x y ↦ partial2Y f x y * g x y + f x y * partial2Y g x y :=
  ext2 (partial2Y_mul_apply hf hg)
theorem partial2Y_pow_apply (hg : IsSmooth2 g) (n : ℕ) (x y : ℝ) :
    partial2Y (fun x y ↦ g x y ^ n) x y = (n : ℝ) * g x y ^ (n - 1) * partial2Y g x y :=
  deriv_fun_pow (hg.differentiableAt_y x y) n
theorem partial2Y_pow (hg : IsSmooth2 g) (n : ℕ) :
    partial2Y (fun x y ↦ g x y ^ n) = fun x y ↦ (n : ℝ) * g x y ^ (n - 1) * partial2Y g x y :=
  ext2 (partial2Y_pow_apply hg n)
theorem partial2Y_sq_apply (hg : IsSmooth2 g) (x y : ℝ) :
    partial2Y (fun x y ↦ g x y ^ 2) x y = 2 * g x y * partial2Y g x y := by
  simpa using partial2Y_pow_apply hg 2 x y
theorem partial2Y_sq (hg : IsSmooth2 g) :
    partial2Y (fun x y ↦ g x y ^ 2) = fun x y ↦ 2 * g x y * partial2Y g x y :=
  ext2 (partial2Y_sq_apply hg)
theorem partial2Y_finset_sum_apply {ι : Type*} (s : Finset ι) {h : ι → ℝ → ℝ → ℝ}
    (hh : ∀ k ∈ s, IsSmooth2 (h k)) (x y : ℝ) :
    partial2Y (fun x y ↦ ∑ k ∈ s, h k x y) x y = ∑ k ∈ s, partial2Y (h k) x y :=
  deriv_fun_sum fun k hk ↦ (hh k hk).differentiableAt_y x y
theorem partial2Y_finset_sum {ι : Type*} (s : Finset ι) {h : ι → ℝ → ℝ → ℝ}
    (hh : ∀ k ∈ s, IsSmooth2 (h k)) :
    partial2Y (fun x y ↦ ∑ k ∈ s, h k x y) = fun x y ↦ ∑ k ∈ s, partial2Y (h k) x y :=
  ext2 (partial2Y_finset_sum_apply s hh)

/-- Chain rules for `partial2X` and `partial2Y` under linear coordinate scaling. -/
@[simp] theorem partial2X_scale (g : ℝ → ℝ → ℝ) (sx sy : ℝ) :
    partial2X (fun x y ↦ g (sx * x) (sy * y)) = fun x y ↦ sx * partial2X g (sx * x) (sy * y) :=
  ext2 fun x y ↦ by simpa [partial2X_apply] using
    deriv_comp_mul_left (f := fun x' ↦ g x' (sy * y)) (c := sx) (x := x)
theorem partial2X_scale_apply (g : ℝ → ℝ → ℝ) (sx sy x y : ℝ) :
    partial2X (fun x y ↦ g (sx * x) (sy * y)) x y = sx * partial2X g (sx * x) (sy * y) := by simp
@[simp] theorem partial2Y_scale (g : ℝ → ℝ → ℝ) (sx sy : ℝ) :
    partial2Y (fun x y ↦ g (sx * x) (sy * y)) = fun x y ↦ sy * partial2Y g (sx * x) (sy * y) :=
  ext2 fun x y ↦ by simpa [partial2Y_apply] using
    deriv_comp_mul_left (f := fun y' ↦ g (sx * x) y') (c := sy) (x := y)
theorem partial2Y_scale_apply (g : ℝ → ℝ → ℝ) (sx sy x y : ℝ) :
    partial2Y (fun x y ↦ g (sx * x) (sy * y)) x y = sy * partial2Y g (sx * x) (sy * y) := by simp

end Calculus2D

section Calculus3D
variable {f g : ℝ → ℝ → ℝ → ℝ}

@[simp] theorem partialX_const (c : ℝ) : partialX (fun _ _ _ ↦ c) = fun _ _ _ ↦ 0 :=
  ext3 fun _ _ _ ↦ by simp [partialX_apply]
theorem partialX_const_apply (c x y t : ℝ) : partialX (fun _ _ _ ↦ c) x y t = 0 := by simp
@[simp] theorem partialY_const (c : ℝ) : partialY (fun _ _ _ ↦ c) = fun _ _ _ ↦ 0 :=
  ext3 fun _ _ _ ↦ by simp [partialY_apply]
theorem partialY_const_apply (c x y t : ℝ) : partialY (fun _ _ _ ↦ c) x y t = 0 := by simp
@[simp] theorem partialT_const (c : ℝ) : partialT (fun _ _ _ ↦ c) = fun _ _ _ ↦ 0 :=
  ext3 fun _ _ _ ↦ by simp [partialT_apply]
theorem partialT_const_apply (c x y t : ℝ) : partialT (fun _ _ _ ↦ c) x y t = 0 := by simp
@[simp] theorem partialX_neg (f : ℝ → ℝ → ℝ → ℝ) :
    partialX (fun x y t ↦ -f x y t) = fun x y t ↦ -partialX f x y t :=
  ext3 fun _ _ _ ↦ deriv.fun_neg
theorem partialX_neg_apply (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialX (fun x y t ↦ -f x y t) x y t = -partialX f x y t := by simp
@[simp] theorem partialY_neg (f : ℝ → ℝ → ℝ → ℝ) :
    partialY (fun x y t ↦ -f x y t) = fun x y t ↦ -partialY f x y t :=
  ext3 fun _ _ _ ↦ deriv.fun_neg
theorem partialY_neg_apply (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialY (fun x y t ↦ -f x y t) x y t = -partialY f x y t := by simp
@[simp] theorem partialT_neg (f : ℝ → ℝ → ℝ → ℝ) :
    partialT (fun x y t ↦ -f x y t) = fun x y t ↦ -partialT f x y t :=
  ext3 fun _ _ _ ↦ deriv.fun_neg
theorem partialT_neg_apply (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialT (fun x y t ↦ -f x y t) x y t = -partialT f x y t := by simp
@[simp] theorem partialX_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    partialX (fun x y t ↦ c * f x y t) = fun x y t ↦ c * partialX f x y t :=
  ext3 fun _ _ _ ↦ deriv_const_mul_field c
theorem partialX_const_mul_apply (c : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialX (fun x y t ↦ c * f x y t) x y t = c * partialX f x y t := by simp
@[simp] theorem partialY_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    partialY (fun x y t ↦ c * f x y t) = fun x y t ↦ c * partialY f x y t :=
  ext3 fun _ _ _ ↦ deriv_const_mul_field c
theorem partialY_const_mul_apply (c : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialY (fun x y t ↦ c * f x y t) x y t = c * partialY f x y t := by simp
@[simp] theorem partialT_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    partialT (fun x y t ↦ c * f x y t) = fun x y t ↦ c * partialT f x y t :=
  ext3 fun _ _ _ ↦ deriv_const_mul_field c
theorem partialT_const_mul_apply (c : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialT (fun x y t ↦ c * f x y t) x y t = c * partialT f x y t := by simp

theorem partialX_add_apply (hf : IsSmooth3 f) (hg : IsSmooth3 g) (x y t : ℝ) :
    partialX (fun x y t ↦ f x y t + g x y t) x y t = partialX f x y t + partialX g x y t :=
  deriv_fun_add (hf.differentiableAt_x x y t) (hg.differentiableAt_x x y t)
theorem partialX_add (hf : IsSmooth3 f) (hg : IsSmooth3 g) :
    partialX (fun x y t ↦ f x y t + g x y t) = fun x y t ↦ partialX f x y t + partialX g x y t :=
  ext3 (partialX_add_apply hf hg)
theorem partialX_sub_apply (hf : IsSmooth3 f) (hg : IsSmooth3 g) (x y t : ℝ) :
    partialX (fun x y t ↦ f x y t - g x y t) x y t = partialX f x y t - partialX g x y t :=
  deriv_fun_sub (hf.differentiableAt_x x y t) (hg.differentiableAt_x x y t)
theorem partialX_sub (hf : IsSmooth3 f) (hg : IsSmooth3 g) :
    partialX (fun x y t ↦ f x y t - g x y t) = fun x y t ↦ partialX f x y t - partialX g x y t :=
  ext3 (partialX_sub_apply hf hg)
theorem partialX_mul_apply (hf : IsSmooth3 f) (hg : IsSmooth3 g) (x y t : ℝ) :
    partialX (fun x y t ↦ f x y t * g x y t) x y t =
      partialX f x y t * g x y t + f x y t * partialX g x y t :=
  deriv_fun_mul (hf.differentiableAt_x x y t) (hg.differentiableAt_x x y t)
theorem partialX_mul (hf : IsSmooth3 f) (hg : IsSmooth3 g) :
    partialX (fun x y t ↦ f x y t * g x y t) =
      fun x y t ↦ partialX f x y t * g x y t + f x y t * partialX g x y t :=
  ext3 (partialX_mul_apply hf hg)
theorem partialX_pow_apply (hf : IsSmooth3 f) (n : ℕ) (x y t : ℝ) :
    partialX (fun x y t ↦ f x y t ^ n) x y t = (n : ℝ) * f x y t ^ (n - 1) * partialX f x y t :=
  deriv_fun_pow (hf.differentiableAt_x x y t) n
theorem partialX_pow (hf : IsSmooth3 f) (n : ℕ) :
    partialX (fun x y t ↦ f x y t ^ n) =
      fun x y t ↦ (n : ℝ) * f x y t ^ (n - 1) * partialX f x y t :=
  ext3 (partialX_pow_apply hf n)
theorem partialX_sq_apply (hf : IsSmooth3 f) (x y t : ℝ) :
    partialX (fun x y t ↦ f x y t ^ 2) x y t = 2 * f x y t * partialX f x y t := by
  simpa using partialX_pow_apply hf 2 x y t
theorem partialX_sq (hf : IsSmooth3 f) :
    partialX (fun x y t ↦ f x y t ^ 2) = fun x y t ↦ 2 * f x y t * partialX f x y t :=
  ext3 (partialX_sq_apply hf)
theorem partialX_finset_sum_apply {ι : Type*} (s : Finset ι) {h : ι → ℝ → ℝ → ℝ → ℝ}
    (hh : ∀ k ∈ s, IsSmooth3 (h k)) (x y t : ℝ) :
    partialX (fun x y t ↦ ∑ k ∈ s, h k x y t) x y t = ∑ k ∈ s, partialX (h k) x y t :=
  deriv_fun_sum fun k hk ↦ (hh k hk).differentiableAt_x x y t
theorem partialX_finset_sum {ι : Type*} (s : Finset ι) {h : ι → ℝ → ℝ → ℝ → ℝ}
    (hh : ∀ k ∈ s, IsSmooth3 (h k)) :
    partialX (fun x y t ↦ ∑ k ∈ s, h k x y t) = fun x y t ↦ ∑ k ∈ s, partialX (h k) x y t :=
  ext3 (partialX_finset_sum_apply s hh)

theorem partialY_add_apply (hf : IsSmooth3 f) (hg : IsSmooth3 g) (x y t : ℝ) :
    partialY (fun x y t ↦ f x y t + g x y t) x y t = partialY f x y t + partialY g x y t :=
  deriv_fun_add (hf.differentiableAt_y x y t) (hg.differentiableAt_y x y t)
theorem partialY_add (hf : IsSmooth3 f) (hg : IsSmooth3 g) :
    partialY (fun x y t ↦ f x y t + g x y t) = fun x y t ↦ partialY f x y t + partialY g x y t :=
  ext3 (partialY_add_apply hf hg)
theorem partialY_sub_apply (hf : IsSmooth3 f) (hg : IsSmooth3 g) (x y t : ℝ) :
    partialY (fun x y t ↦ f x y t - g x y t) x y t = partialY f x y t - partialY g x y t :=
  deriv_fun_sub (hf.differentiableAt_y x y t) (hg.differentiableAt_y x y t)
theorem partialY_sub (hf : IsSmooth3 f) (hg : IsSmooth3 g) :
    partialY (fun x y t ↦ f x y t - g x y t) = fun x y t ↦ partialY f x y t - partialY g x y t :=
  ext3 (partialY_sub_apply hf hg)
theorem partialY_mul_apply (hf : IsSmooth3 f) (hg : IsSmooth3 g) (x y t : ℝ) :
    partialY (fun x y t ↦ f x y t * g x y t) x y t =
      partialY f x y t * g x y t + f x y t * partialY g x y t :=
  deriv_fun_mul (hf.differentiableAt_y x y t) (hg.differentiableAt_y x y t)
theorem partialY_mul (hf : IsSmooth3 f) (hg : IsSmooth3 g) :
    partialY (fun x y t ↦ f x y t * g x y t) =
      fun x y t ↦ partialY f x y t * g x y t + f x y t * partialY g x y t :=
  ext3 (partialY_mul_apply hf hg)
theorem partialY_pow_apply (hf : IsSmooth3 f) (n : ℕ) (x y t : ℝ) :
    partialY (fun x y t ↦ f x y t ^ n) x y t = (n : ℝ) * f x y t ^ (n - 1) * partialY f x y t :=
  deriv_fun_pow (hf.differentiableAt_y x y t) n
theorem partialY_pow (hf : IsSmooth3 f) (n : ℕ) :
    partialY (fun x y t ↦ f x y t ^ n) =
      fun x y t ↦ (n : ℝ) * f x y t ^ (n - 1) * partialY f x y t :=
  ext3 (partialY_pow_apply hf n)
theorem partialY_sq_apply (hf : IsSmooth3 f) (x y t : ℝ) :
    partialY (fun x y t ↦ f x y t ^ 2) x y t = 2 * f x y t * partialY f x y t := by
  simpa using partialY_pow_apply hf 2 x y t
theorem partialY_sq (hf : IsSmooth3 f) :
    partialY (fun x y t ↦ f x y t ^ 2) = fun x y t ↦ 2 * f x y t * partialY f x y t :=
  ext3 (partialY_sq_apply hf)
theorem partialY_finset_sum_apply {ι : Type*} (s : Finset ι) {h : ι → ℝ → ℝ → ℝ → ℝ}
    (hh : ∀ k ∈ s, IsSmooth3 (h k)) (x y t : ℝ) :
    partialY (fun x y t ↦ ∑ k ∈ s, h k x y t) x y t = ∑ k ∈ s, partialY (h k) x y t :=
  deriv_fun_sum fun k hk ↦ (hh k hk).differentiableAt_y x y t
theorem partialY_finset_sum {ι : Type*} (s : Finset ι) {h : ι → ℝ → ℝ → ℝ → ℝ}
    (hh : ∀ k ∈ s, IsSmooth3 (h k)) :
    partialY (fun x y t ↦ ∑ k ∈ s, h k x y t) = fun x y t ↦ ∑ k ∈ s, partialY (h k) x y t :=
  ext3 (partialY_finset_sum_apply s hh)

theorem partialT_add_apply (hf : IsSmooth3 f) (hg : IsSmooth3 g) (x y t : ℝ) :
    partialT (fun x y t ↦ f x y t + g x y t) x y t = partialT f x y t + partialT g x y t :=
  deriv_fun_add (hf.differentiableAt_t x y t) (hg.differentiableAt_t x y t)
theorem partialT_add (hf : IsSmooth3 f) (hg : IsSmooth3 g) :
    partialT (fun x y t ↦ f x y t + g x y t) = fun x y t ↦ partialT f x y t + partialT g x y t :=
  ext3 (partialT_add_apply hf hg)
theorem partialT_sub_apply (hf : IsSmooth3 f) (hg : IsSmooth3 g) (x y t : ℝ) :
    partialT (fun x y t ↦ f x y t - g x y t) x y t = partialT f x y t - partialT g x y t :=
  deriv_fun_sub (hf.differentiableAt_t x y t) (hg.differentiableAt_t x y t)
theorem partialT_sub (hf : IsSmooth3 f) (hg : IsSmooth3 g) :
    partialT (fun x y t ↦ f x y t - g x y t) = fun x y t ↦ partialT f x y t - partialT g x y t :=
  ext3 (partialT_sub_apply hf hg)
theorem partialT_mul_apply (hf : IsSmooth3 f) (hg : IsSmooth3 g) (x y t : ℝ) :
    partialT (fun x y t ↦ f x y t * g x y t) x y t =
      partialT f x y t * g x y t + f x y t * partialT g x y t :=
  deriv_fun_mul (hf.differentiableAt_t x y t) (hg.differentiableAt_t x y t)
theorem partialT_mul (hf : IsSmooth3 f) (hg : IsSmooth3 g) :
    partialT (fun x y t ↦ f x y t * g x y t) =
      fun x y t ↦ partialT f x y t * g x y t + f x y t * partialT g x y t :=
  ext3 (partialT_mul_apply hf hg)
theorem partialT_pow_apply (hf : IsSmooth3 f) (n : ℕ) (x y t : ℝ) :
    partialT (fun x y t ↦ f x y t ^ n) x y t = (n : ℝ) * f x y t ^ (n - 1) * partialT f x y t :=
  deriv_fun_pow (hf.differentiableAt_t x y t) n
theorem partialT_pow (hf : IsSmooth3 f) (n : ℕ) :
    partialT (fun x y t ↦ f x y t ^ n) =
      fun x y t ↦ (n : ℝ) * f x y t ^ (n - 1) * partialT f x y t :=
  ext3 (partialT_pow_apply hf n)
theorem partialT_sq_apply (hf : IsSmooth3 f) (x y t : ℝ) :
    partialT (fun x y t ↦ f x y t ^ 2) x y t = 2 * f x y t * partialT f x y t := by
  simpa using partialT_pow_apply hf 2 x y t
theorem partialT_sq (hf : IsSmooth3 f) :
    partialT (fun x y t ↦ f x y t ^ 2) = fun x y t ↦ 2 * f x y t * partialT f x y t :=
  ext3 (partialT_sq_apply hf)
theorem partialT_finset_sum_apply {ι : Type*} (s : Finset ι) {h : ι → ℝ → ℝ → ℝ → ℝ}
    (hh : ∀ k ∈ s, IsSmooth3 (h k)) (x y t : ℝ) :
    partialT (fun x y t ↦ ∑ k ∈ s, h k x y t) x y t = ∑ k ∈ s, partialT (h k) x y t :=
  deriv_fun_sum fun k hk ↦ (hh k hk).differentiableAt_t x y t
theorem partialT_finset_sum {ι : Type*} (s : Finset ι) {h : ι → ℝ → ℝ → ℝ → ℝ}
    (hh : ∀ k ∈ s, IsSmooth3 (h k)) :
    partialT (fun x y t ↦ ∑ k ∈ s, h k x y t) = fun x y t ↦ ∑ k ∈ s, partialT (h k) x y t :=
  ext3 (partialT_finset_sum_apply s hh)

/-- Chain rules for `partialX`, `partialY`, and `partialT` under linear coordinate scaling. -/
@[simp] theorem partialX_scale (f : ℝ → ℝ → ℝ → ℝ) (sx sy st : ℝ) :
    partialX (fun x y t ↦ f (sx * x) (sy * y) (st * t)) =
      fun x y t ↦ sx * partialX f (sx * x) (sy * y) (st * t) :=
  ext3 fun x y t ↦ by simpa [partialX_apply] using
    deriv_comp_mul_left (f := fun x' ↦ f x' (sy * y) (st * t)) (c := sx) (x := x)
theorem partialX_scale_apply (f : ℝ → ℝ → ℝ → ℝ) (sx sy st x y t : ℝ) :
    partialX (fun x y t ↦ f (sx * x) (sy * y) (st * t)) x y t =
      sx * partialX f (sx * x) (sy * y) (st * t) := by simp
@[simp] theorem partialY_scale (f : ℝ → ℝ → ℝ → ℝ) (sx sy st : ℝ) :
    partialY (fun x y t ↦ f (sx * x) (sy * y) (st * t)) =
      fun x y t ↦ sy * partialY f (sx * x) (sy * y) (st * t) :=
  ext3 fun x y t ↦ by simpa [partialY_apply] using
    deriv_comp_mul_left (f := fun y' ↦ f (sx * x) y' (st * t)) (c := sy) (x := y)
theorem partialY_scale_apply (f : ℝ → ℝ → ℝ → ℝ) (sx sy st x y t : ℝ) :
    partialY (fun x y t ↦ f (sx * x) (sy * y) (st * t)) x y t =
      sy * partialY f (sx * x) (sy * y) (st * t) := by simp
@[simp] theorem partialT_scale (f : ℝ → ℝ → ℝ → ℝ) (sx sy st : ℝ) :
    partialT (fun x y t ↦ f (sx * x) (sy * y) (st * t)) =
      fun x y t ↦ st * partialT f (sx * x) (sy * y) (st * t) :=
  ext3 fun x y t ↦ by simpa [partialT_apply] using
    deriv_comp_mul_left (f := fun t' ↦ f (sx * x) (sy * y) t') (c := st) (x := t)
theorem partialT_scale_apply (f : ℝ → ℝ → ℝ → ℝ) (sx sy st x y t : ℝ) :
    partialT (fun x y t ↦ f (sx * x) (sy * y) (st * t)) x y t =
      st * partialT f (sx * x) (sy * y) (st * t) := by simp

end Calculus3D

section Calculus4D
variable {φ ψ : ℝ → ℝ → ℝ → ℝ → ℝ}

@[simp] theorem partial4X_const (c : ℝ) : partial4X (fun _ _ _ _ ↦ c) = fun _ _ _ _ ↦ 0 :=
  ext4 fun _ _ _ _ ↦ by simp [partial4X_apply]
theorem partial4X_const_apply (c x y z t : ℝ) : partial4X (fun _ _ _ _ ↦ c) x y z t = 0 := by simp
@[simp] theorem partial4Y_const (c : ℝ) : partial4Y (fun _ _ _ _ ↦ c) = fun _ _ _ _ ↦ 0 :=
  ext4 fun _ _ _ _ ↦ by simp [partial4Y_apply]
theorem partial4Y_const_apply (c x y z t : ℝ) : partial4Y (fun _ _ _ _ ↦ c) x y z t = 0 := by simp
@[simp] theorem partial4Z_const (c : ℝ) : partial4Z (fun _ _ _ _ ↦ c) = fun _ _ _ _ ↦ 0 :=
  ext4 fun _ _ _ _ ↦ by simp [partial4Z_apply]
theorem partial4Z_const_apply (c x y z t : ℝ) : partial4Z (fun _ _ _ _ ↦ c) x y z t = 0 := by simp
@[simp] theorem partial4T_const (c : ℝ) : partial4T (fun _ _ _ _ ↦ c) = fun _ _ _ _ ↦ 0 :=
  ext4 fun _ _ _ _ ↦ by simp [partial4T_apply]
theorem partial4T_const_apply (c x y z t : ℝ) : partial4T (fun _ _ _ _ ↦ c) x y z t = 0 := by simp
@[simp] theorem partial4X_neg (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    partial4X (fun x y z t ↦ -φ x y z t) = fun x y z t ↦ -partial4X φ x y z t :=
  ext4 fun _ _ _ _ ↦ deriv.fun_neg
theorem partial4X_neg_apply (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partial4X (fun x y z t ↦ -φ x y z t) x y z t = -partial4X φ x y z t := by simp
@[simp] theorem partial4Y_neg (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    partial4Y (fun x y z t ↦ -φ x y z t) = fun x y z t ↦ -partial4Y φ x y z t :=
  ext4 fun _ _ _ _ ↦ deriv.fun_neg
theorem partial4Y_neg_apply (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partial4Y (fun x y z t ↦ -φ x y z t) x y z t = -partial4Y φ x y z t := by simp
@[simp] theorem partial4Z_neg (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    partial4Z (fun x y z t ↦ -φ x y z t) = fun x y z t ↦ -partial4Z φ x y z t :=
  ext4 fun _ _ _ _ ↦ deriv.fun_neg
theorem partial4Z_neg_apply (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partial4Z (fun x y z t ↦ -φ x y z t) x y z t = -partial4Z φ x y z t := by simp
@[simp] theorem partial4T_neg (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    partial4T (fun x y z t ↦ -φ x y z t) = fun x y z t ↦ -partial4T φ x y z t :=
  ext4 fun _ _ _ _ ↦ deriv.fun_neg
theorem partial4T_neg_apply (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partial4T (fun x y z t ↦ -φ x y z t) x y z t = -partial4T φ x y z t := by simp
@[simp] theorem partial4X_const_mul (c : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    partial4X (fun x y z t ↦ c * φ x y z t) = fun x y z t ↦ c * partial4X φ x y z t :=
  ext4 fun _ _ _ _ ↦ deriv_const_mul_field c
theorem partial4X_const_mul_apply (c : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partial4X (fun x y z t ↦ c * φ x y z t) x y z t = c * partial4X φ x y z t := by simp
@[simp] theorem partial4Y_const_mul (c : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    partial4Y (fun x y z t ↦ c * φ x y z t) = fun x y z t ↦ c * partial4Y φ x y z t :=
  ext4 fun _ _ _ _ ↦ deriv_const_mul_field c
theorem partial4Y_const_mul_apply (c : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partial4Y (fun x y z t ↦ c * φ x y z t) x y z t = c * partial4Y φ x y z t := by simp
@[simp] theorem partial4Z_const_mul (c : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    partial4Z (fun x y z t ↦ c * φ x y z t) = fun x y z t ↦ c * partial4Z φ x y z t :=
  ext4 fun _ _ _ _ ↦ deriv_const_mul_field c
theorem partial4Z_const_mul_apply (c : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partial4Z (fun x y z t ↦ c * φ x y z t) x y z t = c * partial4Z φ x y z t := by simp
@[simp] theorem partial4T_const_mul (c : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    partial4T (fun x y z t ↦ c * φ x y z t) = fun x y z t ↦ c * partial4T φ x y z t :=
  ext4 fun _ _ _ _ ↦ deriv_const_mul_field c
theorem partial4T_const_mul_apply (c : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partial4T (fun x y z t ↦ c * φ x y z t) x y z t = c * partial4T φ x y z t := by simp

theorem partial4X_add_apply (hφ : IsSmooth4 φ) (hψ : IsSmooth4 ψ) (x y z t : ℝ) :
    partial4X (fun x y z t ↦ φ x y z t + ψ x y z t) x y z t =
      partial4X φ x y z t + partial4X ψ x y z t :=
  deriv_fun_add (hφ.differentiableAt_x x y z t) (hψ.differentiableAt_x x y z t)
theorem partial4X_add (hφ : IsSmooth4 φ) (hψ : IsSmooth4 ψ) :
    partial4X (fun x y z t ↦ φ x y z t + ψ x y z t) =
      fun x y z t ↦ partial4X φ x y z t + partial4X ψ x y z t :=
  ext4 (partial4X_add_apply hφ hψ)
theorem partial4X_sub_apply (hφ : IsSmooth4 φ) (hψ : IsSmooth4 ψ) (x y z t : ℝ) :
    partial4X (fun x y z t ↦ φ x y z t - ψ x y z t) x y z t =
      partial4X φ x y z t - partial4X ψ x y z t :=
  deriv_fun_sub (hφ.differentiableAt_x x y z t) (hψ.differentiableAt_x x y z t)
theorem partial4X_sub (hφ : IsSmooth4 φ) (hψ : IsSmooth4 ψ) :
    partial4X (fun x y z t ↦ φ x y z t - ψ x y z t) =
      fun x y z t ↦ partial4X φ x y z t - partial4X ψ x y z t :=
  ext4 (partial4X_sub_apply hφ hψ)
theorem partial4X_finset_sum_apply {ι : Type*} (s : Finset ι) {χ : ι → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hχ : ∀ k ∈ s, IsSmooth4 (χ k)) (x y z t : ℝ) :
    partial4X (fun x y z t ↦ ∑ k ∈ s, χ k x y z t) x y z t = ∑ k ∈ s, partial4X (χ k) x y z t :=
  deriv_fun_sum fun k hk ↦ (hχ k hk).differentiableAt_x x y z t
theorem partial4X_finset_sum {ι : Type*} (s : Finset ι) {χ : ι → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hχ : ∀ k ∈ s, IsSmooth4 (χ k)) :
    partial4X (fun x y z t ↦ ∑ k ∈ s, χ k x y z t) =
      fun x y z t ↦ ∑ k ∈ s, partial4X (χ k) x y z t :=
  ext4 (partial4X_finset_sum_apply s hχ)

theorem partial4Y_add_apply (hφ : IsSmooth4 φ) (hψ : IsSmooth4 ψ) (x y z t : ℝ) :
    partial4Y (fun x y z t ↦ φ x y z t + ψ x y z t) x y z t =
      partial4Y φ x y z t + partial4Y ψ x y z t :=
  deriv_fun_add (hφ.differentiableAt_y x y z t) (hψ.differentiableAt_y x y z t)
theorem partial4Y_add (hφ : IsSmooth4 φ) (hψ : IsSmooth4 ψ) :
    partial4Y (fun x y z t ↦ φ x y z t + ψ x y z t) =
      fun x y z t ↦ partial4Y φ x y z t + partial4Y ψ x y z t :=
  ext4 (partial4Y_add_apply hφ hψ)
theorem partial4Y_sub_apply (hφ : IsSmooth4 φ) (hψ : IsSmooth4 ψ) (x y z t : ℝ) :
    partial4Y (fun x y z t ↦ φ x y z t - ψ x y z t) x y z t =
      partial4Y φ x y z t - partial4Y ψ x y z t :=
  deriv_fun_sub (hφ.differentiableAt_y x y z t) (hψ.differentiableAt_y x y z t)
theorem partial4Y_sub (hφ : IsSmooth4 φ) (hψ : IsSmooth4 ψ) :
    partial4Y (fun x y z t ↦ φ x y z t - ψ x y z t) =
      fun x y z t ↦ partial4Y φ x y z t - partial4Y ψ x y z t :=
  ext4 (partial4Y_sub_apply hφ hψ)
theorem partial4Y_finset_sum_apply {ι : Type*} (s : Finset ι) {χ : ι → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hχ : ∀ k ∈ s, IsSmooth4 (χ k)) (x y z t : ℝ) :
    partial4Y (fun x y z t ↦ ∑ k ∈ s, χ k x y z t) x y z t = ∑ k ∈ s, partial4Y (χ k) x y z t :=
  deriv_fun_sum fun k hk ↦ (hχ k hk).differentiableAt_y x y z t
theorem partial4Y_finset_sum {ι : Type*} (s : Finset ι) {χ : ι → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hχ : ∀ k ∈ s, IsSmooth4 (χ k)) :
    partial4Y (fun x y z t ↦ ∑ k ∈ s, χ k x y z t) =
      fun x y z t ↦ ∑ k ∈ s, partial4Y (χ k) x y z t :=
  ext4 (partial4Y_finset_sum_apply s hχ)

theorem partial4Z_add_apply (hφ : IsSmooth4 φ) (hψ : IsSmooth4 ψ) (x y z t : ℝ) :
    partial4Z (fun x y z t ↦ φ x y z t + ψ x y z t) x y z t =
      partial4Z φ x y z t + partial4Z ψ x y z t :=
  deriv_fun_add (hφ.differentiableAt_z x y z t) (hψ.differentiableAt_z x y z t)
theorem partial4Z_add (hφ : IsSmooth4 φ) (hψ : IsSmooth4 ψ) :
    partial4Z (fun x y z t ↦ φ x y z t + ψ x y z t) =
      fun x y z t ↦ partial4Z φ x y z t + partial4Z ψ x y z t :=
  ext4 (partial4Z_add_apply hφ hψ)
theorem partial4Z_sub_apply (hφ : IsSmooth4 φ) (hψ : IsSmooth4 ψ) (x y z t : ℝ) :
    partial4Z (fun x y z t ↦ φ x y z t - ψ x y z t) x y z t =
      partial4Z φ x y z t - partial4Z ψ x y z t :=
  deriv_fun_sub (hφ.differentiableAt_z x y z t) (hψ.differentiableAt_z x y z t)
theorem partial4Z_sub (hφ : IsSmooth4 φ) (hψ : IsSmooth4 ψ) :
    partial4Z (fun x y z t ↦ φ x y z t - ψ x y z t) =
      fun x y z t ↦ partial4Z φ x y z t - partial4Z ψ x y z t :=
  ext4 (partial4Z_sub_apply hφ hψ)
theorem partial4Z_finset_sum_apply {ι : Type*} (s : Finset ι) {χ : ι → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hχ : ∀ k ∈ s, IsSmooth4 (χ k)) (x y z t : ℝ) :
    partial4Z (fun x y z t ↦ ∑ k ∈ s, χ k x y z t) x y z t = ∑ k ∈ s, partial4Z (χ k) x y z t :=
  deriv_fun_sum fun k hk ↦ (hχ k hk).differentiableAt_z x y z t
theorem partial4Z_finset_sum {ι : Type*} (s : Finset ι) {χ : ι → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hχ : ∀ k ∈ s, IsSmooth4 (χ k)) :
    partial4Z (fun x y z t ↦ ∑ k ∈ s, χ k x y z t) =
      fun x y z t ↦ ∑ k ∈ s, partial4Z (χ k) x y z t :=
  ext4 (partial4Z_finset_sum_apply s hχ)

theorem partial4T_add_apply (hφ : IsSmooth4 φ) (hψ : IsSmooth4 ψ) (x y z t : ℝ) :
    partial4T (fun x y z t ↦ φ x y z t + ψ x y z t) x y z t =
      partial4T φ x y z t + partial4T ψ x y z t :=
  deriv_fun_add (hφ.differentiableAt_t x y z t) (hψ.differentiableAt_t x y z t)
theorem partial4T_add (hφ : IsSmooth4 φ) (hψ : IsSmooth4 ψ) :
    partial4T (fun x y z t ↦ φ x y z t + ψ x y z t) =
      fun x y z t ↦ partial4T φ x y z t + partial4T ψ x y z t :=
  ext4 (partial4T_add_apply hφ hψ)
theorem partial4T_sub_apply (hφ : IsSmooth4 φ) (hψ : IsSmooth4 ψ) (x y z t : ℝ) :
    partial4T (fun x y z t ↦ φ x y z t - ψ x y z t) x y z t =
      partial4T φ x y z t - partial4T ψ x y z t :=
  deriv_fun_sub (hφ.differentiableAt_t x y z t) (hψ.differentiableAt_t x y z t)
theorem partial4T_sub (hφ : IsSmooth4 φ) (hψ : IsSmooth4 ψ) :
    partial4T (fun x y z t ↦ φ x y z t - ψ x y z t) =
      fun x y z t ↦ partial4T φ x y z t - partial4T ψ x y z t :=
  ext4 (partial4T_sub_apply hφ hψ)
theorem partial4T_finset_sum_apply {ι : Type*} (s : Finset ι) {χ : ι → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hχ : ∀ k ∈ s, IsSmooth4 (χ k)) (x y z t : ℝ) :
    partial4T (fun x y z t ↦ ∑ k ∈ s, χ k x y z t) x y z t = ∑ k ∈ s, partial4T (χ k) x y z t :=
  deriv_fun_sum fun k hk ↦ (hχ k hk).differentiableAt_t x y z t
theorem partial4T_finset_sum {ι : Type*} (s : Finset ι) {χ : ι → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hχ : ∀ k ∈ s, IsSmooth4 (χ k)) :
    partial4T (fun x y z t ↦ ∑ k ∈ s, χ k x y z t) =
      fun x y z t ↦ ∑ k ∈ s, partial4T (χ k) x y z t :=
  ext4 (partial4T_finset_sum_apply s hχ)

/-- Chain rules for `partial4X`, `partial4Y`, `partial4Z`, `partial4T` under linear scaling. -/
@[simp] theorem partial4X_scale (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (sx sy sz st : ℝ) :
    partial4X (fun x y z t ↦ φ (sx * x) (sy * y) (sz * z) (st * t)) =
      fun x y z t ↦ sx * partial4X φ (sx * x) (sy * y) (sz * z) (st * t) :=
  ext4 fun x y z t ↦ by
    simpa [partial4X_apply] using
      deriv_comp_mul_left (f := fun x' ↦ φ x' (sy * y) (sz * z) (st * t)) (c := sx) (x := x)
theorem partial4X_scale_apply (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (sx sy sz st x y z t : ℝ) :
    partial4X (fun x y z t ↦ φ (sx * x) (sy * y) (sz * z) (st * t)) x y z t =
      sx * partial4X φ (sx * x) (sy * y) (sz * z) (st * t) := by simp
@[simp] theorem partial4Y_scale (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (sx sy sz st : ℝ) :
    partial4Y (fun x y z t ↦ φ (sx * x) (sy * y) (sz * z) (st * t)) =
      fun x y z t ↦ sy * partial4Y φ (sx * x) (sy * y) (sz * z) (st * t) :=
  ext4 fun x y z t ↦ by
    simpa [partial4Y_apply] using
      deriv_comp_mul_left (f := fun y' ↦ φ (sx * x) y' (sz * z) (st * t)) (c := sy) (x := y)
theorem partial4Y_scale_apply (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (sx sy sz st x y z t : ℝ) :
    partial4Y (fun x y z t ↦ φ (sx * x) (sy * y) (sz * z) (st * t)) x y z t =
      sy * partial4Y φ (sx * x) (sy * y) (sz * z) (st * t) := by simp
@[simp] theorem partial4Z_scale (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (sx sy sz st : ℝ) :
    partial4Z (fun x y z t ↦ φ (sx * x) (sy * y) (sz * z) (st * t)) =
      fun x y z t ↦ sz * partial4Z φ (sx * x) (sy * y) (sz * z) (st * t) :=
  ext4 fun x y z t ↦ by
    simpa [partial4Z_apply] using
      deriv_comp_mul_left (f := fun z' ↦ φ (sx * x) (sy * y) z' (st * t)) (c := sz) (x := z)
theorem partial4Z_scale_apply (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (sx sy sz st x y z t : ℝ) :
    partial4Z (fun x y z t ↦ φ (sx * x) (sy * y) (sz * z) (st * t)) x y z t =
      sz * partial4Z φ (sx * x) (sy * y) (sz * z) (st * t) := by simp
@[simp] theorem partial4T_scale (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (sx sy sz st : ℝ) :
    partial4T (fun x y z t ↦ φ (sx * x) (sy * y) (sz * z) (st * t)) =
      fun x y z t ↦ st * partial4T φ (sx * x) (sy * y) (sz * z) (st * t) :=
  ext4 fun x y z t ↦ by
    simpa [partial4T_apply] using
      deriv_comp_mul_left (f := fun t' ↦ φ (sx * x) (sy * y) (sz * z) t') (c := st) (x := t)
theorem partial4T_scale_apply (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (sx sy sz st x y z t : ℝ) :
    partial4T (fun x y z t ↦ φ (sx * x) (sy * y) (sz * z) (st * t)) x y z t =
      st * partial4T φ (sx * x) (sy * y) (sz * z) (st * t) := by simp

end Calculus4D

/-! ### Asymptotic Perturbation Helpers on `𝓝[>] (0 : ℝ)` -/

/-- If `E ε = ε ^ n * Q ε` for all `ε > 0` with `Q` continuous at `0`, then
`E =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ n)`. -/
theorem isBigO_pow_nhdsGT_of_eq_mul {E Q : ℝ → ℝ} {n : ℕ} (hQ : ContinuousAt Q 0)
    (hE : ∀ ε > 0, E ε = ε ^ n * Q ε) : E =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ n) := by
  have hQ1 : Q =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (hQ.tendsto.isBigO_one ℝ).mono nhdsWithin_le_nhds
  have hmul : (fun ε : ℝ ↦ ε ^ n * Q ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ n) := by
    simpa only [mul_one] using (isBigO_refl (fun ε : ℝ ↦ ε ^ n) (𝓝[>] (0 : ℝ))).mul hQ1
  have heq : E =ᶠ[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ n * Q ε) :=
    eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ε (hε : 0 < ε) ↦ hE ε hε)
  exact hmul.congr' heq.symm EventuallyEq.rfl

/-- A function admitting a nonzero leading term `c * ε ^ m` (`c ≠ 0`, `m < n`) up to an
`O(ε ^ n)` remainder on `𝓝[>] (0 : ℝ)` is not `O(ε ^ n)` on `𝓝[>] (0 : ℝ)`. -/
theorem not_isBigO_pow_nhdsGT_of_eq_add_bigO {E : ℝ → ℝ} {c : ℝ} {m n : ℕ}
    (hc : c ≠ 0) (hmn : m < n)
    (hrem : (fun ε ↦ E ε - c * ε ^ m) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ n)) :
    ¬ E =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ n) := by
  intro hE
  have hcm : (fun ε ↦ c * ε ^ m) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ n) := by
    simpa only [sub_sub_cancel] using hE.sub hrem
  have hm : (fun ε : ℝ ↦ ε ^ m) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ n) := by
    simpa [hc] using hcm.const_mul_left c⁻¹
  rw [isBigO_iff] at hm; obtain ⟨C, hC⟩ := hm
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC; obtain ⟨δ, hδ, hbound⟩ := hC
  set M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hCM : C ≤ M := le_max_left C 1
  set ε₀ : ℝ := min (δ / 2) (1 / (2 * M))
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hδ) (by positivity)
  have hε₀_lt_δ : dist ε₀ 0 < δ := by
    rw [Real.dist_0_eq_abs, abs_of_pos hε₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hε₀_le_inv : ε₀ ≤ 1 / (2 * M) := min_le_right _ _
  have hε₀_le_one : ε₀ ≤ 1 := hε₀_le_inv.trans
    ((div_le_one (by positivity)).mpr (by linarith [le_max_right C 1]))
  have hineq := hbound hε₀_lt_δ hε₀_pos
  rw [Real.norm_of_nonneg (pow_nonneg hε₀_pos.le m),
    Real.norm_of_nonneg (pow_nonneg hε₀_pos.le n)] at hineq
  have hpow_le : ε₀ ^ n ≤ ε₀ ^ (m + 1) := pow_le_pow_of_le_one hε₀_pos.le hε₀_le_one hmn
  have hstep : ε₀ ^ m ≤ (M * ε₀) * ε₀ ^ m := by
    calc ε₀ ^ m ≤ C * ε₀ ^ n := hineq
      _ ≤ M * ε₀ ^ n := mul_le_mul_of_nonneg_right hCM (pow_nonneg hε₀_pos.le n)
      _ ≤ M * ε₀ ^ (m + 1) := mul_le_mul_of_nonneg_left hpow_le hM_pos.le
      _ = (M * ε₀) * ε₀ ^ m := by ring
  have h1 : 1 ≤ M * ε₀ := le_of_mul_le_mul_right (by simpa using hstep) (pow_pos hε₀_pos m)
  have h2 : M * ε₀ ≤ 1 / 2 := by
    calc M * ε₀ ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hε₀_le_inv hM_pos.le
      _ = 1 / 2 := by field_simp
  linarith

/-- A nonzero constant function is not `O(ε ^ n)` on `𝓝[>] (0 : ℝ)` for any `n > 0`. -/
theorem not_isBigO_pow_nhdsGT_const {c : ℝ} {n : ℕ} (hc : c ≠ 0) (hn : 0 < n) :
    ¬ (fun _ : ℝ ↦ c) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ n) := by
  refine not_isBigO_pow_nhdsGT_of_eq_add_bigO hc hn ?_
  simpa using isBigO_zero (fun ε : ℝ ↦ ε ^ n) (𝓝[>] (0 : ℝ))

end Papers.arxiv_2108_11150
