module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaroslav Hrdina, Ales Navrat, Petr Vasik,
   Lenka Zalabova, "Note on geometric algebras and control problems with SO(3)-symmetries",
   arXiv:2111.11088, https://arxiv.org/abs/2111.11088. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.NormalExtremal
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Frame

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Nilpotent Control Systems on $(3,6)$ and $(4,7)$ Carnot Groups and $SO(3)$-Symmetries

This module formalizes Section 2 (Subsections 2.1–2.3) of Hrdina, Návrat, Vašík, and Zalabová,
*A note on geometric algebras and control problems with SO(3)-symmetries* (`arXiv:2111.11088v2`):

- **The $(3,6)$ Carnot group $M$** (Section 2.1): the step-2 nilpotent group structure on
  $\mathbb{R}^3 \times \mathbb{R}^3$, its left-invariant horizontal frame $X_1, X_2, X_3$ and
  vertical frame $X_4, X_5, X_6$, the complete Lie bracket multiplication table, equivalence
  between `TauCeti.IsNormalSubRiemannianExtremalOn` and the Hamiltonian base/fiber ODEs, matrix
  exponential solution $h(t) = \exp(-t \Omega) h(0)$, and the orthonormal eigenbasis formula.
- **The $(4,7)$ Carnot group $N$** (Section 2.2): the step-2 nilpotent group structure on
  $\mathbb{R} \times \mathbb{R}^3 \times \mathbb{R}^3$, its left-invariant horizontal frame
  $Y_0, \dots, Y_3$ and vertical frame $Y_4, Y_5, Y_6$, the Lie bracket table, equivalence with
  `TauCeti.IsNormalSubRiemannianExtremalOn`, matrix exponential solution, and orthonormal
  eigenbasis decomposition (valid globally without coordinate-chart restrictions).
- **$SO(3)$-symmetries** (Section 2.3, Proposition `\label{akce}`): the diagonal $SO(3)$ actions
  on $M$ and $N$ preserve the origin, Carnot group multiplication, horizontal/vertical ODEs,
  and normal sub-Riemannian extremals together with the kinetic Hamiltonian.

## Main declarations
- `Carnot36`, `frame36`, `verticalFrame36`, `omega36`, `normalExtremal_frame36_iff`,
  `horCoord36_eq_exp_neg_smul_mulVec`, `eigBasis36`, `exists_eigBasis36`, `fiberSol36`.
- `Carnot47`, `frame47`, `verticalFrame47`, `omega47`, `normalExtremal_frame47_iff`,
  `horCoord47_eq_exp_neg_smul_mulVec`, `r1Vec`, `r2Vec`, `exists_fiberSol47_eq_exp`, `fiberSol47`.
- `so3Action36`, `so3Action47`, `isNormalExtremal_so3Action36`, `isNormalExtremal_so3Action47`.

## Source correspondence
- `arxiv_version.tex`:
  - Section 2.1 (`\label{sec21}`): `\eqref{grupa}`, `\eqref{vf1}`, Table `\label{tab1}`,
    `\eqref{matrix}`, `\eqref{h36}`, `\eqref{rr1}`.
  - Section 2.2 (`\label{sec22}`): `\eqref{vf}`, Table `\label{tab}`, `\eqref{matrix2}`,
    `\eqref{h1}`, `\eqref{xl}`.
  - Section 2.3 (`\label{sec3}`): Proposition `\label{akce}` (`\eqref{action}`,
    `\eqref{action2}`).
-/

public section

namespace Papers.arxiv_2111_11088

open Matrix TauCeti.Matrix.SpecialOrthogonalGroup

/-! ### 1. Matrix Exponential ODE Uniqueness and Euclidean Norm Helper -/

/-- Euclidean norm `‖K‖₂ = √(∑ i, Kᵢ²)` of a 3-vector `K : Fin 3 → ℝ`. -/
noncomputable def normK (K : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i : Fin 3, (K i) ^ 2)

/-- Definitional unfolding of `normK`. -/
theorem normK_def (K : Fin 3 → ℝ) : normK K = Real.sqrt (∑ i : Fin 3, (K i) ^ 2) := by rfl

/-- Squared Euclidean norm `normK K ^ 2 = K ⬝ᵥ K`. -/
@[simp] theorem normK_sq (K : Fin 3 → ℝ) : (normK K) ^ 2 = K ⬝ᵥ K := by
  rw [normK_def, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (K i)), dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `normK K` is positive iff `K ≠ 0`. -/
theorem normK_pos_iff {K : Fin 3 → ℝ} : 0 < normK K ↔ K ≠ 0 := by
  rw [normK_def, Real.sqrt_pos, Finset.sum_pos_iff_of_nonneg (fun i _ ↦ sq_nonneg (K i))]
  simp [sq_pos_iff, funext_iff]

/-- `normK K ≠ 0` iff `K ≠ 0`. -/
theorem normK_ne_zero_iff {K : Fin 3 → ℝ} : normK K ≠ 0 ↔ K ≠ 0 :=
  ⟨fun h h0 ↦ h (by simp [normK_def, h0]), fun h ↦ (normK_pos_iff.mpr h).ne'⟩

private theorem unit_inv_normK_smul {w : Fin 3 → ℝ} (hw : normK w ≠ 0) :
    ((normK w)⁻¹ • w) ⬝ᵥ ((normK w)⁻¹ • w) = 1 := by
  rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← normK_sq]; field_simp [hw]

section MatrixExpODE

private theorem hasDerivAt_exp_smul_mulVec_fun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {h : ℝ → (Fin n → ℝ)} {h' : Fin n → ℝ} {t : ℝ} (hh : HasDerivAt h h' t) :
    HasDerivAt (fun τ ↦ NormedSpace.exp (τ • A) *ᵥ h τ)
      ((NormedSpace.exp (t • A) * A) *ᵥ h t + NormedSpace.exp (t • A) *ᵥ h') t := by
  rw [hasDerivAt_pi]; intro i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]; rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hMij : HasDerivAt (fun τ ↦ NormedSpace.exp (τ • A) i j)
      ((NormedSpace.exp (t • A) * A) i j) t := by
    open scoped Matrix.Norms.Operator in
    let evalij : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact evalij.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const A t)
  exact hMij.mul ((hasDerivAt_pi.mp hh) j)

private theorem eq_exp_neg_smul_mulVec_of_deriv_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {s : Set ℝ} (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) {h : ℝ → (Fin n → ℝ)}
    (hh : ∀ t ∈ s, DifferentiableAt ℝ h t ∧ deriv h t = -(A *ᵥ h t)) :
    ∀ t ∈ s, h t = NormedSpace.exp (-t • A) *ᵥ h 0 := by
  let g : ℝ → (Fin n → ℝ) := fun τ ↦ NormedSpace.exp (τ • A) *ᵥ h τ
  have hderiv : ∀ τ ∈ s, HasDerivWithinAt g 0 s τ := fun τ hτ ↦ by
    obtain ⟨hd, heq⟩ := hh τ hτ
    refine ((hasDerivAt_exp_smul_mulVec_fun A hd.hasDerivAt).congr_deriv ?_).hasDerivWithinAt
    rw [heq, Matrix.mulVec_neg, Matrix.mulVec_mulVec, add_neg_cancel]
  intro t ht
  have hg_eq : g t = g 0 := sub_eq_zero.mp (by
    simpa using hs.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv (C := 0)
      (fun _ _ ↦ by simp) h0 ht)
  have hg0 : g 0 = h 0 := by simp [g, NormedSpace.exp_zero]
  rw [hg0] at hg_eq
  calc h t = (NormedSpace.exp (-t • A) * NormedSpace.exp (t • A)) *ᵥ h t := by
        rw [neg_smul, Matrix.exp_neg, Matrix.nonsing_inv_mul _
          ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp (t • A))), Matrix.one_mulVec]
    _ = NormedSpace.exp (-t • A) *ᵥ g t := (Matrix.mulVec_mulVec _ _ _).symm
    _ = NormedSpace.exp (-t • A) *ᵥ h 0 := by rw [hg_eq]

private theorem const_on_convex_of_deriv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → E}
    (hd : ∀ t ∈ s, DifferentiableAt ℝ f t ∧ deriv f t = 0) {t t₀ : ℝ}
    (ht : t ∈ s) (ht₀ : t₀ ∈ s) : f t = f t₀ := by
  have hwithin : ∀ τ ∈ s, HasDerivWithinAt f 0 s τ := fun τ hτ ↦
    let ⟨h1, h2⟩ := hd τ hτ; (h2 ▸ h1.hasDerivAt).hasDerivWithinAt
  exact sub_eq_zero.mp (by
    simpa using hs.norm_image_sub_le_of_norm_hasDerivWithin_le hwithin (C := 0)
      (fun _ _ ↦ by simp) ht₀ ht)

private theorem deriv_fst_pair {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℝ → E × F} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) : deriv (fun τ ↦ (q τ).1) t = (deriv q t).1 :=
  ((ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t hq.hasDerivAt).deriv

private theorem deriv_snd_pair {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℝ → E × F} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) : deriv (fun τ ↦ (q τ).2) t = (deriv q t).2 :=
  ((ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t hq.hasDerivAt).deriv

private theorem normalExtremal_step2_aux {m k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Fin m → E → E} {V : Fin k → E → E} {L : Fin m → E →L[ℝ] E}
    (hFX : ∀ i q, HasFDerivAt (X i) (L i) q) (hVc : ∀ j q, V j q = V j 0)
    (hLV : ∀ i j q, L i (V j q) = 0)
    (hspan : ∀ q w : E, ∃ (α : Fin m → ℝ) (β : Fin k → ℝ),
      w = ∑ i, α i • X i q + ∑ j, β j • V j q)
    (Ω : (Fin k → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (hbr : ∀ (φ : E →L[ℝ] ℝ) (q : E) (h : Fin m → ℝ) (K : Fin k → ℝ),
      (∀ j, K j = φ (V j q)) →
      (fun i ↦ -∑ j, h j * φ (L j (X i q)) + ∑ j, h j * φ (L i (X j q))) = -(Ω K *ᵥ h))
    (q : ℝ → E) (p : ℝ → E →L[ℝ] ℝ) (s : Set ℝ) :
    TauCeti.IsNormalSubRiemannianExtremalOn X q p s ↔
      ∀ t ∈ s, DifferentiableAt ℝ q t ∧ DifferentiableAt ℝ p t ∧
        deriv q t = ∑ i, p t (X i (q t)) • X i (q t) ∧
        deriv (fun τ i ↦ p τ (X i (q τ))) t =
          -(Ω (fun j ↦ p t (V j (q t))) *ᵥ fun i ↦ p t (X i (q t))) ∧
        deriv (fun τ j ↦ p τ (V j (q τ))) t = 0 := by
  have hdH : ∀ {t}, DifferentiableAt ℝ q t → DifferentiableAt ℝ p t →
      HasDerivAt (fun τ i ↦ p τ (X i (q τ)))
        (fun i ↦ deriv p t (X i (q t)) + p t (L i (deriv q t))) t := fun {t} hq hp ↦
    hasDerivAt_pi.mpr fun i ↦
      hp.hasDerivAt.clm_apply ((hFX i (q t)).comp_hasDerivAt t hq.hasDerivAt)
  have hdV : ∀ {t}, DifferentiableAt ℝ p t →
      HasDerivAt (fun τ j ↦ p τ (V j (q τ))) (fun j ↦ deriv p t (V j (q t))) t := fun {t} hp ↦
    hasDerivAt_pi.mpr fun j ↦ by
      rw [show (fun τ ↦ p τ (V j (q τ))) = fun τ ↦ p τ (V j (q t)) from
        funext fun τ ↦ by rw [hVc j (q τ), hVc j (q t)]]
      exact (hp.hasDerivAt.clm_apply (hasDerivAt_const t (V j (q t)))).congr_deriv (by simp)
  constructor
  · intro hext t ht
    obtain ⟨hq, hp, _, hdx, hdp⟩ := hext t ht
    refine ⟨hq, hp, hdx, ?_, ?_⟩
    · have hderiv : deriv (fun τ i ↦ p τ (X i (q τ))) t = fun i ↦
          -∑ j, p t (X j (q t)) * p t (L j (X i (q t))) +
            ∑ j, p t (X j (q t)) * p t (L i (X j (q t))) := by
        ext i; rw [congrFun (hdH hq hp).deriv i, hdp (X i (q t)), hdx, map_sum, map_sum]
        simp only [map_smul, smul_eq_mul, (hFX _ _).fderiv]
      exact hderiv ▸ hbr (p t) (q t) _ _ (fun _ ↦ rfl)
    · ext j; rw [congrFun (hdV hp).deriv j, hdp (V j (q t))]
      simp [(hFX _ _).fderiv, hLV]
  · intro hrhs t ht
    obtain ⟨hq, hp, hdx, hH, hV⟩ := hrhs t ht
    refine ⟨hq, hp, fun i ↦ (hFX i (q t)).differentiableAt, hdx, fun w ↦ ?_⟩
    have hbr' := hbr (p t) (q t) (fun i ↦ p t (X i (q t))) (fun j ↦ p t (V j (q t))) (fun _ ↦ rfl)
    have hX : ∀ i, deriv p t (X i (q t)) = -∑ j, p t (X j (q t)) * p t (L j (X i (q t))) := by
      intro i
      have hi := congrFun hH i; rw [congrFun (hdH hq hp).deriv i] at hi
      rw [← congrFun hbr' i, hdx, map_sum, map_sum] at hi
      simp only [map_smul, smul_eq_mul] at hi; linarith
    have hVc' : ∀ j, deriv p t (V j (q t)) = 0 := fun j ↦ by
      have hj := congrFun hV j; rwa [congrFun (hdV hp).deriv j] at hj
    obtain ⟨α, β, rfl⟩ := hspan (q t) w
    simp only [map_add, map_sum, map_smul, smul_eq_mul, hX, hVc', (hFX _ _).fderiv, hLV,
      map_zero, mul_zero, Finset.sum_const_zero, add_zero, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end MatrixExpODE

/-! ### 2. The $(3,6)$ Carnot Group, Frame, and Normal Extremals (`\label{sec21}`) -/

/-- The $(3,6)$ Carnot group $M \cong \mathbb{R}^3 \times \mathbb{R}^3$ equipped with the step-2
nilpotent group multiplication `\eqref{grupa}`:
`(x, z) * (x', z') = (x + x', z + z' + (1/2 : ℝ) • (x ⨯₃ x'))`. -/
@[ext]
structure Carnot36 where
  /-- Horizontal coordinates $x \in \mathbb{R}^3$. -/
  x : Fin 3 → ℝ
  /-- Vertical coordinates $z \in \mathbb{R}^3$. -/
  z : Fin 3 → ℝ

noncomputable instance : Group Carnot36 where
  mul a b := ⟨a.x + b.x, a.z + b.z + (1 / 2 : ℝ) • (a.x ⨯₃ b.x)⟩
  one := ⟨0, 0⟩
  inv a := ⟨-a.x, -a.z⟩
  mul_assoc a b c := Carnot36.ext (add_assoc _ _ _) (by
    change (a.z + b.z + (1 / 2 : ℝ) • (a.x ⨯₃ b.x)) + c.z +
        (1 / 2 : ℝ) • ((a.x + b.x) ⨯₃ c.x) =
      a.z + (b.z + c.z + (1 / 2 : ℝ) • (b.x ⨯₃ c.x)) + (1 / 2 : ℝ) • (a.x ⨯₃ (b.x + c.x))
    ext i; simp; ring)
  one_mul a := Carnot36.ext (zero_add _) (by
    change 0 + a.z + (1 / 2 : ℝ) • (0 ⨯₃ a.x) = a.z; simp)
  mul_one a := Carnot36.ext (add_zero _) (by
    change a.z + 0 + (1 / 2 : ℝ) • (a.x ⨯₃ 0) = a.z; simp)
  inv_mul_cancel a := Carnot36.ext (neg_add_cancel _) (by
    change -a.z + a.z + (1 / 2 : ℝ) • ((-a.x) ⨯₃ a.x) = 0; simp)

/-- Equivalence between `Carnot36` and `(Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
def carnot36EquivProd : Carnot36 ≃ ((Fin 3 → ℝ) × (Fin 3 → ℝ)) where
  toFun a := (a.x, a.z)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Left-translation map $L_q$ on `(Fin 3 → ℝ) × (Fin 3 → ℝ)` corresponding to `Carnot36`. -/
noncomputable def leftMul36 (q q' : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (q.1 + q'.1, q.2 + q'.2 + (1 / 2 : ℝ) • (q.1 ⨯₃ q'.1))

theorem leftMul36_def (q q' : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    leftMul36 q q' = (q.1 + q'.1, q.2 + q'.2 + (1 / 2 : ℝ) • (q.1 ⨯₃ q'.1)) := by rfl

@[simp] theorem carnot36_mul_x (a b : Carnot36) : (a * b).x = a.x + b.x := by rfl
@[simp] theorem carnot36_mul_z (a b : Carnot36) :
    (a * b).z = a.z + b.z + (1 / 2 : ℝ) • (a.x ⨯₃ b.x) := by rfl
@[simp] theorem carnot36_one_x : (1 : Carnot36).x = 0 := by rfl
@[simp] theorem carnot36_one_z : (1 : Carnot36).z = 0 := by rfl
@[simp] theorem carnot36_inv_x (a : Carnot36) : a⁻¹.x = -a.x := by rfl
@[simp] theorem carnot36_inv_z (a : Carnot36) : a⁻¹.z = -a.z := by rfl

/-- The left-invariant horizontal frame $X_1, X_2, X_3$ on `(Fin 3 → ℝ) × (Fin 3 → ℝ)`
(`\eqref{vf1}`): `frame36 i (x, z) = (eᵢ, (1/2 : ℝ) • (x ⨯₃ eᵢ))`. -/
noncomputable def frame36 (i : Fin 3) (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (Pi.single i 1, (1 / 2 : ℝ) • (q.1 ⨯₃ Pi.single i 1))

theorem frame36_def (i : Fin 3) (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    frame36 i q = (Pi.single i 1, (1 / 2 : ℝ) • (q.1 ⨯₃ Pi.single i 1)) := by rfl
@[simp] theorem frame36_fst (i : Fin 3) (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (frame36 i q).1 = Pi.single i 1 := by rfl
@[simp] theorem frame36_snd (i : Fin 3) (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (frame36 i q).2 = (1 / 2 : ℝ) • (q.1 ⨯₃ Pi.single i 1) := by rfl

/-- The left-invariant vertical frame $X_4 = \partial_{z_3}, X_5 = -\partial_{z_2},
X_6 = \partial_{z_1}$ on `(Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
def verticalFrame36 (j : Fin 3) (_ : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (0, ![Pi.single 2 1, -Pi.single 1 1, Pi.single 0 1] j)

theorem verticalFrame36_def (j : Fin 3) (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    verticalFrame36 j q = (0, ![Pi.single 2 1, -Pi.single 1 1, Pi.single 0 1] j) := by rfl
@[simp] theorem verticalFrame36_zero (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    verticalFrame36 0 q = (0, Pi.single 2 1) := by rfl
@[simp] theorem verticalFrame36_one (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    verticalFrame36 1 q = (0, -Pi.single 1 1) := by rfl
@[simp] theorem verticalFrame36_two (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    verticalFrame36 2 q = (0, Pi.single 0 1) := by rfl

private noncomputable def frame36Lin (i : Fin 3) :
    ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (0, (1 / 2 : ℝ) • (v.1 ⨯₃ Pi.single i 1))
      map_add' := fun u v ↦ by ext <;> simp [map_add]; ring
      map_smul' := fun c v ↦ by ext <;> simp [map_smul, smul_comm c] }

private theorem frame36_eq_add (i : Fin 3) :
    frame36 i = fun x ↦ (Pi.single i 1, 0) + frame36Lin i x := by
  ext x <;> simp [frame36, frame36Lin]

private theorem hasFDerivAt_frame36 (i : Fin 3) (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    HasFDerivAt (frame36 i) (frame36Lin i) q := by
  rw [frame36_eq_add i]; exact (frame36Lin i).hasFDerivAt.const_add _

private theorem fderiv_frame36 (i : Fin 3) (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    fderiv ℝ (frame36 i) q = frame36Lin i := (hasFDerivAt_frame36 i q).fderiv

private theorem fderiv_verticalFrame36 (j : Fin 3) (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    fderiv ℝ (verticalFrame36 j) q = 0 := fderiv_const_apply _

/-- Each horizontal frame field `frame36 i` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_frame36 (i : Fin 3) : ContDiff ℝ ⊤ (frame36 i) := by
  rw [frame36_eq_add i]; exact contDiff_const.add (frame36Lin i).contDiff

/-- Left-invariance of `frame36`: the differential of `leftMul36 q` at `0` maps
`(Pi.single i 1, 0)` to `frame36 i q`. -/
theorem leftInvariant_frame36 (i : Fin 3) (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    fderiv ℝ (leftMul36 q) 0 (Pi.single i 1, 0) = frame36 i q := by
  let L : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (v.1, v.2 + (1 / 2 : ℝ) • (q.1 ⨯₃ v.1))
        map_add' := fun u v ↦ by ext <;> simp [map_add, smul_add]; ring
        map_smul' := fun c v ↦ by ext <;> simp [map_smul, smul_add, smul_comm c] }
  have hL : leftMul36 q = fun v ↦ q + L v := by ext v <;> simp [leftMul36, L]; ring
  rw [show fderiv ℝ (leftMul36 q) 0 = L from by
    rw [hL]; exact (L.hasFDerivAt.const_add q).fderiv]
  simp [L, frame36]

/-- Lie bracket table (Table `\label{tab1}`): `[X₁, X₂] = X₄`. -/
theorem lieBracket_frame36_0_1 :
    VectorField.lieBracket ℝ (frame36 0) (frame36 1) = verticalFrame36 0 := by
  ext q j
  · simp [VectorField.lieBracket, fderiv_frame36, frame36Lin, verticalFrame36]
  · fin_cases j <;> simp [VectorField.lieBracket, fderiv_frame36, frame36Lin, verticalFrame36,
      cross_apply]
    norm_num

/-- Lie bracket table (Table `\label{tab1}`): `[X₁, X₃] = X₅`. -/
theorem lieBracket_frame36_0_2 :
    VectorField.lieBracket ℝ (frame36 0) (frame36 2) = verticalFrame36 1 := by
  ext q j
  · simp [VectorField.lieBracket, fderiv_frame36, frame36Lin, verticalFrame36]
  · fin_cases j <;> simp [VectorField.lieBracket, fderiv_frame36, frame36Lin, verticalFrame36,
      cross_apply]
    norm_num

/-- Lie bracket table (Table `\label{tab1}`): `[X₂, X₃] = X₆`. -/
theorem lieBracket_frame36_1_2 :
    VectorField.lieBracket ℝ (frame36 1) (frame36 2) = verticalFrame36 2 := by
  ext q j
  · simp [VectorField.lieBracket, fderiv_frame36, frame36Lin, verticalFrame36]
  · fin_cases j <;> simp [VectorField.lieBracket, fderiv_frame36, frame36Lin, verticalFrame36,
      cross_apply]
    norm_num

/-- Step-2 nilpotency (Table `\label{tab1}`): `[Xᵢ, X_{3+j}] = 0`. -/
theorem lieBracket_frame36_verticalFrame36 (i j : Fin 3) :
    VectorField.lieBracket ℝ (frame36 i) (verticalFrame36 j) = 0 := by
  ext q k <;> simp [VectorField.lieBracket, fderiv_verticalFrame36, fderiv_frame36, frame36Lin,
    verticalFrame36]

/-- Step-2 nilpotency (Table `\label{tab1}`): `[X_{3+i}, X_{3+j}] = 0`. -/
theorem lieBracket_verticalFrame36 (i j : Fin 3) :
    VectorField.lieBracket ℝ (verticalFrame36 i) (verticalFrame36 j) = 0 := by
  ext q k <;> simp [VectorField.lieBracket, fderiv_verticalFrame36]

/-- Skew-symmetric fiber matrix $\Omega$ for the $(3,6)$ Carnot system (`\eqref{matrix}`). -/
def omega36 (K : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => K 0 | 0, 2 => K 1 | 1, 0 => -K 0 | 1, 2 => K 2
    | 2, 0 => -K 1 | 2, 1 => -K 2 | _, _ => 0

theorem omega36_def (K : Fin 3 → ℝ) :
    omega36 K = Matrix.of fun i j ↦ match i, j with
      | 0, 1 => K 0 | 0, 2 => K 1 | 1, 0 => -K 0 | 1, 2 => K 2
      | 2, 0 => -K 1 | 2, 1 => -K 2 | _, _ => 0 := by rfl

/-- Explicit `mulVec` formula for `omega36 K`. -/
@[simp] theorem omega36_mulVec (K v : Fin 3 → ℝ) :
    omega36 K *ᵥ v =
      ![K 0 * v 1 + K 1 * v 2, -K 0 * v 0 + K 2 * v 2, -K 1 * v 0 - K 2 * v 1] := by
  ext i; fin_cases i <;>
    simp [omega36_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

/-- Horizontal left-invariant momentum coordinates $h_i(t) = p(t)(X_i(q(t)))$ on $(3,6)$. -/
noncomputable def horCoord36 (q : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (p : ℝ → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ) (t : ℝ) : Fin 3 → ℝ :=
  fun i ↦ p t (frame36 i (q t))

theorem horCoord36_def (q : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (p : ℝ → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ) (t : ℝ) :
    horCoord36 q p t = fun i ↦ p t (frame36 i (q t)) := by rfl
@[simp] theorem horCoord36_apply (q : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (p : ℝ → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ) (t : ℝ) (i : Fin 3) :
    horCoord36 q p t i = p t (frame36 i (q t)) := by rfl

/-- Vertical left-invariant momentum coordinates $w_i(t) = p(t)(X_{3+i}(q(t)))$ on $(3,6)$. -/
def vertCoord36 (q : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (p : ℝ → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ) (t : ℝ) : Fin 3 → ℝ :=
  fun i ↦ p t (verticalFrame36 i (q t))

theorem vertCoord36_def (q : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (p : ℝ → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ) (t : ℝ) :
    vertCoord36 q p t = fun i ↦ p t (verticalFrame36 i (q t)) := by rfl
@[simp] theorem vertCoord36_apply (q : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (p : ℝ → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ) (t : ℝ) (i : Fin 3) :
    vertCoord36 q p t i = p t (verticalFrame36 i (q t)) := by rfl

private theorem sum_frame36_eq (x : Fin 3 → ℝ) (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ∑ i : Fin 3, x i • frame36 i q = (x, (1 / 2 : ℝ) • (q.1 ⨯₃ x)) := by
  ext j <;> fin_cases j <;> simp [Fin.sum_univ_three, cross_apply] <;> ring

private theorem frame36Lin_apply (i : Fin 3) (v : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    frame36Lin i v = (0, (1 / 2 : ℝ) • (v.1 ⨯₃ Pi.single i 1)) := rfl

private theorem map_zero_vec3 (L : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ)
    (K : Fin 3 → ℝ) (hK : ∀ j, K j = L (verticalFrame36 j (0, 0))) (v : Fin 3 → ℝ) :
    L (0, v) = v 2 * K 0 - v 1 * K 1 + v 0 * K 2 := by
  have hv : ((0 : Fin 3 → ℝ), v) = v 2 • verticalFrame36 0 (0, 0) -
      v 1 • verticalFrame36 1 (0, 0) + v 0 • verticalFrame36 2 (0, 0) := by
    ext j <;> fin_cases j <;> simp [verticalFrame36]
  rw [hv, map_add, map_sub, map_smul, map_smul, map_smul, ← hK 0, ← hK 1, ← hK 2]
  simp [smul_eq_mul]

private theorem decomp_tangent36' (q w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ∃ (α : Fin 3 → ℝ) (β : Fin 3 → ℝ),
      w = ∑ i : Fin 3, α i • frame36 i q + ∑ j : Fin 3, β j • verticalFrame36 j q := by
  let u := w.2 - (1 / 2 : ℝ) • (q.1 ⨯₃ w.1)
  refine ⟨w.1, ![u 2, -u 1, u 0], ?_⟩
  rw [sum_frame36_eq]; ext j
  · simp [Fin.sum_univ_three, verticalFrame36]
  · fin_cases j <;> simp [Fin.sum_univ_three, u, verticalFrame36]

private theorem frame36_bracket_eval (L : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ)
    (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (h K : Fin 3 → ℝ)
    (hK : ∀ j, K j = L (verticalFrame36 j q)) :
    (fun i ↦ -∑ j : Fin 3, h j * L (frame36Lin j (frame36 i q)) +
      ∑ j : Fin 3, h j * L (frame36Lin i (frame36 j q))) = -(omega36 K *ᵥ h) := by
  have hL : ∀ v, L (0, v) = v 2 * K 0 - v 1 * K 1 + v 0 * K 2 := map_zero_vec3 L K hK
  ext i; fin_cases i <;>
    ( simp only [Fin.isValue, omega36_mulVec, frame36Lin_apply, frame36_fst, Fin.sum_univ_three,
        cross_apply, hL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      dsimp; simp [Fin.ext_iff]; ring )

/-- Equivalence between `TauCeti.IsNormalSubRiemannianExtremalOn frame36 q p s` and the $(3,6)$
base and fiber Hamiltonian ODE system `\eqref{rr1}` and $\dot h = -\Omega h, \dot w = 0$. -/
theorem normalExtremal_frame36_iff
    (q : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (p : ℝ → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ) (s : Set ℝ) :
    TauCeti.IsNormalSubRiemannianExtremalOn frame36 q p s ↔
      ∀ t ∈ s, DifferentiableAt ℝ q t ∧ DifferentiableAt ℝ p t ∧
        deriv (fun τ ↦ (q τ).1) t = horCoord36 q p t ∧
        deriv (fun τ ↦ (q τ).2) t = (1 / 2 : ℝ) • ((q t).1 ⨯₃ horCoord36 q p t) ∧
        deriv (horCoord36 q p) t = -(omega36 (vertCoord36 q p t) *ᵥ horCoord36 q p t) ∧
        deriv (vertCoord36 q p) t = 0 := by
  have haux := normalExtremal_step2_aux hasFDerivAt_frame36 (fun _ _ ↦ rfl)
    (fun i j q ↦ by ext <;> simp [frame36Lin_apply, verticalFrame36]) decomp_tangent36'
    omega36 frame36_bracket_eval q p s
  refine haux.trans (forall₂_congr fun t _ ↦ ?_)
  constructor
  · rintro ⟨hq, hp, hdx, hdh, hdw⟩
    have hsum : deriv q t = (horCoord36 q p t, (1 / 2 : ℝ) • ((q t).1 ⨯₃ horCoord36 q p t)) := by
      rw [hdx, ← sum_frame36_eq]; rfl
    exact ⟨hq, hp, (deriv_fst_pair hq).trans (congrArg Prod.fst hsum),
      (deriv_snd_pair hq).trans (congrArg Prod.snd hsum), hdh, hdw⟩
  · rintro ⟨hq, hp, hq1, hq2, hdh, hdw⟩
    refine ⟨hq, hp, ?_, hdh, hdw⟩
    exact (Prod.ext ((deriv_fst_pair hq).symm.trans hq1)
      ((deriv_snd_pair hq).symm.trans hq2)).trans
      (sum_frame36_eq (horCoord36 q p t) (q t)).symm

/-- Along any normal extremal on a convex set `s`, `vertCoord36 q p` is constant on `s`. -/
theorem vertCoord36_eq_of_convex
    {q : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    {p : ℝ → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ} {s : Set ℝ}
    (hext : TauCeti.IsNormalSubRiemannianExtremalOn frame36 q p s) (hs : Convex ℝ s)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) : vertCoord36 q p t = vertCoord36 q p t₀ := by
  have hiff := (normalExtremal_frame36_iff q p s).mp hext
  refine const_on_convex_of_deriv_eq_zero hs (fun τ hτ ↦ ?_) ht ht₀
  obtain ⟨_, hp, _, _, _, hdw⟩ := hiff τ hτ
  exact ⟨differentiableAt_pi.mpr fun i ↦ hp.clm_apply (differentiableAt_const _), hdw⟩

/-- Along any normal extremal on a convex set `s` containing `0`, the horizontal momentum
satisfies `horCoord36 q p t = exp (-t • omega36 K) *ᵥ horCoord36 q p 0` where
`K = vertCoord36 q p 0`. -/
theorem horCoord36_eq_exp_neg_smul_mulVec
    {q : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    {p : ℝ → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ} {s : Set ℝ}
    (hext : TauCeti.IsNormalSubRiemannianExtremalOn frame36 q p s) (hs : Convex ℝ s)
    (h0 : (0 : ℝ) ∈ s) :
    ∀ t ∈ s, horCoord36 q p t =
      NormedSpace.exp (-t • omega36 (vertCoord36 q p 0)) *ᵥ horCoord36 q p 0 := by
  have hiff := (normalExtremal_frame36_iff q p s).mp hext
  refine eq_exp_neg_smul_mulVec_of_deriv_eq (omega36 (vertCoord36 q p 0)) hs h0 fun t ht ↦ ?_
  obtain ⟨hq, hp, _, _, hdh, _⟩ := hiff t ht
  rw [vertCoord36_eq_of_convex hext hs ht h0] at hdh
  exact ⟨differentiableAt_pi.mpr fun i ↦
    hp.clm_apply ((hasFDerivAt_frame36 i (q t)).differentiableAt.comp t hq), hdh⟩

/-- Explicit eigenspace-adapted orthonormal basis $v_1, v_2, v_3$ for `omega36 K`
(Section 2.1, `\eqref{h36}`). Defined when `K 1 ^ 2 + K 2 ^ 2 ≠ 0`. -/
noncomputable def eigBasis36 (K : Fin 3 → ℝ) : Fin 3 → (Fin 3 → ℝ)
  | 0 => (normK K * Real.sqrt (K 1 ^ 2 + K 2 ^ 2))⁻¹ •
      ![-K 0 * K 2, K 0 * K 1, K 1 ^ 2 + K 2 ^ 2]
  | 1 => (Real.sqrt (K 1 ^ 2 + K 2 ^ 2))⁻¹ • ![-K 1, -K 2, 0]
  | 2 => (normK K)⁻¹ • ![K 2, -K 1, K 0]

theorem eigBasis36_zero (K : Fin 3 → ℝ) : eigBasis36 K 0 =
    (normK K * Real.sqrt (K 1 ^ 2 + K 2 ^ 2))⁻¹ •
      ![-K 0 * K 2, K 0 * K 1, K 1 ^ 2 + K 2 ^ 2] := by rfl
theorem eigBasis36_one (K : Fin 3 → ℝ) :
    eigBasis36 K 1 = (Real.sqrt (K 1 ^ 2 + K 2 ^ 2))⁻¹ • ![-K 1, -K 2, 0] := by rfl
theorem eigBasis36_two (K : Fin 3 → ℝ) :
    eigBasis36 K 2 = (normK K)⁻¹ • ![K 2, -K 1, K 0] := by rfl

private theorem normK_ne_zero_of_tail_ne {K : Fin 3 → ℝ} (h : K 1 ^ 2 + K 2 ^ 2 ≠ 0) :
    normK K ≠ 0 := normK_ne_zero_iff.mpr fun h0 ↦ h (by simp [h0])

private theorem sqrt_tail_ne_zero {K : Fin 3 → ℝ} (h : K 1 ^ 2 + K 2 ^ 2 ≠ 0) :
    Real.sqrt (K 1 ^ 2 + K 2 ^ 2) ≠ 0 :=
  Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (by positivity) h.symm)

/-- When `K 1 ^ 2 + K 2 ^ 2 ≠ 0`, `eigBasis36 K` is orthonormal. -/
theorem eigBasis36_orthonormal {K : Fin 3 → ℝ} (hK : K 1 ^ 2 + K 2 ^ 2 ≠ 0) (i j : Fin 3) :
    eigBasis36 K i ⬝ᵥ eigBasis36 K j = if i = j then 1 else 0 := by
  have hd2 : Real.sqrt (K 1 ^ 2 + K 2 ^ 2) ^ 2 = K 1 ^ 2 + K 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hk2 : normK K ^ 2 = K 0 ^ 2 + K 1 ^ 2 + K 2 ^ 2 := by rw [normK_sq, vec3_dotProduct]; ring
  fin_cases i <;> fin_cases j <;>
    ( simp only [eigBasis36, vec3_dotProduct, Pi.smul_apply, smul_eq_mul]; dsimp
      field_simp [sqrt_tail_ne_zero hK, normK_ne_zero_of_tail_ne hK]; nlinarith [hd2, hk2] )

/-- Right-handed orientation `v₁ ⨯₃ v₂ = v₃` of `eigBasis36 K`. -/
theorem eigBasis36_cross {K : Fin 3 → ℝ} (hK : K 1 ^ 2 + K 2 ^ 2 ≠ 0) :
    eigBasis36 K 0 ⨯₃ eigBasis36 K 1 = eigBasis36 K 2 := by
  have hd2 : Real.sqrt (K 1 ^ 2 + K 2 ^ 2) ^ 2 = K 1 ^ 2 + K 2 ^ 2 := Real.sq_sqrt (by positivity)
  ext i; fin_cases i <;>
    ( simp only [eigBasis36_zero, eigBasis36_one, eigBasis36_two, cross_apply, Pi.smul_apply,
        smul_eq_mul]; dsimp
      field_simp [sqrt_tail_ne_zero hK, normK_ne_zero_of_tail_ne hK]; rw [hd2]; ring )

/-- Eigen-relation `omega36 K *ᵥ v₁ = -(normK K) • v₂` for `eigBasis36 K`. -/
theorem omega36_mulVec_eigBasis36_zero {K : Fin 3 → ℝ} (hK : K 1 ^ 2 + K 2 ^ 2 ≠ 0) :
    omega36 K *ᵥ eigBasis36 K 0 = -(normK K) • eigBasis36 K 1 := by
  have hk2 : normK K ^ 2 = K 0 ^ 2 + K 1 ^ 2 + K 2 ^ 2 := by rw [normK_sq, vec3_dotProduct]; ring
  ext i; fin_cases i <;>
    ( simp only [eigBasis36_zero, eigBasis36_one, omega36_mulVec, Pi.smul_apply,
        smul_eq_mul]; dsimp
      field_simp [sqrt_tail_ne_zero hK, normK_ne_zero_of_tail_ne hK]; rw [hk2]; ring )

/-- Eigen-relation `omega36 K *ᵥ v₂ = (normK K) • v₁` for `eigBasis36 K`. -/
theorem omega36_mulVec_eigBasis36_one {K : Fin 3 → ℝ} (hK : K 1 ^ 2 + K 2 ^ 2 ≠ 0) :
    omega36 K *ᵥ eigBasis36 K 1 = (normK K) • eigBasis36 K 0 := by
  ext i; fin_cases i <;>
    ( simp only [eigBasis36_zero, eigBasis36_one, omega36_mulVec, Pi.smul_apply,
        smul_eq_mul]; dsimp
      field_simp [sqrt_tail_ne_zero hK, normK_ne_zero_of_tail_ne hK]; ring )

/-- Kernel relation `omega36 K *ᵥ v₃ = 0` for `eigBasis36 K`. -/
theorem omega36_mulVec_eigBasis36_two (K : Fin 3 → ℝ) : omega36 K *ᵥ eigBasis36 K 2 = 0 := by
  ext i; fin_cases i <;> (simp [eigBasis36_two, omega36_mulVec]; ring)

/-- Global existence of a right-handed orthonormal eigenbasis `(v₁, v₂, v₃)` for any
`K : Fin 3 → ℝ`, extending `eigBasis36` across the `K 1 = K 2 = 0` coordinate locus. -/
theorem exists_eigBasis36 (K : Fin 3 → ℝ) :
    ∃ v₁ v₂ v₃ : Fin 3 → ℝ,
      v₁ ⬝ᵥ v₁ = 1 ∧ v₂ ⬝ᵥ v₂ = 1 ∧ v₃ ⬝ᵥ v₃ = 1 ∧
      v₁ ⬝ᵥ v₂ = 0 ∧ v₁ ⬝ᵥ v₃ = 0 ∧ v₂ ⬝ᵥ v₃ = 0 ∧ v₁ ⨯₃ v₂ = v₃ ∧
      omega36 K *ᵥ v₁ = -(normK K) • v₂ ∧ omega36 K *ᵥ v₂ = (normK K) • v₁ ∧
      omega36 K *ᵥ v₃ = 0 := by
  by_cases htail : K 1 ^ 2 + K 2 ^ 2 ≠ 0
  · let e := eigBasis36 K; have ho := eigBasis36_orthonormal htail
    exact ⟨e 0, e 1, e 2, ho 0 0, ho 1 1, ho 2 2, ho 0 1, ho 0 2, ho 1 2,
      eigBasis36_cross htail, omega36_mulVec_eigBasis36_zero htail,
      omega36_mulVec_eigBasis36_one htail, omega36_mulVec_eigBasis36_two K⟩
  · push Not at htail
    have h1 : K 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (K 1), sq_nonneg (K 2)])
    have h2 : K 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (K 1), sq_nonneg (K 2)])
    let s : ℝ := if 0 ≤ K 0 then 1 else -1
    have hss : s * s = 1 := by simp only [s]; split_ifs <;> norm_num
    have hk : normK K = s * K 0 := by
      rw [normK_def, Fin.sum_univ_three, h1, h2]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.sqrt_sq_eq_abs, s]
      split_ifs with h0
      · simp [abs_of_nonneg h0]
      · simp [abs_of_neg (lt_of_not_ge h0)]
    refine ⟨![1, 0, 0], ![0, s, 0], ![0, 0, s], by simp, by simp [hss], by simp [hss], by simp,
      by simp, by simp, by ext i; fin_cases i <;> simp [cross_apply],
      by ext i; fin_cases i <;> simp [omega36_mulVec, h1, h2, hk, mul_right_comm _ (K 0), hss],
      by ext i; fin_cases i <;> simp [omega36_mulVec, h1, h2, hk, mul_comm],
      by ext i; fin_cases i <;> simp [omega36_mulVec, h1, h2]⟩

/-- General eigenvector-basis solution `\eqref{h36}` of the $(3,6)$ fiber ODE
$\dot h = -\Omega h$:
`h(t) = (C₁ cos(kt) - C₂ sin(kt)) • v₁ + (C₁ sin(kt) + C₂ cos(kt)) • v₂ + C₃ • v₃`. -/
noncomputable def fiberSol36 (v₁ v₂ v₃ : Fin 3 → ℝ) (k C₁ C₂ C₃ t : ℝ) : Fin 3 → ℝ :=
  (C₁ * Real.cos (k * t) - C₂ * Real.sin (k * t)) • v₁ +
    (C₁ * Real.sin (k * t) + C₂ * Real.cos (k * t)) • v₂ + C₃ • v₃

theorem fiberSol36_def (v₁ v₂ v₃ : Fin 3 → ℝ) (k C₁ C₂ C₃ t : ℝ) :
    fiberSol36 v₁ v₂ v₃ k C₁ C₂ C₃ t = (C₁ * Real.cos (k * t) - C₂ * Real.sin (k * t)) • v₁ +
      (C₁ * Real.sin (k * t) + C₂ * Real.cos (k * t)) • v₂ + C₃ • v₃ := by rfl
@[simp] theorem fiberSol36_zero (v₁ v₂ v₃ : Fin 3 → ℝ) (k C₁ C₂ C₃ : ℝ) :
    fiberSol36 v₁ v₂ v₃ k C₁ C₂ C₃ 0 = C₁ • v₁ + C₂ • v₂ + C₃ • v₃ := by simp [fiberSol36_def]

/-- `fiberSol36` solves the $(3,6)$ fiber ODE `deriv h t = -(omega36 K *ᵥ h t)`. -/
theorem hasDerivAt_fiberSol36 {K v₁ v₂ v₃ : Fin 3 → ℝ} (k C₁ C₂ C₃ t : ℝ)
    (hv₁ : omega36 K *ᵥ v₁ = -k • v₂) (hv₂ : omega36 K *ᵥ v₂ = k • v₁)
    (hv₃ : omega36 K *ᵥ v₃ = 0) :
    HasDerivAt (fiberSol36 v₁ v₂ v₃ k C₁ C₂ C₃)
      (-(omega36 K *ᵥ fiberSol36 v₁ v₂ v₃ k C₁ C₂ C₃ t)) t := by
  have hkt : HasDerivAt (fun τ ↦ k * τ) k t := by simpa using (hasDerivAt_id t).const_mul k
  have hc1 : HasDerivAt (fun τ ↦ C₁ * Real.cos (k * τ) - C₂ * Real.sin (k * τ))
      (-k * (C₁ * Real.sin (k * t) + C₂ * Real.cos (k * t))) t :=
    ((hkt.cos.const_mul C₁).sub (hkt.sin.const_mul C₂)).congr_deriv (by ring)
  have hc2 : HasDerivAt (fun τ ↦ C₁ * Real.sin (k * τ) + C₂ * Real.cos (k * τ))
      (k * (C₁ * Real.cos (k * t) - C₂ * Real.sin (k * t))) t :=
    ((hkt.sin.const_mul C₁).add (hkt.cos.const_mul C₂)).congr_deriv (by ring)
  refine (((hc1.smul_const v₁).add (hc2.smul_const v₂)).add
    (hasDerivAt_const t (C₃ • v₃))).congr_deriv ?_
  simp only [fiberSol36_def, Matrix.mulVec_add, Matrix.mulVec_smul, hv₁, hv₂, hv₃, smul_zero,
    add_zero, neg_add_rev, smul_neg, neg_smul, smul_smul]; module

/-- Constant squared norm `fiberSol36 ... t ⬝ᵥ fiberSol36 ... t = C₁² + C₂² + C₃²`. -/
theorem fiberSol36_dot_self {v₁ v₂ v₃ : Fin 3 → ℝ}
    (h11 : v₁ ⬝ᵥ v₁ = 1) (h22 : v₂ ⬝ᵥ v₂ = 1) (h33 : v₃ ⬝ᵥ v₃ = 1)
    (h12 : v₁ ⬝ᵥ v₂ = 0) (h13 : v₁ ⬝ᵥ v₃ = 0) (h23 : v₂ ⬝ᵥ v₃ = 0)
    (k C₁ C₂ C₃ t : ℝ) :
    fiberSol36 v₁ v₂ v₃ k C₁ C₂ C₃ t ⬝ᵥ fiberSol36 v₁ v₂ v₃ k C₁ C₂ C₃ t =
      C₁ ^ 2 + C₂ ^ 2 + C₃ ^ 2 := by
  simp only [fiberSol36_def, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, h11, h22, h33, h12, h13, h23, dotProduct_comm v₂ v₁ ▸ h12,
    dotProduct_comm v₃ v₁ ▸ h13, dotProduct_comm v₃ v₂ ▸ h23, mul_zero, mul_one, add_zero,
    zero_add]
  nlinarith [Real.sin_sq_add_cos_sq (k * t),
    sq_nonneg (C₁ * Real.cos (k * t) - C₂ * Real.sin (k * t)),
    sq_nonneg (C₁ * Real.sin (k * t) + C₂ * Real.cos (k * t))]

/-- Every matrix exponential trajectory `exp (-t • omega36 K) *ᵥ h0` coincides
globally with `\eqref{h36}` in an orthonormal right-handed eigenbasis `(v₁, v₂, v₃)`. -/
theorem exists_fiberSol36_eq_exp (K h0 : Fin 3 → ℝ) :
    ∃ v₁ v₂ v₃ : Fin 3 → ℝ, ∃ C₁ C₂ C₃ : ℝ,
      v₁ ⬝ᵥ v₁ = 1 ∧ v₂ ⬝ᵥ v₂ = 1 ∧ v₃ ⬝ᵥ v₃ = 1 ∧
      v₁ ⬝ᵥ v₂ = 0 ∧ v₁ ⬝ᵥ v₃ = 0 ∧ v₂ ⬝ᵥ v₃ = 0 ∧ v₁ ⨯₃ v₂ = v₃ ∧
      (∀ t : ℝ, NormedSpace.exp (-t • omega36 K) *ᵥ h0 =
        fiberSol36 v₁ v₂ v₃ (normK K) C₁ C₂ C₃ t) := by
  obtain ⟨v₁, v₂, v₃, h11, h22, h33, h12, h13, h23, hcr, ho1, ho2, ho3⟩ := exists_eigBasis36 K
  let C₁ := h0 ⬝ᵥ v₁; let C₂ := h0 ⬝ᵥ v₂; let C₃ := h0 ⬝ᵥ v₃
  have hinit : fiberSol36 v₁ v₂ v₃ (normK K) C₁ C₂ C₃ 0 = h0 := by
    rw [fiberSol36_zero]; let Q := ofFrame v₁ v₂
    have hQQT : Q * Qᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (ofFrame_mem_iff.mpr ⟨h11, h22, h12⟩).1.2
    have hdecomp : h0 = Q *ᵥ (Qᵀ *ᵥ h0) := by rw [Matrix.mulVec_mulVec, hQQT, Matrix.one_mulVec]
    ext i; rw [congrFun hdecomp i]; fin_cases i <;>
      simp [Q, ofFrame_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hcr, C₁, C₂, C₃] <;>
      ring
  refine ⟨v₁, v₂, v₃, C₁, C₂, C₃, h11, h22, h33, h12, h13, h23, hcr, fun t ↦ ?_⟩
  rw [eq_exp_neg_smul_mulVec_of_deriv_eq (omega36 K) convex_univ (Set.mem_univ 0)
    (fun τ _ ↦ let hd := hasDerivAt_fiberSol36 (normK K) C₁ C₂ C₃ τ ho1 ho2 ho3
      ⟨hd.differentiableAt, hd.deriv⟩) t (Set.mem_univ t), hinit]

/-! ### 3. The $(4,7)$ Carnot Group, Frame, and Normal Extremals (`\label{sec22}`) -/

/-- The $(4,7)$ Carnot group $N \cong \mathbb{R} \times \mathbb{R}^3 \times \mathbb{R}^3$
equipped with the step-2 nilpotent left-invariant group multiplication
`(x, ℓ, y) * (x', ℓ', y') = (x + x', ℓ + ℓ', y + y' + (1/2 : ℝ) • (x • ℓ' - x' • ℓ))`
matching `\eqref{vf}`, Table `\label{tab}`, and `\eqref{xl}` (repaired from `\eqref{grupa2}`). -/
@[ext]
structure Carnot47 where
  /-- Scalar horizontal coordinate $x \in \mathbb{R}$. -/
  x : ℝ
  /-- Vector horizontal coordinates $\ell \in \mathbb{R}^3$. -/
  l : Fin 3 → ℝ
  /-- Vertical coordinates $y \in \mathbb{R}^3$. -/
  y : Fin 3 → ℝ

noncomputable instance : Group Carnot47 where
  mul a b := ⟨a.x + b.x, a.l + b.l, a.y + b.y + (1 / 2 : ℝ) • (a.x • b.l - b.x • a.l)⟩
  one := ⟨0, 0, 0⟩
  inv a := ⟨-a.x, -a.l, -a.y⟩
  mul_assoc a b c := Carnot47.ext (add_assoc _ _ _) (add_assoc _ _ _) (by
    change (a.y + b.y + (1 / 2 : ℝ) • (a.x • b.l - b.x • a.l)) + c.y +
        (1 / 2 : ℝ) • ((a.x + b.x) • c.l - c.x • (a.l + b.l)) =
      a.y + (b.y + c.y + (1 / 2 : ℝ) • (b.x • c.l - c.x • b.l)) +
        (1 / 2 : ℝ) • (a.x • (b.l + c.l) - (b.x + c.x) • a.l)
    ext i; simp; ring)
  one_mul a := Carnot47.ext (zero_add _) (zero_add _) (by
    change 0 + a.y + (1 / 2 : ℝ) • ((0 : ℝ) • a.l - a.x • 0) = a.y; simp)
  mul_one a := Carnot47.ext (add_zero _) (add_zero _) (by
    change a.y + 0 + (1 / 2 : ℝ) • (a.x • (0 : Fin 3 → ℝ) - (0 : ℝ) • a.l) = a.y; simp)
  inv_mul_cancel a := Carnot47.ext (neg_add_cancel _) (neg_add_cancel _) (by
    change -a.y + a.y + (1 / 2 : ℝ) • ((-a.x) • a.l - a.x • (-a.l)) = 0; ext i; simp)

/-- Equivalence between `Carnot47` and `ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
def carnot47EquivProd : Carnot47 ≃ (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) where
  toFun a := (a.x, a.l, a.y)
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Left-translation map $L_q$ on `ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)` corresponding to `Carnot47`. -/
noncomputable def leftMul47 (q q' : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (q.1 + q'.1, q.2.1 + q'.2.1, q.2.2 + q'.2.2 + (1 / 2 : ℝ) • (q.1 • q'.2.1 - q'.1 • q.2.1))

theorem leftMul47_def (q q' : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) : leftMul47 q q' =
    (q.1 + q'.1, q.2.1 + q'.2.1,
      q.2.2 + q'.2.2 + (1 / 2 : ℝ) • (q.1 • q'.2.1 - q'.1 • q.2.1)) := by rfl

@[simp] theorem carnot47_mul_x (a b : Carnot47) : (a * b).x = a.x + b.x := by rfl
@[simp] theorem carnot47_mul_l (a b : Carnot47) : (a * b).l = a.l + b.l := by rfl
@[simp] theorem carnot47_mul_y (a b : Carnot47) :
    (a * b).y = a.y + b.y + (1 / 2 : ℝ) • (a.x • b.l - b.x • a.l) := by rfl
@[simp] theorem carnot47_one_x : (1 : Carnot47).x = 0 := by rfl
@[simp] theorem carnot47_one_l : (1 : Carnot47).l = 0 := by rfl
@[simp] theorem carnot47_one_y : (1 : Carnot47).y = 0 := by rfl
@[simp] theorem carnot47_inv_x (a : Carnot47) : a⁻¹.x = -a.x := by rfl
@[simp] theorem carnot47_inv_l (a : Carnot47) : a⁻¹.l = -a.l := by rfl
@[simp] theorem carnot47_inv_y (a : Carnot47) : a⁻¹.y = -a.y := by rfl

/-- Left-invariant horizontal frame $Y_0, Y_1, Y_2, Y_3$ on `ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)`
(`\eqref{vf}`): `Y₀(x, ℓ, y) = (1, 0, -(1/2) • ℓ)`,
`Y_{j+1}(x, ℓ, y) = (0, e_j, (x/2) • e_j)`. -/
noncomputable def frame47 (a : Fin 4) (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  Fin.cases (1, 0, -(1 / 2 : ℝ) • q.2.1) (fun j ↦ (0, Pi.single j 1, (q.1 / 2) • Pi.single j 1)) a

theorem frame47_def (a : Fin 4) (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) : frame47 a q =
    Fin.cases (1, 0, -(1 / 2 : ℝ) • q.2.1)
      (fun j ↦ (0, Pi.single j 1, (q.1 / 2) • Pi.single j 1)) a := by rfl
@[simp] theorem frame47_zero (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    frame47 0 q = (1, 0, -(1 / 2 : ℝ) • q.2.1) := by rfl
@[simp] theorem frame47_succ (j : Fin 3) (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    frame47 j.succ q = (0, Pi.single j 1, (q.1 / 2) • Pi.single j 1) := by simp [frame47_def]

/-- Left-invariant vertical frame $Y_4, Y_5, Y_6$ on `ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
def verticalFrame47 (j : Fin 3) (_ : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) := (0, 0, Pi.single j 1)

theorem verticalFrame47_def (j : Fin 3) (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    verticalFrame47 j q = (0, 0, Pi.single j 1) := by rfl
@[simp] theorem verticalFrame47_apply (j : Fin 3) (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    verticalFrame47 j q = (0, 0, Pi.single j 1) := by rfl

private noncomputable def frame47Lin (a : Fin 4) :
    (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Fin.cases (0, 0, -(1 / 2 : ℝ) • v.2.1)
        (fun j ↦ (0, 0, (v.1 / 2) • Pi.single j 1)) a
      map_add' := fun u v ↦ by refine Fin.cases ?_ (fun j ↦ ?_) a <;> ext <;> simp; ring
      map_smul' := fun c v ↦ by
        refine Fin.cases ?_ (fun j ↦ ?_) a <;> ext <;> simp [smul_comm c]; ring }

private theorem frame47Lin_zero (v : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    frame47Lin 0 v = (0, 0, -(1 / 2 : ℝ) • v.2.1) := rfl
private theorem frame47Lin_succ (j : Fin 3) (v : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    frame47Lin j.succ v = (0, 0, (v.1 / 2) • Pi.single j 1) := by simp [frame47Lin]

private theorem frame47_affine (a : Fin 4) :
    frame47 a = fun v ↦ Fin.cases ((1 : ℝ), (0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ))
      (fun j ↦ (0, Pi.single j 1, 0)) a + frame47Lin a v := by
  refine funext fun v ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) a <;> ext <;> simp [frame47, frame47Lin]

private theorem hasFDerivAt_frame47 (a : Fin 4) (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    HasFDerivAt (frame47 a) (frame47Lin a) q := by
  rw [frame47_affine a]; exact (frame47Lin a).hasFDerivAt.const_add _
private theorem fderiv_frame47 (a : Fin 4) (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    fderiv ℝ (frame47 a) q = frame47Lin a := (hasFDerivAt_frame47 a q).fderiv
private theorem fderiv_verticalFrame47 (j : Fin 3) (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    fderiv ℝ (verticalFrame47 j) q = 0 := fderiv_const_apply _

/-- Each horizontal frame field `frame47 a` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_frame47 (a : Fin 4) : ContDiff ℝ ⊤ (frame47 a) := by
  rw [frame47_affine a]; exact contDiff_const.add (frame47Lin a).contDiff

/-- Left-invariance of `frame47`: `d(leftMul47 q)₀` maps standard basis vectors to `frame47`. -/
theorem leftInvariant_frame47 (a : Fin 4) (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    fderiv ℝ (leftMul47 q) 0
      (Fin.cases (1, 0, 0) (fun j ↦ (0, Pi.single j 1, 0)) a) = frame47 a q := by
  let L : (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (v.1, v.2.1, v.2.2 + (1 / 2 : ℝ) • (q.1 • v.2.1 - v.1 • q.2.1))
        map_add' := fun u v ↦ by (ext <;> simp); ring
        map_smul' := fun c v ↦ by (ext <;> simp [smul_comm c]); ring }
  have hL : leftMul47 q = fun v ↦ q + L v := by (ext v <;> simp [leftMul47, L]); ring
  rw [show fderiv ℝ (leftMul47 q) 0 = L from by
    rw [hL]; exact (L.hasFDerivAt.const_add q).fderiv]
  refine Fin.cases ?_ (fun j ↦ ?_) a
  · ext <;> simp [L, frame47_zero]
  · ext <;> simp [L, frame47_succ, div_eq_inv_mul]; ring

/-- Lie bracket table (Table `\label{tab}`): `[Y₀, Y_{j+1}] = Y_{4+j}`. -/
theorem lieBracket_frame47_zero_succ (j : Fin 3) :
    VectorField.lieBracket ℝ (frame47 0) (frame47 j.succ) = verticalFrame47 j := by
  ext q k <;> simp [VectorField.lieBracket, fderiv_frame47, frame47Lin_zero, frame47Lin_succ,
    verticalFrame47]; ring

/-- Lie bracket table (Table `\label{tab}`): `[Y_{j+1}, Y_{k+1}] = 0`. -/
theorem lieBracket_frame47_succ_succ (j k : Fin 3) :
    VectorField.lieBracket ℝ (frame47 j.succ) (frame47 k.succ) = 0 := by
  ext q i <;> simp [VectorField.lieBracket, fderiv_frame47, frame47Lin_succ]

/-- Step-2 nilpotency (Table `\label{tab}`): `[Yₐ, Y_{4+j}] = 0`. -/
theorem lieBracket_frame47_verticalFrame47 (a : Fin 4) (j : Fin 3) :
    VectorField.lieBracket ℝ (frame47 a) (verticalFrame47 j) = 0 := by
  refine Fin.cases ?_ (fun k ↦ ?_) a <;>
    (ext q i <;> simp [VectorField.lieBracket, fderiv_verticalFrame47, fderiv_frame47,
      frame47Lin_zero, frame47Lin_succ, verticalFrame47])

/-- Step-2 nilpotency (Table `\label{tab}`): `[Y_{4+j}, Y_{4+k}] = 0`. -/
theorem lieBracket_verticalFrame47 (j k : Fin 3) :
    VectorField.lieBracket ℝ (verticalFrame47 j) (verticalFrame47 k) = 0 := by
  ext q i <;> simp [VectorField.lieBracket, fderiv_verticalFrame47]

/-- Skew-symmetric fiber matrix $\Omega$ for the $(4,7)$ Carnot system (`\eqref{matrix2}`). -/
def omega47 (K : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => K 0 | 0, 2 => K 1 | 0, 3 => K 2
    | 1, 0 => -K 0 | 2, 0 => -K 1 | 3, 0 => -K 2 | _, _ => 0

theorem omega47_def (K : Fin 3 → ℝ) :
    omega47 K = Matrix.of fun i j ↦ match i, j with
      | 0, 1 => K 0 | 0, 2 => K 1 | 0, 3 => K 2
      | 1, 0 => -K 0 | 2, 0 => -K 1 | 3, 0 => -K 2 | _, _ => 0 := by rfl

/-- Explicit `mulVec` formula for `omega47 K`. -/
@[simp] theorem omega47_mulVec (K : Fin 3 → ℝ) (v : Fin 4 → ℝ) :
    omega47 K *ᵥ v = Fin.cons (K ⬝ᵥ fun j ↦ v j.succ) (-(v 0 • K)) := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [omega47_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
  · rw [Fin.cons_succ]
    fin_cases j <;> simp [omega47_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm]

/-- Horizontal left-invariant momentum coordinates $h_a(t) = p(t)(Y_a(q(t)))$ on $(4,7)$. -/
noncomputable def horCoord47 (q : ℝ → ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (p : ℝ → (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ) (t : ℝ) : Fin 4 → ℝ :=
  fun a ↦ p t (frame47 a (q t))

theorem horCoord47_def (q : ℝ → ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (p : ℝ → (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ) (t : ℝ) :
    horCoord47 q p t = fun a ↦ p t (frame47 a (q t)) := by rfl
@[simp] theorem horCoord47_apply (q : ℝ → ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (p : ℝ → (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ) (t : ℝ) (a : Fin 4) :
    horCoord47 q p t a = p t (frame47 a (q t)) := by rfl

/-- Vertical left-invariant momentum coordinates $w_j(t) = p(t)(Y_{4+j}(q(t)))$ on $(4,7)$. -/
def vertCoord47 (q : ℝ → ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (p : ℝ → (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ) (t : ℝ) : Fin 3 → ℝ :=
  fun j ↦ p t (verticalFrame47 j (q t))

theorem vertCoord47_def (q : ℝ → ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (p : ℝ → (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ) (t : ℝ) :
    vertCoord47 q p t = fun j ↦ p t (verticalFrame47 j (q t)) := by rfl
@[simp] theorem vertCoord47_apply (q : ℝ → ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (p : ℝ → (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ) (t : ℝ) (j : Fin 3) :
    vertCoord47 q p t j = p t (verticalFrame47 j (q t)) := by rfl

private theorem sum_frame47_eq (h : Fin 4 → ℝ) (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ∑ a : Fin 4, h a • frame47 a q =
      (h 0, fun j ↦ h j.succ, (1 / 2 : ℝ) • (q.1 • (fun j ↦ h j.succ) - h 0 • q.2.1)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_three, frame47_zero, frame47_succ, frame47_succ,
    frame47_succ]
  refine Prod.ext (by simp) (Prod.ext (by ext j; fin_cases j <;> simp) ?_)
  ext j; fin_cases j <;> (simp [div_eq_inv_mul]; ring)

private theorem sum_verticalFrame47_eq (u : Fin 3 → ℝ) (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ∑ j : Fin 3, u j • verticalFrame47 j q = (0, 0, u) := by
  rw [Fin.sum_univ_three]
  refine Prod.ext (by simp [verticalFrame47]) (Prod.ext (by simp [verticalFrame47]) ?_)
  ext k; fin_cases k <;> simp [verticalFrame47]

private theorem decomp_tangent47' (q w : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ∃ (α : Fin 4 → ℝ) (β : Fin 3 → ℝ),
      w = ∑ a : Fin 4, α a • frame47 a q + ∑ j : Fin 3, β j • verticalFrame47 j q := by
  refine ⟨Fin.cons w.1 w.2.1, w.2.2 - (1 / 2 : ℝ) • (q.1 • w.2.1 - w.1 • q.2.1), ?_⟩
  rw [sum_frame47_eq, sum_verticalFrame47_eq]; ext <;> simp

private theorem map_zero_zero_vec (L : (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ)
    (K : Fin 3 → ℝ) (hK : ∀ j, K j = L (0, 0, Pi.single j 1)) (v : Fin 3 → ℝ) :
    L (0, 0, v) = v ⬝ᵥ K := by
  rw [← sum_verticalFrame47_eq v (0, 0, 0), map_sum]
  simp only [map_smul, smul_eq_mul, verticalFrame47, ← hK, dotProduct]

private theorem frame47_bracket_eval (L : (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ)
    (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) (h : Fin 4 → ℝ) (K : Fin 3 → ℝ)
    (hK : ∀ j, K j = L (verticalFrame47 j q)) :
    (fun b ↦ -∑ a : Fin 4, h a * L (frame47Lin a (frame47 b q)) +
      ∑ a : Fin 4, h a * L (frame47Lin b (frame47 a q))) = -(omega47 K *ᵥ h) := by
  have hL : ∀ v, L (0, 0, v) = v ⬝ᵥ K := map_zero_zero_vec L K hK
  ext b; refine Fin.cases ?_ (fun k ↦ ?_) b <;>
    ( rw [Fin.sum_univ_succ]; conv_lhs => arg 2; rw [Fin.sum_univ_succ]
      simp only [frame47Lin_zero, frame47Lin_succ, frame47_zero, frame47_succ, smul_zero,
        zero_div, zero_smul, omega47_mulVec, Pi.neg_apply, Fin.cons_zero, Fin.cons_succ,
        Pi.smul_apply, smul_eq_mul, neg_neg]
      simp_rw [hL] )
  · simp [dotProduct, Fin.sum_univ_three]; ring
  · fin_cases k <;> (simp [dotProduct, Fin.sum_univ_three]; ring)

/-- Equivalence between `TauCeti.IsNormalSubRiemannianExtremalOn frame47 q p s` and the $(4,7)$
base and fiber Hamiltonian ODE system `\eqref{xl}` and $\dot h = -\Omega h, \dot w = 0$. -/
theorem normalExtremal_frame47_iff
    (q : ℝ → ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (p : ℝ → (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ) (s : Set ℝ) :
    TauCeti.IsNormalSubRiemannianExtremalOn frame47 q p s ↔
      ∀ t ∈ s, DifferentiableAt ℝ q t ∧ DifferentiableAt ℝ p t ∧
        deriv (fun τ ↦ (q τ).1) t = horCoord47 q p t 0 ∧
        deriv (fun τ ↦ (q τ).2.1) t = (fun j ↦ horCoord47 q p t j.succ) ∧
        deriv (fun τ ↦ (q τ).2.2) t =
          (1 / 2 : ℝ) • ((q t).1 • (fun j ↦ horCoord47 q p t j.succ) -
            horCoord47 q p t 0 • (q t).2.1) ∧
        deriv (horCoord47 q p) t = -(omega47 (vertCoord47 q p t) *ᵥ horCoord47 q p t) ∧
        deriv (vertCoord47 q p) t = 0 := by
  have haux := normalExtremal_step2_aux hasFDerivAt_frame47 (fun _ _ ↦ rfl)
    (fun a j q ↦ by refine Fin.cases ?_ (fun k ↦ ?_) a <;>
      simp [frame47Lin_zero, frame47Lin_succ, verticalFrame47])
    decomp_tangent47' omega47 frame47_bracket_eval q p s
  refine haux.trans (forall₂_congr fun t _ ↦ ?_)
  constructor
  · rintro ⟨hq, hp, hdx, hdh, hdw⟩
    have hsum : deriv q t = (horCoord47 q p t 0, fun j ↦ horCoord47 q p t j.succ,
        (1 / 2 : ℝ) • ((q t).1 • (fun j ↦ horCoord47 q p t j.succ) -
          horCoord47 q p t 0 • (q t).2.1)) := by rw [hdx, ← sum_frame47_eq]; rfl
    exact ⟨hq, hp, (deriv_fst_pair hq).trans (congrArg Prod.fst hsum),
      ((deriv_fst_pair hq.snd).trans (congrArg Prod.fst (deriv_snd_pair hq))).trans
        (congrArg (fun v ↦ v.2.1) hsum),
      ((deriv_snd_pair hq.snd).trans (congrArg Prod.snd (deriv_snd_pair hq))).trans
        (congrArg (fun v ↦ v.2.2) hsum), hdh, hdw⟩
  · rintro ⟨hq, hp, hq1, hq2, hq3, hdh, hdw⟩
    refine ⟨hq, hp, ?_, hdh, hdw⟩
    have hq2' : (deriv q t).2.1 = fun j ↦ horCoord47 q p t j.succ :=
      (congrArg Prod.fst (deriv_snd_pair hq)).symm.trans ((deriv_fst_pair hq.snd).symm.trans hq2)
    have hq3' : (deriv q t).2.2 = (1 / 2 : ℝ) • ((q t).1 • (fun j ↦ horCoord47 q p t j.succ) -
        horCoord47 q p t 0 • (q t).2.1) :=
      (congrArg Prod.snd (deriv_snd_pair hq)).symm.trans ((deriv_snd_pair hq.snd).symm.trans hq3)
    exact (Prod.ext ((deriv_fst_pair hq).symm.trans hq1) (Prod.ext hq2' hq3')).trans
      (sum_frame47_eq (horCoord47 q p t) (q t)).symm

/-- Along any normal extremal on a convex set `s`, `vertCoord47 q p` is constant on `s`. -/
theorem vertCoord47_eq_of_convex
    {q : ℝ → ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    {p : ℝ → (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ} {s : Set ℝ}
    (hext : TauCeti.IsNormalSubRiemannianExtremalOn frame47 q p s) (hs : Convex ℝ s)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) : vertCoord47 q p t = vertCoord47 q p t₀ := by
  have hiff := (normalExtremal_frame47_iff q p s).mp hext
  refine const_on_convex_of_deriv_eq_zero hs (fun τ hτ ↦ ?_) ht ht₀
  obtain ⟨_, hp, _, _, _, _, hdw⟩ := hiff τ hτ
  exact ⟨differentiableAt_pi.mpr fun j ↦ hp.clm_apply (differentiableAt_const _), hdw⟩

/-- Along any normal extremal on a convex set `s` containing `0`, the horizontal momentum
satisfies `horCoord47 q p t = exp (-t • omega47 K) *ᵥ horCoord47 q p 0` where
`K = vertCoord47 q p 0`. -/
theorem horCoord47_eq_exp_neg_smul_mulVec
    {q : ℝ → ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    {p : ℝ → (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ} {s : Set ℝ}
    (hext : TauCeti.IsNormalSubRiemannianExtremalOn frame47 q p s) (hs : Convex ℝ s)
    (h0 : (0 : ℝ) ∈ s) :
    ∀ t ∈ s, horCoord47 q p t =
      NormedSpace.exp (-t • omega47 (vertCoord47 q p 0)) *ᵥ horCoord47 q p 0 := by
  have hiff := (normalExtremal_frame47_iff q p s).mp hext
  refine eq_exp_neg_smul_mulVec_of_deriv_eq (omega47 (vertCoord47 q p 0)) hs h0 fun t ht ↦ ?_
  obtain ⟨hq, hp, _, _, _, hdh, _⟩ := hiff t ht
  rw [vertCoord47_eq_of_convex hext hs ht h0] at hdh
  exact ⟨differentiableAt_pi.mpr fun a ↦
    hp.clm_apply ((hasFDerivAt_frame47 a (q t)).differentiableAt.comp t hq), hdh⟩

/-- Normalization constant `C = √((C₃ K₃ + C₄ K₂)² + K₁² (C₃² + C₄²))` (line 562). -/
noncomputable def cnorm47 (K : Fin 3 → ℝ) (C₃ C₄ : ℝ) : ℝ :=
  Real.sqrt ((C₃ * K 2 + C₄ * K 1) ^ 2 + K 0 ^ 2 * (C₃ ^ 2 + C₄ ^ 2))

theorem cnorm47_def (K : Fin 3 → ℝ) (C₃ C₄ : ℝ) : cnorm47 K C₃ C₄ =
    Real.sqrt ((C₃ * K 2 + C₄ * K 1) ^ 2 + K 0 ^ 2 * (C₃ ^ 2 + C₄ ^ 2)) := by rfl
@[simp] theorem cnorm47_sq (K : Fin 3 → ℝ) (C₃ C₄ : ℝ) :
    cnorm47 K C₃ C₄ ^ 2 = (C₃ * K 2 + C₄ * K 1) ^ 2 + K 0 ^ 2 * (C₃ ^ 2 + C₄ ^ 2) :=
  Real.sq_sqrt (by positivity)

/-- Unit vector $r_1 = K / \|K\|_2$ from Section 2.2 (`\eqref{h1}`). -/
noncomputable def r1Vec (K : Fin 3 → ℝ) : Fin 3 → ℝ := (normK K)⁻¹ • K
theorem r1Vec_def (K : Fin 3 → ℝ) : r1Vec K = (normK K)⁻¹ • K := by rfl

/-- Explicit orthogonal vector $r_2$ from Section 2.2 (`\eqref{h1}`). -/
noncomputable def r2Vec (K : Fin 3 → ℝ) (C₃ C₄ : ℝ) : Fin 3 → ℝ :=
  (cnorm47 K C₃ C₄)⁻¹ • (C₃ • ![-K 2, 0, K 0] + C₄ • ![-K 1, K 0, 0])
theorem r2Vec_def (K : Fin 3 → ℝ) (C₃ C₄ : ℝ) : r2Vec K C₃ C₄ =
    (cnorm47 K C₃ C₄)⁻¹ • (C₃ • ![-K 2, 0, K 0] + C₄ • ![-K 1, K 0, 0]) := by rfl

/-- `r1Vec K` is unit length whenever `K ≠ 0`. -/
theorem r1Vec_dot_self {K : Fin 3 → ℝ} (hK : K ≠ 0) : r1Vec K ⬝ᵥ r1Vec K = 1 :=
  unit_inv_normK_smul (normK_ne_zero_iff.mpr hK)

/-- `r1Vec K` and `r2Vec K C₃ C₄` are orthogonal unconditionally. -/
theorem r1Vec_dot_r2Vec (K : Fin 3 → ℝ) (C₃ C₄ : ℝ) : r1Vec K ⬝ᵥ r2Vec K C₃ C₄ = 0 := by
  simp only [r1Vec_def, r2Vec_def, dotProduct, Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]; dsimp; ring

/-- `r2Vec K C₃ C₄` is unit length whenever `cnorm47 K C₃ C₄ ≠ 0`. -/
theorem r2Vec_dot_self {K : Fin 3 → ℝ} {C₃ C₄ : ℝ} (hC : cnorm47 K C₃ C₄ ≠ 0) :
    r2Vec K C₃ C₄ ⬝ᵥ r2Vec K C₃ C₄ = 1 := by
  simp only [r2Vec_def, vec3_dotProduct, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; dsimp
  field_simp [hC]; linarith [cnorm47_sq K C₃ C₄]

/-- General eigenvector-basis solution `\eqref{h1}` of the $(4,7)$ fiber ODE
$\dot h = -\Omega h$:
`h₀(t) = k (C₂ cos(kt) - C₁ sin(kt))`, `h̄(t) = k (C₂ sin(kt) + C₁ cos(kt)) • r₁ + C • r₂`. -/
noncomputable def fiberSol47 (k C₁ C₂ C : ℝ) (r₁ r₂ : Fin 3 → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  Fin.cons (k * (C₂ * Real.cos (k * t) - C₁ * Real.sin (k * t)))
    ((k * (C₂ * Real.sin (k * t) + C₁ * Real.cos (k * t))) • r₁ + C • r₂)

theorem fiberSol47_def (k C₁ C₂ C : ℝ) (r₁ r₂ : Fin 3 → ℝ) (t : ℝ) :
    fiberSol47 k C₁ C₂ C r₁ r₂ t =
      Fin.cons (k * (C₂ * Real.cos (k * t) - C₁ * Real.sin (k * t)))
        ((k * (C₂ * Real.sin (k * t) + C₁ * Real.cos (k * t))) • r₁ + C • r₂) := by rfl
@[simp] theorem fiberSol47_zero (k C₁ C₂ C : ℝ) (r₁ r₂ : Fin 3 → ℝ) :
    fiberSol47 k C₁ C₂ C r₁ r₂ 0 = Fin.cons (k * C₂) ((k * C₁) • r₁ + C • r₂) := by
  simp [fiberSol47_def]

/-- `fiberSol47` solves the $(4,7)$ fiber ODE `deriv h t = -(omega47 K *ᵥ h t)`. -/
theorem hasDerivAt_fiberSol47 {K r₁ r₂ : Fin 3 → ℝ} (k C₁ C₂ C t : ℝ)
    (hr₁ : K = k • r₁) (h11 : r₁ ⬝ᵥ r₁ = 1) (h12 : r₁ ⬝ᵥ r₂ = 0) :
    HasDerivAt (fiberSol47 k C₁ C₂ C r₁ r₂)
      (-(omega47 K *ᵥ fiberSol47 k C₁ C₂ C r₁ r₂ t)) t := by
  have hkt : HasDerivAt (fun τ ↦ k * τ) k t := by simpa using (hasDerivAt_id t).const_mul k
  have h0 : HasDerivAt (fun τ ↦ k * (C₂ * Real.cos (k * τ) - C₁ * Real.sin (k * τ)))
      (-k ^ 2 * (C₂ * Real.sin (k * t) + C₁ * Real.cos (k * t))) t :=
    (((hkt.cos.const_mul C₂).sub (hkt.sin.const_mul C₁)).const_mul k).congr_deriv (by ring)
  have hs : HasDerivAt (fun τ ↦ k * (C₂ * Real.sin (k * τ) + C₁ * Real.cos (k * τ)))
      (k ^ 2 * (C₂ * Real.cos (k * t) - C₁ * Real.sin (k * t))) t :=
    (((hkt.sin.const_mul C₂).add (hkt.cos.const_mul C₁)).const_mul k).congr_deriv (by ring)
  have hbar : HasDerivAt
      (fun τ ↦ (k * (C₂ * Real.sin (k * τ) + C₁ * Real.cos (k * τ))) • r₁ + C • r₂)
      ((k * (C₂ * Real.cos (k * t) - C₁ * Real.sin (k * t))) • K) t :=
    ((hs.smul_const r₁).add (hasDerivAt_const t (C • r₂))).congr_deriv (by
      rw [add_zero, hr₁, smul_smul]; congr 1; ring)
  rw [hasDerivAt_pi]; refine Fin.cases ?_ (fun j ↦ ?_)
  · refine h0.congr_deriv ?_
    simp only [fiberSol47_def, omega47_mulVec, Pi.neg_apply, Fin.cons_zero, Fin.cons_succ]
    rw [hr₁, smul_dotProduct, dotProduct_add, dotProduct_smul, dotProduct_smul, h11, h12]; ring
  · refine ((hasDerivAt_pi.mp hbar) j).congr_deriv ?_; simp [fiberSol47_def, omega47_mulVec]

/-- Constant squared norm `fiberSol47 ... t ⬝ᵥ fiberSol47 ... t = k² (C₁² + C₂²) + C²`
(unit-speed level set `‖h(t)‖² = 1 ↔ K² (C₁² + C₂²) + C² = 1`, Proposition `\label{geo}`). -/
theorem fiberSol47_dot_self {r₁ r₂ : Fin 3 → ℝ}
    (h11 : r₁ ⬝ᵥ r₁ = 1) (h22 : r₂ ⬝ᵥ r₂ = 1) (h12 : r₁ ⬝ᵥ r₂ = 0)
    (k C₁ C₂ C t : ℝ) :
    fiberSol47 k C₁ C₂ C r₁ r₂ t ⬝ᵥ fiberSol47 k C₁ C₂ C r₁ r₂ t =
      k ^ 2 * (C₁ ^ 2 + C₂ ^ 2) + C ^ 2 := by
  let w := (k * (C₂ * Real.sin (k * t) + C₁ * Real.cos (k * t))) • r₁ + C • r₂
  have hw : w ⬝ᵥ w = (k * (C₂ * Real.sin (k * t) + C₁ * Real.cos (k * t))) ^ 2 + C ^ 2 := by
    simp only [w, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      h11, h22, h12, dotProduct_comm r₂ r₁ ▸ h12, mul_zero, mul_one, add_zero, zero_add]; ring
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [fiberSol47_def, Fin.cons_zero, Fin.cons_succ]
  rw [show ∑ i : Fin 3, w i * w i = w ⬝ᵥ w from rfl, hw]
  nlinarith [Real.sin_sq_add_cos_sq (k * t),
    sq_nonneg (C₂ * Real.cos (k * t) - C₁ * Real.sin (k * t)),
    sq_nonneg (C₂ * Real.sin (k * t) + C₁ * Real.cos (k * t))]

private theorem cross_cross_left_unit {u v : Fin 3 → ℝ}
    (hu : u ⬝ᵥ u = 1) (huv : u ⬝ᵥ v = 0) : (u ⨯₃ v) ⨯₃ u = v := by
  rw [vec3_dotProduct] at hu huv
  ext i; fin_cases i <;> simp only [cross_apply] <;> dsimp
  · linear_combination v 0 * hu - u 0 * huv
  · linear_combination v 1 * hu - u 1 * huv
  · linear_combination v 2 * hu - u 2 * huv

private theorem exists_unit_orth_vec3 (K : Fin 3 → ℝ) :
    ∃ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ K ⬝ᵥ u = 0 := by
  by_cases h01 : K 0 ^ 2 + K 1 ^ 2 ≠ 0
  · let w : Fin 3 → ℝ := ![-K 1, K 0, 0]
    have hnw : normK w ≠ 0 := normK_ne_zero_iff.mpr fun h0 ↦ h01 (by
      have a := congrFun h0 0; have b := congrFun h0 1; simp [w] at a b; simp [a, b])
    refine ⟨(normK w)⁻¹ • w, unit_inv_normK_smul hnw, ?_⟩
    simp only [w, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; dsimp; ring
  · push Not at h01
    have h0 : K 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (K 0), sq_nonneg (K 1)])
    have h1 : K 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (K 0), sq_nonneg (K 1)])
    exact ⟨![1, 0, 0], by simp, by simp [dotProduct, Fin.sum_univ_three, h0, h1]⟩

/-- Global existence of `\eqref{h1}` for ANY `K ≠ 0` and ANY `h0 : Fin 4 → ℝ`: there exist
orthonormal `(r₁, r₂)` with `r₁ = r1Vec K` and constants `C₁, C₂, C` such that
`exp (-t • omega47 K) *ᵥ h0 = fiberSol47 (normK K) C₁ C₂ C r₁ r₂ t`, and
`R = ofFrame (r₁ ⨯₃ r₂) r₁ ∈ SO(3)` has columns `(r₁ ⨯₃ r₂, r₁, r₂)`. -/
theorem exists_fiberSol47_eq_exp {K : Fin 3 → ℝ} (hK : K ≠ 0) (h0 : Fin 4 → ℝ) :
    ∃ r₁ r₂ : Fin 3 → ℝ, ∃ C₁ C₂ C : ℝ,
      r₁ = r1Vec K ∧ r₁ ⬝ᵥ r₁ = 1 ∧ r₂ ⬝ᵥ r₂ = 1 ∧ r₁ ⬝ᵥ r₂ = 0 ∧
      ofFrame (r₁ ⨯₃ r₂) r₁ ∈ specialOrthogonalGroup (Fin 3) ℝ ∧
      (ofFrame (r₁ ⨯₃ r₂) r₁).col 0 = r₁ ⨯₃ r₂ ∧
      (ofFrame (r₁ ⨯₃ r₂) r₁).col 1 = r₁ ∧ (ofFrame (r₁ ⨯₃ r₂) r₁).col 2 = r₂ ∧
      (∀ t : ℝ, NormedSpace.exp (-t • omega47 K) *ᵥ h0 =
        fiberSol47 (normK K) C₁ C₂ C r₁ r₂ t) := by
  have hk0 : normK K ≠ 0 := normK_ne_zero_iff.mpr hK
  let r₁ := r1Vec K; have hr1_1 : r₁ ⬝ᵥ r₁ = 1 := r1Vec_dot_self hK
  have hKr1 : K = normK K • r₁ := by simp [r₁, r1Vec_def, smul_smul, mul_inv_cancel₀ hk0]
  let h0bar : Fin 3 → ℝ := fun j ↦ h0 j.succ
  let w : Fin 3 → ℝ := h0bar - (h0bar ⬝ᵥ r₁) • r₁
  have hw_orth : r₁ ⬝ᵥ w = 0 := by
    simp [w, dotProduct_sub, dotProduct_smul, dotProduct_comm r₁ h0bar, hr1_1]
  have hr2_ex : ∃ r₂ : Fin 3 → ℝ, ∃ C : ℝ, r₂ ⬝ᵥ r₂ = 1 ∧ r₁ ⬝ᵥ r₂ = 0 ∧ w = C • r₂ := by
    by_cases hw0 : w = 0
    · obtain ⟨u, hu1, hKu⟩ := exists_unit_orth_vec3 K
      exact ⟨u, 0, hu1, by simp [r₁, r1Vec_def, smul_dotProduct, hKu], by simp [hw0]⟩
    · have hnw : normK w ≠ 0 := normK_ne_zero_iff.mpr hw0
      exact ⟨(normK w)⁻¹ • w, normK w, unit_inv_normK_smul hnw,
        by rw [dotProduct_smul, smul_eq_mul, hw_orth, mul_zero],
        by simp [smul_smul, mul_inv_cancel₀ hnw]⟩
  obtain ⟨r₂, C, hr2_1, hr12, hwC⟩ := hr2_ex
  let C₁ := (normK K)⁻¹ * (h0bar ⬝ᵥ r₁); let C₂ := (normK K)⁻¹ * h0 0
  have hcross1 : (r₁ ⨯₃ r₂) ⬝ᵥ (r₁ ⨯₃ r₂) = 1 := by
    rw [cross_dot_cross, hr1_1, hr2_1, dotProduct_comm r₂ r₁, hr12]; ring
  have hmem : ofFrame (r₁ ⨯₃ r₂) r₁ ∈ specialOrthogonalGroup (Fin 3) ℝ :=
    ofFrame_mem_iff.mpr
      ⟨hcross1, hr1_1, (dotProduct_comm (r₁ ⨯₃ r₂) r₁).trans (dot_self_cross r₁ r₂)⟩
  have hinit : fiberSol47 (normK K) C₁ C₂ C r₁ r₂ 0 = h0 := by
    rw [fiberSol47_zero]; ext a; refine Fin.cases ?_ (fun j ↦ ?_) a
    · simp only [Fin.cons_zero, C₂, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul]
    · have hdecomp : (normK K * C₁) • r₁ + C • r₂ = h0bar := by
        rw [← hwC, show normK K * C₁ = h0bar ⬝ᵥ r₁ from by
          simp only [C₁, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul]]; simp [w]
      simpa [h0bar] using congrFun hdecomp j
  refine ⟨r₁, r₂, C₁, C₂, C, rfl, hr1_1, hr2_1, hr12, hmem, ofFrame_col_zero _ _,
    ofFrame_col_one _ _, (ofFrame_col_two _ _).trans (cross_cross_left_unit hr1_1 hr12),
    fun t ↦ ?_⟩
  rw [eq_exp_neg_smul_mulVec_of_deriv_eq (omega47 K) convex_univ (Set.mem_univ 0)
    (fun τ _ ↦ let hd := hasDerivAt_fiberSol47 (normK K) C₁ C₂ C τ hKr1 hr1_1 hr12
      ⟨hd.differentiableAt, hd.deriv⟩) t (Set.mem_univ t), hinit]

/-! ### 4. $SO(3)$-Symmetries of Control Systems (Proposition `\label{akce}`, `\label{sec3}`) -/

private theorem so3_transpose_mul (R : specialOrthogonalGroup (Fin 3) ℝ) : R.1ᵀ * R.1 = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using R.2.1.1

private theorem so3_mul_transpose (R : specialOrthogonalGroup (Fin 3) ℝ) : R.1 * R.1ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using R.2.1.2

private theorem so3_inv_coe (R : specialOrthogonalGroup (Fin 3) ℝ) : (R⁻¹).1 = R.1ᵀ := by
  calc (R⁻¹).1 = (R.1ᵀ * R.1) * (R⁻¹).1 := by rw [so3_transpose_mul, Matrix.one_mul]
    _ = R.1ᵀ := by
      rw [Matrix.mul_assoc, show R.1 * (R⁻¹).1 = 1 from congrArg Subtype.val (mul_inv_cancel R),
        Matrix.mul_one]

private theorem so3_dotProduct (R : specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    (R.1 *ᵥ u) ⬝ᵥ (R.1 *ᵥ v) = u ⬝ᵥ v := by
  rw [← vecMul_transpose R.1 u, ← dotProduct_mulVec, mulVec_mulVec, so3_transpose_mul, one_mulVec]
private theorem sum_sq_eq_dot {n : ℕ} (v : Fin n → ℝ) : ∑ i : Fin n, v i ^ 2 = v ⬝ᵥ v := by
  simp [dotProduct, sq]
private theorem row_eq_sum_single (M : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    M.row i = ∑ k : Fin 3, M i k • Pi.single k 1 := by
  ext j; fin_cases j <;> simp [Fin.sum_univ_three]
private theorem so3_transpose_mulVec_single (R : specialOrthogonalGroup (Fin 3) ℝ) (i : Fin 3) :
    R.1ᵀ *ᵥ Pi.single i (1 : ℝ) = ∑ k : Fin 3, R.1 i k • Pi.single k 1 := by
  rw [mulVec_single_one, col_transpose]; exact row_eq_sum_single R.1 i

private noncomputable def mulVecCLM3 (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := (M *ᵥ ·), map_add' := mulVec_add M, map_smul' := mulVec_smul M }

private theorem deriv_mulVecCLM3 (M : Matrix (Fin 3) (Fin 3) ℝ) {f : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) : deriv (fun τ ↦ M *ᵥ f τ) t = M *ᵥ deriv f t :=
  ((mulVecCLM3 M).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv

private noncomputable def precompCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := (·.comp L), map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    ‖L‖ (fun φ ↦ by simpa [mul_comm] using ContinuousLinearMap.opNorm_comp_le φ L)

/-- Diagonal $SO(3)$ action `(x, z) ↦ (R x, R z)` on `ℝ³ × ℝ³` (`\eqref{action}`). -/
def so3Action36 (R : specialOrthogonalGroup (Fin 3) ℝ) (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (R.1 *ᵥ q.1, R.1 *ᵥ q.2)

theorem so3Action36_def (R : specialOrthogonalGroup (Fin 3) ℝ) (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    so3Action36 R q = (R.1 *ᵥ q.1, R.1 *ᵥ q.2) := by rfl
@[simp] theorem so3Action36_fst (R : specialOrthogonalGroup (Fin 3) ℝ)
    (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : (so3Action36 R q).1 = R.1 *ᵥ q.1 := by rfl
@[simp] theorem so3Action36_snd (R : specialOrthogonalGroup (Fin 3) ℝ)
    (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : (so3Action36 R q).2 = R.1 *ᵥ q.2 := by rfl
@[simp] theorem so3Action36_zero (R : specialOrthogonalGroup (Fin 3) ℝ) :
    so3Action36 R 0 = 0 := by simp [so3Action36_def]

/-- `so3Action36 R` commutes with left translation on `(3,6)` (`\eqref{grupa}`). -/
theorem so3Action36_leftMul36 (R : specialOrthogonalGroup (Fin 3) ℝ)
    (q q' : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    so3Action36 R (leftMul36 q q') = leftMul36 (so3Action36 R q) (so3Action36 R q') := by
  ext <;> simp [so3Action36_def, leftMul36_def, mulVec_add, mulVec_smul,
    mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.2]

/-- Each $R \in SO(3)$ acts as a group homomorphism on `Carnot36`. -/
noncomputable def so3Carnot36Hom (R : specialOrthogonalGroup (Fin 3) ℝ) :
    Carnot36 →* Carnot36 where
  toFun a := ⟨R.1 *ᵥ a.x, R.1 *ᵥ a.z⟩
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext <;> simp [mulVec_add, mulVec_smul, mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.2]

/-- Continuous linear map `(x, z) ↦ (R x, R z)` on `(Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
noncomputable def so3CLM36 (R : specialOrthogonalGroup (Fin 3) ℝ) :
    ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := so3Action36 R
      map_add' := fun u v ↦ by ext <;> simp [so3Action36_def, mulVec_add]
      map_smul' := fun c v ↦ by ext <;> simp [so3Action36_def, mulVec_smul] }

@[simp] theorem so3CLM36_apply (R : specialOrthogonalGroup (Fin 3) ℝ)
    (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : so3CLM36 R q = so3Action36 R q := by rfl

/-- $SO(3)$ action `(x, ℓ, y) ↦ (x, R ℓ, R y)` on `ℝ × ℝ³ × ℝ³` (`\eqref{action2}`). -/
def so3Action47 (R : specialOrthogonalGroup (Fin 3) ℝ) (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (q.1, R.1 *ᵥ q.2.1, R.1 *ᵥ q.2.2)

theorem so3Action47_def (R : specialOrthogonalGroup (Fin 3) ℝ)
    (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    so3Action47 R q = (q.1, R.1 *ᵥ q.2.1, R.1 *ᵥ q.2.2) := by rfl
@[simp] theorem so3Action47_fst (R : specialOrthogonalGroup (Fin 3) ℝ)
    (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) : (so3Action47 R q).1 = q.1 := by rfl
@[simp] theorem so3Action47_snd_fst (R : specialOrthogonalGroup (Fin 3) ℝ)
    (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) : (so3Action47 R q).2.1 = R.1 *ᵥ q.2.1 := by rfl
@[simp] theorem so3Action47_snd_snd (R : specialOrthogonalGroup (Fin 3) ℝ)
    (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) : (so3Action47 R q).2.2 = R.1 *ᵥ q.2.2 := by rfl
@[simp] theorem so3Action47_zero (R : specialOrthogonalGroup (Fin 3) ℝ) :
    so3Action47 R 0 = 0 := by simp [so3Action47_def]

/-- `so3Action47 R` commutes with left translation on `(4,7)`. -/
theorem so3Action47_leftMul47 (R : specialOrthogonalGroup (Fin 3) ℝ)
    (q q' : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    so3Action47 R (leftMul47 q q') = leftMul47 (so3Action47 R q) (so3Action47 R q') := by
  ext <;> simp [so3Action47_def, leftMul47_def, mulVec_add, mulVec_sub, mulVec_smul]

/-- Each $R \in SO(3)$ acts as a group homomorphism on `Carnot47`. -/
noncomputable def so3Carnot47Hom (R : specialOrthogonalGroup (Fin 3) ℝ) :
    Carnot47 →* Carnot47 where
  toFun a := ⟨a.x, R.1 *ᵥ a.l, R.1 *ᵥ a.y⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [mulVec_add, mulVec_sub, mulVec_smul]

/-- Continuous linear map `(x, ℓ, y) ↦ (x, R ℓ, R y)` on `ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
noncomputable def so3CLM47 (R : specialOrthogonalGroup (Fin 3) ℝ) :
    (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := so3Action47 R
      map_add' := fun u v ↦ by ext <;> simp [so3Action47_def, mulVec_add]
      map_smul' := fun c v ↦ by ext <;> simp [so3Action47_def, mulVec_smul] }

@[simp] theorem so3CLM47_apply (R : specialOrthogonalGroup (Fin 3) ℝ)
    (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) : so3CLM47 R q = so3Action47 R q := by rfl

/-- Invariance of the $(3,6)$ control system `\eqref{rr1}` under `so3Action36 R`
(Proposition `\label{akce}`, part 1). -/
theorem baseSystem36_so3Action36 (R : specialOrthogonalGroup (Fin 3) ℝ)
    {q : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {h : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (hsys : ∀ t ∈ s, DifferentiableAt ℝ q t ∧ deriv (fun τ ↦ (q τ).1) t = h t ∧
      deriv (fun τ ↦ (q τ).2) t = (1 / 2 : ℝ) • ((q t).1 ⨯₃ h t)) :
    ∀ t ∈ s, DifferentiableAt ℝ (fun τ ↦ so3Action36 R (q τ)) t ∧
      deriv (fun τ ↦ (so3Action36 R (q τ)).1) t = R.1 *ᵥ h t ∧
      deriv (fun τ ↦ (so3Action36 R (q τ)).2) t =
        (1 / 2 : ℝ) • ((so3Action36 R (q t)).1 ⨯₃ (R.1 *ᵥ h t)) := by
  intro t ht; obtain ⟨hq, h1, h2⟩ := hsys t ht
  refine ⟨(so3CLM36 R).differentiableAt.comp t hq, ?_, ?_⟩
  · rw [show (fun τ ↦ (so3Action36 R (q τ)).1) = fun τ ↦ R.1 *ᵥ (q τ).1 from rfl,
      deriv_mulVecCLM3 R.1 hq.fst, h1]
  · rw [show (fun τ ↦ (so3Action36 R (q τ)).2) = fun τ ↦ R.1 *ᵥ (q τ).2 from rfl,
      deriv_mulVecCLM3 R.1 hq.snd, h2, mulVec_smul,
      ← mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.2]; rfl

/-- Invariance of the $(4,7)$ control system `\eqref{xl}` under `so3Action47 R`
(Proposition `\label{akce}`, part 2). -/
theorem baseSystem47_so3Action47 (R : specialOrthogonalGroup (Fin 3) ℝ)
    {q : ℝ → ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)} {h : ℝ → Fin 4 → ℝ} {s : Set ℝ}
    (hsys : ∀ t ∈ s, DifferentiableAt ℝ q t ∧ deriv (fun τ ↦ (q τ).1) t = h t 0 ∧
      deriv (fun τ ↦ (q τ).2.1) t = (fun j ↦ h t j.succ) ∧
      deriv (fun τ ↦ (q τ).2.2) t =
        (1 / 2 : ℝ) • ((q t).1 • (fun j ↦ h t j.succ) - h t 0 • (q t).2.1)) :
    ∀ t ∈ s, DifferentiableAt ℝ (fun τ ↦ so3Action47 R (q τ)) t ∧
      deriv (fun τ ↦ (so3Action47 R (q τ)).1) t = h t 0 ∧
      deriv (fun τ ↦ (so3Action47 R (q τ)).2.1) t = R.1 *ᵥ (fun j ↦ h t j.succ) ∧
      deriv (fun τ ↦ (so3Action47 R (q τ)).2.2) t =
        (1 / 2 : ℝ) • ((so3Action47 R (q t)).1 • (R.1 *ᵥ (fun j ↦ h t j.succ)) -
          h t 0 • (so3Action47 R (q t)).2.1) := by
  intro t ht; obtain ⟨hq, h1, h2, h3⟩ := hsys t ht
  refine ⟨(so3CLM47 R).differentiableAt.comp t hq, h1, ?_, ?_⟩
  · rw [show (fun τ ↦ (so3Action47 R (q τ)).2.1) = fun τ ↦ R.1 *ᵥ (q τ).2.1 from rfl,
      deriv_mulVecCLM3 R.1 hq.snd.fst, h2]
  · rw [show (fun τ ↦ (so3Action47 R (q τ)).2.2) = fun τ ↦ R.1 *ᵥ (q τ).2.2 from rfl,
      deriv_mulVecCLM3 R.1 hq.snd.snd, h3]
    simp only [mulVec_smul, mulVec_sub, so3Action47_fst, so3Action47_snd_fst]

private theorem omega36_mulVec_eq_cross (w v : Fin 3 → ℝ) :
    omega36 w *ᵥ v = v ⨯₃ ![w 2, -w 1, w 0] := by
  ext i; fin_cases i <;> (simp [omega36_mulVec, cross_apply]; ring)

private noncomputable def flipSignCLM : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ![w 2, -w 1, w 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }

private theorem flipSignCLM_invol (w : Fin 3 → ℝ) : flipSignCLM (flipSignCLM w) = w := by
  ext i; fin_cases i <;> simp [flipSignCLM]

private theorem so3CLM36_inv_frame36 (R : specialOrthogonalGroup (Fin 3) ℝ) (i : Fin 3)
    (v : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    so3CLM36 R⁻¹ (frame36 i (so3Action36 R v)) = ∑ k : Fin 3, R.1 i k • frame36 k v := by
  have hinv : (R⁻¹).1 = R.1ᵀ := so3_inv_coe R
  have hcross : (R.1 *ᵥ v.1) ⨯₃ Pi.single i 1 =
      R.1 *ᵥ ∑ k : Fin 3, R.1 i k • (v.1 ⨯₃ Pi.single k 1) := by
    conv_lhs =>
      rw [show Pi.single i (1 : ℝ) = R.1 *ᵥ (R.1ᵀ *ᵥ Pi.single i 1) from by
        rw [mulVec_mulVec, so3_mul_transpose, one_mulVec]]
    rw [mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.2 v.1 _,
      so3_transpose_mulVec_single, map_sum]; simp only [map_smul]
  refine Prod.ext ?_ ?_
  · simp [so3CLM36_apply, so3Action36_def, hinv, frame36_def, row_eq_sum_single,
      Fin.sum_univ_three]
  · simp only [so3CLM36_apply, so3Action36_def, frame36_def, hinv, mulVec_smul, hcross,
      mulVec_mulVec, so3_transpose_mul, one_mulVec, Fin.sum_univ_three, Prod.snd_add,
      Prod.smul_snd, smul_add, smul_comm (1 / 2 : ℝ)]

/-- Proposition `\label{akce}`, part 1: for each $R \in SO(3)$, `so3Action36 R` maps normal
sub-Riemannian extremals of `frame36` to normal extremals with identical
`subRiemannianHamiltonian`, preserving origin initialization `q 0 = 0`. -/
theorem isNormalExtremal_so3Action36 (R : specialOrthogonalGroup (Fin 3) ℝ)
    {q : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    {p : ℝ → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ} {s : Set ℝ}
    (hext : TauCeti.IsNormalSubRiemannianExtremalOn frame36 q p s) :
    let q' := fun t ↦ so3Action36 R (q t)
    let p' := fun t ↦ (p t).comp (so3CLM36 R⁻¹)
    TauCeti.IsNormalSubRiemannianExtremalOn frame36 q' p' s ∧
      (∀ t, TauCeti.subRiemannianHamiltonian frame36 (q' t) (p' t) =
        TauCeti.subRiemannianHamiltonian frame36 (q t) (p t)) ∧
      (q 0 = 0 → q' 0 = 0) := by
  intro q' p'
  have hhor : ∀ t, horCoord36 q' p' t = R.1 *ᵥ horCoord36 q p t := fun t ↦ by
    ext i; change p t (so3CLM36 R⁻¹ (frame36 i (so3Action36 R (q t)))) = _
    rw [so3CLM36_inv_frame36, map_sum]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hneg1 (φ : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ) :
      φ (0, -Pi.single 1 1) = -φ (0, Pi.single 1 1) := by
    rw [show ((0 : Fin 3 → ℝ), (-Pi.single 1 1 : Fin 3 → ℝ)) =
      -((0 : Fin 3 → ℝ), Pi.single 1 1) from by ext <;> simp, map_neg]
  have hflip : ∀ (φ : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ) q₀,
      flipSignCLM (fun j ↦ φ (verticalFrame36 j q₀)) = fun i ↦ φ (0, Pi.single i 1) := by
    intro φ q₀; ext i; fin_cases i <;> simp [flipSignCLM, verticalFrame36, hneg1]
  have hrot : ∀ t, flipSignCLM (vertCoord36 q' p' t) =
      R.1 *ᵥ flipSignCLM (vertCoord36 q p t) := fun t ↦ by
    rw [vertCoord36_def, hflip (p' t), vertCoord36_def, hflip (p t)]; ext i
    have harg : so3CLM36 R⁻¹ (0, Pi.single i 1) =
        ∑ k : Fin 3, R.1 i k • ((0 : Fin 3 → ℝ), Pi.single k 1) := by
      rw [Fin.sum_univ_three]; refine Prod.ext ?_ ?_ <;>
        simp [so3CLM36_apply, so3Action36_def, so3_inv_coe, row_eq_sum_single, Fin.sum_univ_three]
    change p t (so3CLM36 R⁻¹ (0, Pi.single i 1)) = _
    rw [harg, map_sum, Fin.sum_univ_three]
    simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  let Lv := flipSignCLM.comp ((mulVecCLM3 R.1).comp flipSignCLM)
  have hvert : ∀ t, vertCoord36 q' p' t = Lv (vertCoord36 q p t) := fun t ↦ by
    change vertCoord36 q' p' t = flipSignCLM (R.1 *ᵥ flipSignCLM (vertCoord36 q p t))
    rw [← hrot t, flipSignCLM_invol]
  have hiff := (normalExtremal_frame36_iff q p s).mp hext
  have hbase := baseSystem36_so3Action36 R (s := s) (q := q) (h := horCoord36 q p)
    fun t ht ↦ let ⟨hq, _, h1, h2, _, _⟩ := hiff t ht; ⟨hq, h1, h2⟩
  refine ⟨(normalExtremal_frame36_iff q' p' s).mpr fun t ht ↦ ?_, fun t ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨hq, hp, _, _, hdh, hdw⟩ := hiff t ht; obtain ⟨hq', hq1', hq2'⟩ := hbase t ht
    have hdh' : deriv (horCoord36 q' p') t = R.1 *ᵥ deriv (horCoord36 q p) t := by
      rw [show horCoord36 q' p' = fun τ ↦ R.1 *ᵥ horCoord36 q p τ from funext hhor]
      exact deriv_mulVecCLM3 R.1 (differentiableAt_pi.mpr fun i ↦
        hp.clm_apply ((hasFDerivAt_frame36 i (q t)).differentiableAt.comp t hq))
    have hvert_da : DifferentiableAt ℝ (vertCoord36 q p) t :=
      differentiableAt_pi.mpr fun j ↦ hp.clm_apply (differentiableAt_const _)
    have hdw' : deriv (vertCoord36 q' p') t = 0 := by
      rw [show vertCoord36 q' p' = Lv ∘ vertCoord36 q p from funext hvert,
        (Lv.hasFDerivAt.comp_hasDerivAt t hvert_da.hasDerivAt).deriv, hdw, map_zero]
    refine ⟨hq', (precompCLM (so3CLM36 R⁻¹)).differentiableAt.comp t hp,
      by dsimp only [q']; rw [hq1', hhor t], by dsimp only [q']; rw [hq2', hhor t], ?_, hdw'⟩
    rw [hdh', hdh, omega36_mulVec_eq_cross, omega36_mulVec_eq_cross]
    change R.1 *ᵥ (-(horCoord36 q p t ⨯₃ flipSignCLM (vertCoord36 q p t))) =
      -(horCoord36 q' p' t ⨯₃ flipSignCLM (vertCoord36 q' p' t))
    rw [hhor t, hrot t, mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.2, mulVec_neg]
  · simp only [TauCeti.subRiemannianHamiltonian_apply]
    change (1 / 2 : ℝ) * ∑ i, horCoord36 q' p' t i ^ 2 = (1 / 2 : ℝ) * ∑ i, horCoord36 q p t i ^ 2
    rw [sum_sq_eq_dot, sum_sq_eq_dot, hhor t, so3_dotProduct]
  · simp [q', h0]

private noncomputable def rot47CLM (R : specialOrthogonalGroup (Fin 3) ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ Fin.cons (h 0) (R.1 *ᵥ fun j ↦ h j.succ)
      map_add' := fun u v ↦ by ext a; exact Fin.cases rfl (fun j ↦
        congrFun (mulVec_add R.1 (fun k ↦ u k.succ) (fun k ↦ v k.succ)) j) a
      map_smul' := fun c v ↦ by ext a; exact Fin.cases rfl (fun j ↦
        congrFun (mulVec_smul R.1 c (fun k ↦ v k.succ)) j) a }

private theorem rot47CLM_apply (R : specialOrthogonalGroup (Fin 3) ℝ) (h : Fin 4 → ℝ) :
    rot47CLM R h = Fin.cons (h 0) (R.1 *ᵥ fun j ↦ h j.succ) := rfl

private theorem so3CLM47_inv_frame47_succ (R : specialOrthogonalGroup (Fin 3) ℝ) (j : Fin 3)
    (v : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    so3CLM47 R⁻¹ (frame47 j.succ (so3Action47 R v)) =
      ∑ k : Fin 3, R.1 j k • frame47 k.succ v := by
  rw [Fin.sum_univ_three]; simp only [frame47_succ]; refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [so3CLM47_apply, so3Action47_def]
  · simp [so3CLM47_apply, so3Action47_def, so3_inv_coe, row_eq_sum_single, Fin.sum_univ_three]
  · simp [so3CLM47_apply, so3Action47_def, so3_inv_coe, mulVec_smul, row_eq_sum_single,
      Fin.sum_univ_three, smul_add, smul_comm (v.1 / 2)]

private theorem so3CLM47_inv_verticalFrame47 (R : specialOrthogonalGroup (Fin 3) ℝ) (j : Fin 3)
    (v : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    so3CLM47 R⁻¹ (verticalFrame47 j (so3Action47 R v)) =
      ∑ k : Fin 3, R.1 j k • verticalFrame47 k v := by
  rw [Fin.sum_univ_three]; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [so3CLM47_apply, so3Action47_def, verticalFrame47, so3_inv_coe, row_eq_sum_single,
      Fin.sum_univ_three]

/-- Proposition `\label{akce}`, part 2: for each $R \in SO(3)$, `so3Action47 R` maps normal
sub-Riemannian extremals of `frame47` to normal extremals with identical
`subRiemannianHamiltonian`, preserving origin initialization `q 0 = 0`. -/
theorem isNormalExtremal_so3Action47 (R : specialOrthogonalGroup (Fin 3) ℝ)
    {q : ℝ → ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    {p : ℝ → (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ} {s : Set ℝ}
    (hext : TauCeti.IsNormalSubRiemannianExtremalOn frame47 q p s) :
    let q' := fun t ↦ so3Action47 R (q t)
    let p' := fun t ↦ (p t).comp (so3CLM47 R⁻¹)
    TauCeti.IsNormalSubRiemannianExtremalOn frame47 q' p' s ∧
      (∀ t, TauCeti.subRiemannianHamiltonian frame47 (q' t) (p' t) =
        TauCeti.subRiemannianHamiltonian frame47 (q t) (p t)) ∧
      (q 0 = 0 → q' 0 = 0) := by
  intro q' p'
  have h0inv : ∀ v, so3CLM47 R⁻¹ (frame47 0 (so3Action47 R v)) = frame47 0 v := fun v ↦ by
    refine Prod.ext rfl (Prod.ext (by simp [so3CLM47_apply, so3Action47_def, frame47_zero]) ?_)
    simp only [so3CLM47_apply, so3Action47_def, frame47_zero, so3_inv_coe, mulVec_smul,
      mulVec_mulVec, so3_transpose_mul, one_mulVec]
  have hhor : ∀ t, horCoord47 q' p' t = rot47CLM R (horCoord47 q p t) := fun t ↦ by
    ext a; refine Fin.cases ?_ (fun j ↦ ?_) a
    · change p t (so3CLM47 R⁻¹ (frame47 0 (so3Action47 R (q t)))) = _; rw [h0inv]; rfl
    · change p t (so3CLM47 R⁻¹ (frame47 j.succ (so3Action47 R (q t)))) = _
      rw [so3CLM47_inv_frame47_succ, map_sum, Fin.sum_univ_three]
      simp only [map_smul, smul_eq_mul, rot47CLM_apply, Fin.cons_succ]
      rw [Matrix.mulVec]; simp only [dotProduct, Fin.sum_univ_three, horCoord47_apply]
  have hhor0 : ∀ t, horCoord47 q' p' t 0 = horCoord47 q p t 0 := fun t ↦ by rw [hhor t]; rfl
  have hhorS : ∀ t, (fun j ↦ horCoord47 q' p' t j.succ) =
      R.1 *ᵥ (fun j ↦ horCoord47 q p t j.succ) := fun t ↦ by ext j; rw [hhor t]; rfl
  have hvert : ∀ t, vertCoord47 q' p' t = R.1 *ᵥ vertCoord47 q p t := fun t ↦ by
    ext j; change p t (so3CLM47 R⁻¹ (verticalFrame47 j (so3Action47 R (q t)))) = _
    rw [so3CLM47_inv_verticalFrame47, map_sum, Fin.sum_univ_three]
    simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; rfl
  have hiff := (normalExtremal_frame47_iff q p s).mp hext
  have hbase := baseSystem47_so3Action47 R (s := s) (q := q) (h := horCoord47 q p)
    fun t ht ↦ let ⟨hq, _, h1, h2, h3, _, _⟩ := hiff t ht; ⟨hq, h1, h2, h3⟩
  refine ⟨(normalExtremal_frame47_iff q' p' s).mpr fun t ht ↦ ?_, fun t ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨hq, hp, _, _, _, hdh, hdw⟩ := hiff t ht; obtain ⟨hq', hq1', hq2', hq3'⟩ := hbase t ht
    have hdh' : deriv (horCoord47 q' p') t = rot47CLM R (deriv (horCoord47 q p) t) := by
      rw [show horCoord47 q' p' = (rot47CLM R) ∘ horCoord47 q p from funext hhor]
      exact ((rot47CLM R).hasFDerivAt.comp_hasDerivAt t (differentiableAt_pi.mpr fun a ↦
        hp.clm_apply ((hasFDerivAt_frame47 a (q t)).differentiableAt.comp t hq)).hasDerivAt).deriv
    have hvert_da : DifferentiableAt ℝ (vertCoord47 q p) t :=
      differentiableAt_pi.mpr fun j ↦ hp.clm_apply (differentiableAt_const _)
    have hdw' : deriv (vertCoord47 q' p') t = 0 := by
      rw [show vertCoord47 q' p' = fun τ ↦ R.1 *ᵥ vertCoord47 q p τ from funext hvert,
        deriv_mulVecCLM3 R.1 hvert_da, hdw, mulVec_zero]
    refine ⟨hq', (precompCLM (so3CLM47 R⁻¹)).differentiableAt.comp t hp,
      by dsimp only [q']; rw [hq1', hhor0 t], by dsimp only [q']; rw [hq2', hhorS t],
      by dsimp only [q']; rw [hq3', hhor0 t, hhorS t], ?_, hdw'⟩
    rw [hdh', hdh, hhor t, hvert t, map_neg, rot47CLM_apply, omega47_mulVec, omega47_mulVec]
    ext a; refine Fin.cases (by simp [rot47CLM_apply, so3_dotProduct]) (fun j ↦ ?_) a
    simp only [rot47CLM_apply, Fin.cons_succ, Pi.neg_apply]
    rw [show (fun k ↦ -(horCoord47 q p t 0 • vertCoord47 q p t) k) =
        -(horCoord47 q p t 0 • vertCoord47 q p t) from rfl, mulVec_neg, mulVec_smul]; simp
  · simp only [TauCeti.subRiemannianHamiltonian_apply]
    change (1 / 2 : ℝ) * ∑ a, horCoord47 q' p' t a ^ 2 = (1 / 2 : ℝ) * ∑ a, horCoord47 q p t a ^ 2
    rw [Fin.sum_univ_succ (f := fun a ↦ horCoord47 q' p' t a ^ 2),
      Fin.sum_univ_succ (f := fun a ↦ horCoord47 q p t a ^ 2), hhor0 t,
      sum_sq_eq_dot, sum_sq_eq_dot, hhorS t, so3_dotProduct]
  · simp [q', h0]

end Papers.arxiv_2111_11088
