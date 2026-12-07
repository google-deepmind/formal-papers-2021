/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Błaszak, "Nonhomogeneous Dispersive
   Water Waves and Painlev\'{e} equations", arXiv:2106.07388 (v2),
   https://arxiv.org/abs/2106.07388, DOI: https://doi.org/10.46298/ocnmp.7602. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Dispersive Water Wave Tri-Hamiltonian Hierarchy and Master Symmetries

Formalization of the Dispersive Water Wave (DWW) soliton hierarchy in Antonowicz–Fordy
representation (`arXiv:2106.07388v2`, equations `(2.0)`, `(2.2)`, and surrounding definitions):

- The DWW partial differential equation `(2.0)` and its linear spectral problem
  $(\partial_x^2 + u + v \lambda)\psi = \lambda^2 \psi$.
- The three compatible Poisson operators $\pi_0, \pi_1, \pi_2$ and the recursion operators
  $N = \pi_1 \pi_0^{-1}$ and $N^\dagger$.
- Hamiltonian densities $\mathcal{H}_0, \mathcal{H}_1, \mathcal{H}_2$, exact variational
  one-forms $\gamma_0, \gamma_1, \gamma_2$, and commuting flows $\mathcal{K}_1, \mathcal{K}_2$.
- Master symmetry seed $\zeta = (2x, xv)^{\mathrm{T}}$ and the three local master symmetries
  $\sigma_{-1}, \sigma_0, \sigma_1$, together with the tri-Hamiltonian and recursion identities
  connecting them.

## Main declarations

- `Papers.arxiv_2106_07388.IsDWWSolutionOn`,
  `Papers.arxiv_2106_07388.IsDWWSpectralEigenfunctionOn`
- `Papers.arxiv_2106_07388.pi0`, `Papers.arxiv_2106_07388.pi1`,
  `Papers.arxiv_2106_07388.pi2`, `Papers.arxiv_2106_07388.recursionOp`,
  `Papers.arxiv_2106_07388.recursionAdjoint`
- `Papers.arxiv_2106_07388.hamiltonianDensity0`,
  `Papers.arxiv_2106_07388.hamiltonianDensity1`,
  `Papers.arxiv_2106_07388.hamiltonianDensity2`
- `Papers.arxiv_2106_07388.gamma0`, `Papers.arxiv_2106_07388.gamma1`,
  `Papers.arxiv_2106_07388.gamma2`, `Papers.arxiv_2106_07388.flowK1`,
  `Papers.arxiv_2106_07388.flowK2`
- `Papers.arxiv_2106_07388.seedZeta`, `Papers.arxiv_2106_07388.sigmaNegOne`,
  `Papers.arxiv_2106_07388.sigmaZero`, `Papers.arxiv_2106_07388.sigmaOne`
- Tri-Hamiltonian, recursion, and master-symmetry generation theorems.

## Source correspondence

- `main.tex`, and surrounding
  hierarchy equations (lines 107–255 of `arXiv:2106.07388v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_07388

open Set
open scoped Topology

private lemma hasDerivAt_add_fun {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y + g y) (f' + g') x :=
  hf.fun_add hg

private lemma hasDerivAt_sub_fun {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y - g y) (f' - g') x :=
  hf.fun_sub hg

private lemma hasDerivAt_mul_fun {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y * g y) (f' * g x + f x * g') x :=
  hf.fun_mul hg

private lemma hasDerivAt_id_mul {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ y * f y) (f x + x * f') x :=
  ((hasDerivAt_id x).fun_mul hf).congr_deriv (by simp [id_eq])

private lemma hasDerivAt_sq_fun {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ f y ^ 2) (2 * f x * f') x :=
  (hf.pow 2).congr_deriv (by norm_num)

private lemma hasDerivAt_cube_fun {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ f y ^ 3) (3 * f x ^ 2 * f') x :=
  (hf.pow 3).congr_deriv (by norm_num)

/-! ### 1. DWW Equation, Spectral Problem, and Differential-Operator Infrastructure -/

/-- Solution predicate for the Dispersive Water Wave (DWW) equation `(2.0)` in Antonowicz–Fordy
representation on open time and space domains `T, X ⊆ ℝ`:
$u_t = \frac{1}{4} v_{xxx} + u v_x + \frac{1}{2} v u_x$,
$v_t = u_x + \frac{3}{2} v v_x$. -/
def IsDWWSolutionOn (u v : ℝ → ℝ → ℝ) (T X : Set ℝ) : Prop :=
  IsOpen T ∧ IsOpen X ∧
    (∀ t ∈ T, ContDiffOn ℝ 1 (u t) X ∧ ContDiffOn ℝ 3 (v t) X) ∧
    (∀ x ∈ X, DifferentiableOn ℝ (fun t ↦ u t x) T ∧ DifferentiableOn ℝ (fun t ↦ v t x) T) ∧
    ∀ t ∈ T, ∀ x ∈ X,
      deriv (fun s ↦ u s x) t =
        (1 / 4 : ℝ) * deriv (deriv (deriv (v t))) x + u t x * deriv (v t) x +
          (1 / 2 : ℝ) * v t x * deriv (u t) x ∧
      deriv (fun s ↦ v s x) t = deriv (u t) x + (3 / 2 : ℝ) * v t x * deriv (v t) x

lemma isDWWSolutionOn_def (u v : ℝ → ℝ → ℝ) (T X : Set ℝ) :
    IsDWWSolutionOn u v T X =
      (IsOpen T ∧ IsOpen X ∧
        (∀ t ∈ T, ContDiffOn ℝ 1 (u t) X ∧ ContDiffOn ℝ 3 (v t) X) ∧
        (∀ x ∈ X, DifferentiableOn ℝ (fun t ↦ u t x) T ∧
          DifferentiableOn ℝ (fun t ↦ v t x) T) ∧
        ∀ t ∈ T, ∀ x ∈ X,
          deriv (fun s ↦ u s x) t =
            (1 / 4 : ℝ) * deriv (deriv (deriv (v t))) x + u t x * deriv (v t) x +
              (1 / 2 : ℝ) * v t x * deriv (u t) x ∧
          deriv (fun s ↦ v s x) t = deriv (u t) x + (3 / 2 : ℝ) * v t x * deriv (v t) x) := by
  rfl

@[simp, grind =]
lemma isDWWSolutionOn_iff {u v : ℝ → ℝ → ℝ} {T X : Set ℝ} :
    IsDWWSolutionOn u v T X ↔
      IsOpen T ∧ IsOpen X ∧
        (∀ t ∈ T, ContDiffOn ℝ 1 (u t) X ∧ ContDiffOn ℝ 3 (v t) X) ∧
        (∀ x ∈ X, DifferentiableOn ℝ (fun t ↦ u t x) T ∧
          DifferentiableOn ℝ (fun t ↦ v t x) T) ∧
        ∀ t ∈ T, ∀ x ∈ X,
          deriv (fun s ↦ u s x) t =
            (1 / 4 : ℝ) * deriv (deriv (deriv (v t))) x + u t x * deriv (v t) x +
              (1 / 2 : ℝ) * v t x * deriv (u t) x ∧
          deriv (fun s ↦ v s x) t = deriv (u t) x + (3 / 2 : ℝ) * v t x * deriv (v t) x := by
  rfl

/-- Linear spectral problem $(\partial_x^2 + u + v \lambda) \psi = \lambda^2 \psi$ associated to
the DWW system on an open set `s ⊆ ℝ`. -/
def IsDWWSpectralEigenfunctionOn (u v ψ : ℝ → ℝ) (lam : ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 ψ s ∧
    ∀ x ∈ s, deriv (deriv ψ) x + (u x + v x * lam) * ψ x = lam ^ 2 * ψ x

lemma isDWWSpectralEigenfunctionOn_def (u v ψ : ℝ → ℝ) (lam : ℝ) (s : Set ℝ) :
    IsDWWSpectralEigenfunctionOn u v ψ lam s =
      (IsOpen s ∧ ContDiffOn ℝ 2 ψ s ∧
        ∀ x ∈ s, deriv (deriv ψ) x + (u x + v x * lam) * ψ x = lam ^ 2 * ψ x) := by
  rfl

@[simp, grind =]
lemma isDWWSpectralEigenfunctionOn_iff {u v ψ : ℝ → ℝ} {lam : ℝ} {s : Set ℝ} :
    IsDWWSpectralEigenfunctionOn u v ψ lam s ↔
      IsOpen s ∧ ContDiffOn ℝ 2 ψ s ∧
        ∀ x ∈ s, deriv (deriv ψ) x + (u x + v x * lam) * ψ x = lam ^ 2 * ψ x := by
  rfl

/-! ### 2. Poisson Operators $\pi_0, \pi_1, \pi_2$ and Recursion Operators $N, N^\dagger$ -/

/-- First Poisson operator
$\pi_0 = \begin{pmatrix} -\frac{1}{2} v \partial_x - \frac{1}{2} \partial_x v & \partial_x \\
\partial_x & 0 \end{pmatrix}$. -/
noncomputable def pi0 (v : ℝ → ℝ) (g : (ℝ → ℝ) × (ℝ → ℝ)) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x ↦ -(1 / 2 : ℝ) * v x * deriv g.1 x - (1 / 2 : ℝ) * deriv (fun y ↦ v y * g.1 y) x +
    deriv g.2 x,
   deriv g.1)

lemma pi0_def (v : ℝ → ℝ) (g : (ℝ → ℝ) × (ℝ → ℝ)) :
    pi0 v g =
      (fun x ↦ -(1 / 2 : ℝ) * v x * deriv g.1 x - (1 / 2 : ℝ) * deriv (fun y ↦ v y * g.1 y) x +
        deriv g.2 x,
       deriv g.1) := by
  rfl

@[simp, grind =]
lemma pi0_fst_apply (v : ℝ → ℝ) (g : (ℝ → ℝ) × (ℝ → ℝ)) (x : ℝ) :
    (pi0 v g).1 x = -(1 / 2 : ℝ) * v x * deriv g.1 x -
      (1 / 2 : ℝ) * deriv (fun y ↦ v y * g.1 y) x + deriv g.2 x := by
  rfl

@[simp, grind =]
lemma pi0_snd_apply (v : ℝ → ℝ) (g : (ℝ → ℝ) × (ℝ → ℝ)) (x : ℝ) :
    (pi0 v g).2 x = deriv g.1 x := by
  rfl

/-- Second Poisson operator
$\pi_1 = \begin{pmatrix} \frac{1}{4}\partial_x^3 + \frac{1}{2} u \partial_x +
\frac{1}{2} \partial_x u & 0 \\ 0 & \partial_x \end{pmatrix}$. -/
noncomputable def pi1 (u : ℝ → ℝ) (g : (ℝ → ℝ) × (ℝ → ℝ)) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x ↦ (1 / 4 : ℝ) * deriv (deriv (deriv g.1)) x + (1 / 2 : ℝ) * u x * deriv g.1 x +
    (1 / 2 : ℝ) * deriv (fun y ↦ u y * g.1 y) x,
   deriv g.2)

lemma pi1_def (u : ℝ → ℝ) (g : (ℝ → ℝ) × (ℝ → ℝ)) :
    pi1 u g =
      (fun x ↦ (1 / 4 : ℝ) * deriv (deriv (deriv g.1)) x + (1 / 2 : ℝ) * u x * deriv g.1 x +
        (1 / 2 : ℝ) * deriv (fun y ↦ u y * g.1 y) x,
       deriv g.2) := by
  rfl

@[simp, grind =]
lemma pi1_fst_apply (u : ℝ → ℝ) (g : (ℝ → ℝ) × (ℝ → ℝ)) (x : ℝ) :
    (pi1 u g).1 x = (1 / 4 : ℝ) * deriv (deriv (deriv g.1)) x +
      (1 / 2 : ℝ) * u x * deriv g.1 x + (1 / 2 : ℝ) * deriv (fun y ↦ u y * g.1 y) x := by
  rfl

@[simp, grind =]
lemma pi1_snd_apply (u : ℝ → ℝ) (g : (ℝ → ℝ) × (ℝ → ℝ)) (x : ℝ) :
    (pi1 u g).2 x = deriv g.2 x := by
  rfl

/-- Third Poisson operator
$\pi_2 = \begin{pmatrix} 0 & \frac{1}{4}\partial_x^3 + \frac{1}{2} u \partial_x +
\frac{1}{2}\partial_x u \\ \frac{1}{4}\partial_x^3 + \frac{1}{2} u \partial_x +
\frac{1}{2}\partial_x u & \frac{1}{2} v \partial_x + \frac{1}{2}\partial_x v \end{pmatrix}$. -/
noncomputable def pi2 (u v : ℝ → ℝ) (g : (ℝ → ℝ) × (ℝ → ℝ)) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x ↦ (1 / 4 : ℝ) * deriv (deriv (deriv g.2)) x + (1 / 2 : ℝ) * u x * deriv g.2 x +
    (1 / 2 : ℝ) * deriv (fun y ↦ u y * g.2 y) x,
   fun x ↦ (1 / 4 : ℝ) * deriv (deriv (deriv g.1)) x + (1 / 2 : ℝ) * u x * deriv g.1 x +
    (1 / 2 : ℝ) * deriv (fun y ↦ u y * g.1 y) x +
    (1 / 2 : ℝ) * v x * deriv g.2 x + (1 / 2 : ℝ) * deriv (fun y ↦ v y * g.2 y) x)

lemma pi2_def (u v : ℝ → ℝ) (g : (ℝ → ℝ) × (ℝ → ℝ)) :
    pi2 u v g =
      (fun x ↦ (1 / 4 : ℝ) * deriv (deriv (deriv g.2)) x + (1 / 2 : ℝ) * u x * deriv g.2 x +
        (1 / 2 : ℝ) * deriv (fun y ↦ u y * g.2 y) x,
       fun x ↦ (1 / 4 : ℝ) * deriv (deriv (deriv g.1)) x + (1 / 2 : ℝ) * u x * deriv g.1 x +
        (1 / 2 : ℝ) * deriv (fun y ↦ u y * g.1 y) x +
        (1 / 2 : ℝ) * v x * deriv g.2 x + (1 / 2 : ℝ) * deriv (fun y ↦ v y * g.2 y) x) := by
  rfl

@[simp, grind =]
lemma pi2_fst_apply (u v : ℝ → ℝ) (g : (ℝ → ℝ) × (ℝ → ℝ)) (x : ℝ) :
    (pi2 u v g).1 x = (1 / 4 : ℝ) * deriv (deriv (deriv g.2)) x +
      (1 / 2 : ℝ) * u x * deriv g.2 x + (1 / 2 : ℝ) * deriv (fun y ↦ u y * g.2 y) x := by
  rfl

@[simp, grind =]
lemma pi2_snd_apply (u v : ℝ → ℝ) (g : (ℝ → ℝ) × (ℝ → ℝ)) (x : ℝ) :
    (pi2 u v g).2 x = (1 / 4 : ℝ) * deriv (deriv (deriv g.1)) x +
      (1 / 2 : ℝ) * u x * deriv g.1 x + (1 / 2 : ℝ) * deriv (fun y ↦ u y * g.1 y) x +
      (1 / 2 : ℝ) * v x * deriv g.2 x + (1 / 2 : ℝ) * deriv (fun y ↦ v y * g.2 y) x := by
  rfl

/-- Leibniz expansion of `pi0` at a point of differentiability. -/
theorem pi0_fst_eq_of_differentiableAt {v : ℝ → ℝ} {g : (ℝ → ℝ) × (ℝ → ℝ)} {x : ℝ}
    (hv : DifferentiableAt ℝ v x) (hg : DifferentiableAt ℝ g.1 x) :
    (pi0 v g).1 x = -(v x * deriv g.1 x + (1 / 2 : ℝ) * deriv v x * g.1 x) + deriv g.2 x := by
  rw [pi0_fst_apply, (hv.hasDerivAt.fun_mul hg.hasDerivAt).deriv]
  ring

/-- Leibniz expansion of `pi1` at a point of differentiability. -/
theorem pi1_fst_eq_of_differentiableAt {u : ℝ → ℝ} {g : (ℝ → ℝ) × (ℝ → ℝ)} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hg : DifferentiableAt ℝ g.1 x) :
    (pi1 u g).1 x = (1 / 4 : ℝ) * deriv (deriv (deriv g.1)) x +
      u x * deriv g.1 x + (1 / 2 : ℝ) * deriv u x * g.1 x := by
  rw [pi1_fst_apply, (hu.hasDerivAt.fun_mul hg.hasDerivAt).deriv]
  ring

/-- Leibniz expansion of the first component of `pi2` at a point of differentiability. -/
theorem pi2_fst_eq_of_differentiableAt {u v : ℝ → ℝ} {g : (ℝ → ℝ) × (ℝ → ℝ)} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hg2 : DifferentiableAt ℝ g.2 x) :
    (pi2 u v g).1 x = (1 / 4 : ℝ) * deriv (deriv (deriv g.2)) x +
      u x * deriv g.2 x + (1 / 2 : ℝ) * deriv u x * g.2 x := by
  rw [pi2_fst_apply, (hu.hasDerivAt.fun_mul hg2.hasDerivAt).deriv]
  ring

/-- Leibniz expansion of the second component of `pi2` at a point of differentiability. -/
theorem pi2_snd_eq_of_differentiableAt {u v : ℝ → ℝ} {g : (ℝ → ℝ) × (ℝ → ℝ)} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hg1 : DifferentiableAt ℝ g.1 x) (hg2 : DifferentiableAt ℝ g.2 x) :
    (pi2 u v g).2 x = (1 / 4 : ℝ) * deriv (deriv (deriv g.1)) x +
      u x * deriv g.1 x + (1 / 2 : ℝ) * deriv u x * g.1 x +
      v x * deriv g.2 x + (1 / 2 : ℝ) * deriv v x * g.2 x := by
  rw [pi2_snd_apply, (hu.hasDerivAt.fun_mul hg1.hasDerivAt).deriv,
    (hv.hasDerivAt.fun_mul hg2.hasDerivAt).deriv]
  ring

/-- Recursion operator $N = \pi_1 \pi_0^{-1}$ applied to `(k₁, k₂)` with antiderivative witness
`k₂Int` ($\partial_x \mathrm{k2Int} = k_2$):
$N \begin{pmatrix} k_1 \\ k_2 \end{pmatrix} =
\begin{pmatrix} \frac{1}{4} \partial_x^2 k_2 + u k_2 + \frac{1}{2} u_x \partial_x^{-1} k_2 \\
k_1 + v k_2 + \frac{1}{2} v_x \partial_x^{-1} k_2 \end{pmatrix}$. -/
noncomputable def recursionOp (u v : ℝ → ℝ) (k₁ k₂ k₂Int : ℝ → ℝ) :
    (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x ↦ (1 / 4 : ℝ) * deriv (deriv k₂) x + u x * k₂ x + (1 / 2 : ℝ) * deriv u x * k₂Int x,
   fun x ↦ k₁ x + v x * k₂ x + (1 / 2 : ℝ) * deriv v x * k₂Int x)

lemma recursionOp_def (u v k₁ k₂ k₂Int : ℝ → ℝ) :
    recursionOp u v k₁ k₂ k₂Int =
      (fun x ↦ (1 / 4 : ℝ) * deriv (deriv k₂) x + u x * k₂ x + (1 / 2 : ℝ) * deriv u x * k₂Int x,
       fun x ↦ k₁ x + v x * k₂ x + (1 / 2 : ℝ) * deriv v x * k₂Int x) := by
  rfl

@[simp, grind =]
lemma recursionOp_fst_apply (u v k₁ k₂ k₂Int : ℝ → ℝ) (x : ℝ) :
    (recursionOp u v k₁ k₂ k₂Int).1 x =
      (1 / 4 : ℝ) * deriv (deriv k₂) x + u x * k₂ x + (1 / 2 : ℝ) * deriv u x * k₂Int x := by
  rfl

@[simp, grind =]
lemma recursionOp_snd_apply (u v k₁ k₂ k₂Int : ℝ → ℝ) (x : ℝ) :
    (recursionOp u v k₁ k₂ k₂Int).2 x =
      k₁ x + v x * k₂ x + (1 / 2 : ℝ) * deriv v x * k₂Int x := by
  rfl

/-- Adjoint recursion operator $N^\dagger$ applied to `(\eta_1, \eta_2)` with antiderivative
witness `pairInt` ($\partial_x \mathrm{pairInt} = u_x \eta_1 + v_x \eta_2$):
$N^\dagger \begin{pmatrix} \eta_1 \\ \eta_2 \end{pmatrix} =
\begin{pmatrix} \eta_2 \\
\frac{1}{4}\partial_x^2 \eta_1 + u \eta_1 + v \eta_2
- \frac{1}{2}\partial_x^{-1}(u_x \eta_1 + v_x \eta_2) \end{pmatrix}$. -/
noncomputable def recursionAdjoint (u v : ℝ → ℝ) (η₁ η₂ pairInt : ℝ → ℝ) :
    (ℝ → ℝ) × (ℝ → ℝ) :=
  (η₂,
   fun x ↦ (1 / 4 : ℝ) * deriv (deriv η₁) x + u x * η₁ x + v x * η₂ x -
     (1 / 2 : ℝ) * pairInt x)

lemma recursionAdjoint_def (u v η₁ η₂ pairInt : ℝ → ℝ) :
    recursionAdjoint u v η₁ η₂ pairInt =
      (η₂,
       fun x ↦ (1 / 4 : ℝ) * deriv (deriv η₁) x + u x * η₁ x + v x * η₂ x -
         (1 / 2 : ℝ) * pairInt x) := by
  rfl

lemma recursionAdjoint_fst (u v η₁ η₂ pairInt : ℝ → ℝ) :
    (recursionAdjoint u v η₁ η₂ pairInt).1 = η₂ := by
  rfl

@[simp, grind =]
lemma recursionAdjoint_fst_apply (u v η₁ η₂ pairInt : ℝ → ℝ) (x : ℝ) :
    (recursionAdjoint u v η₁ η₂ pairInt).1 x = η₂ x := by
  rfl

@[simp, grind =]
lemma recursionAdjoint_snd_apply (u v η₁ η₂ pairInt : ℝ → ℝ) (x : ℝ) :
    (recursionAdjoint u v η₁ η₂ pairInt).2 x =
      (1 / 4 : ℝ) * deriv (deriv η₁) x + u x * η₁ x + v x * η₂ x - (1 / 2 : ℝ) * pairInt x := by
  rfl

private lemma pi0_snd_eq (v : ℝ → ℝ) (g : (ℝ → ℝ) × (ℝ → ℝ)) :
    (pi0 v g).2 = deriv g.1 := by
  rfl

/-- Operator factorization $N (\pi_0 \eta) = \pi_1 \eta$ using `η.1` as the canonical
antiderivative of $(\pi_0 \eta)_2 = \partial_x \eta_1$. -/
theorem recursionOp_pi0_eq_pi1 {u v : ℝ → ℝ} {η : (ℝ → ℝ) × (ℝ → ℝ)} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hη1 : DifferentiableAt ℝ η.1 x) :
    (recursionOp u v (pi0 v η).1 (pi0 v η).2 η.1).1 x = (pi1 u η).1 x ∧
      (recursionOp u v (pi0 v η).1 (pi0 v η).2 η.1).2 x = (pi1 u η).2 x := by
  constructor
  · rw [recursionOp_fst_apply, pi0_snd_eq, pi1_fst_eq_of_differentiableAt hu hη1]
  · rw [recursionOp_snd_apply, pi0_fst_eq_of_differentiableAt hv hη1, pi0_snd_apply,
      pi1_snd_apply]
    ring

/-- Adjoint intertwining identity $\pi_0 (N^\dagger \eta) = \pi_1 \eta$ whenever
$\partial_x \mathrm{pairInt}(x) = u'(x)\eta_1(x) + v'(x)\eta_2(x)$. -/
theorem pi0_recursionAdjoint_eq_pi1 {u v η₁ η₂ pairInt : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hη1 : DifferentiableAt ℝ η₁ x) (hη2 : DifferentiableAt ℝ η₂ x)
    (hd2η1 : DifferentiableAt ℝ (deriv (deriv η₁)) x)
    (hpair : HasDerivAt pairInt (deriv u x * η₁ x + deriv v x * η₂ x) x) :
    (pi0 v (recursionAdjoint u v η₁ η₂ pairInt)).1 x = (pi1 u (η₁, η₂)).1 x ∧
      (pi0 v (recursionAdjoint u v η₁ η₂ pairInt)).2 x = (pi1 u (η₁, η₂)).2 x := by
  constructor
  · have hpi0 := pi0_fst_eq_of_differentiableAt (g := recursionAdjoint u v η₁ η₂ pairInt) hv hη2
    have hsnd : HasDerivAt (recursionAdjoint u v η₁ η₂ pairInt).2
        ((1 / 4 : ℝ) * deriv (deriv (deriv η₁)) x +
          (deriv u x * η₁ x + u x * deriv η₁ x) +
          (deriv v x * η₂ x + v x * deriv η₂ x) -
          (1 / 2 : ℝ) * (deriv u x * η₁ x + deriv v x * η₂ x)) x := by
      have h1 : HasDerivAt (fun y ↦ (1 / 4 : ℝ) * deriv (deriv η₁) y)
          ((1 / 4 : ℝ) * deriv (deriv (deriv η₁)) x) x :=
        hd2η1.hasDerivAt.const_mul (1 / 4 : ℝ)
      have h2 : HasDerivAt (fun y ↦ u y * η₁ y) (deriv u x * η₁ x + u x * deriv η₁ x) x :=
        hasDerivAt_mul_fun hu.hasDerivAt hη1.hasDerivAt
      have h3 : HasDerivAt (fun y ↦ v y * η₂ y) (deriv v x * η₂ x + v x * deriv η₂ x) x :=
        hasDerivAt_mul_fun hv.hasDerivAt hη2.hasDerivAt
      have h4 : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * pairInt y)
          ((1 / 2 : ℝ) * (deriv u x * η₁ x + deriv v x * η₂ x)) x :=
        hpair.const_mul (1 / 2 : ℝ)
      exact hasDerivAt_sub_fun (hasDerivAt_add_fun (hasDerivAt_add_fun h1 h2) h3) h4
    rw [hpi0, recursionAdjoint_fst]
    change -(v x * deriv η₂ x + (1 / 2 : ℝ) * deriv v x * η₂ x) +
        deriv (recursionAdjoint u v η₁ η₂ pairInt).2 x = (pi1 u (η₁, η₂)).1 x
    rw [hsnd.deriv, pi1_fst_eq_of_differentiableAt hu hη1]
    ring
  · rw [pi0_snd_apply, recursionAdjoint_fst, pi1_snd_apply]

/-! ### 3. Hamiltonians, Variational One-Forms, Symmetries, and Master Symmetries -/

/-- Zeroth Hamiltonian density $\mathcal{H}_0 = 2u + \frac{1}{2} v^2$. -/
noncomputable def hamiltonianDensity0 (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * u x + (1 / 2 : ℝ) * v x ^ 2

/-- First Hamiltonian density $\mathcal{H}_1 = uv + \frac{1}{4} v^3$. -/
noncomputable def hamiltonianDensity1 (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x * v x + (1 / 4 : ℝ) * v x ^ 3

/-- Second Hamiltonian density
$\mathcal{H}_2 = -\frac{1}{8} v_x^2 + \frac{1}{2} u^2 + \frac{3}{4} u v^2 + \frac{5}{32} v^4$. -/
noncomputable def hamiltonianDensity2 (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(1 / 8 : ℝ) * deriv v x ^ 2 + (1 / 2 : ℝ) * u x ^ 2 +
    (3 / 4 : ℝ) * u x * v x ^ 2 + (5 / 32 : ℝ) * v x ^ 4

lemma hamiltonianDensity0_def (u v : ℝ → ℝ) (x : ℝ) :
    hamiltonianDensity0 u v x = 2 * u x + (1 / 2 : ℝ) * v x ^ 2 := by rfl

lemma hamiltonianDensity1_def (u v : ℝ → ℝ) (x : ℝ) :
    hamiltonianDensity1 u v x = u x * v x + (1 / 4 : ℝ) * v x ^ 3 := by rfl

lemma hamiltonianDensity2_def (u v : ℝ → ℝ) (x : ℝ) :
    hamiltonianDensity2 u v x =
      -(1 / 8 : ℝ) * deriv v x ^ 2 + (1 / 2 : ℝ) * u x ^ 2 +
        (3 / 4 : ℝ) * u x * v x ^ 2 + (5 / 32 : ℝ) * v x ^ 4 := by rfl

/-- Exact variational one-form $\gamma_0 = (2, v)^{\mathrm{T}}$. -/
def gamma0 (v : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun _ ↦ 2, v)

/-- Exact variational one-form $\gamma_1 = (v, u + \frac{3}{4} v^2)^{\mathrm{T}}$. -/
noncomputable def gamma1 (u v : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (v, fun x ↦ u x + (3 / 4 : ℝ) * v x ^ 2)

/-- Exact variational one-form
$\gamma_2 = (u + \frac{3}{4} v^2, \frac{1}{4} v_{xx} + \frac{3}{2} u v +
\frac{5}{8} v^3)^{\mathrm{T}}$. -/
noncomputable def gamma2 (u v : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x ↦ u x + (3 / 4 : ℝ) * v x ^ 2,
   fun x ↦ (1 / 4 : ℝ) * deriv (deriv v) x + (3 / 2 : ℝ) * u x * v x + (5 / 8 : ℝ) * v x ^ 3)

lemma gamma0_fst (v : ℝ → ℝ) : (gamma0 v).1 = fun _ ↦ 2 := by rfl
lemma gamma0_snd (v : ℝ → ℝ) : (gamma0 v).2 = v := by rfl
lemma gamma1_fst (u v : ℝ → ℝ) : (gamma1 u v).1 = v := by rfl

@[simp, grind =] lemma gamma0_fst_apply (v : ℝ → ℝ) (x : ℝ) : (gamma0 v).1 x = 2 := by rfl
@[simp, grind =] lemma gamma0_snd_apply (v : ℝ → ℝ) (x : ℝ) : (gamma0 v).2 x = v x := by rfl
@[simp, grind =] lemma gamma1_fst_apply (u v : ℝ → ℝ) (x : ℝ) : (gamma1 u v).1 x = v x := by rfl
@[simp, grind =]
lemma gamma1_snd_apply (u v : ℝ → ℝ) (x : ℝ) :
    (gamma1 u v).2 x = u x + (3 / 4 : ℝ) * v x ^ 2 := by rfl
@[simp, grind =]
lemma gamma2_fst_apply (u v : ℝ → ℝ) (x : ℝ) :
    (gamma2 u v).1 x = u x + (3 / 4 : ℝ) * v x ^ 2 := by rfl
@[simp, grind =]
lemma gamma2_snd_apply (u v : ℝ → ℝ) (x : ℝ) :
    (gamma2 u v).2 x =
      (1 / 4 : ℝ) * deriv (deriv v) x + (3 / 2 : ℝ) * u x * v x + (5 / 8 : ℝ) * v x ^ 3 := by rfl

/-- First commuting flow $\mathcal{K}_1 = (u_x, v_x)^{\mathrm{T}}$. -/
noncomputable def flowK1 (u v : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (deriv u, deriv v)

/-- Second commuting flow (the DWW vector field `(2.0)`)
$\mathcal{K}_2 = (\frac{1}{4} v_{xxx} + u v_x + \frac{1}{2} v u_x,
u_x + \frac{3}{2} v v_x)^{\mathrm{T}}$. -/
noncomputable def flowK2 (u v : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x ↦ (1 / 4 : ℝ) * deriv (deriv (deriv v)) x + u x * deriv v x +
    (1 / 2 : ℝ) * v x * deriv u x,
   fun x ↦ deriv u x + (3 / 2 : ℝ) * v x * deriv v x)

lemma flowK1_fst (u v : ℝ → ℝ) : (flowK1 u v).1 = deriv u := by rfl
lemma flowK1_snd (u v : ℝ → ℝ) : (flowK1 u v).2 = deriv v := by rfl

@[simp, grind =] lemma flowK1_fst_apply (u v : ℝ → ℝ) (x : ℝ) : (flowK1 u v).1 x = deriv u x := by
  rfl
@[simp, grind =] lemma flowK1_snd_apply (u v : ℝ → ℝ) (x : ℝ) : (flowK1 u v).2 x = deriv v x := by
  rfl
@[simp, grind =]
lemma flowK2_fst_apply (u v : ℝ → ℝ) (x : ℝ) :
    (flowK2 u v).1 x =
      (1 / 4 : ℝ) * deriv (deriv (deriv v)) x + u x * deriv v x +
        (1 / 2 : ℝ) * v x * deriv u x := by rfl
@[simp, grind =]
lemma flowK2_snd_apply (u v : ℝ → ℝ) (x : ℝ) :
    (flowK2 u v).2 x = deriv u x + (3 / 2 : ℝ) * v x * deriv v x := by rfl

/-- Master-symmetry seed one-form $\zeta = (2x, xv)^{\mathrm{T}}$. -/
def seedZeta (v : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x ↦ 2 * x, fun x ↦ x * v x)

/-- First local master symmetry $\sigma_{-1} = (-v, 2)^{\mathrm{T}}$. -/
def sigmaNegOne (v : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x ↦ -v x, fun _ ↦ 2)

/-- Scaling local master symmetry $\sigma_0 = (2u + x u_x, v + x v_x)^{\mathrm{T}}$. -/
noncomputable def sigmaZero (u v : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x ↦ 2 * u x + x * deriv u x, fun x ↦ v x + x * deriv v x)

/-- Third local master symmetry $\sigma_1$:
$\sigma_1 = \begin{pmatrix}
\frac{3}{4} v_{xx} + \frac{1}{4} x v_{xxx} + u v + x u v_x + \frac{1}{2} x v u_x \\
x u_x + \frac{3}{2} x v v_x + v^2 + 2u \end{pmatrix}$. -/
noncomputable def sigmaOne (u v : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x ↦ (3 / 4 : ℝ) * deriv (deriv v) x + (1 / 4 : ℝ) * x * deriv (deriv (deriv v)) x +
    u x * v x + x * u x * deriv v x + (1 / 2 : ℝ) * x * v x * deriv u x,
   fun x ↦ x * deriv u x + (3 / 2 : ℝ) * x * v x * deriv v x + v x ^ 2 + 2 * u x)

lemma seedZeta_fst (v : ℝ → ℝ) : (seedZeta v).1 = fun x ↦ 2 * x := by rfl
lemma seedZeta_snd (v : ℝ → ℝ) : (seedZeta v).2 = fun x ↦ x * v x := by rfl
lemma sigmaNegOne_snd (v : ℝ → ℝ) : (sigmaNegOne v).2 = fun _ ↦ 2 := by rfl
lemma sigmaZero_snd (u v : ℝ → ℝ) : (sigmaZero u v).2 = fun x ↦ v x + x * deriv v x := by rfl

@[simp, grind =] lemma seedZeta_fst_apply (v : ℝ → ℝ) (x : ℝ) : (seedZeta v).1 x = 2 * x := by rfl
@[simp, grind =] lemma seedZeta_snd_apply (v : ℝ → ℝ) (x : ℝ) : (seedZeta v).2 x = x * v x := by
  rfl
@[simp, grind =] lemma sigmaNegOne_fst_apply (v : ℝ → ℝ) (x : ℝ) : (sigmaNegOne v).1 x = -v x := by
  rfl
@[simp, grind =] lemma sigmaNegOne_snd_apply (v : ℝ → ℝ) (x : ℝ) : (sigmaNegOne v).2 x = 2 := by
  rfl
@[simp, grind =]
lemma sigmaZero_fst_apply (u v : ℝ → ℝ) (x : ℝ) :
    (sigmaZero u v).1 x = 2 * u x + x * deriv u x := by rfl
@[simp, grind =]
lemma sigmaZero_snd_apply (u v : ℝ → ℝ) (x : ℝ) :
    (sigmaZero u v).2 x = v x + x * deriv v x := by rfl
@[simp, grind =]
lemma sigmaOne_fst_apply (u v : ℝ → ℝ) (x : ℝ) :
    (sigmaOne u v).1 x =
      (3 / 4 : ℝ) * deriv (deriv v) x + (1 / 4 : ℝ) * x * deriv (deriv (deriv v)) x +
        u x * v x + x * u x * deriv v x + (1 / 2 : ℝ) * x * v x * deriv u x := by rfl
@[simp, grind =]
lemma sigmaOne_snd_apply (u v : ℝ → ℝ) (x : ℝ) :
    (sigmaOne u v).2 x =
      x * deriv u x + (3 / 2 : ℝ) * x * v x * deriv v x + v x ^ 2 + 2 * u x := by rfl

/-! ### 4. Tri-Hamiltonian, Recursion, and Master-Symmetry Identities -/

/-- $\gamma_0$ is a Casimir of $\pi_0$: $\pi_0 \gamma_0 = 0$. -/
theorem pi0_gamma0_eq_zero {v : ℝ → ℝ} {x : ℝ} (hv : DifferentiableAt ℝ v x) :
    (pi0 v (gamma0 v)).1 x = 0 ∧ (pi0 v (gamma0 v)).2 x = 0 := by
  have h1 : DifferentiableAt ℝ (gamma0 v).1 x := by
    rw [gamma0_fst]; exact differentiableAt_const 2
  rw [pi0_fst_eq_of_differentiableAt hv h1, pi0_snd_apply, gamma0_fst, gamma0_snd,
    deriv_const x (2 : ℝ)]
  exact ⟨by dsimp only; ring, rfl⟩

/-- Bi-Hamiltonian realization of $\mathcal{K}_1$: $\pi_0 \gamma_1 = \mathcal{K}_1$. -/
theorem pi0_gamma1_eq_flowK1 {u v : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    (pi0 v (gamma1 u v)).1 x = (flowK1 u v).1 x ∧
      (pi0 v (gamma1 u v)).2 x = (flowK1 u v).2 x := by
  have h1 : DifferentiableAt ℝ (gamma1 u v).1 x := by
    rw [gamma1_fst]; exact hv
  rw [pi0_fst_eq_of_differentiableAt hv h1, pi0_snd_apply, flowK1_fst_apply, flowK1_snd_apply]
  have hd2 : HasDerivAt (gamma1 u v).2 (deriv u x + (3 / 2 : ℝ) * v x * deriv v x) x :=
    (hasDerivAt_add_fun hu.hasDerivAt
      ((hasDerivAt_sq_fun hv.hasDerivAt).const_mul (3 / 4 : ℝ))).congr_deriv (by ring)
  rw [hd2.deriv, gamma1_fst]
  exact ⟨by ring, rfl⟩

/-- Second Hamiltonian realization of $\mathcal{K}_1$: $\pi_1 \gamma_0 = \mathcal{K}_1$. -/
theorem pi1_gamma0_eq_flowK1 {u v : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) :
    (pi1 u (gamma0 v)).1 x = (flowK1 u v).1 x ∧
      (pi1 u (gamma0 v)).2 x = (flowK1 u v).2 x := by
  have h1 : DifferentiableAt ℝ (gamma0 v).1 x := by
    rw [gamma0_fst]; exact differentiableAt_const 2
  rw [pi1_fst_eq_of_differentiableAt hu h1, pi1_snd_apply, flowK1_fst_apply, flowK1_snd_apply,
    gamma0_fst, gamma0_snd]
  have h01 : deriv (fun _ : ℝ ↦ (2 : ℝ)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ deriv_const y 2
  have h02 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ deriv_const y 0
  rw [h01, h02, deriv_const]
  exact ⟨by ring, rfl⟩

/-- First Hamiltonian realization of $\mathcal{K}_2$: $\pi_0 \gamma_2 = \mathcal{K}_2$. -/
theorem pi0_gamma2_eq_flowK2 {u v : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hd2v : DifferentiableAt ℝ (deriv (deriv v)) x) :
    (pi0 v (gamma2 u v)).1 x = (flowK2 u v).1 x ∧
      (pi0 v (gamma2 u v)).2 x = (flowK2 u v).2 x := by
  have h1 : DifferentiableAt ℝ (gamma2 u v).1 x := by
    change DifferentiableAt ℝ (fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2) x
    exact hu.fun_add ((hv.pow 2).const_mul (3 / 4 : ℝ))
  have hd1 : HasDerivAt (gamma2 u v).1 (deriv u x + (3 / 2 : ℝ) * v x * deriv v x) x :=
    (hasDerivAt_add_fun hu.hasDerivAt
      ((hasDerivAt_sq_fun hv.hasDerivAt).const_mul (3 / 4 : ℝ))).congr_deriv (by ring)
  have hd2 : HasDerivAt (gamma2 u v).2
      ((1 / 4 : ℝ) * deriv (deriv (deriv v)) x +
        (3 / 2 : ℝ) * (deriv u x * v x + u x * deriv v x) +
        (15 / 8 : ℝ) * v x ^ 2 * deriv v x) x := by
    have ha := hd2v.hasDerivAt.const_mul (1 / 4 : ℝ)
    have hb := (hu.hasDerivAt.const_mul (3 / 2 : ℝ)).fun_mul hv.hasDerivAt
    have hc := (hasDerivAt_cube_fun hv.hasDerivAt).const_mul (5 / 8 : ℝ)
    exact (hasDerivAt_add_fun (hasDerivAt_add_fun ha hb) hc).congr_deriv (by ring)
  rw [pi0_fst_eq_of_differentiableAt hv h1, pi0_snd_apply, hd1.deriv, hd2.deriv,
    gamma2_fst_apply, flowK2_fst_apply, flowK2_snd_apply]
  exact ⟨by ring, rfl⟩

/-- Second Hamiltonian realization of $\mathcal{K}_2$: $\pi_1 \gamma_1 = \mathcal{K}_2$. -/
theorem pi1_gamma1_eq_flowK2 {u v : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    (pi1 u (gamma1 u v)).1 x = (flowK2 u v).1 x ∧
      (pi1 u (gamma1 u v)).2 x = (flowK2 u v).2 x := by
  have h1 : DifferentiableAt ℝ (gamma1 u v).1 x := by
    rw [gamma1_fst]; exact hv
  have hd2 : HasDerivAt (gamma1 u v).2 (deriv u x + (3 / 2 : ℝ) * v x * deriv v x) x :=
    (hasDerivAt_add_fun hu.hasDerivAt
      ((hasDerivAt_sq_fun hv.hasDerivAt).const_mul (3 / 4 : ℝ))).congr_deriv (by ring)
  rw [pi1_fst_eq_of_differentiableAt hu h1, pi1_snd_apply, hd2.deriv, gamma1_fst,
    flowK2_fst_apply, flowK2_snd_apply]
  exact ⟨by ring, rfl⟩

/-- Third Hamiltonian realization of $\mathcal{K}_2$: $\pi_2 \gamma_0 = \mathcal{K}_2$. -/
theorem pi2_gamma0_eq_flowK2 {u v : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    (pi2 u v (gamma0 v)).1 x = (flowK2 u v).1 x ∧
      (pi2 u v (gamma0 v)).2 x = (flowK2 u v).2 x := by
  have h1 : DifferentiableAt ℝ (gamma0 v).1 x := by
    rw [gamma0_fst]; exact differentiableAt_const 2
  have h2 : DifferentiableAt ℝ (gamma0 v).2 x := by
    rw [gamma0_snd]; exact hv
  rw [pi2_fst_eq_of_differentiableAt hu h2, pi2_snd_eq_of_differentiableAt hu hv h1 h2,
    gamma0_fst, gamma0_snd, flowK2_fst_apply, flowK2_snd_apply]
  have h01 : deriv (fun _ : ℝ ↦ (2 : ℝ)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ deriv_const y 2
  have h02 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ deriv_const y 0
  rw [h01, h02, deriv_const]
  exact ⟨by ring, by ring⟩

/-- Recursion action on the translation flow: $N \mathcal{K}_1 = \mathcal{K}_2$ with canonical
antiderivative $v$ of $v_x$. -/
theorem recursionOp_flowK1_eq_flowK2 (u v : ℝ → ℝ) (x : ℝ) :
    (recursionOp u v (flowK1 u v).1 (flowK1 u v).2 v).1 x = (flowK2 u v).1 x ∧
      (recursionOp u v (flowK1 u v).1 (flowK1 u v).2 v).2 x = (flowK2 u v).2 x := by
  rw [recursionOp_fst_apply, recursionOp_snd_apply, flowK1_fst, flowK1_snd,
    flowK2_fst_apply, flowK2_snd_apply]
  exact ⟨by ring, by ring⟩

/-- Adjoint recursion action on $\gamma_0$: $N^\dagger \gamma_0 = \gamma_1$ using
$\mathcal{H}_0 = 2u + \frac{1}{2} v^2$ as the canonical antiderivative. -/
theorem recursionAdjoint_gamma0_eq_gamma1 (u v : ℝ → ℝ) (x : ℝ) :
    (recursionAdjoint u v (gamma0 v).1 (gamma0 v).2 (hamiltonianDensity0 u v)).1 x =
        (gamma1 u v).1 x ∧
      (recursionAdjoint u v (gamma0 v).1 (gamma0 v).2 (hamiltonianDensity0 u v)).2 x =
        (gamma1 u v).2 x := by
  rw [recursionAdjoint_fst_apply, recursionAdjoint_snd_apply, gamma0_fst, gamma0_snd,
    gamma1_fst_apply, gamma1_snd_apply, hamiltonianDensity0_def]
  have h20 : deriv (deriv fun _ : ℝ ↦ (2 : ℝ)) x = 0 := by
    rw [show deriv (fun _ : ℝ ↦ (2 : ℝ)) = fun _ ↦ 0 from funext fun y ↦ deriv_const y 2,
      deriv_const]
  rw [h20]
  exact ⟨rfl, by ring⟩

/-- Adjoint recursion action on $\gamma_1$: $N^\dagger \gamma_1 = \gamma_2$ using
$\mathcal{H}_1 = uv + \frac{1}{4} v^3$ as the canonical antiderivative. -/
theorem recursionAdjoint_gamma1_eq_gamma2 (u v : ℝ → ℝ) (x : ℝ) :
    (recursionAdjoint u v (gamma1 u v).1 (gamma1 u v).2 (hamiltonianDensity1 u v)).1 x =
        (gamma2 u v).1 x ∧
      (recursionAdjoint u v (gamma1 u v).1 (gamma1 u v).2 (hamiltonianDensity1 u v)).2 x =
        (gamma2 u v).2 x := by
  rw [recursionAdjoint_fst_apply, recursionAdjoint_snd_apply, gamma1_fst, gamma1_snd_apply,
    gamma2_fst_apply, gamma2_snd_apply, hamiltonianDensity1_def]
  exact ⟨rfl, by ring⟩

/-- Seed generation of $\sigma_{-1}$: $\pi_0 \zeta = \sigma_{-1}$. -/
theorem pi0_seedZeta_eq_sigmaNegOne {v : ℝ → ℝ} {x : ℝ} (hv : DifferentiableAt ℝ v x) :
    (pi0 v (seedZeta v)).1 x = (sigmaNegOne v).1 x ∧
      (pi0 v (seedZeta v)).2 x = (sigmaNegOne v).2 x := by
  have h1 : DifferentiableAt ℝ (seedZeta v).1 x := by
    rw [seedZeta_fst]; exact differentiableAt_id.const_mul 2
  have hd1 : HasDerivAt (seedZeta v).1 2 x :=
    ((hasDerivAt_id x).const_mul (2 : ℝ)).congr_deriv (mul_one 2)
  have hd2 : HasDerivAt (seedZeta v).2 (v x + x * deriv v x) x :=
    hasDerivAt_id_mul hv.hasDerivAt
  rw [pi0_fst_eq_of_differentiableAt hv h1, pi0_snd_apply, hd1.deriv, hd2.deriv,
    seedZeta_fst_apply, sigmaNegOne_fst_apply, sigmaNegOne_snd_apply]
  exact ⟨by ring, rfl⟩

/-- Seed generation of $\sigma_0$: $\pi_1 \zeta = \sigma_0$. -/
theorem pi1_seedZeta_eq_sigmaZero {u v : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    (pi1 u (seedZeta v)).1 x = (sigmaZero u v).1 x ∧
      (pi1 u (seedZeta v)).2 x = (sigmaZero u v).2 x := by
  have h1 : DifferentiableAt ℝ (seedZeta v).1 x := by
    rw [seedZeta_fst]; exact differentiableAt_id.const_mul 2
  have hd1 : HasDerivAt (seedZeta v).1 2 x :=
    ((hasDerivAt_id x).const_mul (2 : ℝ)).congr_deriv (mul_one 2)
  have hd2 : HasDerivAt (seedZeta v).2 (v x + x * deriv v x) x :=
    hasDerivAt_id_mul hv.hasDerivAt
  have hd31 : deriv (deriv (deriv (seedZeta v).1)) x = 0 := by
    have h1' : deriv (seedZeta v).1 = fun _ ↦ (2 : ℝ) := by
      rw [seedZeta_fst]
      ext y
      exact ((hasDerivAt_id y).const_mul (2 : ℝ)).congr_deriv (mul_one 2) |>.deriv
    rw [h1', show deriv (fun _ : ℝ ↦ (2 : ℝ)) = fun _ ↦ 0 from funext fun y ↦ deriv_const y 2,
      deriv_const]
  rw [pi1_fst_eq_of_differentiableAt hu h1, pi1_snd_apply, hd31, hd1.deriv, hd2.deriv,
    seedZeta_fst_apply, sigmaZero_fst_apply, sigmaZero_snd_apply]
  exact ⟨by ring, rfl⟩

private lemma deriv_mul_id_eq {v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hv : ContDiffOn ℝ 3 v s) {y : ℝ} (hy : y ∈ s) :
    deriv (fun z ↦ z * v z) y = v y + y * deriv v y := by
  have hvy : DifferentiableAt ℝ v y :=
    ((hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hs.mem_nhds hy)).differentiableAt one_ne_zero
  exact (hasDerivAt_id_mul hvy.hasDerivAt).deriv

private lemma deriv2_mul_id_eq {v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hv : ContDiffOn ℝ 3 v s) {y : ℝ} (hy : y ∈ s) :
    deriv (deriv (fun z ↦ z * v z)) y = 2 * deriv v y + y * deriv (deriv v) y := by
  have hvy : DifferentiableAt ℝ v y :=
    ((hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hs.mem_nhds hy)).differentiableAt one_ne_zero
  have hdvy : DifferentiableAt ℝ (deriv v) y :=
    (((hv.deriv_of_isOpen (m := 2) hs (by norm_num)).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hs.mem_nhds hy)).differentiableAt one_ne_zero
  have heq : deriv (fun z ↦ z * v z) =ᶠ[𝓝 y] fun z ↦ v z + z * deriv v z := by
    filter_upwards [hs.mem_nhds hy] with z hz
    exact deriv_mul_id_eq hs hv hz
  have hd : HasDerivAt (fun z ↦ v z + z * deriv v z)
      (deriv v y + (deriv v y + y * deriv (deriv v) y)) y :=
    hasDerivAt_add_fun hvy.hasDerivAt (hasDerivAt_id_mul hdvy.hasDerivAt)
  rw [(hd.congr_of_eventuallyEq heq).deriv]
  ring

private lemma deriv3_mul_id_eq {v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hv : ContDiffOn ℝ 3 v s) {x : ℝ} (hx : x ∈ s) :
    deriv (deriv (deriv (fun z ↦ z * v z))) x =
      3 * deriv (deriv v) x + x * deriv (deriv (deriv v)) x := by
  have hdv : DifferentiableAt ℝ (deriv v) x :=
    (((hv.deriv_of_isOpen (m := 2) hs (by norm_num)).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hd2v : DifferentiableAt ℝ (deriv (deriv v)) x :=
    (((hv.deriv_of_isOpen (m := 2) hs (by norm_num)).deriv_of_isOpen (m := 1) hs
      (by norm_num)).contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have heq : deriv (deriv (fun z ↦ z * v z)) =ᶠ[𝓝 x]
      fun z ↦ 2 * deriv v z + z * deriv (deriv v) z := by
    filter_upwards [hs.mem_nhds hx] with z hz
    exact deriv2_mul_id_eq hs hv hz
  have hd : HasDerivAt (fun z ↦ 2 * deriv v z + z * deriv (deriv v) z)
      (2 * deriv (deriv v) x + (deriv (deriv v) x + x * deriv (deriv (deriv v)) x)) x :=
    hasDerivAt_add_fun (hdv.hasDerivAt.const_mul 2) (hasDerivAt_id_mul hd2v.hasDerivAt)
  rw [(hd.congr_of_eventuallyEq heq).deriv]
  ring

/-- Seed generation of $\sigma_1$: $\pi_2 \zeta = \sigma_1$ on an open set `s` where $v \in C^3(s)$
and $u$ is differentiable at `x ∈ s`. -/
theorem pi2_seedZeta_eq_sigmaOne {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hv : ContDiffOn ℝ 3 v s) {x : ℝ} (hx : x ∈ s) (hu : DifferentiableAt ℝ u x) :
    (pi2 u v (seedZeta v)).1 x = (sigmaOne u v).1 x ∧
      (pi2 u v (seedZeta v)).2 x = (sigmaOne u v).2 x := by
  have hv0 : DifferentiableAt ℝ v x :=
    ((hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have h1 : DifferentiableAt ℝ (seedZeta v).1 x := by
    rw [seedZeta_fst]; exact differentiableAt_id.const_mul 2
  have h2 : DifferentiableAt ℝ (seedZeta v).2 x := by
    rw [seedZeta_snd]; exact differentiableAt_id.mul hv0
  have hd1 : HasDerivAt (seedZeta v).1 2 x :=
    ((hasDerivAt_id x).const_mul (2 : ℝ)).congr_deriv (mul_one 2)
  have hd31 : deriv (deriv (deriv (seedZeta v).1)) x = 0 := by
    have h1' : deriv (seedZeta v).1 = fun _ ↦ (2 : ℝ) := by
      rw [seedZeta_fst]
      ext y
      exact ((hasDerivAt_id y).const_mul (2 : ℝ)).congr_deriv (mul_one 2) |>.deriv
    rw [h1', show deriv (fun _ : ℝ ↦ (2 : ℝ)) = fun _ ↦ 0 from funext fun y ↦ deriv_const y 2,
      deriv_const]
  rw [pi2_fst_eq_of_differentiableAt hu h2, pi2_snd_eq_of_differentiableAt hu hv0 h1 h2,
    hd1.deriv, hd31, seedZeta_snd, deriv3_mul_id_eq hs hv hx, deriv_mul_id_eq hs hv hx,
    seedZeta_fst_apply, sigmaOne_fst_apply, sigmaOne_snd_apply]
  exact ⟨by ring, by ring⟩

/-- Recursion step for master symmetries: $N \sigma_{-1} = \sigma_0$ with antiderivative
$2x$ of $(\sigma_{-1})_2 = 2$. -/
theorem recursionOp_sigmaNegOne_eq_sigmaZero (u v : ℝ → ℝ) (x : ℝ) :
    (recursionOp u v (sigmaNegOne v).1 (sigmaNegOne v).2 (fun y ↦ 2 * y)).1 x =
        (sigmaZero u v).1 x ∧
      (recursionOp u v (sigmaNegOne v).1 (sigmaNegOne v).2 (fun y ↦ 2 * y)).2 x =
        (sigmaZero u v).2 x := by
  rw [recursionOp_fst_apply, recursionOp_snd_apply, sigmaNegOne_fst_apply, sigmaNegOne_snd,
    sigmaZero_fst_apply, sigmaZero_snd_apply]
  have h20 : deriv (deriv fun _ : ℝ ↦ (2 : ℝ)) x = 0 := by
    rw [show deriv (fun _ : ℝ ↦ (2 : ℝ)) = fun _ ↦ 0 from funext fun y ↦ deriv_const y 2,
      deriv_const]
  rw [h20]
  exact ⟨by ring, by ring⟩

/-- Recursion step for master symmetries: $N \sigma_0 = \sigma_1$ on an open set `s` where
$v \in C^3(s)$, using $xv$ as the antiderivative of $(\sigma_0)_2 = v + xv_x$. -/
theorem recursionOp_sigmaZero_eq_sigmaOne {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hv : ContDiffOn ℝ 3 v s) {x : ℝ} (hx : x ∈ s) :
    (recursionOp u v (sigmaZero u v).1 (sigmaZero u v).2 (fun y ↦ y * v y)).1 x =
        (sigmaOne u v).1 x ∧
      (recursionOp u v (sigmaZero u v).1 (sigmaZero u v).2 (fun y ↦ y * v y)).2 x =
        (sigmaOne u v).2 x := by
  have heq : (sigmaZero u v).2 =ᶠ[𝓝 x] deriv (fun z ↦ z * v z) := by
    filter_upwards [hs.mem_nhds hx] with z hz
    rw [sigmaZero_snd_apply, deriv_mul_id_eq hs hv hz]
  have hd2 : deriv (deriv (sigmaZero u v).2) x =
      3 * deriv (deriv v) x + x * deriv (deriv (deriv v)) x := by
    have h1 : deriv (sigmaZero u v).2 =ᶠ[𝓝 x] deriv (deriv (fun z ↦ z * v z)) := heq.deriv
    rw [h1.deriv_eq, deriv3_mul_id_eq hs hv hx]
  rw [recursionOp_fst_apply, recursionOp_snd_apply, hd2, sigmaZero_fst_apply, sigmaZero_snd_apply,
    sigmaOne_fst_apply, sigmaOne_snd_apply]
  exact ⟨by ring, by ring⟩

end Papers.arxiv_2106_07388

end
