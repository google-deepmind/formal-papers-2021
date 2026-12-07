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
public import Papers.arxiv_2106_07388.Hierarchy

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Variational Derivatives and Virasoro (Hereditary) Algebra of the DWW Hierarchy

Formalization of the variational derivative identities $\gamma_n = d\mathcal{H}_n$ ($n = 0, 1, 2$)
and the Virasoro (hereditary) Lie bracket relations among the commuting symmetries
$\mathcal{K}_1, \mathcal{K}_2$ and the three local master symmetries
$\sigma_{-1}, \sigma_0, \sigma_1$ of the Dispersive Water Wave (DWW) hierarchy
(`arXiv:2106.07388v2`, lines 177–256 of `main.tex`).

## Main declarations

- `Papers.arxiv_2106_07388.fieldDirectionalDeriv`,
  `Papers.arxiv_2106_07388.fieldLieBracket`
- Variational derivative identities:
  `Papers.arxiv_2106_07388.variationalDeriv_hamiltonianDensity0`,
  `Papers.arxiv_2106_07388.variationalDeriv_hamiltonianDensity1`,
  `Papers.arxiv_2106_07388.variationalDeriv_hamiltonianDensity2`
- Virasoro Lie bracket algebra on
  $\{\mathcal{K}_1, \mathcal{K}_2, \sigma_{-1}, \sigma_0, \sigma_1\}$:
  `Papers.arxiv_2106_07388.fieldLieBracket_flowK1_flowK2`,
  `Papers.arxiv_2106_07388.fieldLieBracket_sigmaNegOne_flowK1`,
  `Papers.arxiv_2106_07388.fieldLieBracket_sigmaZero_flowK1`,
  `Papers.arxiv_2106_07388.fieldLieBracket_sigmaOne_flowK1`,
  `Papers.arxiv_2106_07388.fieldLieBracket_sigmaNegOne_flowK2`,
  `Papers.arxiv_2106_07388.fieldLieBracket_sigmaZero_flowK2`,
  `Papers.arxiv_2106_07388.fieldLieBracket_sigmaNegOne_sigmaZero`,
  `Papers.arxiv_2106_07388.fieldLieBracket_sigmaNegOne_sigmaOne`,
  `Papers.arxiv_2106_07388.fieldLieBracket_sigmaZero_sigmaOne`

## Source correspondence

- `main.tex`, variational relations
  $\gamma_n = d\mathcal{H}_n$ and Virasoro Lie bracket equations
  $[\mathcal{K}_m, \mathcal{K}_n] = 0$, $[\sigma_m, \mathcal{K}_n] = n \mathcal{K}_{n+m}$,
  $[\sigma_m, \sigma_n] = (n - m)\sigma_{n+m}$ (lines 177–256 of `arXiv:2106.07388v2`).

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

private lemma hasDerivAt_sq_fun {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ f y ^ 2) (2 * f x * f') x :=
  (hf.pow 2).congr_deriv (by norm_num)

private lemma hasDerivAt_cube_fun {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ f y ^ 3) (3 * f x ^ 2 * f') x :=
  (hf.pow 3).congr_deriv (by norm_num)

private lemma hasDerivAt_four_fun {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ f y ^ 4) (4 * f x ^ 3 * f') x :=
  (hf.pow 4).congr_deriv (by norm_num)

private lemma hasDerivAt_var_const (a φ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ a + ε * φ) φ 0 := by
  have h := (hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id (0 : ℝ)).mul_const φ)
  exact h.congr_deriv (by ring)

private lemma deriv_add_smul_fun {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 1 f s) (hg : ContDiffOn ℝ 1 g s) {x : ℝ} (hx : x ∈ s) (ε : ℝ) :
    deriv (fun y ↦ f y + ε * g y) x = deriv f x + ε * deriv g x := by
  have hfx : DifferentiableAt ℝ f x := (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hgx : DifferentiableAt ℝ g x := (hg.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  exact (hasDerivAt_add_fun hfx.hasDerivAt (hgx.hasDerivAt.const_mul ε)).deriv

private lemma deriv2_add_smul_fun {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s) (hg : ContDiffOn ℝ 2 g s) {x : ℝ} (hx : x ∈ s) (ε : ℝ) :
    deriv (deriv (fun y ↦ f y + ε * g y)) x = deriv (deriv f) x + ε * deriv (deriv g) x := by
  have hf1 : ContDiffOn ℝ 1 f s := hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hg1 : ContDiffOn ℝ 1 g s := hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hdf : DifferentiableAt ℝ (deriv f) x :=
    ((hf.deriv_of_isOpen (m := 1) hs (by norm_num)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hdg : DifferentiableAt ℝ (deriv g) x :=
    ((hg.deriv_of_isOpen (m := 1) hs (by norm_num)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have heq : deriv (fun y ↦ f y + ε * g y) =ᶠ[𝓝 x] fun y ↦ deriv f y + ε * deriv g y := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact deriv_add_smul_fun hs hf1 hg1 hy ε
  exact ((hasDerivAt_add_fun hdf.hasDerivAt (hdg.hasDerivAt.const_mul ε)).congr_of_eventuallyEq
    heq).deriv

private lemma deriv3_add_smul_fun {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 3 f s) (hg : ContDiffOn ℝ 3 g s) {x : ℝ} (hx : x ∈ s) (ε : ℝ) :
    deriv (deriv (deriv (fun y ↦ f y + ε * g y))) x =
      deriv (deriv (deriv f)) x + ε * deriv (deriv (deriv g)) x := by
  have hf2 : ContDiffOn ℝ 2 f s := hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hg2 : ContDiffOn ℝ 2 g s := hg.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hd2f : DifferentiableAt ℝ (deriv (deriv f)) x :=
    (((hf.deriv_of_isOpen (m := 2) hs (by norm_num)).deriv_of_isOpen (m := 1) hs
      (by norm_num)).contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hd2g : DifferentiableAt ℝ (deriv (deriv g)) x :=
    (((hg.deriv_of_isOpen (m := 2) hs (by norm_num)).deriv_of_isOpen (m := 1) hs
      (by norm_num)).contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have heq : deriv (deriv (fun y ↦ f y + ε * g y)) =ᶠ[𝓝 x]
      fun y ↦ deriv (deriv f) y + ε * deriv (deriv g) y := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact deriv2_add_smul_fun hs hf2 hg2 hy ε
  exact ((hasDerivAt_add_fun hd2f.hasDerivAt (hd2g.hasDerivAt.const_mul ε)).congr_of_eventuallyEq
    heq).deriv

/-! ### 1. Variational Derivative Relations $\gamma_n = d \mathcal{H}_n$ -/

/-- Directional (Gâteaux) first variation of the zeroth Hamiltonian density $\mathcal{H}_0$
matches the exact one-form $\gamma_0 = (2, v)^{\mathrm{T}}$. -/
theorem variationalDeriv_hamiltonianDensity0 (u v φ ψ : ℝ → ℝ) (x : ℝ) :
    deriv (fun ε : ℝ ↦ hamiltonianDensity0 (fun y ↦ u y + ε * φ y) (fun y ↦ v y + ε * ψ y) x) 0 =
      (gamma0 v).1 x * φ x + (gamma0 v).2 x * ψ x := by
  have heq :
      (fun ε : ℝ ↦ hamiltonianDensity0 (fun y ↦ u y + ε * φ y) (fun y ↦ v y + ε * ψ y) x) =
        fun ε : ℝ ↦ 2 * (u x + ε * φ x) + (1 / 2 : ℝ) * (v x + ε * ψ x) ^ 2 := by
    ext ε; rw [hamiltonianDensity0_def]
  have hu : HasDerivAt (fun ε : ℝ ↦ u x + ε * φ x) (φ x) 0 := hasDerivAt_var_const (u x) (φ x)
  have hv : HasDerivAt (fun ε : ℝ ↦ v x + ε * ψ x) (ψ x) 0 := hasDerivAt_var_const (v x) (ψ x)
  have hd : HasDerivAt
      (fun ε : ℝ ↦ 2 * (u x + ε * φ x) + (1 / 2 : ℝ) * (v x + ε * ψ x) ^ 2)
      ((gamma0 v).1 x * φ x + (gamma0 v).2 x * ψ x) 0 := by
    refine (hasDerivAt_add_fun (hu.const_mul 2)
      ((hasDerivAt_sq_fun hv).const_mul (1 / 2 : ℝ))).congr_deriv ?_
    rw [gamma0_fst_apply, gamma0_snd_apply]
    ring
  rw [heq, hd.deriv]

/-- Directional (Gâteaux) first variation of the first Hamiltonian density $\mathcal{H}_1$
matches the exact one-form $\gamma_1 = (v, u + \frac{3}{4} v^2)^{\mathrm{T}}$. -/
theorem variationalDeriv_hamiltonianDensity1 (u v φ ψ : ℝ → ℝ) (x : ℝ) :
    deriv (fun ε : ℝ ↦ hamiltonianDensity1 (fun y ↦ u y + ε * φ y) (fun y ↦ v y + ε * ψ y) x) 0 =
      (gamma1 u v).1 x * φ x + (gamma1 u v).2 x * ψ x := by
  have heq :
      (fun ε : ℝ ↦ hamiltonianDensity1 (fun y ↦ u y + ε * φ y) (fun y ↦ v y + ε * ψ y) x) =
        fun ε : ℝ ↦ (u x + ε * φ x) * (v x + ε * ψ x) + (1 / 4 : ℝ) * (v x + ε * ψ x) ^ 3 := by
    ext ε; rw [hamiltonianDensity1_def]
  have hu : HasDerivAt (fun ε : ℝ ↦ u x + ε * φ x) (φ x) 0 := hasDerivAt_var_const (u x) (φ x)
  have hv : HasDerivAt (fun ε : ℝ ↦ v x + ε * ψ x) (ψ x) 0 := hasDerivAt_var_const (v x) (ψ x)
  have hd : HasDerivAt
      (fun ε : ℝ ↦ (u x + ε * φ x) * (v x + ε * ψ x) + (1 / 4 : ℝ) * (v x + ε * ψ x) ^ 3)
      ((gamma1 u v).1 x * φ x + (gamma1 u v).2 x * ψ x) 0 := by
    refine (hasDerivAt_add_fun (hasDerivAt_mul_fun hu hv)
      ((hasDerivAt_cube_fun hv).const_mul (1 / 4 : ℝ))).congr_deriv ?_
    rw [gamma1_fst_apply, gamma1_snd_apply]
    ring
  rw [heq, hd.deriv]

/-- Directional (Gâteaux) first variation of the second Hamiltonian density $\mathcal{H}_2$
equals the Euler–Lagrange pairing against $\gamma_2$ up to the total spatial derivative
$\partial_x(-\frac{1}{4} v_x \psi)$ on an open set `s` where $v \in C^2(s)$ and
$\psi \in C^1(s)$. -/
theorem variationalDeriv_hamiltonianDensity2 {u v φ ψ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hv : ContDiffOn ℝ 2 v s) (hψ : ContDiffOn ℝ 1 ψ s) {x : ℝ} (hx : x ∈ s) :
    deriv (fun ε : ℝ ↦ hamiltonianDensity2 (fun y ↦ u y + ε * φ y) (fun y ↦ v y + ε * ψ y) x) 0 =
      (gamma2 u v).1 x * φ x + (gamma2 u v).2 x * ψ x +
        deriv (fun y ↦ -(1 / 4 : ℝ) * deriv v y * ψ y) x := by
  have hv1 : ContDiffOn ℝ 1 v s := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have heq :
      (fun ε : ℝ ↦ hamiltonianDensity2 (fun y ↦ u y + ε * φ y) (fun y ↦ v y + ε * ψ y) x) =
        fun ε : ℝ ↦
          -(1 / 8 : ℝ) * (deriv v x + ε * deriv ψ x) ^ 2 +
            (1 / 2 : ℝ) * (u x + ε * φ x) ^ 2 +
            (3 / 4 : ℝ) * (u x + ε * φ x) * (v x + ε * ψ x) ^ 2 +
            (5 / 32 : ℝ) * (v x + ε * ψ x) ^ 4 := by
    ext ε
    rw [hamiltonianDensity2_def, deriv_add_smul_fun hs hv1 hψ hx ε]
  have hu : HasDerivAt (fun ε : ℝ ↦ u x + ε * φ x) (φ x) 0 := hasDerivAt_var_const (u x) (φ x)
  have hv0 : HasDerivAt (fun ε : ℝ ↦ v x + ε * ψ x) (ψ x) 0 := hasDerivAt_var_const (v x) (ψ x)
  have hdv : HasDerivAt (fun ε : ℝ ↦ deriv v x + ε * deriv ψ x) (deriv ψ x) 0 :=
    hasDerivAt_var_const (deriv v x) (deriv ψ x)
  have hterm1 : HasDerivAt (fun ε : ℝ ↦ -(1 / 8 : ℝ) * (deriv v x + ε * deriv ψ x) ^ 2)
      (-(1 / 8 : ℝ) * (2 * (deriv v x + 0 * deriv ψ x) * deriv ψ x)) 0 :=
    (hasDerivAt_sq_fun hdv).const_mul (-(1 / 8 : ℝ))
  have hterm2 : HasDerivAt (fun ε : ℝ ↦ (1 / 2 : ℝ) * (u x + ε * φ x) ^ 2)
      ((1 / 2 : ℝ) * (2 * (u x + 0 * φ x) * φ x)) 0 :=
    (hasDerivAt_sq_fun hu).const_mul (1 / 2 : ℝ)
  have hterm3 : HasDerivAt (fun ε : ℝ ↦ (3 / 4 : ℝ) * (u x + ε * φ x) * (v x + ε * ψ x) ^ 2)
      ((3 / 4 : ℝ) * φ x * (v x + 0 * ψ x) ^ 2 +
        (3 / 4 : ℝ) * (u x + 0 * φ x) * (2 * (v x + 0 * ψ x) * ψ x)) 0 :=
    hasDerivAt_mul_fun (hu.const_mul (3 / 4 : ℝ)) (hasDerivAt_sq_fun hv0)
  have hterm4 : HasDerivAt (fun ε : ℝ ↦ (5 / 32 : ℝ) * (v x + ε * ψ x) ^ 4)
      ((5 / 32 : ℝ) * (4 * (v x + 0 * ψ x) ^ 3 * ψ x)) 0 :=
    (hasDerivAt_four_fun hv0).const_mul (5 / 32 : ℝ)
  have hsum : HasDerivAt
      (fun ε : ℝ ↦
        -(1 / 8 : ℝ) * (deriv v x + ε * deriv ψ x) ^ 2 +
          (1 / 2 : ℝ) * (u x + ε * φ x) ^ 2 +
          (3 / 4 : ℝ) * (u x + ε * φ x) * (v x + ε * ψ x) ^ 2 +
          (5 / 32 : ℝ) * (v x + ε * ψ x) ^ 4)
      (-(1 / 4 : ℝ) * deriv v x * deriv ψ x + (u x + (3 / 4 : ℝ) * v x ^ 2) * φ x +
        ((3 / 2 : ℝ) * u x * v x + (5 / 8 : ℝ) * v x ^ 3) * ψ x) 0 :=
    (hasDerivAt_add_fun (hasDerivAt_add_fun (hasDerivAt_add_fun hterm1 hterm2) hterm3)
      hterm4).congr_deriv (by ring)
  have hdvx : DifferentiableAt ℝ (deriv v) x :=
    ((hv.deriv_of_isOpen (m := 1) hs (by norm_num)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hψx : DifferentiableAt ℝ ψ x :=
    (hψ.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hbd : HasDerivAt (fun y ↦ -(1 / 4 : ℝ) * deriv v y * ψ y)
      (-(1 / 4 : ℝ) * deriv (deriv v) x * ψ x + -(1 / 4 : ℝ) * deriv v x * deriv ψ x) x :=
    hasDerivAt_mul_fun (hdvx.hasDerivAt.const_mul (-(1 / 4 : ℝ))) hψx.hasDerivAt
  rw [heq, hsum.deriv, hbd.deriv, gamma2_fst_apply, gamma2_snd_apply]
  ring

/-! ### 2. Directional Derivatives and Lie Bracket on Vector Fields -/

/-- Directional (Fréchet) derivative $A'(u, v)[B]$ of an evolutionary vector field
`A : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) × (ℝ → ℝ)` along direction `B = (B₁, B₂)`. -/
noncomputable def fieldDirectionalDeriv
    (A : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) × (ℝ → ℝ)) (u v : ℝ → ℝ)
    (B : (ℝ → ℝ) × (ℝ → ℝ)) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x ↦ deriv (fun ε : ℝ ↦ (A (fun y ↦ u y + ε * B.1 y) (fun y ↦ v y + ε * B.2 y)).1 x) 0,
   fun x ↦ deriv (fun ε : ℝ ↦ (A (fun y ↦ u y + ε * B.1 y) (fun y ↦ v y + ε * B.2 y)).2 x) 0)

lemma fieldDirectionalDeriv_def
    (A : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) × (ℝ → ℝ)) (u v : ℝ → ℝ) (B : (ℝ → ℝ) × (ℝ → ℝ)) :
    fieldDirectionalDeriv A u v B =
      (fun x ↦ deriv (fun ε : ℝ ↦ (A (fun y ↦ u y + ε * B.1 y) (fun y ↦ v y + ε * B.2 y)).1 x) 0,
       fun x ↦ deriv (fun ε : ℝ ↦ (A (fun y ↦ u y + ε * B.1 y) (fun y ↦ v y + ε * B.2 y)).2 x) 0) :=
  by rfl

@[simp, grind =]
lemma fieldDirectionalDeriv_fst_apply
    (A : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) × (ℝ → ℝ)) (u v : ℝ → ℝ) (B : (ℝ → ℝ) × (ℝ → ℝ)) (x : ℝ) :
    (fieldDirectionalDeriv A u v B).1 x =
      deriv (fun ε : ℝ ↦ (A (fun y ↦ u y + ε * B.1 y) (fun y ↦ v y + ε * B.2 y)).1 x) 0 := by rfl

@[simp, grind =]
lemma fieldDirectionalDeriv_snd_apply
    (A : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) × (ℝ → ℝ)) (u v : ℝ → ℝ) (B : (ℝ → ℝ) × (ℝ → ℝ)) (x : ℝ) :
    (fieldDirectionalDeriv A u v B).2 x =
      deriv (fun ε : ℝ ↦ (A (fun y ↦ u y + ε * B.1 y) (fun y ↦ v y + ε * B.2 y)).2 x) 0 := by rfl

/-- Lie bracket $[A, B](u, v) = B'(u, v)[A(u, v)] - A'(u, v)[B(u, v)]$ of two evolutionary
vector fields on $(u, v)$. -/
noncomputable def fieldLieBracket
    (A B : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) × (ℝ → ℝ)) (u v : ℝ → ℝ) :
    (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x ↦ (fieldDirectionalDeriv B u v (A u v)).1 x - (fieldDirectionalDeriv A u v (B u v)).1 x,
   fun x ↦ (fieldDirectionalDeriv B u v (A u v)).2 x - (fieldDirectionalDeriv A u v (B u v)).2 x)

lemma fieldLieBracket_def
    (A B : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) × (ℝ → ℝ)) (u v : ℝ → ℝ) :
    fieldLieBracket A B u v =
      (fun x ↦ (fieldDirectionalDeriv B u v (A u v)).1 x -
          (fieldDirectionalDeriv A u v (B u v)).1 x,
       fun x ↦ (fieldDirectionalDeriv B u v (A u v)).2 x -
          (fieldDirectionalDeriv A u v (B u v)).2 x) := by
  rfl

@[simp, grind =]
lemma fieldLieBracket_fst_apply
    (A B : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) × (ℝ → ℝ)) (u v : ℝ → ℝ) (x : ℝ) :
    (fieldLieBracket A B u v).1 x =
      (fieldDirectionalDeriv B u v (A u v)).1 x - (fieldDirectionalDeriv A u v (B u v)).1 x := by
  rfl

@[simp, grind =]
lemma fieldLieBracket_snd_apply
    (A B : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) × (ℝ → ℝ)) (u v : ℝ → ℝ) (x : ℝ) :
    (fieldLieBracket A B u v).2 x =
      (fieldDirectionalDeriv B u v (A u v)).2 x - (fieldDirectionalDeriv A u v (B u v)).2 x := by
  rfl

/-- Skew-symmetry of the evolutionary vector field Lie bracket: $[A, B] = -[B, A]$. -/
theorem fieldLieBracket_antisymm
    (A B : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) × (ℝ → ℝ)) (u v : ℝ → ℝ) (x : ℝ) :
    (fieldLieBracket A B u v).1 x = -(fieldLieBracket B A u v).1 x ∧
      (fieldLieBracket A B u v).2 x = -(fieldLieBracket B A u v).2 x := by
  rw [fieldLieBracket_fst_apply, fieldLieBracket_fst_apply,
    fieldLieBracket_snd_apply, fieldLieBracket_snd_apply]
  exact ⟨by ring, by ring⟩

/-- Vanishing self-bracket $[A, A] = 0$. -/
theorem fieldLieBracket_self
    (A : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) × (ℝ → ℝ)) (u v : ℝ → ℝ) (x : ℝ) :
    (fieldLieBracket A A u v).1 x = 0 ∧ (fieldLieBracket A A u v).2 x = 0 := by
  rw [fieldLieBracket_fst_apply, fieldLieBracket_snd_apply, sub_self, sub_self]
  exact ⟨rfl, rfl⟩

/-! ### 3. Directional Derivatives of Flows and Master Symmetries -/

private theorem flowK1_directionalDeriv {u v : ℝ → ℝ} {B : (ℝ → ℝ) × (ℝ → ℝ)} {s : Set ℝ}
    (hs : IsOpen s) (hu : ContDiffOn ℝ 1 u s) (hv : ContDiffOn ℝ 1 v s)
    (hB1 : ContDiffOn ℝ 1 B.1 s) (hB2 : ContDiffOn ℝ 1 B.2 s) {x : ℝ} (hx : x ∈ s) :
    (fieldDirectionalDeriv flowK1 u v B).1 x = deriv B.1 x ∧
      (fieldDirectionalDeriv flowK1 u v B).2 x = deriv B.2 x := by
  rw [fieldDirectionalDeriv_fst_apply, fieldDirectionalDeriv_snd_apply]
  have heq1 : (fun ε : ℝ ↦ (flowK1 (fun y ↦ u y + ε * B.1 y) (fun y ↦ v y + ε * B.2 y)).1 x) =
      fun ε : ℝ ↦ deriv u x + ε * deriv B.1 x := by
    ext ε
    rw [flowK1_fst_apply, deriv_add_smul_fun hs hu hB1 hx ε]
  have heq2 : (fun ε : ℝ ↦ (flowK1 (fun y ↦ u y + ε * B.1 y) (fun y ↦ v y + ε * B.2 y)).2 x) =
      fun ε : ℝ ↦ deriv v x + ε * deriv B.2 x := by
    ext ε
    rw [flowK1_snd_apply, deriv_add_smul_fun hs hv hB2 hx ε]
  rw [heq1, heq2, (hasDerivAt_var_const (deriv u x) (deriv B.1 x)).deriv,
    (hasDerivAt_var_const (deriv v x) (deriv B.2 x)).deriv]
  exact ⟨rfl, rfl⟩

private theorem flowK2_directionalDeriv {u v : ℝ → ℝ} {B : (ℝ → ℝ) × (ℝ → ℝ)} {s : Set ℝ}
    (hs : IsOpen s) (hu : ContDiffOn ℝ 1 u s) (hv : ContDiffOn ℝ 3 v s)
    (hB1 : ContDiffOn ℝ 1 B.1 s) (hB2 : ContDiffOn ℝ 3 B.2 s) {x : ℝ} (hx : x ∈ s) :
    (fieldDirectionalDeriv flowK2 u v B).1 x =
        (1 / 4 : ℝ) * deriv (deriv (deriv B.2)) x +
          B.1 x * deriv v x + u x * deriv B.2 x +
          (1 / 2 : ℝ) * (B.2 x * deriv u x + v x * deriv B.1 x) ∧
      (fieldDirectionalDeriv flowK2 u v B).2 x =
        deriv B.1 x + (3 / 2 : ℝ) * (B.2 x * deriv v x + v x * deriv B.2 x) := by
  have hv1 : ContDiffOn ℝ 1 v s := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hB2_1 : ContDiffOn ℝ 1 B.2 s := hB2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  rw [fieldDirectionalDeriv_fst_apply, fieldDirectionalDeriv_snd_apply]
  have heq1 : (fun ε : ℝ ↦ (flowK2 (fun y ↦ u y + ε * B.1 y) (fun y ↦ v y + ε * B.2 y)).1 x) =
      fun ε : ℝ ↦
        (1 / 4 : ℝ) * (deriv (deriv (deriv v)) x + ε * deriv (deriv (deriv B.2)) x) +
          (u x + ε * B.1 x) * (deriv v x + ε * deriv B.2 x) +
          (1 / 2 : ℝ) * (v x + ε * B.2 x) * (deriv u x + ε * deriv B.1 x) := by
    ext ε
    rw [flowK2_fst_apply, deriv3_add_smul_fun hs hv hB2 hx ε,
      deriv_add_smul_fun hs hv1 hB2_1 hx ε, deriv_add_smul_fun hs hu hB1 hx ε]
  have heq2 : (fun ε : ℝ ↦ (flowK2 (fun y ↦ u y + ε * B.1 y) (fun y ↦ v y + ε * B.2 y)).2 x) =
      fun ε : ℝ ↦
        (deriv u x + ε * deriv B.1 x) +
          (3 / 2 : ℝ) * (v x + ε * B.2 x) * (deriv v x + ε * deriv B.2 x) := by
    ext ε
    rw [flowK2_snd_apply, deriv_add_smul_fun hs hu hB1 hx ε, deriv_add_smul_fun hs hv1 hB2_1 hx ε]
  have hd3v : HasDerivAt (fun ε : ℝ ↦ deriv (deriv (deriv v)) x + ε * deriv (deriv (deriv B.2)) x)
      (deriv (deriv (deriv B.2)) x) 0 :=
    hasDerivAt_var_const (deriv (deriv (deriv v)) x) (deriv (deriv (deriv B.2)) x)
  have hu0 : HasDerivAt (fun ε : ℝ ↦ u x + ε * B.1 x) (B.1 x) 0 :=
    hasDerivAt_var_const (u x) (B.1 x)
  have hdu0 : HasDerivAt (fun ε : ℝ ↦ deriv u x + ε * deriv B.1 x) (deriv B.1 x) 0 :=
    hasDerivAt_var_const (deriv u x) (deriv B.1 x)
  have hv0 : HasDerivAt (fun ε : ℝ ↦ v x + ε * B.2 x) (B.2 x) 0 :=
    hasDerivAt_var_const (v x) (B.2 x)
  have hdv0 : HasDerivAt (fun ε : ℝ ↦ deriv v x + ε * deriv B.2 x) (deriv B.2 x) 0 :=
    hasDerivAt_var_const (deriv v x) (deriv B.2 x)
  have h1 : HasDerivAt
      (fun ε : ℝ ↦
        (1 / 4 : ℝ) * (deriv (deriv (deriv v)) x + ε * deriv (deriv (deriv B.2)) x) +
          (u x + ε * B.1 x) * (deriv v x + ε * deriv B.2 x) +
          (1 / 2 : ℝ) * (v x + ε * B.2 x) * (deriv u x + ε * deriv B.1 x))
      ((1 / 4 : ℝ) * deriv (deriv (deriv B.2)) x +
        B.1 x * deriv v x + u x * deriv B.2 x +
        (1 / 2 : ℝ) * (B.2 x * deriv u x + v x * deriv B.1 x)) 0 :=
    (hasDerivAt_add_fun (hasDerivAt_add_fun (hd3v.const_mul (1 / 4 : ℝ))
      (hasDerivAt_mul_fun hu0 hdv0))
      (hasDerivAt_mul_fun (hv0.const_mul (1 / 2 : ℝ)) hdu0)).congr_deriv (by ring)
  have h2 : HasDerivAt
      (fun ε : ℝ ↦
        (deriv u x + ε * deriv B.1 x) +
          (3 / 2 : ℝ) * (v x + ε * B.2 x) * (deriv v x + ε * deriv B.2 x))
      (deriv B.1 x + (3 / 2 : ℝ) * (B.2 x * deriv v x + v x * deriv B.2 x)) 0 :=
    (hasDerivAt_add_fun hdu0
      (hasDerivAt_mul_fun (hv0.const_mul (3 / 2 : ℝ)) hdv0)).congr_deriv (by ring)
  rw [heq1, heq2, h1.deriv, h2.deriv]
  exact ⟨rfl, rfl⟩

private theorem sigmaNegOne_directionalDeriv (u v : ℝ → ℝ) (B : (ℝ → ℝ) × (ℝ → ℝ)) (x : ℝ) :
    (fieldDirectionalDeriv (fun _ w ↦ sigmaNegOne w) u v B).1 x = -B.2 x ∧
      (fieldDirectionalDeriv (fun _ w ↦ sigmaNegOne w) u v B).2 x = 0 := by
  rw [fieldDirectionalDeriv_fst_apply, fieldDirectionalDeriv_snd_apply]
  have heq1 : (fun ε : ℝ ↦ (sigmaNegOne (fun y ↦ v y + ε * B.2 y)).1 x) =
      fun ε : ℝ ↦ -(v x + ε * B.2 x) := by
    ext ε
    rw [sigmaNegOne_fst_apply]
  have heq2 : (fun ε : ℝ ↦ (sigmaNegOne (fun y ↦ v y + ε * B.2 y)).2 x) = fun _ : ℝ ↦ 2 := by
    ext ε
    rw [sigmaNegOne_snd_apply]
  have hd1 : HasDerivAt (fun ε : ℝ ↦ -(v x + ε * B.2 x)) (-B.2 x) 0 :=
    (hasDerivAt_var_const (v x) (B.2 x)).neg
  rw [heq1, heq2, hd1.deriv, deriv_const]
  exact ⟨rfl, rfl⟩

private theorem sigmaZero_directionalDeriv {u v : ℝ → ℝ} {B : (ℝ → ℝ) × (ℝ → ℝ)} {s : Set ℝ}
    (hs : IsOpen s) (hu : ContDiffOn ℝ 1 u s) (hv : ContDiffOn ℝ 1 v s)
    (hB1 : ContDiffOn ℝ 1 B.1 s) (hB2 : ContDiffOn ℝ 1 B.2 s) {x : ℝ} (hx : x ∈ s) :
    (fieldDirectionalDeriv sigmaZero u v B).1 x = 2 * B.1 x + x * deriv B.1 x ∧
      (fieldDirectionalDeriv sigmaZero u v B).2 x = B.2 x + x * deriv B.2 x := by
  rw [fieldDirectionalDeriv_fst_apply, fieldDirectionalDeriv_snd_apply]
  have heq1 : (fun ε : ℝ ↦ (sigmaZero (fun y ↦ u y + ε * B.1 y) (fun y ↦ v y + ε * B.2 y)).1 x) =
      fun ε : ℝ ↦ 2 * (u x + ε * B.1 x) + x * (deriv u x + ε * deriv B.1 x) := by
    ext ε
    rw [sigmaZero_fst_apply, deriv_add_smul_fun hs hu hB1 hx ε]
  have heq2 : (fun ε : ℝ ↦ (sigmaZero (fun y ↦ u y + ε * B.1 y) (fun y ↦ v y + ε * B.2 y)).2 x) =
      fun ε : ℝ ↦ (v x + ε * B.2 x) + x * (deriv v x + ε * deriv B.2 x) := by
    ext ε
    rw [sigmaZero_snd_apply, deriv_add_smul_fun hs hv hB2 hx ε]
  have h1 : HasDerivAt
      (fun ε : ℝ ↦ 2 * (u x + ε * B.1 x) + x * (deriv u x + ε * deriv B.1 x))
      (2 * B.1 x + x * deriv B.1 x) 0 :=
    (hasDerivAt_add_fun ((hasDerivAt_var_const (u x) (B.1 x)).const_mul 2)
      ((hasDerivAt_var_const (deriv u x) (deriv B.1 x)).const_mul x)).congr_deriv (by ring)
  have h2 : HasDerivAt
      (fun ε : ℝ ↦ (v x + ε * B.2 x) + x * (deriv v x + ε * deriv B.2 x))
      (B.2 x + x * deriv B.2 x) 0 :=
    (hasDerivAt_add_fun (hasDerivAt_var_const (v x) (B.2 x))
      ((hasDerivAt_var_const (deriv v x) (deriv B.2 x)).const_mul x)).congr_deriv (by ring)
  rw [heq1, heq2, h1.deriv, h2.deriv]
  exact ⟨rfl, rfl⟩

private theorem sigmaOne_directionalDeriv {u v : ℝ → ℝ} {B : (ℝ → ℝ) × (ℝ → ℝ)} {s : Set ℝ}
    (hs : IsOpen s) (hu : ContDiffOn ℝ 1 u s) (hv : ContDiffOn ℝ 3 v s)
    (hB1 : ContDiffOn ℝ 1 B.1 s) (hB2 : ContDiffOn ℝ 3 B.2 s) {x : ℝ} (hx : x ∈ s) :
    (fieldDirectionalDeriv sigmaOne u v B).1 x =
        (3 / 4 : ℝ) * deriv (deriv B.2) x +
          (1 / 4 : ℝ) * x * deriv (deriv (deriv B.2)) x +
          (B.1 x * v x + u x * B.2 x) +
          x * (B.1 x * deriv v x + u x * deriv B.2 x) +
          (1 / 2 : ℝ) * x * (B.2 x * deriv u x + v x * deriv B.1 x) ∧
      (fieldDirectionalDeriv sigmaOne u v B).2 x =
        x * deriv B.1 x + (3 / 2 : ℝ) * x * (B.2 x * deriv v x + v x * deriv B.2 x) +
          2 * v x * B.2 x + 2 * B.1 x := by
  have hv1 : ContDiffOn ℝ 1 v s := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hv2 : ContDiffOn ℝ 2 v s := hv.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hB2_1 : ContDiffOn ℝ 1 B.2 s := hB2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hB2_2 : ContDiffOn ℝ 2 B.2 s := hB2.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  rw [fieldDirectionalDeriv_fst_apply, fieldDirectionalDeriv_snd_apply]
  have heq1 : (fun ε : ℝ ↦ (sigmaOne (fun y ↦ u y + ε * B.1 y) (fun y ↦ v y + ε * B.2 y)).1 x) =
      fun ε : ℝ ↦
        (3 / 4 : ℝ) * (deriv (deriv v) x + ε * deriv (deriv B.2) x) +
          (1 / 4 : ℝ) * x * (deriv (deriv (deriv v)) x + ε * deriv (deriv (deriv B.2)) x) +
          (u x + ε * B.1 x) * (v x + ε * B.2 x) +
          x * (u x + ε * B.1 x) * (deriv v x + ε * deriv B.2 x) +
          (1 / 2 : ℝ) * x * (v x + ε * B.2 x) * (deriv u x + ε * deriv B.1 x) := by
    ext ε
    rw [sigmaOne_fst_apply, deriv2_add_smul_fun hs hv2 hB2_2 hx ε,
      deriv3_add_smul_fun hs hv hB2 hx ε, deriv_add_smul_fun hs hv1 hB2_1 hx ε,
      deriv_add_smul_fun hs hu hB1 hx ε]
  have heq2 : (fun ε : ℝ ↦ (sigmaOne (fun y ↦ u y + ε * B.1 y) (fun y ↦ v y + ε * B.2 y)).2 x) =
      fun ε : ℝ ↦
        x * (deriv u x + ε * deriv B.1 x) +
          (3 / 2 : ℝ) * x * (v x + ε * B.2 x) * (deriv v x + ε * deriv B.2 x) +
          (v x + ε * B.2 x) ^ 2 + 2 * (u x + ε * B.1 x) := by
    ext ε
    rw [sigmaOne_snd_apply, deriv_add_smul_fun hs hu hB1 hx ε,
      deriv_add_smul_fun hs hv1 hB2_1 hx ε]
  have hu0 := hasDerivAt_var_const (u x) (B.1 x)
  have hv0 := hasDerivAt_var_const (v x) (B.2 x)
  have hdu0 := hasDerivAt_var_const (deriv u x) (deriv B.1 x)
  have hdv0 := hasDerivAt_var_const (deriv v x) (deriv B.2 x)
  have hd2v0 := hasDerivAt_var_const (deriv (deriv v) x) (deriv (deriv B.2) x)
  have hd3v0 := hasDerivAt_var_const (deriv (deriv (deriv v)) x) (deriv (deriv (deriv B.2)) x)
  have h1 : HasDerivAt
      (fun ε : ℝ ↦
        (3 / 4 : ℝ) * (deriv (deriv v) x + ε * deriv (deriv B.2) x) +
          (1 / 4 : ℝ) * x * (deriv (deriv (deriv v)) x + ε * deriv (deriv (deriv B.2)) x) +
          (u x + ε * B.1 x) * (v x + ε * B.2 x) +
          x * (u x + ε * B.1 x) * (deriv v x + ε * deriv B.2 x) +
          (1 / 2 : ℝ) * x * (v x + ε * B.2 x) * (deriv u x + ε * deriv B.1 x))
      ((3 / 4 : ℝ) * deriv (deriv B.2) x +
        (1 / 4 : ℝ) * x * deriv (deriv (deriv B.2)) x +
        (B.1 x * v x + u x * B.2 x) +
        x * (B.1 x * deriv v x + u x * deriv B.2 x) +
        (1 / 2 : ℝ) * x * (B.2 x * deriv u x + v x * deriv B.1 x)) 0 := by
    have t1 := hd2v0.const_mul (3 / 4 : ℝ)
    have t2 := hd3v0.const_mul ((1 / 4 : ℝ) * x)
    have t3 := hasDerivAt_mul_fun hu0 hv0
    have t4 := hasDerivAt_mul_fun (hu0.const_mul x) hdv0
    have t5 := hasDerivAt_mul_fun (hv0.const_mul ((1 / 2 : ℝ) * x)) hdu0
    exact (hasDerivAt_add_fun (hasDerivAt_add_fun (hasDerivAt_add_fun (hasDerivAt_add_fun t1 t2) t3)
      t4) t5).congr_deriv (by ring)
  have h2 : HasDerivAt
      (fun ε : ℝ ↦
        x * (deriv u x + ε * deriv B.1 x) +
          (3 / 2 : ℝ) * x * (v x + ε * B.2 x) * (deriv v x + ε * deriv B.2 x) +
          (v x + ε * B.2 x) ^ 2 + 2 * (u x + ε * B.1 x))
      (x * deriv B.1 x + (3 / 2 : ℝ) * x * (B.2 x * deriv v x + v x * deriv B.2 x) +
        2 * v x * B.2 x + 2 * B.1 x) 0 := by
    have s1 := hdu0.const_mul x
    have s2 := hasDerivAt_mul_fun (hv0.const_mul ((3 / 2 : ℝ) * x)) hdv0
    have s3 := hasDerivAt_sq_fun hv0
    have s4 := hu0.const_mul 2
    exact (hasDerivAt_add_fun (hasDerivAt_add_fun (hasDerivAt_add_fun s1 s2) s3)
      s4).congr_deriv (by ring)
  rw [heq1, heq2, h1.deriv, h2.deriv]
  exact ⟨rfl, rfl⟩

/-! ### 4. Virasoro Algebra Relations on Local Symmetries and Master Symmetries -/

private lemma flowK1_contDiffOn {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 2 u s) (hv : ContDiffOn ℝ 4 v s) :
    ContDiffOn ℝ 1 (flowK1 u v).1 s ∧ ContDiffOn ℝ 3 (flowK1 u v).2 s :=
  ⟨(hu.deriv_of_isOpen (m := 1) hs (by norm_num)).congr fun y _ ↦ flowK1_fst_apply u v y,
   (hv.deriv_of_isOpen (m := 3) hs (by norm_num)).congr fun y _ ↦ flowK1_snd_apply u v y⟩

private lemma flowK2_contDiffOn {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 4 u s) (hv : ContDiffOn ℝ 6 v s) :
    ContDiffOn ℝ 1 (flowK2 u v).1 s ∧ ContDiffOn ℝ 1 (flowK2 u v).2 s := by
  have hu1 : ContDiffOn ℝ 1 u s := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
  have hdu1 : ContDiffOn ℝ 1 (deriv u) s :=
    (hu.deriv_of_isOpen (m := 3) hs (by norm_num)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hv1 : ContDiffOn ℝ 1 v s := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 6)
  have hdv5 : ContDiffOn ℝ 5 (deriv v) s := hv.deriv_of_isOpen (m := 5) hs (by norm_num)
  have hdv1 : ContDiffOn ℝ 1 (deriv v) s := hdv5.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 5)
  have hd2v4 : ContDiffOn ℝ 4 (deriv (deriv v)) s :=
    hdv5.deriv_of_isOpen (m := 4) hs (by norm_num)
  have hd3v1 : ContDiffOn ℝ 1 (deriv (deriv (deriv v))) s :=
    (hd2v4.deriv_of_isOpen (m := 3) hs (by norm_num)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  constructor
  · exact (((contDiffOn_const.mul hd3v1).add (hu1.mul hdv1)).add
      ((contDiffOn_const.mul hv1).mul hdu1)).congr fun y _ ↦ flowK2_fst_apply u v y
  · exact (hdu1.add ((contDiffOn_const.mul hv1).mul hdv1)).congr fun y _ ↦ flowK2_snd_apply u v y

private lemma sigmaNegOne_contDiffOn {v : ℝ → ℝ} {s : Set ℝ} (hv : ContDiffOn ℝ 1 v s) :
    ContDiffOn ℝ 1 (sigmaNegOne v).1 s ∧ ContDiffOn ℝ 3 (sigmaNegOne v).2 s :=
  ⟨hv.neg.congr fun y _ ↦ sigmaNegOne_fst_apply v y,
   contDiffOn_const.congr fun y _ ↦ sigmaNegOne_snd_apply v y⟩

private lemma sigmaZero_contDiffOn {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 2 u s) (hv : ContDiffOn ℝ 4 v s) :
    ContDiffOn ℝ 1 (sigmaZero u v).1 s ∧ ContDiffOn ℝ 3 (sigmaZero u v).2 s :=
  ⟨((contDiffOn_const.mul (hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))).add
      (contDiffOn_id.mul (hu.deriv_of_isOpen (m := 1) hs (by norm_num)))).congr
      fun y _ ↦ sigmaZero_fst_apply u v y,
   ((hv.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).add
      (contDiffOn_id.mul (hv.deriv_of_isOpen (m := 3) hs (by norm_num)))).congr
      fun y _ ↦ sigmaZero_snd_apply u v y⟩

private lemma sigmaOne_contDiffOn {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 4 u s) (hv : ContDiffOn ℝ 6 v s) :
    ContDiffOn ℝ 1 (sigmaOne u v).1 s ∧ ContDiffOn ℝ 3 (sigmaOne u v).2 s := by
  have hu3 : ContDiffOn ℝ 3 u s := hu.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have hu1 : ContDiffOn ℝ 1 u s := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
  have hdu3 : ContDiffOn ℝ 3 (deriv u) s := hu.deriv_of_isOpen (m := 3) hs (by norm_num)
  have hdu1 : ContDiffOn ℝ 1 (deriv u) s := hdu3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hv3 : ContDiffOn ℝ 3 v s := hv.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 6)
  have hv1 : ContDiffOn ℝ 1 v s := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 6)
  have hdv5 : ContDiffOn ℝ 5 (deriv v) s := hv.deriv_of_isOpen (m := 5) hs (by norm_num)
  have hdv3 : ContDiffOn ℝ 3 (deriv v) s := hdv5.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 5)
  have hdv1 : ContDiffOn ℝ 1 (deriv v) s := hdv5.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 5)
  have hd2v4 : ContDiffOn ℝ 4 (deriv (deriv v)) s :=
    hdv5.deriv_of_isOpen (m := 4) hs (by norm_num)
  have hd2v1 : ContDiffOn ℝ 1 (deriv (deriv v)) s :=
    hd2v4.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
  have hd3v3 : ContDiffOn ℝ 3 (deriv (deriv (deriv v))) s :=
    hd2v4.deriv_of_isOpen (m := 3) hs (by norm_num)
  have hd3v1 : ContDiffOn ℝ 1 (deriv (deriv (deriv v))) s :=
    hd3v3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  constructor
  · exact (((((contDiffOn_const.mul hd2v1).add ((contDiffOn_const.mul contDiffOn_id).mul hd3v1)).add
      (hu1.mul hv1)).add ((contDiffOn_id.mul hu1).mul hdv1)).add
      (((contDiffOn_const.mul contDiffOn_id).mul hv1).mul hdu1)).congr
      fun y _ ↦ sigmaOne_fst_apply u v y
  · exact ((((contDiffOn_id.mul hdu3).add
      (((contDiffOn_const.mul contDiffOn_id).mul hv3).mul hdv3)).add (hv3.pow 2)).add
      (contDiffOn_const.mul hu3)).congr fun y _ ↦ sigmaOne_snd_apply u v y

private lemma deriv_of_eqOn {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (heq : EqOn f g s)
    {x : ℝ} (hx : x ∈ s) : deriv f x = deriv g x :=
  (Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hx, heq⟩).deriv_eq

private lemma deriv2_of_eqOn {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (heq : EqOn f g s)
    {x : ℝ} (hx : x ∈ s) : deriv (deriv f) x = deriv (deriv g) x := by
  have heq' : deriv f =ᶠ[𝓝 x] deriv g :=
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hx, heq⟩).deriv
  exact heq'.deriv_eq

private lemma deriv3_of_eqOn {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (heq : EqOn f g s)
    {x : ℝ} (hx : x ∈ s) : deriv (deriv (deriv f)) x = deriv (deriv (deriv g)) x := by
  have heq' : deriv (deriv f) =ᶠ[𝓝 x] deriv (deriv g) :=
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hx, heq⟩).deriv.deriv
  exact heq'.deriv_eq

private lemma deriv_mul_id_smul_fun {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 1 f s) {x : ℝ} (hx : x ∈ s) :
    deriv (fun y ↦ y * f y) x = f x + x * deriv f x := by
  have hfx : DifferentiableAt ℝ f x := (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  exact ((hasDerivAt_id x).fun_mul hfx.hasDerivAt).congr_deriv (by simp [id_eq]) |>.deriv

private lemma deriv_mul_id_C2 {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s) {x : ℝ} (hx : x ∈ s) :
    deriv (deriv (fun y ↦ y * f y)) x = 2 * deriv f x + x * deriv (deriv f) x := by
  have hf1 : ContDiffOn ℝ 1 f s := hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hfx : DifferentiableAt ℝ f x :=
    (hf1.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hdf : DifferentiableAt ℝ (deriv f) x :=
    ((hf.deriv_of_isOpen (m := 1) hs (by norm_num)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have heq : deriv (fun y ↦ y * f y) =ᶠ[𝓝 x] fun y ↦ f y + y * deriv f y := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact deriv_mul_id_smul_fun hs hf1 hy
  have hd : HasDerivAt (fun y ↦ f y + y * deriv f y)
      (deriv f x + (deriv f x + x * deriv (deriv f) x)) x :=
    hasDerivAt_add_fun hfx.hasDerivAt
      (((hasDerivAt_id x).fun_mul hdf.hasDerivAt).congr_deriv (by simp [id_eq]))
  rw [(hd.congr_of_eventuallyEq heq).deriv]
  ring

private lemma deriv_mul_id_C3 {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 3 f s) {x : ℝ} (hx : x ∈ s) :
    deriv (deriv (deriv (fun y ↦ y * f y))) x =
      3 * deriv (deriv f) x + x * deriv (deriv (deriv f)) x := by
  have hf2 : ContDiffOn ℝ 2 f s := hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hdf : DifferentiableAt ℝ (deriv f) x :=
    (((hf.deriv_of_isOpen (m := 2) hs (by norm_num)).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hd2f : DifferentiableAt ℝ (deriv (deriv f)) x :=
    (((hf.deriv_of_isOpen (m := 2) hs (by norm_num)).deriv_of_isOpen (m := 1) hs
      (by norm_num)).contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have heq : deriv (deriv (fun y ↦ y * f y)) =ᶠ[𝓝 x]
      fun y ↦ 2 * deriv f y + y * deriv (deriv f) y := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact deriv_mul_id_C2 hs hf2 hy
  have hd : HasDerivAt (fun y ↦ 2 * deriv f y + y * deriv (deriv f) y)
      (2 * deriv (deriv f) x + (deriv (deriv f) x + x * deriv (deriv (deriv f)) x)) x :=
    hasDerivAt_add_fun (hdf.hasDerivAt.const_mul 2)
      (((hasDerivAt_id x).fun_mul hd2f.hasDerivAt).congr_deriv (by simp [id_eq]))
  rw [(hd.congr_of_eventuallyEq heq).deriv]
  ring

private lemma deriv_mul_C1 {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 1 f s) (hg : ContDiffOn ℝ 1 g s) {x : ℝ} (hx : x ∈ s) :
    deriv (fun y ↦ f y * g y) x = deriv f x * g x + f x * deriv g x := by
  have hfx : DifferentiableAt ℝ f x := (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hgx : DifferentiableAt ℝ g x := (hg.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  exact (hasDerivAt_mul_fun hfx.hasDerivAt hgx.hasDerivAt).deriv

private lemma deriv_sq_C1 {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 1 f s) {x : ℝ} (hx : x ∈ s) :
    deriv (fun y ↦ f y ^ 2) x = 2 * f x * deriv f x := by
  have hfx : DifferentiableAt ℝ f x := (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  exact (hasDerivAt_sq_fun hfx.hasDerivAt).deriv

private lemma deriv2_mul_C2 {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s) (hg : ContDiffOn ℝ 2 g s) {x : ℝ} (hx : x ∈ s) :
    deriv (deriv (fun y ↦ f y * g y)) x =
      deriv (deriv f) x * g x + 2 * deriv f x * deriv g x + f x * deriv (deriv g) x := by
  have hf1 : ContDiffOn ℝ 1 f s := hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hg1 : ContDiffOn ℝ 1 g s := hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hfx : DifferentiableAt ℝ f x :=
    (hf1.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hgx : DifferentiableAt ℝ g x :=
    (hg1.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hdf : DifferentiableAt ℝ (deriv f) x :=
    ((hf.deriv_of_isOpen (m := 1) hs (by norm_num)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hdg : DifferentiableAt ℝ (deriv g) x :=
    ((hg.deriv_of_isOpen (m := 1) hs (by norm_num)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have heq : deriv (fun y ↦ f y * g y) =ᶠ[𝓝 x] fun y ↦ deriv f y * g y + f y * deriv g y := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact deriv_mul_C1 hs hf1 hg1 hy
  have hd : HasDerivAt (fun y ↦ deriv f y * g y + f y * deriv g y)
      ((deriv (deriv f) x * g x + deriv f x * deriv g x) +
        (deriv f x * deriv g x + f x * deriv (deriv g) x)) x :=
    hasDerivAt_add_fun (hasDerivAt_mul_fun hdf.hasDerivAt hgx.hasDerivAt)
      (hasDerivAt_mul_fun hfx.hasDerivAt hdg.hasDerivAt)
  rw [(hd.congr_of_eventuallyEq heq).deriv]
  ring

private lemma deriv3_mul_C3 {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 3 f s) (hg : ContDiffOn ℝ 3 g s) {x : ℝ} (hx : x ∈ s) :
    deriv (deriv (deriv (fun y ↦ f y * g y))) x =
      deriv (deriv (deriv f)) x * g x + 3 * deriv (deriv f) x * deriv g x +
        3 * deriv f x * deriv (deriv g) x + f x * deriv (deriv (deriv g)) x := by
  have hf2 : ContDiffOn ℝ 2 f s := hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hg2 : ContDiffOn ℝ 2 g s := hg.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hfx : DifferentiableAt ℝ f x :=
    ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hgx : DifferentiableAt ℝ g x :=
    ((hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hdf : DifferentiableAt ℝ (deriv f) x :=
    (((hf.deriv_of_isOpen (m := 2) hs (by norm_num)).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hdg : DifferentiableAt ℝ (deriv g) x :=
    (((hg.deriv_of_isOpen (m := 2) hs (by norm_num)).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hd2f : DifferentiableAt ℝ (deriv (deriv f)) x :=
    (((hf.deriv_of_isOpen (m := 2) hs (by norm_num)).deriv_of_isOpen (m := 1) hs
      (by norm_num)).contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hd2g : DifferentiableAt ℝ (deriv (deriv g)) x :=
    (((hg.deriv_of_isOpen (m := 2) hs (by norm_num)).deriv_of_isOpen (m := 1) hs
      (by norm_num)).contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have heq : deriv (deriv (fun y ↦ f y * g y)) =ᶠ[𝓝 x]
      fun y ↦ deriv (deriv f) y * g y + 2 * deriv f y * deriv g y + f y * deriv (deriv g) y := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact deriv2_mul_C2 hs hf2 hg2 hy
  have hd : HasDerivAt
      (fun y ↦ deriv (deriv f) y * g y + 2 * deriv f y * deriv g y + f y * deriv (deriv g) y)
      ((deriv (deriv (deriv f)) x * g x + deriv (deriv f) x * deriv g x) +
        ((2 * deriv (deriv f) x) * deriv g x + (2 * deriv f x) * deriv (deriv g) x) +
        (deriv f x * deriv (deriv g) x + f x * deriv (deriv (deriv g)) x)) x :=
    hasDerivAt_add_fun (hasDerivAt_add_fun (hasDerivAt_mul_fun hd2f.hasDerivAt hgx.hasDerivAt)
      (hasDerivAt_mul_fun (hdf.hasDerivAt.const_mul 2) hdg.hasDerivAt))
      (hasDerivAt_mul_fun hfx.hasDerivAt hd2g.hasDerivAt)
  rw [(hd.congr_of_eventuallyEq heq).deriv]
  ring

private lemma deriv_flowK2_fst_eq {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 2 u s) (hv : ContDiffOn ℝ 4 v s) {x : ℝ} (hx : x ∈ s) :
    deriv (flowK2 u v).1 x =
      (1 / 4 : ℝ) * deriv (deriv (deriv (deriv v))) x +
        (deriv u x * deriv v x + u x * deriv (deriv v) x) +
        (1 / 2 : ℝ) * (deriv v x * deriv u x + v x * deriv (deriv u) x) := by
  have hdx : (flowK2 u v).1 =ᶠ[𝓝 x]
      fun y ↦ (1 / 4 : ℝ) * deriv (deriv (deriv v)) y + u y * deriv v y +
        (1 / 2 : ℝ) * v y * deriv u y := by
    filter_upwards with y; exact flowK2_fst_apply u v y
  have hdu1 := hu.deriv_of_isOpen (m := 1) hs (by norm_num)
  have hdv3 := hv.deriv_of_isOpen (m := 3) hs (by norm_num)
  have hd2v2 := hdv3.deriv_of_isOpen (m := 2) hs (by norm_num)
  have hd3v1 := hd2v2.deriv_of_isOpen (m := 1) hs (by norm_num)
  have hd3v : DifferentiableAt ℝ (deriv (deriv (deriv v))) x :=
    (hd3v1.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hux : DifferentiableAt ℝ u x :=
    ((hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hvx : DifferentiableAt ℝ v x :=
    ((hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hdux : DifferentiableAt ℝ (deriv u) x :=
    (hdu1.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hdvx : DifferentiableAt ℝ (deriv v) x :=
    ((hdv3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hd : HasDerivAt
      (fun y ↦ (1 / 4 : ℝ) * deriv (deriv (deriv v)) y + u y * deriv v y +
        (1 / 2 : ℝ) * v y * deriv u y)
      ((1 / 4 : ℝ) * deriv (deriv (deriv (deriv v))) x +
        (deriv u x * deriv v x + u x * deriv (deriv v) x) +
        (1 / 2 : ℝ) * (deriv v x * deriv u x + v x * deriv (deriv u) x)) x :=
    (hasDerivAt_add_fun (hasDerivAt_add_fun (hd3v.hasDerivAt.const_mul (1 / 4 : ℝ))
      (hasDerivAt_mul_fun hux.hasDerivAt hdvx.hasDerivAt))
      (hasDerivAt_mul_fun (hvx.hasDerivAt.const_mul (1 / 2 : ℝ)) hdux.hasDerivAt)).congr_deriv
      (by ring)
  exact (hd.congr_of_eventuallyEq hdx).deriv

private lemma deriv_flowK2_snd_eq {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 2 u s) (hv : ContDiffOn ℝ 2 v s) {x : ℝ} (hx : x ∈ s) :
    deriv (flowK2 u v).2 x =
      deriv (deriv u) x + (3 / 2 : ℝ) * (deriv v x * deriv v x + v x * deriv (deriv v) x) := by
  have hdx : (flowK2 u v).2 =ᶠ[𝓝 x]
      fun y ↦ deriv u y + (3 / 2 : ℝ) * v y * deriv v y := by
    filter_upwards with y; exact flowK2_snd_apply u v y
  have hdux : DifferentiableAt ℝ (deriv u) x :=
    ((hu.deriv_of_isOpen (m := 1) hs (by norm_num)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hvx : DifferentiableAt ℝ v x :=
    ((hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hdvx : DifferentiableAt ℝ (deriv v) x :=
    ((hv.deriv_of_isOpen (m := 1) hs (by norm_num)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hd : HasDerivAt (fun y ↦ deriv u y + (3 / 2 : ℝ) * v y * deriv v y)
      (deriv (deriv u) x + (3 / 2 : ℝ) * (deriv v x * deriv v x + v x * deriv (deriv v) x)) x :=
    (hasDerivAt_add_fun hdux.hasDerivAt
      (hasDerivAt_mul_fun (hvx.hasDerivAt.const_mul (3 / 2 : ℝ)) hdvx.hasDerivAt)).congr_deriv
      (by ring)
  exact (hd.congr_of_eventuallyEq hdx).deriv

private lemma deriv_sigmaNegOne_fst_eq {v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hv : ContDiffOn ℝ 1 v s) {x : ℝ} (hx : x ∈ s) :
    deriv (sigmaNegOne v).1 x = -deriv v x := by
  have h1 : (sigmaNegOne v).1 =ᶠ[𝓝 x] fun y ↦ -v y := by
    filter_upwards with y; exact sigmaNegOne_fst_apply v y
  have hvx : DifferentiableAt ℝ v x :=
    (hv.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  exact (hvx.hasDerivAt.neg.congr_of_eventuallyEq h1).deriv

private lemma deriv_sigmaNegOne_snd_eq (v : ℝ → ℝ) (x : ℝ) :
    deriv (sigmaNegOne v).2 x = 0 := by
  have h2 : (sigmaNegOne v).2 = fun _ ↦ (2 : ℝ) := by
    ext y; exact sigmaNegOne_snd_apply v y
  rw [h2, deriv_const]

private lemma deriv_sigmaZero_fst_eq {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 2 u s) {x : ℝ} (hx : x ∈ s) :
    deriv (sigmaZero u v).1 x = 3 * deriv u x + x * deriv (deriv u) x := by
  have hux : DifferentiableAt ℝ u x :=
    ((hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hdux : DifferentiableAt ℝ (deriv u) x :=
    ((hu.deriv_of_isOpen (m := 1) hs (by norm_num)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have heq : (sigmaZero u v).1 =ᶠ[𝓝 x] fun y ↦ 2 * u y + y * deriv u y := by
    filter_upwards with y; exact sigmaZero_fst_apply u v y
  have hd : HasDerivAt (fun y ↦ 2 * u y + y * deriv u y)
      (2 * deriv u x + (deriv u x + x * deriv (deriv u) x)) x :=
    hasDerivAt_add_fun (hux.hasDerivAt.const_mul 2)
      (((hasDerivAt_id x).fun_mul hdux.hasDerivAt).congr_deriv (by simp [id_eq]))
  rw [(hd.congr_of_eventuallyEq heq).deriv]
  ring

private lemma deriv_sigmaZero_snd_eq {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hv : ContDiffOn ℝ 2 v s) {x : ℝ} (hx : x ∈ s) :
    deriv (sigmaZero u v).2 x = 2 * deriv v x + x * deriv (deriv v) x := by
  have hvx : DifferentiableAt ℝ v x :=
    ((hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hdvx : DifferentiableAt ℝ (deriv v) x :=
    ((hv.deriv_of_isOpen (m := 1) hs (by norm_num)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have heq : (sigmaZero u v).2 =ᶠ[𝓝 x] fun y ↦ v y + y * deriv v y := by
    filter_upwards with y; exact sigmaZero_snd_apply u v y
  have hd : HasDerivAt (fun y ↦ v y + y * deriv v y)
      (deriv v x + (deriv v x + x * deriv (deriv v) x)) x :=
    hasDerivAt_add_fun hvx.hasDerivAt
      (((hasDerivAt_id x).fun_mul hdvx.hasDerivAt).congr_deriv (by simp [id_eq]))
  rw [(hd.congr_of_eventuallyEq heq).deriv]
  ring

/-- Commutation of the first two DWW symmetries: $[\mathcal{K}_1, \mathcal{K}_2] = 0$ on an open
set `s` with $u \in C^4(s)$ and $v \in C^6(s)$. -/
theorem fieldLieBracket_flowK1_flowK2 {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 4 u s) (hv : ContDiffOn ℝ 6 v s) {x : ℝ} (hx : x ∈ s) :
    (fieldLieBracket flowK1 flowK2 u v).1 x = 0 ∧
      (fieldLieBracket flowK1 flowK2 u v).2 x = 0 := by
  have hu2 : ContDiffOn ℝ 2 u s := hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
  have hu1 : ContDiffOn ℝ 1 u s := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
  have hv4 : ContDiffOn ℝ 4 v s := hv.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 6)
  have hv3 : ContDiffOn ℝ 3 v s := hv.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 6)
  have hv1 : ContDiffOn ℝ 1 v s := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 6)
  have hK1_reg := flowK1_contDiffOn hs hu2 hv4
  have hK2_reg := flowK2_contDiffOn hs hu hv
  have hK2_K1 := flowK2_directionalDeriv hs hu1 hv3 hK1_reg.1 hK1_reg.2 hx
  have hK1_K2 := flowK1_directionalDeriv hs hu1 hv1 hK2_reg.1 hK2_reg.2 hx
  have hK2_1_d := deriv_flowK2_fst_eq hs hu2 hv4 hx
  have hK2_2_d := deriv_flowK2_snd_eq hs hu2 (hv.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 6)) hx
  have hd4_1 : deriv (deriv (deriv (deriv v))) x = deriv (deriv (deriv (flowK1 u v).2)) x := by
    refine (deriv3_of_eqOn hs (fun y _ ↦ flowK1_snd_apply u v y) hx).symm
  have hd2_1 : deriv (deriv u) x = deriv (flowK1 u v).1 x :=
    (deriv_of_eqOn hs (fun y _ ↦ flowK1_fst_apply u v y) hx).symm
  have hd2_2 : deriv (deriv v) x = deriv (flowK1 u v).2 x :=
    (deriv_of_eqOn hs (fun y _ ↦ flowK1_snd_apply u v y) hx).symm
  rw [fieldLieBracket_fst_apply, fieldLieBracket_snd_apply, hK2_K1.1, hK2_K1.2,
    hK1_K2.1, hK1_K2.2, hK2_1_d, hK2_2_d, flowK1_fst_apply, flowK1_snd_apply,
    ← hd4_1, ← hd2_1, ← hd2_2]
  exact ⟨by ring, by ring⟩

/-- Master-symmetry bracket $[\sigma_{-1}, \mathcal{K}_1] = 0$ on an open set `s` with
$u, v \in C^1(s)$. -/
theorem fieldLieBracket_sigmaNegOne_flowK1 {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 1 u s) (hv : ContDiffOn ℝ 1 v s) {x : ℝ} (hx : x ∈ s) :
    (fieldLieBracket (fun _ w ↦ sigmaNegOne w) flowK1 u v).1 x = 0 ∧
      (fieldLieBracket (fun _ w ↦ sigmaNegOne w) flowK1 u v).2 x = 0 := by
  have hS := sigmaNegOne_contDiffOn hv
  have hK1_S := flowK1_directionalDeriv hs hu hv hS.1
    (hS.2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)) hx
  have hS_K1 := sigmaNegOne_directionalDeriv u v (flowK1 u v) x
  have hdx1 := deriv_sigmaNegOne_fst_eq hs hv hx
  have hdx2 := deriv_sigmaNegOne_snd_eq v x
  rw [fieldLieBracket_fst_apply, fieldLieBracket_snd_apply, hK1_S.1, hK1_S.2,
    hS_K1.1, hS_K1.2, hdx1, hdx2, flowK1_snd_apply]
  exact ⟨by ring, by ring⟩

/-- Master-symmetry bracket $[\sigma_0, \mathcal{K}_1] = \mathcal{K}_1$ on an open set `s` with
$u \in C^2(s)$ and $v \in C^4(s)$. -/
theorem fieldLieBracket_sigmaZero_flowK1 {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 2 u s) (hv : ContDiffOn ℝ 4 v s) {x : ℝ} (hx : x ∈ s) :
    (fieldLieBracket sigmaZero flowK1 u v).1 x = (flowK1 u v).1 x ∧
      (fieldLieBracket sigmaZero flowK1 u v).2 x = (flowK1 u v).2 x := by
  have hu1 : ContDiffOn ℝ 1 u s := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hv1 : ContDiffOn ℝ 1 v s := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
  have hv2 : ContDiffOn ℝ 2 v s := hv.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
  have hS := sigmaZero_contDiffOn hs hu hv
  have hK1_reg := flowK1_contDiffOn hs hu (hv.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 4))
  have hK1_S := flowK1_directionalDeriv hs hu1 hv1 hS.1
    (hS.2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)) hx
  have hS_K1 := sigmaZero_directionalDeriv hs hu1 hv1 hK1_reg.1
    (hK1_reg.2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)) hx
  have hd1 := deriv_sigmaZero_fst_eq (v := v) hs hu hx
  have hd2 := deriv_sigmaZero_snd_eq (u := u) hs hv2 hx
  have hdK1_1 : deriv (flowK1 u v).1 x = deriv (deriv u) x :=
    deriv_of_eqOn hs (fun y _ ↦ flowK1_fst_apply u v y) hx
  have hdK1_2 : deriv (flowK1 u v).2 x = deriv (deriv v) x :=
    deriv_of_eqOn hs (fun y _ ↦ flowK1_snd_apply u v y) hx
  rw [fieldLieBracket_fst_apply, fieldLieBracket_snd_apply, hK1_S.1, hK1_S.2,
    hS_K1.1, hS_K1.2, hd1, hd2, hdK1_1, hdK1_2, flowK1_fst_apply, flowK1_snd_apply]
  exact ⟨by ring, by ring⟩

private lemma deriv_sigmaOne_fst_eq {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 2 u s) (hv : ContDiffOn ℝ 4 v s) {x : ℝ} (hx : x ∈ s) :
    deriv (sigmaOne u v).1 x =
      deriv (deriv (deriv v)) x + (1 / 4 : ℝ) * x * deriv (deriv (deriv (deriv v))) x +
        (deriv u x * v x + 2 * u x * deriv v x +
          x * (deriv u x * deriv v x + u x * deriv (deriv v) x)) +
        (1 / 2 : ℝ) *
          (v x * deriv u x + x * (deriv v x * deriv u x + v x * deriv (deriv u) x)) := by
  have hu1 : ContDiffOn ℝ 1 u s := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hv1 : ContDiffOn ℝ 1 v s := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
  have hdu1 := hu.deriv_of_isOpen (m := 1) hs (by norm_num)
  have hdv3 := hv.deriv_of_isOpen (m := 3) hs (by norm_num)
  have hd2v2 := hdv3.deriv_of_isOpen (m := 2) hs (by norm_num)
  have hd3v1 := hd2v2.deriv_of_isOpen (m := 1) hs (by norm_num)
  have hux : DifferentiableAt ℝ u x :=
    (hu1.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hvx : DifferentiableAt ℝ v x :=
    (hv1.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hdux : DifferentiableAt ℝ (deriv u) x :=
    (hdu1.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hdvx : DifferentiableAt ℝ (deriv v) x :=
    ((hdv3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hd2vx : DifferentiableAt ℝ (deriv (deriv v)) x :=
    ((hd2v2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hd3vx : DifferentiableAt ℝ (deriv (deriv (deriv v))) x :=
    (hd3v1.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  have t1 := hd2vx.hasDerivAt.const_mul (3 / 4 : ℝ)
  have t2 := hasDerivAt_mul_fun (hid.const_mul (1 / 4 : ℝ)) hd3vx.hasDerivAt
  have t3 := hasDerivAt_mul_fun hux.hasDerivAt hvx.hasDerivAt
  have t4 := hasDerivAt_mul_fun (hasDerivAt_mul_fun hid hux.hasDerivAt) hdvx.hasDerivAt
  have t5 := hasDerivAt_mul_fun
    ((hasDerivAt_mul_fun hid hvx.hasDerivAt).const_mul (1 / 2 : ℝ)) hdux.hasDerivAt
  have hsum : HasDerivAt (fun y ↦
      (3 / 4 : ℝ) * deriv (deriv v) y + (1 / 4 : ℝ) * y * deriv (deriv (deriv v)) y +
        u y * v y + y * u y * deriv v y + (1 / 2 : ℝ) * (y * v y) * deriv u y)
      (deriv (deriv (deriv v)) x + (1 / 4 : ℝ) * x * deriv (deriv (deriv (deriv v))) x +
        (deriv u x * v x + 2 * u x * deriv v x +
          x * (deriv u x * deriv v x + u x * deriv (deriv v) x)) +
        (1 / 2 : ℝ) *
          (v x * deriv u x + x * (deriv v x * deriv u x + v x * deriv (deriv u) x))) x :=
    (hasDerivAt_add_fun (hasDerivAt_add_fun (hasDerivAt_add_fun (hasDerivAt_add_fun t1 t2) t3)
      t4) t5).congr_deriv (by ring)
  have heq' : (sigmaOne u v).1 =ᶠ[𝓝 x] fun y ↦
      (3 / 4 : ℝ) * deriv (deriv v) y + (1 / 4 : ℝ) * y * deriv (deriv (deriv v)) y +
        u y * v y + y * u y * deriv v y + (1 / 2 : ℝ) * (y * v y) * deriv u y := by
    filter_upwards with y; rw [sigmaOne_fst_apply]; ring
  exact (hsum.congr_of_eventuallyEq heq').deriv

private lemma deriv_sigmaOne_snd_eq {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 2 u s) (hv : ContDiffOn ℝ 2 v s) {x : ℝ} (hx : x ∈ s) :
    deriv (sigmaOne u v).2 x =
      3 * deriv u x + x * deriv (deriv u) x +
        (3 / 2 : ℝ) * (v x * deriv v x + x * (deriv v x * deriv v x + v x * deriv (deriv v) x)) +
        2 * v x * deriv v x := by
  have hu1 : ContDiffOn ℝ 1 u s := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hv1 : ContDiffOn ℝ 1 v s := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hux : DifferentiableAt ℝ u x :=
    (hu1.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hvx : DifferentiableAt ℝ v x :=
    (hv1.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hdux : DifferentiableAt ℝ (deriv u) x :=
    ((hu.deriv_of_isOpen (m := 1) hs (by norm_num)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hdvx : DifferentiableAt ℝ (deriv v) x :=
    ((hv.deriv_of_isOpen (m := 1) hs (by norm_num)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  have s1 := hasDerivAt_mul_fun hid hdux.hasDerivAt
  have s2 := hasDerivAt_mul_fun
    ((hasDerivAt_mul_fun hid hvx.hasDerivAt).const_mul (3 / 2 : ℝ)) hdvx.hasDerivAt
  have s3 := hasDerivAt_sq_fun hvx.hasDerivAt
  have s4 := hux.hasDerivAt.const_mul 2
  have hsum : HasDerivAt (fun y ↦
      y * deriv u y + (3 / 2 : ℝ) * (y * v y) * deriv v y + v y ^ 2 + 2 * u y)
      (3 * deriv u x + x * deriv (deriv u) x +
        (3 / 2 : ℝ) * (v x * deriv v x + x * (deriv v x * deriv v x + v x * deriv (deriv v) x)) +
        2 * v x * deriv v x) x :=
    (hasDerivAt_add_fun (hasDerivAt_add_fun (hasDerivAt_add_fun s1 s2) s3) s4).congr_deriv
      (by ring)
  have heq' : (sigmaOne u v).2 =ᶠ[𝓝 x] fun y ↦
      y * deriv u y + (3 / 2 : ℝ) * (y * v y) * deriv v y + v y ^ 2 + 2 * u y := by
    filter_upwards with y; rw [sigmaOne_snd_apply]; ring
  exact (hsum.congr_of_eventuallyEq heq').deriv

private lemma deriv3_sigmaZero_snd_eq {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hv : ContDiffOn ℝ 4 v s) {x : ℝ} (hx : x ∈ s) :
    deriv (deriv (deriv (sigmaZero u v).2)) x =
      4 * deriv (deriv (deriv v)) x + x * deriv (deriv (deriv (deriv v))) x := by
  have hv3 : ContDiffOn ℝ 3 v s := hv.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have hdv3 : ContDiffOn ℝ 3 (deriv v) s := hv.deriv_of_isOpen (m := 3) hs (by norm_num)
  have hmul3 : deriv (deriv (deriv (fun y ↦ y * deriv v y))) x =
      3 * deriv (deriv (deriv v)) x + x * deriv (deriv (deriv (deriv v))) x :=
    deriv_mul_id_C3 hs hdv3 hx
  have hg3 : ContDiffOn ℝ 3 (fun y ↦ y * deriv v y) s := contDiffOn_id.mul hdv3
  have heq : (sigmaZero u v).2 = fun z ↦ v z + 1 * (z * deriv v z) := by
    ext z; rw [sigmaZero_snd_apply, one_mul]
  rw [heq, deriv3_add_smul_fun hs hv3 hg3 hx 1, one_mul, hmul3]
  ring

/-- Master-symmetry bracket $[\sigma_1, \mathcal{K}_1] = \mathcal{K}_2$ on an open set `s` with
$u \in C^4(s)$ and $v \in C^6(s)$. -/
theorem fieldLieBracket_sigmaOne_flowK1 {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 4 u s) (hv : ContDiffOn ℝ 6 v s) {x : ℝ} (hx : x ∈ s) :
    (fieldLieBracket sigmaOne flowK1 u v).1 x = (flowK2 u v).1 x ∧
      (fieldLieBracket sigmaOne flowK1 u v).2 x = (flowK2 u v).2 x := by
  have hu2 : ContDiffOn ℝ 2 u s := hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
  have hu1 : ContDiffOn ℝ 1 u s := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
  have hv4 : ContDiffOn ℝ 4 v s := hv.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 6)
  have hv3 : ContDiffOn ℝ 3 v s := hv.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 6)
  have hv2 : ContDiffOn ℝ 2 v s := hv.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 6)
  have hv1 : ContDiffOn ℝ 1 v s := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 6)
  have hS := sigmaOne_contDiffOn hs hu hv
  have hK1_reg := flowK1_contDiffOn hs hu2 hv4
  have hK1_S := flowK1_directionalDeriv hs hu1 hv1 hS.1
    (hS.2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)) hx
  have hS_K1 := sigmaOne_directionalDeriv hs hu1 hv3 hK1_reg.1 hK1_reg.2 hx
  have hd1 := deriv_sigmaOne_fst_eq hs hu2 hv4 hx
  have hd2 := deriv_sigmaOne_snd_eq hs hu2 hv2 hx
  have hdK1_1 : deriv (flowK1 u v).1 x = deriv (deriv u) x :=
    deriv_of_eqOn hs (fun y _ ↦ flowK1_fst_apply u v y) hx
  have hdK1_2 : deriv (flowK1 u v).2 x = deriv (deriv v) x :=
    deriv_of_eqOn hs (fun y _ ↦ flowK1_snd_apply u v y) hx
  have hd2K1_2 : deriv (deriv (flowK1 u v).2) x = deriv (deriv (deriv v)) x :=
    deriv2_of_eqOn hs (fun y _ ↦ flowK1_snd_apply u v y) hx
  have hd3K1_2 : deriv (deriv (deriv (flowK1 u v).2)) x = deriv (deriv (deriv (deriv v))) x :=
    deriv3_of_eqOn hs (fun y _ ↦ flowK1_snd_apply u v y) hx
  rw [fieldLieBracket_fst_apply, fieldLieBracket_snd_apply, hK1_S.1, hK1_S.2,
    hS_K1.1, hS_K1.2, hd1, hd2, hdK1_1, hdK1_2, hd2K1_2, hd3K1_2,
    flowK1_fst_apply, flowK1_snd_apply, flowK2_fst_apply, flowK2_snd_apply]
  exact ⟨by ring, by ring⟩

/-- Master-symmetry bracket $[\sigma_{-1}, \mathcal{K}_2] = 2 \mathcal{K}_1$ on an open set `s`
with $u \in C^1(s)$ and $v \in C^3(s)$. -/
theorem fieldLieBracket_sigmaNegOne_flowK2 {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 1 u s) (hv : ContDiffOn ℝ 3 v s) {x : ℝ} (hx : x ∈ s) :
    (fieldLieBracket (fun _ w ↦ sigmaNegOne w) flowK2 u v).1 x = 2 * (flowK1 u v).1 x ∧
      (fieldLieBracket (fun _ w ↦ sigmaNegOne w) flowK2 u v).2 x = 2 * (flowK1 u v).2 x := by
  have hv1 : ContDiffOn ℝ 1 v s := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hS := sigmaNegOne_contDiffOn hv1
  have hK2_S := flowK2_directionalDeriv hs hu hv hS.1 hS.2 hx
  have hS_K2 := sigmaNegOne_directionalDeriv u v (flowK2 u v) x
  have hd3S2 : deriv (deriv (deriv (sigmaNegOne v).2)) x = 0 := by
    have h2 : (sigmaNegOne v).2 = fun _ ↦ (2 : ℝ) := by
      ext y; exact sigmaNegOne_snd_apply v y
    rw [h2]
    have h0 : deriv (fun _ : ℝ ↦ (2 : ℝ)) = fun _ ↦ 0 := funext fun y ↦ deriv_const y 2
    rw [h0]
    have h0' : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun y ↦ deriv_const y 0
    rw [h0', deriv_const]
  have hd1S1 := deriv_sigmaNegOne_fst_eq hs hv1 hx
  have hd1S2 := deriv_sigmaNegOne_snd_eq v x
  rw [fieldLieBracket_fst_apply, fieldLieBracket_snd_apply, hK2_S.1, hK2_S.2,
    hS_K2.1, hS_K2.2, hd3S2, hd1S1, hd1S2, sigmaNegOne_fst_apply, sigmaNegOne_snd_apply,
    flowK2_snd_apply, flowK1_fst_apply, flowK1_snd_apply]
  exact ⟨by ring, by ring⟩

/-- Master-symmetry bracket $[\sigma_0, \mathcal{K}_2] = 2 \mathcal{K}_2$ on an open set `s` with
$u \in C^2(s)$ and $v \in C^4(s)$. -/
theorem fieldLieBracket_sigmaZero_flowK2 {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 2 u s) (hv : ContDiffOn ℝ 4 v s) {x : ℝ} (hx : x ∈ s) :
    (fieldLieBracket sigmaZero flowK2 u v).1 x = 2 * (flowK2 u v).1 x ∧
      (fieldLieBracket sigmaZero flowK2 u v).2 x = 2 * (flowK2 u v).2 x := by
  have hu1 : ContDiffOn ℝ 1 u s := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hv3 : ContDiffOn ℝ 3 v s := hv.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have hv2 : ContDiffOn ℝ 2 v s := hv.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
  have hv1 : ContDiffOn ℝ 1 v s := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
  have hdu1 : ContDiffOn ℝ 1 (deriv u) s := hu.deriv_of_isOpen (m := 1) hs (by norm_num)
  have hdv3 : ContDiffOn ℝ 3 (deriv v) s := hv.deriv_of_isOpen (m := 3) hs (by norm_num)
  have hdv1 : ContDiffOn ℝ 1 (deriv v) s := hdv3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hS := sigmaZero_contDiffOn hs hu hv
  have hK2_S := flowK2_directionalDeriv hs hu1 hv3 hS.1 hS.2 hx
  have hK2_1 : ContDiffOn ℝ 1 (flowK2 u v).1 s ∧ ContDiffOn ℝ 1 (flowK2 u v).2 s := by
    have hd2v2 : ContDiffOn ℝ 2 (deriv (deriv v)) s :=
      hdv3.deriv_of_isOpen (m := 2) hs (by norm_num)
    have hd3v1 : ContDiffOn ℝ 1 (deriv (deriv (deriv v))) s :=
      hd2v2.deriv_of_isOpen (m := 1) hs (by norm_num)
    exact ⟨(((contDiffOn_const.mul hd3v1).add (hu1.mul hdv1)).add
        ((contDiffOn_const.mul hv1).mul hdu1)).congr fun y _ ↦ flowK2_fst_apply u v y,
      (hdu1.add ((contDiffOn_const.mul hv1).mul hdv1)).congr fun y _ ↦ flowK2_snd_apply u v y⟩
  have hS_K2 := sigmaZero_directionalDeriv hs hu1 hv1 hK2_1.1 hK2_1.2 hx
  have hd1S1 := deriv_sigmaZero_fst_eq (v := v) hs hu hx
  have hd1S2 := deriv_sigmaZero_snd_eq (u := u) hs hv2 hx
  have hd3S2 := deriv3_sigmaZero_snd_eq (u := u) hs hv hx
  have hdK2_1 := deriv_flowK2_fst_eq hs hu hv hx
  have hdK2_2 := deriv_flowK2_snd_eq hs hu hv2 hx
  rw [fieldLieBracket_fst_apply, fieldLieBracket_snd_apply, hK2_S.1, hK2_S.2,
    hS_K2.1, hS_K2.2, hd1S1, hd1S2, hd3S2, hdK2_1, hdK2_2, sigmaZero_fst_apply,
    sigmaZero_snd_apply, flowK2_fst_apply, flowK2_snd_apply]
  exact ⟨by ring, by ring⟩

/-- Master-symmetry bracket $[\sigma_{-1}, \sigma_0] = \sigma_{-1}$ on an open set `s` with
$u \in C^1(s)$ and $v \in C^1(s)$. -/
theorem fieldLieBracket_sigmaNegOne_sigmaZero {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 1 u s) (hv : ContDiffOn ℝ 1 v s) {x : ℝ} (hx : x ∈ s) :
    (fieldLieBracket (fun _ w ↦ sigmaNegOne w) sigmaZero u v).1 x = (sigmaNegOne v).1 x ∧
      (fieldLieBracket (fun _ w ↦ sigmaNegOne w) sigmaZero u v).2 x = (sigmaNegOne v).2 x := by
  have hSneg := sigmaNegOne_contDiffOn hv
  have h0 := sigmaZero_directionalDeriv hs hu hv hSneg.1
    (hSneg.2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)) hx
  have hneg := sigmaNegOne_directionalDeriv u v (sigmaZero u v) x
  have hd1 := deriv_sigmaNegOne_fst_eq hs hv hx
  have hd2 := deriv_sigmaNegOne_snd_eq v x
  rw [fieldLieBracket_fst_apply, fieldLieBracket_snd_apply, h0.1, h0.2, hneg.1, hneg.2,
    hd1, hd2, sigmaNegOne_fst_apply, sigmaNegOne_snd_apply, sigmaZero_snd_apply]
  exact ⟨by ring, by ring⟩

/-- Master-symmetry bracket $[\sigma_{-1}, \sigma_1] = 2 \sigma_0$ on an open set `s` with
$u \in C^1(s)$ and $v \in C^3(s)$. -/
theorem fieldLieBracket_sigmaNegOne_sigmaOne {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 1 u s) (hv : ContDiffOn ℝ 3 v s) {x : ℝ} (hx : x ∈ s) :
    (fieldLieBracket (fun _ w ↦ sigmaNegOne w) sigmaOne u v).1 x = 2 * (sigmaZero u v).1 x ∧
      (fieldLieBracket (fun _ w ↦ sigmaNegOne w) sigmaOne u v).2 x = 2 * (sigmaZero u v).2 x := by
  have hv1 : ContDiffOn ℝ 1 v s := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hSneg := sigmaNegOne_contDiffOn hv1
  have h1 := sigmaOne_directionalDeriv hs hu hv hSneg.1 hSneg.2 hx
  have hneg := sigmaNegOne_directionalDeriv u v (sigmaOne u v) x
  have hd1 := deriv_sigmaNegOne_fst_eq hs hv1 hx
  have hd2_1 := deriv_sigmaNegOne_snd_eq v x
  have hd2_2 : deriv (deriv (sigmaNegOne v).2) x = 0 := by
    have h2 : (sigmaNegOne v).2 = fun _ ↦ (2 : ℝ) := by
      ext y; exact sigmaNegOne_snd_apply v y
    rw [h2, show deriv (fun _ : ℝ ↦ (2 : ℝ)) = fun _ ↦ 0 from funext fun y ↦ deriv_const y 2,
      deriv_const]
  have hd2_3 : deriv (deriv (deriv (sigmaNegOne v).2)) x = 0 := by
    have h2 : (sigmaNegOne v).2 = fun _ ↦ (2 : ℝ) := by
      ext y; exact sigmaNegOne_snd_apply v y
    rw [h2, show deriv (fun _ : ℝ ↦ (2 : ℝ)) = fun _ ↦ 0 from funext fun y ↦ deriv_const y 2,
      show deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun y ↦ deriv_const y 0,
      deriv_const]
  rw [fieldLieBracket_fst_apply, fieldLieBracket_snd_apply, h1.1, h1.2, hneg.1, hneg.2,
    hd1, hd2_1, hd2_2, hd2_3, sigmaNegOne_fst_apply, sigmaNegOne_snd_apply,
    sigmaOne_snd_apply, sigmaZero_fst_apply, sigmaZero_snd_apply]
  exact ⟨by ring, by ring⟩

/-- Master-symmetry bracket $[\sigma_0, \sigma_1] = \sigma_1$ on an open set `s` with
$u \in C^4(s)$ and $v \in C^6(s)$. -/
theorem fieldLieBracket_sigmaZero_sigmaOne {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 4 u s) (hv : ContDiffOn ℝ 6 v s) {x : ℝ} (hx : x ∈ s) :
    (fieldLieBracket sigmaZero sigmaOne u v).1 x = (sigmaOne u v).1 x ∧
      (fieldLieBracket sigmaZero sigmaOne u v).2 x = (sigmaOne u v).2 x := by
  have hu2 : ContDiffOn ℝ 2 u s := hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
  have hu1 : ContDiffOn ℝ 1 u s := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)
  have hv4 : ContDiffOn ℝ 4 v s := hv.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 6)
  have hv3 : ContDiffOn ℝ 3 v s := hv.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 6)
  have hv2 : ContDiffOn ℝ 2 v s := hv.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 6)
  have hv1 : ContDiffOn ℝ 1 v s := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 6)
  have hdv3 : ContDiffOn ℝ 3 (deriv v) s := hv.deriv_of_isOpen (m := 3) hs (by norm_num)
  have hS0 := sigmaZero_contDiffOn hs hu2 hv4
  have hS1 := sigmaOne_contDiffOn hs hu hv
  have h1_0 := sigmaOne_directionalDeriv hs hu1 hv3 hS0.1 hS0.2 hx
  have h0_1 := sigmaZero_directionalDeriv hs hu1 hv1 hS1.1
    (hS1.2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)) hx
  have hdS0_1 := deriv_sigmaZero_fst_eq (v := v) hs hu2 hx
  have hdS0_2 := deriv_sigmaZero_snd_eq (u := u) hs hv2 hx
  have hd2S0_2 : deriv (deriv (sigmaZero u v).2) x =
      3 * deriv (deriv v) x + x * deriv (deriv (deriv v)) x := by
    have hmul2 : deriv (deriv (fun y ↦ y * deriv v y)) x =
        2 * deriv (deriv v) x + x * deriv (deriv (deriv v)) x :=
      deriv_mul_id_C2 hs (hdv3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) hx
    have hg2 : ContDiffOn ℝ 2 (fun y ↦ y * deriv v y) s :=
      contDiffOn_id.mul (hdv3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
    have heq : (sigmaZero u v).2 = fun z ↦ v z + 1 * (z * deriv v z) := by
      ext z; rw [sigmaZero_snd_apply, one_mul]
    rw [heq, deriv2_add_smul_fun hs hv2 hg2 hx 1, one_mul, hmul2]
    ring
  have hd3S0_2 := deriv3_sigmaZero_snd_eq (u := u) hs hv4 hx
  have hdS1_1 := deriv_sigmaOne_fst_eq hs hu2 hv4 hx
  have hdS1_2 := deriv_sigmaOne_snd_eq hs hu2 hv2 hx
  rw [fieldLieBracket_fst_apply, fieldLieBracket_snd_apply, h1_0.1, h1_0.2, h0_1.1, h0_1.2,
    hdS0_1, hdS0_2, hd2S0_2, hd3S0_2, hdS1_1, hdS1_2, sigmaZero_fst_apply, sigmaZero_snd_apply,
    sigmaOne_fst_apply, sigmaOne_snd_apply]
  exact ⟨by ring, by ring⟩

end Papers.arxiv_2106_07388

end
