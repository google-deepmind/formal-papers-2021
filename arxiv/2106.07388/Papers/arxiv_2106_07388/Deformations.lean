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
# Nonhomogeneous Deformations of the DWW Equation and Stationary Flows

Formalization of the three nonhomogeneous Hamiltonian deformations `(2.12a)`, `(2.12b)`, `(2.12c)`
of the Dispersive Water Wave (DWW) equation by its local master symmetries
$\sigma_{-1}, \sigma_0, \sigma_1$, their tri-Hamiltonian representations via
$\pi_0(\gamma_2 + \zeta)$, $\pi_1(\gamma_1 + \zeta)$, and $\pi_2(\gamma_0 + \zeta)$, and their
stationary flows (`arXiv:2106.07388v2`, lines 257–326, 347–367, and 393–408 of `main.tex`).

## Main declarations

- Time-dependent nonhomogeneous DWW PDEs:
  `Papers.arxiv_2106_07388.IsDeformedDWW1On`,
  `Papers.arxiv_2106_07388.IsDeformedDWW2On`,
  `Papers.arxiv_2106_07388.IsDeformedDWW3On`
- Tri-Hamiltonian PDE reformulations:
  `Papers.arxiv_2106_07388.isDeformedDWW1On_iff_pi0`,
  `Papers.arxiv_2106_07388.isDeformedDWW2On_iff_pi1`,
  `Papers.arxiv_2106_07388.isDeformedDWW3On_iff_pi2`
- Stationary flow predicates and equivalences:
  `Papers.arxiv_2106_07388.IsStationaryDeformedDWW1On`,
  `Papers.arxiv_2106_07388.IsStationaryDeformedDWW2On`,
  `Papers.arxiv_2106_07388.IsStationaryDeformedDWW3On`,
  `Papers.arxiv_2106_07388.isDeformedDWW1On_constTime_iff`,
  `Papers.arxiv_2106_07388.isDeformedDWW2On_constTime_iff`,
  `Papers.arxiv_2106_07388.isDeformedDWW3On_constTime_iff`,
  `Papers.arxiv_2106_07388.isStationaryDeformedDWW1On_iff_pi0`,
  `Papers.arxiv_2106_07388.isStationaryDeformedDWW2On_iff_pi1`,
  `Papers.arxiv_2106_07388.isStationaryDeformedDWW3On_iff_pi2`

## Source correspondence

- `main.tex`, and surrounding stationary-flow derivations (lines 257–408 of
  `arXiv:2106.07388v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_07388

open Filter Set
open scoped Topology

private lemma hasDerivAt_add_fun {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y + g y) (f' + g') x :=
  hf.fun_add hg

private lemma deriv_add_fun_eq {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (fun y ↦ f y + g y) x = deriv f x + deriv g x :=
  (hasDerivAt_add_fun hf.hasDerivAt hg.hasDerivAt).deriv

private lemma deriv_add_eqOn {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 1 f s) (hg : ContDiffOn ℝ 1 g s) :
    EqOn (deriv (fun y ↦ f y + g y)) (fun x ↦ deriv f x + deriv g x) s := by
  intro x hx
  have hfx : DifferentiableAt ℝ f x := (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hgx : DifferentiableAt ℝ g x := (hg.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  exact deriv_add_fun_eq hfx hgx

private lemma deriv3_add_fun_eq {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 3 f s) (hg : ContDiffOn ℝ 3 g s) {x : ℝ} (hx : x ∈ s) :
    deriv (deriv (deriv (fun y ↦ f y + g y))) x =
      deriv (deriv (deriv f)) x + deriv (deriv (deriv g)) x := by
  have hf1 : ContDiffOn ℝ 1 f s := hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hg1 : ContDiffOn ℝ 1 g s := hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hdf : ContDiffOn ℝ 2 (deriv f) s := hf.deriv_of_isOpen (m := 2) hs (by norm_num)
  have hdg : ContDiffOn ℝ 2 (deriv g) s := hg.deriv_of_isOpen (m := 2) hs (by norm_num)
  have hd2f : ContDiffOn ℝ 1 (deriv (deriv f)) s := hdf.deriv_of_isOpen (m := 1) hs (by norm_num)
  have hd2g : ContDiffOn ℝ 1 (deriv (deriv g)) s := hdg.deriv_of_isOpen (m := 1) hs (by norm_num)
  have heq1 : deriv (fun y ↦ f y + g y) =ᶠ[𝓝 x] fun y ↦ deriv f y + deriv g y :=
    eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hx, deriv_add_eqOn hs hf1 hg1⟩
  have heq2 : deriv (deriv (fun y ↦ f y + g y)) =ᶠ[𝓝 x]
      fun y ↦ deriv (deriv f) y + deriv (deriv g) y := by
    refine heq1.deriv.trans ?_
    exact eventuallyEq_iff_exists_mem.mpr
      ⟨s, hs.mem_nhds hx, deriv_add_eqOn hs (hdf.of_le (by norm_num)) (hdg.of_le (by norm_num))⟩
  have hd2fx : DifferentiableAt ℝ (deriv (deriv f)) x :=
    (hd2f.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hd2gx : DifferentiableAt ℝ (deriv (deriv g)) x :=
    (hd2g.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  exact ((hasDerivAt_add_fun hd2fx.hasDerivAt hd2gx.hasDerivAt).congr_of_eventuallyEq heq2).deriv

private lemma pi0_add_eq {v : ℝ → ℝ} {g₁ g₂ : (ℝ → ℝ) × (ℝ → ℝ)} {x : ℝ}
    (hv : DifferentiableAt ℝ v x)
    (hg1_1 : DifferentiableAt ℝ g₁.1 x) (hg2_1 : DifferentiableAt ℝ g₂.1 x)
    (hg1_2 : DifferentiableAt ℝ g₁.2 x) (hg2_2 : DifferentiableAt ℝ g₂.2 x) :
    (pi0 v (fun y ↦ g₁.1 y + g₂.1 y, fun y ↦ g₁.2 y + g₂.2 y)).1 x =
        (pi0 v g₁).1 x + (pi0 v g₂).1 x ∧
      (pi0 v (fun y ↦ g₁.1 y + g₂.1 y, fun y ↦ g₁.2 y + g₂.2 y)).2 x =
        (pi0 v g₁).2 x + (pi0 v g₂).2 x := by
  have hsum1 : DifferentiableAt ℝ (g₁.1 + g₂.1) x := hg1_1.add hg2_1
  rw [pi0_fst_eq_of_differentiableAt hv hsum1, pi0_fst_eq_of_differentiableAt hv hg1_1,
    pi0_fst_eq_of_differentiableAt hv hg2_1, pi0_snd_apply, pi0_snd_apply, pi0_snd_apply]
  change -(v x * deriv (fun y ↦ g₁.1 y + g₂.1 y) x +
      (1 / 2 : ℝ) * deriv v x * (g₁.1 x + g₂.1 x)) +
      deriv (fun y ↦ g₁.2 y + g₂.2 y) x = _ ∧
    deriv (fun y ↦ g₁.1 y + g₂.1 y) x = deriv g₁.1 x + deriv g₂.1 x
  rw [deriv_add_fun_eq hg1_1 hg2_1, deriv_add_fun_eq hg1_2 hg2_2]
  exact ⟨by ring, rfl⟩

private lemma pi1_add_eq {u : ℝ → ℝ} {g₁ g₂ : (ℝ → ℝ) × (ℝ → ℝ)} {s : Set ℝ} {x : ℝ}
    (hs : IsOpen s) (hu : DifferentiableAt ℝ u x)
    (hg1_1 : ContDiffOn ℝ 3 g₁.1 s) (hg2_1 : ContDiffOn ℝ 3 g₂.1 s)
    (hg1_2 : DifferentiableAt ℝ g₁.2 x) (hg2_2 : DifferentiableAt ℝ g₂.2 x) (hx : x ∈ s) :
    (pi1 u (fun y ↦ g₁.1 y + g₂.1 y, fun y ↦ g₁.2 y + g₂.2 y)).1 x =
        (pi1 u g₁).1 x + (pi1 u g₂).1 x ∧
      (pi1 u (fun y ↦ g₁.1 y + g₂.1 y, fun y ↦ g₁.2 y + g₂.2 y)).2 x =
        (pi1 u g₁).2 x + (pi1 u g₂).2 x := by
  have h1_1 : DifferentiableAt ℝ g₁.1 x :=
    ((hg1_1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have h2_1 : DifferentiableAt ℝ g₂.1 x :=
    ((hg2_1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hsum1 : DifferentiableAt ℝ (g₁.1 + g₂.1) x := h1_1.add h2_1
  rw [pi1_fst_eq_of_differentiableAt hu hsum1, pi1_fst_eq_of_differentiableAt hu h1_1,
    pi1_fst_eq_of_differentiableAt hu h2_1, pi1_snd_apply, pi1_snd_apply, pi1_snd_apply]
  change (1 / 4 : ℝ) * deriv (deriv (deriv (fun y ↦ g₁.1 y + g₂.1 y))) x +
      u x * deriv (fun y ↦ g₁.1 y + g₂.1 y) x + (1 / 2 : ℝ) * deriv u x * (g₁.1 x + g₂.1 x) = _ ∧
    deriv (fun y ↦ g₁.2 y + g₂.2 y) x = deriv g₁.2 x + deriv g₂.2 x
  rw [deriv3_add_fun_eq hs hg1_1 hg2_1 hx, deriv_add_fun_eq h1_1 h2_1,
    deriv_add_fun_eq hg1_2 hg2_2]
  exact ⟨by ring, rfl⟩

private lemma pi2_add_eq {u v : ℝ → ℝ} {g₁ g₂ : (ℝ → ℝ) × (ℝ → ℝ)} {s : Set ℝ} {x : ℝ}
    (hs : IsOpen s) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hg1_1 : ContDiffOn ℝ 3 g₁.1 s) (hg2_1 : ContDiffOn ℝ 3 g₂.1 s)
    (hg1_2 : ContDiffOn ℝ 3 g₁.2 s) (hg2_2 : ContDiffOn ℝ 3 g₂.2 s) (hx : x ∈ s) :
    (pi2 u v (fun y ↦ g₁.1 y + g₂.1 y, fun y ↦ g₁.2 y + g₂.2 y)).1 x =
        (pi2 u v g₁).1 x + (pi2 u v g₂).1 x ∧
      (pi2 u v (fun y ↦ g₁.1 y + g₂.1 y, fun y ↦ g₁.2 y + g₂.2 y)).2 x =
        (pi2 u v g₁).2 x + (pi2 u v g₂).2 x := by
  have h1_1 : DifferentiableAt ℝ g₁.1 x :=
    ((hg1_1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have h2_1 : DifferentiableAt ℝ g₂.1 x :=
    ((hg2_1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have h1_2 : DifferentiableAt ℝ g₁.2 x :=
    ((hg1_2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have h2_2 : DifferentiableAt ℝ g₂.2 x :=
    ((hg2_2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hsum1 : DifferentiableAt ℝ (g₁.1 + g₂.1) x := h1_1.add h2_1
  have hsum2 : DifferentiableAt ℝ (g₁.2 + g₂.2) x := h1_2.add h2_2
  rw [pi2_fst_eq_of_differentiableAt hu hsum2, pi2_fst_eq_of_differentiableAt hu h1_2,
    pi2_fst_eq_of_differentiableAt hu h2_2,
    pi2_snd_eq_of_differentiableAt hu hv hsum1 hsum2,
    pi2_snd_eq_of_differentiableAt hu hv h1_1 h1_2,
    pi2_snd_eq_of_differentiableAt hu hv h2_1 h2_2]
  change (1 / 4 : ℝ) * deriv (deriv (deriv (fun y ↦ g₁.2 y + g₂.2 y))) x +
      u x * deriv (fun y ↦ g₁.2 y + g₂.2 y) x + (1 / 2 : ℝ) * deriv u x * (g₁.2 x + g₂.2 x) = _ ∧
    (1 / 4 : ℝ) * deriv (deriv (deriv (fun y ↦ g₁.1 y + g₂.1 y))) x +
      u x * deriv (fun y ↦ g₁.1 y + g₂.1 y) x + (1 / 2 : ℝ) * deriv u x * (g₁.1 x + g₂.1 x) +
      v x * deriv (fun y ↦ g₁.2 y + g₂.2 y) x + (1 / 2 : ℝ) * deriv v x * (g₁.2 x + g₂.2 x) = _
  rw [deriv3_add_fun_eq hs hg1_2 hg2_2 hx, deriv_add_fun_eq h1_2 h2_2,
    deriv3_add_fun_eq hs hg1_1 hg2_1 hx, deriv_add_fun_eq h1_1 h2_1]
  exact ⟨by ring, by ring⟩

/-! ### 1. Nonhomogeneous Deformations `(2.12a)`, `(2.12b)`, `(2.12c)` -/

/-- First nonhomogeneous deformation `(2.12a)` of the DWW equation on open domains `T, X ⊆ ℝ`:
$(u, v)_t = \mathcal{K}_2 + \sigma_{-1} = \pi_0(\gamma_2 + \zeta)$. -/
def IsDeformedDWW1On (u v : ℝ → ℝ → ℝ) (T X : Set ℝ) : Prop :=
  IsOpen T ∧ IsOpen X ∧
    (∀ t ∈ T, ContDiffOn ℝ 1 (u t) X ∧ ContDiffOn ℝ 3 (v t) X) ∧
    (∀ x ∈ X, DifferentiableOn ℝ (fun t ↦ u t x) T ∧ DifferentiableOn ℝ (fun t ↦ v t x) T) ∧
    ∀ t ∈ T, ∀ x ∈ X,
      deriv (fun s ↦ u s x) t = (flowK2 (u t) (v t)).1 x + (sigmaNegOne (v t)).1 x ∧
      deriv (fun s ↦ v s x) t = (flowK2 (u t) (v t)).2 x + (sigmaNegOne (v t)).2 x

lemma isDeformedDWW1On_def (u v : ℝ → ℝ → ℝ) (T X : Set ℝ) :
    IsDeformedDWW1On u v T X =
      (IsOpen T ∧ IsOpen X ∧
        (∀ t ∈ T, ContDiffOn ℝ 1 (u t) X ∧ ContDiffOn ℝ 3 (v t) X) ∧
        (∀ x ∈ X, DifferentiableOn ℝ (fun t ↦ u t x) T ∧
          DifferentiableOn ℝ (fun t ↦ v t x) T) ∧
        ∀ t ∈ T, ∀ x ∈ X,
          deriv (fun s ↦ u s x) t = (flowK2 (u t) (v t)).1 x + (sigmaNegOne (v t)).1 x ∧
          deriv (fun s ↦ v s x) t = (flowK2 (u t) (v t)).2 x + (sigmaNegOne (v t)).2 x) := by
  rfl

@[simp, grind =]
lemma isDeformedDWW1On_iff {u v : ℝ → ℝ → ℝ} {T X : Set ℝ} :
    IsDeformedDWW1On u v T X ↔
      IsOpen T ∧ IsOpen X ∧
        (∀ t ∈ T, ContDiffOn ℝ 1 (u t) X ∧ ContDiffOn ℝ 3 (v t) X) ∧
        (∀ x ∈ X, DifferentiableOn ℝ (fun t ↦ u t x) T ∧
          DifferentiableOn ℝ (fun t ↦ v t x) T) ∧
        ∀ t ∈ T, ∀ x ∈ X,
          deriv (fun s ↦ u s x) t = (flowK2 (u t) (v t)).1 x + (sigmaNegOne (v t)).1 x ∧
          deriv (fun s ↦ v s x) t = (flowK2 (u t) (v t)).2 x + (sigmaNegOne (v t)).2 x := by
  rfl

/-- Second nonhomogeneous deformation `(2.12b)` of the DWW equation on open domains `T, X ⊆ ℝ`:
$(u, v)_t = \mathcal{K}_2 + \sigma_0 = \pi_1(\gamma_1 + \zeta)$. -/
def IsDeformedDWW2On (u v : ℝ → ℝ → ℝ) (T X : Set ℝ) : Prop :=
  IsOpen T ∧ IsOpen X ∧
    (∀ t ∈ T, ContDiffOn ℝ 1 (u t) X ∧ ContDiffOn ℝ 3 (v t) X) ∧
    (∀ x ∈ X, DifferentiableOn ℝ (fun t ↦ u t x) T ∧ DifferentiableOn ℝ (fun t ↦ v t x) T) ∧
    ∀ t ∈ T, ∀ x ∈ X,
      deriv (fun s ↦ u s x) t = (flowK2 (u t) (v t)).1 x + (sigmaZero (u t) (v t)).1 x ∧
      deriv (fun s ↦ v s x) t = (flowK2 (u t) (v t)).2 x + (sigmaZero (u t) (v t)).2 x

lemma isDeformedDWW2On_def (u v : ℝ → ℝ → ℝ) (T X : Set ℝ) :
    IsDeformedDWW2On u v T X =
      (IsOpen T ∧ IsOpen X ∧
        (∀ t ∈ T, ContDiffOn ℝ 1 (u t) X ∧ ContDiffOn ℝ 3 (v t) X) ∧
        (∀ x ∈ X, DifferentiableOn ℝ (fun t ↦ u t x) T ∧
          DifferentiableOn ℝ (fun t ↦ v t x) T) ∧
        ∀ t ∈ T, ∀ x ∈ X,
          deriv (fun s ↦ u s x) t = (flowK2 (u t) (v t)).1 x + (sigmaZero (u t) (v t)).1 x ∧
          deriv (fun s ↦ v s x) t = (flowK2 (u t) (v t)).2 x + (sigmaZero (u t) (v t)).2 x) := by
  rfl

@[simp, grind =]
lemma isDeformedDWW2On_iff {u v : ℝ → ℝ → ℝ} {T X : Set ℝ} :
    IsDeformedDWW2On u v T X ↔
      IsOpen T ∧ IsOpen X ∧
        (∀ t ∈ T, ContDiffOn ℝ 1 (u t) X ∧ ContDiffOn ℝ 3 (v t) X) ∧
        (∀ x ∈ X, DifferentiableOn ℝ (fun t ↦ u t x) T ∧
          DifferentiableOn ℝ (fun t ↦ v t x) T) ∧
        ∀ t ∈ T, ∀ x ∈ X,
          deriv (fun s ↦ u s x) t = (flowK2 (u t) (v t)).1 x + (sigmaZero (u t) (v t)).1 x ∧
          deriv (fun s ↦ v s x) t = (flowK2 (u t) (v t)).2 x + (sigmaZero (u t) (v t)).2 x := by
  rfl

/-- Third nonhomogeneous deformation `(2.12c)` of the DWW equation on open domains `T, X ⊆ ℝ`:
$(u, v)_t = \mathcal{K}_2 + \sigma_1 = \pi_2(\gamma_0 + \zeta)$. -/
def IsDeformedDWW3On (u v : ℝ → ℝ → ℝ) (T X : Set ℝ) : Prop :=
  IsOpen T ∧ IsOpen X ∧
    (∀ t ∈ T, ContDiffOn ℝ 1 (u t) X ∧ ContDiffOn ℝ 3 (v t) X) ∧
    (∀ x ∈ X, DifferentiableOn ℝ (fun t ↦ u t x) T ∧ DifferentiableOn ℝ (fun t ↦ v t x) T) ∧
    ∀ t ∈ T, ∀ x ∈ X,
      deriv (fun s ↦ u s x) t = (flowK2 (u t) (v t)).1 x + (sigmaOne (u t) (v t)).1 x ∧
      deriv (fun s ↦ v s x) t = (flowK2 (u t) (v t)).2 x + (sigmaOne (u t) (v t)).2 x

lemma isDeformedDWW3On_def (u v : ℝ → ℝ → ℝ) (T X : Set ℝ) :
    IsDeformedDWW3On u v T X =
      (IsOpen T ∧ IsOpen X ∧
        (∀ t ∈ T, ContDiffOn ℝ 1 (u t) X ∧ ContDiffOn ℝ 3 (v t) X) ∧
        (∀ x ∈ X, DifferentiableOn ℝ (fun t ↦ u t x) T ∧
          DifferentiableOn ℝ (fun t ↦ v t x) T) ∧
        ∀ t ∈ T, ∀ x ∈ X,
          deriv (fun s ↦ u s x) t = (flowK2 (u t) (v t)).1 x + (sigmaOne (u t) (v t)).1 x ∧
          deriv (fun s ↦ v s x) t = (flowK2 (u t) (v t)).2 x + (sigmaOne (u t) (v t)).2 x) := by
  rfl

@[simp, grind =]
lemma isDeformedDWW3On_iff {u v : ℝ → ℝ → ℝ} {T X : Set ℝ} :
    IsDeformedDWW3On u v T X ↔
      IsOpen T ∧ IsOpen X ∧
        (∀ t ∈ T, ContDiffOn ℝ 1 (u t) X ∧ ContDiffOn ℝ 3 (v t) X) ∧
        (∀ x ∈ X, DifferentiableOn ℝ (fun t ↦ u t x) T ∧
          DifferentiableOn ℝ (fun t ↦ v t x) T) ∧
        ∀ t ∈ T, ∀ x ∈ X,
          deriv (fun s ↦ u s x) t = (flowK2 (u t) (v t)).1 x + (sigmaOne (u t) (v t)).1 x ∧
          deriv (fun s ↦ v s x) t = (flowK2 (u t) (v t)).2 x + (sigmaOne (u t) (v t)).2 x := by
  rfl

/-- Hamiltonian reformulation of `(2.12a)`:
$\mathcal{K}_2 + \sigma_{-1} = \pi_0(\gamma_2 + \zeta)$. -/
theorem flowK2_add_sigmaNegOne_eq_pi0 {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 1 u s) (hv : ContDiffOn ℝ 3 v s) {x : ℝ} (hx : x ∈ s) :
    (flowK2 u v).1 x + (sigmaNegOne v).1 x =
        (pi0 v (fun y ↦ (gamma2 u v).1 y + (seedZeta v).1 y,
          fun y ↦ (gamma2 u v).2 y + (seedZeta v).2 y)).1 x ∧
      (flowK2 u v).2 x + (sigmaNegOne v).2 x =
        (pi0 v (fun y ↦ (gamma2 u v).1 y + (seedZeta v).1 y,
          fun y ↦ (gamma2 u v).2 y + (seedZeta v).2 y)).2 x := by
  have hux : DifferentiableAt ℝ u x := (hu.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hvx : DifferentiableAt ℝ v x :=
    ((hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hd2vx : DifferentiableAt ℝ (deriv (deriv v)) x :=
    (((hv.deriv_of_isOpen (m := 2) hs (by norm_num)).deriv_of_isOpen (m := 1) hs
      (by norm_num)).contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hg2_1 : DifferentiableAt ℝ (gamma2 u v).1 x :=
    (hux.fun_add ((hvx.pow 2).const_mul (3 / 4 : ℝ))).congr_of_eventuallyEq
      (eventuallyEq_of_mem univ_mem fun y _ ↦ gamma2_fst_apply u v y)
  have hg2_2 : DifferentiableAt ℝ (gamma2 u v).2 x :=
    (((hd2vx.const_mul (1 / 4 : ℝ)).fun_add ((hux.const_mul (3 / 2 : ℝ)).fun_mul hvx)).fun_add
      ((hvx.pow 3).const_mul (5 / 8 : ℝ))).congr_of_eventuallyEq
      (eventuallyEq_of_mem univ_mem fun y _ ↦ gamma2_snd_apply u v y)
  have hz_1 : DifferentiableAt ℝ (seedZeta v).1 x :=
    (differentiableAt_id.const_mul (2 : ℝ)).congr_of_eventuallyEq
      (eventuallyEq_of_mem univ_mem fun y _ ↦ seedZeta_fst_apply v y)
  have hz_2 : DifferentiableAt ℝ (seedZeta v).2 x :=
    (differentiableAt_id.mul hvx).congr_of_eventuallyEq
      (eventuallyEq_of_mem univ_mem fun y _ ↦ seedZeta_snd_apply v y)
  have hlin := pi0_add_eq hvx hg2_1 hz_1 hg2_2 hz_2
  have hk2 := pi0_gamma2_eq_flowK2 hux hvx hd2vx
  have hsm1 := pi0_seedZeta_eq_sigmaNegOne hvx
  rw [hlin.1, hlin.2, hk2.1, hk2.2, hsm1.1, hsm1.2]
  exact ⟨rfl, rfl⟩

/-- Hamiltonian reformulation of `(2.12b)`:
$\mathcal{K}_2 + \sigma_0 = \pi_1(\gamma_1 + \zeta)$. -/
theorem flowK2_add_sigmaZero_eq_pi1 {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 1 u s) (hv : ContDiffOn ℝ 3 v s) {x : ℝ} (hx : x ∈ s) :
    (flowK2 u v).1 x + (sigmaZero u v).1 x =
        (pi1 u (fun y ↦ (gamma1 u v).1 y + (seedZeta v).1 y,
          fun y ↦ (gamma1 u v).2 y + (seedZeta v).2 y)).1 x ∧
      (flowK2 u v).2 x + (sigmaZero u v).2 x =
        (pi1 u (fun y ↦ (gamma1 u v).1 y + (seedZeta v).1 y,
          fun y ↦ (gamma1 u v).2 y + (seedZeta v).2 y)).2 x := by
  have hux : DifferentiableAt ℝ u x := (hu.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hvx : DifferentiableAt ℝ v x :=
    ((hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hg1_1 : ContDiffOn ℝ 3 (gamma1 u v).1 s :=
    hv.congr fun y _ ↦ gamma1_fst_apply u v y
  have hz_1 : ContDiffOn ℝ 3 (seedZeta v).1 s :=
    (contDiffOn_const.mul contDiffOn_id).congr fun y _ ↦ seedZeta_fst_apply v y
  have hg1_2 : DifferentiableAt ℝ (gamma1 u v).2 x :=
    (hux.fun_add ((hvx.pow 2).const_mul (3 / 4 : ℝ))).congr_of_eventuallyEq
      (eventuallyEq_of_mem univ_mem fun y _ ↦ gamma1_snd_apply u v y)
  have hz_2 : DifferentiableAt ℝ (seedZeta v).2 x :=
    (differentiableAt_id.mul hvx).congr_of_eventuallyEq
      (eventuallyEq_of_mem univ_mem fun y _ ↦ seedZeta_snd_apply v y)
  have hlin := pi1_add_eq hs hux hg1_1 hz_1 hg1_2 hz_2 hx
  have hk2 := pi1_gamma1_eq_flowK2 hux hvx
  have hs0 := pi1_seedZeta_eq_sigmaZero hux hvx
  rw [hlin.1, hlin.2, hk2.1, hk2.2, hs0.1, hs0.2]
  exact ⟨rfl, rfl⟩

/-- Hamiltonian reformulation of `(2.12c)`:
$\mathcal{K}_2 + \sigma_1 = \pi_2(\gamma_0 + \zeta)$. -/
theorem flowK2_add_sigmaOne_eq_pi2 {u v : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 1 u s) (hv : ContDiffOn ℝ 3 v s) {x : ℝ} (hx : x ∈ s) :
    (flowK2 u v).1 x + (sigmaOne u v).1 x =
        (pi2 u v (fun y ↦ (gamma0 v).1 y + (seedZeta v).1 y,
          fun y ↦ (gamma0 v).2 y + (seedZeta v).2 y)).1 x ∧
      (flowK2 u v).2 x + (sigmaOne u v).2 x =
        (pi2 u v (fun y ↦ (gamma0 v).1 y + (seedZeta v).1 y,
          fun y ↦ (gamma0 v).2 y + (seedZeta v).2 y)).2 x := by
  have hux : DifferentiableAt ℝ u x := (hu.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hvx : DifferentiableAt ℝ v x :=
    ((hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hg0_1 : ContDiffOn ℝ 3 (gamma0 v).1 s :=
    contDiffOn_const.congr fun y _ ↦ gamma0_fst_apply v y
  have hz_1 : ContDiffOn ℝ 3 (seedZeta v).1 s :=
    (contDiffOn_const.mul contDiffOn_id).congr fun y _ ↦ seedZeta_fst_apply v y
  have hg0_2 : ContDiffOn ℝ 3 (gamma0 v).2 s :=
    hv.congr fun y _ ↦ gamma0_snd_apply v y
  have hz_2 : ContDiffOn ℝ 3 (seedZeta v).2 s :=
    (contDiffOn_id.mul hv).congr fun y _ ↦ seedZeta_snd_apply v y
  have hlin := pi2_add_eq hs hux hvx hg0_1 hz_1 hg0_2 hz_2 hx
  have hk2 := pi2_gamma0_eq_flowK2 hux hvx
  have hs1 := pi2_seedZeta_eq_sigmaOne hs hv hx hux
  rw [hlin.1, hlin.2, hk2.1, hk2.2, hs1.1, hs1.2]
  exact ⟨rfl, rfl⟩

/-- PDE `(2.12a)` is equivalent to the $\pi_0$-Hamiltonian flow
$(u, v)_t = \pi_0(\gamma_2 + \zeta)$. -/
theorem isDeformedDWW1On_iff_pi0 {u v : ℝ → ℝ → ℝ} {T X : Set ℝ} :
    IsDeformedDWW1On u v T X ↔
      IsOpen T ∧ IsOpen X ∧
        (∀ t ∈ T, ContDiffOn ℝ 1 (u t) X ∧ ContDiffOn ℝ 3 (v t) X) ∧
        (∀ x ∈ X, DifferentiableOn ℝ (fun t ↦ u t x) T ∧
          DifferentiableOn ℝ (fun t ↦ v t x) T) ∧
        ∀ t ∈ T, ∀ x ∈ X,
          deriv (fun s ↦ u s x) t =
            (pi0 (v t) (fun y ↦ (gamma2 (u t) (v t)).1 y + (seedZeta (v t)).1 y,
              fun y ↦ (gamma2 (u t) (v t)).2 y + (seedZeta (v t)).2 y)).1 x ∧
          deriv (fun s ↦ v s x) t =
            (pi0 (v t) (fun y ↦ (gamma2 (u t) (v t)).1 y + (seedZeta (v t)).1 y,
              fun y ↦ (gamma2 (u t) (v t)).2 y + (seedZeta (v t)).2 y)).2 x := by
  simp only [isDeformedDWW1On_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hX ↦ and_congr_right fun hreg ↦ ?_
  refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ forall₂_congr fun x hx ↦ ?_
  have h := flowK2_add_sigmaNegOne_eq_pi0 hX (hreg t ht).1 (hreg t ht).2 hx
  rw [h.1, h.2]

/-- PDE `(2.12b)` is equivalent to the $\pi_1$-Hamiltonian flow
$(u, v)_t = \pi_1(\gamma_1 + \zeta)$. -/
theorem isDeformedDWW2On_iff_pi1 {u v : ℝ → ℝ → ℝ} {T X : Set ℝ} :
    IsDeformedDWW2On u v T X ↔
      IsOpen T ∧ IsOpen X ∧
        (∀ t ∈ T, ContDiffOn ℝ 1 (u t) X ∧ ContDiffOn ℝ 3 (v t) X) ∧
        (∀ x ∈ X, DifferentiableOn ℝ (fun t ↦ u t x) T ∧
          DifferentiableOn ℝ (fun t ↦ v t x) T) ∧
        ∀ t ∈ T, ∀ x ∈ X,
          deriv (fun s ↦ u s x) t =
            (pi1 (u t) (fun y ↦ (gamma1 (u t) (v t)).1 y + (seedZeta (v t)).1 y,
              fun y ↦ (gamma1 (u t) (v t)).2 y + (seedZeta (v t)).2 y)).1 x ∧
          deriv (fun s ↦ v s x) t =
            (pi1 (u t) (fun y ↦ (gamma1 (u t) (v t)).1 y + (seedZeta (v t)).1 y,
              fun y ↦ (gamma1 (u t) (v t)).2 y + (seedZeta (v t)).2 y)).2 x := by
  simp only [isDeformedDWW2On_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hX ↦ and_congr_right fun hreg ↦ ?_
  refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ forall₂_congr fun x hx ↦ ?_
  have h := flowK2_add_sigmaZero_eq_pi1 hX (hreg t ht).1 (hreg t ht).2 hx
  rw [h.1, h.2]

/-- PDE `(2.12c)` is equivalent to the $\pi_2$-Hamiltonian flow
$(u, v)_t = \pi_2(\gamma_0 + \zeta)$. -/
theorem isDeformedDWW3On_iff_pi2 {u v : ℝ → ℝ → ℝ} {T X : Set ℝ} :
    IsDeformedDWW3On u v T X ↔
      IsOpen T ∧ IsOpen X ∧
        (∀ t ∈ T, ContDiffOn ℝ 1 (u t) X ∧ ContDiffOn ℝ 3 (v t) X) ∧
        (∀ x ∈ X, DifferentiableOn ℝ (fun t ↦ u t x) T ∧
          DifferentiableOn ℝ (fun t ↦ v t x) T) ∧
        ∀ t ∈ T, ∀ x ∈ X,
          deriv (fun s ↦ u s x) t =
            (pi2 (u t) (v t) (fun y ↦ (gamma0 (v t)).1 y + (seedZeta (v t)).1 y,
              fun y ↦ (gamma0 (v t)).2 y + (seedZeta (v t)).2 y)).1 x ∧
          deriv (fun s ↦ v s x) t =
            (pi2 (u t) (v t) (fun y ↦ (gamma0 (v t)).1 y + (seedZeta (v t)).1 y,
              fun y ↦ (gamma0 (v t)).2 y + (seedZeta (v t)).2 y)).2 x := by
  simp only [isDeformedDWW3On_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hX ↦ and_congr_right fun hreg ↦ ?_
  refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ forall₂_congr fun x hx ↦ ?_
  have h := flowK2_add_sigmaOne_eq_pi2 hX (hreg t ht).1 (hreg t ht).2 hx
  rw [h.1, h.2]

/-! ### 2. Stationary Flows of `(2.12a)`, `(2.12b)`, `(2.12c)` -/

/-- Stationary flow of `(2.12a)` on an open set `X ⊆ ℝ`:
$\mathcal{K}_2 + \sigma_{-1} = 0$. -/
def IsStationaryDeformedDWW1On (u v : ℝ → ℝ) (X : Set ℝ) : Prop :=
  IsOpen X ∧ ContDiffOn ℝ 1 u X ∧ ContDiffOn ℝ 3 v X ∧
    ∀ x ∈ X,
      (flowK2 u v).1 x + (sigmaNegOne v).1 x = 0 ∧
      (flowK2 u v).2 x + (sigmaNegOne v).2 x = 0

lemma isStationaryDeformedDWW1On_def (u v : ℝ → ℝ) (X : Set ℝ) :
    IsStationaryDeformedDWW1On u v X =
      (IsOpen X ∧ ContDiffOn ℝ 1 u X ∧ ContDiffOn ℝ 3 v X ∧
        ∀ x ∈ X,
          (flowK2 u v).1 x + (sigmaNegOne v).1 x = 0 ∧
          (flowK2 u v).2 x + (sigmaNegOne v).2 x = 0) := by
  rfl

@[simp, grind =]
lemma isStationaryDeformedDWW1On_iff {u v : ℝ → ℝ} {X : Set ℝ} :
    IsStationaryDeformedDWW1On u v X ↔
      IsOpen X ∧ ContDiffOn ℝ 1 u X ∧ ContDiffOn ℝ 3 v X ∧
        ∀ x ∈ X,
          (flowK2 u v).1 x + (sigmaNegOne v).1 x = 0 ∧
          (flowK2 u v).2 x + (sigmaNegOne v).2 x = 0 := by
  rfl

/-- Stationary flow of `(2.12b)` on an open set `X ⊆ ℝ`:
$\mathcal{K}_2 + \sigma_0 = 0$. -/
def IsStationaryDeformedDWW2On (u v : ℝ → ℝ) (X : Set ℝ) : Prop :=
  IsOpen X ∧ ContDiffOn ℝ 1 u X ∧ ContDiffOn ℝ 3 v X ∧
    ∀ x ∈ X,
      (flowK2 u v).1 x + (sigmaZero u v).1 x = 0 ∧
      (flowK2 u v).2 x + (sigmaZero u v).2 x = 0

lemma isStationaryDeformedDWW2On_def (u v : ℝ → ℝ) (X : Set ℝ) :
    IsStationaryDeformedDWW2On u v X =
      (IsOpen X ∧ ContDiffOn ℝ 1 u X ∧ ContDiffOn ℝ 3 v X ∧
        ∀ x ∈ X,
          (flowK2 u v).1 x + (sigmaZero u v).1 x = 0 ∧
          (flowK2 u v).2 x + (sigmaZero u v).2 x = 0) := by
  rfl

@[simp, grind =]
lemma isStationaryDeformedDWW2On_iff {u v : ℝ → ℝ} {X : Set ℝ} :
    IsStationaryDeformedDWW2On u v X ↔
      IsOpen X ∧ ContDiffOn ℝ 1 u X ∧ ContDiffOn ℝ 3 v X ∧
        ∀ x ∈ X,
          (flowK2 u v).1 x + (sigmaZero u v).1 x = 0 ∧
          (flowK2 u v).2 x + (sigmaZero u v).2 x = 0 := by
  rfl

/-- Stationary flow of `(2.12c)` on an open set `X ⊆ ℝ`:
$\mathcal{K}_2 + \sigma_1 = 0$. -/
def IsStationaryDeformedDWW3On (u v : ℝ → ℝ) (X : Set ℝ) : Prop :=
  IsOpen X ∧ ContDiffOn ℝ 1 u X ∧ ContDiffOn ℝ 3 v X ∧
    ∀ x ∈ X,
      (flowK2 u v).1 x + (sigmaOne u v).1 x = 0 ∧
      (flowK2 u v).2 x + (sigmaOne u v).2 x = 0

lemma isStationaryDeformedDWW3On_def (u v : ℝ → ℝ) (X : Set ℝ) :
    IsStationaryDeformedDWW3On u v X =
      (IsOpen X ∧ ContDiffOn ℝ 1 u X ∧ ContDiffOn ℝ 3 v X ∧
        ∀ x ∈ X,
          (flowK2 u v).1 x + (sigmaOne u v).1 x = 0 ∧
          (flowK2 u v).2 x + (sigmaOne u v).2 x = 0) := by
  rfl

@[simp, grind =]
lemma isStationaryDeformedDWW3On_iff {u v : ℝ → ℝ} {X : Set ℝ} :
    IsStationaryDeformedDWW3On u v X ↔
      IsOpen X ∧ ContDiffOn ℝ 1 u X ∧ ContDiffOn ℝ 3 v X ∧
        ∀ x ∈ X,
          (flowK2 u v).1 x + (sigmaOne u v).1 x = 0 ∧
          (flowK2 u v).2 x + (sigmaOne u v).2 x = 0 := by
  rfl

private lemma constTime_pde_iff_stationary {u v : ℝ → ℝ} {T X : Set ℝ}
    (hT : IsOpen T) (hne : T.Nonempty) (F₁ F₂ : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ) :
    (IsOpen T ∧ IsOpen X ∧
      (∀ _ ∈ T, ContDiffOn ℝ 1 u X ∧ ContDiffOn ℝ 3 v X) ∧
      (∀ x ∈ X, DifferentiableOn ℝ (fun _ : ℝ ↦ u x) T ∧
        DifferentiableOn ℝ (fun _ : ℝ ↦ v x) T) ∧
      ∀ t ∈ T, ∀ x ∈ X,
        deriv (fun _ : ℝ ↦ u x) t = F₁ u v x ∧
        deriv (fun _ : ℝ ↦ v x) t = F₂ u v x) ↔
    (IsOpen X ∧ ContDiffOn ℝ 1 u X ∧ ContDiffOn ℝ 3 v X ∧
      ∀ x ∈ X, F₁ u v x = 0 ∧ F₂ u v x = 0) := by
  simp only [deriv_const']
  constructor
  · rintro ⟨_, hX, hreg, _, hpde⟩
    obtain ⟨t₀, ht₀⟩ := hne
    refine ⟨hX, (hreg t₀ ht₀).1, (hreg t₀ ht₀).2, fun x hx ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hpde t₀ ht₀ x hx
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨hX, hu, hv, hst⟩
    refine ⟨hT, hX, fun _ _ ↦ ⟨hu, hv⟩,
      fun _ _ ↦ ⟨differentiableOn_const _, differentiableOn_const _⟩, fun _ _ x hx ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hst x hx
    exact ⟨h1.symm, h2.symm⟩

/-- Time-independent solutions `(fun _ x ↦ u x, fun _ x ↦ v x)` of `(2.12a)` on `T × X`
(with `T` open and nonempty) are equivalent to stationary flows of `(2.12a)` on `X`. -/
theorem isDeformedDWW1On_constTime_iff {u v : ℝ → ℝ} {T X : Set ℝ}
    (hT : IsOpen T) (hne : T.Nonempty) :
    IsDeformedDWW1On (fun _ x ↦ u x) (fun _ x ↦ v x) T X ↔
      IsStationaryDeformedDWW1On u v X :=
  constTime_pde_iff_stationary hT hne
    (fun a b x ↦ (flowK2 a b).1 x + (sigmaNegOne b).1 x)
    (fun a b x ↦ (flowK2 a b).2 x + (sigmaNegOne b).2 x)

/-- Time-independent solutions of `(2.12b)` on `T × X` (with `T` open and nonempty) are equivalent
to stationary flows of `(2.12b)` on `X`. -/
theorem isDeformedDWW2On_constTime_iff {u v : ℝ → ℝ} {T X : Set ℝ}
    (hT : IsOpen T) (hne : T.Nonempty) :
    IsDeformedDWW2On (fun _ x ↦ u x) (fun _ x ↦ v x) T X ↔
      IsStationaryDeformedDWW2On u v X :=
  constTime_pde_iff_stationary hT hne
    (fun a b x ↦ (flowK2 a b).1 x + (sigmaZero a b).1 x)
    (fun a b x ↦ (flowK2 a b).2 x + (sigmaZero a b).2 x)

/-- Time-independent solutions of `(2.12c)` on `T × X` (with `T` open and nonempty) are equivalent
to stationary flows of `(2.12c)` on `X`. -/
theorem isDeformedDWW3On_constTime_iff {u v : ℝ → ℝ} {T X : Set ℝ}
    (hT : IsOpen T) (hne : T.Nonempty) :
    IsDeformedDWW3On (fun _ x ↦ u x) (fun _ x ↦ v x) T X ↔
      IsStationaryDeformedDWW3On u v X :=
  constTime_pde_iff_stationary hT hne
    (fun a b x ↦ (flowK2 a b).1 x + (sigmaOne a b).1 x)
    (fun a b x ↦ (flowK2 a b).2 x + (sigmaOne a b).2 x)

/-- Poisson-operator form of the stationary flow of `(2.12a)` (`main.tex` lines 307–319):
$\pi_0 (u + \frac{3}{4} v^2 + 2x, \frac{1}{4} v_{xx} + \frac{3}{2} u v + \frac{5}{8} v^3 + xv)
= 0$. -/
theorem isStationaryDeformedDWW1On_iff_pi0 {u v : ℝ → ℝ} {X : Set ℝ} :
    IsStationaryDeformedDWW1On u v X ↔
      IsOpen X ∧ ContDiffOn ℝ 1 u X ∧ ContDiffOn ℝ 3 v X ∧
        ∀ x ∈ X,
          (pi0 v (fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + 2 * y,
            fun y ↦ (1 / 4 : ℝ) * deriv (deriv v) y + (3 / 2 : ℝ) * u y * v y +
              (5 / 8 : ℝ) * v y ^ 3 + y * v y)).1 x = 0 ∧
          (pi0 v (fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + 2 * y,
            fun y ↦ (1 / 4 : ℝ) * deriv (deriv v) y + (3 / 2 : ℝ) * u y * v y +
              (5 / 8 : ℝ) * v y ^ 3 + y * v y)).2 x = 0 := by
  rw [isStationaryDeformedDWW1On_iff]
  refine and_congr_right fun hX ↦ and_congr_right fun hu ↦ and_congr_right fun hv ↦ ?_
  refine forall₂_congr fun x hx ↦ ?_
  have h := flowK2_add_sigmaNegOne_eq_pi0 hX hu hv hx
  have hf1 : (fun y ↦ (gamma2 u v).1 y + (seedZeta v).1 y) =
      fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + 2 * y := by
    ext y; rw [gamma2_fst_apply, seedZeta_fst_apply]
  have hf2 : (fun y ↦ (gamma2 u v).2 y + (seedZeta v).2 y) =
      fun y ↦ (1 / 4 : ℝ) * deriv (deriv v) y + (3 / 2 : ℝ) * u y * v y +
        (5 / 8 : ℝ) * v y ^ 3 + y * v y := by
    ext y; rw [gamma2_snd_apply, seedZeta_snd_apply]
  rw [h.1, h.2, hf1, hf2]

/-- Poisson-operator form of the stationary flow of `(2.12b)` (`main.tex` lines 348–360):
$\pi_1 (v + 2x, u + \frac{3}{4} v^2 + xv) = 0$. -/
theorem isStationaryDeformedDWW2On_iff_pi1 {u v : ℝ → ℝ} {X : Set ℝ} :
    IsStationaryDeformedDWW2On u v X ↔
      IsOpen X ∧ ContDiffOn ℝ 1 u X ∧ ContDiffOn ℝ 3 v X ∧
        ∀ x ∈ X,
          (pi1 u (fun y ↦ v y + 2 * y,
            fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + y * v y)).1 x = 0 ∧
          (pi1 u (fun y ↦ v y + 2 * y,
            fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + y * v y)).2 x = 0 := by
  rw [isStationaryDeformedDWW2On_iff]
  refine and_congr_right fun hX ↦ and_congr_right fun hu ↦ and_congr_right fun hv ↦ ?_
  refine forall₂_congr fun x hx ↦ ?_
  have h := flowK2_add_sigmaZero_eq_pi1 hX hu hv hx
  have hf1 : (fun y ↦ (gamma1 u v).1 y + (seedZeta v).1 y) = fun y ↦ v y + 2 * y := by
    ext y; rw [gamma1_fst_apply, seedZeta_fst_apply]
  have hf2 : (fun y ↦ (gamma1 u v).2 y + (seedZeta v).2 y) =
      fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + y * v y := by
    ext y; rw [gamma1_snd_apply, seedZeta_snd_apply]
  rw [h.1, h.2, hf1, hf2]

/-- Poisson-operator form `(3.4)` of the stationary flow of `(2.12c)` (`main.tex` lines 394–408):
$\pi_2 (2 + 2x, v + xv) = 0$. -/
theorem isStationaryDeformedDWW3On_iff_pi2 {u v : ℝ → ℝ} {X : Set ℝ} :
    IsStationaryDeformedDWW3On u v X ↔
      IsOpen X ∧ ContDiffOn ℝ 1 u X ∧ ContDiffOn ℝ 3 v X ∧
        ∀ x ∈ X,
          (pi2 u v (fun y ↦ 2 + 2 * y, fun y ↦ v y + y * v y)).1 x = 0 ∧
          (pi2 u v (fun y ↦ 2 + 2 * y, fun y ↦ v y + y * v y)).2 x = 0 := by
  rw [isStationaryDeformedDWW3On_iff]
  refine and_congr_right fun hX ↦ and_congr_right fun hu ↦ and_congr_right fun hv ↦ ?_
  refine forall₂_congr fun x hx ↦ ?_
  have h := flowK2_add_sigmaOne_eq_pi2 hX hu hv hx
  have hf1 : (fun y ↦ (gamma0 v).1 y + (seedZeta v).1 y) = fun y ↦ 2 + 2 * y := by
    ext y; rw [gamma0_fst_apply, seedZeta_fst_apply]
  have hf2 : (fun y ↦ (gamma0 v).2 y + (seedZeta v).2 y) = fun y ↦ v y + y * v y := by
    ext y; rw [gamma0_snd_apply, seedZeta_snd_apply]
  rw [h.1, h.2, hf1, hf2]

/-- Restriction of stationary flows of `(2.12a)` to open subsets. -/
theorem IsStationaryDeformedDWW1On.mono {u v : ℝ → ℝ} {X Y : Set ℝ}
    (h : IsStationaryDeformedDWW1On u v Y) (hXY : X ⊆ Y) (hX : IsOpen X) :
    IsStationaryDeformedDWW1On u v X :=
  ⟨hX, h.2.1.mono hXY, h.2.2.1.mono hXY, fun _ hx ↦ h.2.2.2 _ (hXY hx)⟩

/-- Restriction of stationary flows of `(2.12b)` to open subsets. -/
theorem IsStationaryDeformedDWW2On.mono {u v : ℝ → ℝ} {X Y : Set ℝ}
    (h : IsStationaryDeformedDWW2On u v Y) (hXY : X ⊆ Y) (hX : IsOpen X) :
    IsStationaryDeformedDWW2On u v X :=
  ⟨hX, h.2.1.mono hXY, h.2.2.1.mono hXY, fun _ hx ↦ h.2.2.2 _ (hXY hx)⟩

/-- Restriction of stationary flows of `(2.12c)` to open subsets. -/
theorem IsStationaryDeformedDWW3On.mono {u v : ℝ → ℝ} {X Y : Set ℝ}
    (h : IsStationaryDeformedDWW3On u v Y) (hXY : X ⊆ Y) (hX : IsOpen X) :
    IsStationaryDeformedDWW3On u v X :=
  ⟨hX, h.2.1.mono hXY, h.2.2.1.mono hXY, fun _ hx ↦ h.2.2.2 _ (hXY hx)⟩

end Papers.arxiv_2106_07388

end
