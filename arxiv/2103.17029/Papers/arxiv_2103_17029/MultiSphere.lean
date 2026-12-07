/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park,
   "Existence and emergent dynamics of quadratically separable states to the Lohe tensor model",
   arXiv:2103.17029, https://arxiv.org/abs/2103.17029, DOI: https://doi.org/10.1137/21m1409664.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2103_17029.DoubleSphere
import Papers.arxiv_2103_17029.DoubleSphereDynamics

/-!
# Swarm Multi-Sphere Model and Completely Separable States (`arXiv:2103.17029` §2.2)

Formalization of `main.tex` §2.2 (`ll. 297–352`):
the swarm multi-sphere (SMS) coupling potential (`Eq. (2.6)`), SMS dynamics (`Eq. (2.7)`),
its rank-`m` real Lohe tensor reduction (`Eq. (2.8)`) with corrected mode mask
`smsModeMask k := fun l ↦ l != k`, sphere/norm invariance, global forward existence and
uniqueness, completely separable state equivalence & exponential aggregation (`Prop 2.3`, repaired
with `0 < κ`), and a concrete `S¹ × S¹ × S²` (`m = 3`) aggregation witness.

## Main declarations

- `smsTensorProd`, `smsModeMask`, `inner_smsTensorProd`, `norm_smsTensorProd`, `smsPotential`,
  `smsPotential_nonneg_of_norm_le_one`, `smsRhs`, `inner_smsRhs`, `sms_sphere_invariance`,
  `sms_eqOn_Ici`, `sms_existsUnique_globalForward`.
- `ltModeTerm`, `smsTensorRhs`, `smsTensor_inner_rhs_eq_zero`, `smsTensor_norm_conservation`,
  `smsTensor_eqOn_Ici`, `smsTensor_existsUnique_globalForward`, `prop2_3_separability`,
  `prop2_3_aggregation`, `sms_s1_s1_s2_sync_witness`.

## Source correspondence

- `Eq. (2.6)`, `Eq. (2.7)` (`ll. 299–308`): `smsPotential`, `smsRhs`,
  `sms_sphere_invariance`, `sms_existsUnique_globalForward`.
- `Eq. (2.8)` (`ll. 314–324`): `smsModeMask`, `ltModeTerm`, `smsTensorRhs`,
  `smsTensor_existsUnique_globalForward`.
- Repaired Proposition 2.3 (`ll. 326–350`): `prop2_3_separability`, `prop2_3_aggregation`.

## Formalization Notes

`Eq. (2.8)` swaps `i_*^k` and `1 - i_*^k` for `m ≥ 3`, and Proposition 2.3 omits `0 < κ`
(counterexamples formalized in `Errata.lean`).
-/

public section

namespace Papers.arxiv_2103_17029

open Filter
open scoped BigOperators InnerProductSpace Topology

/-! ### Swarm Multi-Sphere (SMS) Model & Completely Separable Tensor Equivalence -/

section SMS

variable {m N : ℕ} {ι : Fin m → Type*}

/-- Completely separable rank-1 tensor product `⨂ k, u k` in `EuclideanSpace ℝ (Π k, ι k)`. -/
@[expose] noncomputable def smsTensorProd (u : Π k : Fin m, EuclideanSpace ℝ (ι k)) :
    EuclideanSpace ℝ (Π k : Fin m, ι k) :=
  WithLp.toLp 2 (fun α : Π k : Fin m, ι k ↦ ∏ k : Fin m, u k (α k))

/-- Defining equality for `smsTensorProd`. -/
theorem smsTensorProd_def (u : Π k : Fin m, EuclideanSpace ℝ (ι k)) :
    smsTensorProd u = WithLp.toLp 2 (fun α : Π k : Fin m, ι k ↦ ∏ k : Fin m, u k (α k)) := rfl

@[simp, grind =] theorem smsTensorProd_apply (u : Π k : Fin m, EuclideanSpace ℝ (ι k))
    (α : Π k : Fin m, ι k) : smsTensorProd u α = ∏ k : Fin m, u k (α k) := rfl

/-- Mode-`k` selector mask taking `true` on `l ≠ k` and `false` at `k`. -/
@[expose] def smsModeMask (k : Fin m) : Fin m → Bool := fun l ↦ l != k

/-- Defining equality for `smsModeMask`. -/
theorem smsModeMask_def (k : Fin m) : smsModeMask k = fun l ↦ l != k := rfl

@[simp, grind =] theorem smsModeMask_apply (k l : Fin m) : smsModeMask k l = (l != k) := rfl

variable [∀ k, Fintype (ι k)]

@[simp] theorem inner_smsTensorProd (u w : Π k : Fin m, EuclideanSpace ℝ (ι k)) :
    ⟪smsTensorProd u, smsTensorProd w⟫_ℝ = ∏ k : Fin m, ⟪u k, w k⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smsTensorProd_apply,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun k (x : ι k) ↦ w k x * u k x]

@[simp] theorem norm_smsTensorProd (u : Π k : Fin m, EuclideanSpace ℝ (ι k)) :
    ‖smsTensorProd u‖ = ∏ k : Fin m, ‖u k‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun k _ ↦ norm_nonneg _),
    ← Finset.prod_pow, ← real_inner_self_eq_norm_sq, inner_smsTensorProd]
  exact Finset.prod_congr rfl fun k _ ↦ real_inner_self_eq_norm_sq (u k)

/-- Multi-sphere coupling potential `1 - N⁻² ∑ i j, ∏ k, ⟪u i k, u j k⟫` for the SMS model. -/
@[expose] noncomputable def smsPotential (u : Fin N → Π k : Fin m, EuclideanSpace ℝ (ι k)) : ℝ :=
  1 - ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ∏ k : Fin m, ⟪u i k, u j k⟫_ℝ

/-- Defining equality for `smsPotential`. -/
theorem smsPotential_def (u : Fin N → Π k : Fin m, EuclideanSpace ℝ (ι k)) : smsPotential u =
    1 - ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ∏ k : Fin m, ⟪u i k, u j k⟫_ℝ := rfl

/-- Nonnegativity of `smsPotential` on products of closed unit balls. -/
theorem smsPotential_nonneg_of_norm_le_one [NeZero N]
    {u : Fin N → Π k : Fin m, EuclideanSpace ℝ (ι k)} (hu : ∀ i k, ‖u i k‖ ≤ 1) :
    0 ≤ smsPotential u :=
  potential_nonneg_of_le_one (fun i j ↦ ∏ k : Fin m, ⟪u i k, u j k⟫_ℝ) fun i j ↦
    (le_abs_self _).trans <| by
      rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦
        (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (u i k), hu i k, hu j k])

/-- Right-hand side of the zero-frequency swarm multi-sphere (SMS) model. -/
@[expose] noncomputable def smsRhs (κ : ℝ) (u : Fin N → Π k : Fin m, EuclideanSpace ℝ (ι k))
    (i : Fin N) (k : Fin m) : EuclideanSpace ℝ (ι k) := (κ / (N : ℝ)) • ∑ j : Fin N,
  (∏ l ∈ Finset.univ.erase k, ⟪u i l, u j l⟫_ℝ) • (u j k - ⟪u i k, u j k⟫_ℝ • u i k)

/-- Defining equality for `smsRhs`. -/
theorem smsRhs_def (κ : ℝ) (u : Fin N → Π k : Fin m, EuclideanSpace ℝ (ι k)) :
    smsRhs κ u = fun i k ↦ (κ / (N : ℝ)) • ∑ j : Fin N,
      (∏ l ∈ Finset.univ.erase k, ⟪u i l, u j l⟫_ℝ) • (u j k - ⟪u i k, u j k⟫_ℝ • u i k) := rfl

@[simp, grind =] theorem smsRhs_apply (κ : ℝ) (u : Fin N → Π k : Fin m, EuclideanSpace ℝ (ι k))
    (i : Fin N) (k : Fin m) : smsRhs κ u i k = (κ / (N : ℝ)) • ∑ j : Fin N,
      (∏ l ∈ Finset.univ.erase k, ⟪u i l, u j l⟫_ℝ) • (u j k - ⟪u i k, u j k⟫_ℝ • u i k) := rfl

/-- Radial projection of `smsRhs` onto `u i k`. -/
theorem inner_smsRhs (κ : ℝ) (u : Fin N → Π k : Fin m, EuclideanSpace ℝ (ι k))
    (i : Fin N) (k : Fin m) : ⟪u i k, smsRhs κ u i k⟫_ℝ =
      (κ / (N : ℝ)) * (∑ j : Fin N, ∏ l : Fin m, ⟪u i l, u j l⟫_ℝ) * (1 - ‖u i k‖ ^ 2) := by
  rw [smsRhs_apply, inner_smul_right, inner_sum]
  simp only [inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
  rw [mul_assoc]; congr 1
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ ⟪u i l, u j l⟫_ℝ) (Finset.mem_univ k)]; ring

private lemma sms_sphere_invariance_Ico {κ T : ℝ}
    {u : Fin N → ℝ → Π k : Fin m, EuclideanSpace ℝ (ι k)} (hu0 : ∀ i k, ‖u i 0 k‖ = 1)
    (hu : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ i k,
      HasDerivWithinAt (fun r ↦ u i r k) (smsRhs κ (fun j ↦ u j s) i k) (Set.Ici 0) s) :
    ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ i k, ‖u i t k‖ = 1 := fun t ht i k ↦
  norm_eq_one_of_hasDerivWithinAt_sphere_sq (hu0 i k) (fun s hs ↦ hu s hs i k)
    (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ ↦
      continuousOn_finsetProd _ fun l _ ↦
        (ContinuousOn.inner (f := fun r ↦ u i r l) (g := fun r ↦ u j r l)
          (fun s hs ↦ (hu s hs i l).continuousWithinAt.mono Set.Ico_subset_Ici_self)
          (fun s hs ↦ (hu s hs j l).continuousWithinAt.mono Set.Ico_subset_Ici_self))))
    (fun _s _ ↦ inner_smsRhs κ _ i k) t ht

/-- Global sphere conservation on `[0, ∞)` for forward solutions of the SMS model. -/
theorem sms_sphere_invariance {κ : ℝ} {u : Fin N → ℝ → Π k : Fin m, EuclideanSpace ℝ (ι k)}
    (hu0 : ∀ i k, ‖u i 0 k‖ = 1)
    (hu : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i k,
      HasDerivWithinAt (fun r ↦ u i r k) (smsRhs κ (fun j ↦ u j s) i k) (Set.Ici 0) s) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ i k, ‖u i t k‖ = 1 := fun t ht i k ↦
  sms_sphere_invariance_Ico hu0 (fun s hs ↦ hu s hs.1) t ⟨ht, lt_add_one t⟩ i k

private lemma contDiff_smsRhs (κ : ℝ) : ContDiff ℝ 1 (smsRhs (m := m) (N := N) (ι := ι) κ) :=
  contDiff_pi.2 fun i ↦ contDiff_pi.2 fun k ↦ by
    have h : ∀ j l, ContDiff ℝ 1 (fun u : Fin N → Π k : Fin m, EuclideanSpace ℝ (ι k) ↦ u j l) :=
      fun j l ↦ (contDiff_apply ℝ _ l).comp (contDiff_apply ℝ _ j)
    exact (ContDiff.sum fun j _ ↦ (contDiff_prod fun l _ ↦ (h i l).inner ℝ (h j l)).smul
      ((h j k).sub (((h i k).inner ℝ (h j k)).smul (h i k)))).const_smul (κ / (N : ℝ))

/-- Uniqueness of forward solutions to the SMS model on `[0, ∞)`. -/
theorem sms_eqOn_Ici {κ : ℝ} {u₁ u₂ : Fin N → ℝ → Π k : Fin m, EuclideanSpace ℝ (ι k)}
    (h0 : ∀ i, u₁ i 0 = u₂ i 0)
    (hu₁ : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i k,
      HasDerivWithinAt (fun r ↦ u₁ i r k) (smsRhs κ (fun j ↦ u₁ j t) i k) (Set.Ici 0) t)
    (hu₂ : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i k,
      HasDerivWithinAt (fun r ↦ u₂ i r k) (smsRhs κ (fun j ↦ u₂ j t) i k) (Set.Ici 0) t) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, u₁ i t = u₂ i t := fun _ ht i ↦
  congr_fun (ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ (contDiff_smsRhs κ).contDiffOn
    (fun s hs ↦ ⟨trivial, hasDerivWithinAt_pi.2 fun j ↦ hasDerivWithinAt_pi.2 (hu₁ s hs j)⟩)
    (fun s hs ↦ ⟨trivial, hasDerivWithinAt_pi.2 fun j ↦ hasDerivWithinAt_pi.2 (hu₂ s hs j)⟩)
    (funext h0) ht) i

/-- Global forward existence and uniqueness on `[0, ∞)` for the SMS model. -/
theorem sms_existsUnique_globalForward (κ : ℝ)
    (u₀ : Fin N → Π k : Fin m, EuclideanSpace ℝ (ι k)) (hu0 : ∀ i k, ‖u₀ i k‖ = 1) :
    ∃ u : Fin N → ℝ → Π k : Fin m, EuclideanSpace ℝ (ι k), (∀ i, u i 0 = u₀ i) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i k,
        ‖u i t k‖ = 1 ∧ HasDerivAt (fun r ↦ u i r k) (smsRhs κ (fun j ↦ u j t) i k) t) ∧
      (∀ u' : Fin N → ℝ → Π k : Fin m, EuclideanSpace ℝ (ι k), (∀ i, u' i 0 = u₀ i) →
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ i k,
          HasDerivWithinAt (fun r ↦ u' i r k) (smsRhs κ (fun j ↦ u' j t) i k) (Set.Ici 0) t) →
        ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, u' i t = u i t) := by
  let K : Set (Fin N → Π k : Fin m, EuclideanSpace ℝ (ι k)) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.sphere 0 1
  obtain ⟨γ, hγ0, hγ_sol, _⟩ := ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ
    (contDiff_smsRhs κ).contDiffOn (Set.mem_univ u₀)
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1) (Set.subset_univ K)
    (fun _ δ _ hδ0 hδ_ode t ht i _ k _ ↦ mem_sphere_zero_iff_norm.2 <|
      sms_sphere_invariance_Ico (u := fun j r ↦ δ r j)
        (fun j l ↦ by rw [show δ 0 j l = u₀ j l from congr_fun (congr_fun hδ0 j) l]; exact hu0 j l)
        (fun s hs j l ↦ hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 (hδ_ode s hs).2 j) l)
        t ht i k)
  exact ⟨fun i t ↦ γ t i, fun i ↦ congr_fun hγ0 i,
    fun t ht i k ↦ ⟨mem_sphere_zero_iff_norm.1
        ((hγ_sol t ht).2.1 i (Set.mem_univ _) k (Set.mem_univ _)),
      hasDerivAt_pi.1 (hasDerivAt_pi.1 (hγ_sol t ht).2.2 i) k⟩,
    fun u' h0 hu' t ht i ↦ sms_eqOn_Ici (fun j ↦ (h0 j).trans (congr_fun hγ0 j).symm) hu'
      (fun s hs j k ↦ (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hγ_sol s hs).2.2 j) k).hasDerivWithinAt)
      t ht i⟩

/-- Single Lohe-tensor cubic interaction term indexed by a boolean mode mask `mask`. -/
@[expose] noncomputable def ltModeTerm (mask : Fin m → Bool)
    (T : Fin N → EuclideanSpace ℝ (Π k : Fin m, ι k)) (p l : Fin N) :
    EuclideanSpace ℝ (Π k : Fin m, ι k) :=
  WithLp.toLp 2 fun α : Π k : Fin m, ι k ↦ ∑ β : Π k : Fin m, ι k,
    (T l (fun r ↦ if mask r then β r else α r) * T p β *
        T p (fun r ↦ if mask r then α r else β r) -
      T p (fun r ↦ if mask r then β r else α r) * T l β *
        T p (fun r ↦ if mask r then α r else β r))

/-- Defining equality for `ltModeTerm`. -/
theorem ltModeTerm_def (mask : Fin m → Bool)
    (T : Fin N → EuclideanSpace ℝ (Π k : Fin m, ι k)) (p l : Fin N) :
    ltModeTerm mask T p l = WithLp.toLp 2 fun α : Π k : Fin m, ι k ↦ ∑ β : Π k : Fin m, ι k,
      (T l (fun r ↦ if mask r then β r else α r) * T p β *
          T p (fun r ↦ if mask r then α r else β r) -
        T p (fun r ↦ if mask r then β r else α r) * T l β *
          T p (fun r ↦ if mask r then α r else β r)) := rfl

@[simp, grind =] theorem ltModeTerm_apply (mask : Fin m → Bool)
    (T : Fin N → EuclideanSpace ℝ (Π k : Fin m, ι k)) (p l : Fin N) (α : Π k : Fin m, ι k) :
    ltModeTerm mask T p l α = ∑ β : Π k : Fin m, ι k,
      (T l (fun r ↦ if mask r then β r else α r) * T p β *
          T p (fun r ↦ if mask r then α r else β r) -
        T p (fun r ↦ if mask r then β r else α r) * T l β *
          T p (fun r ↦ if mask r then α r else β r)) := rfl

/-- Right-hand side of the multi-sphere Lohe tensor reduction using `smsModeMask k`. -/
@[expose] noncomputable def smsTensorRhs (κ : ℝ)
    (T : Fin N → EuclideanSpace ℝ (Π k : Fin m, ι k))
    (p : Fin N) : EuclideanSpace ℝ (Π k : Fin m, ι k) :=
  (κ / (N : ℝ)) • ∑ k : Fin m, ∑ l : Fin N, ltModeTerm (smsModeMask k) T p l

/-- Defining equality for `smsTensorRhs`. -/
theorem smsTensorRhs_def (κ : ℝ) (T : Fin N → EuclideanSpace ℝ (Π k : Fin m, ι k)) :
    smsTensorRhs κ T = fun p ↦ (κ / (N : ℝ)) • ∑ k : Fin m, ∑ l : Fin N,
      ltModeTerm (smsModeMask k) T p l := rfl

@[simp, grind =] theorem smsTensorRhs_apply (κ : ℝ)
    (T : Fin N → EuclideanSpace ℝ (Π k : Fin m, ι k)) (p : Fin N) :
    smsTensorRhs κ T p = (κ / (N : ℝ)) • ∑ k : Fin m, ∑ l : Fin N,
      ltModeTerm (smsModeMask k) T p l := rfl

/-- Orthogonality `⟪T p, smsTensorRhs κ T p⟫_ℝ = 0` for the Lohe tensor reduction. -/
theorem smsTensor_inner_rhs_eq_zero (κ : ℝ) (T : Fin N → EuclideanSpace ℝ (Π k : Fin m, ι k))
    (p : Fin N) : ⟪T p, smsTensorRhs κ T p⟫_ℝ = 0 := by
  have hterm : ∀ (mask : Fin m → Bool) (l : Fin N), ⟪T p, ltModeTerm mask T p l⟫_ℝ = 0 := by
    intro mask l
    let e : (Π k : Fin m, ι k) × (Π k : Fin m, ι k) ≃
        (Π k : Fin m, ι k) × (Π k : Fin m, ι k) :=
      { toFun := fun q ↦ (fun r ↦ if mask r then q.1 r else q.2 r,
          fun r ↦ if mask r then q.2 r else q.1 r)
        invFun := fun q ↦ (fun r ↦ if mask r then q.1 r else q.2 r,
          fun r ↦ if mask r then q.2 r else q.1 r)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun r ↦ by cases h : mask r <;> simp [h])
          (funext fun r ↦ by cases h : mask r <;> simp [h])
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun r ↦ by cases h : mask r <;> simp [h])
          (funext fun r ↦ by cases h : mask r <;> simp [h]) }
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ltModeTerm_apply]
    simp_rw [Finset.sum_mul, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun ⟨α, β⟩ ↦ ?_
    have he1 : (fun r ↦ if mask r then (e (α, β)).2 r else (e (α, β)).1 r) = β :=
      funext fun r ↦ by cases h : mask r <;> simp [e, h]
    have he2 : (fun r ↦ if mask r then (e (α, β)).1 r else (e (α, β)).2 r) = α :=
      funext fun r ↦ by cases h : mask r <;> simp [e, h]
    simp only [e, Equiv.coe_fn_mk] at he1 he2 ⊢; rw [he1, he2]; ring
  simp only [smsTensorRhs_apply, inner_smul_right, inner_sum, hterm, Finset.sum_const_zero,
    mul_zero]

/-- Global Frobenius norm conservation on `[0, ∞)` for forward solutions of `smsTensorRhs`. -/
theorem smsTensor_norm_conservation {κ : ℝ} {T : Fin N → ℝ → EuclideanSpace ℝ (Π k : Fin m, ι k)}
    (hT : ∀ s ∈ Set.Ici (0 : ℝ), ∀ p,
      HasDerivWithinAt (T p) (smsTensorRhs κ (fun q ↦ T q s) p) (Set.Ici 0) s) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ p, ‖T p t‖ = ‖T p 0‖ := fun t ht p ↦
  norm_eq_norm_zero_of_inner_deriv_eq_zero (f' := fun s ↦ smsTensorRhs κ (fun q ↦ T q s) p)
    (fun s hs ↦ hT s hs.1 p) (fun _ _ ↦ smsTensor_inner_rhs_eq_zero κ _ p) t ⟨ht, lt_add_one t⟩

private noncomputable def eucOfLpCLM (α : Type*) :
    EuclideanSpace ℝ α →L[ℝ] (α → ℝ) :=
  { toFun := WithLp.ofLp
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := PiLp.continuous_ofLp 2 _ }

private lemma eucOfLpCLM_apply (α : Type*) (x : EuclideanSpace ℝ α) :
    eucOfLpCLM α x = x.ofLp := rfl

private noncomputable def eucToLpCLM (α : Type*) :
    (α → ℝ) →L[ℝ] EuclideanSpace ℝ α :=
  { toFun := WithLp.toLp 2
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := PiLp.continuous_toLp 2 _ }

private lemma eucToLpCLM_apply (α : Type*) (f : α → ℝ) :
    eucToLpCLM α f = WithLp.toLp 2 f := rfl

private lemma contDiff_smsTensorRhs (κ : ℝ) :
    ContDiff ℝ 1 (smsTensorRhs (m := m) (N := N) (ι := ι) κ) := by
  refine contDiff_pi.2 fun p ↦ (ContDiff.sum fun k _ ↦ ContDiff.sum fun l _ ↦ ?_).const_smul
    (κ / (N : ℝ))
  have hc : ∀ q γ, ContDiff ℝ 1 (fun T : Fin N → EuclideanSpace ℝ (Π k : Fin m, ι k) ↦ T q γ) :=
    fun q γ ↦ ((ContinuousLinearMap.proj (R := ℝ) γ).comp
      (eucOfLpCLM (Π k : Fin m, ι k))).contDiff.comp (contDiff_apply ℝ _ q)
  exact (eucToLpCLM (Π k : Fin m, ι k)).contDiff.comp
    (contDiff_pi.2 fun α ↦ ContDiff.sum fun β _ ↦
      (((hc l _).mul (hc p β)).mul (hc p _)).sub (((hc p _).mul (hc l β)).mul (hc p _)))

/-- Uniqueness of forward solutions to `smsTensorRhs` on `[0, ∞)`. -/
theorem smsTensor_eqOn_Ici {κ : ℝ} {T₁ T₂ : Fin N → ℝ → EuclideanSpace ℝ (Π k : Fin m, ι k)}
    (h0 : ∀ p, T₁ p 0 = T₂ p 0)
    (hT₁ : ∀ t ∈ Set.Ici (0 : ℝ), ∀ p,
      HasDerivWithinAt (T₁ p) (smsTensorRhs κ (fun q ↦ T₁ q t) p) (Set.Ici 0) t)
    (hT₂ : ∀ t ∈ Set.Ici (0 : ℝ), ∀ p,
      HasDerivWithinAt (T₂ p) (smsTensorRhs κ (fun q ↦ T₂ q t) p) (Set.Ici 0) t) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ p, T₁ p t = T₂ p t := fun _ ht p ↦
  congr_fun (ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ (contDiff_smsTensorRhs κ).contDiffOn
    (fun s hs ↦ ⟨trivial, hasDerivWithinAt_pi.2 (hT₁ s hs)⟩)
    (fun s hs ↦ ⟨trivial, hasDerivWithinAt_pi.2 (hT₂ s hs)⟩) (funext h0) ht) p

/-- Global forward existence and uniqueness on `[0, ∞)` for `smsTensorRhs`. -/
theorem smsTensor_existsUnique_globalForward (κ : ℝ)
    (T₀ : Fin N → EuclideanSpace ℝ (Π k : Fin m, ι k)) :
    ∃ T : Fin N → ℝ → EuclideanSpace ℝ (Π k : Fin m, ι k), (∀ p, T p 0 = T₀ p) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ p,
        ‖T p t‖ = ‖T₀ p‖ ∧ HasDerivAt (T p) (smsTensorRhs κ (fun q ↦ T q t) p) t) ∧
      (∀ T' : Fin N → ℝ → EuclideanSpace ℝ (Π k : Fin m, ι k), (∀ p, T' p 0 = T₀ p) →
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ p,
          HasDerivWithinAt (T' p) (smsTensorRhs κ (fun q ↦ T' q t) p) (Set.Ici 0) t) →
        ∀ t ∈ Set.Ici (0 : ℝ), ∀ p, T' p t = T p t) :=
  pi_globalForward_of_sphereTrapping (contDiff_smsTensorRhs κ) T₀ (smsTensor_inner_rhs_eq_zero κ)

private lemma sum_smsTensorProd_mask (u : Fin N → Π k : Fin m, EuclideanSpace ℝ (ι k))
    (a b c : Fin N) (k : Fin m) (α : Π r : Fin m, ι r) :
    ∑ β : Π r : Fin m, ι r, smsTensorProd (u a) (fun r ↦ if smsModeMask k r then β r else α r) *
        smsTensorProd (u b) β * smsTensorProd (u c) (fun r ↦ if smsModeMask k r then α r else β r) =
      (u a k (α k) * ⟪u b k, u c k⟫_ℝ) *
        ∏ l ∈ Finset.univ.erase k, (⟪u a l, u b l⟫_ℝ * u c l (α l)) := by
  let F : ∀ r : Fin m, ι r → ℝ := fun r y ↦
    if smsModeMask k r then (u a r y * u b r y) * u c r (α r)
    else u a r (α r) * (u b r y * u c r y)
  have hF : (∑ β : Π r : Fin m, ι r, smsTensorProd (u a)
        (fun r ↦ if smsModeMask k r then β r else α r) * smsTensorProd (u b) β *
        smsTensorProd (u c) (fun r ↦ if smsModeMask k r then α r else β r)) =
      ∑ β : Π r : Fin m, ι r, ∏ r : Fin m, F r (β r) :=
    Finset.sum_congr rfl fun β _ ↦ by
      simp only [smsTensorProd_apply, F, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦ by cases smsModeMask k r <;> simp; ring
  rw [hF, ← Fintype.prod_sum F, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [F, smsModeMask_apply, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; congr 1
  · simp_rw [← Finset.mul_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · refine Finset.prod_congr rfl fun l hl ↦ ?_
    simp only [bne_iff_ne.mpr (Finset.mem_erase.mp hl).1, ↓reduceIte]
    simp_rw [← Finset.sum_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Forward solutions `u` of the SMS model on unit spheres induce solutions
`T p t := smsTensorProd (u p t)` of `smsTensorRhs`, and conversely any solution `T` of
`smsTensorRhs` with factorized unit-sphere initial data stays factorized. -/
theorem prop2_3_separability (κ : ℝ) {u₀ : Fin N → Π k : Fin m, EuclideanSpace ℝ (ι k)}
    (hu0 : ∀ p k, ‖u₀ p k‖ = 1) :
    (∀ u : Fin N → ℝ → Π k : Fin m, EuclideanSpace ℝ (ι k), (∀ p, u p 0 = u₀ p) →
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ p k,
        HasDerivWithinAt (fun s ↦ u p s k) (smsRhs κ (fun q ↦ u q t) p k) (Set.Ici 0) t) →
      ∀ t ∈ Set.Ici (0 : ℝ), ∀ p, HasDerivWithinAt (fun s ↦ smsTensorProd (u p s))
        (smsTensorRhs κ (fun q ↦ smsTensorProd (u q t)) p) (Set.Ici 0) t) ∧
    (∀ T : Fin N → ℝ → EuclideanSpace ℝ (Π k : Fin m, ι k), (∀ p, T p 0 = smsTensorProd (u₀ p)) →
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ p,
        HasDerivWithinAt (T p) (smsTensorRhs κ (fun q ↦ T q t) p) (Set.Ici 0) t) →
      ∃ u : Fin N → ℝ → Π k : Fin m, EuclideanSpace ℝ (ι k), (∀ p, u p 0 = u₀ p) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ p k,
          ‖u p t k‖ = 1 ∧ HasDerivAt (fun s ↦ u p s k) (smsRhs κ (fun q ↦ u q t) p k) t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ p, T p t = smsTensorProd (u p t))) := by
  have hfwd : ∀ u : Fin N → ℝ → Π k : Fin m, EuclideanSpace ℝ (ι k), (∀ p, u p 0 = u₀ p) →
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ p k,
        HasDerivWithinAt (fun s ↦ u p s k) (smsRhs κ (fun q ↦ u q t) p k) (Set.Ici 0) t) →
      ∀ t ∈ Set.Ici (0 : ℝ), ∀ p, HasDerivWithinAt (fun s ↦ smsTensorProd (u p s))
        (smsTensorRhs κ (fun q ↦ smsTensorProd (u q t)) p) (Set.Ici 0) t := fun u h0 hu t ht p ↦ by
    have hnorm := sms_sphere_invariance (fun i k ↦ by rw [h0 i]; exact hu0 i k) hu t ht
    have hunit : ∀ k, ⟪u p t k, u p t k⟫_ℝ = 1 :=
      fun k ↦ by rw [real_inner_self_eq_norm_sq, hnorm p k, one_pow]
    have hpi := hasDerivWithinAt_pi.2 fun α : Π k : Fin m, ι k ↦
      HasDerivWithinAt.fun_finsetProd (u := Finset.univ) (f := fun k s ↦ u p s k (α k)) fun k _ ↦
        ((ContinuousLinearMap.proj (R := ℝ) (α k)).comp
          (eucOfLpCLM (ι k))).hasFDerivAt.comp_hasDerivWithinAt t (hu t ht p k)
    refine ((eucToLpCLM (Π k : Fin m, ι k)).hasFDerivAt.comp_hasDerivWithinAt t hpi).congr_deriv ?_
    ext α
    simp only [eucToLpCLM_apply, eucOfLpCLM_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.proj_apply, WithLp.ofLp_toLp, smsTensorRhs_apply,
      PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, smsRhs_apply, div_eq_mul_inv,
      ltModeTerm_apply]
    have hrhs_eq : (∑ k : Fin m, ∑ l : Fin N, ∑ β : Π r : Fin m, ι r,
        (smsTensorProd (u l t) (fun r ↦ if smsModeMask k r then β r else α r) *
            smsTensorProd (u p t) β *
            smsTensorProd (u p t) (fun r ↦ if smsModeMask k r then α r else β r) -
          smsTensorProd (u p t) (fun r ↦ if smsModeMask k r then β r else α r) *
            smsTensorProd (u l t) β *
            smsTensorProd (u p t) (fun r ↦ if smsModeMask k r then α r else β r))) =
        ∑ k : Fin m, ∑ l : Fin N,
          ((u l t k (α k) * ⟪u p t k, u p t k⟫_ℝ) *
              ∏ l_1 ∈ Finset.univ.erase k, (⟪u l t l_1, u p t l_1⟫_ℝ * u p t l_1 (α l_1)) -
            (u p t k (α k) * ⟪u l t k, u p t k⟫_ℝ) *
              ∏ l_1 ∈ Finset.univ.erase k, (⟪u p t l_1, u l t l_1⟫_ℝ * u p t l_1 (α l_1))) :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        rw [Finset.sum_sub_distrib, sum_smsTensorProd_mask (fun q ↦ u q t) l p p k α,
          sum_smsTensorProd_mask (fun q ↦ u q t) p l p k α]
    rw [hrhs_eq]
    simp_rw [hunit, mul_one]
    change ∑ k : Fin m, (∏ l ∈ Finset.univ.erase k, (u p t l (α l))) *
        (κ * (N : ℝ)⁻¹ * ∑ l : Fin N, (∏ j ∈ Finset.univ.erase k, ⟪u p t j, u l t j⟫_ℝ) *
          (u l t k (α k) - ⟪u p t k, u l t k⟫_ℝ * u p t k (α k))) =
      κ * (N : ℝ)⁻¹ * ∑ k : Fin m, ∑ l : Fin N, _
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      have hcomm : ∀ r, ⟪u l t r, u p t r⟫_ℝ = ⟪u p t r, u l t r⟫_ℝ := fun r ↦ real_inner_comm _ _
      simp_rw [hcomm, Finset.prod_mul_distrib]; ring
  refine ⟨hfwd, fun T hT0 hT ↦ ?_⟩
  obtain ⟨u, h0, hsol, _⟩ := sms_existsUnique_globalForward κ u₀ hu0
  exact ⟨u, h0, hsol, smsTensor_eqOn_Ici (fun p ↦ by rw [hT0 p, h0 p]) hT
    (hfwd u h0 (fun t ht p k ↦ (hsol t ht p k).2.hasDerivWithinAt))⟩

private lemma sms_inner_deriv_bound [NeZero m] [NeZero N] {κ c : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c)
    {u : Fin N → Π k : Fin m, EuclideanSpace ℝ (ι k)} (hnu : ∀ r l, ‖u r l‖ = 1)
    (hge : ∀ l p q, c ≤ ⟪u p l, u q l⟫_ℝ) {k : Fin m} {i j : Fin N} (hij : ⟪u i k, u j k⟫_ℝ = c) :
    2 * κ * c ^ m * (1 - c) ≤ ⟪u i k, smsRhs κ u j k⟫_ℝ + ⟪smsRhs κ u i k, u j k⟫_ℝ := by
  have hc1 : c ≤ 1 :=
    hij ▸ (real_inner_le_norm (u i k) (u j k)).trans (by rw [hnu i k, hnu j k, mul_one])
  rw [show ⟪u i k, smsRhs κ u j k⟫_ℝ + ⟪smsRhs κ u i k, u j k⟫_ℝ = (κ / (N : ℝ)) * ∑ q : Fin N,
      ((∏ l ∈ Finset.univ.erase k, ⟪u j l, u q l⟫_ℝ) * (⟪u i k, u q k⟫_ℝ - ⟪u j k, u q k⟫_ℝ * c) +
        (∏ l ∈ Finset.univ.erase k, ⟪u i l, u q l⟫_ℝ) *
          (⟪u j k, u q k⟫_ℝ - ⟪u i k, u q k⟫_ℝ * c)) from by
    simp only [smsRhs_apply, inner_smul_right, inner_smul_left, inner_sum, sum_inner,
      inner_sub_right, inner_sub_left, hij, conj_trivial]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [real_inner_comm (u q k) (u j k)],
    show c ^ m = c ^ (m - 1 + 1) by rw [Nat.sub_add_cancel NeZero.one_le]]
  have hprod : ∀ p q, c ^ (m - 1) ≤ ∏ l ∈ Finset.univ.erase k, ⟪u p l, u q l⟫_ℝ := fun p q ↦ by
    have hcard : (Finset.univ.erase k).card = m - 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
    rw [← hcard, ← Finset.prod_const c]
    exact Finset.prod_le_prod₀ (s := Finset.univ.erase k) (fun _ _ ↦ hc) fun l _ ↦ hge l p q
  exact sum_pos_cone_inner_deriv_le (r := m - 1) hκ hc hc1 (hprod j) (hprod i)
    (hge k i) (hge k j)
    (fun q ↦ by simpa [hnu i k, hnu q k] using real_inner_le_norm (u i k) (u q k))
    (fun q ↦ by simpa [hnu j k, hnu q k] using real_inner_le_norm (u j k) (u q k))

private lemma norm_smsTensorProd_sub_le (u w : Π k : Fin m, EuclideanSpace ℝ (ι k))
    (hu : ∀ k, ‖u k‖ = 1) (hw : ∀ k, ‖w k‖ = 1) :
    ‖smsTensorProd u - smsTensorProd w‖ ≤ ∑ k : Fin m, ‖u k - w k‖ := by
  let mix : Finset (Fin m) → Π k : Fin m, EuclideanSpace ℝ (ι k) :=
    fun s k ↦ if k ∈ s then w k else u k
  have hmix : ∀ s : Finset (Fin m),
      ‖smsTensorProd u - smsTensorProd (mix s)‖ ≤ ∑ k ∈ s, ‖u k - w k‖ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert k s hks ih =>
      have hnm : ∀ r l, ‖mix r l‖ = 1 :=
        fun r l ↦ by dsimp only [mix]; split_ifs <;> [exact hw l; exact hu l]
      have hnsq : ‖smsTensorProd (mix s) - smsTensorProd (mix (insert k s))‖ ^ 2 =
          ‖u k - w k‖ ^ 2 := by
        have h1 : ⟪smsTensorProd (mix s), smsTensorProd (mix s)⟫_ℝ = 1 := by simp [hnm]
        have h2 : ⟪smsTensorProd (mix (insert k s)), smsTensorProd (mix (insert k s))⟫_ℝ = 1 := by
          simp [hnm]
        have h12 : ⟪smsTensorProd (mix s), smsTensorProd (mix (insert k s))⟫_ℝ = ⟪u k, w k⟫_ℝ := by
          rw [inner_smsTensorProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          have hp : ∏ l ∈ Finset.univ.erase k, ⟪mix s l, mix (insert k s) l⟫_ℝ = 1 :=
            Finset.prod_eq_one fun l hl ↦ by
              simp [mix, (Finset.mem_erase.mp hl).1, hnm s l]
          rw [hp, mul_one]; simp [mix, hks]
        have h21 : ⟪smsTensorProd (mix (insert k s)), smsTensorProd (mix s)⟫_ℝ = ⟪w k, u k⟫_ℝ := by
          rw [real_inner_comm, h12, real_inner_comm]
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sub_left,
          inner_sub_right, inner_sub_right, inner_sub_left, inner_sub_right, inner_sub_right,
          h1, h2, h12, h21, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu k, hw k,
          real_inner_comm (w k) (u k)]; ring
      rw [Finset.sum_insert hks, add_comm, ← sub_add_sub_cancel (smsTensorProd u)
        (smsTensorProd (mix s)) (smsTensorProd (mix (insert k s)))]
      exact (norm_add_le _ _).trans (add_le_add ih (le_of_sq_le_sq hnsq.le (norm_nonneg _)))
  simpa [mix] using hmix Finset.univ

/-- Under `0 < κ` and strictly positive initial inner products in every factor, `T` stays
completely separable, the positivity cone has uniform floor `c₀ > 0`, and
`‖T i t - T j t‖ ≤ m * √(2 * (1 - c₀)) * exp(-κ * c₀ ^ m * t) → 0`. -/
theorem prop2_3_aggregation [NeZero m] [NeZero N] {κ : ℝ}
    {u : Fin N → ℝ → Π k : Fin m, EuclideanSpace ℝ (ι k)}
    {T : Fin N → ℝ → EuclideanSpace ℝ (Π k : Fin m, ι k)}
    (hκ : 0 < κ) (hu0 : ∀ p k, ‖u p 0 k‖ = 1) (hpos0 : ∀ k i j, 0 < ⟪u i 0 k, u j 0 k⟫_ℝ)
    (hT0 : ∀ p, T p 0 = smsTensorProd (fun k ↦ u p 0 k))
    (hu : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i k,
      HasDerivWithinAt (fun s ↦ u i s k) (smsRhs κ (fun j ↦ u j t) i k) (Set.Ici 0) t)
    (hT : ∀ t ∈ Set.Ici (0 : ℝ), ∀ p,
      HasDerivWithinAt (T p) (smsTensorRhs κ (fun q ↦ T q t) p) (Set.Ici 0) t) :
    (∀ t ∈ Set.Ici (0 : ℝ), ∀ p, T p t = smsTensorProd (u p t)) ∧
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ (∀ t ∈ Set.Ici (0 : ℝ), ∀ k i j, c₀ ≤ ⟪u i t k, u j t k⟫_ℝ) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i j,
        ‖T i t - T j t‖ ≤ (m : ℝ) * Real.sqrt (2 * (1 - c₀)) * Real.exp (-(κ * c₀ ^ m) * t)) ∧
      Tendsto (fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
        ‖T p.1 t - T p.2 t‖) atTop (𝓝 0) := by
  have hsep : ∀ t ∈ Set.Ici (0 : ℝ), ∀ p, T p t = smsTensorProd (u p t) := by
    obtain ⟨u', h0', hsol', heq⟩ := (prop2_3_separability κ hu0).2 T hT0 hT
    have hu_eq := sms_eqOn_Ici (fun p ↦ (h0' p).symm) hu
      fun t ht p k ↦ (hsol' t ht p k).2.hasDerivWithinAt
    intro t ht p; rw [heq t ht p, hu_eq t ht p]
  have hnorm := sms_sphere_invariance hu0 hu
  let g : Fin m × Fin N × Fin N → ℝ → ℝ := fun x t ↦ ⟪u x.2.1 t x.1, u x.2.2 t x.1⟫_ℝ
  let g' : Fin m × Fin N × Fin N → ℝ → ℝ := fun x t ↦
    ⟪u x.2.1 t x.1, smsRhs κ (fun j ↦ u j t) x.2.2 x.1⟫_ℝ +
      ⟪smsRhs κ (fun j ↦ u j t) x.2.1 x.1, u x.2.2 t x.1⟫_ℝ
  obtain ⟨hc₀_pos, hc₀_le1, hfloor, hexp⟩ := inner_exp_decay_of_pos_cone (g := g) (g' := g')
    (rate := fun c ↦ 2 * κ * c ^ m) (0, 0, 0)
    (fun x s hs ↦ (hu s hs x.2.1 x.1).inner ℝ (hu s hs x.2.2 x.1)) (fun x ↦ hpos0 x.1 x.2.1 x.2.2)
    (fun x ↦ by
      simpa [g, hu0 x.2.1 x.1, hu0 x.2.2 x.1] using
        real_inner_le_norm (u x.2.1 0 x.1) (u x.2.2 0 x.1))
    (fun s hs ↦ by simp [g, hnorm s hs 0 0]) (fun _ _ ↦ by positivity)
    (fun a ha b _ hab ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab m) (by positivity))
    (fun s hs _ _ hc hge hxc ↦
      sms_inner_deriv_bound hκ hc (hnorm s hs) (fun l p q ↦ hge (l, p, q)) hxc)
  set c₀ := Finset.univ.inf' Finset.univ_nonempty (fun x ↦ g x 0)
  have hbound : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i j,
      ‖T i t - T j t‖ ≤ (m : ℝ) * Real.sqrt (2 * (1 - c₀)) * Real.exp (-(κ * c₀ ^ m) * t) := by
    intro t ht i j; rw [hsep t ht i, hsep t ht j]
    have hbk := fun k ↦ exp_sync_pair_bound (r := κ * c₀ ^ m) hc₀_le1 (u := fun r t ↦ u r t k)
      (fun s hs r ↦ hnorm s hs r k)
      (fun s hs p q ↦ by simpa [g, mul_assoc] using hexp s hs (k, p, q)) t ht i j
    calc ‖smsTensorProd (u i t) - smsTensorProd (u j t)‖
        ≤ ∑ k : Fin m, ‖u i t k - u j t k‖ :=
            norm_smsTensorProd_sub_le (u i t) (u j t) (hnorm t ht i) (hnorm t ht j)
      _ ≤ ∑ _k : Fin m, (Real.sqrt (2 * (1 - c₀)) * Real.exp (-(κ * c₀ ^ m) * t)) :=
            Finset.sum_le_sum fun k _ ↦ hbk k
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact ⟨hsep, c₀, hc₀_pos, hc₀_le1, fun t ht k i j ↦ hfloor t ht (k, i, j), hbound,
    tendsto_sup'_pair_exp_zero (g := fun i j t ↦ ‖T i t - T j t‖)
      (C := (m : ℝ) * Real.sqrt (2 * (1 - c₀))) (r := κ * c₀ ^ m)
      (mul_pos hκ (pow_pos hc₀_pos m)) (fun _ _ _ ↦ norm_nonneg _) hbound⟩

/-- Concrete `S¹ × S¹ × S²` (`m = 3`, `N = 2`, `κ = 1`) completely separable aggregation witness. -/
theorem sms_s1_s1_s2_sync_witness :
    let dims : Fin 3 → ℕ := ![2, 2, 3]
    ∃ (u : Fin 2 → ℝ → Π k : Fin 3, EuclideanSpace ℝ (Fin (dims k)))
      (T : Fin 2 → ℝ → EuclideanSpace ℝ (Π k : Fin 3, Fin (dims k))),
      T 0 0 ≠ T 1 0 ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ p k,
        ‖u p t k‖ = 1 ∧ HasDerivAt (fun r ↦ u p r k) (smsRhs 1 (fun q ↦ u q t) p k) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ p, T p t = smsTensorProd (u p t) ∧
        HasDerivAt (T p) (smsTensorRhs 1 (fun q ↦ T q t) p) t) ∧
      Tendsto (fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦
        ‖T p.1 t - T p.2 t‖) atTop (𝓝 0) := by
  intro dims
  let u₀ : Fin 2 → Π k : Fin 3, EuclideanSpace ℝ (Fin (dims k))
    | 0, 0 => !₂[1, 0]
    | 0, 1 => !₂[1, 0]
    | 0, 2 => !₂[1, 0, 0]
    | 1, 0 => !₂[4 / 5, 3 / 5]
    | 1, 1 => !₂[3 / 5, 4 / 5]
    | 1, 2 => !₂[4 / 5, 3 / 5, 0]
  have hn2 : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ‖!₂[a, b]‖ = 1 := fun a b h ↦ by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa [Fin.sum_univ_two] using h
  have hn3 : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 → ‖!₂[a, b, c]‖ = 1 := fun a b c h ↦ by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa [Fin.sum_univ_three] using h
  have hu0 : ∀ p k, ‖u₀ p k‖ = 1 := fun p k ↦ by
    fin_cases p <;> fin_cases k
    · exact hn2 1 0 (by norm_num)
    · exact hn2 1 0 (by norm_num)
    · exact hn3 1 0 0 (by norm_num)
    · exact hn2 (4 / 5) (3 / 5) (by norm_num)
    · exact hn2 (3 / 5) (4 / 5) (by norm_num)
    · exact hn3 (4 / 5) (3 / 5) 0 (by norm_num)
  have hi2 : ∀ a b c d : ℝ, 0 < a * c + b * d → 0 < ⟪!₂[a, b], !₂[c, d]⟫_ℝ := fun a b c d h ↦ by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using h
  have hi3 : ∀ a b c d e f : ℝ, 0 < a * d + b * e + c * f →
      0 < ⟪!₂[a, b, c], !₂[d, e, f]⟫_ℝ := fun a b c d e f h ↦ by
    simpa [PiLp.inner_apply, Fin.sum_univ_three, mul_comm, add_assoc] using h
  have hpos0 : ∀ k i j, 0 < ⟪u₀ i k, u₀ j k⟫_ℝ := fun k i j ↦ by
    fin_cases k <;> fin_cases i <;> fin_cases j
    · exact hi2 1 0 1 0 (by norm_num)
    · exact hi2 1 0 (4 / 5) (3 / 5) (by norm_num)
    · exact hi2 (4 / 5) (3 / 5) 1 0 (by norm_num)
    · exact hi2 (4 / 5) (3 / 5) (4 / 5) (3 / 5) (by norm_num)
    · exact hi2 1 0 1 0 (by norm_num)
    · exact hi2 1 0 (3 / 5) (4 / 5) (by norm_num)
    · exact hi2 (3 / 5) (4 / 5) 1 0 (by norm_num)
    · exact hi2 (3 / 5) (4 / 5) (3 / 5) (4 / 5) (by norm_num)
    · exact hi3 1 0 0 1 0 0 (by norm_num)
    · exact hi3 1 0 0 (4 / 5) (3 / 5) 0 (by norm_num)
    · exact hi3 (4 / 5) (3 / 5) 0 1 0 0 (by norm_num)
    · exact hi3 (4 / 5) (3 / 5) 0 (4 / 5) (3 / 5) 0 (by norm_num)
  obtain ⟨u, h0u, hsol_u, _⟩ := sms_existsUnique_globalForward 1 u₀ hu0
  obtain ⟨T, h0T, hsol_T, _⟩ :=
    smsTensor_existsUnique_globalForward 1 (fun p ↦ smsTensorProd (u₀ p))
  obtain ⟨hsep, _, _, _, _, _, htend⟩ := prop2_3_aggregation (u := u) (T := T) one_pos
    (fun p k ↦ by rw [h0u p]; exact hu0 p k)
    (fun k i j ↦ by rw [h0u i, h0u j]; exact hpos0 k i j)
    (fun p ↦ by rw [h0T p, h0u p])
    (fun t ht i k ↦ (hsol_u t ht i k).2.hasDerivWithinAt)
    (fun t ht p ↦ (hsol_T t ht p).2.hasDerivWithinAt)
  refine ⟨u, T, fun h ↦ ?_, hsol_u, fun t ht p ↦ ⟨hsep t ht p, (hsol_T t ht p).2⟩, htend⟩
  let z : Π k : Fin 3, Fin (dims k) := fun k ↦ ⟨0, by fin_cases k <;> decide⟩
  have hval := congrArg (fun f : EuclideanSpace ℝ (Π k : Fin 3, Fin (dims k)) ↦ f z) h
  rw [h0T 0, h0T 1] at hval
  simp only [smsTensorProd_apply, Fin.prod_univ_three, z] at hval
  change (1 : ℝ) * 1 * 1 = (4 / 5 : ℝ) * (3 / 5) * (4 / 5) at hval
  norm_num at hval

end SMS

end Papers.arxiv_2103_17029
