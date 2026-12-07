/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Links, "The Yang-Baxter paradox",
   arXiv:2105.02437 (v2), https://arxiv.org/abs/2105.02437, DOI:
   https://doi.org/10.1088/1751-8121/abfe48. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.WeylAlgebra.FockSpace
public import PaperLib.RingTheory.WeylAlgebra.OrderedEval
public import PaperLib.RingTheory.WeylAlgebra.Simplicity

import Mathlib.Tactic.NoncommRing

/-!
# Section 2: Core Definitions of Bosonic Hamiltonians and Integrability

This module formalizes the core mathematical definitions and invariance properties from Section 2
(`Preliminaries`) of Jon Links, *The Yang-Baxter paradox* (`arXiv:2105.02437v2`), strictly inside
`namespace Papers.arxiv_2105_02437` on the canonical carriers `WeylAlgebra ℂ σ` and
`WeylAlgebra.BargmannFockSpace σ`:

* Canonical boson operators `bosonCreate` ($b_l^\dagger = X_l$) and `bosonAnnihilate` ($b_l = D_l$)
  with canonical commutation relations and number operators `modeNumberOp`.
* **Definition 1 (``)**: `IsNontrivialPoly`, `IsBosonicHamiltonian`, and
  `HasDegreesOfFreedom` (requiring $H \notin \mathrm{supportedIn}\,\mathbb{C}\,\sigma\,S$ for
  every proper subset $S \subsetneq \mathcal{B}$).
* **Definition 2 (``)**: `IsConservedOperator`.
* **Definition 3 (``)** & **Remark 2 (``)**: `ConservesTotalNumber`,
  Fock sector invariance, factorial dimension identity, and scalar action of $N$ on $V(n)$.
* **Definition 4**: `IsFunctionallyDependent` and `IsFunctionallyIndependent`.
* **Definition 5 (``)** & **Definition 6 (``)**: `IsCompletelyIntegrable`
  and `IsYangBaxterIntegrable`, together with invariance under real scalar shifts, mode-index
  equivalences `weylRenameEquiv`, and unitary Bogoliubov mode-mixing equivalences
  `WeylAlgebra.weylUnitaryAlgEquiv`.

Remark 1 (non-polynomiality of the vacuum projector $P_0 = |0\rangle\langle 0|$) and Subsection
2.1 (the one-dimensional periodic Bose–Hubbard model and dimer integrability) are formalized in
`Papers.arxiv_2105_02437.BoseHubbard`.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2105_02437

/-! ### Canonical boson operators and commutation relations -/

section BosonOperators

variable {σ : Type*}

/-- Canonical boson creation operator $b_l^\dagger$, represented as `WeylAlgebra.X ℂ l`. -/
noncomputable def bosonCreate (l : σ) : WeylAlgebra ℂ σ :=
  WeylAlgebra.X ℂ l

/-- Canonical boson annihilation operator $b_l$, represented as `WeylAlgebra.D ℂ l`. -/
noncomputable def bosonAnnihilate (l : σ) : WeylAlgebra ℂ σ :=
  WeylAlgebra.D ℂ l

/-- Mode number operator $N_l = b_l^\dagger b_l$ for mode `l : σ`. -/
noncomputable def modeNumberOp (l : σ) : WeylAlgebra ℂ σ :=
  bosonCreate l * bosonAnnihilate l

/-- Definitional equality for `bosonCreate`. -/
theorem bosonCreate_def (l : σ) : bosonCreate l = WeylAlgebra.X ℂ l := by rfl

/-- Definitional equality for `bosonAnnihilate`. -/
theorem bosonAnnihilate_def (l : σ) : bosonAnnihilate l = WeylAlgebra.D ℂ l := by rfl

/-- Definitional equality for `modeNumberOp`. -/
theorem modeNumberOp_def (l : σ) :
    modeNumberOp l = WeylAlgebra.X ℂ l * WeylAlgebra.D ℂ l := by rfl

/-- Adjoint of $b_l^\dagger$ is $b_l$. -/
@[simp] theorem star_bosonCreate (l : σ) : star (bosonCreate l) = bosonAnnihilate l :=
  WeylAlgebra.star_X l

/-- Adjoint of $b_l$ is $b_l^\dagger$. -/
@[simp] theorem star_bosonAnnihilate (l : σ) : star (bosonAnnihilate l) = bosonCreate l :=
  WeylAlgebra.star_D l

/-- Each mode number operator $b_l^\dagger b_l$ is self-adjoint. -/
@[simp] theorem isSelfAdjoint_modeNumberOp (l : σ) : IsSelfAdjoint (modeNumberOp l) :=
  WeylAlgebra.isSelfAdjoint_X_mul_D l

/-- Canonical boson commutation relation $[b_l, b_l^\dagger] = 1$. -/
theorem comm_bosonAnnihilate_bosonCreate_self (l : σ) :
    bosonAnnihilate l * bosonCreate l - bosonCreate l * bosonAnnihilate l = 1 :=
  WeylAlgebra.D_mul_X_sub_X_mul_D_self l

/-- Reordering identity $b_l b_l^\dagger = b_l^\dagger b_l + 1$. -/
theorem bosonAnnihilate_mul_bosonCreate_self (l : σ) :
    bosonAnnihilate l * bosonCreate l = bosonCreate l * bosonAnnihilate l + 1 :=
  WeylAlgebra.D_mul_X_self l

/-- Distinct-mode commutation $[b_k, b_l^\dagger] = 0$ for $k \neq l$. -/
theorem commute_bosonAnnihilate_bosonCreate_of_ne {k l : σ} (hkl : k ≠ l) :
    Commute (bosonAnnihilate k) (bosonCreate l) :=
  WeylAlgebra.D_mul_X_of_ne hkl

/-- Annihilation operators commute: $[b_k, b_l] = 0$. -/
theorem commute_bosonAnnihilate (k l : σ) :
    Commute (bosonAnnihilate k) (bosonAnnihilate l) :=
  WeylAlgebra.D_mul_D k l

/-- Creation operators commute: $[b_k^\dagger, b_l^\dagger] = 0$. -/
theorem commute_bosonCreate (k l : σ) :
    Commute (bosonCreate k) (bosonCreate l) :=
  WeylAlgebra.X_mul_X k l

/-- Mode number operators commute pairwise: $[N_k, N_l] = 0$. -/
theorem commute_modeNumberOp (k l : σ) :
    Commute (modeNumberOp k) (modeNumberOp l) := by
  rcases eq_or_ne k l with rfl | hkl
  · exact Commute.refl _
  · exact ((commute_bosonCreate k l).mul_right
      (commute_bosonAnnihilate_bosonCreate_of_ne hkl.symm).symm).mul_left
      ((commute_bosonAnnihilate_bosonCreate_of_ne hkl).mul_right (commute_bosonAnnihilate k l))

/-- Total number operator equals the sum of mode number operators:
$N = \sum_l b_l^\dagger b_l$. -/
theorem totalNumberOp_eq_sum_modeNumberOp [Fintype σ] :
    WeylAlgebra.totalNumberOp ℂ σ = ∑ l : σ, modeNumberOp l := by
  rw [WeylAlgebra.totalNumberOp_def]; rfl

/-- Commutator identity $[b_k^\dagger b_l, N] = 0$ for every pair of modes $k, l \in \sigma$. -/
theorem commute_bosonCreate_mul_bosonAnnihilate_totalNumberOp [Fintype σ] (k l : σ) :
    Commute (bosonCreate k * bosonAnnihilate l) (WeylAlgebra.totalNumberOp ℂ σ) := by
  classical
  have hterm : ∀ m : σ,
      (bosonCreate k * bosonAnnihilate l) * modeNumberOp m -
        modeNumberOp m * (bosonCreate k * bosonAnnihilate l) =
      (if m = l then bosonCreate k * bosonAnnihilate l else 0) -
        (if m = k then bosonCreate k * bosonAnnihilate l else 0) := by
    intro m
    rw [modeNumberOp_def, bosonCreate_def, bosonAnnihilate_def]
    rcases eq_or_ne m k with rfl | hmk <;> rcases eq_or_ne m l with rfl | hml
    · simp only [↓reduceIte, sub_self]
    · simp only [hml, ↓reduceIte, zero_sub]
      have h1 : WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ l * (WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ m) =
          WeylAlgebra.X ℂ m * WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ m * WeylAlgebra.D ℂ l := by
        calc
          WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ l * (WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ m)
            = WeylAlgebra.X ℂ m * (WeylAlgebra.D ℂ l * WeylAlgebra.X ℂ m) * WeylAlgebra.D ℂ m := by
                noncomm_ring
          _ = WeylAlgebra.X ℂ m * (WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ l) * WeylAlgebra.D ℂ m := by
                rw [WeylAlgebra.D_mul_X_of_ne hml.symm]
          _ = WeylAlgebra.X ℂ m * WeylAlgebra.X ℂ m * (WeylAlgebra.D ℂ l * WeylAlgebra.D ℂ m) := by
                noncomm_ring
          _ = WeylAlgebra.X ℂ m * WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ m * WeylAlgebra.D ℂ l := by
                rw [WeylAlgebra.D_mul_D l m]; noncomm_ring
      have h2 : WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ m * (WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ l) =
          WeylAlgebra.X ℂ m * WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ m * WeylAlgebra.D ℂ l +
            WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ l := by
        calc
          WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ m * (WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ l)
            = WeylAlgebra.X ℂ m * (WeylAlgebra.D ℂ m * WeylAlgebra.X ℂ m) * WeylAlgebra.D ℂ l := by
                noncomm_ring
          _ = WeylAlgebra.X ℂ m * (WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ m + 1) *
                WeylAlgebra.D ℂ l := by
                rw [WeylAlgebra.D_mul_X_self m]
          _ = _ := by noncomm_ring
      rw [h1, h2]; abel
    · simp only [hmk, ↓reduceIte, sub_zero]
      have h1 : WeylAlgebra.X ℂ k * WeylAlgebra.D ℂ m * (WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ m) =
          WeylAlgebra.X ℂ k * WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ m * WeylAlgebra.D ℂ m +
            WeylAlgebra.X ℂ k * WeylAlgebra.D ℂ m := by
        calc
          WeylAlgebra.X ℂ k * WeylAlgebra.D ℂ m * (WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ m)
            = WeylAlgebra.X ℂ k * (WeylAlgebra.D ℂ m * WeylAlgebra.X ℂ m) * WeylAlgebra.D ℂ m := by
                noncomm_ring
          _ = WeylAlgebra.X ℂ k * (WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ m + 1) *
                WeylAlgebra.D ℂ m := by
                rw [WeylAlgebra.D_mul_X_self m]
          _ = _ := by noncomm_ring
      have h2 : WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ m * (WeylAlgebra.X ℂ k * WeylAlgebra.D ℂ m) =
          WeylAlgebra.X ℂ k * WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ m * WeylAlgebra.D ℂ m := by
        calc
          WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ m * (WeylAlgebra.X ℂ k * WeylAlgebra.D ℂ m)
            = WeylAlgebra.X ℂ m * (WeylAlgebra.D ℂ m * WeylAlgebra.X ℂ k) * WeylAlgebra.D ℂ m := by
                noncomm_ring
          _ = WeylAlgebra.X ℂ m * (WeylAlgebra.X ℂ k * WeylAlgebra.D ℂ m) * WeylAlgebra.D ℂ m := by
                rw [WeylAlgebra.D_mul_X_of_ne hmk]
          _ = (WeylAlgebra.X ℂ m * WeylAlgebra.X ℂ k) * WeylAlgebra.D ℂ m * WeylAlgebra.D ℂ m := by
                noncomm_ring
          _ = WeylAlgebra.X ℂ k * WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ m * WeylAlgebra.D ℂ m := by
                rw [WeylAlgebra.X_mul_X m k]
      rw [h1, h2]; abel
    · simp only [hmk, hml, ↓reduceIte, sub_self]
      have hcomm : Commute (WeylAlgebra.X ℂ k * WeylAlgebra.D ℂ l)
          (WeylAlgebra.X ℂ m * WeylAlgebra.D ℂ m) :=
        ((commute_bosonCreate k m).mul_right
          (commute_bosonAnnihilate_bosonCreate_of_ne hmk).symm).mul_left
          ((commute_bosonAnnihilate_bosonCreate_of_ne hml.symm).mul_right
            (commute_bosonAnnihilate l m))
      exact sub_eq_zero.mpr hcomm.eq
  rw [Commute, SemiconjBy, ← sub_eq_zero, totalNumberOp_eq_sum_modeNumberOp,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

end BosonOperators

/-! ### Definition 1: Bosonic Hamiltonians and degrees of freedom -/

section BosonicHamiltonian

variable {σ : Type*}

/-- Non-trivial polynomial dependence in the canonical boson operators: `w` is not a scalar multiple
of the identity $1 \in \mathrm{WeylAlgebra}\,\mathbb{C}\,\sigma$. -/
def IsNontrivialPoly (w : WeylAlgebra ℂ σ) : Prop :=
  w ∉ Set.range (algebraMap ℂ (WeylAlgebra ℂ σ))

/-- Definitional iff for `IsNontrivialPoly`. -/
@[simp] theorem isNontrivialPoly_iff {w : WeylAlgebra ℂ σ} :
    IsNontrivialPoly w ↔ ∀ c : ℂ, algebraMap ℂ (WeylAlgebra ℂ σ) c ≠ w := by
  simp [IsNontrivialPoly, Set.mem_range]

/-- Equivalently, `IsNontrivialPoly w` holds iff `1 ≤ w.totalDegree` in the PBW filtration. -/
theorem isNontrivialPoly_iff_one_le_totalDegree {w : WeylAlgebra ℂ σ} :
    IsNontrivialPoly w ↔ 1 ≤ w.totalDegree := by
  rw [IsNontrivialPoly, Set.mem_range, ← WeylAlgebra.mem_pbwDegreeLE_zero_iff,
    WeylAlgebra.mem_pbwDegreeLE]
  omega

/-- Criterion for `IsNontrivialPoly`: if `w` has a nonzero PBW coefficient at some
`(α, β) ≠ (0, 0)`, then `IsNontrivialPoly w`. -/
theorem isNontrivialPoly_of_pbw_coeff_ne_zero {w : WeylAlgebra ℂ σ}
    {p : (σ →₀ ℕ) × (σ →₀ ℕ)} (hp_ne : p ≠ (0, 0))
    (hcoeff : ((WeylAlgebra.universalPbwBasis ℂ σ).repr w) p ≠ 0) :
    IsNontrivialPoly w := by
  rw [isNontrivialPoly_iff_one_le_totalDegree]
  by_contra hlt
  have hle : w.totalDegree ≤ 0 := by omega
  have hp_deg := WeylAlgebra.totalDegree_le_iff.mp hle p (Finsupp.mem_support_iff.mpr hcoeff)
  have h1 : p.1 = 0 := by
    by_contra h1
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr h1
    have hpos : 0 < p.1 i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hsum : p.1 i ≤ p.1.sum fun _ n ↦ n := by
      rw [Finsupp.sum]
      exact Finset.single_le_sum (f := fun j ↦ p.1 j) (fun _ _ ↦ Nat.zero_le _) hi
    omega
  have h2 : p.2 = 0 := by
    by_contra h2
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr h2
    have hpos : 0 < p.2 i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hsum : p.2 i ≤ p.2.sum fun _ n ↦ n := by
      rw [Finsupp.sum]
      exact Finset.single_le_sum (f := fun j ↦ p.2 j) (fun _ _ ↦ Nat.zero_le _) hi
    omega
  exact hp_ne (Prod.ext h1 h2)

/-- Adding a scalar multiple of `1` preserves `IsNontrivialPoly`. -/
theorem isNontrivialPoly_add_algebraMap {w : WeylAlgebra ℂ σ} (c : ℂ) :
    IsNontrivialPoly (w + algebraMap ℂ (WeylAlgebra ℂ σ) c) ↔ IsNontrivialPoly w := by
  simp only [isNontrivialPoly_iff]
  refine ⟨fun h z hz ↦ h (z + c) ?_, fun h z hz ↦ h (z - c) ?_⟩
  · rw [map_add, hz]
  · rw [map_sub, sub_eq_iff_eq_add, hz]

/-- Adding `c • 1` preserves `IsNontrivialPoly`. -/
theorem isNontrivialPoly_add_smul_one {w : WeylAlgebra ℂ σ} (c : ℂ) :
    IsNontrivialPoly (w + c • (1 : WeylAlgebra ℂ σ)) ↔ IsNontrivialPoly w := by
  rw [← Algebra.algebraMap_eq_smul_one, isNontrivialPoly_add_algebraMap]

/-- Subtracting `c • 1` preserves `IsNontrivialPoly`. -/
theorem isNontrivialPoly_sub_smul_one {w : WeylAlgebra ℂ σ} (c : ℂ) :
    IsNontrivialPoly (w - c • (1 : WeylAlgebra ℂ σ)) ↔ IsNontrivialPoly w := by
  rw [sub_eq_add_neg, ← neg_smul, isNontrivialPoly_add_smul_one]

/-- Nonzero scalar multiplication preserves `IsNontrivialPoly`. -/
theorem isNontrivialPoly_smul_iff {w : WeylAlgebra ℂ σ} {c : ℂ} (hc : c ≠ 0) :
    IsNontrivialPoly (c • w) ↔ IsNontrivialPoly w := by
  simp only [isNontrivialPoly_iff]
  refine ⟨fun h z hz ↦ h (c * z) ?_, fun h z hz ↦ h (c⁻¹ * z) ?_⟩
  · rw [map_mul, Algebra.smul_def, hz]
  · rw [map_mul, ← Algebra.smul_def, hz, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Any non-scalar element of `WeylAlgebra ℂ σ` witnesses `Nonempty σ`. -/
theorem nonempty_of_isNontrivialPoly {w : WeylAlgebra ℂ σ} (hw : IsNontrivialPoly w) :
    Nonempty σ := by
  by_contra h_empty
  rw [not_nonempty_iff] at h_empty
  have hp0 : ∀ p : (σ →₀ ℕ) × (σ →₀ ℕ), p = (0, 0) := fun ⟨α, β⟩ ↦
    Prod.ext (Finsupp.ext fun i ↦ h_empty.elim i) (Finsupp.ext fun i ↦ h_empty.elim i)
  let r := (WeylAlgebra.universalPbwBasis ℂ σ).repr w
  have hw_eq : w = r (0, 0) • (1 : WeylAlgebra ℂ σ) := by
    have hlin := ((WeylAlgebra.universalPbwBasis ℂ σ).linearCombination_repr w).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
    by_cases hmem : (0, 0) ∈ r.support
    · have hsupp : r.support = {(0, 0)} := Finset.ext fun p ↦
        ⟨fun _ ↦ Finset.mem_singleton.mpr (hp0 p), fun hp ↦ by rwa [Finset.mem_singleton.mp hp]⟩
      rw [hsupp, Finset.sum_singleton, WeylAlgebra.universalPbwBasis_apply,
        WeylAlgebra.XMonomial_zero, WeylAlgebra.DMonomial_zero, mul_one] at hlin
      exact hlin
    · have hsupp : r.support = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
        hmem (hp0 p ▸ hp)
      rw [hsupp, Finset.sum_empty] at hlin
      rw [Finsupp.notMem_support_iff.mp hmem, zero_smul]
      exact hlin
  exact isNontrivialPoly_iff.mp hw (r (0, 0))
    (by rw [Algebra.algebraMap_eq_smul_one, hw_eq])

/-- **Definition 1 (``, part 1)**: A self-adjoint operator $H \in
\mathrm{WeylAlgebra}\,\mathbb{C}\,\sigma$ with non-trivial polynomial dependence in the canonical
boson operators is a *bosonic Hamiltonian*. -/
def IsBosonicHamiltonian (H : WeylAlgebra ℂ σ) : Prop :=
  IsSelfAdjoint H ∧ IsNontrivialPoly H

/-- Definitional iff for `IsBosonicHamiltonian`. -/
@[simp] theorem isBosonicHamiltonian_iff {H : WeylAlgebra ℂ σ} :
    IsBosonicHamiltonian H ↔ IsSelfAdjoint H ∧ IsNontrivialPoly H := by rfl

/-- Real scalar shifts $H + (c : \mathbb{C}) \cdot 1$ ($c \in \mathbb{R}$) preserve
`IsBosonicHamiltonian`. -/
theorem isBosonicHamiltonian_add_real_smul_one {H : WeylAlgebra ℂ σ} (c : ℝ) :
    IsBosonicHamiltonian (H + (c : ℂ) • (1 : WeylAlgebra ℂ σ)) ↔ IsBosonicHamiltonian H := by
  have hsa_c : IsSelfAdjoint ((c : ℂ) • (1 : WeylAlgebra ℂ σ)) := by
    rw [isSelfAdjoint_iff, WeylAlgebra.star_smul, Complex.star_def, Complex.conj_ofReal, star_one]
  refine ⟨fun ⟨hsa, hnt⟩ ↦ ⟨?_, (isNontrivialPoly_add_smul_one (c : ℂ)).mp hnt⟩,
    fun ⟨hsa, hnt⟩ ↦ ⟨hsa.add hsa_c, (isNontrivialPoly_add_smul_one (c : ℂ)).mpr hnt⟩⟩
  have hsub := hsa.sub hsa_c
  rwa [add_sub_cancel_right] at hsub

/-- Real scalar shifts $H - (c : \mathbb{C}) \cdot 1$ ($c \in \mathbb{R}$) preserve
`IsBosonicHamiltonian`. -/
theorem isBosonicHamiltonian_sub_real_smul_one {H : WeylAlgebra ℂ σ} (c : ℝ) :
    IsBosonicHamiltonian (H - (c : ℂ) • (1 : WeylAlgebra ℂ σ)) ↔ IsBosonicHamiltonian H := by
  have h := isBosonicHamiltonian_add_real_smul_one (H := H) (-c)
  rwa [Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg] at h

/-- **Definition 1 (``, part 2)**: $H \in \mathrm{WeylAlgebra}\,\mathbb{C}\,\sigma$
has $\mathcal{L} = |\sigma|$ *degrees of freedom* if $H$ cannot be expressed in the subalgebra
generated by any proper subset $S \subsetneq \mathcal{B} = \{b_l, b_l^\dagger : l \in \sigma\}$
(indexed by `σ ⊕ σ` via `WeylAlgebra.gen ℂ`). -/
def HasDegreesOfFreedom (H : WeylAlgebra ℂ σ) : Prop :=
  ∀ S : Set (σ ⊕ σ), S ≠ Set.univ → H ∉ WeylAlgebra.supportedIn ℂ σ S

/-- Definitional iff for `HasDegreesOfFreedom`. -/
theorem hasDegreesOfFreedom_def {H : WeylAlgebra ℂ σ} :
    HasDegreesOfFreedom H ↔
      ∀ S : Set (σ ⊕ σ), S ≠ Set.univ → H ∉ WeylAlgebra.supportedIn ℂ σ S := by rfl

/-- Necessary and sufficient PBW characterization of `HasDegreesOfFreedom H`: for every mode
`i : σ`, `H` has a nonzero PBW term involving `X ℂ i` ($b_i^\dagger$) and a nonzero PBW term
involving `D ℂ i` ($b_i$). -/
theorem hasDegreesOfFreedom_iff_pbw {H : WeylAlgebra ℂ σ} :
    HasDegreesOfFreedom H ↔
      (∀ i : σ, ∃ p ∈ ((WeylAlgebra.universalPbwBasis ℂ σ).repr H).support, p.1 i ≠ 0) ∧
      (∀ i : σ, ∃ p ∈ ((WeylAlgebra.universalPbwBasis ℂ σ).repr H).support, p.2 i ≠ 0) := by
  refine ⟨fun hdof ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨hX, hD⟩ S hS hmem ↦ hS ?_⟩
  · by_contra hno
    have hno' : ∀ p ∈ ((WeylAlgebra.universalPbwBasis ℂ σ).repr H).support, p.1 i = 0 := by
      intro p hp; by_contra hpi; exact hno ⟨p, hp, hpi⟩
    let S : Set (σ ⊕ σ) := {Sum.inl i}ᶜ
    have hS : S ≠ Set.univ := fun hu ↦ by
      have : Sum.inl i ∈ S := hu ▸ Set.mem_univ _
      exact this (Set.mem_singleton _)
    refine hdof S hS
      (WeylAlgebra.mem_supportedIn_iff_pbw.mpr fun p hp ↦ ⟨fun j hj ↦ ?_, fun j _ ↦ ?_⟩)
    · intro heq; cases heq; exact hj (hno' p hp)
    · intro heq; cases heq
  · by_contra hno
    have hno' : ∀ p ∈ ((WeylAlgebra.universalPbwBasis ℂ σ).repr H).support, p.2 i = 0 := by
      intro p hp; by_contra hpi; exact hno ⟨p, hp, hpi⟩
    let S : Set (σ ⊕ σ) := {Sum.inr i}ᶜ
    have hS : S ≠ Set.univ := fun hu ↦ by
      have : Sum.inr i ∈ S := hu ▸ Set.mem_univ _
      exact this (Set.mem_singleton _)
    refine hdof S hS
      (WeylAlgebra.mem_supportedIn_iff_pbw.mpr fun p hp ↦ ⟨fun j _ ↦ ?_, fun j hj ↦ ?_⟩)
    · intro heq; cases heq
    · intro heq; cases heq; exact hj (hno' p hp)
  · have hpbw := WeylAlgebra.mem_supportedIn_iff_pbw.mp hmem
    ext s
    simp only [Set.mem_univ, iff_true]
    rcases s with i | i
    · obtain ⟨p, hp, hpi⟩ := hX i
      exact (hpbw p hp).1 i hpi
    · obtain ⟨p, hp, hpi⟩ := hD i
      exact (hpbw p hp).2 i hpi

/-- For a self-adjoint operator $H$, `HasDegreesOfFreedom H` holds as soon as every mode
$i \in \sigma$ appears in at least one creation-monomial exponent of $H$'s PBW expansion. -/
theorem hasDegreesOfFreedom_of_isSelfAdjoint_of_forall_X {H : WeylAlgebra ℂ σ}
    (hsa : IsSelfAdjoint H)
    (hX : ∀ i : σ, ∃ p : (σ →₀ ℕ) × (σ →₀ ℕ),
      ((WeylAlgebra.universalPbwBasis ℂ σ).repr H) p ≠ 0 ∧ p.1 i ≠ 0) :
    HasDegreesOfFreedom H := by
  rw [hasDegreesOfFreedom_iff_pbw]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨p, hp, hi⟩ := hX i
    exact ⟨p, Finsupp.mem_support_iff.mpr hp, hi⟩
  · by_contra hno
    have hno' : ∀ p ∈ ((WeylAlgebra.universalPbwBasis ℂ σ).repr H).support, p.2 i = 0 := by
      intro p hp; by_contra hpi; exact hno ⟨p, hp, hpi⟩
    let S : Set (σ ⊕ σ) := {Sum.inr i}ᶜ
    have hmem : H ∈ WeylAlgebra.supportedIn ℂ σ S := by
      refine WeylAlgebra.mem_supportedIn_iff_pbw.mpr fun p hp ↦ ⟨fun j _ ↦ ?_, fun j hj ↦ ?_⟩
      · intro heq; cases heq
      · intro heq; cases heq; exact hj (hno' p hp)
    have hadj : ∀ w ∈ WeylAlgebra.supportedIn ℂ σ S,
        star w ∈ WeylAlgebra.supportedIn ℂ σ ({Sum.inl i}ᶜ) := by
      intro w hw
      rw [WeylAlgebra.supportedIn_def] at hw
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨s, hs, rfl⟩
        rcases s with j | j
        · simp only [WeylAlgebra.gen_inl, WeylAlgebra.star_X]
          exact WeylAlgebra.D_mem_supportedIn (by simp)
        · simp only [WeylAlgebra.gen_inr, WeylAlgebra.star_D]
          exact WeylAlgebra.X_mem_supportedIn (by simpa [S] using hs)
      · intro r
        rw [WeylAlgebra.star_algebraMap]
        exact Subalgebra.algebraMap_mem _ _
      · intro a b _ _ ha hb
        rw [star_add]
        exact Subalgebra.add_mem _ ha hb
      · intro a b _ _ ha hb
        rw [star_mul]
        exact Subalgebra.mul_mem _ hb ha
    have hstar_mem : star H ∈ WeylAlgebra.supportedIn ℂ σ ({Sum.inl i}ᶜ) := hadj H hmem
    rw [hsa.star_eq] at hstar_mem
    obtain ⟨p, hp, hi⟩ := hX i
    exact ((WeylAlgebra.mem_supportedIn_iff_pbw.mp hstar_mem) p
      (Finsupp.mem_support_iff.mpr hp)).1 i hi (Set.mem_singleton _)

/-- Adding a scalar multiple of `1` preserves `HasDegreesOfFreedom`. -/
theorem hasDegreesOfFreedom_add_smul_one {H : WeylAlgebra ℂ σ} (c : ℂ) :
    HasDegreesOfFreedom (H + c • (1 : WeylAlgebra ℂ σ)) ↔ HasDegreesOfFreedom H := by
  refine ⟨fun hdof S hS hmem ↦ hdof S hS ?_, fun hdof S hS hmem ↦ hdof S hS ?_⟩
  · exact Subalgebra.add_mem _ hmem (Subalgebra.smul_mem _ (Subalgebra.one_mem _) c)
  · have hsub := Subalgebra.sub_mem _ hmem (Subalgebra.smul_mem _ (Subalgebra.one_mem _) c)
    rwa [add_sub_cancel_right] at hsub

/-- Subtracting a scalar multiple of `1` preserves `HasDegreesOfFreedom`. -/
theorem hasDegreesOfFreedom_sub_smul_one {H : WeylAlgebra ℂ σ} (c : ℂ) :
    HasDegreesOfFreedom (H - c • (1 : WeylAlgebra ℂ σ)) ↔ HasDegreesOfFreedom H := by
  rw [sub_eq_add_neg, ← neg_smul, hasDegreesOfFreedom_add_smul_one]

/-- If `H` has full degrees of freedom and `Nonempty σ`, then `IsNontrivialPoly H`. -/
theorem isNontrivialPoly_of_hasDegreesOfFreedom [Nonempty σ] {H : WeylAlgebra ℂ σ}
    (hdof : HasDegreesOfFreedom H) : IsNontrivialPoly H := by
  intro ⟨c, hc⟩
  obtain ⟨i⟩ := ‹Nonempty σ›
  have hne : (∅ : Set (σ ⊕ σ)) ≠ Set.univ := fun h ↦ by
    have : (Sum.inl i : σ ⊕ σ) ∈ (∅ : Set (σ ⊕ σ)) := h ▸ Set.mem_univ _
    exact Set.notMem_empty _ this
  exact hdof ∅ hne (hc ▸ Subalgebra.algebraMap_mem _ c)

/-- Mode-subset consequence of `HasDegreesOfFreedom H`: $H$ cannot be expressed using creation and
annihilation operators from any proper mode subset $T \subsetneq \sigma$. -/
theorem not_mem_supportedIn_proper_modes {H : WeylAlgebra ℂ σ} (hdof : HasDegreesOfFreedom H)
    {T : Set σ} (hT : T ≠ Set.univ) :
    H ∉ WeylAlgebra.supportedIn ℂ σ (Sum.inl '' T ∪ Sum.inr '' T) := by
  refine hdof _ fun huniv ↦ hT ?_
  ext i
  simp only [Set.mem_univ, iff_true]
  have hmem : (Sum.inl i : σ ⊕ σ) ∈ Sum.inl '' T ∪ Sum.inr '' T := huniv ▸ Set.mem_univ _
  rcases hmem with ⟨j, hj, hij⟩ | ⟨j, _, hij⟩
  · cases hij; exact hj
  · cases hij

end BosonicHamiltonian

/-! ### Definition 2 & Remark 1: Conserved operators and exclusion of the vacuum projector -/

section ConservedOperators

variable {σ : Type*}

/-- **Definition 2 (``)**: A linear operator $K \in
\mathrm{WeylAlgebra}\,\mathbb{C}\,\sigma$ is a *conserved operator* of $H$ if $K$ has non-trivial
polynomial dependence in the canonical boson operators and commutes with $H$ ($[H, K] = 0$). -/
def IsConservedOperator (H K : WeylAlgebra ℂ σ) : Prop :=
  IsNontrivialPoly K ∧ Commute H K

/-- Definitional iff for `IsConservedOperator`. -/
@[simp] theorem isConservedOperator_iff {H K : WeylAlgebra ℂ σ} :
    IsConservedOperator H K ↔ IsNontrivialPoly K ∧ Commute H K := by rfl

/-- Every bosonic Hamiltonian is a conserved operator of itself. -/
theorem IsBosonicHamiltonian.isConservedOperator_self {H : WeylAlgebra ℂ σ}
    (hH : IsBosonicHamiltonian H) : IsConservedOperator H H :=
  ⟨hH.2, Commute.refl H⟩

/-- Conserved operators are preserved under scalar shifts $H \mapsto H + c \cdot 1$. -/
theorem isConservedOperator_add_smul_one_left {H K : WeylAlgebra ℂ σ} (c : ℂ) :
    IsConservedOperator (H + c • (1 : WeylAlgebra ℂ σ)) K ↔ IsConservedOperator H K := by
  have hc : Commute (c • (1 : WeylAlgebra ℂ σ)) K := by
    rw [← Algebra.algebraMap_eq_smul_one]; exact Algebra.commute_algebraMap_left c K
  refine ⟨fun ⟨hK, hcomm⟩ ↦ ⟨hK, ?_⟩, fun ⟨hK, hcomm⟩ ↦ ⟨hK, hcomm.add_left hc⟩⟩
  have hsub := hcomm.sub_left hc
  rwa [add_sub_cancel_right] at hsub


end ConservedOperators

/-! ### Definition 3 & Remark 2: Total particle number conservation and Fock decomposition -/

section TotalNumberConservation

variable {σ : Type*} [Fintype σ]

/-- **Definition 3 (``)**: A bosonic Hamiltonian $H$ *conserves total particle number*
if $[H, N] = 0$, where $N = \sum_{l \in \sigma} b_l^\dagger b_l$ is `WeylAlgebra.totalNumberOp ℂ σ`.
-/
def ConservesTotalNumber (H : WeylAlgebra ℂ σ) : Prop :=
  Commute H (WeylAlgebra.totalNumberOp ℂ σ)

/-- Definitional iff for `ConservesTotalNumber`. -/
@[simp] theorem conservesTotalNumber_iff {H : WeylAlgebra ℂ σ} :
    ConservesTotalNumber H ↔ Commute H (WeylAlgebra.totalNumberOp ℂ σ) := by rfl

/-- Total number conservation is invariant under scalar shifts $H \mapsto H + c \cdot 1$. -/
theorem conservesTotalNumber_add_smul_one {H : WeylAlgebra ℂ σ} (c : ℂ) :
    ConservesTotalNumber (H + c • (1 : WeylAlgebra ℂ σ)) ↔ ConservesTotalNumber H := by
  have hc : Commute (c • (1 : WeylAlgebra ℂ σ)) (WeylAlgebra.totalNumberOp ℂ σ) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commute_algebraMap_left c _
  refine ⟨fun h ↦ ?_, fun h ↦ h.add_left hc⟩
  have hsub := h.sub_left hc
  rwa [add_sub_cancel_right] at hsub

/-- **Remark 2 (``, sector invariance)**: If $H$ conserves total particle number,
then `fockRep σ H` preserves every finite-dimensional $n$-particle sector `particleSector σ n` and
its orthogonal complement `(particleSector σ n)ᗮ`. -/
theorem fockRep_preserves_particleSector_and_orthogonal {H : WeylAlgebra ℂ σ}
    (hN : ConservesTotalNumber H) (n : ℕ) :
    (∀ P ∈ WeylAlgebra.particleSector σ n,
        WeylAlgebra.fockRep σ H P ∈ WeylAlgebra.particleSector σ n) ∧
      (∀ Q ∈ (WeylAlgebra.particleSector σ n)ᗮ,
        WeylAlgebra.fockRep σ H Q ∈ (WeylAlgebra.particleSector σ n)ᗮ) :=
  ⟨fun _ hP ↦ WeylAlgebra.mem_particleSector_fockRep_of_commute_totalNumberOp hN n hP,
   fun _ hQ ↦ WeylAlgebra.mem_orthogonal_particleSector_fockRep_of_commute_totalNumberOp hN n hQ⟩

/-- **Remark 2 (``, factorial dimension formula)**: For nonempty mode set
(`0 < Fintype.card σ`), the $n$-particle subspace $V(n) = \mathrm{particleSector}\,\sigma\,n$ has
dimension $\dim V(n) = \frac{(n + \mathcal{L} - 1)!}{n!\,(\mathcal{L} - 1)!}$. -/
theorem finrank_particleSector_remark2 (hσ : 0 < Fintype.card σ) (n : ℕ) :
    Module.finrank ℂ (WeylAlgebra.particleSector σ n) *
      (n.factorial * (Fintype.card σ - 1).factorial) =
      (n + Fintype.card σ - 1).factorial :=
  WeylAlgebra.finrank_particleSector_factorial hσ

/-- **Remark 2 (``, scalar action of $N$ on $V(n)$)**: The total number operator acts
on $V(n)$ as $n \cdot I$. -/
theorem fockRepSector_totalNumberOp_remark2 (n : ℕ) :
    WeylAlgebra.fockRepSector σ n (WeylAlgebra.totalNumberOp ℂ σ)
      (fun _ hP ↦ WeylAlgebra.mem_particleSector_fockRep_of_commute_totalNumberOp
        (Commute.refl _) n hP) =
      (n : ℂ) • LinearMap.id :=
  WeylAlgebra.fockRepSector_totalNumberOp σ n

end TotalNumberConservation

/-! ### Definition 4: Functional dependence and functional independence -/

section FunctionalIndependence

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- **Definition 4 (part 1)**: A finite family of operators
$\{\mathcal{O}_1, \dots, \mathcal{O}_q\}$ is *functionally-dependent* if there exists a non-constant
multivariate polynomial $f \in \mathbb{C}[x_1, \dots, x_q]$ such that
$f(\mathcal{O}_1, \dots, \mathcal{O}_q) = 0$. -/
def IsFunctionallyDependent {q : ℕ} (O : Fin q → A) : Prop :=
  ∃ f : MvPolynomial (Fin q) ℂ, (∀ c : ℂ, f ≠ MvPolynomial.C c) ∧ WeylAlgebra.mvEvalOrdered O f = 0

/-- **Definition 4 (part 2)**: A finite family of operators is *functionally-independent* if it is
not functionally-dependent. -/
def IsFunctionallyIndependent {q : ℕ} (O : Fin q → A) : Prop :=
  ¬ IsFunctionallyDependent O

/-- Definitional iff for `IsFunctionallyDependent`. -/
theorem isFunctionallyDependent_def {q : ℕ} (O : Fin q → A) :
    IsFunctionallyDependent O ↔
      ∃ f : MvPolynomial (Fin q) ℂ,
        (∀ c : ℂ, f ≠ MvPolynomial.C c) ∧ WeylAlgebra.mvEvalOrdered O f = 0 := by rfl

/-- Definitional iff for `IsFunctionallyIndependent`. -/
theorem isFunctionallyIndependent_iff {q : ℕ} (O : Fin q → A) :
    IsFunctionallyIndependent O ↔
      ∀ f : MvPolynomial (Fin q) ℂ,
        (∀ c : ℂ, f ≠ MvPolynomial.C c) → WeylAlgebra.mvEvalOrdered O f ≠ 0 := by
  simp only [IsFunctionallyIndependent, IsFunctionallyDependent, not_exists, not_and]

/-- For a commuting family `O : Fin q → A` in a nontrivial `ℂ`-algebra (i.e., `algebraMap ℂ A` is
injective, which is automatic over the field `ℂ`), functional independence is equivalent to
injectivity of the evaluation algebra homomorphism `WeylAlgebra.mvEvalCommAlgHom O hcomm`. -/
theorem isFunctionallyIndependent_iff_injective_mvEvalCommAlgHom [Nontrivial A] {q : ℕ}
    {O : Fin q → A} (hcomm : ∀ i j, Commute (O i) (O j)) :
    IsFunctionallyIndependent O ↔
      Function.Injective (WeylAlgebra.mvEvalCommAlgHom (R := ℂ) O hcomm) := by
  rw [isFunctionallyIndependent_iff,
    injective_iff_map_eq_zero (WeylAlgebra.mvEvalCommAlgHom (R := ℂ) O hcomm)]
  refine ⟨fun hind f hf ↦ ?_, fun hinj f hf_neC hf0 ↦ ?_⟩
  · by_contra hf0
    by_cases hC : ∃ c : ℂ, f = MvPolynomial.C c
    · obtain ⟨c, rfl⟩ := hC
      rw [WeylAlgebra.mvEvalCommAlgHom_apply, WeylAlgebra.mvEvalOrdered_C] at hf
      have hc0 : c = 0 := (algebraMap ℂ A).injective (by rw [hf, map_zero])
      exact hf0 (by rw [hc0, map_zero])
    · refine hind f (fun c hc ↦ hC ⟨c, hc⟩)
        (by rw [← WeylAlgebra.mvEvalCommAlgHom_apply]; exact hf)
  · exact hf_neC 0
      (by rw [map_zero]; exact hinj f (by rw [WeylAlgebra.mvEvalCommAlgHom_apply]; exact hf0))

/-- Functional independence is preserved under any injective `ℂ`-algebra homomorphism
`φ : A →ₐ[ℂ] B`. -/
theorem IsFunctionallyIndependent.map_of_injective {B : Type*} [Ring B] [Algebra ℂ B]
    {q : ℕ} {O : Fin q → A} (hind : IsFunctionallyIndependent O)
    (φ : A →ₐ[ℂ] B) (hφ : Function.Injective φ) :
    IsFunctionallyIndependent (fun i ↦ φ (O i)) := by
  rw [isFunctionallyIndependent_iff] at hind ⊢
  intro f hf_neC h0
  apply hind f hf_neC
  apply hφ
  rw [map_zero, ← h0, WeylAlgebra.mvEvalOrdered_def, WeylAlgebra.mvEvalOrdered_def, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, map_list_prod]
  congr 1
  simp [List.map_ofFn, Function.comp_def]

/-- Functional independence is preserved under permuting the index set `Fin q` for a commuting
family of operators. -/
theorem IsFunctionallyIndependent.comp_equiv {q : ℕ} {O : Fin q → A}
    (hcomm : ∀ i j, Commute (O i) (O j)) (hind : IsFunctionallyIndependent O)
    (e : Fin q ≃ Fin q) :
    IsFunctionallyIndependent (O ∘ e) := by
  rw [isFunctionallyIndependent_iff] at hind ⊢
  intro f hf_neC h0
  let g : MvPolynomial (Fin q) ℂ := MvPolynomial.rename e f
  have hg_neC : ∀ c : ℂ, g ≠ MvPolynomial.C c := by
    intro c hgc
    apply hf_neC c
    have := congrArg (MvPolynomial.rename e.symm) hgc
    simpa [g, MvPolynomial.rename_rename] using this
  have hcomm_e : ∀ i j, Commute ((O ∘ e) i) ((O ∘ e) j) := fun i j ↦ hcomm (e i) (e j)
  have heval : WeylAlgebra.mvEvalOrdered O g = WeylAlgebra.mvEvalOrdered (O ∘ e) f := by
    rw [← WeylAlgebra.mvEvalCommAlgHom_apply O hcomm,
      ← WeylAlgebra.mvEvalCommAlgHom_apply (O ∘ e) hcomm_e]
    have hcomp :
        (WeylAlgebra.mvEvalCommAlgHom O hcomm).comp (MvPolynomial.rename (R := ℂ) e) =
          WeylAlgebra.mvEvalCommAlgHom (O ∘ e) hcomm_e := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [WeylAlgebra.mvEvalCommAlgHom_apply]
    exact AlgHom.congr_fun hcomp f
  exact hind g hg_neC (heval.trans h0)

/-- Adding a scalar multiple of `1` to entry `i₀` preserves functional independence of a commuting
family. -/
theorem IsFunctionallyIndependent.add_smul_one_single {q : ℕ} {O : Fin q → A}
    (hcomm : ∀ i j, Commute (O i) (O j)) (hind : IsFunctionallyIndependent O)
    (i₀ : Fin q) (c : ℂ) :
    IsFunctionallyIndependent (Function.update O i₀ (O i₀ + c • (1 : A))) := by
  let O' := Function.update O i₀ (O i₀ + c • (1 : A))
  have hc_left : ∀ x : A, Commute (c • (1 : A)) x := fun x ↦ by
    rw [← Algebra.algebraMap_eq_smul_one]; exact Algebra.commute_algebraMap_left c x
  have hcomm' : ∀ i j, Commute (O' i) (O' j) := by
    intro i j
    dsimp [O', Function.update]
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · subst hi; subst hj; simp [Commute.refl]
    · subst hi; simp [hj, (hcomm i j).add_left (hc_left _)]
    · subst hj; simp [hi, (hcomm i j).add_right (hc_left _).symm]
    · simp [hi, hj, hcomm i j]
  let shift : MvPolynomial (Fin q) ℂ →ₐ[ℂ] MvPolynomial (Fin q) ℂ :=
    MvPolynomial.aeval (fun i ↦ if i = i₀ then MvPolynomial.X i + MvPolynomial.C c
      else MvPolynomial.X i)
  let shiftInv : MvPolynomial (Fin q) ℂ →ₐ[ℂ] MvPolynomial (Fin q) ℂ :=
    MvPolynomial.aeval (fun i ↦ if i = i₀ then MvPolynomial.X i - MvPolynomial.C c
      else MvPolynomial.X i)
  have hleft : shiftInv.comp shift = AlgHom.id ℂ (MvPolynomial (Fin q) ℂ) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, shift, MvPolynomial.aeval_X]
    by_cases hi : i = i₀
    · simp [hi, shiftInv]
    · simp [hi, shiftInv]
  rw [isFunctionallyIndependent_iff] at hind ⊢
  intro f hf_neC h0
  have hshift_neC : ∀ z : ℂ, shift f ≠ MvPolynomial.C z := by
    intro z hz
    apply hf_neC z
    have hinv := congrArg shiftInv hz
    have hid := AlgHom.congr_fun hleft f
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at hid
    rw [hid] at hinv
    simpa [shiftInv] using hinv
  have heval : WeylAlgebra.mvEvalOrdered O (shift f) = WeylAlgebra.mvEvalOrdered O' f := by
    rw [← WeylAlgebra.mvEvalCommAlgHom_apply O hcomm,
      ← WeylAlgebra.mvEvalCommAlgHom_apply O' hcomm']
    have hcomp :
        (WeylAlgebra.mvEvalCommAlgHom O hcomm).comp shift =
          WeylAlgebra.mvEvalCommAlgHom O' hcomm' := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, shift, MvPolynomial.aeval_X]
      by_cases hi : i = i₀
      · simp [hi, O', Function.update, WeylAlgebra.mvEvalCommAlgHom_apply,
          Algebra.algebraMap_eq_smul_one]
      · simp [hi, O', Function.update, WeylAlgebra.mvEvalCommAlgHom_apply]
    exact AlgHom.congr_fun hcomp f
  exact hind (shift f) hshift_neC (heval.trans h0)

end FunctionalIndependence

/-! ### Definitions 5 & 6: Complete integrability, Yang–Baxter integrability, and invariances -/

section IntegrabilityDefinitions

universe u₁ u₂

variable {σ : Type u₁}

/-- **Definition 5 (``)**: A bosonic Hamiltonian $H \in \mathrm{WeylAlgebra}\,\mathbb{C}\,
\sigma$ with $\mathcal{L} = |\sigma|$ degrees of freedom is *completely integrable* if there exists
a mutually commuting, functionally-independent family of $\mathcal{L}$ conserved operators
$\{K_0 = H, K_1, \dots, K_{\mathcal{L}-1}\}$. -/
def IsCompletelyIntegrable [Fintype σ] (H : WeylAlgebra ℂ σ) : Prop :=
  IsBosonicHamiltonian H ∧ HasDegreesOfFreedom H ∧
    ∃ (K : Fin (Fintype.card σ) → WeylAlgebra ℂ σ) (h0 : 0 < Fintype.card σ),
      K ⟨0, h0⟩ = H ∧
      (∀ j, IsConservedOperator H (K j)) ∧
      (∀ j l, Commute (K j) (K l)) ∧
      IsFunctionallyIndependent K

/-- Definitional iff for `IsCompletelyIntegrable`. -/
theorem isCompletelyIntegrable_def [Fintype σ] {H : WeylAlgebra ℂ σ} :
    IsCompletelyIntegrable H ↔
      IsBosonicHamiltonian H ∧ HasDegreesOfFreedom H ∧
        ∃ (K : Fin (Fintype.card σ) → WeylAlgebra ℂ σ) (h0 : 0 < Fintype.card σ),
          K ⟨0, h0⟩ = H ∧
          (∀ j, IsConservedOperator H (K j)) ∧
          (∀ j l, Commute (K j) (K l)) ∧
          IsFunctionallyIndependent K := by rfl

/-- **Definition 6 (``)**: A bosonic Hamiltonian $H \in \mathrm{WeylAlgebra}\,
\mathbb{C}\,\sigma$ is *Yang–Baxter integrable* if there exists a one-parameter family of
non-trivial polynomial operators $t(u)$ ($u \in \mathbb{C}$, the *transfer matrix*) such that
$[H, t(u)] = 0$ and $[t(u), t(v)] = 0$ for all $u, v \in \mathbb{C}$. -/
def IsYangBaxterIntegrable (H : WeylAlgebra ℂ σ) : Prop :=
  IsBosonicHamiltonian H ∧
    ∃ t : ℂ → WeylAlgebra ℂ σ,
      (∀ u : ℂ, IsNontrivialPoly (t u)) ∧
      (∀ u : ℂ, Commute H (t u)) ∧
      (∀ u v : ℂ, Commute (t u) (t v))

/-- Definitional iff for `IsYangBaxterIntegrable`. -/
theorem isYangBaxterIntegrable_def {H : WeylAlgebra ℂ σ} :
    IsYangBaxterIntegrable H ↔
      IsBosonicHamiltonian H ∧
        ∃ t : ℂ → WeylAlgebra ℂ σ,
          (∀ u : ℂ, IsNontrivialPoly (t u)) ∧
          (∀ u : ℂ, Commute H (t u)) ∧
          (∀ u v : ℂ, Commute (t u) (t v)) := by rfl

/-- Real scalar shifts $H + (c : \mathbb{C}) \cdot 1$ preserve `IsYangBaxterIntegrable`. -/
theorem isYangBaxterIntegrable_add_real_smul_one {H : WeylAlgebra ℂ σ} (c : ℝ) :
    IsYangBaxterIntegrable (H + (c : ℂ) • (1 : WeylAlgebra ℂ σ)) ↔ IsYangBaxterIntegrable H := by
  have hc : ∀ w : WeylAlgebra ℂ σ, Commute ((c : ℂ) • (1 : WeylAlgebra ℂ σ)) w := fun w ↦ by
    rw [← Algebra.algebraMap_eq_smul_one]; exact Algebra.commute_algebraMap_left (c : ℂ) w
  refine ⟨fun ⟨hH, t, hnt, hHt, htt⟩ ↦ ⟨(isBosonicHamiltonian_add_real_smul_one c).mp hH,
      t, hnt, fun u ↦ ?_, htt⟩,
    fun ⟨hH, t, hnt, hHt, htt⟩ ↦ ⟨(isBosonicHamiltonian_add_real_smul_one c).mpr hH,
      t, hnt, fun u ↦ (hHt u).add_left (hc (t u)), htt⟩⟩
  have hsub := (hHt u).sub_left (hc (t u))
  rwa [add_sub_cancel_right] at hsub

/-- Real scalar shifts $H - (c : \mathbb{C}) \cdot 1$ preserve `IsYangBaxterIntegrable`. -/
theorem isYangBaxterIntegrable_sub_real_smul_one {H : WeylAlgebra ℂ σ} (c : ℝ) :
    IsYangBaxterIntegrable (H - (c : ℂ) • (1 : WeylAlgebra ℂ σ)) ↔ IsYangBaxterIntegrable H := by
  have h := isYangBaxterIntegrable_add_real_smul_one (H := H) (-c)
  rwa [Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg] at h

/-- Real scalar shifts $H + (c : \mathbb{C}) \cdot 1$ preserve `IsCompletelyIntegrable`. -/
theorem isCompletelyIntegrable_add_real_smul_one [Fintype σ] {H : WeylAlgebra ℂ σ} (c : ℝ) :
    IsCompletelyIntegrable (H + (c : ℂ) • (1 : WeylAlgebra ℂ σ)) ↔ IsCompletelyIntegrable H := by
  have hdir : ∀ (H₀ : WeylAlgebra ℂ σ) (d : ℝ),
      IsCompletelyIntegrable H₀ →
        IsCompletelyIntegrable (H₀ + (d : ℂ) • (1 : WeylAlgebra ℂ σ)) := by
    intro H₀ d ⟨hH₀, hdof, K, h0, hK0, hcons, hcomm, hind⟩
    have hd_comm : ∀ x : WeylAlgebra ℂ σ, Commute ((d : ℂ) • (1 : WeylAlgebra ℂ σ)) x := fun x ↦ by
      rw [← Algebra.algebraMap_eq_smul_one]; exact Algebra.commute_algebraMap_left (d : ℂ) x
    refine ⟨(isBosonicHamiltonian_add_real_smul_one d).mpr hH₀,
      (hasDegreesOfFreedom_add_smul_one (d : ℂ)).mpr hdof,
      Function.update K ⟨0, h0⟩ (K ⟨0, h0⟩ + (d : ℂ) • 1), h0, ?_, ?_, ?_, ?_⟩
    · simp [hK0]
    · intro j
      dsimp [Function.update]
      split_ifs with hj
      · subst hj; rw [hK0]
        exact ((isBosonicHamiltonian_add_real_smul_one d).mpr hH₀).isConservedOperator_self
      · exact (isConservedOperator_add_smul_one_left (d : ℂ)).mpr (hcons j)
    · intro j l
      dsimp [Function.update]
      split_ifs with hj hl hl
      · subst hj; subst hl; exact Commute.refl _
      · subst hj; exact (hcomm ⟨0, h0⟩ l).add_left (hd_comm _)
      · subst hl; exact (hcomm j ⟨0, h0⟩).add_right (hd_comm _).symm
      · exact hcomm j l
    · exact hind.add_smul_one_single hcomm ⟨0, h0⟩ (d : ℂ)
  refine ⟨fun h ↦ ?_, hdir H c⟩
  have hback := hdir (H + (c : ℂ) • 1) (-c) h
  simpa [Complex.ofReal_neg, neg_smul, add_assoc] using hback

/-- Real scalar shifts $H - (c : \mathbb{C}) \cdot 1$ preserve `IsCompletelyIntegrable`. -/
theorem isCompletelyIntegrable_sub_real_smul_one [Fintype σ] {H : WeylAlgebra ℂ σ} (c : ℝ) :
    IsCompletelyIntegrable (H - (c : ℂ) • (1 : WeylAlgebra ℂ σ)) ↔ IsCompletelyIntegrable H := by
  have h := isCompletelyIntegrable_add_real_smul_one (H := H) (-c)
  rwa [Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg] at h

/-- Any $*$-preserving `ℂ`-algebra isomorphism `φ : WeylAlgebra ℂ τ ≃ₐ[ℂ] WeylAlgebra ℂ σ`
transports `IsNontrivialPoly`. -/
theorem isNontrivialPoly_algEquiv {τ : Type u₂} (φ : WeylAlgebra ℂ τ ≃ₐ[ℂ] WeylAlgebra ℂ σ)
    {w : WeylAlgebra ℂ τ} : IsNontrivialPoly (φ w) ↔ IsNontrivialPoly w := by
  simp only [isNontrivialPoly_iff]
  refine ⟨fun h c hc ↦ h c (by rw [← hc, AlgEquiv.commutes]),
    fun h c hc ↦ h c (φ.injective (by rw [AlgEquiv.commutes, hc]))⟩

/-- Any $*$-preserving `ℂ`-algebra isomorphism `φ : WeylAlgebra ℂ τ ≃ₐ[ℂ] WeylAlgebra ℂ σ`
transports `IsBosonicHamiltonian`. -/
theorem isBosonicHamiltonian_algEquiv {τ : Type u₂} (φ : WeylAlgebra ℂ τ ≃ₐ[ℂ] WeylAlgebra ℂ σ)
    (hstar : ∀ w, φ (star w) = star (φ w)) {H : WeylAlgebra ℂ τ} :
    IsBosonicHamiltonian (φ H) ↔ IsBosonicHamiltonian H := by
  refine ⟨fun ⟨hsa, hnt⟩ ↦ ⟨?_, (isNontrivialPoly_algEquiv φ).mp hnt⟩,
    fun ⟨hsa, hnt⟩ ↦ ⟨?_, (isNontrivialPoly_algEquiv φ).mpr hnt⟩⟩
  · rw [isSelfAdjoint_iff] at hsa ⊢
    exact φ.injective (by rw [hstar, hsa])
  · rw [isSelfAdjoint_iff] at hsa ⊢
    rw [← hstar, hsa]

/-- Any $*$-preserving `ℂ`-algebra isomorphism `φ : WeylAlgebra ℂ τ ≃ₐ[ℂ] WeylAlgebra ℂ σ`
transports `IsYangBaxterIntegrable`. -/
theorem isYangBaxterIntegrable_algEquiv {τ : Type u₂} (φ : WeylAlgebra ℂ τ ≃ₐ[ℂ] WeylAlgebra ℂ σ)
    (hstar : ∀ w, φ (star w) = star (φ w)) {H : WeylAlgebra ℂ τ} :
    IsYangBaxterIntegrable (φ H) ↔ IsYangBaxterIntegrable H := by
  have hstar_symm : ∀ w, φ.symm (star w) = star (φ.symm w) := fun w ↦
    φ.injective (by rw [AlgEquiv.apply_symm_apply, hstar, AlgEquiv.apply_symm_apply])
  have hdir : ∀ {α : Type u₂} {β : Type u₁} (ψ : WeylAlgebra ℂ α ≃ₐ[ℂ] WeylAlgebra ℂ β)
      (_ : ∀ w, ψ (star w) = star (ψ w)) {H₀ : WeylAlgebra ℂ α},
      IsYangBaxterIntegrable H₀ → IsYangBaxterIntegrable (ψ H₀) := by
    intro α β ψ hψ H₀ ⟨hH₀, t, hnt, hHt, htt⟩
    refine ⟨(isBosonicHamiltonian_algEquiv ψ hψ).mpr hH₀, fun u ↦ ψ (t u),
      fun u ↦ (isNontrivialPoly_algEquiv ψ).mpr (hnt u),
      fun u ↦ (hHt u).map ψ, fun u v ↦ (htt u v).map ψ⟩
  refine ⟨fun h ↦ ?_, hdir φ hstar⟩
  have hback : IsYangBaxterIntegrable (φ.symm (φ H)) := by
    have hdir' : ∀ {α : Type u₁} {β : Type u₂} (ψ : WeylAlgebra ℂ α ≃ₐ[ℂ] WeylAlgebra ℂ β)
        (_ : ∀ w, ψ (star w) = star (ψ w)) {H₀ : WeylAlgebra ℂ α},
        IsYangBaxterIntegrable H₀ → IsYangBaxterIntegrable (ψ H₀) := by
      intro α β ψ hψ H₀ ⟨hH₀, t, hnt, hHt, htt⟩
      refine ⟨(isBosonicHamiltonian_algEquiv ψ hψ).mpr hH₀, fun u ↦ ψ (t u),
        fun u ↦ (isNontrivialPoly_algEquiv ψ).mpr (hnt u),
        fun u ↦ (hHt u).map ψ, fun u v ↦ (htt u v).map ψ⟩
    exact hdir' φ.symm hstar_symm h
  rwa [AlgEquiv.symm_apply_apply] at hback

/-- In particular, unitary Bogoliubov mode-mixing equivalences `WeylAlgebra.weylUnitaryAlgEquiv`
preserve `IsYangBaxterIntegrable`. -/
theorem isYangBaxterIntegrable_weylUnitaryAlgEquiv {τ : Type u₂} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    (U : Matrix σ τ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) {H : WeylAlgebra ℂ τ} :
    IsYangBaxterIntegrable (WeylAlgebra.weylUnitaryAlgEquiv U hU₁ hU₂ H) ↔
      IsYangBaxterIntegrable H :=
  isYangBaxterIntegrable_algEquiv (WeylAlgebra.weylUnitaryAlgEquiv U hU₁ hU₂)
    (WeylAlgebra.weylUnitaryAlgEquiv_star U hU₁ hU₂)

/-- Mode-reindexing $*$-isomorphism `WeylAlgebra ℂ τ ≃ₐ[ℂ] WeylAlgebra ℂ σ` induced by a bijection
`e : τ ≃ σ`. -/
noncomputable def weylRenameEquiv {τ : Type u₂} (e : τ ≃ σ) :
    WeylAlgebra ℂ τ ≃ₐ[ℂ] WeylAlgebra ℂ σ :=
  have hpair : ∀ {α : Type u₂} {β : Type u₁} (f : α ≃ β),
      IsWeylPair (fun i : α ↦ WeylAlgebra.X ℂ (f i))
        (fun i : α ↦ WeylAlgebra.D ℂ (f i)) := fun f ↦
    ⟨fun i j ↦ WeylAlgebra.X_mul_X (f i) (f j),
     fun i j ↦ WeylAlgebra.D_mul_D (f i) (f j),
     fun i j hij ↦ WeylAlgebra.D_mul_X_of_ne (f.injective.ne hij),
     fun i ↦ WeylAlgebra.D_mul_X_self (f i)⟩
  have hpair_symm : ∀ {α : Type u₁} {β : Type u₂} (f : α ≃ β),
      IsWeylPair (fun i : α ↦ WeylAlgebra.X ℂ (f i))
        (fun i : α ↦ WeylAlgebra.D ℂ (f i)) := fun f ↦
    ⟨fun i j ↦ WeylAlgebra.X_mul_X (f i) (f j),
     fun i j ↦ WeylAlgebra.D_mul_D (f i) (f j),
     fun i j hij ↦ WeylAlgebra.D_mul_X_of_ne (f.injective.ne hij),
     fun i ↦ WeylAlgebra.D_mul_X_self (f i)⟩
  AlgEquiv.ofAlgHom
    (WeylAlgebra.lift ℂ ⟨(fun i ↦ WeylAlgebra.X ℂ (e i), fun i ↦ WeylAlgebra.D ℂ (e i)), hpair e⟩)
    (WeylAlgebra.lift ℂ
      ⟨(fun j ↦ WeylAlgebra.X ℂ (e.symm j), fun j ↦ WeylAlgebra.D ℂ (e.symm j)),
        hpair_symm e.symm⟩)
    (WeylAlgebra.algHom_ext (fun j ↦ by simp) (fun j ↦ by simp))
    (WeylAlgebra.algHom_ext (fun i ↦ by simp) (fun i ↦ by simp))

@[simp] theorem weylRenameEquiv_X {τ : Type u₂} (e : τ ≃ σ) (i : τ) :
    weylRenameEquiv e (WeylAlgebra.X ℂ i) = WeylAlgebra.X ℂ (e i) := by
  unfold weylRenameEquiv; exact WeylAlgebra.lift_X _ i

@[simp] theorem weylRenameEquiv_D {τ : Type u₂} (e : τ ≃ σ) (i : τ) :
    weylRenameEquiv e (WeylAlgebra.D ℂ i) = WeylAlgebra.D ℂ (e i) := by
  unfold weylRenameEquiv; exact WeylAlgebra.lift_D _ i

/-- `weylRenameEquiv e` preserves `star`. -/
theorem weylRenameEquiv_star {τ : Type u₂} (e : τ ≃ σ) (w : WeylAlgebra ℂ τ) :
    weylRenameEquiv e (star w) = star (weylRenameEquiv e w) := by
  induction w using WeylAlgebra.induction_on with
  | halg z =>
    rw [WeylAlgebra.star_algebraMap, AlgEquiv.commutes, AlgEquiv.commutes,
      WeylAlgebra.star_algebraMap]
  | hX i => simp
  | hD i => simp
  | hadd a b ha hb => rw [star_add, map_add, map_add, star_add, ha, hb]
  | hmul a b ha hb => rw [star_mul, map_mul, map_mul, star_mul, ha, hb]

/-- `weylRenameEquiv e` transports `HasDegreesOfFreedom`. -/
theorem hasDegreesOfFreedom_weylRenameEquiv {τ : Type u₂} (e : τ ≃ σ) {H : WeylAlgebra ℂ τ} :
    HasDegreesOfFreedom (weylRenameEquiv e H) ↔ HasDegreesOfFreedom H := by
  have hmap : ∀ {α : Type u₂} {β : Type u₁} (f : α ≃ β) (S : Set (α ⊕ α)) (w : WeylAlgebra ℂ α),
      w ∈ WeylAlgebra.supportedIn ℂ α S →
        weylRenameEquiv f w ∈ WeylAlgebra.supportedIn ℂ β (Sum.map f f '' S) := by
    intro α β f S w hw
    rw [WeylAlgebra.supportedIn_def] at hw
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨s, hs, rfl⟩
      rcases s with i | i
      · simp only [WeylAlgebra.gen_inl, weylRenameEquiv_X]
        exact WeylAlgebra.X_mem_supportedIn ⟨Sum.inl i, hs, rfl⟩
      · simp only [WeylAlgebra.gen_inr, weylRenameEquiv_D]
        exact WeylAlgebra.D_mem_supportedIn ⟨Sum.inr i, hs, rfl⟩
    · intro r
      rw [AlgEquiv.commutes]
      exact Subalgebra.algebraMap_mem _ r
    · intro a b _ _ ha hb
      rw [map_add]
      exact Subalgebra.add_mem _ ha hb
    · intro a b _ _ ha hb
      rw [map_mul]
      exact Subalgebra.mul_mem _ ha hb
  have hmap_symm : ∀ {α : Type u₁} {β : Type u₂} (f : α ≃ β) (S : Set (α ⊕ α))
      (w : WeylAlgebra ℂ α),
      w ∈ WeylAlgebra.supportedIn ℂ α S →
        weylRenameEquiv f w ∈ WeylAlgebra.supportedIn ℂ β (Sum.map f f '' S) := by
    intro α β f S w hw
    rw [WeylAlgebra.supportedIn_def] at hw
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨s, hs, rfl⟩
      rcases s with i | i
      · simp only [WeylAlgebra.gen_inl, weylRenameEquiv_X]
        exact WeylAlgebra.X_mem_supportedIn ⟨Sum.inl i, hs, rfl⟩
      · simp only [WeylAlgebra.gen_inr, weylRenameEquiv_D]
        exact WeylAlgebra.D_mem_supportedIn ⟨Sum.inr i, hs, rfl⟩
    · intro r
      rw [AlgEquiv.commutes]
      exact Subalgebra.algebraMap_mem _ r
    · intro a b _ _ ha hb
      rw [map_add]
      exact Subalgebra.add_mem _ ha hb
    · intro a b _ _ ha hb
      rw [map_mul]
      exact Subalgebra.mul_mem _ ha hb
  have hsymm_eq : (weylRenameEquiv e).symm = weylRenameEquiv e.symm := by
    apply AlgEquiv.coe_toAlgHom_injective
    exact WeylAlgebra.algHom_ext
      (fun j ↦ by
        apply (weylRenameEquiv e).injective
        simp [weylRenameEquiv_X])
      (fun j ↦ by
        apply (weylRenameEquiv e).injective
        simp [weylRenameEquiv_D])
  refine ⟨fun hdof S hS hmem ↦ hdof (Sum.map e e '' S) (fun huniv ↦ hS ?_) (hmap e S H hmem),
    fun hdof S hS hmem ↦ hdof (Sum.map e.symm e.symm '' S) (fun huniv ↦ hS ?_) ?_⟩
  · ext s; simp only [Set.mem_univ, iff_true]
    have hm : Sum.map e e s ∈ Sum.map e e '' S := huniv ▸ Set.mem_univ _
    obtain ⟨s', hs', heq⟩ := hm
    have : s' = s := (Equiv.sumCongr e e).injective heq
    exact this ▸ hs'
  · ext s; simp only [Set.mem_univ, iff_true]
    have hm : Sum.map e.symm e.symm s ∈ Sum.map e.symm e.symm '' S := huniv ▸ Set.mem_univ _
    obtain ⟨s', hs', heq⟩ := hm
    have : s' = s := (Equiv.sumCongr e.symm e.symm).injective heq
    exact this ▸ hs'
  · have hback := hmap_symm e.symm S (weylRenameEquiv e H) hmem
    rwa [← hsymm_eq, AlgEquiv.symm_apply_apply] at hback

private theorem isFunctionallyIndependent_reindex {A : Type*} [Ring A] [Algebra ℂ A]
    {q₁ q₂ : ℕ} (hq : q₁ = q₂) {O : Fin q₁ → A} (hind : IsFunctionallyIndependent O) :
    IsFunctionallyIndependent (fun j : Fin q₂ ↦ O (j.cast hq.symm)) := by
  subst hq
  exact hind

/-- `weylRenameEquiv e` transports `IsCompletelyIntegrable`. -/
theorem isCompletelyIntegrable_weylRenameEquiv {τ : Type u₂} [Fintype σ] [Fintype τ] (e : τ ≃ σ)
    {H : WeylAlgebra ℂ τ} :
    IsCompletelyIntegrable (weylRenameEquiv e H) ↔ IsCompletelyIntegrable H := by
  have hdir : ∀ {α : Type u₂} {β : Type u₁} [Fintype α] [Fintype β] (f : α ≃ β)
      {H₀ : WeylAlgebra ℂ α},
      IsCompletelyIntegrable H₀ → IsCompletelyIntegrable (weylRenameEquiv f H₀) := by
    intro α β _ _ f H₀ ⟨hH₀, hdof, K, h0, hK0, hcons, hcomm, hind⟩
    have hcard : Fintype.card α = Fintype.card β := Fintype.card_congr f
    refine ⟨(isBosonicHamiltonian_algEquiv (weylRenameEquiv f) (weylRenameEquiv_star f)).mpr hH₀,
      (hasDegreesOfFreedom_weylRenameEquiv f).mpr hdof,
      fun j ↦ weylRenameEquiv f (K (j.cast hcard.symm)), hcard ▸ h0, ?_, ?_, ?_, ?_⟩
    · simp [hK0]
    · intro j
      exact ⟨(isNontrivialPoly_algEquiv (weylRenameEquiv f)).mpr (hcons _).1,
        (hcons _).2.map (weylRenameEquiv f)⟩
    · intro j l; exact (hcomm _ _).map (weylRenameEquiv f)
    · exact (isFunctionallyIndependent_reindex hcard hind).map_of_injective
        (weylRenameEquiv f).toAlgHom (weylRenameEquiv f).injective
  have hdir_symm : ∀ {α : Type u₁} {β : Type u₂} [Fintype α] [Fintype β] (f : α ≃ β)
      {H₀ : WeylAlgebra ℂ α},
      IsCompletelyIntegrable H₀ → IsCompletelyIntegrable (weylRenameEquiv f H₀) := by
    intro α β _ _ f H₀ ⟨hH₀, hdof, K, h0, hK0, hcons, hcomm, hind⟩
    have hcard : Fintype.card α = Fintype.card β := Fintype.card_congr f
    refine ⟨(isBosonicHamiltonian_algEquiv (weylRenameEquiv f) (weylRenameEquiv_star f)).mpr hH₀,
      (hasDegreesOfFreedom_weylRenameEquiv f).mpr hdof,
      fun j ↦ weylRenameEquiv f (K (j.cast hcard.symm)), hcard ▸ h0, ?_, ?_, ?_, ?_⟩
    · simp [hK0]
    · intro j
      exact ⟨(isNontrivialPoly_algEquiv (weylRenameEquiv f)).mpr (hcons _).1,
        (hcons _).2.map (weylRenameEquiv f)⟩
    · intro j l; exact (hcomm _ _).map (weylRenameEquiv f)
    · exact (isFunctionallyIndependent_reindex hcard hind).map_of_injective
        (weylRenameEquiv f).toAlgHom (weylRenameEquiv f).injective
  have hsymm_eq : (weylRenameEquiv e).symm = weylRenameEquiv e.symm := by
    apply AlgEquiv.coe_toAlgHom_injective
    exact WeylAlgebra.algHom_ext
      (fun j ↦ by
        apply (weylRenameEquiv e).injective
        simp [weylRenameEquiv_X])
      (fun j ↦ by
        apply (weylRenameEquiv e).injective
        simp [weylRenameEquiv_D])
  refine ⟨fun h ↦ ?_, hdir e⟩
  have hback := hdir_symm e.symm h
  rwa [← hsymm_eq, AlgEquiv.symm_apply_apply] at hback

/-- `weylUnitaryAlgEquiv` preserves `totalNumberOp ℂ`. -/
theorem weylUnitaryAlgEquiv_totalNumberOp {τ : Type u₂} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    (U : Matrix σ τ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) :
    WeylAlgebra.weylUnitaryAlgEquiv U hU₁ hU₂ (WeylAlgebra.totalNumberOp ℂ τ) =
      WeylAlgebra.totalNumberOp ℂ σ := by
  rw [WeylAlgebra.totalNumberOp_def, WeylAlgebra.totalNumberOp_def, map_sum]
  simp only [map_mul, WeylAlgebra.weylUnitaryAlgEquiv_X, WeylAlgebra.weylUnitaryAlgEquiv_D]
  have hswap :
      (∑ j : τ, (∑ i₁ : σ, U i₁ j • WeylAlgebra.X ℂ i₁) *
        (∑ i₂ : σ, star (U i₂ j) • WeylAlgebra.D ℂ i₂)) =
      ∑ i₁ : σ, ∑ i₂ : σ, (∑ j : τ, U i₁ j * star (U i₂ j)) •
        (WeylAlgebra.X ℂ i₁ * WeylAlgebra.D ℂ i₂) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_eq_single i₁]
  · have h1 : (∑ j : τ, U i₁ j * star (U i₁ j)) = (U * Uᴴ) i₁ i₁ := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.conjTranspose_apply]
    rw [h1, hU₂, Matrix.one_apply_eq, one_smul]
  · intro i₂ _ hi₂
    have h0 : (∑ j : τ, U i₁ j * star (U i₂ j)) = (U * Uᴴ) i₁ i₂ := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.conjTranspose_apply]
    rw [h0, hU₂, Matrix.one_apply_ne hi₂.symm, zero_smul]
  · intro hi₁; exact absurd (Finset.mem_univ i₁) hi₁

/-- Under a unitary Bogoliubov isomorphism `weylUnitaryAlgEquiv U hU₁ hU₂`, if `H` is completely
integrable and its image `weylUnitaryAlgEquiv U hU₁ hU₂ H` still has full degrees of freedom in
the new basis, then `weylUnitaryAlgEquiv U hU₁ hU₂ H` is completely integrable. -/
theorem isCompletelyIntegrable_of_weylUnitaryAlgEquiv {τ : Type u₂} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    (U : Matrix σ τ ℂ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) {H : WeylAlgebra ℂ τ}
    (hcard : Fintype.card σ = Fintype.card τ)
    (hci : IsCompletelyIntegrable H)
    (hdof' : HasDegreesOfFreedom (WeylAlgebra.weylUnitaryAlgEquiv U hU₁ hU₂ H)) :
    IsCompletelyIntegrable (WeylAlgebra.weylUnitaryAlgEquiv U hU₁ hU₂ H) := by
  let φ := WeylAlgebra.weylUnitaryAlgEquiv U hU₁ hU₂
  obtain ⟨hH, _, K, h0, hK0, hcons, hcomm, hind⟩ := hci
  refine ⟨(isBosonicHamiltonian_algEquiv φ (WeylAlgebra.weylUnitaryAlgEquiv_star U hU₁ hU₂)).mpr hH,
    hdof', fun j ↦ φ (K (j.cast hcard)), hcard ▸ h0, ?_, ?_, ?_, ?_⟩
  · dsimp [φ]; simp [hK0]
  · intro j
    exact ⟨(isNontrivialPoly_algEquiv φ).mpr (hcons _).1, (hcons _).2.map φ⟩
  · intro j l; exact (hcomm _ _).map φ
  · exact (isFunctionallyIndependent_reindex hcard.symm hind).map_of_injective
      φ.toAlgHom φ.injective

end IntegrabilityDefinitions


end Papers.arxiv_2105_02437
