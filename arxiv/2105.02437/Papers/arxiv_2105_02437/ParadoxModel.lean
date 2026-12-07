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

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2105_02437.ModeReduction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Section 4.1 (Proposition 2 & One-Particle Sector): The Paradox Hamiltonian

This module formalizes the Hermitian-matrix bosonic Hamiltonian $\mathbb{H}$ (``),
its Bogoliubov diagonalization (`main.tex` L449–453), Proposition 2 (``), and the
one-particle sector unitary block equivalence (`main.tex` L468–485) from Section 4.1 of Jon Links,
*The Yang-Baxter paradox* (`arXiv:2105.02437v2`), inside `namespace Papers.arxiv_2105_02437`
under standard Lean axioms:

* `speciesCNumberOp`, `speciesDNumberOp`, `paradoxHam` (``), with self-adjointness,
  total particle-number conservation, bosonic Hamiltonian status, and full degrees of freedom.
* `paradoxHam_add_U_eq_weylUnitaryAlgEquiv` and **Proposition 2 (``)**:
  `isYangBaxterIntegrable_paradoxHam`.
* `opDirectSum`, `isSymmetric_opDirectSum`, `particleSectorBlockDecomposition`,
  `fockRep_conj_particleSectorBlockDecomposition`, and `fockRepSector_one_paradoxHam_equiv`.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2105_02437

/-! ### Species number operators and the Hamiltonian (``) -/

section ParadoxHamiltonian

/-- Total number operator $N_c = \sum_j c_j^\dagger c_j$ for the $c$-species (`Sum.inl`). -/
noncomputable def speciesCNumberOp (ι : Type*) [Fintype ι] : WeylAlgebra ℂ (ι ⊕ ι) :=
  ∑ j : ι, modeNumberOp (Sum.inl j)

/-- Definitional equality for `speciesCNumberOp`. -/
theorem speciesCNumberOp_def (ι : Type*) [Fintype ι] :
    speciesCNumberOp ι = ∑ j : ι, modeNumberOp (Sum.inl j) := by rfl

/-- Total number operator $N_d = \sum_j d_j^\dagger d_j$ for the $d$-species (`Sum.inr`). -/
noncomputable def speciesDNumberOp (ι : Type*) [Fintype ι] : WeylAlgebra ℂ (ι ⊕ ι) :=
  ∑ j : ι, modeNumberOp (Sum.inr j)

/-- Definitional equality for `speciesDNumberOp`. -/
theorem speciesDNumberOp_def (ι : Type*) [Fintype ι] :
    speciesDNumberOp ι = ∑ j : ι, modeNumberOp (Sum.inr j) := by rfl

/-- The sum $N_c + N_d$ equals the total particle number operator on `ι ⊕ ι`. -/
theorem speciesCNumberOp_add_speciesDNumberOp (ι : Type*) [Fintype ι] :
    speciesCNumberOp ι + speciesDNumberOp ι = WeylAlgebra.totalNumberOp ℂ (ι ⊕ ι) := by
  rw [totalNumberOp_eq_sum_modeNumberOp, Fintype.sum_sum_type, speciesCNumberOp, speciesDNumberOp]

/-- Both $N_c$ and $N_d$ are self-adjoint. -/
theorem isSelfAdjoint_speciesCDNumberOp (ι : Type*) [Fintype ι] :
    IsSelfAdjoint (speciesCNumberOp ι) ∧ IsSelfAdjoint (speciesDNumberOp ι) := by
  refine ⟨?_, ?_⟩
  · rw [speciesCNumberOp, isSelfAdjoint_iff, star_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (isSelfAdjoint_modeNumberOp _).star_eq
  · rw [speciesDNumberOp, isSelfAdjoint_iff, star_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (isSelfAdjoint_modeNumberOp _).star_eq

/-- Both $N_c$ and $N_d$ commute with the total particle number operator $N$. -/
theorem commute_speciesCDNumberOp_totalNumberOp (ι : Type*) [Fintype ι] :
    Commute (speciesCNumberOp ι) (WeylAlgebra.totalNumberOp ℂ (ι ⊕ ι)) ∧
      Commute (speciesDNumberOp ι) (WeylAlgebra.totalNumberOp ℂ (ι ⊕ ι)) := by
  have hmode : ∀ s : ι ⊕ ι, Commute (modeNumberOp s) (WeylAlgebra.totalNumberOp ℂ (ι ⊕ ι)) :=
    fun s ↦ by
      rw [modeNumberOp_def, ← bosonCreate_def, ← bosonAnnihilate_def]
      exact commute_bosonCreate_mul_bosonAnnihilate_totalNumberOp s s
  exact ⟨Commute.sum_left _ _ _ fun _ _ ↦ hmode _, Commute.sum_left _ _ _ fun _ _ ↦ hmode _⟩

/-- The two-species bosonic Hamiltonian
$$\mathbb{H} = U(N_c - N_d)^2 - UI + \sum_{j,k} A_{jk}(c_k^\dagger d_j + d_k^\dagger c_j).$$ -/
noncomputable def paradoxHam {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (U : ℝ) :
    WeylAlgebra ℂ (ι ⊕ ι) :=
  (U : ℂ) • ((speciesCNumberOp ι - speciesDNumberOp ι) ^ 2) -
    (U : ℂ) • (1 : WeylAlgebra ℂ (ι ⊕ ι)) +
    ∑ j : ι, ∑ k : ι, A j k •
      (bosonCreate (Sum.inl k) * bosonAnnihilate (Sum.inr j) +
        bosonCreate (Sum.inr k) * bosonAnnihilate (Sum.inl j))

/-- Definitional equality for `paradoxHam`. -/
theorem paradoxHam_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (U : ℝ) :
    paradoxHam A U =
      (U : ℂ) • ((speciesCNumberOp ι - speciesDNumberOp ι) ^ 2) -
        (U : ℂ) • (1 : WeylAlgebra ℂ (ι ⊕ ι)) +
        ∑ j : ι, ∑ k : ι, A j k •
          (bosonCreate (Sum.inl k) * bosonAnnihilate (Sum.inr j) +
            bosonCreate (Sum.inr k) * bosonAnnihilate (Sum.inl j)) := by rfl

/-- When $A$ is Hermitian, `paradoxHam A U` is self-adjoint for every $U \in \mathbb{R}$. -/
theorem isSelfAdjoint_paradoxHam {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (U : ℝ) : IsSelfAdjoint (paradoxHam A U) := by
  obtain ⟨hNc, hNd⟩ := isSelfAdjoint_speciesCDNumberOp ι
  have h1 : IsSelfAdjoint ((U : ℂ) • ((speciesCNumberOp ι - speciesDNumberOp ι) ^ 2) -
      (U : ℂ) • (1 : WeylAlgebra ℂ (ι ⊕ ι))) := by
    rw [isSelfAdjoint_iff, star_sub, WeylAlgebra.star_smul, WeylAlgebra.star_smul,
      Complex.star_def, Complex.conj_ofReal, sq, star_mul, star_sub, hNc.star_eq, hNd.star_eq,
      star_one]
  have h2 : IsSelfAdjoint (∑ j : ι, ∑ k : ι, A j k •
      (bosonCreate (Sum.inl k) * bosonAnnihilate (Sum.inr j) +
        bosonCreate (Sum.inr k) * bosonAnnihilate (Sum.inl j))) := by
    rw [isSelfAdjoint_iff, star_sum]
    simp_rw [star_sum, WeylAlgebra.star_smul, star_add, star_mul, star_bosonCreate,
      star_bosonAnnihilate]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hA.apply k j, add_comm]
  exact h1.add h2

/-- `paradoxHam A U` commutes with the total particle number operator $N = N_c + N_d$. -/
theorem conservesTotalNumber_paradoxHam {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (U : ℝ) :
    ConservesTotalNumber (paradoxHam A U) := by
  obtain ⟨hNc, hNd⟩ := commute_speciesCDNumberOp_totalNumberOp ι
  have h1 : Commute ((U : ℂ) • (1 : WeylAlgebra ℂ (ι ⊕ ι)))
      (WeylAlgebra.totalNumberOp ℂ (ι ⊕ ι)) := by
    rw [← Algebra.algebraMap_eq_smul_one]; exact Algebra.commute_algebraMap_left (U : ℂ) _
  rw [conservesTotalNumber_iff, paradoxHam]
  refine ((((hNc.sub_left hNd).pow_left 2).smul_left _).sub_left h1).add_left ?_
  refine Commute.sum_left _ _ _ fun _ _ ↦ Commute.sum_left _ _ _ fun _ _ ↦ ?_
  exact ((commute_bosonCreate_mul_bosonAnnihilate_totalNumberOp _ _).add_left
    (commute_bosonCreate_mul_bosonAnnihilate_totalNumberOp _ _)).smul_left _

private lemma modeNumberOp_mul_pbw {σ : Type*} [DecidableEq σ] (x y : σ) :
    modeNumberOp x * modeNumberOp y =
      WeylAlgebra.universalPbwBasis ℂ σ
        (Finsupp.single x 1 + Finsupp.single y 1, Finsupp.single x 1 + Finsupp.single y 1) +
        if x = y then WeylAlgebra.universalPbwBasis ℂ σ (Finsupp.single x 1, Finsupp.single y 1)
        else 0 := by
  rw [modeNumberOp_def, modeNumberOp_def]
  have hpbw : WeylAlgebra.X ℂ x * WeylAlgebra.X ℂ y * WeylAlgebra.D ℂ x * WeylAlgebra.D ℂ y =
      WeylAlgebra.universalPbwBasis ℂ σ
        (Finsupp.single x 1 + Finsupp.single y 1, Finsupp.single x 1 + Finsupp.single y 1) := by
    rw [WeylAlgebra.universalPbwBasis_apply, WeylAlgebra.XMonomial_add, WeylAlgebra.DMonomial_add,
      WeylAlgebra.XMonomial_single, WeylAlgebra.XMonomial_single, WeylAlgebra.DMonomial_single,
      WeylAlgebra.DMonomial_single, pow_one, pow_one, pow_one, pow_one]
    noncomm_ring
  rw [← hpbw]
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte, WeylAlgebra.universalPbwBasis_apply,
      WeylAlgebra.XMonomial_single, WeylAlgebra.DMonomial_single, pow_one]
    calc WeylAlgebra.X ℂ x * WeylAlgebra.D ℂ x * (WeylAlgebra.X ℂ x * WeylAlgebra.D ℂ x)
        = WeylAlgebra.X ℂ x * (WeylAlgebra.D ℂ x * WeylAlgebra.X ℂ x) *
            WeylAlgebra.D ℂ x := by noncomm_ring
      _ = WeylAlgebra.X ℂ x * (WeylAlgebra.X ℂ x * WeylAlgebra.D ℂ x + 1) *
            WeylAlgebra.D ℂ x := by rw [WeylAlgebra.D_mul_X_self x]
      _ = _ := by noncomm_ring
  · simp only [hxy, ↓reduceIte, add_zero]
    calc WeylAlgebra.X ℂ x * WeylAlgebra.D ℂ x * (WeylAlgebra.X ℂ y * WeylAlgebra.D ℂ y)
        = WeylAlgebra.X ℂ x * (WeylAlgebra.D ℂ x * WeylAlgebra.X ℂ y) *
            WeylAlgebra.D ℂ y := by noncomm_ring
      _ = WeylAlgebra.X ℂ x * (WeylAlgebra.X ℂ y * WeylAlgebra.D ℂ x) *
            WeylAlgebra.D ℂ y := by rw [WeylAlgebra.D_mul_X_of_ne hxy]
      _ = _ := by noncomm_ring

private lemma species_diff_eq_sum (ι : Type*) [Fintype ι] :
    speciesCNumberOp ι - speciesDNumberOp ι =
      ∑ x : ι ⊕ ι, (match x with | Sum.inl _ => (1 : ℂ) | Sum.inr _ => -1) • modeNumberOp x := by
  rw [Fintype.sum_sum_type, speciesCNumberOp, speciesDNumberOp, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma pbw_coeff_paradoxHam_diag {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (U : ℝ)
    (s : ι ⊕ ι) :
    ((WeylAlgebra.universalPbwBasis ℂ (ι ⊕ ι)).repr (paradoxHam A U))
      (Finsupp.single s 2, Finsupp.single s 2) = (U : ℂ) := by
  classical
  let σ := ι ⊕ ι
  let p := (Finsupp.single s 2, Finsupp.single s 2)
  have hpair0 : ∀ a b : σ,
      ((WeylAlgebra.universalPbwBasis ℂ σ).repr (bosonCreate a * bosonAnnihilate b)) p = 0 :=
    fun a b ↦ by
      rw [show bosonCreate a * bosonAnnihilate b = WeylAlgebra.universalPbwBasis ℂ σ
        (Finsupp.single a 1, Finsupp.single b 1) by simp [bosonCreate_def, bosonAnnihilate_def],
        Module.Basis.repr_self, Finsupp.single_eq_of_ne]
      intro h; have hs := congrArg (fun r : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ r.1 s) h
      rcases eq_or_ne a s with rfl | has
      · simp [p] at hs
      · simp [p, Finsupp.single_eq_of_ne (Ne.symm has)] at hs
  have hprod : ∀ x y : σ,
      ((WeylAlgebra.universalPbwBasis ℂ σ).repr (modeNumberOp x * modeNumberOp y)) p =
        if x = s ∧ y = s then 1 else 0 := fun x y ↦ by
    rw [modeNumberOp_mul_pbw, map_add, Finsupp.coe_add, Pi.add_apply]
    have hlin : ((WeylAlgebra.universalPbwBasis ℂ σ).repr
        (if x = y then WeylAlgebra.universalPbwBasis ℂ σ (Finsupp.single x 1, Finsupp.single y 1)
          else 0)) p = 0 := by
      split_ifs with hxy
      · simpa [bosonCreate_def, bosonAnnihilate_def] using hpair0 x y
      · simp
    rw [hlin, add_zero, Module.Basis.repr_self, Finsupp.single_apply]
    have hiff : (Finsupp.single x (1 : ℕ) + Finsupp.single y 1,
        Finsupp.single x 1 + Finsupp.single y 1) = p ↔ x = s ∧ y = s := by
      refine ⟨fun h ↦ ⟨?_, ?_⟩,
        fun ⟨hx, hy⟩ ↦ by subst hx; subst hy; simp [p, ← Finsupp.single_add]⟩
      · by_contra hxs; have := congrArg (fun r : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ r.1 x) h
        simp [p, Finsupp.single_eq_of_ne hxs] at this
      · by_contra hys; have := congrArg (fun r : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ r.1 y) h
        simp [p, Finsupp.single_eq_of_ne hys] at this
    split_ifs with h1 h2 h2 <;> first | rfl | exact (h2 (hiff.mp h1)).elim |
      exact (h1 (hiff.mpr h2)).elim
  have hdiff_sq : ((WeylAlgebra.universalPbwBasis ℂ σ).repr
      ((speciesCNumberOp ι - speciesDNumberOp ι) ^ 2)) p = 1 := by
    rw [species_diff_eq_sum, sq, Finset.sum_mul_sum, map_sum, Finsupp.coe_finsetSum,
      Finset.sum_apply]
    simp_rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, smul_mul_assoc, mul_smul_comm,
      smul_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hprod]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single s]
      · rcases s with _ | _ <;> simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ s) h
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
    · intro h; exact absurd (Finset.mem_univ s) h
  have hone : ((WeylAlgebra.universalPbwBasis ℂ σ).repr (1 : WeylAlgebra ℂ σ)) p = 0 := by
    rw [show (1 : WeylAlgebra ℂ σ) = WeylAlgebra.universalPbwBasis ℂ σ (0, 0) by simp,
      Module.Basis.repr_self, Finsupp.single_eq_of_ne]
    intro h; have := congrArg (fun r : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ r.1 s) h; simp [p] at this
  have hhop : ((WeylAlgebra.universalPbwBasis ℂ σ).repr (∑ j : ι, ∑ k : ι, A j k •
      (bosonCreate (Sum.inl k) * bosonAnnihilate (Sum.inr j) +
        bosonCreate (Sum.inr k) * bosonAnnihilate (Sum.inl j)))) p = 0 := by
    simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, map_add, Finsupp.coe_add, Pi.add_apply, hpair0, add_zero,
      mul_zero, Finset.sum_const_zero]
  rw [paradoxHam_def, map_add, Finsupp.coe_add, Pi.add_apply, map_sub, Finsupp.coe_sub,
    Pi.sub_apply, map_smul, map_smul, Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, hdiff_sq, hone, hhop]
  simp

private lemma pbw_coeff_paradoxHam_hop {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (U : ℝ)
    (c d : ι ⊕ ι) (hcd : c ≠ d) :
    ((WeylAlgebra.universalPbwBasis ℂ (ι ⊕ ι)).repr (paradoxHam A U))
      (Finsupp.single c 1, Finsupp.single d 1) =
      match c, d with
      | Sum.inl k, Sum.inr j => A j k
      | Sum.inr k, Sum.inl j => A j k
      | _, _ => 0 := by
  classical
  let σ := ι ⊕ ι
  have hne : Finsupp.single c (1 : ℕ) ≠ Finsupp.single d 1 := fun h ↦ by
    have := congrArg (· c) h; simp [Finsupp.single_eq_of_ne hcd] at this
  have hdiag0 : ((WeylAlgebra.universalPbwBasis ℂ σ).repr
      ((U : ℂ) • ((speciesCNumberOp ι - speciesDNumberOp ι) ^ 2) -
        (U : ℂ) • (1 : WeylAlgebra ℂ σ))) (Finsupp.single c 1, Finsupp.single d 1) = 0 := by
    have h1 : ∀ γ : σ →₀ ℕ,
        ((WeylAlgebra.universalPbwBasis ℂ σ).repr (WeylAlgebra.universalPbwBasis ℂ σ (γ, γ)))
          (Finsupp.single c 1, Finsupp.single d 1) = 0 := fun γ ↦ by
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne]
      intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩; exact hne (h1.trans h2.symm)
    have hprod0 : ∀ x y : σ,
        ((WeylAlgebra.universalPbwBasis ℂ σ).repr (modeNumberOp x * modeNumberOp y))
          (Finsupp.single c 1, Finsupp.single d 1) = 0 := fun x y ↦ by
      rw [modeNumberOp_mul_pbw, map_add, Finsupp.coe_add, Pi.add_apply, h1 _]
      split_ifs with hxy
      · subst hxy; rw [h1 _, add_zero]
      · simp
    have hdiff0 : ((WeylAlgebra.universalPbwBasis ℂ σ).repr
        ((speciesCNumberOp ι - speciesDNumberOp ι) ^ 2))
        (Finsupp.single c 1, Finsupp.single d 1) = 0 := by
      rw [species_diff_eq_sum, sq, Finset.sum_mul_sum]
      simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, smul_mul_assoc, mul_smul_comm,
        smul_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hprod0, mul_zero,
        Finset.sum_const_zero]
    have hone0 : ((WeylAlgebra.universalPbwBasis ℂ σ).repr (1 : WeylAlgebra ℂ σ))
        (Finsupp.single c 1, Finsupp.single d 1) = 0 := by
      rw [show (1 : WeylAlgebra ℂ σ) = WeylAlgebra.universalPbwBasis ℂ σ (0, 0) by simp]
      exact h1 0
    rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, map_smul, map_smul, Finsupp.coe_smul,
      Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hdiff0, hone0,
      mul_zero, sub_self]
  have hpair : ∀ a b : ι ⊕ ι,
      ((WeylAlgebra.universalPbwBasis ℂ (ι ⊕ ι)).repr (bosonCreate a * bosonAnnihilate b))
        (Finsupp.single c 1, Finsupp.single d 1) = if a = c ∧ b = d then 1 else 0 := fun a b ↦ by
    rw [show bosonCreate a * bosonAnnihilate b = WeylAlgebra.universalPbwBasis ℂ (ι ⊕ ι)
      (Finsupp.single a 1, Finsupp.single b 1) by simp [bosonCreate_def, bosonAnnihilate_def],
      Module.Basis.repr_self, Finsupp.single_apply]
    have hiff : (Finsupp.single a (1 : ℕ), Finsupp.single b (1 : ℕ)) =
        (Finsupp.single c 1, Finsupp.single d 1) ↔ a = c ∧ b = d := by
      refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by subst ha; subst hb; rfl⟩
      · by_contra hac; have := congrArg (fun r : ((ι ⊕ ι) →₀ ℕ) × ((ι ⊕ ι) →₀ ℕ) ↦ r.1 a) h
        simp [Finsupp.single_eq_of_ne hac] at this
      · by_contra hbd; have := congrArg (fun r : ((ι ⊕ ι) →₀ ℕ) × ((ι ⊕ ι) →₀ ℕ) ↦ r.2 b) h
        simp [Finsupp.single_eq_of_ne hbd] at this
    split_ifs with h1 h2 h2 <;> first | rfl | exact (h2 (hiff.mp h1)).elim |
      exact (h1 (hiff.mpr h2)).elim
  rw [paradoxHam_def, map_add, Finsupp.coe_add, Pi.add_apply, hdiag0, zero_add]
  simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, map_add, Finsupp.coe_add, Pi.add_apply]
  simp_rw [hpair]
  rcases c with k | k <;> rcases d with j | j
  · simp
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; simp [hk']
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro j' _ hj'; exact Finset.sum_eq_zero fun k' _ ↦ by simp [hj']
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; simp [hk']
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro j' _ hj'; exact Finset.sum_eq_zero fun k' _ ↦ by simp [hj']
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · simp

/-- For nonempty index set $\iota$, Hermitian $A$, and $(U \neq 0 \lor A \neq 0)$, `paradoxHam A U`
is a bosonic Hamiltonian (`IsBosonicHamiltonian`). -/
theorem isBosonicHamiltonian_paradoxHam {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (U : ℝ) (hne : U ≠ 0 ∨ A ≠ 0) :
    IsBosonicHamiltonian (paradoxHam A U) := by
  classical
  refine isBosonicHamiltonian_iff.mpr ⟨isSelfAdjoint_paradoxHam hA U, ?_⟩
  rcases hne with hU | hA_ne
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine isNontrivialPoly_of_pbw_coeff_ne_zero
      (p := (Finsupp.single (Sum.inl i₀) 2, Finsupp.single (Sum.inl i₀) 2))
      (fun h ↦ by have := congrArg (fun r : ((ι ⊕ ι) →₀ ℕ) × _ ↦ r.1 (Sum.inl i₀)) h; simp at this)
      ?_
    rw [pbw_coeff_paradoxHam_diag]; exact Complex.ofReal_ne_zero.mpr hU
  · obtain ⟨j, k, hjk⟩ : ∃ j k : ι, A j k ≠ 0 := by
      by_contra h0; apply hA_ne; ext j k; by_contra hjk; exact h0 ⟨j, k, hjk⟩
    refine isNontrivialPoly_of_pbw_coeff_ne_zero
      (p := (Finsupp.single (Sum.inl k) 1, Finsupp.single (Sum.inr j) 1))
      (fun h ↦ by have := congrArg (fun r : ((ι ⊕ ι) →₀ ℕ) × _ ↦ r.1 (Sum.inl k)) h; simp at this)
      ?_
    simpa using (pbw_coeff_paradoxHam_hop A U (Sum.inl k) (Sum.inr j) (by simp)).symm ▸ hjk

/-- When $A$ is Hermitian and either $U \neq 0$ or every row of $A$ is nonzero, `paradoxHam A U`
has full degrees of freedom (`HasDegreesOfFreedom`). -/
theorem hasDegreesOfFreedom_paradoxHam {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (U : ℝ) (hdof : U ≠ 0 ∨ (∀ j : ι, ∃ k : ι, A j k ≠ 0)) :
    HasDegreesOfFreedom (paradoxHam A U) := by
  classical
  apply hasDegreesOfFreedom_of_isSelfAdjoint_of_forall_X (isSelfAdjoint_paradoxHam hA U)
  intro s
  rcases hdof with hU | hrow
  · refine ⟨(Finsupp.single s 2, Finsupp.single s 2), ?_, by simp⟩
    rw [pbw_coeff_paradoxHam_diag]; exact Complex.ofReal_ne_zero.mpr hU
  · rcases s with j | j <;> obtain ⟨k, hjk⟩ := hrow j <;>
      have hkj : A k j ≠ 0 := by rw [← hA.apply k j]; exact star_ne_zero.mpr hjk
    · exact ⟨(Finsupp.single (Sum.inl j) 1, Finsupp.single (Sum.inr k) 1),
        by simpa using (pbw_coeff_paradoxHam_hop A U (Sum.inl j) (Sum.inr k) (by simp)).symm ▸ hkj,
        by simp⟩
    · exact ⟨(Finsupp.single (Sum.inr j) 1, Finsupp.single (Sum.inl k) 1),
        by simpa using (pbw_coeff_paradoxHam_hop A U (Sum.inr j) (Sum.inl k) (by simp)).symm ▸ hkj,
        by simp⟩

/-- Combined bosonic Hamiltonian and full degrees of freedom statement for `paradoxHam A U`. -/
theorem isBosonicHamiltonian_and_dof_paradoxHam {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (U : ℝ)
    (hdof : U ≠ 0 ∨ (∀ j : ι, ∃ k : ι, A j k ≠ 0)) :
    IsBosonicHamiltonian (paradoxHam A U) ∧ HasDegreesOfFreedom (paradoxHam A U) :=
  ⟨isBosonicHamiltonian_paradoxHam hA U (hdof.imp_right fun hrow ↦ by
    obtain ⟨j⟩ := ‹Nonempty ι›; obtain ⟨k, hjk⟩ := hrow j; exact fun h0 ↦ hjk (by simp [h0])),
   hasDegreesOfFreedom_paradoxHam hA U hdof⟩

/-- If every eigenvalue of a Hermitian matrix $A$ is nonzero, then `paradoxHam A U` has full
degrees of freedom for every $U \in \mathbb{R}$. -/
theorem hasDegreesOfFreedom_paradoxHam_of_eigenvalues_ne_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (U : ℝ)
    (heig : ∀ i : ι, hA.eigenvalues i ≠ 0) : HasDegreesOfFreedom (paradoxHam A U) := by
  refine hasDegreesOfFreedom_paradoxHam hA U (Or.inr fun j ↦ ?_)
  by_contra hzero
  have hrow : A j = 0 := funext fun k ↦ not_ne_iff.mp fun hjk ↦ hzero ⟨k, hjk⟩
  have hdet0 : A.det = 0 := Matrix.det_eq_zero_of_row_eq_zero j fun k ↦ congrFun hrow k
  have hdet_ne : A.det ≠ 0 := by
    rw [hA.det_eq_prod_eigenvalues]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (heig i)
  exact hdet_ne hdet0

end ParadoxHamiltonian

/-! ### Bogoliubov diagonalization, sign gauge-flip, and Proposition 2 (``) -/

section DiagonalizationAndProp2

/-- Canonical equivalence `ModeIndex (fun _ : Fin L ↦ 1) ≃ Fin L`. -/
def modeIndexUnitEquiv (L : ℕ) : ModeIndex (fun _ : Fin L ↦ 1) ≃ Fin L where
  toFun p := p.1
  invFun j := ⟨j, ⟨0, Nat.zero_lt_one⟩⟩
  left_inv | ⟨j, k⟩ => by simp [Fin.eq_zero k]
  right_inv _ := rfl

/-- Definitional equality for `modeIndexUnitEquiv`. -/
theorem modeIndexUnitEquiv_def (L : ℕ) (p : ModeIndex (fun _ : Fin L ↦ 1)) :
    modeIndexUnitEquiv L p = p.1 := by rfl

@[simp] theorem modeIndexUnitEquiv_apply (L : ℕ) (p : ModeIndex (fun _ : Fin L ↦ 1)) :
    modeIndexUnitEquiv L p = p.1 := by rfl

@[simp] theorem modeIndexUnitEquiv_symm_apply (L : ℕ) (j : Fin L) :
    (modeIndexUnitEquiv L).symm j = ⟨j, ⟨0, Nat.zero_lt_one⟩⟩ := by rfl

private lemma weylUnitaryAlgEquiv_fromBlocks_sum {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ] {U₁ U₂ : Matrix σ τ ℂ}
    (hU₁₁ : U₁ᴴ * U₁ = 1) (hU₁₂ : U₁ * U₁ᴴ = 1)
    (hU₂₁ : U₂ᴴ * U₂ = 1) (hU₂₂ : U₂ * U₂ᴴ = 1) :
    let U := Matrix.fromBlocks U₁ 0 0 U₂
    have hU := fromBlocks_unitary hU₁₁ hU₁₂ hU₂₁ hU₂₂
    let φ := WeylAlgebra.weylUnitaryAlgEquiv U hU.1 hU.2
    (∀ j : τ, φ (bosonCreate (Sum.inl j)) = ∑ i : σ, U₁ i j • bosonCreate (Sum.inl i)) ∧
    (∀ j : τ, φ (bosonAnnihilate (Sum.inl j)) =
      ∑ i : σ, star (U₁ i j) • bosonAnnihilate (Sum.inl i)) ∧
    (∀ j : τ, φ (bosonCreate (Sum.inr j)) = ∑ i : σ, U₂ i j • bosonCreate (Sum.inr i)) ∧
    (∀ j : τ, φ (bosonAnnihilate (Sum.inr j)) =
      ∑ i : σ, star (U₂ i j) • bosonAnnihilate (Sum.inr i)) ∧
    φ (speciesCNumberOp τ) = speciesCNumberOp σ ∧
    φ (speciesDNumberOp τ) = speciesDNumberOp σ := by
  simpa [speciesCNumberOp_def, speciesDNumberOp_def] using
    weylUnitaryAlgEquiv_fromBlocks_sum_raw hU₁₁ hU₁₂ hU₂₁ hU₂₂

private lemma matrix_map_star_mul {α β γ : Type*} [Fintype β] (P : Matrix α β ℂ)
    (Q : Matrix β γ ℂ) : (P * Q).map star = P.map star * Q.map star := by
  ext i k; simp [Matrix.mul_apply]

private lemma matrix_map_star_one {α : Type*} [DecidableEq α] :
    (1 : Matrix α α ℂ).map star = 1 := by ext i j; simp [Matrix.one_apply]

private lemma matrix_map_star_conjTranspose {α β : Type*} (P : Matrix α β ℂ) :
    (P.map star)ᴴ = Pᴴ.map star := rfl

/-- The block-diagonal unitary Bogoliubov matrix $\mathrm{diag}(X^*, X^*)$ where
$X = \mathrm{eigenvectorUnitary}\,hA$. -/
noncomputable def paradoxDiagUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks
    ((hA.eigenvectorUnitary : Matrix ι ι ℂ).map star) 0 0
    ((hA.eigenvectorUnitary : Matrix ι ι ℂ).map star)

/-- Definitional equality for `paradoxDiagUnitary`. -/
theorem paradoxDiagUnitary_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    paradoxDiagUnitary hA = Matrix.fromBlocks
      ((hA.eigenvectorUnitary : Matrix ι ι ℂ).map star) 0 0
      ((hA.eigenvectorUnitary : Matrix ι ι ℂ).map star) := by rfl

private lemma eigenvectorUnitary_map_star_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    let X := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
    (X.map star)ᴴ * X.map star = 1 ∧ X.map star * (X.map star)ᴴ = 1 := by
  intro X
  have hX₁ : Xᴴ * X = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hX₂ : X * Xᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  exact ⟨by rw [matrix_map_star_conjTranspose, ← matrix_map_star_mul, hX₁, matrix_map_star_one],
    by rw [matrix_map_star_conjTranspose, ← matrix_map_star_mul, hX₂, matrix_map_star_one]⟩

/-- `paradoxDiagUnitary hA` satisfies `Wᴴ * W = 1`. -/
theorem paradoxDiagUnitary_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (paradoxDiagUnitary hA)ᴴ * paradoxDiagUnitary hA = 1 :=
  have h := eigenvectorUnitary_map_star_unitary hA; (fromBlocks_unitary h.1 h.2 h.1 h.2).1

/-- `paradoxDiagUnitary hA` satisfies `W * Wᴴ = 1`. -/
theorem paradoxDiagUnitary_mul_conjTranspose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    paradoxDiagUnitary hA * (paradoxDiagUnitary hA)ᴴ = 1 :=
  have h := eigenvectorUnitary_map_star_unitary hA; (fromBlocks_unitary h.1 h.2 h.1 h.2).2

/-- Bogoliubov diagonalization (`main.tex` L449–453): `paradoxHam A U + (U : ℂ) • 1` is the image
of `linksHam (fun _ ↦ 1) U (hA.eigenvalues ∘ e)` under mode reindexing and the unitary Bogoliubov
transformation `paradoxDiagUnitary hA`. -/
theorem paradoxHam_add_U_eq_weylUnitaryAlgEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (U : ℝ) {L : ℕ} (e : Fin L ≃ ι) :
    paradoxHam A U + (U : ℂ) • (1 : WeylAlgebra ℂ (ι ⊕ ι)) =
      WeylAlgebra.weylUnitaryAlgEquiv (paradoxDiagUnitary hA)
        (paradoxDiagUnitary_conjTranspose_mul_self hA)
        (paradoxDiagUnitary_mul_conjTranspose_self hA)
        (weylRenameEquiv
          (Equiv.sumCongr ((modeIndexUnitEquiv L).trans e) ((modeIndexUnitEquiv L).trans e))
          (linksHam (fun _ : Fin L ↦ 1) U (fun j ↦ hA.eigenvalues (e j)))) := by
  let eMode : ModeIndex (fun _ : Fin L ↦ 1) ≃ ι := (modeIndexUnitEquiv L).trans e
  let eSum := Equiv.sumCongr eMode eMode
  have hren_C : weylRenameEquiv eSum (speciesANumberOp (fun _ : Fin L ↦ 1)) =
      speciesCNumberOp ι := by
    rw [speciesANumberOp_def, map_sum]; simp_rw [Fin.sum_univ_one]
    simp_rw [show ∀ j : Fin L, weylRenameEquiv eSum (modeNumberOp (Sum.inl ⟨j, (0 : Fin 1)⟩)) =
      modeNumberOp (Sum.inl (e j)) from fun j ↦ by
        simp [modeNumberOp_def, weylRenameEquiv_X, weylRenameEquiv_D, eSum, eMode]]
    rw [speciesCNumberOp_def]; exact Equiv.sum_comp e fun i ↦ modeNumberOp (Sum.inl i)
  have hren_D : weylRenameEquiv eSum (speciesBNumberOp (fun _ : Fin L ↦ 1)) =
      speciesDNumberOp ι := by
    rw [speciesBNumberOp_def, map_sum]; simp_rw [Fin.sum_univ_one]
    simp_rw [show ∀ j : Fin L, weylRenameEquiv eSum (modeNumberOp (Sum.inr ⟨j, (0 : Fin 1)⟩)) =
      modeNumberOp (Sum.inr (e j)) from fun j ↦ by
        simp [modeNumberOp_def, weylRenameEquiv_X, weylRenameEquiv_D, eSum, eMode]]
    rw [speciesDNumberOp_def]; exact Equiv.sum_comp e fun i ↦ modeNumberOp (Sum.inr i)
  have hren_hop : weylRenameEquiv eSum (∑ j : Fin L, (hA.eigenvalues (e j) : ℂ) • ∑ ν : Fin 1,
      (bosonCreate (Sum.inl ⟨j, ν⟩) * bosonAnnihilate (Sum.inr ⟨j, ν⟩) +
        bosonCreate (Sum.inr ⟨j, ν⟩) * bosonAnnihilate (Sum.inl ⟨j, ν⟩))) =
      ∑ i : ι, (hA.eigenvalues i : ℂ) •
        (bosonCreate (Sum.inl i) * bosonAnnihilate (Sum.inr i) +
          bosonCreate (Sum.inr i) * bosonAnnihilate (Sum.inl i)) := by
    rw [map_sum]; simp_rw [map_smul, Fin.sum_univ_one, map_add, map_mul]
    simp_rw [show ∀ j : Fin L, weylRenameEquiv eSum (bosonCreate (Sum.inl ⟨j, (0 : Fin 1)⟩)) =
        bosonCreate (Sum.inl (e j)) ∧
      weylRenameEquiv eSum (bosonAnnihilate (Sum.inr ⟨j, (0 : Fin 1)⟩)) =
        bosonAnnihilate (Sum.inr (e j)) ∧
      weylRenameEquiv eSum (bosonCreate (Sum.inr ⟨j, (0 : Fin 1)⟩)) =
        bosonCreate (Sum.inr (e j)) ∧
      weylRenameEquiv eSum (bosonAnnihilate (Sum.inl ⟨j, (0 : Fin 1)⟩)) =
        bosonAnnihilate (Sum.inl (e j)) from fun j ↦ by
      simp [bosonCreate_def, bosonAnnihilate_def, eSum, eMode]]
    exact Equiv.sum_comp e fun i ↦ (hA.eigenvalues i : ℂ) •
      (bosonCreate (Sum.inl i) * bosonAnnihilate (Sum.inr i) +
        bosonCreate (Sum.inr i) * bosonAnnihilate (Sum.inl i))
  rw [linksHam_def, map_add, map_smul, map_pow, map_sub, hren_C, hren_D, hren_hop]
  let X : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hXs := eigenvectorUnitary_map_star_unitary hA
  obtain ⟨hX_inl, hD_inl, hX_inr, hD_inr, hC, hD⟩ :=
    weylUnitaryAlgEquiv_fromBlocks_sum hXs.1 hXs.2 hXs.1 hXs.2
  have hspec : ∀ j k : ι,
      (∑ i : ι, X j i * (hA.eigenvalues i : ℂ) * star (X k i)) = A j k := fun j k ↦ by
    have hA_eq := congrFun (congrFun hA.spectral_theorem j) k
    rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose] at hA_eq
    simpa [X, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm, mul_left_comm, mul_assoc]
      using hA_eq.symm
  have hLHS : paradoxHam A U + (U : ℂ) • (1 : WeylAlgebra ℂ (ι ⊕ ι)) =
      (U : ℂ) • ((speciesCNumberOp ι - speciesDNumberOp ι) ^ 2) +
        ∑ j : ι, ∑ k : ι, A j k •
          (bosonCreate (Sum.inl k) * bosonAnnihilate (Sum.inr j) +
            bosonCreate (Sum.inr k) * bosonAnnihilate (Sum.inl j)) := by rw [paradoxHam_def]; abel
  let φ := WeylAlgebra.weylUnitaryAlgEquiv (paradoxDiagUnitary hA)
    (paradoxDiagUnitary_conjTranspose_mul_self hA) (paradoxDiagUnitary_mul_conjTranspose_self hA)
  have hφ_eq : ∀ w, φ w = WeylAlgebra.weylUnitaryAlgEquiv
      (Matrix.fromBlocks (X.map star) 0 0 (X.map star))
      (fromBlocks_unitary hXs.1 hXs.2 hXs.1 hXs.2).1
      (fromBlocks_unitary hXs.1 hXs.2 hXs.1 hXs.2).2 w := fun _ ↦ rfl
  have hX_inl' : ∀ i, φ (bosonCreate (Sum.inl i)) =
      ∑ k : ι, star (X k i) • bosonCreate (Sum.inl k) := fun i ↦ by
    rw [hφ_eq, hX_inl]; rfl
  have hD_inl' : ∀ i, φ (bosonAnnihilate (Sum.inl i)) =
      ∑ j : ι, X j i • bosonAnnihilate (Sum.inl j) := fun i ↦ by
    rw [hφ_eq, hD_inl]; simp [X]
  have hX_inr' : ∀ i, φ (bosonCreate (Sum.inr i)) =
      ∑ k : ι, star (X k i) • bosonCreate (Sum.inr k) := fun i ↦ by
    rw [hφ_eq, hX_inr]; rfl
  have hD_inr' : ∀ i, φ (bosonAnnihilate (Sum.inr i)) =
      ∑ j : ι, X j i • bosonAnnihilate (Sum.inr j) := fun i ↦ by
    rw [hφ_eq, hD_inr]; simp [X]
  have hhop_pair : ∀ (a b : ι → ι ⊕ ι)
      (ha : ∀ i, φ (bosonCreate (a i)) = ∑ k : ι, star (X k i) • bosonCreate (a k))
      (hb : ∀ i, φ (bosonAnnihilate (b i)) = ∑ j : ι, X j i • bosonAnnihilate (b j)) (i : ι),
      φ (bosonCreate (a i)) * φ (bosonAnnihilate (b i)) =
        ∑ j : ι, ∑ k : ι, (X j i * star (X k i)) • (bosonCreate (a k) * bosonAnnihilate (b j)) :=
    fun a b ha hb i ↦ by
      rw [ha i, hb i, Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
  have hRHS_hop : φ (∑ i : ι, (hA.eigenvalues i : ℂ) •
      (bosonCreate (Sum.inl i) * bosonAnnihilate (Sum.inr i) +
        bosonCreate (Sum.inr i) * bosonAnnihilate (Sum.inl i))) =
      ∑ j : ι, ∑ k : ι, A j k •
        (bosonCreate (Sum.inl k) * bosonAnnihilate (Sum.inr j) +
          bosonCreate (Sum.inr k) * bosonAnnihilate (Sum.inl j)) := by
    rw [map_sum]
    have hterm : ∀ i : ι, φ ((hA.eigenvalues i : ℂ) •
        (bosonCreate (Sum.inl i) * bosonAnnihilate (Sum.inr i) +
          bosonCreate (Sum.inr i) * bosonAnnihilate (Sum.inl i))) =
        ∑ j : ι, ∑ k : ι, ((hA.eigenvalues i : ℂ) * (X j i * star (X k i))) •
          (bosonCreate (Sum.inl k) * bosonAnnihilate (Sum.inr j) +
            bosonCreate (Sum.inr k) * bosonAnnihilate (Sum.inl j)) := fun i ↦ by
      rw [map_smul, map_add, map_mul, map_mul,
        hhop_pair Sum.inl Sum.inr hX_inl' hD_inr' i,
        hhop_pair Sum.inr Sum.inl hX_inr' hD_inl' i,
        ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← smul_add, smul_smul]
    simp_rw [hterm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_smul]; congr 1
    rw [Finset.sum_congr rfl fun i _ ↦ show (hA.eigenvalues i : ℂ) * (X j i * star (X k i)) =
      X j i * (hA.eigenvalues i : ℂ) * star (X k i) by ring]
    exact hspec j k
  have hC' : φ (speciesCNumberOp ι) = speciesCNumberOp ι := by rw [hφ_eq]; exact hC
  have hD' : φ (speciesDNumberOp ι) = speciesDNumberOp ι := by rw [hφ_eq]; exact hD
  rw [hLHS]; change _ = φ _
  rw [map_add, map_smul, map_pow, map_sub, hC', hD', hRHS_hop]

/-- **Proposition 2 (``)**: For any nonempty finite index set $\iota$, Hermitian
matrix $A : \mathrm{Matrix}\,\iota\,\iota\,\mathbb{C}$, and $U \in \mathbb{R}$ with
$U \neq 0 \lor A \neq 0$, `paradoxHam A U` is Yang–Baxter integrable
(`IsYangBaxterIntegrable`). -/
theorem isYangBaxterIntegrable_paradoxHam {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (U : ℝ) (hne : U ≠ 0 ∨ A ≠ 0) :
    IsYangBaxterIntegrable (paradoxHam A U) := by
  classical
  rcases eq_or_ne U 0 with rfl | hU
  · have hA_ne : A ≠ 0 := hne.elim (fun h ↦ absurd rfl h) id
    have hH := isBosonicHamiltonian_paradoxHam hA 0 (Or.inr hA_ne)
    have hHN := conservesTotalNumber_iff.mp (conservesTotalNumber_paradoxHam A 0)
    obtain ⟨j, k, hjk⟩ : ∃ j k : ι, A j k ≠ 0 := by
      by_contra h0; apply hA_ne; ext j k; by_contra hjk; exact h0 ⟨j, k, hjk⟩
    let N := WeylAlgebra.totalNumberOp ℂ (ι ⊕ ι)
    let t : ℂ → WeylAlgebra ℂ (ι ⊕ ι) := fun u ↦ paradoxHam A 0 + u • N
    have ht_nt : ∀ u : ℂ, IsNontrivialPoly (t u) := fun u ↦ by
      let p : ((ι ⊕ ι) →₀ ℕ) × ((ι ⊕ ι) →₀ ℕ) :=
        (Finsupp.single (Sum.inl k) 1, Finsupp.single (Sum.inr j) 1)
      have hp_ne : p ≠ (0, 0) := fun h ↦ by
        have := congrArg (fun r : ((ι ⊕ ι) →₀ ℕ) × _ ↦ r.1 (Sum.inl k)) h; simp [p] at this
      have hN_coeff : ((WeylAlgebra.universalPbwBasis ℂ (ι ⊕ ι)).repr N) p = 0 := by
        rw [show N = ∑ s : ι ⊕ ι, modeNumberOp s from totalNumberOp_eq_sum_modeNumberOp, map_sum,
          Finsupp.coe_finsetSum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [show modeNumberOp s =
            WeylAlgebra.universalPbwBasis ℂ (ι ⊕ ι) (Finsupp.single s 1, Finsupp.single s 1) by
          simp [modeNumberOp_def], Module.Basis.repr_self, Finsupp.single_eq_of_ne]
        intro h
        have h1 := congrArg (fun r : ((ι ⊕ ι) →₀ ℕ) × ((ι ⊕ ι) →₀ ℕ) ↦ r.1 (Sum.inl k)) h
        have h2 := congrArg (fun r : ((ι ⊕ ι) →₀ ℕ) × ((ι ⊕ ι) →₀ ℕ) ↦ r.2 (Sum.inl k)) h
        rcases eq_or_ne s (Sum.inl k) with rfl | hne_s
        · simp [p] at h2
        · simp [p, Finsupp.single_eq_of_ne (Ne.symm hne_s)] at h1
      refine isNontrivialPoly_of_pbw_coeff_ne_zero hp_ne ?_
      rw [show t u = paradoxHam A 0 + u • N by rfl, map_add, Finsupp.coe_add, Pi.add_apply,
        map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hN_coeff, mul_zero, add_zero]
      simpa [p] using (pbw_coeff_paradoxHam_hop A 0 (Sum.inl k) (Sum.inr j) (by simp)).symm ▸ hjk
    refine isYangBaxterIntegrable_def.mpr ⟨hH, t, ht_nt,
      fun u ↦ (Commute.refl _).add_right (hHN.smul_right u), fun u v ↦ ?_⟩
    exact ((Commute.refl _).add_right (hHN.smul_right v)).add_left
      ((hHN.symm.add_right ((Commute.refl N).smul_right v)).smul_left u)
  · let L₀ := Fintype.card ι
    let e : Fin L₀ ≃ ι := (Fintype.equivFin ι).symm
    let μ : Fin L₀ → ℝ := fun j ↦ hA.eigenvalues (e j)
    rw [← isYangBaxterIntegrable_add_real_smul_one U,
      paradoxHam_add_U_eq_weylUnitaryAlgEquiv hA U e,
      isYangBaxterIntegrable_weylUnitaryAlgEquiv,
      isYangBaxterIntegrable_algEquiv (weylRenameEquiv _) (weylRenameEquiv_star _)]
    exact isYangBaxterIntegrable_linksHam Fintype.card_pos (fun _ ↦ 1) (fun _ ↦ le_rfl) U μ
      (Or.inl hU)

end DiagonalizationAndProp2

/-! ### One-particle sector block decomposition and unitary equivalence (`main.tex` L468–485) -/

section OneParticleSector

/-- Direct sum of two endomorphisms $Y \oplus Z$ on `WithLp 2 (V₁ × V₂)`. -/
noncomputable def opDirectSum {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (Y : V₁ →ₗ[ℂ] V₁) (Z : V₂ →ₗ[ℂ] V₂) :
    WithLp 2 (V₁ × V₂) →ₗ[ℂ] WithLp 2 (V₁ × V₂) :=
  (WithLp.linearEquiv 2 ℂ (V₁ × V₂)).symm.toLinearMap ∘ₗ
    Y.prodMap Z ∘ₗ (WithLp.linearEquiv 2 ℂ (V₁ × V₂)).toLinearMap

/-- Definitional equality for `opDirectSum`. -/
theorem opDirectSum_def {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (Y : V₁ →ₗ[ℂ] V₁) (Z : V₂ →ₗ[ℂ] V₂) :
    opDirectSum Y Z = (WithLp.linearEquiv 2 ℂ (V₁ × V₂)).symm.toLinearMap ∘ₗ
      Y.prodMap Z ∘ₗ (WithLp.linearEquiv 2 ℂ (V₁ × V₂)).toLinearMap := by rfl

@[simp] theorem opDirectSum_apply {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (Y : V₁ →ₗ[ℂ] V₁) (Z : V₂ →ₗ[ℂ] V₂) (x : WithLp 2 (V₁ × V₂)) :
    opDirectSum Y Z x = WithLp.toLp 2 (Y (WithLp.ofLp x).1, Z (WithLp.ofLp x).2) := by rfl

/-- The direct sum $Y \oplus Z$ of two symmetric operators on Hilbert spaces is symmetric. -/
theorem isSymmetric_opDirectSum {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    {Y : V₁ →ₗ[ℂ] V₁} {Z : V₂ →ₗ[ℂ] V₂} (hY : Y.IsSymmetric) (hZ : Z.IsSymmetric) :
    (opDirectSum Y Z).IsSymmetric := fun x y ↦ by
  simp only [opDirectSum_apply, WithLp.prod_inner_apply]; rw [hY, hZ]

/-- Orthogonal decomposition of `BargmannFockSpace τ` into `(particleSector τ n)ᗮ ×
particleSector τ n`. -/
noncomputable def particleSectorBlockDecomposition (τ : Type*) [Fintype τ] (n : ℕ) :
    WeylAlgebra.BargmannFockSpace τ ≃ₗᵢ[ℂ]
      WithLp 2 (↥(WeylAlgebra.particleSector τ n)ᗮ × ↥(WeylAlgebra.particleSector τ n)) :=
  (WeylAlgebra.particleSector τ n).orthogonalDecomposition.trans
    { toLinearEquiv :=
        (WithLp.linearEquiv 2 ℂ _).trans <|
          (LinearEquiv.prodComm ℂ _ _).trans (WithLp.linearEquiv 2 ℂ _).symm
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        exact add_comm _ _ }

/-- Definitional equality for `particleSectorBlockDecomposition`. -/
theorem particleSectorBlockDecomposition_def (τ : Type*) [Fintype τ] (n : ℕ)
    (P : WeylAlgebra.BargmannFockSpace τ) :
    particleSectorBlockDecomposition τ n P =
      WithLp.toLp 2
        ((WithLp.ofLp ((WeylAlgebra.particleSector τ n).orthogonalDecomposition P)).2,
         (WithLp.ofLp ((WeylAlgebra.particleSector τ n).orthogonalDecomposition P)).1) := by rfl

@[simp] theorem particleSectorBlockDecomposition_symm_apply {τ : Type*} [Fintype τ] (n : ℕ)
    (Q : ↥(WeylAlgebra.particleSector τ n)ᗮ) (P : ↥(WeylAlgebra.particleSector τ n)) :
    (particleSectorBlockDecomposition τ n).symm (WithLp.toLp 2 (Q, P)) =
      (P : WeylAlgebra.BargmannFockSpace τ) + (Q : WeylAlgebra.BargmannFockSpace τ) := by rfl

/-- For any total-number-conserving operator $H$, conjugating `WeylAlgebra.fockRep τ H` by
`particleSectorBlockDecomposition τ n` yields `opDirectSum (fockRepComplement ...)
(fockRepSector ...)`. -/
theorem fockRep_conj_particleSectorBlockDecomposition {τ : Type*} [Fintype τ]
    {H : WeylAlgebra ℂ τ} (hN : ConservesTotalNumber H) (n : ℕ) :
    (particleSectorBlockDecomposition τ n).toLinearEquiv.toLinearMap ∘ₗ
        WeylAlgebra.fockRep τ H ∘ₗ
        (particleSectorBlockDecomposition τ n).symm.toLinearEquiv.toLinearMap =
      opDirectSum
        (WeylAlgebra.fockRepComplement τ n H
          (fockRep_preserves_particleSector_and_orthogonal hN n).2)
        (WeylAlgebra.fockRepSector τ n H
          (fockRep_preserves_particleSector_and_orthogonal hN n).1) := by
  ext x; obtain ⟨⟨Q, P⟩, rfl⟩ : ∃ qp, WithLp.toLp 2 qp = x := ⟨WithLp.ofLp x, rfl⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, particleSectorBlockDecomposition_symm_apply,
    opDirectSum_apply, map_add]
  apply (particleSectorBlockDecomposition τ n).symm.injective
  rw [← map_add (particleSectorBlockDecomposition τ n), LinearIsometryEquiv.symm_apply_apply,
    particleSectorBlockDecomposition_symm_apply, WeylAlgebra.coe_fockRepSector_apply,
    WeylAlgebra.coe_fockRepComplement_apply]

private lemma single_mode_of_isHomogeneous_one {σ : Type*} {α : σ →₀ ℕ}
    (h1 : (α.sum fun _ k ↦ k) = 1) : ∃ s : σ, α = Finsupp.single s 1 := by
  classical
  have hne : α ≠ 0 := by intro h0; simp [h0] at h1
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hpos : 0 < α s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
  have hle : α s ≤ α.sum fun _ k ↦ k :=
    Finset.single_le_sum (f := fun j ↦ α j) (fun _ _ ↦ Nat.zero_le _) hs
  have hs1 : α s = 1 := by omega
  refine ⟨s, Finsupp.ext fun t ↦ ?_⟩
  rcases eq_or_ne t s with rfl | hts
  · simp [hs1]
  · by_cases ht : t ∈ α.support
    · have hsum2 : α s + α t ≤ α.sum fun _ k ↦ k := by
        rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hs]
        exact Nat.add_le_add_left (Finset.single_le_sum (f := fun j ↦ α j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hts, ht⟩)) _
      rw [Finsupp.single_eq_of_ne hts]; omega
    · rw [Finsupp.single_eq_of_ne hts, Finsupp.notMem_support_iff.mp ht]

private noncomputable def oneParticleFockBasis {ι : Type*} [Fintype ι] [DecidableEq ι] :
    OrthonormalBasis (ι ⊕ ι) ℂ ↥(WeylAlgebra.particleSector (ι ⊕ ι) 1) :=
  let σ := ι ⊕ ι
  let v : σ → ↥(WeylAlgebra.particleSector σ 1) := fun s ↦
    ⟨WeylAlgebra.ofMvPoly (MvPolynomial.X s),
      WeylAlgebra.mem_particleSector_iff.mpr (by simpa using MvPolynomial.isHomogeneous_X ℂ s)⟩
  have hv_ortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro s₁ s₂
    change ⟪WeylAlgebra.ofMvPoly (MvPolynomial.X s₁),
      WeylAlgebra.ofMvPoly (MvPolynomial.X s₂)⟫_ℂ = if s₁ = s₂ then 1 else 0
    simp only [MvPolynomial.X]; rw [WeylAlgebra.BargmannFockSpace.inner_ofMvPoly_monomial]
    have hprod : (∏ i : σ, ((Finsupp.single s₁ (1 : ℕ) i).factorial : ℂ)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        rcases eq_or_ne i s₁ with rfl | hi
        · simp
        · simp [Finsupp.single_eq_of_ne hi]
    rw [hprod]
    rcases eq_or_ne s₁ s₂ with rfl | hne
    · simp
    · simp [hne, show Finsupp.single s₁ (1 : ℕ) ≠ Finsupp.single s₂ 1 from fun h ↦ by
        have := congrArg (· s₁) h; simp [Finsupp.single_eq_of_ne hne] at this]
  have hv_span : ⊤ ≤ Submodule.span ℂ (Set.range v) := fun P _ ↦ by
    have hP_eq : P = ∑ s : σ, ((WeylAlgebra.toMvPoly P.1).coeff (Finsupp.single s 1)) • v s := by
      apply Subtype.ext; apply WeylAlgebra.BargmannFockSpace.toMvPoly_injective
      rw [Submodule.coe_sum]
      simp only [← WeylAlgebra.BargmannFockSpace.linearEquivMvPoly_apply]
      rw [map_sum]
      have hv_coe : ∀ s : σ,
          WeylAlgebra.BargmannFockSpace.linearEquivMvPoly (v s : WeylAlgebra.BargmannFockSpace σ) =
            MvPolynomial.X s := fun s ↦ by
        simp [v, WeylAlgebra.BargmannFockSpace.linearEquivMvPoly_apply,
          WeylAlgebra.BargmannFockSpace.toMvPoly_ofMvPoly]
      simp_rw [SetLike.val_smul, map_smul, hv_coe,
        WeylAlgebra.BargmannFockSpace.linearEquivMvPoly_apply]
      ext α; rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_X]
      by_cases hex : ∃ s₀ : σ, α = Finsupp.single s₀ 1
      · obtain ⟨s₀, rfl⟩ := hex; rw [Finset.sum_eq_single s₀]
        · simp
        · intro s _ hs; simp [show Finsupp.single s (1 : ℕ) ≠ Finsupp.single s₀ 1 from fun h ↦ by
            apply hs; have := congrArg (· s) h; simp [Finsupp.single_eq_of_ne hs] at this]
        · intro h; exact absurd (Finset.mem_univ s₀) h
      · have h0_lhs : (WeylAlgebra.toMvPoly P.1).coeff α = 0 := by
          by_contra hc
          have hdeg : (α.sum fun _ k ↦ k) = 1 := by
            simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] using
              (WeylAlgebra.mem_particleSector_iff.mp P.2) hc
          exact hex (single_mode_of_isHomogeneous_one hdeg)
        rw [h0_lhs]; symm
        exact Finset.sum_eq_zero fun s _ ↦ by
          simp [show Finsupp.single s 1 ≠ α from fun h ↦ hex ⟨s, h.symm⟩]
    rw [hP_eq]
    exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  (Module.Basis.mk hv_ortho.linearIndependent hv_span).toOrthonormalBasis (by simpa using hv_ortho)

private noncomputable def hadamardEquiv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] : WithLp 2 (V × V) ≃ₗᵢ[ℂ] WithLp 2 (V × V) :=
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hc_mul : c * c = (2 : ℂ)⁻¹ := by
    dsimp [c]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num),
      Complex.ofReal_inv, Complex.ofReal_ofNat]
  { toFun := fun x ↦ WithLp.toLp 2
      (c • ((WithLp.ofLp x).1 + (WithLp.ofLp x).2),
       c • ((WithLp.ofLp x).1 - (WithLp.ofLp x).2))
    invFun := fun x ↦ WithLp.toLp 2
      (c • ((WithLp.ofLp x).1 + (WithLp.ofLp x).2),
       c • ((WithLp.ofLp x).1 - (WithLp.ofLp x).2))
    left_inv := fun x ↦ by
      apply WithLp.ofLp_injective; apply Prod.ext <;>
        simp only [smul_add, smul_sub, smul_smul, hc_mul] <;> module
    right_inv := fun x ↦ by
      apply WithLp.ofLp_injective; apply Prod.ext <;>
        simp only [smul_add, smul_sub, smul_smul, hc_mul] <;> module
    map_add' := fun x y ↦ by
      apply WithLp.ofLp_injective; apply Prod.ext <;> simp only [WithLp.ofLp_add, Prod.fst_add,
        Prod.snd_add] <;> module
    map_smul' := fun r x ↦ by
      apply WithLp.ofLp_injective; apply Prod.ext <;>
        simp [WithLp.ofLp_smul, smul_add, smul_sub, smul_smul, mul_comm]
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2]
      have hnorm : ∀ w : V, ‖c • w‖ ^ 2 = (2 : ℝ)⁻¹ * ‖w‖ ^ 2 := fun w ↦ by
        rw [norm_smul, mul_pow]
        have hc_norm : ‖c‖ ^ 2 = (2 : ℝ)⁻¹ := by
          dsimp [c]; rw [Complex.norm_real, Real.norm_eq_abs, abs_inv,
            abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num)]
        rw [hc_norm]
      change ‖c • ((WithLp.ofLp x).1 + (WithLp.ofLp x).2)‖ ^ 2 +
        ‖c • ((WithLp.ofLp x).1 - (WithLp.ofLp x).2)‖ ^ 2 =
        ‖(WithLp.ofLp x).1‖ ^ 2 + ‖(WithLp.ofLp x).2‖ ^ 2
      rw [hnorm, hnorm, ← mul_add, parallelogram_law_with_norm ℂ]; ring }

private noncomputable def unitaryEuclideanEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (hW₁ : Wᴴ * W = 1) (hW₂ : W * Wᴴ = 1) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toLinearEquiv :=
    { toLinearMap := Matrix.toEuclideanLin W
      invFun := Matrix.toEuclideanLin Wᴴ
      left_inv := fun x ↦ by
        change (Matrix.toEuclideanLin Wᴴ ∘ₗ Matrix.toEuclideanLin W) x = x
        rw [← Matrix.toLpLin_mul_same, hW₁, Matrix.toLpLin_one, LinearMap.id_apply]
      right_inv := fun x ↦ by
        change (Matrix.toEuclideanLin W ∘ₗ Matrix.toEuclideanLin Wᴴ) x = x
        rw [← Matrix.toLpLin_mul_same, hW₂, Matrix.toLpLin_one, LinearMap.id_apply] }
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ)]
    congr 1
    change ⟪Matrix.toEuclideanLin W x, Matrix.toEuclideanLin W x⟫_ℂ = ⟪x, x⟫_ℂ
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.star_mulVec,
      dotProduct_comm _ (star (WithLp.ofLp x) ᵥ* Wᴴ), ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hW₁, Matrix.one_mulVec, dotProduct_comm]

private noncomputable def prodLinearIsometryEquiv {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (e₁ : V₁ ≃ₗᵢ[ℂ] V₁) (e₂ : V₂ ≃ₗᵢ[ℂ] V₂) :
    WithLp 2 (V₁ × V₂) ≃ₗᵢ[ℂ] WithLp 2 (V₁ × V₂) where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 ℂ (V₁ × V₂)).trans <|
      (e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv).trans
        (WithLp.linearEquiv 2 ℂ (V₁ × V₂)).symm
  norm_map' x := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖e₁ (WithLp.ofLp x).1‖ ^ 2 + ‖e₂ (WithLp.ofLp x).2‖ ^ 2 =
      ‖(WithLp.ofLp x).1‖ ^ 2 + ‖(WithLp.ofLp x).2‖ ^ 2
    rw [e₁.norm_map, e₂.norm_map]

private lemma fockRep_paradoxHam_X_single {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (U : ℝ)
    (s : ι ⊕ ι) :
    WeylAlgebra.fockRep (ι ⊕ ι) (paradoxHam A U) (WeylAlgebra.ofMvPoly (MvPolynomial.X s)) =
      match s with
      | Sum.inl m => ∑ k : ι, A m k • WeylAlgebra.ofMvPoly (MvPolynomial.X (Sum.inr k))
      | Sum.inr m => ∑ k : ι, A m k • WeylAlgebra.ofMvPoly (MvPolynomial.X (Sum.inl k)) := by
  classical
  let σ := ι ⊕ ι
  have hN_action : ∀ (s' t : σ),
      WeylAlgebra.fockRep σ (modeNumberOp t) (WeylAlgebra.ofMvPoly (MvPolynomial.X s')) =
        if t = s' then WeylAlgebra.ofMvPoly (MvPolynomial.X s') else 0 := fun s' t ↦ by
    rw [modeNumberOp_def, ← bosonCreate_def, ← bosonAnnihilate_def, map_mul, mul_apply_eq_comp]
    simp only [bosonCreate_def, bosonAnnihilate_def, WeylAlgebra.fockRep_D, WeylAlgebra.fockRep_X,
      WeylAlgebra.BargmannFockSpace.toMvPoly_ofMvPoly, MvPolynomial.pderiv_X, Pi.single_apply]
    rcases eq_or_ne t s' with rfl | hts
    · simp
    · simp [hts, hts.symm]
  have hNc : ∀ s' : σ, WeylAlgebra.fockRep σ (speciesCNumberOp ι)
      (WeylAlgebra.ofMvPoly (MvPolynomial.X s')) =
      (match s' with
        | Sum.inl m => WeylAlgebra.ofMvPoly (MvPolynomial.X (Sum.inl m))
        | Sum.inr _ => 0) := fun s' ↦ by
    rw [speciesCNumberOp_def, map_sum, LinearMap.sum_apply]; simp_rw [hN_action]
    rcases s' with m | m
    · rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hj; exact ite_eq_right (fun h ↦ hj (Sum.inl.inj h))
      · intro hm; exact absurd (Finset.mem_univ m) hm
    · exact Finset.sum_eq_zero fun j _ ↦ by simp
  have hNd : ∀ s' : σ, WeylAlgebra.fockRep σ (speciesDNumberOp ι)
      (WeylAlgebra.ofMvPoly (MvPolynomial.X s')) =
      (match s' with
        | Sum.inl _ => 0
        | Sum.inr m => WeylAlgebra.ofMvPoly (MvPolynomial.X (Sum.inr m))) := fun s' ↦ by
    rw [speciesDNumberOp_def, map_sum, LinearMap.sum_apply]; simp_rw [hN_action]
    rcases s' with m | m
    · exact Finset.sum_eq_zero fun j _ ↦ by simp
    · rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hj; exact ite_eq_right (fun h ↦ hj (Sum.inr.inj h))
      · intro hm; exact absurd (Finset.mem_univ m) hm
  have hCD : ∀ s' : σ, WeylAlgebra.fockRep σ (speciesCNumberOp ι - speciesDNumberOp ι)
      (WeylAlgebra.ofMvPoly (MvPolynomial.X s')) =
      if s'.isLeft then WeylAlgebra.ofMvPoly (MvPolynomial.X s')
      else -WeylAlgebra.ofMvPoly (MvPolynomial.X s') := fun s' ↦ by
    rw [map_sub, LinearMap.sub_apply, hNc, hNd]; rcases s' with m | m <;> simp
  have hquad0 : ∀ s' : σ, WeylAlgebra.fockRep σ
      ((U : ℂ) • ((speciesCNumberOp ι - speciesDNumberOp ι) ^ 2) - (U : ℂ) • (1 : WeylAlgebra ℂ σ))
      (WeylAlgebra.ofMvPoly (MvPolynomial.X s')) = 0 := fun s' ↦ by
    rw [map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, sq, map_mul, mul_apply_eq_comp, hCD s', map_one, one_apply_eq_self]
    rcases s' with m | m
    · simp only [Sum.isLeft_inl, ↓reduceIte, hCD, sub_self]
    · simp only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, map_neg, hCD, neg_neg, sub_self]
  have hpair_act : ∀ (s' : σ) (j k : ι),
      WeylAlgebra.fockRep σ (bosonCreate (Sum.inl k) * bosonAnnihilate (Sum.inr j) +
        bosonCreate (Sum.inr k) * bosonAnnihilate (Sum.inl j))
        (WeylAlgebra.ofMvPoly (MvPolynomial.X s')) =
        (match s' with
          | Sum.inl m => if j = m then WeylAlgebra.ofMvPoly (MvPolynomial.X (Sum.inr k)) else 0
          | Sum.inr m => if j = m then WeylAlgebra.ofMvPoly (MvPolynomial.X (Sum.inl k)) else 0) :=
    fun s' j k ↦ by
      rw [map_add, map_mul, map_mul, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
      simp only [bosonCreate_def, bosonAnnihilate_def, WeylAlgebra.fockRep_D, WeylAlgebra.fockRep_X,
        WeylAlgebra.BargmannFockSpace.toMvPoly_ofMvPoly, MvPolynomial.pderiv_X, Pi.single_apply]
      rcases s' with m | m <;> by_cases hjm : j = m
      · subst hjm; simp [WeylAlgebra.BargmannFockSpace.ofMvPoly_zero]
      · have hne : (Sum.inl m : σ) ≠ Sum.inl j := fun h ↦ hjm (Sum.inl.inj h).symm
        simp [hjm, hne, WeylAlgebra.BargmannFockSpace.ofMvPoly_zero]
      · subst hjm; simp [WeylAlgebra.BargmannFockSpace.ofMvPoly_zero]
      · have hne : (Sum.inr m : σ) ≠ Sum.inr j := fun h ↦ hjm (Sum.inr.inj h).symm
        simp [hjm, hne, WeylAlgebra.BargmannFockSpace.ofMvPoly_zero]
  rw [paradoxHam_def, map_add, LinearMap.add_apply, hquad0 s, zero_add, map_sum,
    LinearMap.sum_apply]
  have hsum_inner : ∀ j : ι,
      WeylAlgebra.fockRep σ (∑ k : ι, A j k •
        (bosonCreate (Sum.inl k) * bosonAnnihilate (Sum.inr j) +
          bosonCreate (Sum.inr k) * bosonAnnihilate (Sum.inl j)))
        (WeylAlgebra.ofMvPoly (MvPolynomial.X s)) =
      ∑ k : ι, A j k •
        (match s with
          | Sum.inl m => if j = m then WeylAlgebra.ofMvPoly (MvPolynomial.X (Sum.inr k)) else 0
          | Sum.inr m => if j = m then WeylAlgebra.ofMvPoly (MvPolynomial.X (Sum.inl k)) else 0) :=
    fun j ↦ by
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, hpair_act s j k]
      rcases s with m | m <;> rfl
  rw [Finset.sum_congr rfl fun j _ ↦ hsum_inner j]
  rcases s with m | m
  · rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hj; simp [hj]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  · rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hj; simp [hj]
    · intro hm; exact absurd (Finset.mem_univ m) hm

/-- **One-particle sector unitary block equivalence (`main.tex` L468–485)**: for any Hermitian
matrix $A : \mathrm{Matrix}\,\iota\,\iota\,\mathbb{C}$ and $U \in \mathbb{R}$, the restriction
`WeylAlgebra.fockRepSector (ι ⊕ ι) 1 (paradoxHam A U) _` is unitarily equivalent (`≃ₗᵢ[ℂ]`) to
`opDirectSum (Matrix.toEuclideanLin A) (-Matrix.toEuclideanLin A)` on
`WithLp 2 (EuclideanSpace ℂ ι × EuclideanSpace ℂ ι)`. -/
theorem fockRepSector_one_paradoxHam_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (U : ℝ) :
    ∃ Φ : ↥(WeylAlgebra.particleSector (ι ⊕ ι) 1) ≃ₗᵢ[ℂ]
        WithLp 2 (EuclideanSpace ℂ ι × EuclideanSpace ℂ ι),
      Φ.toLinearEquiv.toLinearMap ∘ₗ
          WeylAlgebra.fockRepSector (ι ⊕ ι) 1 (paradoxHam A U)
            (fockRep_preserves_particleSector_and_orthogonal
              (conservesTotalNumber_paradoxHam A U) 1).1 ∘ₗ
          Φ.symm.toLinearEquiv.toLinearMap =
        opDirectSum (Matrix.toEuclideanLin A) (-Matrix.toEuclideanLin A) := by
  let σ := ι ⊕ ι
  let E := EuclideanSpace ℂ ι
  let prodBasis : OrthonormalBasis σ ℂ (WithLp 2 (E × E)) :=
    (EuclideanSpace.basisFun ι ℂ).prod (EuclideanSpace.basisFun ι ℂ)
  let e₁ : ↥(WeylAlgebra.particleSector σ 1) ≃ₗᵢ[ℂ] WithLp 2 (E × E) :=
    (oneParticleFockBasis (ι := ι)).repr.trans prodBasis.repr.symm
  let offDiag : WithLp 2 (E × E) →ₗ[ℂ] WithLp 2 (E × E) :=
    { toFun := fun x ↦ WithLp.toLp 2
        (Matrix.toEuclideanLin Aᵀ (WithLp.ofLp x).2,
         Matrix.toEuclideanLin Aᵀ (WithLp.ofLp x).1)
      map_add' := fun x y ↦ by apply WithLp.ofLp_injective; apply Prod.ext <;> simp [map_add]
      map_smul' := fun r x ↦ by apply WithLp.ofLp_injective; apply Prod.ext <;> simp [map_smul] }
  have hStep1 : e₁.toLinearEquiv.toLinearMap ∘ₗ
      WeylAlgebra.fockRepSector σ 1 (paradoxHam A U)
        (fockRep_preserves_particleSector_and_orthogonal
          (conservesTotalNumber_paradoxHam A U) 1).1 ∘ₗ
      e₁.symm.toLinearEquiv.toLinearMap = offDiag := by
    apply prodBasis.toBasis.ext; intro s
    have he1_val : ∀ t : σ, e₁ (oneParticleFockBasis t) = prodBasis t := fun t ↦ by simp [e₁]
    have h_coe : ∀ t : σ, (oneParticleFockBasis t : WeylAlgebra.BargmannFockSpace σ) =
        WeylAlgebra.ofMvPoly (MvPolynomial.X t) := fun t ↦ by simp [oneParticleFockBasis]
    have hmulVec_basis : ∀ m : ι, Matrix.toEuclideanLin Aᵀ (EuclideanSpace.basisFun ι ℂ m) =
        ∑ k : ι, A m k • EuclideanSpace.basisFun ι ℂ k := fun m ↦ by
      apply WithLp.ofLp_injective; ext k
      simp [Matrix.toLpLin_apply, Matrix.mulVec_single, Pi.single_apply]
    have hpb_inl : ∀ c : ι, prodBasis (Sum.inl c) =
        WithLp.toLp 2 (EuclideanSpace.basisFun ι ℂ c, (0 : E)) := fun c ↦ by
      change ((EuclideanSpace.basisFun ι ℂ).prod (EuclideanSpace.basisFun ι ℂ)) (Sum.inl c) = _
      rw [OrthonormalBasis.prod_apply]; rfl
    have hpb_inr : ∀ c : ι, prodBasis (Sum.inr c) =
        WithLp.toLp 2 ((0 : E), EuclideanSpace.basisFun ι ℂ c) := fun c ↦ by
      change ((EuclideanSpace.basisFun ι ℂ).prod (EuclideanSpace.basisFun ι ℂ)) (Sum.inr c) = _
      rw [OrthonormalBasis.prod_apply]; rfl
    have hsum_inl : ∀ f : ι → ℂ, ∑ k : ι, f k • prodBasis (Sum.inl k) =
        WithLp.toLp 2 (∑ k : ι, f k • EuclideanSpace.basisFun ι ℂ k, 0) := fun f ↦ by
      apply WithLp.ofLp_injective; rw [WithLp.ofLp_sum, WithLp.ofLp_toLp]
      simp_rw [hpb_inl, WithLp.ofLp_smul]
      apply Prod.ext
      · rw [Prod.fst_sum]; simp
      · rw [Prod.snd_sum]; simp
    have hsum_inr : ∀ f : ι → ℂ, ∑ k : ι, f k • prodBasis (Sum.inr k) =
        WithLp.toLp 2 (0, ∑ k : ι, f k • EuclideanSpace.basisFun ι ℂ k) := fun f ↦ by
      apply WithLp.ofLp_injective; rw [WithLp.ofLp_sum, WithLp.ofLp_toLp]
      simp_rw [hpb_inr, WithLp.ofLp_smul]
      apply Prod.ext
      · rw [Prod.fst_sum]; simp
      · rw [Prod.snd_sum]; simp
    have h_off : ∀ t : σ, offDiag (prodBasis t) = match t with
        | Sum.inl m => ∑ k : ι, A m k • prodBasis (Sum.inr k)
        | Sum.inr m => ∑ k : ι, A m k • prodBasis (Sum.inl k) := fun t ↦ by
      rcases t with m | m <;> dsimp only
      · rw [hpb_inl m]
        change WithLp.toLp 2 (Matrix.toEuclideanLin Aᵀ (0 : E),
          Matrix.toEuclideanLin Aᵀ (EuclideanSpace.basisFun ι ℂ m)) = _
        rw [map_zero, hmulVec_basis m, hsum_inr]
      · rw [hpb_inr m]
        change WithLp.toLp 2 (Matrix.toEuclideanLin Aᵀ (EuclideanSpace.basisFun ι ℂ m),
          Matrix.toEuclideanLin Aᵀ (0 : E)) = _
        rw [map_zero, hmulVec_basis m, hsum_inl]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, OrthonormalBasis.coe_toBasis,
      show e₁.symm (prodBasis s) = oneParticleFockBasis s by simp [e₁]]
    apply e₁.symm.injective; rw [LinearIsometryEquiv.symm_apply_apply]; apply Subtype.ext
    rw [WeylAlgebra.coe_fockRepSector_apply, h_coe, fockRep_paradoxHam_X_single, h_off s]
    rcases s with m | m <;>
    · rw [map_sum, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [map_smul, ← he1_val, LinearIsometryEquiv.symm_apply_apply, Submodule.coe_smul, h_coe]
  have hStep2 : hadamardEquiv.toLinearEquiv.toLinearMap ∘ₗ offDiag ∘ₗ
      hadamardEquiv.symm.toLinearEquiv.toLinearMap =
      opDirectSum (Matrix.toEuclideanLin Aᵀ) (-Matrix.toEuclideanLin Aᵀ) := by
    ext x; obtain ⟨⟨u, v⟩, rfl⟩ : ∃ uv, WithLp.toLp 2 uv = x := ⟨WithLp.ofLp x, rfl⟩
    let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    have hc_mul : c * c = (2 : ℂ)⁻¹ := by
      dsimp [c]
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num),
        Complex.ofReal_inv, Complex.ofReal_ofNat]
    apply WithLp.ofLp_injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, opDirectSum_apply, LinearMap.neg_apply]
    change (c • (Matrix.toEuclideanLin Aᵀ (c • (u - v)) +
        Matrix.toEuclideanLin Aᵀ (c • (u + v))),
      c • (Matrix.toEuclideanLin Aᵀ (c • (u - v)) -
        Matrix.toEuclideanLin Aᵀ (c • (u + v)))) =
      (Matrix.toEuclideanLin Aᵀ u, -Matrix.toEuclideanLin Aᵀ v)
    apply Prod.ext <;>
      simp only [map_smul, map_add, map_sub, smul_add, smul_sub, smul_smul, hc_mul] <;> module
  let X : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  let W : Matrix ι ι ℂ := X.map star * Xᴴ
  have hX₁ : Xᴴ * X = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hX₂ : X * Xᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hXs : (X.map star)ᴴ * X.map star = 1 ∧ X.map star * (X.map star)ᴴ = 1 :=
    eigenvectorUnitary_map_star_unitary hA
  have hW₁ : Wᴴ * W = 1 := by
    calc Wᴴ * W = X * (((X.map star)ᴴ * X.map star) * Xᴴ) := by
          dsimp [W]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hXs.1, Matrix.one_mul, hX₂]
  have hW₂ : W * Wᴴ = 1 := by
    calc W * Wᴴ = X.map star * ((Xᴴ * X) * (X.map star)ᴴ) := by
          dsimp [W]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hX₁, Matrix.one_mul, hXs.2]
  have hWAW : W * A * Wᴴ = Aᵀ := by
    let D := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues : ι → ℂ)
    have hA_spec : A = X * D * Xᴴ := by
      simpa [X, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hA.spectral_theorem
    have hAt : Aᵀ = A.map star := by
      ext i j; rw [Matrix.transpose_apply, Matrix.map_apply, (hA.apply j i).symm]
    have hD_star : D.map star = D := by
      ext i j; simp [D, Matrix.diagonal_apply]; split_ifs <;> simp
    have hAt_spec : Aᵀ = X.map star * D * (X.map star)ᴴ := by
      rw [hAt, hA_spec, matrix_map_star_mul, matrix_map_star_mul, hD_star,
        matrix_map_star_conjTranspose]
    calc W * A * Wᴴ
        = (X.map star * Xᴴ) * (X * D * Xᴴ) * (X * (X.map star)ᴴ) := by
            dsimp [W]; rw [hA_spec, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = X.map star * ((Xᴴ * X) * D * (Xᴴ * X)) * (X.map star)ᴴ := by simp only [Matrix.mul_assoc]
      _ = X.map star * D * (X.map star)ᴴ := by rw [hX₁, Matrix.one_mul, Matrix.mul_one]
      _ = Aᵀ := hAt_spec.symm
  have hWtAtW : Wᴴ * Aᵀ * W = A := by
    calc Wᴴ * Aᵀ * W = Wᴴ * (W * A * Wᴴ) * W := by rw [hWAW]
      _ = (Wᴴ * W) * A * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hW₁, Matrix.one_mul, Matrix.mul_one]
  let eW := unitaryEuclideanEquiv W hW₁ hW₂
  have heW_conj : eW.symm.toLinearEquiv.toLinearMap ∘ₗ Matrix.toEuclideanLin Aᵀ ∘ₗ
      eW.toLinearEquiv.toLinearMap = Matrix.toEuclideanLin A := by
    change Matrix.toEuclideanLin Wᴴ ∘ₗ Matrix.toEuclideanLin Aᵀ ∘ₗ Matrix.toEuclideanLin W = _
    rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc, hWtAtW]
  let e₃ : WithLp 2 (E × E) ≃ₗᵢ[ℂ] WithLp 2 (E × E) := prodLinearIsometryEquiv eW.symm eW.symm
  have hStep3 : e₃.toLinearEquiv.toLinearMap ∘ₗ
      opDirectSum (Matrix.toEuclideanLin Aᵀ) (-Matrix.toEuclideanLin Aᵀ) ∘ₗ
      e₃.symm.toLinearEquiv.toLinearMap =
      opDirectSum (Matrix.toEuclideanLin A) (-Matrix.toEuclideanLin A) := by
    ext x; obtain ⟨⟨u, v⟩, rfl⟩ : ∃ uv, WithLp.toLp 2 uv = x := ⟨WithLp.ofLp x, rfl⟩
    apply WithLp.ofLp_injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, opDirectSum_apply, LinearMap.neg_apply,
      WithLp.ofLp_toLp]
    have hL : ∀ w : E, eW.symm (Matrix.toEuclideanLin Aᵀ (eW w)) = Matrix.toEuclideanLin A w :=
      fun w ↦ LinearMap.congr_fun heW_conj w
    change (eW.symm (Matrix.toEuclideanLin Aᵀ (eW u)),
      eW.symm (-Matrix.toEuclideanLin Aᵀ (eW v))) =
      (Matrix.toEuclideanLin A u, -Matrix.toEuclideanLin A v)
    rw [map_neg, hL u, hL v]
  refine ⟨e₁.trans (hadamardEquiv.trans e₃), ?_⟩; ext x
  have h1 := LinearMap.congr_fun hStep1 (hadamardEquiv.symm (e₃.symm x))
  have h2 := LinearMap.congr_fun hStep2 (e₃.symm x)
  have h3 := LinearMap.congr_fun hStep3 x
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv] at h1 h2 h3 ⊢
  change e₃ (hadamardEquiv (e₁ (WeylAlgebra.fockRepSector σ 1 (paradoxHam A U) _
    (e₁.symm (hadamardEquiv.symm (e₃.symm x)))))) = _
  rw [h1, h2, h3]

end OneParticleSector

end Papers.arxiv_2105_02437
